import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s2454614 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 126454038577176) (lf 548899) (lf 548899)) (lf 8560081976655523119240) (lf 7315497029) (lf 3260675)) (node (lf 401425) (lf 11215841098488869093392) (lf 119311441764505) (lf 3408183)) (node (lf 119307280507017) (lf 11584834533905444192282) (lf 16040911015) (lf 3178861)) (node (lf 270361) (lf 1441184869865881632) (lf 16040960209) (lf 15704563818))) (node (node (node (lf 565253) (lf 116560447045686) (lf 565253) (lf 565253)) (lf 102816082649251) (lf 647243) (lf 3326221)) (node (lf 10403111059) (lf 12349374612) (lf 121510733455517) (lf 3440961)) (node (lf 120409073885339) (lf 8389107757) (lf 16040943819) (lf 3539315)) (node (lf 1351717) (lf 5704818755) (lf 2039929) (lf 12482723847))) (node (node (node (lf 684626317392527492) (lf 117661971955796) (lf 684626317392527492) (lf 684626317392527492)) (lf 11611234469) (lf 5839167571) (lf 3408153)) (node (lf 1237015) (lf 101167352037526) (lf 712735) (lf 3473749)) (node (lf 10537361557) (lf 4228309039) (lf 139104127639757) (lf 3506557)) (node (lf 56628540137507) (lf 127008023044291) (lf 25502392428) (lf 17046683655))) (node (node (node (lf 647185) (lf 138553095848026) (lf 647185) (lf 647185)) (lf 7449468971) (lf 121510599237781) (lf 3227943)) (node (lf 118209782145171) (lf 16711622839) (lf 7315431461) (lf 3539297)) (node (lf 4228112407) (lf 140200551866543) (lf 16040943847) (lf 10201636888)) (node (lf 22542605918217) (lf 12175256455500821782594) (lf 17181958382) (lf 15435874321)))) (node (node (node (node (lf 1597573) (lf 139648178307096) (lf 1597573) (lf 1597573)) (lf 1400875) (lf 15906480331) (lf 3449251)) (node (lf 1450129) (lf 797232803100295312) (lf 1117012018962530456) (lf 3359035)) (node (lf 7969714099905612644488) (lf 105015911211163) (lf 16712016103) (lf 3162479)) (node (lf 2617548835) (lf 5570601027) (lf 17248919729) (lf 16912523388))) (node (node (node (lf 1613957) (lf 128655075131446) (lf 1613957) (lf 1613957)) (lf 1053937981860438178) (lf 14027448523) (lf 3260687)) (node (lf 46731190542357) (lf 34638307680295) (lf 139103053717661) (lf 3408201)) (node (lf 120409073868947) (lf 12685107357) (lf 1071986469458493610) (lf 3424633)) (node (lf 95119098552483) (lf 117111747289283) (lf 25233924152) (lf 14362001415))) (node (node (node (lf 630801) (lf 136353669906516) (lf 630801) (lf 630801)) (lf 12685025453) (lf 6107619411) (lf 3522841)) (node (lf 47832446984211) (lf 3825655849) (lf 8523571287) (lf 3408215)) (node (lf 12684894365) (lf 8523341855) (lf 1135037413930401964) (lf 3408255)) (node (lf 100616656707747) (lf 5436399685) (lf 208915598770236) (lf 11274616849))) (node (node (node (lf 1433745) (lf 138553901154406) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 118761551593620) (lf 3457321)) (node (lf 7896026205551422750854) (lf 12416524441) (lf 195720318058532) (lf 3457381)) (node (lf 10805829783) (lf 860289795624386718) (lf 17114718439) (lf 12214902838)) (node (lf 10920688686960707141640) (lf 120410282221763) (lf 17114710206) (lf 16643981329)))) (node (node (node (node (lf 1335443) (lf 117659019165736) (lf 1335443) (lf 1335443)) (lf 10994520702001000833058) (lf 14832738501) (lf 3383707)) (node (lf 1812111379) (lf 3959840803) (lf 1558295504352788506) (lf 3522875)) (node (lf 1269787) (lf 103366643761306) (lf 136355080093864) (lf 3309935)) (node (lf 3422904355) (lf 13624729795) (lf 1153052362330144976) (lf 1105937))) (node (node (node (lf 319495) (lf 116560715481146) (lf 319495) (lf 319495)) (lf 3288703013) (lf 16040714443) (lf 3195157)) (node (lf 10268876947) (lf 11437233557518980268054) (lf 1135028616763637916) (lf 3539273)) (node (lf 981886983818403986) (lf 16980091053) (lf 7315742765) (lf 3539321)) (node (lf 774711505958748292) (lf 5839052867) (lf 141303956185273) (lf 15435874311))) (node (node (node (lf 1417361) (lf 126458199326806) (lf 1417361) (lf 1417361)) (lf 15906349229) (lf 6107586579) (lf 3440925)) (node (lf 84023517546408279781031942) (lf 66524279136297) (lf 663585) (lf 3391835)) (node (lf 14832607389) (lf 69823216705583) (lf 61030076833839) (lf 3539327)) (node (lf 100617059360931) (lf 180325276237892) (lf 140754468831452) (lf 12482723857))) (node (node (node (lf 1695879) (lf 139653681234026) (lf 1695879) (lf 1695879)) (lf 16040452267) (lf 5839052823) (lf 3309867)) (node (lf 18143619751945) (lf 1116994424628641944) (lf 196819964190758) (lf 3424615)) (node (lf 12819095703) (lf 1144019320927797406) (lf 17114718383) (lf 14228168788)) (node (lf 97318121824421) (lf 129207314768067) (lf 17249050873) (lf 17046683665)))) (node (node (node (node (lf 1089541) (lf 136350717116456) (lf 1089541) (lf 1089541)) (lf 129204361732267) (lf 1695823) (lf 3195149)) (node (lf 5570224147) (lf 12416491669) (lf 120960977551514) (lf 3309887)) (node (lf 10404368998033204142098) (lf 4094124061) (lf 1630363545496281130) (lf 3391859)) (node (lf 1351843) (lf 5704818755) (lf 1153052362061512880) (lf 11274616839))) (node (node (node (lf 1368199) (lf 128655343566906) (lf 1368199) (lf 1368199)) (lf 7315234853) (lf 663631) (lf 3211543)) (node (lf 10537345173) (lf 101717107859607) (lf 1040475) (lf 3342667)) (node (lf 2214830101) (lf 4228341815) (lf 13429788191944845393964) (lf 3391869)) (node (lf 30239724216359) (lf 6912925767) (lf 140754200363192) (lf 16643981319))) (node (node (node (lf 1679533) (lf 139652339056726) (lf 1679533) (lf 1679533)) (lf 3288719399) (lf 186922681647124) (lf 3178789)) (node (lf 118208171548823) (lf 8120639513) (lf 1892515) (lf 3408225)) (node (lf 4228128799) (lf 96114251522628260181950494) (lf 69826438291503) (lf 1187845)) (node (lf 8486285992611741450374) (lf 1663051) (lf 2089087) (lf 14362001425))) (node (node (lf 927837191354318982) (lf 8781505959783715651750) (lf 14497276054) (lf 3244337)) (node (lf 10330428896601853558792) (lf 94902964506261946789871642) (lf 15638257863) (lf 3359083)) (node (lf 270367) (lf 1441185969646010416) (lf 140203773452495) (lf 14630821978)) (node (lf 128104984289445) (lf 5167996997) (lf 3195139) (lf 102264782405656))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 128653061865496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118005452542083208) (lf 14027432139) (lf 3326211)) (node (lf 663569) (lf 11879702701) (lf 136903762043033) (lf 3424567)) (node (lf 119309428007063) (lf 105016045559979) (lf 15503777959) (lf 3195245)) (node (lf 88521290514576) (lf 1597507) (lf 17248936169) (lf 16643981317))) (node (node (node (lf 1122437) (lf 117659958689846) (lf 1122437) (lf 1122437)) (lf 129205167055019) (lf 647239) (lf 3162383)) (node (lf 84672462880915) (lf 12617810068) (lf 139103053766861) (lf 3506497)) (node (lf 102815008776339) (lf 8389107741) (lf 16040943787) (lf 3252619)) (node (lf 2751766563) (lf 630853) (lf 3080313) (lf 12483354682))) (node (node (node (lf 756683911430455428) (lf 119860995244116) (lf 756683911430455428) (lf 756683911430455428)) (lf 12684992683) (lf 6107603027) (lf 3424537)) (node (lf 30238247673875) (lf 855785096552431766) (lf 1040463) (lf 3490133)) (node (lf 12684861595) (lf 4228309023) (lf 139104127639725) (lf 3539325)) (node (lf 56628540203047) (lf 127008023109831) (lf 208915598770236) (lf 17046757502))) (node (node (node (lf 385055) (lf 139652607492186) (lf 385055) (lf 385055)) (lf 4228243495) (lf 119311307415701) (lf 3309863)) (node (lf 118209782210711) (lf 101717107875993) (lf 23891640388) (lf 3375461)) (node (lf 253975) (lf 140200551866527) (lf 17114718443) (lf 11274616837)) (node (lf 26940786663433) (lf 12175328513094859710530) (lf 140754603065534) (lf 15436226662)))) (node (node (node (node (lf 1204359) (lf 100066832859176) (lf 1204359) (lf 1204359)) (lf 58827831877675) (lf 14027432133) (lf 3482023)) (node (lf 1712273) (lf 3959873587) (lf 136354006220952) (lf 3391803)) (node (lf 7969822186296669536392) (lf 104466222637226) (lf 15638257833) (lf 3211631)) (node (lf 2885984291) (lf 5033746499) (lf 17248886993) (lf 17046683653))) (node (node (node (lf 1105927) (lf 136351656640566) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 14027448519) (lf 3293455)) (node (lf 10182728842672787832836) (lf 30239992635415) (lf 1135028616763703500) (lf 3424585)) (node (lf 837756402579759250) (lf 16980091067) (lf 1941613) (lf 3449251)) (node (lf 11342749859) (lf 112163408068740) (lf 25233924152) (lf 14362402902))) (node (node (node (lf 630813) (lf 138552693194836) (lf 630813) (lf 630813)) (lf 15906250925) (lf 5839151171) (lf 3162395)) (node (lf 47832447049751) (lf 3825655833) (lf 6107619359) (lf 3424599)) (node (lf 14832378013) (lf 34638576148527) (lf 1957999) (lf 3441023)) (node (lf 127004935774371) (lf 4765294601) (lf 141304224653533) (lf 11275477032))) (node (node (node (lf 1695889) (lf 139653412798566) (lf 1695889) (lf 1695889)) (lf 16040468655) (lf 120960574849172) (lf 3162411)) (node (lf 1253401) (lf 16711622825) (lf 195720318058532) (lf 3539301)) (node (lf 12819112095) (lf 1144019321196298414) (lf 16040911055) (lf 12482723845)) (node (lf 10920724715757726105608) (lf 129207314784459) (lf 141304359002361) (lf 16644186232)))) (node (node (node (node (lf 1597587) (lf 119858042454056) (lf 1597587) (lf 1597587)) (lf 10994736874783114616866) (lf 15906480325) (lf 3178761)) (node (lf 3422724115) (lf 3959840787) (lf 121510733373595) (lf 3178813)) (node (lf 32437673631771) (lf 104466155389082) (lf 1925227) (lf 3342703)) (node (lf 10699336765825203077155) (lf 1630403) (lf 1153052362330144944) (lf 1187975))) (node (node (node (lf 581639) (lf 117660227125306) (lf 581639) (lf 581639)) (lf 4094042157) (lf 16040714439) (lf 3227925)) (node (lf 10537312403) (lf 11437260579666835849238) (lf 1135028616360984732) (lf 3162443)) (node (lf 1286173) (lf 16980091037) (lf 68726792478797) (lf 3187075)) (node (lf 1368103) (lf 6912794691) (lf 141303956054201) (lf 15436144742))) (node (node (node (lf 1679505) (lf 128657222615126) (lf 1679505) (lf 1679505)) (lf 8707709976289488486564) (lf 1744981) (lf 3391779)) (node (lf 100615582834835) (lf 66524279136281) (lf 23622975520) (lf 3211615)) (node (lf 8117414157133615939732) (lf 69823216705567) (lf 69826438324303) (lf 1105925)) (node (lf 127005875298467) (lf 180324605132808) (lf 140754468831420) (lf 12483436602))) (node (node (node (lf 1433759) (lf 138555109113976) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 1540278906820018198) (lf 3457325)) (node (lf 84626873552489231146975240) (lf 1531963) (lf 196819494158374) (lf 3457383)) (node (lf 1318945) (lf 4228259873) (lf 140203773485287) (lf 14362001413)) (node (lf 92919941079177) (lf 981897982156300482) (lf 141304291885304) (lf 17046839422)))) (node (node (node (node (lf 73733) (lf 138549740404776) (lf 73733) (lf 73733)) (lf 102815948431523) (lf 5436465223) (lf 3244301)) (node (lf 3422773267) (lf 12684927125) (lf 14698496154) (lf 3350935)) (node (lf 87421711769747) (lf 8389107771) (lf 1630362445917274154) (lf 3424627)) (node (lf 11476983971) (lf 565315) (lf 1153051262549885104) (lf 11275395112))) (node (node (node (lf 1630343) (lf 136351925076026) (lf 1630343) (lf 1630343)) (lf 7315365933) (lf 663629) (lf 3227927)) (node (lf 14295441557) (lf 105015642742935) (lf 745503) (lf 3375445)) (node (lf 4093911069) (lf 4228341807) (lf 16980484331) (lf 3416479)) (node (lf 56628003282983) (lf 56630687883331) (lf 140754200232120) (lf 16644104312))) (node (node (node (lf 918828892453732484) (lf 126458467762266) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228259887) (lf 1531270608053633044) (lf 3195173)) (node (lf 118209782161559) (lf 66524279021593) (lf 1925315) (lf 3440993)) (node (lf 270367) (lf 105015911309487) (lf 13503516619794991923246) (lf 1089553)) (node (lf 8486322024707295297670) (lf 58829979623499) (lf 8523735103) (lf 14362484822))) (node (node (lf 1187857) (lf 1450033) (lf 118761685827734) (lf 3309873)) (node (lf 10330428900450345598984) (lf 11584834534455804051498) (lf 131407277777063) (lf 3391851)) (node (lf 2214830105) (lf 1441185969646010400) (lf 140203773452463) (lf 15435874309)) (node (lf 128105521160357) (lf 7315497035) (lf 3219847) (lf 116558433779736))))) (node (node (node (node (node (lf 1204357) (lf 136349643374616) (lf 1204357) (lf 1204357)) (lf 8560118009301034123400) (lf 13758980293) (lf 3350935)) (node (lf 1187977) (lf 11879702697) (lf 136903762026649) (lf 3473719)) (node (lf 119309428007061) (lf 105016045559963) (lf 131407143297191) (lf 3309933)) (node (lf 88521290481808) (lf 4765294659) (lf 17248936113) (lf 16644087928))) (node (node (node (lf 1220741) (lf 119858981978166) (lf 1220741) (lf 1220741)) (lf 129205167022243) (lf 7449731143) (lf 3211535)) (node (lf 1220629) (lf 103366442385556) (lf 139103053766813) (lf 3522881)) (node (lf 120407194820755) (lf 11658900734477227884572) (lf 131407411765419) (lf 3375481)) (node (lf 3020234789) (lf 696389) (lf 25233924152) (lf 14227767303))) (node (node (node (lf 237585) (lf 126458065109076) (lf 237585) (lf 237585)) (lf 15906218155) (lf 5704933443) (lf 3473689)) (node (lf 30238650343447) (lf 104465886920854) (lf 1040415) (lf 3539285)) (node (lf 14832345243) (lf 8523341879) (lf 16980484301) (lf 3359103)) (node (lf 88858040197222780681601030) (lf 963883583311200390) (lf 25502392380) (lf 10200743953))) (node (node (node (lf 9961593105864873607174) (lf 128658296356966) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 120960776315076) (lf 3408169)) (node (lf 6715326495144419672198) (lf 136901614297257) (lf 23891640356) (lf 3391845)) (node (lf 516127) (lf 140200551833775) (lf 16040943823) (lf 11275378728)) (node (lf 26940786647049) (lf 120410416455883) (lf 17181958334) (lf 15704342545)))) (node (node (node (node (lf 1335431) (lf 102265856147496) (lf 1335431) (lf 1335431)) (lf 58827831894059) (lf 14832771277) (lf 3514795)) (node (lf 1204243) (lf 3691405347) (lf 136354006204568) (lf 3440955)) (node (lf 7969822190145161576584) (lf 104466222637210) (lf 136904835915945) (lf 3244399)) (node (lf 2886000675) (lf 13624713411) (lf 17248886961) (lf 17046741118))) (node (node (node (lf 73735) (lf 138550679928886) (lf 73735) (lf 73735)) (lf 3288703019) (lf 16040730831) (lf 3326223)) (node (lf 10182981046450943836164) (lf 11437260579666835947558) (lf 995415378645057692) (lf 3457353)) (node (lf 981871590655615122) (lf 139100906021037) (lf 8389501035) (lf 3473785)) (node (lf 11611185315) (lf 116561454579844) (lf 25233924152) (lf 14630469639))) (node (node (node (lf 9887797121271134814212) (lf 139652204838996) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12684992677) (lf 5839151123) (lf 3195163)) (node (lf 84022336846697872777953286) (lf 8120639543) (lf 8523571231) (lf 3473751)) (node (lf 12684861589) (lf 34638576148511) (lf 69826438324327) (lf 3473791)) (node (lf 100617059377319) (lf 5436399625) (lf 141304224522429) (lf 12214255633))) (node (node (node (lf 1302663) (lf 136355146301546) (lf 1302663) (lf 1302663)) (lf 11745452199) (lf 1761367) (lf 3195179)) (node (lf 18143619768329) (lf 16711622809) (lf 1892455) (lf 3359079)) (node (lf 10671579287) (lf 1144019321196298398) (lf 16040911023) (lf 12483338298)) (node (lf 10920724719606218145800) (lf 120410416439491) (lf 17249067261) (lf 16912449553)))) (node (node (node (node (lf 1597603) (lf 126455112319016) (lf 1597603) (lf 1597603)) (lf 10994736881380318609451) (lf 15906611405) (lf 3227913)) (node (lf 5570207763) (lf 11289668611578869858322) (lf 14765744330) (lf 3277117)) (node (lf 50031738724379) (lf 1548349) (lf 61030211084331) (lf 3482023)) (node (lf 11208532131) (lf 1663171) (lf 1071986469257216176) (lf 10200743943))) (node (node (node (lf 1122439) (lf 119859250413626) (lf 1122439) (lf 1122439)) (lf 7315267629) (lf 1071971074416656582) (lf 3277077)) (node (lf 117108525670547) (lf 11437260579116744491030) (lf 745559) (lf 3195211)) (node (lf 1946378261) (lf 1135011022429847708) (lf 8389501005) (lf 3219847)) (node (lf 30239321546787) (lf 5839118407) (lf 136904835801273) (lf 15704342535))) (node (node (node (lf 1417373) (lf 136353804124246) (lf 1417373) (lf 1417373)) (lf 1433647) (lf 46734814781461) (lf 3424547)) (node (lf 118207768879251) (lf 3825541145) (lf 1925351) (lf 3277151)) (node (lf 1302559) (lf 69823216672815) (lf 69826438324271) (lf 1089543)) (node (lf 127005875364007) (lf 180325276237832) (lf 140754468700348) (lf 14227767313))) (node (node (node (lf 1695903) (lf 139654620758136) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 119311441649815) (lf 3178801)) (node (lf 10330320810210796666888) (lf 34638576115755) (lf 1612349146650951718) (lf 3506535)) (node (lf 2214846489) (lf 4094042145) (lf 140203773485263) (lf 14362386518)) (node (lf 128105521160359) (lf 1053955576194228418) (lf 3162371) (lf 92369177608216)))) (node (node (node (node (lf 172037) (lf 139649252048936) (lf 172037) (lf 172037)) (lf 129204227498147) (lf 663631) (lf 3260685)) (node (lf 10134659219) (lf 12617973924) (lf 121510733455565) (lf 3375425)) (node (lf 102814874558611) (lf 68723570860077) (lf 1630363545428901930) (lf 3473779)) (node (lf 1368227) (lf 46734412128323) (lf 679987) (lf 12214255623))) (node (node (node (lf 2751668233) (lf 138550948364346) (lf 2751668233) (lf 2751668233)) (lf 90673421238059478307651620) (lf 14027448525) (lf 3277079)) (node (lf 14295474325) (lf 104465954168998) (lf 712783) (lf 3391829)) (node (lf 4093878293) (lf 4228341791) (lf 15906726093) (lf 3441021)) (node (lf 56628540153895) (lf 56630687948871) (lf 136904768684216) (lf 16912449543))) (node (node (node (lf 253969) (lf 128657491050586) (lf 253969) (lf 253969)) (lf 7449485359) (lf 1531270608053633044) (lf 3227941)) (node (lf 100615985488019) (lf 12416639145) (lf 1925283) (lf 3490145)) (node (lf 2080595991) (lf 105015911309471) (lf 13503584176538449985582) (lf 1187973)) (node (lf 1384489) (lf 58829979639883) (lf 210015244632126) (lf 14630469649))) (node (node (lf 139273) (lf 3288719401) (lf 14430027926) (lf 3277107)) (node (lf 10330428900450345582600) (lf 11584834534455804051482) (lf 128108608413863) (lf 3441003)) (node (lf 2214830105) (lf 1441185969645944864) (lf 9372022478413690945710) (lf 15436128358)) (node (lf 128105521225897) (lf 5436448837) (lf 3227907) (lf 117657945423896))))) (node (node (node (node (node (lf 1335429) (lf 138548666662936) (lf 1335429) (lf 1335429)) (lf 8560118009301034107016) (lf 14832738507) (lf 3416479)) (node (lf 1319057) (lf 11879686313) (lf 119311374647448) (lf 3522871)) (node (lf 6789122479188201341064) (lf 103916399583387) (lf 1071984270166769830) (lf 3342701)) (node (lf 1335331) (lf 5033730115) (lf 17248919785) (lf 16912449541))) (node (node (node (lf 1351813) (lf 126456051843126) (lf 1351813) (lf 1351813)) (lf 837765199746654370) (lf 909391) (lf 3244303)) (node (lf 46730922074131) (lf 1499191) (lf 139103053717709) (lf 3547567)) (node (lf 120409073901723) (lf 12685107373) (lf 15772246187) (lf 3408249)) (node (lf 10773096719422698307588) (lf 5704884293) (lf 25233924152) (lf 14228185172))) (node (node (node (lf 368657) (lf 128657088397396) (lf 368657) (lf 368657)) (lf 11879686309) (lf 5704933395) (lf 3490073)) (node (lf 47832447000599) (lf 1515577) (lf 6107619407) (lf 3359063)) (node (lf 10805813397) (lf 8523341871) (lf 16980484269) (lf 3383707)) (node (lf 96218610196643) (lf 1035941177349128326) (lf 208915598770236) (lf 10201735192))) (node (node (node (lf 1302673) (lf 136354877866086) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 120960776315028) (lf 3424553)) (node (lf 7895918115861830975622) (lf 136901614297241) (lf 23891312676) (lf 3424613)) (node (lf 10805829787) (lf 140200551833759) (lf 16040943791) (lf 12214255621)) (node (lf 10920724719606218145828) (lf 129206509478091) (lf 140754603065534) (lf 15704662122)))) (node (node (node (node (lf 1597575) (lf 116559507521576) (lf 1597575) (lf 1597575)) (lf 58827831861283) (lf 15906513101) (lf 3547567)) (node (lf 1543675923) (lf 3691405331) (lf 1794139) (lf 3506491)) (node (lf 7969822190145161560200) (lf 855787295844155546) (lf 16712016041) (lf 3285391)) (node (lf 3422871587) (lf 1614019) (lf 17248690353) (lf 1187847))) (node (node (node (lf 188423) (lf 139650191573046) (lf 188423) (lf 188423)) (lf 3020251173) (lf 13893198023) (lf 3178773)) (node (lf 86321931657363) (lf 11437260579666835947542) (lf 1135028616763703452) (lf 3490121)) (node (lf 981886983952629915) (lf 139100906021021) (lf 7315742797) (lf 3506553)) (node (lf 11611218085) (lf 1630279) (lf 141303956185305) (lf 14630838362))) (node (node (node (lf 1286289) (lf 119861129461846) (lf 1286289) (lf 1286289)) (lf 15906218149) (lf 6107586627) (lf 3277083)) (node (lf 84023517438318590189256710) (lf 31339772715033) (lf 12913288354633530064926) (lf 3539287)) (node (lf 14832345237) (lf 69823216705591) (lf 61030076833871) (lf 3506559)) (node (lf 127005875314855) (lf 5436383241) (lf 139104127525053) (lf 12215001142))) (node (node (node (lf 1433735) (lf 138554169589866) (lf 1433735) (lf 1433735)) (lf 12819226795) (lf 5839151127) (lf 3244331)) (node (lf 31338296188951) (lf 136901614182553) (lf 196819964190790) (lf 3408231)) (node (lf 12819095707) (lf 1144019321196232862) (lf 17114718415) (lf 14227767301)) (node (lf 10920724719606218129416) (lf 129207314800843) (lf 17249067257) (lf 16912621692)))) (node (node (node (node (lf 873787397950718084) (lf 128654135607336) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082665643) (lf 8707854109071898132676) (lf 3178765)) (node (lf 1812127763) (lf 12685090965) (lf 14765744282) (lf 3277119)) (node (lf 10404224882845128286226) (lf 4094124077) (lf 1630363545496281162) (lf 3359091)) (node (lf 11476967587) (lf 1613893) (lf 1153052362329948336) (lf 10201653272))) (node (node (node (lf 1237127) (lf 126456320278586) (lf 1237127) (lf 1237127)) (lf 4094009381) (lf 1712209) (lf 3162391)) (node (lf 14295408787) (lf 105015777091735) (lf 745551) (lf 3244363)) (node (lf 4093878299) (lf 1564735) (lf 8389500973) (lf 3375485)) (node (lf 56627600613411) (lf 6912860231) (lf 140754200363224) (lf 15704580202))) (node (node (node (lf 1679517) (lf 138552827412566) (lf 1679517) (lf 1679517)) (lf 3288719403) (lf 186922681647172) (lf 3522851)) (node (lf 100615985504407) (lf 8120639529) (lf 1892547) (lf 3318163)) (node (lf 2214846487) (lf 69823216672799) (lf 69826438291535) (lf 1106053)) (node (lf 6715398561535624495238) (lf 180325276221448) (lf 139104060407996) (lf 14228267092))) (node (node (node (lf 1695919) (lf 139654889193596) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 14497276102) (lf 3211569)) (node (lf 10330428900450345598996) (lf 34638576050203) (lf 16040927463) (lf 3539303)) (node (lf 2214846489) (lf 11806195463340117327904) (lf 140203773485231) (lf 14630469637)) (node (lf 101716705222821) (lf 1679437) (lf 3187075) (lf 100065759117336)))) (node (node (node (node (lf 303109) (lf 102266795671606) (lf 303109) (lf 303109)) (lf 129205167038635) (lf 5302214727) (lf 3293453)) (node (lf 10403094675) (lf 12617973908) (lf 139103053766869) (lf 3408193)) (node (lf 120407060603027) (lf 68723570860061) (lf 15906726059) (lf 3506547)) (node (lf 1400995) (lf 5167947843) (lf 24830951474) (lf 12214919222))) (node (node (node (lf 79790579942186610048679940) (lf 139650460008506) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879686315) (lf 114912791199888) (lf 3375385)) (node (lf 7822122132367603810436) (lf 104465954168982) (lf 1040471) (lf 3424597)) (node (lf 10478020867438799962132) (lf 8523341883) (lf 15906726061) (lf 3473789)) (node (lf 56628003266595) (lf 118211393151171) (lf 2072701) (lf 16912539772))) (node (node (node (lf 385041) (lf 136354072559706) (lf 385041) (lf 385041)) (lf 3154468903) (lf 186922681532436) (lf 3309861)) (node (lf 118208171532435) (lf 12416639129) (lf 128658297077922) (lf 3514795)) (node (lf 253979) (lf 140200551866551) (lf 13503584176538181550126) (lf 10200743941)) (node (lf 26940786663461) (lf 58829979607107) (lf 141304358887615) (lf 14630920282))) (node (node (lf 270353) (lf 3288703017) (lf 136903762043093) (lf 3359031)) (node (lf 119307280507029) (lf 11584834534455803985946) (lf 16040911047) (lf 3457387)) (node (lf 270365) (lf 1441185969377509408) (lf 16040960233) (lf 15704342533)) (node (lf 6789194545579406164104) (lf 7315529805) (lf 3252619) (lf 119856968712216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x202a43cc2c70539 0x2ec150487b85ae 0x16ae16685aa90fb 0x13ca43fc0bb08d1) (w 0x1d1c3924881875e 0x220e2cf85a50e2e 0x1704442c6090e79 0x22263128064910f)) (q (w 0x1942fc87350c49 0x7040e1888b8006 0x223e1a785dc911b 0x16a448c3ef0929) (w 0x168a2a0c5430a82 0x13922a1c6110e4a 0x1d1c33f48938342 0xab444bc725112b))) (q (q (w 0x1ccc30b48998b52 0x226e001804d0bea 0x227626d84dd002d 0x186244fc5f50005) (w 0x1894450c04d0bf6 0x229619785409147 0x1aea453c4a300b5 0x1162454c4570c22)) (q (w 0xab2455c6070d7a 0x31c15748ad837a 0x22c630586e8915f 0x17a2459c129092d) (w 0x29422c48b586c6 0x22e638a86f2916f 0x32444648bb8d0a 0x1cec39340cb8196)))) (q (q (q (w 0x17b42f048bd8dca 0x1742460c56f117f 0x136400b44098812 0x23162f785e09187) (w 0x1cdc37cc7470df1 0x23262968516918f 0x11e212bc2570421 0x101c20448cb88fe)) (q (w 0x23361d284e68813 0xf5a467c7470dd9 0xb0220dc3d30836 0x110c3b748d185c2) (w 0x23562b4859891a7 0x13ba46bc72b0e95 0x139a46cc3bd084e 0x183435748db8dca))) (q (q (w 0x16b246ec3d30d5f 0x238630888df8e4a 0x1982344c6110d11 0x1c5439646618e46) (w 0x1c9c30388da91c7 0x8400f85a911b7 0x239e1db84ee91cb 0x13bc474c8cf0e49)) (q (w 0x23b63a3874491d7 0x16b42ee88ef8e4a 0x23ce17585bc91e3 0x1b0247ac73b0d79) (w 0x116c47bc6e90e2a 0x23ee1d7847a91f3 0xb02361c60d0d85 0x1c9c2d348fd85ba))))) (q (q (q (q (w 0x240635e860711ff 0x19fa481c3f10935 0x238c334490591c2 0x241e23f85ba91c7) (w 0x1712484c47f0b79 0x1ce2485c6070e72 0x243e393890d8e76 0x244e2d689118b8a)) (q (w 0x178a48ac3c108f9 0xea423249178ad2 0x246e1f7849a9233 0x171248ec60b0cd1) (w 0xb8415f491f8636 0x248e220845a9243 0x1d8c1dc81cf0ef5 0x74491492587a6))) (q (q (w 0xcac18649238042 0x193425c8118924f 0x24a603286250bf6 0x1894326c7350c99) (w 0x1dba312c0650232 0x109c2ee492b88be 0x1ca439586a0925b 0x192e399864a925f)) (q (w 0x1a72498c6090e51 0x1772499c67f0e8e 0x1b7c32348d791ae 0x169c07e872f126b) (w 0x24e62a3805a926f 0x169a49dc73b0dc9 0x24f6323860d0e5e 0x13ba49fc2e10b75)))) (q (q (q (w 0x14242db4941875e 0x251630486da9287 0x1e24a3c6bf09a6 0xcdc490494984e6) (w 0x25360e788fc9297 0x24de00e801b126d 0x17744a7c5430e89 0x60416c893692a3)) (q (w 0x254e1af830c926f 0x23440d981eb1249 0x1ab4010801f0036 0x3f4322860b0cd2) (w 0x13ca334c01d0036 0x73c3bd89258772 0x221435f49558366 0xee446e86f492af))) (q (q (w 0x23440e7877b12aa 0x8400d82d50ec6 0x1d9c0c080c10cd2 0x151449c4669818e) (w 0x8400f84e691bb 0x23e647c88cc9273 0x1d1430886e309cd 0x1cac33349558bba)) (q (w 0x184437684f28ccf 0x60407e495991be 0x257617085bc92b7 0x117a4afc3af08f9) (w 0x24aa4b0c6070d7a 0x190430386bd1196 0x7400d818101fa 0x24ae3b980c10042)))))) (q (q (q (q (q (w 0x14ac2ca81f10539 0x17042a58437062a 0x1cf42ee84d30b8a 0x181c30487450db2) (w 0x1aec35e86bf0c22 0x742f8878708be 0x251c22f41f18042 0x1d8c0f888d0928f)) (q (w 0xb1c16582d50ece 0x1dbc2f7878b0b5e 0x1d9a0f8c47908fe 0x7c616581f11296) (w 0xb543b1850f0b71 0x24ac07781f1058e 0x126a077c7730182 0x19a407741f18252))) (q (q (w 0x194302862c81df 0x8400e845e8c5b 0x3bc49b87828cd3 0x145628a82fe81df) (w 0x1a5a3b1c3b909dd 0x1b8a34bc6290e1e 0x1d1c363492b919e 0x1b2e39586ca8d8f)) (q (w 0x231249bc7470dc5 0x120c2de494b8ac6 0x2596476873692c7 0x1ba427349678b82) (w 0x16e24b4c6c10c16 0xbb42dd496b85da 0x25be1a285dc92db 0x1c9a4b8c8f50e4d)))) (q (q (q (w 0x11f24b0c5a712c2 0x14b43bf45038a06 0x25d60e982c092e7 0x25424bbc72d0b45) (w 0x1c5435649798a96 0x25f649885a292f7 0x181c4bfc7270b45 0x260e22d86bd1303)) (q (w 0x168a4c2c1c90581 0xc5414f48bd917a 0x229e25288a6930f 0x11f405084a50255) (w 0x21324c4c49b092a 0x3f24c5c85908fe 0x15242cd498d807a 0x263e02880530116))) (q (q (w 0x223a4c8c1cf0409 0x171439b86110e8a 0x174c25488dc9327 0xae415049958baa) (w 0x1ccc35942b9832a 0x18ac36b87108d67 0x13144cbc0650ab6 0x115a4ccc5dd084e)) (q (w 0xe9447bc4e311ee 0x26764c087389337 0x221c373499f8b82 0x268e1d284e31343) (w 0x269639786c308b1 0x1ce44d3c52d0b81 0x1c9c4d5c6071353 0x227e2fb889e935b))))) (q (q (q (q (w 0x138a4d7c4950fbd 0x221c39449b1874a 0x26be25c89ae910f 0x26ce2b484ef0fc5) (w 0x115a4dac6170099 0x17b446a49b78886 0x3da46ac08b0112 0x17b42f149b98302)) (q (w 0x13c24dec54b1377 0xbac10349bf8366 0x224042850f1383 0x27160c080fa9387) (w 0x3ec4e3c0c108f9 0x12043e381811393 0xebc1dc83cb0fb6 0x118415149cb89de))) (q (q (w 0x19c1b4832b0baa 0x26f43f949cd80d2 0x68416e89cd0a9a 0x272c2a585970a92) (w 0x22c044805300a2 0x191c39286110dda 0x1fac2d4872f0c1a 0x6841d287d71386)) (q (w 0x17843f949bd8fce 0x13c44e5c54b0a9a 0x1bb44de81ff0366 0x2142d487250c22) (w 0x6844e187eb0112 0x21f43e349bd8fce 0x1bb24e6c2c705b2 0x26f22a1c4f10a86)))) (q (q (q (w 0x1f5c4e187eb139a 0x1b940d084e3074a 0x270e081848c937b 0xee43ed83af08fa) (w 0x17dc32c81a6939b 0x1d6422880030bea 0xa2c3e949cf8f1e 0x167c16e832b0f9e)) (q (w 0x273424f87df139e 0x13c427781890766 0x16a439286110dda 0x1fac0ee8719058e) (w 0x7fc0d98542939b 0x1fac2e985d1139a 0x166c3f7854b0a1e 0x14ac29685310b2e))) (q (q (w 0x22c0448085137a 0x1fba2a1c1a10fce 0x1fcc2f689bd934e 0x184437684f10a9a) (w 0x16bc3f585a30e4a 0x2140ff82070366 0x25ba4e6c7390112 0x26a43f749cf8a9a)) (q (w 0x1f3c4e787f30bda 0x1c94308874505ba 0x27342d987eb0b46 0xfec1f047458fce) (w 0x150a4d4c51d0a32 0xe022a1c1a10e8a 0x16523a2c2370462 0x1442b488d50a92))))))) (q (q (q (q (q (q (w 0x2736045808900a6 0x18161f086050d71 0xacc3ed80c10a05 0x1fcc0d98345097e) (w 0x31c2394503939a 0x184433f850293a3 0xb1c3e785ad0e4a 0x142c1008207039e)) (q (w 0x150c3f18089010a 0xebc23945038342 0x27562e187ee93a7 0x275e11b823106f1) (w 0xe02451c8a300c9 0x1cd42fc49d98302 0x277619b82c493b7 0x277e15688d70d05))) (q (q (w 0x278623f83a50fad 0x140c3f5850d1381 0x22404285430fc6 0x17ac2e845038342) (w 0x1a4033832b06de 0x270618a829c8a87 0x1f4c4f1c28b0b3d 0x17c42e849e58656)) (q (w 0x118418a89d513cf 0x279a4f4c2a1053a 0x1f7c2e087ef093e 0x6740ec49eb8892) (w 0x1f3c16085b90a12 0x39c3e9859f0516 0xa742f880b70656 0x1444f485490542)))) (q (q (q (w 0x1a4033879300a6 0xe541fa49e9890a 0x2dc095849913db 0x17c42ea846b0656) (w 0x27ac3ef8549093e 0x14402789e90892 0x1f6c035806700a6 0x1f8c46a87f293d3)) (q (w 0xac415781bd068a 0x12d4302860291ab 0xa3c28b80030842 0x18fc308867f11aa) (w 0x152c063818101f6 0xb842cc898f0f9e 0x27a416385b30b6a 0x1f5c24287c7007a))) (q (q (w 0x2241d283a30736 0x1f9c3c787590116 0x1ce438c86fb0342 0xe5c28187cb0346) (w 0x180e4f087db09c2 0x1ec05380a91135 0x170a302c78f0eb2 0x23563f7863f8a5a)) (q (w 0x22c044852b0b35 0x16cc2da84e313d3 0x27be05282a093d7 0xa824f8c44108b6) (w 0x14b43f789e708c2 0x27ce3f384e30a56 0x27d628485f10b71 0x27c64f889f30fad))))) (q (q (q (q (w 0x117c22b84450c09 0x1f1c3eb84e30a5e 0x27c43ed848308fe 0x6843f3860313d6) (w 0x68c0d286e50d7a 0x3f2301c5030f96 0x1a84323838103ca 0x1ca439786090c1a)) (q (w 0x181616d81810b5a 0x27ae29783a709c5 0x181618a89ef0c09 0x180c3f581a1053a) (w 0xaba4f8c5030f96 0x29422f49f3912e 0x12043eb83a50542 0x1af40d089f10f8e))) (q (q (w 0x12044d887d693e3 0x27e60de84f293ef 0x134a4fdc2c70b59 0x17fc31380650872) (w 0x58413e80d10c76 0xa8c18a837b0702 0x3f407d80a5011e 0x1e3c03d82a70302)) (q (w 0x11aa0b0c03d058e 0x58417845ff872e 0x183435086db0c8e 0x27ec394872f0c12) (w 0x27c43e387cb0fd6 0x180c28181a10fb6 0xd141a184ce82c3 0x4f4269837b0872)))) (q (q (q (w 0x185c369804d02fe 0x17d42fc85f70bf6 0x25422284430006 0x1d6403d845f08ae) (w 0x182435086db0f1e 0x14bc27089fb0e52 0xb7c4fb87d70f9e 0x27c416381610902)) (q (w 0x1b9435e87e70fb6 0x180c3f581a3034a 0x1f3a0b0c5030f96 0x41416f82a313ca) (w 0x41418a89d4820b 0x138405282a10546 0x684244845708b2 0x1af43eb844108da))) (q (q (w 0x180c0b087390e32 0x180c30287ea8913 0x1f2c244887d0f8e 0xaba2fac1a10a06) (w 0xa722fbc0c70672 0x26e22fac1a10bea 0x17b42f245f9858e 0xcdc25f87f30bf7)) (q (w 0x794076837f137a 0x1ca430486a10e72 0x183432380a50bf2 0x1fac16385a90e5e) (w 0x17d40b087e70c06 0x138a0b0c5030f96 0x181629785f98746 0x191c052816112b5)))))) (q (q (q (q (q (w 0xb1c2d4872f0c1a 0xa8c30187eb0bea 0x2ec15141618342 0x6840b087c70c1b) (w 0x77c1bc41618912 0x16743e98339055a 0xb1c0d081050656 0x235416f87cf062a)) (q (w 0x1a8439286110cfe 0xb1c2d487290c12 0x13c43f14105862a 0x178c2a585690913) (w 0xcfc0ef87f30bda 0x6041bd8381066e 0x18fc3f7832b0fa6 0x1a8439286110dda))) (q (q (w 0xb1c2d487290c12 0x58408287c7062a 0x1f2c30187eb0bea 0x1f9c38c87390a06) (w 0x58616d85ac820b 0x412281c54d09e1 0xb8414e45f59302 0x185e44286e68c07)) (q (w 0x224042850f040d 0x1d6614582ae8da7 0x294151832b131d 0x2240c0803d01fa) (w 0x16cc16386410342 0x1f1c17587cb0b6a 0x181c2fa87eb05da 0x185c31f487d820a)))) (q (q (q (w 0xa8a46ac4e3110b 0xddc07e8315014a 0xab40ef81e10302 0x21f43e983390516) (w 0xbb43e587cf0f8e 0x68416382eb05c2 0x181c34f86810c82 0x21f62fa87eb020a)) (q (w 0x3f24c0c1a10541 0x263e0c0803d05aa 0xdda4dec4830f8e 0x60416a80fd03ca) (w 0xc541bbc2bf066e 0x304063829d0f9e 0x1f6c0d082d51372 0x1f2c4c080a5137a))) (q (q (w 0x152c27d848893ab 0x6cc2e685970b72 0x234415f83350a86 0x138c3e7829d0a56) (w 0x182c38b86e913c6 0x116c35d86c10c22 0x3fc3eb8441074a 0x1f6c4ea87c7090a)) (q (w 0x1f4c4c080a5137a 0x22c0448051009e 0x12260d086d30f96 0xe9422d89570b8d) (w 0x13ee24287d70882 0x30406383770f9d 0x13ec3e382d51372 0x26f43f787db0a5a))))) (q (q (q (q (w 0xa7405283150656 0x1b4c3e584890542 0x1bbc2fa87eb10fa 0x41430386410d3e) (w 0x1392082c7e70342 0x18fc39e86090dce 0x4143f387ef0a5a 0x12262a684ee86ef)) (q (w 0xa5c2dc44fb8772 0xee44e584ee8a87 0x1b4c28487e28da7 0x139437186110dda) (w 0x150e08287e70a86 0x150a369c57d0b31 0x150e18a83770be2 0xdec307c60f0d49))) (q (q (w 0x137a43ec7510d4b 0x2fc4dcc0110026 0x166c4f3850908c2 0xddc2a1852b0be2) (w 0x22c044804f0eba 0x137a1bbc31501d6 0x1fbc2f8859b0a12 0x22c044852b0a5a)) (q (w 0x1b0422f45438fce 0x150c27486e90c16 0x1f5c05f80110026 0xddc3ed847f13c2) (w 0x294082804f0eba 0xb642d4437781d6 0x1b9430387270a87 0xddc3f5810509ca)))) (q (q (q (w 0x26f62f685d08c17 0xcfc4e5c18106f5 0x1f6a4f2c2d913ab 0x13bc22083af08fa) (w 0x2fc3f18459013a 0x11842a585690fae 0x1fcc2f689bd0b2e 0x1bb435e86a113ca)) (q (w 0x1ca430886070c12 0x1f4c2a187250e4e 0x14ac29687ef0656 0xc541bb87eb0c16) (w 0x22c044804f0eba 0xdde07580a50fce 0x126a304c5ed0ba5 0x4c04f860b87ea))) (q (q (w 0x118425689e5817e 0x14ac29687ef0bae 0x1ac029804f0eba 0x27c61bb80eb0fce) (w 0x22f44f8810509c9 0x27dc2f887ea93ef 0x27f623084ac93ef 0x1d742ea846113c9)) (q (w 0x27dc0358053009e 0x27f24f2c0eb06ee 0x17544fec053009e 0xdde4fb837713ca) (w 0x13ee28484fb0fc5 0x1f8a4f2c8bd09c9 0x27fe2a589f78ec6 0x4143f789a109c9)))))))) (q (q (q (q (q (q (q (w 0x280e22084589403 0x16e2502c4bf0fe5 0xddc5004a0785d6 0x22f4466437793e2) (w 0x1f1c05d87d713e3 0x28063f5810506ee 0x1f6c22083a511f1 0x2ec3eb8a010906)) (q (w 0x41405283770f8e 0x27a42f887ee86ef 0xb941604a018a5a 0x1fcc4e689f69413) (w 0x1b8c30886ed097e 0x27a42cc84e50a96 0x22c04485b30b6a 0x152c2f049f7820a))) (q (q (w 0x17bc37684ef1417 0x12d43ef4a0d8772 0x14b43f789bd093e 0x184437184e50a56) (w 0x16e428487e3141a 0x27dc08287e70bde 0x14242be859693ef 0x1a42958a010b5e)) (q (w 0x1f9c045808900d6 0x27de4fb8a04941f 0x115a508c49f0929 0x28562208a13874a) (w 0x1f8a50bc44108ad 0x1b8c3088509141a 0x23344fb87d69433 0x13ea4fbc1051432)))) (q (q (q (w 0x1fcc50784e51256 0x13ee08287e713ee 0x17bc4e689ff0b31 0x1bb4502808b0112) (w 0x280427286e30c22 0x27de3f3810509f6 0x2242b1853b0b2d 0x24fc1b449ff8116)) (q (w 0x283e03480670656 0x1c9250cc0a5053d 0x15cc1144a1b8d8e 0x1fcc3e985e30626) (w 0xcdc1a283390fc6 0x14415882af037a 0xc542e24a1d80d2 0x25164a28728943f))) (q (q (w 0x1e4c3ae84d71185 0x286618a8a189187 0x167a510c1bd0f95 0x12ca511c6110e2e) (w 0x8a2512c053009e 0x1a402881970a3e 0x36c07080be944f 0x16a2514c04f0eba)) (q (w 0x1cac3784a2b934a 0x1a0a517c74b145b 0x6f427846838e56 0x25164a285a29463) (w 0x1af630386bd1425 0x2242f885090b31 0x172c2ca4a338116 0x28d604580890b32))))) (q (q (q (q (w 0xc4a51bc48312d9 0x24dc33f4a398a46 0x28ee1c983c6926f 0xbc251ec06b0f26) (w 0x2ec0874a3f8176 0x36c240810c9483 0xb3416c87cf0f8e 0x290e0438085058e)) (q (w 0x23ea522c0b70545 0xce43e948fb8182 0x436173810c948f 0x165a524c8870b49) (w 0x1ce42e04a4b8be6 0x158c2cb4a4d8c0e 0x1cdc2e04a4f8fce 0x294e3768a518c22))) (q (q (w 0x2946376852d14a1 0x221a52ac1bd09e2 0xa7a52bc5a30a56 0x12c252cc0bb143e) (w 0x290252dc053009e 0x21c04282ed090a 0x1f8c4df82bc9483 0x181c376872713f6)) (q (w 0x171439b87390c22 0x152c2f787eb0ad2 0x17343f783150bd2 0x1fac16689128c23) (w 0x1f3c2e687ef062a 0x1722308c5ef0c22 0x26b42d349bf921e 0x67c11449fb859a)))) (q (q (q (w 0x2976185806900a2 0x297452fc5630bd1 0x4a430546118c22 0x287c1884a5d8026) (w 0x2274094849b0a4e 0x1ce43f787930eba 0x1f9a530c7270c0e 0x1ce45308a63934e)) (q (w 0x16943f787270c0e 0x177c46287eb059a 0x12c4308835f0f9e 0x1b72303c053009e) (w 0x289c30446dd8dbe 0x28419582a30622 0x19c3c9848101ca 0x12d43ed4a2786be))) (q (q (w 0x1792513ca2714c3 0x289e51386118c22 0x13bc26983cd01f5 0x1b7c37986db0c8e) (w 0x1ca439787150e56 0x152c0c085ad0e5a 0x191e3e380c10bc2 0x13941458937055d)) (q (w 0x3844f485f50f9e 0x1f8c27b85731186 0x17942f083370c8e 0x11fc3f58a430bda) (w 0x289c3e98a610902 0x152c2cb44f78182 0x191e25c87f28beb 0x152c4d944f789ee)))))) (q (q (q (q (q (w 0x1f6c23e85e1075e 0x1cb438a86f3096a 0x12e43f985ed0b46 0x24de0c084d28dbf) (w 0x1b7c3f5847f14c1 0x12b425889fd09ee 0x13de3ef804f00a6 0x19236fc8eb0b45)) (q (w 0x32c15646278c4e 0x1af439340cb855e 0x240422b46bd8b46 0xcfc2ee4901874a) (w 0x168c4b884569367 0x27a651084f092e3 0xf4a4fec3370579 0x7aa356c7150d5a))) (q (q (w 0x296a510c1bd007a 0x15343f34a278be2 0x165c519853b0fc6 0x28ce04580890a96) (w 0x1f7a4f4c50f13d1 0x283c2e94a618972 0x17942db85e10afe 0x13dc5138a610fe6)) (q (w 0xcac1b44a0f94b6 0x165c29d87e6944f 0x22c044854b0a9a 0x11dc1dc87da94c3) (w 0x1bcc2778a65875e 0x13dc2d1872d0e2a 0x17842a58a0f0fd6 0x1f8c3ef84b90fe6)))) (q (q (q (w 0x1f7c2f6864689ef 0x1bb227bc4f714b6 0x22e436646ed91c2 0x283e2b485e091c3) (w 0x13dc3238a678bda 0x5a27bca5b0fbe 0x191e15183930332 0x1e4c07280a10619)) (q (w 0xcdc2ee4a5b80ce 0x29ae1d283d094d3 0x1fca536c3a508bd 0xd143e74a6f868a) (w 0xcdc3088a4694e3 0x67c44e82288c23 0x18463088a6e948f 0x29be48f86070fa5))) (q (q (w 0x1c9c39d87390bc2 0x182a539c7ef0b46 0x298a53ac0130142 0x1ce45398a638ac6) (w 0x1fbc2d187270e76 0xabc2ce890094e7 0x29de06087cf059a 0x29dc1af89ed1311)) (q (w 0x19fc27783af08fa 0x1c9438a87470de6 0xcdc2a585a30e5a 0x1f5c2f285e10fc6) (w 0x127c2f689ff14ce 0x19c035805314e6 0x123423b49ed89ee 0x36c27b849f0b42))))) (q (q (q (q (w 0x23ac2d44a738fb6 0x1f8c3f98a6105b2 0x23ac2e6864691d7 0x1f1c53983af1186) (w 0x1e4c0708a2901b6 0x127c3ed89ed0eba 0x13fc51a464789ee 0x23ae51e84ff89f2)) (q (w 0x191e3ed864708fa 0x273c3f384db078d 0x1d2c3f1879300d6 0x28d62d187290e56) (w 0x23c61a282cd11e1 0x27b427f8a350fe5 0x1a1e3538686946b 0x1f8c3f98a6112a1))) (q (q (w 0x227406a8a5a947b 0xabc3f3828b0fa6 0x1d1c3a5867f139e 0x169c39487250e56) (w 0x28f42e68371059a 0x19c3ae87930fc6 0x11f40608a7100d2 0x27b43f987cf146a)) (q (w 0x144c52e88c2947b 0x99414589990fa6 0x19fc2ee82b3055e 0x1c9439587470e96) (w 0x1ac02985a70e52 0xb34276878f00f6 0x11f40608a71147a 0x1fcc32387cf146a)))) (q (q (q (w 0x1ee27b87db13da 0x17ca323c9050565 0x14b43f3478f8b42 0x22429585970ac2) (w 0x148c18545618116 0x177419b891f0fa6 0xc542cb857d0a96 0x17042e2852b0ac2)) (q (w 0x1cec39587390e96 0x1ac2d387270e52 0x1fbc045808900d2 0x291a291c9ed0fe6) (w 0x1a4028875d0f26 0x27b43c785228ac3 0x14c52184b28a47 0x1f6c03d8523009e))) (q (q (w 0x148e39586aa80f7 0x1e4c03588c31475 0x22741c9860a8afb 0x11dc070857c8d57) (w 0x14c259847f1196 0x1f6c03d87eb009e 0x1ca6293849a8afb 0xaba3c7ca5d0626)) (q (w 0xc6c145837b1266 0x604165878f0fa6 0x19c035805306e2 0x1fbc3e785d900d2) (w 0x241623c80a10182 0xcdc1a7878f0fa5 0x1f3c0358053120a 0xda23c7c4790142))))))) (q (q (q (q (q (q (w 0x14842f485e10c0e 0x1e3c3f98a750936 0x29043e380e50142 0x19c3c9806b00a6) (w 0x1f6c23c857d00d2 0x13dc512807b0fd6 0x14c23f84b28afb 0x1ec3f587db009e)) (q (w 0x4c1e3457d8afa 0x392303c79300d6 0x19c3c9860705da 0x11e423b85bb09fe) (w 0x1f6c03d87eb0afa 0x1ec3f5857d0be2 0x1aac185812a89ff 0x1e4c03580530ac2))) (q (q (w 0x1586033804f0eba 0xa7a303c72b0c85 0x17342b08643856e 0x15f423b849f1452) (w 0x13dc23c84ff01c2 0x1fac27f893f0fb6 0x23ac2be44ff80f6 0xb84195829e8ac3)) (q (w 0x39405f86ab9312 0x1ac0298a7507ea 0x19c027875d0f26 0xaba3c7c47d0906) (w 0x1b0422b859d0596 0x1ba43a387150cfe 0x24cc50e467f8dc6 0x1f2c0c0837b0516)))) (q (q (q (w 0xcac16382eb0fa6 0xa8c15083150b9a 0x13fc24187c70afa 0x1fac2b0847d0182) (w 0x23340d087db00f6 0x1f3c4f086110cfe 0x137407080a1013a 0x1f5c3ae8793113a)) (q (w 0x13fc24187c7093e 0x1fac2b0847d0182 0x13dc3ed857d00f6 0x2fc1ca86aa8c23) (w 0x184453a878f01ca 0x1d743c9806b00a6 0x15f424f8067009e 0x158423e84ff0906))) (q (q (w 0x1f6c03d87eb09ee 0x13ec4e68a04809f 0x1cac373407b809e 0x16dc2f78a0489f7) (w 0x1ee284807b009e 0x1ea27fc72b0d7d 0x2314502407b89aa 0x14ac2e045618a96)) (q (w 0x1fcc53188c48afb 0x1bbc39d8739097e 0x1f8c1dc856109de 0x158603d804f0fde) (w 0x1f8c1d288a91419 0x1f5c027844100f6 0x1ee27b8561093e 0x1ee03d8a05009d))))) (q (q (q (q (w 0x1af22b0c35f0589 0x19fe3eb86118882 0x1faa355c96908ad 0x13dc24f807b0cfe) (w 0x1c3c31e44f7809e 0x33603280cd0c52 0x11aa33fc7330e11 0x138a35fc0250052)) (q (w 0x1ba627786e79256 0x188a384c38d07e9 0x5c423e46238e66 0x1e3e19585d48e73) (w 0xb843e58a210f9d 0x1b9439d866505d6 0x278408287c709d2 0x16e42db82c70906))) (q (q (w 0x17bc2b4857f0fc6 0x27fc4de85e10a56 0x1f2e2f7846d009e 0x1f4e21f840d0ba1) (w 0x1f4a44ec47f08cd 0xe9435545818b02 0x1f4e2218a128d57 0x22a6012802908d1)) (q (w 0x23ae2b883610bc5 0x11f2482c0391291 0x5c44608a671476 0x1d1c38b89e29293) (w 0x166c19882888e2f 0x252403c47478c12 0x281a4a4c8c10f96 0x68415149698a1e)))) (q (q (q (w 0x27862b888c49333 0x1c642cf49499292 0xe9422188f68e33 0x17bc4a485e491ef) (w 0x1e9c29589b09293 0x1bc2db847f0e8e 0x1b943e588c10b02 0x6f427886ef0e76)) (q (w 0x23443cf89690f36 0x25243d980370072 0x17bc2f1854b14ce 0x1b9619c82ac8b03) (w 0x278e16487478516 0x15fc304832b0f46 0x1bcc38a86850b02 0x6f42f1854b09e2))) (q (q (w 0x1e7c2f789690f36 0x1ecc01b803911a2 0xa8a2c0ca671292 0x53c3ab800d0362) (w 0x1754304854711ba 0x23444b48581144e 0xe4036806f0eae 0x17bc3e58949006e)) (q (w 0x103e207843e8b03 0x2fa379c31b1071 0x1f2e150829d029a 0x16a4a4c5ef0b6d) (w 0x1bc24f6c4a9094e 0x1cc1b548d791ae 0x102402d436b86da 0x125c24a82510286)))))) (q (q (q (q (q (w 0x102624f85d506db 0x27fe145834f05f9 0x1bc639586f109e1 0x210a503c1cf0579) (w 0x152c2f44a0d8892 0x15ce2b985e8943b 0xc2a510c2410615 0x66c1854a258452)) (q (w 0x276e4ed80028337 0x187a34bc69700c9 0xab230fc04d0dae 0x132513c26704ca) (w 0x1cd430c85350a6e 0x28a612282288c33 0xc2a311c62300c9 0x14fc02d4a35843e))) (q (q (w 0x11244204a3b8a7a 0x1bee39d86fa947b 0x1bfa4dfc9bf0b4d 0x10b42cd46ff8e2a) (w 0x6bc114442d8b26 0x274c2834a418356 0xacc15781b30b3a 0x1c26202870893a7)) (q (w 0xeaa0d8c0270361 0xe40ec43ab8052 0x76e01c81da83b3 0x3a20c1c0870305) (w 0xe40eb40e9806e 0x39e01b80e683af 0x95a072c03701c9 0xd40204257845a)))) (q (q (q (w 0x61604381848083 0x2fa144c0890511 0x22c21f40bf804a 0x10e01a8042887f) (w 0xf1a1d6c0290759 0xec1e243c78076 0x103e045840e878b 0xfa055c01d0155)) (q (w 0xc40e2403f8036 0x34601780d0838b 0x2b20d3c01f034d 0x20414040ad803a) (w 0x33e01780ce8503 0xa446c0311119 0x180400145fd8bfa 0x180630e804c8007))) (q (q (w 0x13230dc61b0099 0x18a4032404d8c42 0x19631580648c3b 0x64a09fc651027d) (w 0x19540c946218cae 0x64e32981928c53 0xa5211ec6730479 0x1c742cf42958cfa)) (q (w 0x194638d859e8c57 0x167a329c71f0b3d 0x1c5411e459f8e42 0x19263538648847b) (w 0x188232ac6a70d21 0x1cec34546218d4e 0x19ce39d86d08caf 0x1c620c9c73b0325))))) (q (q (q (q (w 0x1cac314467d8e76 0x194639586508c53 0x19aa31bc7330c6d 0x1cd4318466b8e66) (w 0x196e39a865a8c63 0x1ad2336c7350cd9 0x1cd4381468b8e6a 0x185639186148d23)) (q (w 0x18ea319c7230c65 0x1c8c32e463b8e46 0x17f639185fc8cbb 0x1802001c70f0005) (w 0x1c3c30e46018e1e 0x19636b80648c3b 0x5a026c69b0099 0x1c400b4037806e))) (q (q (w 0x1a6e3a9801680e3 0x5a015c02b002d 0xe400b4035806a 0xee01d80168073) (w 0x5a036c06d002d 0x1e4400b406f80de 0x1ad63c980168d4f 0x5a368c7af002d)) (q (w 0x1e6c00b46d78f46 0x1c3e3d980168e07 0x5a38ac797002d 0x1f0c00b47198f6e) (w 0x1c763dd80168e37 0x5a38fc7bf002d 0x1e9c00b47218f3e 0x5e3d580168e47)))) (q (q (q (w 0x1e2005c00b00f1 0x3c03c400d801a 0x1e63ab8078801f 0xfe03e802d007d) (w 0x10a020c0230081 0x6434d40438046 0xae3aa802a8d37 0x1a9a01ac0230069)) (q (w 0x1d7435a46a78eb6 0x1e63ae80788d6b 0x1b5a368c7790da1 0x1d9438146d78eda) (w 0x1c3e3be870e8e07 0x1c6238ac7610e29 0x1e3438d47198f02 0x1c763c2871c8e37))) (q (q (w 0x1c8238fc7890e3d 0x1dc439147218ed2 0x5e3ba80168e47 0x1392395c07b13cd) (w 0x24cc1bc4733834a 0xce416481bd055a 0xb541c047358516 0x9340d8473b8302)) (q (w 0x2dc3a9c2a1053e 0x38415f47578022 0xb5416487f68ebb 0x202c16587f48ef3) (w 0x21402147818ef2 0x9c01282a08087 0x21ac4fc882e8f13 0x14b42714791903a))))))))) (q (q (q (q (q (q (q (q (w 0x1e5e29688708f27 0x1e6e01d803708f5 0x1fd23cfc52d1051 0x1fda3d1c2d305a2) (w 0x1e8e3d1880b05b6 0x1e9e19c831b06f1 0xab23d5c2190a51 0x12d443147af8516)) (q (w 0x213a3dbc8590f67 0x1efe25c87bb897e 0x18c405547b78f6e 0x12d442046319112) (w 0x12d441947c39086 0x290e33e872693cf 0x189a523c3a708ad 0x14c43994a5b8c76))) (q (q (w 0x8f6298823c94c3 0x3c005800d0da1 0xce441747df8fbe 0x29c617385ba94c7) (w 0x82c11e4a73890a 0x8f60d2831704fe 0x228a53ac5090b71 0xaba1a9c35306a2)) (q (w 0x10e44514a77869e 0x29ee0a884ac94f3 0xafa53ec1bd0a05 0x6dc4454a7f81b6) (w 0x113c33e4a818376 0x2a1606d84789507 0xf44e24a878902 0x1f843d888a2938b)))) (q (q (q (w 0x2a2e23f85b69513 0x2a3629c804d0e0d 0x232a547c4510bf9 0x111c44f4a918182) (w 0x13fc22b4a93888a 0x11542734a95874a 0x2a5e2aa85dc88ab 0x127c2e886bf0811)) (q (w 0x1afe2a085d28813 0xdb62ea836d0ba1 0x189609a82610c49 0xe254cc03d07ad) (w 0x194254dc00f0016 0xe942754a9d888a 0x2a8627f8a14953f 0xabc5138a5b019d))) (q (q (w 0x296c04b82fc94b7 0x11141ce84569547 0x26d41d3845e873b 0x44417e4aa58c46) (w 0x9940f34aa7862a 0x44424b4aa984ba 0x1f404081ee9557 0x74c1e18a9a955b)) (q (w 0x29c62418a70955f 0x11e2558c44110b1 0x2ace34082af0182 0x189c2fe839d1369) (w 0x111c4ed439d8c46 0xe941e94ab5888a 0x2ae605480fc956f 0x2a1255dc293113d))))) (q (q (q (q (w 0x14dc4da4abd8906 0x2b063278118957f 0x7400d80ef01f1 0x11fc24287fc81df) (w 0x2b0e21c888881f3 0xbf2562c54d10cd 0x1c72563c6810cae 0x343814ac9801a)) (q (w 0x10e41da83d49597 0x57404b8118876b 0x2b3618d89ca82bb 0x247a567c403087d) (w 0x6f444c4ad1921a 0xc7429b85c29133 0xbfc149811895a7 0xcfc5664ad585f6))) (q (q (w 0x29de1458a7695af 0x1eba56cc5370e65 0x225e0de85a5112e 0x43606d84830219) (w 0x2b3256dc90d1565 0x1a0256ec7430c1e 0x12042334adf921a 0x2b8e04780ce95c3)) (q (w 0xeaa30ac6150c35 0x13c2572c38d080a 0x6f43d741b7836e 0xb540c0837e95cf) (w 0x2bae18f85c495d3 0x16f2576c2d515ad 0xbc2394aef8a12 0x22c43154af18066)))) (q (q (q (w 0x2bd601e8ab695e7 0x194a57bc441101d 0x19543a146c38d86 0x62c11782128cab) (w 0x2be6225867c8427 0x2bee041807d07ad 0x2bf6006800f006d 0xec622583b108e5)) (q (w 0x108c57fc1651111 0x135c26c87189603 0x2c160b680e49607 0x69a583c47f08ed) (w 0xaf232fc61f0cbe 0x6cc4fe4b0985c2 0xd9c0734b0b8bba 0x13cc0d982bd0582))) (q (q (w 0x2bcc2714b0d88da 0x2c3e1af830a95e7 0x2c46191817b0701 0xc34188826f1451) (w 0x97c0c682109453 0xc34121831284bf 0x2c5633e86809627 0x2c5e198833300b5)) (q (w 0xef61dd83bd1115 0x7b407d83730565 0x1b3c48e86490d0e 0xee401e89d10d9a) (w 0x13ca1b9c1bd018e 0xa8a366c47311c2 0x2ec14f46cf862a 0x14dc19085c891c3)))))) (q (q (q (q (q (w 0x22a623f88a88b93 0x226a4e8ca230e6d 0x1e258cc3a70742 0x5a40c14b1b8ade) (w 0x1d8258ec10f0216 0x3640c14b1f85da 0x17d2590c10f0216 0x13c4295827b086e)) (q (w 0x22e427181ed07ae 0x1a1449d891d12f6 0x17d60de87af0d02 0x2a4c591c659034d) (w 0x2c6e2b88b1a964b 0x150a593c3c708f9 0x6041bd86a11262 0x2cae2d3871c9653))) (q (q (w 0xab2596c4491105 0x60438a4b2f868a 0x2cce24f846a9663 0x289e1aa8a270bb9) (w 0x280a59ac31b0b85 0x4e45014b37827a 0xde259bcb3706f6 0xac259cc37f0276)) (q (w 0x26742e24b3b8d0e 0xf8259fc315167b 0x14b44df43e1870e 0x2d0e29a85c09683) (w 0x2cca34ac6010d29 0x11ca014c029004a 0x3141574b339436 0x24408b4b4586ae)))) (q (q (q (w 0xd5c0b182ae968f 0x2d262a9862286af 0x16aa5a5cab51111 0xe842fe490f921e) (w 0x3a60b480e8969b 0x5a611183610625 0xfa5a7c27706e1 0x88c18946158c2a)) (q (w 0x2d4e240847896a3 0x2cc25aac44308b1 0xc541bd81730212 0x1c00280270546) (w 0x30401280230012 0x1c52011c769055e 0xa8c17683151396 0x1a7a0b9c7850542))) (q (q (w 0x17c44a1490b9216 0x14485871f1663 0x6f43be8009000e 0xa8c17583150e06) (w 0x1c00280270542 0x1da415680250012 0x1a844988b2b0046 0x2400380050046)) (q (w 0x1cc42d281728047 0x8c34186870d42 0x240038005004e 0xb1c3c44023804a) (w 0x1792011c02302e7 0x16943c28b2b8bde 0xcdc0b9873d1262 0x1da401183450f1a))))) (q (q (q (q (w 0xa8c195871f143e 0x9c01183390dae 0x940048007000a 0xe8422b40238ed2) (w 0x2d6636785c496af 0x2caa5adc025004e 0x1c540c0837b066e 0xa8415182ed062a)) (q (w 0x24c430785a50f0a 0x9c5ad873d0e86 0x240038173004a 0xcac1514b5d800a) (w 0x2d86012802716bf 0x1b5c5b08b5d0e3d 0x243b480230516 0x2c7a5aec005000e))) (q (q (w 0x16941bd87850302 0x1cf43a189310c1e 0xa8415183150b8a 0x9c5ae878d068a) (w 0x2d8438f8173004a 0x1da4011828b0dae 0x8e00280070012 0x245c58fc33706f5)) (q (w 0x160438f81811216 0xc5401185b302e6 0xa8417687150546 0x140038025004e) (w 0xcdc48b4b5d8012 0x1a0c36589d296c7 0x2d9618a89ca93a7 0x274c5b3c6a10546)))) (q (q (q (w 0x1c5406385b316c6 0x24002800705da 0x16d42b48b5d0eea 0x8c01280270542) (w 0x2d9a4e9c76902e6 0x1c5406382b30d06 0x1c0c0de817305da 0x9401382a105d6)) (q (w 0x1c4e9870f0ed2 0xdea4e9c009000a 0x2d8e0c08b5d9216 0x274c00b85810e3e) (w 0x1c54151831502e6 0x9401382a105da 0x274e0048005000e 0x16cc4e983370bc9))) (q (q (w 0x8c01280270542 0xc540b98b6293a7 0xa8417687150546 0x140038025004e) (w 0x2d8e3b483450012 0x30c05481b91251 0x1ebc1ab82fd125a 0x195c47680fb01fa)) (q (w 0x1a7c34e86070d06 0x60401e89d50d42 0x1d6c3aa88a90ee2 0xbac381831502e6) (w 0xd1415082ed0e2a 0xcac3b687690516 0x1c0048b630e3e 0x9401382a3000a))))))) (q (q (q (q (q (q (w 0x1a7425f87748d3b 0x2d6a34ec9d30f1a 0x1c7c2d58727121a 0x1b5c5b0869d0e3a) (w 0x2400387690672 0x6241564771800a 0x9401386ce9153 0xab40c485fc9253)) (q (w 0x111c22284550c36 0x117c22b81390b3a 0x1d6c3aa8019074a 0x225439388f51276) (w 0x183c494837b0e4a 0x1dc43b485a70e62 0x1434e871d02e6 0x1dd209cc009000e))) (q (q (w 0x78c1788b53076a 0x188c33b828103ba 0x1d5400c89b51142 0x9c150869d0eb6) (w 0xbc40818179004a 0x8c12c828103ba 0x9401382a10d3a 0x640bf88a10cee)) (q (w 0x2d8438f40238eb6 0x1dc43d786d70b8a 0x1c9444a8727121a 0x1a7438e81730b4e) (w 0x1da40048007000a 0x4e40118722876b 0xdec1bc872d12f6 0x1dc42d387310c1e)))) (q (q (q (w 0x1c7449483b502e6 0x2400380050d3a 0x1c5407682ae8047 0xa843b682e90516) (w 0x1c7c0f18b610eca 0xe8c1ff853507ae 0x9401383b50046 0x1c9444a872d12f6)) (q (w 0x24a41bc823506f6 0x1c742d387310c1e 0x2400380050d3a 0x3b60b987710ed2) (w 0x24ec09cc23109c9 0x1cc430783790e4e 0x3b40b987710b4e 0x1434e871d1252))) (q (q (w 0x8a1dac009000e 0x24ec07683b50bf2 0x1a7438e85a70e4e 0x5cc0048007000a) (w 0xa3c223867c8047 0x98c12c837881db 0x1a760ec82c4876b 0x1d9618a83371395)) (q (w 0x7623b4c90d0d3d 0xd7c2f4477184e6 0x17a42c185e49397 0x2d4e2ba85e893a7) (w 0xf4a5adc3491145 0xe6c2734b638766 0x10dc13d859496cf 0x2dae2a685dc96d3))))) (q (q (q (q (w 0x1a725b6c0e30589 0x8c003807301c6 0x2dbe19185c48d3b 0x17a25b1c03d16c5) (w 0xdec19b869d1636 0x1cc430784ed0302 0x1c7416f87150b46 0x143c4802305c2)) (q (w 0x5cc4948009000e 0x2dc649489d49637 0x183c5b88b1b0f19 0x1c7438a85a30e62) (w 0x5cc3b682e105be 0x2400380050f12 0x36c5934b718046 0x2c425b9c0230012))) (q (q (w 0x14d407d88a103c6 0xb144cf80c10a6e 0x13bc2ee81b31602 0x23b449a860f09e2) (w 0x1c9439787311172 0x1c7438f85a30e5a 0x1c540c082e116c2 0x6403c825516e6)) (q (w 0x1e240b9875b0eaa 0x2400380050e06 0x2c6c3c68b710046 0x186203cc4ed0d3a) (w 0x2c040f1899f1622 0x13bc2ee80fb0376 0x23b449a860f09e2 0x1c9439787311172)))) (q (q (q (w 0x1c7438f85a30e5a 0x1c540c082e116c2 0x76416280c101b6 0x1d5400c807900ee) (w 0x13b43c481730eb6 0x2400380050e06 0x2c6c3c68b710046 0x16b4170878480f3)) (q (w 0xebc27788b90e5a 0x5cc03c82b708fa 0x228a03cc0230f12 0x171426283ff0646) (w 0x1b7426985c10b92 0x604393872f121a 0x1c7438a871f0b46 0x1417082df16c2))) (q (q (w 0x1d5400480070032 0x155c3c480230eb6 0x1e345b880790ab2 0xee457a40199636) (w 0x9fc0d281e680f3 0x1e2416f80228c33 0x9f434b83588d3b 0x12fc260873b06f6)) (q (w 0xa8c48f841d062a 0x9c38a818109a6 0xa9c3ad8755004a 0x1438181730046) (w 0x1c7c16f8009000e 0x183c25a86d10052 0x1cbc398890d0dba 0x8c38e85a30e4e)))))) (q (q (q (q (q (w 0x1c8c00c87750f12 0xb840028009000e 0x8a014c7890046 0x1c5234bc78905c2) (w 0x1cb44bd869d00f2 0xa434b871d0b46 0x2400380050e06 0x8c16e80190eea)) (q (w 0x5b407340198f12 0xb84489871c8053 0x1c00287890046 0x1438f81730012) (w 0x9c3678009000e 0x1d944dd4079804a 0x183c00c877d0ad2 0xb8438e85ad0e62))) (q (q (w 0x1c00287890046 0x9c15181730012 0xcfc3c68079004a 0x16b4398860f06f6) (w 0x1c00282e10e3a 0x1db449481730012 0x1e24011807916c2 0xb7c3b040058302)) (q (w 0x160118789000a 0x3da003c0e3057d 0x68c44d4009818e 0x3da011c1a50033) (w 0x2aa4278402582b6 0x1ccc00c40278376 0xb740d8401989ca 0xa8c17581b080f3)))) (q (q (q (w 0x107457f4173853e 0x1a5e0a2812c834b 0x4aa34ec241044d 0xb6459447558286) (w 0x1d8623f879a8eb7 0x1d823b2c40507e5 0x290c2d14761800a 0x1dd61d5846a8edb)) (q (w 0xc3a3bec4130755 0x2292187c151028a 0x142a04785800a 0x16e002805a8a83) (w 0x23723c4c005114d 0x144ca478d800a 0x1f2e00287ca914b 0x27b2453c0051475))) (q (q (w 0x1401d48dd800a 0x1e6e002879a8077 0x1c201cc0050071 0x1401b4071800a) (w 0x1b6002806c806f 0x2a6a037c00500dd 0x145574929800a 0xdb6002836c932b)) (q (w 0x2bf235fc0050d7d 0x1458b49bb800a 0x21445738832800b 0x28ee0b880e693db) (w 0x34007800b0e29 0x2f409647158f8e 0xa342fe4a9b816e 0x7c2754aaf81da))))) (q (q (q (q (w 0x1b9441644eb8042 0x97444446e5907a 0x2b9e2ee892d02b6 0x34005800f0e41) (w 0x14d42fc4af58f9e 0x2a3e2278a8e8bf3 0x2bf620a815100b5 0x23ca57fc47f08c9)) (q (w 0xca402d450d8a1a 0x2c5e14e8b11864e 0xafa58dc013017d 0xc2a594c2c10ee2) (w 0xb942dc4b618656 0xc6c40f4b718a1e 0x2dd605d846696e7 0xa525bbc52b0b29))) (q (q (w 0xe3c3be42958006 0x2de61c783aa8efb 0x293a5bdc59d08b1 0x22c044852b0a5a) (w 0x17825bec9a3149f 0x1fbc2bfc5d10afe 0x2de423287d716fa 0x2df62db807b00a6)) (q (w 0x28cc2958a650dd1 0x250c3f1807b0ba2 0x27a2519cb7d0fe6 0xb843e7834511ae) (w 0x268c29585970a96 0x1f5c1d28a330fde 0x250c3f18b7908ca 0x1ec045808900a6)))) (q (q (q (w 0x2df43f985b70b76 0x76e0ed82009287 0x1ad24f4c1290931 0xfd424b84dd0142) (w 0x12e44d783930fbe 0x12fc3ed847708f2 0x1a4033806b00a6 0x27060d089c09467)) (q (w 0x1ec2f78a330fe5 0x2dc35a49439286 0x2de42354a6589ba 0x137426d86b496fb) (w 0x11ac5bfc377016e 0x2e0e4d787f29703 0x135c28489cd07ea 0x1ec035805309aa))) (q (q (w 0x17c42c086d2939b 0x1f9c50089a30fde 0x22c044806900d6 0x14845c146d3939a) (w 0x1fba290c07b0ac6 0x2806295853b1346 0x22436985210b2a 0x14ac4cd46d38116)) (q (w 0x2e0e04580890b2a 0x11045c185631409 0x250c36987db13ee 0x148450085968da7) (w 0x250c2d7808b0112 0xf644d740898da6 0x16043f9854d0a2e 0x144029852b0a92)))))))) (q (q (q (q (q (q (q (w 0x1f9c4e687e300f6 0x22e29689a280a3 0x1be4028872b0fde 0x27dc46687db0dc6) (w 0x250c04487e7020a 0x2dfc5be40518fae 0x250c03d805300a2 0x14b453287e680a3)) (q (w 0x2dc235407b89c6 0x14865c084648113 0x2792369c0bb0915 0x1fac3f381050a5a) (w 0x2d543ef472b80a2 0x27c05b84970fae 0x1a4033806b014a 0x1c9c49d88cc80cf))) (q (q (w 0x1444f887ea80d3 0x250c0d08b589287 0x1c9c47a8067121a 0x1f5c02887eb0b46) (w 0x250e26d84dd0d6a 0x1ad4029806716fa 0x1c9c47a84db09ba 0x1443f5872b0b46)) (q (w 0x1cae06a8b2680cf 0x170429689430fcd 0x19c233890d135f 0x23fe02887eb11fe) (w 0x13ec4e6c52d09c9 0x17144a1873d0fce 0xa7c15083150342 0x19c23388ff058e)))) (q (q (q (w 0x25f439e89ae8fcf 0x23fe02887eb08a6 0xe3c1cb807b0fcd 0x19c47f87d708ca) (w 0x19e02887eb117a 0x19c2df8a6f149d 0x1f9e094831080f7 0x1c9c486807b0b81)) (q (w 0x13c25f85a30fe6 0x13e02887eb00ce 0x1482033c17506f5 0x2de402787ef09ee) (w 0x236c2d1405380a6 0xb140fa82be80f7 0x148611a837883eb 0x14c3eb86110fb5))) (q (q (w 0x1ad23edc0510fd6 0x123426e84db0e56 0x14c028806b020a 0xf1a35ac7db09da) (w 0x1ad423b472b8726 0x1c9c49d88cd0e56 0x14c3eb806b0b46 0x1f6c02887eb09da)) (q (w 0xa8404e87ca80d7 0x144075848c8d6b 0x34c3e747db80a6 0x21416382cd020e) (w 0x230c02887eb010e 0x169a042c06b0fc6 0x1f5c02887eb00d2 0xddc042810500a6))))) (q (q (q (q (w 0x1f1c03587e309aa 0x299c3f940518fb6 0x13c3f784f71466 0x13e028806b0fc6) (w 0xde2028c3f10929 0x6840f540538642 0x1ae2ac85dc80d3 0x2a5439e4085868e)) (q (w 0x4162208970810f 0xa021bbc2cd0565 0x14ec2e844f7931a 0x1f3e1c883c68f8f) (w 0x13c23ebc27d0c45 0xd140de87db91ae 0x1fae16b85a48fc7 0x13923f7c1950361))) (q (q (w 0x1fce296863f1382 0xa02461c2df057d 0xffc26948db8466 0x8d411d838091ff) (w 0x26be1d389709287 0x138a4e0c48515dd 0x6844f249f79276 0x177413184f09403)) (q (w 0xcdc5844a058ab2 0x293e0c484e49467 0x299600881950f95 0xdec1c0825b0501) (w 0x2a5619c875894df 0xc925acc1c90579 0xcac2eb46958d2a 0x2dfe0cb81b096fb)))) (q (q (q (w 0xa825c0cb3b0ded 0x2e1605d8b8385d2 0x1f2c35a80111651 0x36c16f82c0970f) (w 0x2e2e1a787ae9713 0x2412494c00d1251 0x2840144905809e 0x2c007870e8053)) (q (w 0x2c0a5c6c04f001a 0x2845824b0389aa 0x1a760cb869c960b 0x2c023e7c42f0f9d) (w 0x20c0d24b018066 0x2a263bd8a88834b 0xef2540c0311501 0xb241b943bd8066))) (q (q (w 0x8e00f802286e7 0x12ae2558057095d 0x12be027814100b5 0x2e3e296856310a5) (w 0x9d4494c04f1251 0x3c005871e84eb 0x17825c8c04f001a 0x73415e4b938aea)) (q (w 0x13c00589ba972b 0xb2c19c8acc972f 0x2e6e050812a9733 0x4aa5cec0550965) (w 0x2e7e24d8495028a 0x11045d0c9d10b81 0x2e9620383f49747 0x1ba25d3c28b1741)))))) (q (q (q (q (q (w 0x1f8a5d4c3a50772 0x243459a4bab8a9a 0x2ebe1d286e8975b 0x2cd20e5c1cb0405) (w 0x45a5d8c9b312ca 0x10a4567409b8136 0x14ac21b8590822f 0x1cf427f8a169767)) (q (w 0x37e06f806c976b 0x16a4220828b1485 0x2ede2b785e09487 0x2d1e248815f168d) (w 0x1c9a5dcc27b0409 0x7040d34bbb95a2 0x5bc24b4bbd837a 0x2f060908310977f))) (q (q (w 0x1af25cdc16d1735 0x15ec2f44bc38886 0x2f1e00980e6978b 0x1435f4bc9878a) (w 0x2f2e02784a3094a 0x13745e6c26f044d 0x158c29485e3179f 0x2f3e5e7852897a3)) (q (w 0x34005800f0dad 0x10e41ea4bd3809e 0x9c42f443b7876e 0x3925eac3610616) (w 0x2f6623c8bd7813a 0x12545edc1451735 0x10c45eec49b08fa 0x13c0078aca97bf)))) (q (q (q (w 0x2b5c3b48b349597 0x2f8e0a8833497c3 0x23841508be5849a 0x2c460278b1097cf) (w 0xb345f4cbbb0b49 0x104c20a846a97d7 0x13c0078ac88827 0x2fb612782a29593)) (q (w 0x2fbe02780050ba6 0x189a5f8c2e314fd 0x2f9a089c61b0226 0x119a5f3c2df0176) (w 0x2fce05d814b8296 0x16a5fac48108d1 0x2fde02784a1093a 0x141a5fcc53b0a51))) (q (q (w 0x2c007800d0076 0x22325fdc04f1252 0x1a5a5fec445088e 0x1a5e188830b02de) (w 0x15023c2c04f0f09 0x13c02d4541809e 0x106027804080b7 0x1e323c4c04f0f11)) (q (w 0x13c452478d809e 0x229e02788a6914b 0x3a46ec04f11b9 0x13c005400f809e) (w 0x36027800c8017 0x10224cac04f1329 0x13c1b64409809e 0x1afe02786be86db))))) (q (q (q (q (w 0x124ddc04f1375 0x13c58b4005809e 0x13e0278afc962f 0x2bf62b285670015) (w 0x26ca5e6c3091799 0x86c1854bff91de 0x4b402d816f065a 0xa340da8b2e9803)) (q (w 0x8ec2904c038592 0x177449689968a43 0x301616b8810932f 0x1e3c603c58716f9) (w 0xa7451f82a29813 0xcbc196805a947f 0x302e2a28004865f 0x226a606c5d50ba2))) (q (q (w 0xa44149831f063a 0x1218ec30105fe 0xc7e2e985d1094e 0xe2452c8a51816) (w 0xb644014c0f8392 0xb6416687f69823 0x305617285bc9827 0x16a51ac32d1469)) (q (w 0x125c24a812107d6 0x16342c38252982f 0x306e0e782c09833 0x307614f80b90f19) (w 0x307260fc32b16fa 0x2ccc2d145cf8b9e 0x15545a44b338882 0x2fc02a81b09693)))) (q (q (q (w 0xda610c7cb183b 0x2e52611c4d909ae 0x15bc4dd4c2585ba 0x242c56649bb8ae2) (w 0x23c068490b8636 0x7544ca847c984f 0x2fec27c847c9853 0x2c00680169857)) (q (w 0x2c01d4c2d801e 0x281a617c3c10786 0x141423e4c3185ba 0x92c1444c3381c6) (w 0x11f2125c5990b22 0x5ec55c4c3581c2 0x275c13f81ee9573 0x2c007871a83df))) (q (q (w 0x30e60708c22986f 0x11f25b6c36716d9 0x3a61dc00f077e 0x29ba61ec36506ce) (w 0x195417e4c3f8cf6 0x31062f688a48cab 0x310e26c84d70e41 0x11f2622c143025d)) (q (w 0x2ec5fa4c4781aa 0xd6634c835897eb 0x18560bf81810c29 0x1434cc1af0549) (w 0x2ec233841111ba 0x2dd2624c48117ea 0xa4c5114c4b8902 0x72e0d581ca989b))))))) (q (q (q (q (q (q (w 0x313e19885470ba5 0x13c261bc00d186d 0x314e0dd8c518aa2 0x5de0bb816301f5) (w 0xd2e1a5834d1111 0x194a1a6c6ed09e1 0xee422083d10d5e 0x5c40b6831287a3)) (q (w 0x1bb65888bc08ca7 0x2fa375c60f0dd5 0x2f0614e82a305d2 0x213262ac4bf10a9) (w 0x214262bc859142e 0x12fc42b4c59897e 0x21b262ec87718b7 0x255403d8ac5958a))) (q (q (w 0x20cc220883092ab 0x2164492886a98bf 0x31860a0812a924b 0x318e03a807706dd) (w 0x31961b383650019 0x1692633ca2f14f9 0xd8c0064c699826 0x16419a4c6b86c2)) (q (w 0x1e5c4d14c6d80ae 0x2cd2637c84d10ee 0x27c6304c718e7e 0xe3e1c783ac98e7) (w 0xa7a1d6cae50929 0x15344344c7585d2 0x1dc1b44c7790de 0x3be077875e98f3)))) (q (q (q (w 0x2dac1dc8a2f0911 0x21d4436885510ce 0x208c4f688108ebf 0x11dc2418b0493db) (w 0x29f440d4c7b88fa 0x29f6437882d10d2 0x2f3a63eca2f16d5 0x126263fc2770f56)) (q (w 0xa8a640c5290612 0x5bc0954c839622 0x4144394c85828a 0x126a643c84b10ae) (w 0xa2c5794c85990a 0x17143ad88069913 0x322e2d18727121a 0x138a646c4110755))) (q (q (w 0x10445bc48bd917a 0x206a648c3ad191f 0x20b44348873112e 0x28c0364897907a) (w 0x32560b8816f1927 0x178264bc2df0541 0xb741504c9984ee 0x53c0a882a29937)) (q (w 0x168c2ee8874993b 0x1cf439b893111da 0xa7416f80be993f 0x110442b4ca18546) (w 0xfc46424ca39096 0xb4444c4c858026 0x329625f88329133 0x324a653c1050e45))))) (q (q (q (q (w 0x12fc4294c9389ba 0x3c2b784349953 0x94a655c36106c6 0x9a41294cad835e) (w 0x177c21a4caf84de 0x17144d386f28bbf 0xb4419c88969963 0x20f4439881b105a)) (q (w 0x32ce005812a912f 0x26ca65ac33f1071 0xcfc41e4cb78a9a 0xeac20884949973) (w 0x15344474cbb95ca 0x20f4434886f105a 0x32fe237867c997b 0x43c3ab80e90215))) (q (q (w 0x20f41a7882c81d3 0x33061a788208217 0x1b2661c3391059 0x90c1514cc589ba) (w 0x33160928cc4998f 0x2bca664c345103d 0x7ec1514af38882 0x6bc14e4ccb853e)) (q (w 0x333e092806c999b 0x89e2948077044d 0xda668c2f10ea5 0x142eb4cd3813a) (w 0x20aa66bc3eb19ab 0xce44104cd98516 0x208c19c89ec99b7 0xee44fc49ed9066)))) (q (q (q (w 0x337e16e829c99bb 0x2132670c9b31949 0x315443a4ab19562 0x339619f883699c7) (w 0x1d7e41d833f0ebd 0xda531ca63107d 0x15346724ce78142 0x285c4234ce9996a)) (q (w 0x2bb44014ceb90a6 0x33b641c886f102e 0x28be53e8a2f1979 0x416426810510b1) (w 0x168a4f1c1bd13c5 0x25944d94cbd9776 0x2fa678c91f19df 0x33ce151829d05da))) (q (q (w 0xa8467ac1990ea5 0x2b7c48f4cf785c2 0x31ca67dc9e319f3 0x13643a94cfd80ea) (w 0x34061a2882a99ff 0x203c4238bab1041 0x2eac4114d03908a 0x2eae428881110a6)) (q (w 0x1e4a682ca051145 0xa5c0ff4885910a 0x8840e382850616 0x320a110c1ab001a) (w 0xc4a510cb111442 0xd144134d07844a 0x342e1a288289a13 0x125c202812100b5)))))) (q (q (q (q (q (w 0x22144394d0d892a 0x153440b4d0f90da 0x17bc4754d11902a 0x21ee166887a91d7) (w 0x20e20e6c1cd04f1 0xf42fa4d138a5a 0x345e45d89e29a2b 0x34662e2831b107d)) (q (w 0x2082661ccc31079 0x30b268dc80f037a 0x329e564800d194e 0x20444288a311045) (w 0x347e64e84b29a3b 0x20fc41b89cf103d 0xcfc5314d219072 0x349625f88409a47))) (q (q (w 0x126a693c9a710c9 0x21b2694c00f024e 0x2daa695c8670912 0xefc69448ef91de) (w 0x4a410d82170076 0x9bc1144d2d8936 0x2c44697c30d0622 0x3282698c49b080e)) (q (w 0x1645ce4ca1993a 0x34ce1f6800e973b 0x2a0269ac3ed00e1 0x12746414d378766) (w 0x34ee2ac86229a73 0x1b4e23286d308d5 0x34f60078b97164d 0x2b2269fc7cf08f9)))) (q (q (q (w 0x101c2594ac98016 0x126c5fb81511a83 0x4a44598b13061a 0x4841f4805a9a87) (w 0x22ca6a2c497092a 0x11aa698c1291a62 0x259c2ee4d4797ee 0x31645b58ca892cf)) (q (w 0x34d424a4d4991da 0x352e5fb84969a6b 0x351a680cd0110e9 0x34c01b4d47817a) (w 0x34864d98d209a9b 0x20e26a7c9b31061 0x1fd26a8c8370a9a 0x13c26a9c2d705b2))) (q (q (w 0x30407d4b0b9616 0x24ec48687f29aab 0x127c1208ca08fe7 0x4843c68b7d0f12) (w 0xcac5b089270252 0x328619b8d0919ca 0x355e1d3853509c5 0x2dfa5adcb6f16b5)) (q (w 0x9fc0294b7f8482 0x9fe1f5841680a7 0x13ca6acc789182d 0x2d0a6adc0330062) (w 0x24345b74d5d921a 0x87c02d4d5f8e4e 0x6ec2ac84f09ac3 0x22245b788a09ac7))))) (q (q (q (q (w 0x134a6b2c4c3098a 0x35926b3c08300fe 0x23b42e08a050a6e 0x1c944868d5d1172) (w 0x79a6b4c7270e5a 0x2aa42ee825b04c6 0x134c1fe84e283cf 0x1c9c49d818111fe)) (q (w 0x356212dc72f0dba 0xcdc19f8831146a 0x19d41408b3887fb 0x156444486231142) (w 0x13743874aa98bba 0x87c19684db0fce 0x4846b04d6b9ab2 0x35b6588830d0616))) (q (q (w 0x2b2a6b7caeb06a5 0x33146304acb8016 0x125c028808908d6 0x1fc040837e98c3) (w 0x35ce6a3805a9ae3 0x305a6bac53b19a9 0x185c2e44d7797ee 0x26846ab4d7995b2)) (q (w 0x22cc38e4d7b8a6a 0x228409984b309ba 0x1ee43c185591112 0x29a66b68a690fd2) (w 0x35f626e81290e39 0x1c725adc34716b5 0x352a6bfc4dd09b6 0x2df26c0c1271626)))) (q (q (q (w 0xb544ea4d83893e 0xa1c10f8cac9b0b 0x1bb402d4cad864e 0x2e443538d688ddb) (w 0x126c6c3c129024e 0x137429485650ace 0x292a6c4c6ed07d6 0xfbc2928d8b887e)) (q (w 0x3634090849a9b1b 0x15946c34d8d80b6 0xfac206849b0b2e 0x24ec49c8cad1b1a) (w 0x1cb445c8d5b0e4e 0x8942f985110b46 0x24e46568d890446 0x22e46ad87271276))) (q (q (w 0x361e28885a30e5a 0x16c588814f0549 0xa74183849a9b1b 0x7f46c48d8d07d6) (w 0x24e46568d8703f2 0x22e46ad87271276 0x305c28885a30e5a 0x7e62888cad09b6)) (q (w 0xc54052899908a9 0x7f62e2845708be 0x7e44228869074a 0x1c9c49d88f5121a) (w 0x32b46bb41f98b46 0x16a0fcc51103f2 0x212a4ccc3eb029e 0x24342be8d879362)))))))))) (q (q (w 0x35dc2d187271276 0x7e60fc852b0a7e 0x20da6c4c91f0dad 0x35423c4d8d923e) (w 0x874129479b8f36 0x287c6c481a98352 0xfbc57e8d8a843b 0x87424b8495024a)) (w 0x144288828700b2 0x168c393890d173a 0x24b 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(2,16980213949),(3,968378385838825631),(4,84628017358724685541613588),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,963876983758012502),(12,59152836500852785484785768382091804676),(17,188186834760201105790816354310),(18,10330428899900589785108),(19,108209781791902498289950756),(20,117658147291287),(21,106663500726279),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(31,145138219417609),(32,1245321),(33,1376393),(38,15089778950057228369924),(39,130306960498860),(40,129207382008003),(41,11806479191216153272361),(45,13691617436),(50,14942214005766452543494),(51,11806195463340117188633),(52,10921215616363648040968),(53,1720444883556614191),(54,106663500832914),(55,106664373272722),(56,113812473921682),(60,833266547921559714),(61,8120729636),(66,210015244574767),(67,25569173586),(68,120960574849171),(69,8389484629),(77,10404224894390134603803),(85,1243008891927830546),(86,1243039678521843730),(95,954848893111279762),(101,3456755716564354659121853792878012350811127812),(102,1582161660512826952449269436645382),(103,10256777031044749778962),(104,10256777044239291965458),(111,968380583385489559),(114,819742003801809042),(115,963857191877664914),(116,4381530377107664070375893198078088),(118,229253879095315),(119,153941828894725),(124,1121515618521759768),(130,9371909876321398759492),(133,9297996782744386895935),(134,9187446923243293974664),(137,65798368007487139863547262943834980356),(139,1712331),(146,23204148724122423663389147431556412957736586682489),(156,195720317902893),(159,15495535255487798001684),(165,972894628306198676),(174,1270064574820999191),(176,206716306530329),(180,1148547110146531482),(185,1121499672852316308),(187,1261038684069896200),(193,10805821596),(194,10805821592),(201,15384809760547429187619),(205,855787295844130979),(210,1765455588378394630),(211,1315075283132653602),(212,71335294173751263377039523),(216,94569275629730),(219,1612349146650714147),(226,10846928735012546469922),(229,8560329682881567023240),(230,71938096854073946102120617),(235,819750800968704162),(236,1035923583082487970),(237,4706088535477877643381044008992904),(243,115463336817676664395079716),(247,96724986320915936273833992),(248,120410080764051),(250,1049443179064270998),(252,42208100647480491660312371357224525945),(254,14021128964411969151044),(265,1342130966160039973),(270,63143117030340423986512449705650307197),(272,510088727061851849669437726856),(275,589330793994100344802803810466),(286,1914088669464338473),(293,9445804950007913496744),(299,1342104578082299938),(301,25300672537),(303,1342104577746755623),(314,131405465313438),(319,71335294317890093301997764),(320,1369121227842879528),(324,97318457409704),(330,163425616602532670644250787844),(348,824250551969702036),(391,995399983804268701),(398,427415423581759406123752360328824545656836),(399,140754468831445),(407,139101912670395),(421,118477608298068373619736582),(422,544996034964029478),(425,21103076649220553042591711637287256068),(427,11437553313642615029791),(428,122106156644342787438133278),(437,139650796044470),(438,140754468700379),(441,3800421137435416928281),(443,11437526295343385591830),(455,1736901),(462,3791242392715865111832347824879312316426928132),(469,13691822274),(470,14765744325),(472,188022327369750),(474,1441184869865873447),(475,180326819815432),(478,2089303612203088261587729672962052),(482,117661570228418),(483,126457663250626),(488,3800421139086362312754),(496,12175256455500821782597),(510,76473229046744813939621951),(516,140754468692181),(519,15906513102),(521,130306423758996),(525,180325209112584),(534,1153051262549876912),(543,14027440332),(554,1603328202158407701),(580,1612358492768493638),(597,138553297944788),(599,112161730027669),(629,23891640325),(635,6166545782858877084547714145001492),(637,3449189),(639,3449173),(641,1612358492768493606),(646,136904701575337),(650,777459896384585245913946480666),(656,1441211808303480877),(657,3449161),(672,139104127639708),(673,25233924121),(688,1148520721598955670),(697,140203505017022),(702,25503309949),(703,1153061709319839964),(704,140204713124055),(719,28991701042),(725,25233924151),(740,25502392365),(743,1139541012685193369),(751,77682892686580051850346687),(762,5192551894736947012324129534976008),(763,93694961019345754533543961),(764,23891779661),(765,17114833086),(766,14647012050793696116740),(767,120960574455877),(768,14794631044877875544068),(769,136901815623844),(770,23891632205),(771,3449113),(772,140204713017532),(773,8634062628077853753498),(774,117110606168217),(775,3547457),(776,8120885333),(778,22971214066318568870453252),(779,3121509),(780,1333096279047479334),(781,14610163604140780027908),(782,14794640053176776130566),(783,14942204997467551956996),(784,15975105570906134839331),(785,14351918195407746891782),(786,18444864051511679574884911520489275398),(787,14610172612439680614406),(788,15532383713137105600547),(789,28454830130),(790,15089787958356128956422),(792,1582141848636421320928960001998854),(793,3252501),(795,3186967),(797,3252503),(799,208915598762044),(801,860290895202934932),(803,4464391319804625338390),(804,3547417),(805,3186971),(806,3219739),(808,28253503538),(809,102815747006615),(810,14056698240332883968026),(811,3416379),(813,3219749),(814,3252517),(815,188180185631299740482142339076),(816,3252519),(819,3449129),(820,22817710085),(821,3186987),(822,3219755),(825,3416411),(830,27985068082),(831,3187055),(833,3449143),(835,3547447),(836,3383611),(837,3219787),(840,3219821),(842,307032101584110996091390001156),(843,8154442768665032343698),(844,846777896626626708),(845,106663500726277),(846,102266259726501),(850,1950092727538876448),(851,106663500726289),(853,5704925220),(854,233650919079944),(855,3514697),(857,3187019),(858,954864287079399575),(862,8120868946),(863,1153060608599883932),(865,22884794418),(867,3383639),(869,3449175),(870,3800421137436423536662),(871,11007066173),(872,981891382267494490),(873,1117013668229980356),(875,873800593164091450),(878,3514721),(879,66527836299334),(882,767598993546580010801077567526),(883,24092966980),(884,495455339551440964),(885,2924865),(886,986400481130938538),(888,231454580465702),(889,1053944575775555645),(892,3383659),(893,3416427),(895,3481963),(897,873790697559441448),(900,128656686538949),(903,1035934577795940454),(906,927837191354384408),(907,227054654545975),(908,1053948976305422442),(909,1144020968852832382),(910,1116999371088609400),(911,1135013769598091388),(912,873798394140835894),(913,954869784503271508),(916,129207314505882),(917,15436726471),(921,195720317870121),(922,3800299527601094262825),(924,118210789105823),(925,1441184869328953369),(930,1441182670104338464),(931,1396148323836420134),(937,101166345371796),(938,851282594758877330),(939,117110337765523),(940,11437260581316170539030),(941,66524614721561),(942,968378385838825619),(943,628948501991901458728179720312),(944,9187446939738250166418),(945,196819964190807),(946,981897982089142466),(948,3121473),(950,8120844338),(952,1035932928931324066),(954,990909029701664916),(956,100065759141929),(958,1941701),(960,100066833662009),(962,1139541013624758459),(964,139103053766828),(966,16980484252),(967,140754468700347),(968,108208232837426736717086790),(969,195721459228740),(971,1144042956669296749),(973,972895730032459929),(975,1053942376752324662),(977,819747501359702073),(979,11806479189566885912624),(981,8781713157803979694253),(983,11437260581316170539046),(985,139652607492183),(987,17047437526),(989,119861129764954),(991,14631485567),(993,119861130461268),(995,140754468823260),(997,954864287079399570),(999,15436701895),(1001,22817759317),(1003,117570913870297109673148422),(1005,572017632728301606),(1007,981897980142665818),(1009,572017632728244265),(1011,986391685037899923),(1013,25233924137),(1015,94569275646117),(1017,229260523446379),(1084,12617809977),(1085,100066833408057),(1086,1724912746170351648),(1087,118761551593625),(1088,196825936879654),(1089,66525956866098),(1090,68726657941564),(1091,25301065836),(1092,14462598659850004201478),(1093,1582191371073917402547305542893572),(1094,2089281327771555914135819929124868),(1095,1720444884026351671),(1096,129207382008015),(1097,23892107372),(1098,3383607),(1099,76171477256712379035877500),(1100,4464575970687882510377),(1101,1541626551262151142884897198227460),(1102,1121517267924459668),(1103,14351864145614343290884),(1104,14499483139698522718212),(1105,1582216129875072045039775274549252),(1106,17181941973),(1107,15906726044),(1108,93694038668630720082386979),(1109,229253879316500),(1110,93695551328666912121307177),(1111,93694961032856553415655449),(1112,3481957),(1113,120960977428627),(1114,140203705983135),(1115,186926976639058),(1116,3481959),(1117,2941239),(1118,8121057348),(1119,17114833134),(1120,17114833103),(1121,104465886814358),(1122,17114800366),(1123,3121515),(1124,1630371791967707210),(1125,136903627808918),(1126,23891451940),(1127,3383655),(1128,136901479940246),(1129,116554340130821),(1130,563009334230417468),(1131,197370860912702),(1132,196819494297679),(1133,1369127825113989160),(1134,139103053717676),(1135,27649843256),(1136,117110606332057),(1137,3088681),(1138,8120631301),(1139,196819964190799),(1140,3088743),(1141,140204444180655),(1142,3383679),(1143,1697926885688533054),(1144,69827109437495),(1145,136904768684201),(1146,3416405),(1147,7248502869),(1148,382851052866928660),(1149,118761684787223),(1150,100616656699542),(1151,193521361985568),(1152,66526158405688),(1153,129207314702490),(1154,113262516822174),(1155,1153058408234655928),(1156,1121523864994226360),(1157,562984042241654809),(1158,3416445),(1159,25569468471),(1160,25301065788),(1161,68727597400120),(1162,127008023011478),(1163,140754603008190),(1164,990910679573176515),(1165,129207314800794),(1166,3481897),(1167,25502392379),(1168,136901949841558),(1169,186922815889413),(1170,13209012797539590586406),(1171,139100973129882),(1172,113261375971486),(1173,2941285),(1174,210015244378174),(1175,3088705),(1176,3449209),(1177,2629943),(1178,3514649),(1179,23622975513),(1180,2916357),(1181,3416421),(1182,18858582072),(1183,140754200232119),(1184,196825936937063),(1185,1441211807900737568),(1186,2891897),(1187,382849953355268116),(1188,140204444549336),(1189,17114800363),(1190,127005875314838),(1191,3137657),(1192,69827109437502),(1193,1148521271623344282),(1194,74962034928231242749427748),(1195,3121493),(1196,544992184458739750),(1197,1261038683667202056),(1198,136904768684215),(1199,14429634631),(1200,544982288719872020),(1201,1121523864993988761),(1202,3137917),(1203,572025879535648830),(1204,17181909161),(1205,140754200363161),(1206,140754200232089),(1207,210015244632119),(1208,66526158405700),(1209,128651249950725),(1210,1040432681274597526),(1211,3473529),(1212,131400163336254),(1213,3481929),(1214,3448953),(1215,3407993),(1216,12349243429),(1217,544982289659494420),(1218,828762948092846230),(1219,12349243453),(1220,76472638732914563931914398),(1221,9372067505057135509588),(1222,10330428905398617710612),(1223,153934379556884),(1224,70126220762173494508462216),(1225,4686036005152813965367),(1226,69823399079013472785457310),(1227,7748194937405214223364851924860934),(1228,8670965130571285889173),(1229,7248453714),(1230,3121273),(1231,8389599340),(1232,23958888556),(1233,8389492821),(1234,207263646760980),(1235,25502392427),(1236,896368328881499156793367478314),(1237,27985420395),(1238,25301065835),(1239,66526158405709),(1240,23891640405),(1241,210015244632123),(1242,14315015698961427202052),(1243,186923084324932),(1244,15705358483),(1245,1148549307223433362),(1246,140204713017564),(1247,563016481123041336),(1248,1121523315103957145),(1249,1117012018828091543),(1250,1261038684740984854),(1251,14430027799),(1252,84632740364719252029251592),(1253,140203705983159),(1254,195721459228708),(1255,1720444883825385527),(1256,25569148978),(1257,17114669246),(1258,11806488197316097802265),(1259,1441185969377484837),(1260,1441184869865881625),(1261,14499438098204019703812),(1262,100616455241791),(1263,38387453335714659312222246),(1264,17114800303),(1265,1396172513293557801),(1266,8121057316),(1267,117660227166266),(1268,990912328102273171),(1269,195720251088973),(1270,767592345487607844760214749240),(1271,12349374485),(1272,8120868900),(1273,13909124285543915864086),(1274,139104932913336),(1275,27985281092),(1276,1612345296145539113),(1277,68727597785143),(1278,101167352037439),(1279,11585127268431583174682),(1280,11073953900),(1281,186922815889428),(1282,1720571878760570927),(1283,1040435979876753577),(1284,1121496923871953046),(1285,17181958255),(1286,981901272838471763),(1287,17181958375),(1288,139102919499978),(1289,22817710162),(1290,22817726549),(1291,186922815889476),(1292,12348530709),(1293,3088727),(1294,17114316911),(1295,25502916733),(1296,918838790138994836),(1297,27716632626),(1298,70729171056983362311127202),(1299,115463853326510728799469615),(1300,8744810636617775857818),(1301,544982289659396116),(1302,3449191),(1303,623992510446619157859797033084),(1304,1612349146650828841),(1305,136901479940159),(1306,1139539911093215405),(1307,140754200223897),(1308,1076489516310028442),(1309,963875333819523218),(1310,963886874597425235),(1311,9150544430646875717796),(1312,1053937981793312933),(1313,4464503925738496786487),(1314,117110606168211),(1315,186922681647181),(1316,68727597793336),(1317,76776087821565667518841008),(1318,27985420396),(1319,195720317820963),(1320,24093106283),(1321,24093106284),(1322,4612181473217183408169),(1323,15905824889),(1324,1711484968738431101),(1325,28317832031714857941190544562782150670487830790150),(1326,8634062628077853696147),(1327,17114685630),(1328,195720250761257),(1329,1144016572148334655),(1330,954864287280816280),(1331,17114833127),(1332,19184367844443989379498616855069530840832949856902292410040350),(1333,180325611864134),(1334,22817710100),(1335,96725281459813916304801824),(1336,1153058408234410137),(1337,1153058408100192409),(1338,140754200355000),(1339,11437553315291949621270),(1340,1643063358686027056311617028407300),(1341,995415378645057725),(1342,886441239089080152942978261116),(1343,968378385838825625),(1344,2089281327771039405301756061679620),(1345,229254281846834),(1346,118761685704857),(1347,118211795673241),(1348,569483248557709473859642834972),(1349,1153058409375523029),(1350,307042076882410848209233641476),(1351,14647124667723489001476),(1352,136903627808791),(1353,14351949740946371952644),(1354,1396148323836420118),(1355,1720444883825049647),(1356,1477224662806372377),(1357,981901827359596693),(1358,231452902449202),(1359,195720318197796),(1360,28253544533),(1361,15769979936829933274843858372045950117769850368637283774627846),(1362,462798143642073377909074563627525817286660),(1363,11585406543835483824178),(1364,285875567684711463815694139707399588547948563321110532),(1365,14765744155),(1366,1333096278779002897),(1367,1032561981787847661557481783300),(1368,1144031967324389459),(1369,125736255201669285199405106),(1370,14499523693536048365572),(1371,180325611782152),(1372,10330559518033947336712),(1373,117570471193480834744107012),(1374,136903627563161),(1375,117270416679571600038821892),(1376,14757800599428658323474),(1377,14462612170648886312966),(1378,9150639029325103300719),(1379,11474154070013546741786),(1380,1117005968963780728),(1381,927837192025522216),(1382,11806479191216354689049),(1383,14027440331),(1384,27985420347),(1385,208915598368813),(1386,6369374840931900075437192479227932),(1387,11806488233050225704985),(1388,195721458720809),(1389,115158154280041279920726066),(1390,14056981968208919986201),(1391,3121463),(1392,990910129816936596),(1393,10256777031044749778965),(1394,1663173),(1395,970660447901263577446470516742),(1396,1441185968840581145),(1397,208915598368797),(1398,11806488233050225582105),(1399,136904701575352),(1400,188022327492615),(1401,486436594216632370),(1402,927841590474686518),(1403,954855485818429480),(1404,229254013411378),(1405,22012264465),(1407,1121517267924459716),(1408,1765450090820255760),(1409,15503343722),(1410,100065961246871),(1411,136903627808966),(1412,136901949841574),(1413,115465624470716807497236583),(1414,7261734043144673450944648868192326),(1415,1148521271623344298),(1416,13691756731),(1417,104466155413658),(1418,20871528498),(1419,112162736898212),(1420,1724175665335251888982071854546948),(1421,954870333856481429),(1422,7969822187946138304648),(1423,1441256888146001952),(1424,65289927187889774153334920),(1425,1747420847360221218),(1426,210474893512765293103008497668),(1427,1035946125621215382),(1428,8486331036854419472534),(1429,17114800318),(1430,544985588529823794),(1431,11437553313642615029798),(1432,139104932913368),(1433,544983389372465174),(1434,208915598770235),(1435,102770500975310554949681181),(1436,1441185969377509405),(1437,15975132599651529965590),(1438,8389599292),(1439,12684599417),(1440,563016481055932472),(1441,25502392397),(1442,93696436745360302324047897),(1443,856739739813442738857416294421),(1444,117572721930475793989894150),(1445,1724210337932664095240080878256132),(1446,119989023854011543407607812),(1447,1144045709810909342),(1448,1058450378587496602),(1449,140203504820414),(1450,186923084324884),(1451,186922681647171),(1452,855785096552456355),(1453,63140905975311754404091080828623306756),(1454,562984042308763680),(1455,139100771614868),(1456,139100973129898),(1457,12101528020502976995353),(1458,1441255788768591897),(1459,23891304484),(1460,1071986469256175665),(1461,1720444883825385534),(1462,1148536114761744543),(1463,25502392349),(1464,140754199961769),(1465,837769594638147638),(1466,120960776315033),(1467,1071984268623085677),(1468,1671365),(1469,186922681393172),(1470,139104060407995),(1471,11476992165),(1472,13245014476742516326422),(1473,92919739654292),(1474,117109331099801),(1475,69521056876091378421235864),(1476,118209782268057),(1477,11437553315291949621286),(1478,1035941175671111782),(1479,9408915955558946545750),(1480,1135020367473262716),(1481,140754603040975),(1482,855785096552505513),(1483,113261375897751),(1484,1441220604195168281),(1485,102265051635863),(1486,138553297895597),(1487,986399381552087186),(1488,68726725165106),(1489,563009332888379442),(1490,1053963822665654466),(1491,563009332552622135),(1492,495455339551580245),(1493,70730646913600100204798038),(1494,229256563884091),(1495,495455339551563846),(1496,572025879535648827),(1497,1153052362060701777),(1498,209462804258884),(1499,17181958351),(1500,8560118005452541853745),(1501,25301065787),(1502,10773362440047520178213),(1503,120960977461407),(1504,7822266256902535217298),(1505,8120918101),(1506,140203236245679),(1507,963877533245440151),(1508,7896134314482937823383),(1509,1153060608600154331),(1510,860282098304696475),(1511,71939794188730202729169068),(1512,77380661357792577285734572),(1513,927843789497942074),(1514,140200350539951),(1515,819742003801809045),(1516,7969961813828573528213),(1517,121508518387863),(1518,986406529451737274),(1519,8818530073762952954042),(1520,4686036004053235204121),(1521,1135028614817333420),(1522,1135028614817333413),(1523,9298154425777735000217),(1524,68727597391928),(1525,68727597391927),(1526,130304745775252),(1527,1153060606519386260),(1528,968378385771602073),(1529,972894628306198681),(1530,118211795779737),(1531,121510733455532),(1532,1139541563380678826),(1533,8781695141206715383966),(1534,2089298664070889265111775794298884),(1535,207266465562683),(1536,626463553862685261213461602450),(1537,1396185707164540963),(1538,963862687354896441),(1539,1157564208093298875),(1540,139103859081403),(1541,16980484285),(1542,17181941980),(1543,873798944366583954),(1544,1053925883809447993),(1545,100065759666233),(1546,1121523865061089449),(1547,1058466873409495212),(1548,9482675895965591093412),(1549,1040432681274646678),(1550,64079267288767121828520082),(1551,1139531664554655897),(1552,64079857598088279416283282),(1553,15503384722),(1554,104465886994601),(1555,10256777044239291965461),(1556,8523364136590219919510),(1557,71939609631219670968418454),(1558,963883581633183830),(1559,8523364145386782736542),(1560,127006345191593),(1561,8818584116956870533279),(1562,118210789040275),(1563,1144027566728003710),(1564,127008022913175),(1565,968381133946601622),(1566,1148531167764930743),(1567,122113313967531487679283232),(1568,17114833109),(1569,127005808017462),(1570,981888635099136155),(1571,118210788794515),(1572,9335020892327255548057),(1573,120960709206169),(1574,227054654545939),(1575,17181941933),(1576,1612347497383321638),(1577,1612347497383321641),(1578,136353804181624),(1579,12544930002089819488324),(1580,126458199531622),(1581,138552827437180),(1582,139654889914492),(1583,963886880972759098),(1584,8670960626972329803962),(1585,139651869827258),(1586,1148531167496429731),(1587,14130777976444977340457),(1588,206720401080441),(1589,1148531167496462499),(1590,138552223965370),(1591,1144052859522416766),(1592,233104854581307),(1593,102265185853589),(1594,103365435662484),(1595,9298212981914779746415),(1596,932350138709885086),(1597,1121514518004285595),(1598,1616862092395864126),(1599,8707921659766834151599),(1600,589330793994158900944882360507),(1601,112162736734356),(1602,8670965130570749173946),(1603,9298276023519174164548),(1604,486433844296638519),(1605,1134990677101756476),(1606,14832672962),(1607,1810629),(1608,1794245),(1609,8670843500392709537940),(1610,873803341943267476),(1611,100616321048724),(1612,140754602680495),(1613,100616656683156),(1614,14832402589),(1615,1716011112648785982),(1616,9335088449616375234623),(1617,1135024768069632083),(1618,117660227461178),(1619,5030567484123097779824285564682308),(1620,128657222787178),(1621,77076695755803262528774331),(1622,1062978717226475689),(1623,8707723493685574607012),(1624,208922914275453),(1625,7600896323567142273179),(1626,1053944575909773375),(1627,1720444883825385531),(1628,1135009369202589759),(1629,14698455234),(1630,8389599291),(1631,229254013272087),(1632,7822239212209657339963),(1633,1135009372893577279),(1634,1058466321975730331),(1635,95119232762004),(1636,837769594772381754),(1637,128105722486932),(1638,103366442459305),(1639,986394981894971547),(1640,9150404808061968646292),(1641,106663500767381),(1642,139104060408012),(1643,9335115480016474562763),(1644,1116992771199557683),(1645,954863182198333499),(1646,1612345297286389801),(1647,103366375317668),(1648,1720492717882990702),(1649,139654621479032),(1650,1035930177400258623),(1651,106663500800151),(1652,8634112156673470488639),(1653,12544839930097271914564),(1654,792357796103193085969385381994),(1655,209465488818235),(1656,69827377872955),(1657,9187433415193459392658),(1658,101166345396372),(1659,136901479956628),(1660,20871880763),(1661,563006582230016041),(1662,113811936993429),(1663,127005942415508),(1664,1144050657008746559),(1665,70730646904592900950057044),(1666,4259929638372363518329334689455885696635027460),(1667,1058450378587398298),(1668,1035927978377003071),(1669,1053942376886517823),(1670,990912327766728876),(1671,9298276034508115968060),(1672,8634112146777865838632),(1673,1053944575775580218),(1674,5192551894736947012324129534976025),(1675,1616848895034712105),(1676,1711507508860797053),(1677,7822239234750920949799),(1678,108207347321653604620550230),(1679,1135028616360984740),(1680,945862965437688215652686356590),(1681,1144016572147818555),(1682,117661972291668),(1683,1711496516697301094),(1684,8080601756871784095918),(1685,108208011494538636239503430),(1686,66196621633689181108936875),(1687,8633923006041897058458),(1688,8634062617630345543827),(1689,986399931912011934),(1690,990912328437612690),(1691,2089281329282196679820042530062340),(1692,8154447286008555012244),(1693,963155738054439716355922067462),(1694,1035946125621051550),(1695,126458267263126),(1696,1135028616360976540),(1697,1135027515372822675),(1698,990912327632511148),(1699,986405429537243293),(1700,15238064573655093862462),(1701,120410818838682),(1702,873798943896707223),(1703,14094267337698205089876),(1704,8634112156673470488634),(1705,92369178271801),(1706,10330856755609555116040),(1707,195721459048525),(1708,1139539913039372460),(1709,24025817095),(1710,27985420365),(1711,25301065757),(1712,1058458075168858268),(1713,1612358492499599401),(1714,7707630123939349222935918616297476),(1715,2883601),(1716,113945944534680101286100996),(1717,9335110973668000751718),(1718,1058466322647072955),(1719,517250301749753892078314201717470373396484),(1720,175926021652497),(1721,986405430074310828),(1722,139103993299148),(1723,1058466323251028140),(1724,8388976681),(1725,8389304397),(1726,74962071772216635893702776),(1727,136355213623416),(1728,986405429134712991),(1729,1139540462795399355),(1730,11806488197316097679385),(1731,1603420020037091436),(1732,14020399296612423319677),(1734,1711494314721255526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2454614,get4 s2454614 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2454614 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125c24a8b9b1a7d 0x7e45ce812518ba 0x136c10e412580aa 0x243450f8a45050e) (w 0x14440d785a30e4e 0x2d9210ec1f9024a 0xa8c64d8cb91826 0x201c26e871f016e)) (q (w 0x183c26d81af17ea 0x87462e85a30e62 0x32440fc8511024a 0x1f446b48836824b) (w 0xa7a10ec76b0f42 0x7ee0a78c9d03f6 0x168c0fc8bbb0439 0xfac257846a843b))) (q (q (w 0x94e5fb8d4b092a 0xbec30e81371581 0x13c42ed85590602 0x111c59281890316) (w 0x13144b88ac18b3a 0x1ef43c3848f0986 0x195c1d2883d0fda 0x361c11c872d1172)) (q (w 0x27c42d187271276 0x87457ec84b10d2 0x7e428881dd04a6 0x2bf2092c1251922) (w 0x168c393890d0b82 0x504572846a843b 0x8745fb8d4b092a 0x14ac0fc851103ba)))) (q (q (q (w 0x49609288a70a7e 0x2f020fcc07107e9 0x154193821d835e 0x2ad44b842539166) (w 0x2bf613181891602 0x21924d6c9ad108d 0x19a43f287b51ad2 0x26b448688f5134e)) (q (w 0xe9457e49ad8e4e 0x140c2448b6b13e2 0x1fb4434886f1096 0x22e447687870f7a) (w 0x168c3968725135a 0x58c01249ad824a 0x200c6ae892d1552 0x1ed43bf88651a16))) (q (q (w 0x1c9447687270fca 0x1cc4307872f126a 0x2ec16389a7004b 0x337c6418b17014a) (w 0x24340ee8327035e 0x2bf602c822b0e4e 0xb1c16e85c90049 0x29405d804103fe)) (q (w 0x24340ee81ab08d6 0x3414281c70e4e 0x49c38c805b07ca 0x22cc24a8d450242) (w 0x26ac57e8bf71a96 0x2bac45140258e4e 0x357450284c3098a 0x1ed43bf88651072))))) (q (q (q (q (w 0x22e4393890d0fca 0x2b4c39288ed0e5a 0x26ac393890d1072 0x9664880250e4e) (w 0x168a0e3c3271999 0x26b40928511004a 0x14c411784e4804b 0x6340e2834f04be)) (q (w 0x19b434586611352 0x2c041d981650c4e 0x12245b582630846 0x1bec45c88ed0a06) (w 0x1c9c39687251276 0x21bc63b85a3045f 0x943de87ed10d2 0x49428881dd091e))) (q (q (w 0x4966be849a804b 0x130c2628a6907d6 0x6a438e49ad89b6 0x17720d4c21f0fce) (w 0x2bac6b789b51a76 0x32b2534c4c3098a 0x24340fe4afd8a7e 0x1d2c3a484fb09fe)) (q (w 0x35ec4d18537135a 0x21241d2887310ce 0x57c56041fd804a 0x13c42ed8427063a) (w 0x2c9422281890316 0x195c18ec8cd08ae 0x1d2427d84ff145a 0xc724d6c3a50e96)))) (q (q (q (w 0x13ec27f8a2d0d12 0x26b4534873d0e6e 0xe946bd89a30a6e 0x1ee43c181dd091e) (w 0x21cc28888670fd2 0x940fe883b1092 0xc7657e8d7683fb 0x70c0ff82dd1055)) (q (w 0x28b42ac84f10366 0x29a44da874b0c46 0x130c3f487b90f06 0x26b65a18aeb098a) (w 0xd4c3118559193d 0x10dc5254a69936a 0x5f467784d30a96 0x13ec36e85f914d2))) (q (q (w 0x20144d6873d0e82 0x130c2628bf50082 0xa1c0d78c9119c6 0x1ee43c1822b0a7e) (w 0x20ec43988670fd2 0x9428881fd063a 0x32ec1f58d7282fb 0x5f45fb8051092a)) (q (w 0x22c439417d83fa 0x340218ec86d03fb 0x26b619381af19be 0x12bc02083e50441) (w 0x11ac093871d17ea 0x352c6a28d0d092a 0xcdc6a189ad17ee 0x1d243b185dd10aa)))))) (q (q (q (q (q (w 0x153443989ab0dde 0x2ec441d422190ce 0x1534439852d0442 0x21b418e884910ce) (w 0x96288802502fa 0x1f43ec83b907a9 0x2246bf417d8106 0x12be66b84948443)) (q (w 0x23fc1eb80f10155 0x14e4223804b0876 0xe944d8897108be 0x1cbc36e897b11ea) (w 0x168c39687271276 0x2aa412d87fa81e3 0x6bc14e82c705d2 0x1c9447681dd000a))) (q (q (w 0x8ac25187310c1e 0x18d438380f10f12 0x24e42df861d0c5a 0x22e46ad87271276) (w 0x1e2411585a30e5a 0x109c2ac84c51ace 0x1cbc36e85130bb6 0x6245a540f18b46)) (q (w 0xe944f88afb12e2 0x594131842307fa 0x3c42ee84ef09e2 0x24e439288ed12f6) (w 0x22e46ad87271276 0x35d2078c5a30e5a 0x3c6078849507d6 0x167405286cf05f5)))) (q (q (q (w 0x9840d0897108be 0x1f8428985db132e 0x32842ee43fd8f62 0x195c47a89f107fa) (w 0x168c39288ed0e4e 0x13141d28d6b106e 0x12ba078c0f1108a 0x14ec07883fd893e)) (q (w 0xff629d83fc81e3 0x3c601280f10a21 0x14ec26d832d0351 0x23403641a9850e) (w 0x126c08c8ac907e2 0xbec08883191236 0x82410c828b0602 0x6bc66f8c191056))) (q (q (w 0x20ec2478005189e 0x60405542198352 0x25402584af91fe 0x138c22f84570a72) (w 0x1a3c27d84ff0dba 0x18d438382190d1a 0x137430e862d0c9e 0x144c2df85db0ab2)) (q (w 0x128c1d287e90f72 0x212426284c30456 0x115a04ac78907fa 0x28b432b84e71582) (w 0x1d2c3a484fb09fe 0x20ec04a833f0bba 0x8ac26184c50352 0x1e0c0ee848f0f12))))) (q (q (q (q (w 0x21241d287e90f72 0x28423e409587fa 0x12543e784dd0e3a 0x144404a8051092e) (w 0x31540788867004a 0x87c188409581e2 0x6a61d0897081e3 0x2d7a10cc54d045d)) (q (w 0x117c1fec1a1014a 0x1c9c47a83a513e2 0x211c3ea82188d1f 0x22e46ad868f0d9f) (w 0x294641468f8e5a 0xe944f8845f0342 0x1c9c34788f5108a 0x1314560468f8b46))) (q (q (w 0x24e432b88390986 0x25c410c8d5b1276 0x1c9c1d289f115f6 0x1cb445c8d5b12f6) (w 0x1cb445c8d5b0d9e 0xb1c59788268433 0x141528c9b0312 0x68459280a50b3a)) (q (w 0xe944f8845f12e2 0x7743d8877b108a 0x774247821911ea 0x1a3c39288950e4e) (w 0x1e2424f822b0b46 0x1a3e0ee848f0946 0x8bc3ea83a515f5 0x1a3c603836c8d9f)))) (q (q (q (w 0x1c1e0128511012a 0x8623f0c8ef0b45 0x24ec4d88239091e 0x211c4f885a30e4e) (w 0x11f4654421983ba 0x11ac3e781411736 0x86424b83ad092a 0x1c1c28880250d1e)) (q (w 0x356c3674219812a 0x1534396897b1172 0xe02367c48f0b46 0xb0c03f8081058e) (w 0x140c69081b3045e 0x23b430783151ab6 0x175c5cd8bbf1172 0x31cc39687250e62))) (q (q (w 0x11ac2d185870282 0x1b3c24b83ad06da 0x77424782190a9a 0x1c1c28880250d1e) (w 0xc5428a4219812a 0x14ac65085d70bba 0x195c47689b11556 0x168c39387251276)) (q (w 0x8be41b8865108a 0x5045cd847d18b1 0xeb424a846b0f9e 0x1c1c10c822f092e) (w 0x144401280950d1e 0x124c69684768433 0x2fc4589830b091a 0xcbc3c483371a02))))))) (q (q (q (q (q (q (w 0x624592422f8946 0x13fc51684570a06 0xe945b589550e96 0xcfc117883a8587) (w 0x1e2411582c318aa 0x219c3dc878303ba 0x2df2117c84910da 0x125c09082c38f1a)) (q (w 0x9404a8219045e 0x32dc41d422f8a22 0x196455d867c8a2b 0x14c41d981a7164a) (w 0x138c69585030312 0x1d2427d8a2d119a 0x8bc41d85150e96 0x219c3dc878303ba))) (q (q (w 0x86442483a510da 0x11f2117c511012a 0x360c3af83b39736 0x1f3c2c3846b0282) (w 0x125c24a836d15ca 0x8bc24f80950432 0x11044104025804a 0x866137830c812b)) (q (w 0x30dc38d82230fcd 0x53c6a0422f89ba 0x89438d80a30936 0x49c186831102e2) (w 0x9bc0788d4a84df 0xfbc0f840f1824e 0x1374117871b03e3 0x267a078c4db01e2)))) (q (q (q (w 0x8be43b88750f2e 0x9be012897d10e9 0x8bc48f80f1107d 0x137438d40f190ee) (w 0x8ba1b6c8b300a2 0x1cf4078836d004a 0x3462078c02504de 0x9443b826f0e7a)) (q (w 0x287c43b40f181e2 0xdb61f58b10845f 0x3c228ac1b30699 0x94137873d045e) (w 0x86c0d68c1881e3 0x4a410e851084df 0x320c0528a6c843b 0x23d410e83110482))) (q (q (w 0x213443a85a30e4e 0x128c3c484a5004a 0x161c2eb421d893e 0x3c410e8c088cb3) (w 0xb340c487ae843b 0x25c44178a63164a 0x6bc1d289f119be 0x1f043c5851103ba)) (q (w 0x1c9444a822b107e 0x1e2443a884d0b46 0x1752347c025093e 0x3c410e868f0cb2) (w 0x1966078832b043b 0x125a347c4a30009 0x1f3c1d281050766 0x105c1998875109a))))) (q (q (q (q (w 0x151464885d10b16 0x1401286590d1e 0x298a082c21d01e2 0x1cc4307837b057e) (w 0x2efc2d182d90302 0x2ec63982971012 0x41424b846b1736 0xc5443a83331922)) (q (w 0x3c410e86590d1e 0x313444f4025804a 0x1e42078c9b51526 0x111c05541059172) (w 0x1fe448f8806843b 0x51c0a4829e8767 0x1a3e0d7805a8cb3 0x207a367cbcb0f8d))) (q (q (w 0x7fa383c9b312de 0x1c23afc24d0492 0xcbc2e948ef8252 0x1e142ea49558946) (w 0x2daa4b7c541094a 0x2f3424d487d90fa 0x13741f5852913a6 0x25f65ce85630966)) (q (w 0x7ea4d6c0d5006d 0x94288897d02a2 0x3c005872283f7 0x1b3a4bec36318d6) (w 0x940fd86cf8bda 0x32042c585e283f7 0x158c02d83eb04fe 0x2bf42884a4b9922)))) (q (q (q (w 0x292e0fd80251496 0x236430d8aaf0195 0x22541d383a10b92 0x5c653890d1172) (w 0xb34393872d0e4a 0xec39085a308fa 0xac34d86a7006e 0xfc438f87230e1e)) (q (w 0x320411288b307de 0x5a44a9833706c6 0xca40908d6d0dda 0x292c02b813300aa) (w 0x7ec01286cf0ac6 0x254e65e86d68e1f 0x2c4525cd890e3d 0x6bc17484db0542))) (q (q (w 0x1252534c6cf09ba 0x2434534805b07d6 0x9428885a30e4e 0x322a534c70f03f6) (w 0x2efc0058caf062a 0x1c9c4868a4b066e 0x22440d789d30b46 0x7ec26e84db0a22)) (q (w 0x943678a690e1e 0x9fc2c58bd094d3 0x94534805b07d6 0x9fe38781fb1922) (w 0x2434525811f092d 0x1b3c26e85a30e4e 0x9fc26d81fb004a 0x247c41941fb8e1e)))))) (q (q (q (q (q (w 0x158c2f0427f90ae 0x29a626d8a4a8e1f 0x158c0fd85870bc1 0x2dc53441fb804a) (w 0x161e0d784dd0546 0x244441687591079 0x326c06083371826 0x2dc0518a5f1706)) (q (w 0x136c2948a4b0926 0x1b3c2c383150486 0x1c9444a8727121a 0x6bc57e856309ba) (w 0x90e02d8afd18c2 0x90c1f5849d0929 0x351a121cc91004a 0x168c121858780aa))) (q (q (w 0x90e0fd8c910a22 0x90c453877d0b0d 0x1ca43f341fb83f6 0x31cc23542438252) (w 0x2c0078a4a8e53 0x244626e806e8eb3 0x11ac639816f13a5 0xf41404a4b892e)) (q (w 0x133c0318a6982ee 0x180445086d50cee 0xdfc2698319083a 0x60412d82d906f6) (w 0x24d42368bf5100e 0x1cc4307872f0dba 0x39a554c7ed0f0e 0x326c5f38aab813a)))) (q (q (q (w 0x2be40654abb91fa 0x2aec41682cd0516 0x1d8c279854f0366 0x1e1c28881af0772) (w 0x20f443487ed0f7a 0xe0c0654ac190ae 0x20b41fa82cd0516 0x5bc1b3854f0936)) (q (w 0x215c560876300ea 0x123c4e983371552 0x8ac24e8c910bb2 0x225439688b917ee) (w 0x1fb43de87870e4a 0x32c4437883d10d2 0x17b42d18727121a 0xa92065c1fb004a))) (q (q (w 0xc5423e84771386 0x83c27982fb075e 0x2942ce8b250312 0x14c422f84570342) (w 0x361c0ee83a5119a 0x21a43de87870a22 0x274c19b884b107a 0x1cb445c865711ea)) (q (w 0x2434658886f1276 0x17b406585a30e4e 0x321a4e1c1fb004a 0x212c4e18aa9874a) (w 0x168c393890d1962 0x7ec01285ed0196 0x260c080088197 0x292a4e1c8031052))))) (q (q (q (q (w 0x292e06580251922 0x68424682e90549 0x14443e788cd08ee 0x28463987551096) (w 0x12544e98d3f02de 0x32c449d80cb092e 0x292c2d18727121a 0x32e0fd80250bda)) (q (w 0x32c13f86111095 0x168c393890d1962 0x7ec01285ed1496 0x5bc69f849a8197) (w 0x2b0669e8a4b82e2 0x2edc4e98af98ae2 0x24346584afb8bc2 0x2d2e2d18b178e4e))) (q (q (w 0x282c3b14bbb83f6 0x168c39688b910d2 0x940658afb10ae 0xd9c5c84a0b9776) (w 0x17844e98bbb8ae2 0x15c41b285e2977f 0x2efe5db8bbe9797 0x182e659800f0c15)) (q (w 0x15fe2bf8c4f0f11 0x15c45c687631859 0x15fc5054bcd8a96 0x2f62065c0250196) (w 0x2fd40d78c8308c2 0x144401288b51396 0x214a505c49d17ee 0x2440349c39386)))) (q (q (q (w 0x270c4d3882d10ae 0x337c16382e9014a 0x6bc58881c71906 0x1c9c397890d126a) (w 0x2fdc24e8a0b0b46 0x942f680cb03f6 0x262888c910b06 0x1c640758b051875)) (q (w 0x272c5ea8d311a5e 0x22d422381870156 0x117c18a8a930c66 0x26d430d8ceb12e2) (w 0x355c5b783a50b8a 0x1ed43bf88470b92 0x2c924e1c86f0fca 0xb344b8859d1152))) (q (q (w 0x20b446683a50a62 0x1e1c3de884b1b0e 0x70415648a9934e 0x272c19b88a89417) (w 0x2254486893b0bd2 0x269c554884a9153 0x243445489c29553 0x1c9c392893b11ea)) (q (w 0x7ec00485a3173a 0x942f685830196 0x7fa004c51103ba 0x40c0808199033a) (w 0x34f423b80e51a6a 0x12541b087cf1a7e 0x22cc4e588b50bd2 0x1bb2080c0250da6)))))))) (q (q (q (q (q (q (q (w 0xd841848d3d07ca 0x22d42f48497092a 0x13cc1558a229153 0x22a455489c28557) (w 0x1c9c49d88f5121a 0x2408085a304a6 0x32442c681fb0a22 0x9406585830bda)) (q (w 0x22cc5ce8d308013 0x2edc5e685e08203 0x1cb445c89d306c6 0x2457d80cb0b46) (w 0xd7c4e94009804a 0x7ee1d686d28197 0x2232129c9a710ad 0x19f4225844d0982))) (q (q (w 0x2b4443943ad8516 0x6bc3a9444b9076 0x2b3405b82c70542 0x136c5fb88050e3a) (w 0xcdc26e822117ea 0x158c004883b0bd2 0x88634f8c91004a 0x2e0c454c48b08d1)) (q (w 0x1c7464881af016e 0x21b46428bf709ba 0x8846488c610a22 0x24439886d0896) (w 0x94004886d14be 0x7fc6998c0e8443 0x31cc05b80410936 0x20ac40c83650542)))) (q (q (q (w 0x2b3416382cb05aa 0x20ec5258bf5100a 0x9419b858d10e6 0x6cc1b38aba8897) (w 0x2ef432e81128b1b 0x1634415828b05fa 0x1ee43c18bf70456 0x20ec439831b0fd2)) (q (w 0x153c36983370342 0x1d8c1d184f30aa2 0x21cc4e683970772 0x112c288811390aa) (w 0x22141cb8867004a 0x183c39b8689145a 0x13ec4e681a10e86 0x20ec18d863f0e7a))) (q (q (w 0x274c110800910e6 0x13ec089444b804a 0x2edc5644113945a 0x1c761b383650b1b) (w 0x20ac4f181131031 0x44e341883b0e3a 0x178a38ec9e31055 0x44c4e945e38ae2)) (q (w 0x1cdc344844b15f6 0x884442863f0e7a 0x21cc18d8867004a 0x3c2089c0091076) (w 0xbf417d81350316 0x117c29b859d088a 0xe9446689a308ae 0x355c39b868909fe))))) (q (q (q (q (w 0x3c62e2873d09f6 0x1fa43dc8783066e 0x21240c5c83b0636 0x285442a422190e6) (w 0x160c11085e88897 0x88457d844a8443 0x21242e2873d09fe 0x21cc18d80250226)) (q (w 0x1c3a089c0091076 0x17b42bf42218bda 0x492089c113004a 0x32aa092c3ef09b6) (w 0x9ba225c3950726 0xf9424a426f864e 0x137c1378bf700b6 0x2b2409285870896))) (q (q (w 0x24089836106c6 0x112e64880250b16 0x2124092808b10d9 0xd8c56488730896) (w 0x94004811306c2 0xd841b18ac9176e 0x274c00480250226 0xd8c2c6444b804a)) (q (w 0x15fe2f685e506c2 0x9400481130896 0x9639484968013 0x125c235816f18e5) (w 0x346c3d788208227 0x101c24d444b9062 0x1c3e0a183348b1b 0x1ca61b18d4300d9)))) (q (q (q (w 0x22ee4f188bb13f1 0x22ea4e1c36513a5 0x1c744334a158772 0x20b422087168e3b) (w 0x1c5e41e884b10ae 0x1792525c38509dd 0x10cc5ef4aa99776 0x2e0e0d78cde9577)) (q (w 0x16a5ddc33915e9 0x126a5e6c24d0286 0x1d400983ed0256 0x2f461b285e88257) (w 0x2c925efc07518f1 0xb344144bf18382 0x27ce19c89f2980f 0x205a604c1811005))) (q (q (w 0x303e432882913c6 0xc6c59a83390ca9 0x2f6c24d46558516 0xa2c5794bdb892a) (w 0x2144413852d074a 0x203a61dc84515e7 0x1d8a626c821142a 0x317a62ac62b1172)) (q (w 0x315662a8441189a 0x34745c783a50dcd 0x1b9e2a588571082 0x20dc4328c3b10d1) (w 0x20b43cf8ba8971f 0x266a5d4cc4d0516 0x20e4418883d0a5a 0x2e3c62a859d1752)))))) (q (q (q (q (q (w 0x1c8a373c54b0dce 0xac353869b01e2 0x30f45e9800b0636 0x1b9c5df836718ca) (w 0xcdc5db8afb0a1e 0x17bc2f085710bca 0x232460746e78012 0x1bbc37b86fb0d0e)) (q (w 0x206c50a882c971f 0x28b43b14a15907a 0x2ea439e8cb09753 0x231c59a4bbf942a) (w 0x2194434852d1192 0x2e3c68e48c7906e 0x231c5df883310ae 0xd9c0b7849b07b2))) (q (q (w 0x44c24e84a10c16 0x152c2b88c910dce 0x179457d8bb70bc2 0x182e004850f0bde) (w 0x1b9e423854d1099 0x231e42c854d10a5 0x11dc464c7cf17b5 0x2efe6608830971f)) (q (w 0x303e36681b30579 0x1e4261dc01301c9 0x1ba4371854d119e 0x20a2374c52d0f26) (w 0x30f641c88171176 0x2134373852d1761 0x31364258831108e 0x315629689a10f25)))) (q (q (q (w 0xf41a782cf0be9 0x1bcc65a80f08beb 0x356c04588390fca 0x1cf427d8a2d1272) (w 0x182c6378c4d1962 0x68455e8b868de7 0x2434466876304a6 0x1d2c3a484fb145a)) (q (w 0x31dc5178b6b05c2 0x3134379886f1972 0x24305850f18de 0x2114045886884a7) (w 0x1222129c25310ca 0x30f2529c52d14a6 0x2c1c1d78a53127e 0x6cc5194a5388fe))) (q (q (w 0x1d242818b6b1467 0x31e64d58c618dde 0x14b42a68bb11949 0x24287825314a6) (w 0x143c1298a531952 0x23245834a538012 0x29443b148c99196 0x1134575801894a3)) (q (w 0xe6c315893b121a 0xa2c37788b90746 0x207441787910dd2 0xee43f887c10f16) (w 0xb545198acc8dd3 0x1fcc34f86ef124a 0x1ba453982e11012 0x232442c883f103a))))) (q (q (q (q (w 0x143c52988710f2e 0x1ba6129860b0012 0x1a1c53b893f1059 0xebc16384890dee) (w 0x232c58385bb0182 0x21bc62e887708fe 0x182c00486e9107a 0x2f8440046e984a6)) (q (w 0x11fc2dd82c712da 0x2194434852d18b2 0x94c374883710d6 0x30f2129c60b0012) (w 0x183c2448ced150e 0x32c439e8743145a 0x3382374cb07075e 0x1cdc4768ca90a9a))) (q (q (w 0x2022374c6e91962 0x1cf4303887f131e 0x1ba440e8871134e 0x143c3798469014a) (w 0x324400485af0c16 0x11dc42b46e984a6 0x28b42448763075e 0x21bc63b89b30e96)) (q (w 0x182c374883d10ee 0x1ba600482530b5e 0x2114576887f1001 0x22143a183a50c1e) (w 0x21a4296831b166a 0x20dc40a886b10ca 0x94c2d78c910dd2 0x94e004850f0c16)))) (q (q (q (w 0x33dc59484db19a5 0x54414f460b89ba 0x125c66983eb0966 0x11f463d84db17b6) (w 0xb8430546e989ba 0x1bce5c784788c17 0x2e7419a81b10539 0x1f3c24d8495028a)) (q (w 0x1ba626e860b0dd2 0x143c2dac6f30b6a 0x2042442c00904a6 0x3c44204a3395ee) (w 0x12fc3b987d90f52 0x294e652831b067e 0x68447c4885910a 0xe9414f829d014a))) (q (q (w 0x17d61d285f491f3 0x2ec176848501d1 0x29ce49989e281d3 0x204441187fd15da) (w 0x10c30580e9097e 0x2214464850f194a 0x316a442c2530012 0x24129850f0b6a)) (q (w 0x232462d4af7910a 0x2216004888515ee 0x278c0528cf7105d 0x207427f868308be) (w 0x247a57bc84d074a 0x20fc2878af70e7a 0x94c4a5888510ee 0x31c59d4af78012))))))) (q (q (q (q (q (q (w 0x6f440486f7059e 0x20bc07487910516 0xee442c881d0c16 0x20fc57b88c910b2) (w 0x252c2878043110a 0x21aa442c2530012 0x244a58af798b2 0x94c004850f0b6a)) (q (w 0x232462c45b5910a 0x252c442886b0b6a 0x27ba129c00904a6 0x30460745b58342) (w 0x2e5c46848859242 0x28c213ac36704ea 0xe9442648c99a2e 0x2cee669875293df))) (q (q (w 0x2e3e5168ba91a39 0x11f43958433044d 0xda113c4dd17b6 0x31ea5d4c47d186a) (w 0x303e24b84950f9e 0x3032605cc0b0ba9 0x30f62f88c4f0f12 0x94a640c4ff1405)) (q (w 0x115a643c009187a 0x38459446c38d86 0x32861d286c2993f 0x20bc653c4bf1045) (w 0x298c18d80f09953 0x32ae3c587c10fe2 0x2742656cca5107d 0x20bc558891f0516)))) (q (q (q (w 0x32be692884c93a3 0x1dcc3ec87a901e1 0xe94361831b0882 0xa2c19f8c5b1967) (w 0x328262dccaf1952 0xa2c62d8cb79562 0x2b3262dccaf1952 0x1d0c3fe860f0596)) (q (w 0xcfc653891f097e 0x274443b4ca998ba 0xb8462d8cac93a3 0x112c4998aec997b) (w 0x213466d880f0ff6 0x35c40784aed9096 0x28b430789391ab6 0x247c39e874309f6))) (q (q (w 0x201a660c33f0636 0x3304416881b0bea 0x32ae65588769983 0xb1c1758aed1982) (w 0x103468f4aed85c2 0x13742a581b10b22 0x207c5ce880d0fc6 0x268c41c852b05d6)) (q (w 0x20c441f883d0116 0x16dc24182e115da 0x3632576c5b9197a 0x21ac672880115ba) (w 0x2bb456ec83710d2 0xb1c65e85b70906 0x32ca576cc870b72 0x32dc6578c5d067e))))) (q (q (q (q (w 0x136c6584cb3995e 0x65439e803918ba 0x2c422c88d109fe 0xa7c14e80a501fe) (w 0x32cc2ce8b9d17c6 0x121c6568caf18b6 0x321c2de4c5b8b66 0x32ce5768c5b05da)) (q (w 0x25746568ca913a1 0x2bb462d8c871966 0xa0411a813898b7 0x183c311837d0cea) (w 0x13142ac81dd09f6 0x60439e8743084e 0x247c19f8cf10dd2 0x213462687fb0636))) (q (q (w 0x16cc42587d50f4a 0x4e662d848315da 0x2344139807506dd 0x30d4070875d078e) (w 0xa7c0a780bf0026 0x167445b829e989b 0x1ed43f280f0916f 0x11f466981729953)) (q (w 0x137424d87cf07e2 0x22dc17e81111952 0x153427f86890cd2 0x247c678873d0e6e) (w 0x16cc19f81390636 0x2bb45ce8be318b6 0x16cc3748a2e9953 0x97421d88a28dd3)))) (q (q (q (w 0x13144d983170632 0x27541bf84c309a6 0xcfc35086db0e96 0x8e45f84a2f8302) (w 0x1a0c27188cd165e 0x1ba40ee8a2f09f6 0xe9414582cb0d86 0x1ef43f68807105a)) (q (w 0x313409c8ca90f0e 0x2f8c62d85b30906 0x31346558aed173a 0x16cc5ce8be30272) (w 0x4e662d848315da 0xa7c6698d3f044d 0x20e429584db09ba 0x20c441e808b1346))) (q (q (w 0x2bb45f185b30272 0x316c3798c5b173a 0x313416588268273 0x16cc2418add1002) (w 0x2b72113cb9d17c6 0x89c2de82c705da 0x8e617785bc844f 0x89c57b42ef8906)) (q (w 0x4e65768139190e 0x50604f8141017d 0xf44271854b1765 0x18ac45883a50ec6) (w 0xcdc44242278882 0x274418d83b901e2 0x1fc441f88591562 0x32bc529878b0f82)))))) (q (q (q (q (q (w 0x33dc0d7870e81e3 0x125c0a082a1053e 0x3c60788c5c87a3 0x16f424183d1181d) (w 0x31b45e643d1990e 0x1ba60a0829f0542 0x3c609c83d101e1 0x21ac25f83d110a1)) (q (w 0x32f4078c13901e2 0x4e41708c0e87a3 0x1fda078c3d101e2 0x203209cc28b159a) (w 0x288c09c881f1462 0x183c4f6844b0882 0x1cdc3a18683145a 0x21921e8ccb10e7a))) (q (q (w 0xf4441b884515e6 0x252c17082eb05da 0x16e416383370a96 0x23142b88c871582) (w 0x3c42f785e5176e 0x18ac45c822687a3 0x215c41684410516 0x20f4434884b1552)) (q (w 0x15c46438ac107a2 0x17bc2f28bb7118a 0x183c5cc40f181e2 0xb2c2fb42278e86) (w 0xb842dc43d18516 0x17de49983d08897 0x54e0a9816b0309 0xa920c2cbdf0bd1)))) (q (q (q (w 0x2edc57c42a58342 0x2b32315c5e10bca 0x298c417881d14e6 0x1da456b470f9012) (w 0x192c08c4769923e 0x3c661e80f08c97 0x9242cd842d087d 0x12943c4878d0ba6)) (q (w 0x6bc101442d8946 0x1d2c27f88b6910b 0x27b60cc82a093a3 0xdf24b1c2ed12c5) (w 0x70c2784a538502 0x2041c04ac18aa2 0x9440274add80fe 0xe361c68764809f))) (q (q (w 0x348a1f0c3f907c1 0x7544ca43f985e6 0x265664280508ecb 0x9d2510c0591441) (w 0x1645f7427584ee 0x2bce5cb8c2a95db 0x2c9200dc01b0c29 0x30040984615803e)) (q (w 0x2b9e0408ae68263 0x312200cc4eb0031 0x136c64944eb85d2 0x6e03f801a95ef) (w 0x4c257cc011193d 0xfb42ef41318022 0x2c9612485968bbf 0x164a2f1c5ef0bc5))))) (q (q (q (q (w 0x182a207c599081e 0x285442b4bb3984a 0x178e1b285e2942b 0x2f365cb892911a1) (w 0x13041de45e38bc6 0x19f450f88b697df 0x11625f8c8f5121a 0x2a8439e4c0189fe)) (q (w 0x20ec42a8aa1923e 0x26f2607c0f11092 0x17b462787891816 0x3c46078873137b) (w 0x30b2605c0f119c6 0x26ac3a44c0f897e 0x25964b2863e984b 0x30ae26d84dd00e1))) (q (q (w 0x1294197878d0ba5 0x31262f8878f0946 0x24424bec36112f9 0xfc4694491189b6) (w 0x1ca6039872907e3 0x5a2626c1271a0e 0x31320b4c9110252 0x25542e8491186c6)) (q (w 0x2edc4be85e492ab 0xd8c2f24c5b8bde 0x17bc5db8715190b 0x10b43c74c9391d6) (w 0x327e5898228885b 0x24a45cb856115e9 0x16c0908d2e8ac3 0x9343f34ca99622)))) (q (q (q (w 0x3132655cb7f0362 0x31360b4800d18d6 0x1c6c037806d181d 0x31ae26d8c0f9856) (w 0x20b2659c1811011 0x21a443b881b0fc6 0xd7406e8920996f 0x3740f8800a81bb)) (q (w 0x3741ad8bb281bb 0x136c2d08c0b181e 0x90c1b6849a81bb 0x302c63581f18252) (w 0xdb626e894b0b42 0x17f25d9c29b0621 0x2c7c2f44c0f851e 0x314c5f784f2963f))) (q (q (w 0x2e8c516828f051a 0x31ae4d381bd0e7a 0x317465ec4bf0f2d 0x29444982a09983) (w 0x1cf427d84ff1406 0x335e6608c5d0b82 0x33ae61e836d05d6 0x2132677c5ef12d1)) (q (w 0x33bc6758d17897e 0x1d4c0c3829499d7 0x280c1d080a50126 0x13fc5788923142e) (w 0x17045f8873d0d92 0x11046608c5d1746 0x302c17982e1054e 0x30f41b68ceb0b42))))))))) (q (q (q (q (q (q (q (q (w 0x21dc63b8cb6852b 0x202405480188d93 0x24c25f87f1103a 0x291c5018af10742) (w 0x13ec27f86cb142e 0x32f45d185c10e7a 0x1b242208cd705da 0x33ac61e836d052a)) (q (w 0x1a6c2968c6a8033 0x158456587190d4e 0x345c88b8d001e 0x17bc5db8c850016) (w 0x1684605801911d6 0x666758c3d06da 0x302c00c8c5b1a2d 0x137406e40198b42))) (q (q (w 0x5fc1918a5281bb 0x1d0c450867b0c1e 0x15646b2888900ca 0xd142ee892d098a) (w 0x85403180ce852b 0xad459786290596 0x167422285fd0382 0x18e31d8683068a)) (q (w 0x117432883a1155d 0x19ac05281a100c6 0x186c4da8173053a 0x3b42e28b6f062a) (w 0x1d2c3a484ff121a 0x18e29a8537052a 0x115c147828d1699 0x33a10ac4ff0ca2)))) (q (q (q (w 0x2ff415a8b2f0596 0x8541a2859d088e 0x17742ac86270c76 0x1314261868311da) (w 0x18c2e0873d0e6e 0xbcc0ee82eb15fa 0x144c3d487d90ee6 0x208c1a288511082)) (q (w 0x5fc19186a480c7 0x22246b288a10e86 0x156414ac345098a 0xb246bd82b58aae) (w 0x18c4088d790fc6 0x215c26e80dd1046 0x1dcc2d08c0b187a 0x214442087a90fb2))) (q (q (w 0x215a031c01910b2 0x18c4298c3d0116 0x30b2031c0191082 0x23ac2f78bb7190a) (w 0x31343948c2c81bb 0x6406e806286db 0x12ca00cc5a11816 0x29045bf40638242)) (q (w 0xdc01c82c088bb 0x246c48282c08073 0x1d7409480e106ba 0xb9426d84dd0072) (w 0xcbc1f589e88073 0x25bc4aa46298b9a 0x1a9606d89848cd7 0x1ca623b87cf0929))))) (q (q (q (q (w 0x205a491cb050935 0x2e524aac8650fc6 0x724038496f86b6 0x11d439583931412) (w 0x126c5d28496930b 0x23f448289209407 0x33dc0cc8c1c9413 0x29061708b8715f2)) (q (w 0x2be63fd82cb1041 0x11dc23c87cf1245 0x2d362f88b709247 0x21bc466892b0a05) (w 0x1714378873c9257 0x31e442546f19256 0x13a2378c6f1108e 0xe9429689a70c2e))) (q (q (w 0x1bc4422886910ca 0x161418a82050366 0x2fc21a829f0a96 0x32a402b83e5087a) (w 0x1ad40d081af0356 0x261423e80e31a7a 0x2dc401c85bd1372 0x104172896f0a1e)) (q (w 0xe65a68019157a 0x268a05fc5f10859 0x1b469e442d8f3e 0x13740f88c2b00de) (w 0x31ec24d461789b6 0x6ac26f83950726 0xbbc30b89b90f96 0x143c00c803905d6)))) (q (q (q (w 0xe430b8c6e8073 0xe62878019017e 0x33dc5bf81411765 0x2fe55e82e1170e) (w 0x205c4aa82c90569 0x14dc3bf87b50fca 0x10b44d18d7b0a5a 0xad462a8864856b)) (q (w 0x1b246378d03074a 0xe405f8c490c2e 0x9ac14440398032 0xc4205fc59b0b22) (w 0x7c401d42198432 0x143c17741f189ba 0x206c4f1882c84d7 0x1c3c41f42b5907a))) (q (q (w 0x10b66c6886885df 0x11f201cc03901e1 0x228a01bc03b006e 0xee3bf87b50fca) (w 0x18aa078c6e71089 0x6600c80390bde 0xe6039807507e1 0x49c6a18d0700d9)) (q (w 0x25441143f18072 0x166e2968d0a812b 0x1f9a30bc20904f1 0xb944b7462b848a) (w 0x1ad45cb8a088d6b 0x1bc61728a068dcf 0x1c3e26b84d9006d 0x1f2e007800d006d)))))) (q (q (q (q (q (w 0x136438d84bf002d 0x2972451c4d70fcf 0x86c188458d8b1a 0x4a42c688b29257) (w 0x40438788a28b1b 0x6462484d909aa 0x255664f83129147 0xc424c2c3451059)) (q (w 0x1cc4aa4a0996fe 0x2d361b08bc494bb 0x141a32cc6590305 0x15a45fd43c5878a) (w 0x17bc4758bb7172b 0x2e8e45180190a12 0x2e96093836314b9 0x2e8c1b1857309b2))) (q (q (w 0x4aa2b9c0191146 0x4ae24d8495028a 0x2e525d1cc210ea5 0x2e044fc4b958a12) (w 0xee40de82cf018e 0x2ece242896c9703 0x209a50aca1510d1 0x183c40088371732)) (q (w 0x32c439e8743171e 0x23142a58409142a 0x22bc4998acc942b 0x28566778a149267) (w 0x2e3e5c0859d06e5 0x2e345c78cef1595 0x32142b080dd1926 0x178a06ec9e1142a)))) (q (q (q (w 0x37606e85e506ce 0x3722f1cafb1515 0x71a06ec5e31766 0x2edc06e45e385d6) (w 0x3a45c7871481bb 0x3764a580dc942b 0x2bee572877d0a51 0x21fa2fbc5f71731)) (q (w 0x2f4a43fc4851922 0x1fcc3774bbb9776 0x60c0a3814a97a7 0x126c26d88ee828f) (w 0x17bc06e414b87de 0x34cc26c81f881bb 0x15a446248ef973e 0x29d206ec0dd183b))) (q (q (w 0x15e40c24a758bde 0x5bc26b8a029843 0xc42624c5e91857 0x313664183270482) (w 0x2e6a62ac17f06f5 0x2f6c1fa8a0300ae 0x21b4296887297b7 0x31ae21f859498b7)) (q (w 0x1582637c4d91a69 0x272c1af85791b02 0x18aa63dcb4d054e 0x75c143859504a2) (w 0x126c214842f0a0e 0x2fdc26c80710252 0x22cc63741d797f6 0xd8c5fd84d703ae))))) (q (q (q (q (w 0x2d3463d85690bd2 0x18ae26b8cba83af 0x2c0c60c852d1401 0xc141848b911592) (w 0x162c24d84350252 0x2dc6264a0189f2 0x1364500849303f2 0x7ec5fb849d09ae)) (q (w 0x274c53385e106c6 0x3740eb8569169a 0x17b420441d789aa 0x102621d8a7883f3) (w 0xaba0fdc0dd03f5 0x20b416b828b197e 0x32c442b883d1036 0x1c9c392890d112a))) (q (q (w 0x11bc15744938b46 0xb2439e8ba10d06 0x20ec41589a70516 0x21b4439881918b6) (w 0x142c4e1849310aa 0x30aa237c9d3066e 0x2dc454449380ea 0xda447788a997ce)) (q (w 0x44c24e846f0926 0x3740fc89d31922 0x1364036446f83ae 0x1d4624449389ae) (w 0x308413983c49387 0x22a41e2c5e906d2 0x135c1e249d38026 0xf141b288ee878b)))) (q (q (q (w 0x75c2f489c313a6 0x127c24e80dd08de 0x1354315856903f6 0x352c24e8c4c83af) (w 0x2c145eb8497078b 0xf0c23e84770902 0x2d3463d88b515e6 0x44a237c1d70ad2)) (q (w 0x15a42f4849515ca 0xfd45ee462b88de 0xfd624e84d709f2 0xf0c6108c3511dd) (w 0x94452248ef80ee 0x9a43878595049e 0x23bc579843f07ea 0x17a4315849d17ee))) (q (q (w 0x270c0eb846f0ad2 0x21a20ebc4d50ad2 0x337440b425197d6 0x16521fac86510a6) (w 0x11be1438207049e 0x92141c28318d5 0x2c144dd89cb15ca 0x11f424080a102da)) (q (w 0x125c3e781fb0e52 0x1582315c1d7092a 0x2c4c2b8856f024e 0x28fa394c2a71396) (w 0x8fc10d804103b6 0xc2c05d82170482 0x243948b111442 0x1020edc1d701ba))))))) (q (q (q (q (q (q (w 0x33340d7820105d2 0x206c10bc1b3050e 0xee416689f912b2 0x86e4348857105a) (w 0xee41fa821712b1 0x269c4298c071052 0x243445c821b1a4e 0x238210bc7270e5a)) (q (w 0x85c2d38c69058e 0x240ed835f1622 0x127c24e8bf703ae 0x26d20edc0dd0c56) (w 0x322c26983190876 0x17a41d983370302 0xeb4311882d17ce 0x13042a585510a9e))) (q (q (w 0x22e436e876309e6 0x1c9c396872f121a 0x1ef43f687870b46 0x21bc42b83b9107a) (w 0x127c0ed822b10d2 0x85e0eb862b17ee 0x86e14381af040d 0x76e0ed8b4b042d)) (q (w 0xbc210bc35f0e51 0x1184641829f035e 0x85c5bc8bf51246 0x2c445fb81d701ba) (w 0x76c1d6c62b093a 0xebc1e689c887eb 0x19dc53488888e53 0xdec1bf83191142)))) (q (q (q (w 0x152c2a885e9066e 0x107421d872909de 0x24d436e860f09a6 0x1cb439787311172) (w 0x201c16c85ad0302 0x1fb43de886f107a 0x127c5a588690f0e 0x12043158bf70456)) (q (w 0x76c0eb83f50de6 0x2ef432d888883b7 0x13cc26085510a9e 0x13ec51689cd0ec6) (w 0xfd61dc89a70e7a 0x2fdc11582171056 0x21b43f487b903f6 0x7e442a887310ce))) (q (q (w 0x85e0ed80dd03ae 0x152c0c082c7163d 0x22a43b18805161a 0x22e4307839717ce) (w 0x31c43a18d0f1056 0x1ee462d8cb107ea 0x21541dc886d0fd2 0x21cc41d831b10ce)) (q (w 0x85c0fd8bf70456 0x75c06e81db03f2 0x17a210bc3ad03f7 0x31cc4dd87550c86) (w 0x11f4582816d0142 0x120424a84970f9e 0x802050c1d70de6 0x20640d981af050e))))) (q (q (q (q (w 0x1a84341871d055a 0xa2c19c82cb1732 0x23c44542019056 0x3ec07e827d0346) (w 0xb1c40c838102ee 0x10e41e782a11936 0xe6c4e684d30342 0x13ec30386dd0c1e)) (q (w 0x1cf43a087431a1e 0x1fa43dc87830b8a 0x8040c0886d10e6 0x20140508bf708c2) (w 0x20ec240831b0082 0x75c10b86f3190e 0x3740ed81f910e6 0xd0c44640a183f6))) (q (q (w 0x20dc128882683b7 0x7ee26e814a83f3 0x9241238287147d 0x16429f843f0b2a) (w 0x158c6bb81fb1396 0x75c06e80090142 0x12744538c6a8403 0x9a465d81130942)) (q (w 0x32ec0124113932a 0x44c2f4421780a2 0x13743ac80a10ac6 0x37400480a10442) (w 0x1c9c486820103ae 0x331424b41138b46 0x1a74663425180a2 0x4ac0388529016e)))) (q (q (q (w 0x4ae26e807707de 0x12845fb88a70226 0x8040508563042e 0x136c522806c8227) (w 0x10fc2ca8249048e 0x2fdc24e88a709ba 0x91e03a82510942 0x3742b180090226)) (q (w 0x2b22089c0a103ae 0x80410b42499222 0xa0c56442178142 0x2fdc24e88a70256) (w 0x75c64382170942 0x44c05085630402 0x75c643824701ba 0x28605085630402))) (q (q (w 0x37626b84d900dd 0x44e21783911405 0x2e7a095c3d90935 0x21a20ebc07507de) (w 0x27643fc420189de 0x73614281cc842f 0x7461b281d10589 0x185a089c1130935)) (q (w 0x2ed44d3424784f6 0x2d044254251874a 0x103a141c849108e 0x243c411428584d2) (w 0x17f438643ad84fe 0x33601780cc87eb 0x2e7a30bc8fd1595 0xc5c45043918722)))))) (q (q (q (q (q (w 0xde411682f88c57 0x15c445f42f9862e 0xb3426a82828c87 0x212c41888210636) (w 0x243465887168507 0x2e9a32dc7270e4a 0x21cc4158c5b0882 0x196c2d188491076)) (q (w 0x2f145a6836509aa 0x196e050864308da 0xd8434ec5710bd1 0x1d565f588208e2f) (w 0x212c418857117a2 0x184438b80a10c86 0x130425e86268eb3 0x1e0c4d3873d042a))) (q (q (w 0x21b422087e90f72 0x15c45e8882b10e6 0x1d64605884902d2 0x28423686430cb6) (w 0x4c1c8416984aa 0xabc060847d078e 0x11dc06d848c842b 0x304593439188fa)) (q (w 0x6bc151465b855e 0x15c45e883ac8eb3 0x20f404588388f9f 0x6240f086148117) (w 0x27c433e83d30dca 0xe9414582cd05f2 0x183c65887bd105a 0x243432b897b112a)))) (q (q (q (w 0x1c9c39687250e62 0xebc141808b0b46 0x2f6c501847d0222 0xcdc5e8807709ae) (w 0x190c3e785710bd2 0x22e05081690e2e 0x207c0f0c90f1961 0xb3410a4283907a)) (q (w 0x2254658882d0516 0x1cc3938725121a 0x22c2d180770506 0x15c45e885e9066e) (w 0x190c38b81690f9e 0x31fc56785948117 0x20f42be826900ee 0x15dc2f484d5190e))) (q (q (w 0x196a10ac727121a 0x1dc416828b059a 0x13544ca833717a2 0x1c9444a85770bd2) (w 0x5a41d68215123e 0x190c045857717a2 0x168c393890d0e2e 0x5a62d588208117)) (q (w 0x21cc34e83610315 0x22c05086431092 0x642bd88c48117 0x260a045c0a10116) (w 0x62e1d289f107fa 0x85641c83391051 0x1d6a06bc0d71185 0x269c4254283862a))))) (q (q (q (q (w 0x1c9c48680a1108e 0x184405088210b56 0x22bc06480aa85f3 0x186c31a8aaf055e) (w 0x291c2e483a10c02 0x32648688f50882 0x214a17cc9bd05f1 0xbe442b882313f6)) (q (w 0x10dc2ca42f9937a 0x49c00a8a0287fb 0x15bc2b0857d974a 0xbe4153808b1396) (w 0x2845a5884a85f3 0x190e30889bd05f2 0x26f43218b4b10ad 0x15a42f442f985f2))) (q (q (w 0x21cc128886c8c87 0x28417c88551092 0x18a41214251937a 0x49c683866b00da) (w 0x172c10f85288487 0xbe61f784951ab2 0x1782314c6cf04a1 0x94217cc57505f2)) (q (w 0x1a6c064465b94be 0x3400786a70056 0x22542208a2b0016 0x1cc43078b370e4a) (w 0x23d450b82cd066e 0x2844be85ab0e4e 0x22c57a83631722 0x7ec32d83630c52)))) (q (q (q (w 0xfc42b040c984a2 0x196e153835f16a6 0x126c09484db002d 0x3241b683ef09ba) (w 0x94404586290cb6 0xe41b182428193 0x922121c2f91592 0x3241218125824a)) (q (w 0x20c2064c2510116 0xeb4308884b0eaa 0x90e05086290192 0xd9c5c8800b12a5) (w 0x32452f899518ca 0x22c12882430c52 0x47c4538bce8487 0x75c448849b173a))) (q (q (w 0x75e1f785750142 0x18a4121824996a6 0x302a121c0c904a2 0x324050824309aa) (w 0x15f43e540c984a2 0x90e064808b0b1a 0x11f2128c00b0f95 0xbe60b8816f0226)) (q (w 0x32404582510c86 0xebc36f81f886db 0x17a41b682430a96 0x22c12882f90bf6) (w 0x36424641f98192 0x2840fc847d08ee 0x7e6064808b04a2 0xbe405080d70919)))))))) (q (q (q (q (q (q (w 0x9440fc80e308f2 0x1b3c0fcc0c90116 0x5bc0b88af68487 0x126c1f584b3029e) (w 0x297c050816f092e 0x22c12881f90486 0x123437941f98192 0x23040fc42438142)) (q (w 0xeb64dc8b9e86db 0xe461d6842f0721 0x26220c2cabb0309 0x1d41e188ef07ca) (w 0x28408080708afb 0x7e426b84d90203 0x6645e0458d86da 0x12cc20a85950512))) (q (q (w 0x48409483050202 0x125424d8009173a 0x10bc1df842b0bd2 0x7e4064808b0866) (w 0x262c680a106da 0x177c24d843d00c5 0x2840388d3507da 0xdb42f485e113da)) (q (w 0x26e407280ff0206 0x11f40fc80750b1a 0x15bc064800908ee 0x260fc81fb03f2) (w 0x7e4004856f1395 0x3240fc81850013 0x23bc1f28bdc80c7 0xeb207fc0750786)))) (q (q (q (w 0x75c07f8075085e 0x90a080cabb0bd2 0x3fc080847d01b6 0x17a4031836d03ae) (w 0x2406481f91576 0x18e0938a028013 0xc7407fc0090afd 0x49400480a11092)) (q (w 0x3fe07f80090116 0x17ea080cc3316d9 0x3240458ac905f2 0x15f41c841038012) (w 0x3240818075030a 0x40e36780ff0142 0x2122092c227123d 0x284081800903fa))) (q (q (w 0x13540c2c00910da 0x61426d83c68333 0x5c452f41998332 0x924564819908fa) (w 0x614045800901fe 0x5ca004c0c90206 0x17bc004408b829e 0x3fe64e8cf28193)) (q (w 0x240648a0f0031 0x83c17d40098142 0x2c00687188143 0xd7c2f240c9801e) (w 0x169414589f28207 0x2e5c4948616830b 0x75e16588048333 0xaba0fcc3a51091))))) (q (q (q (q (w 0x20d20abc15902ae 0x135c38d41598012 0x218c45180b709b2 0x11ca0fec4b503f7) (w 0x1674147828d17de 0x35606a8c22844f 0x1b641eb801b09a5 0x6e36088f512f6)) (q (w 0x43a121c44310c5 0x2f4176848517e6 0x24c09e889a821f 0x9f419d8ae88493) (w 0x6ac0e4820285f3 0x110c220884e8407 0x168c47484f2863b 0xe462da845a86db))) (q (q (w 0x16a027c04f063d 0x12e4412431f999a 0x5240b38182875b 0x59e28788f28293) (w 0x20b43fb8769103d 0x361441e4183905e 0x1eba1ebc8071036 0xc7450643e587f2)) (q (w 0x10ce1a2882487db 0x10f6430852d10b9 0x20b2259c79710ed 0xfe4664457d8f3e) (w 0xe9446a43f994c6 0x2084414882d0afa 0x20fc2598c888aff 0x21022c6c9ef1562)))) (q (q (q (w 0x2d3a18ec3ed063a 0xfb6188830b02de 0x15fc2efcb731059 0x184656f863e8aff) (w 0x185e55880090639 0x20fc62b8957123d 0x12fc2c6462993de 0x20ca2bfc4d50afe)) (q (w 0x215c3fe88590ed2 0x2cc457782c70afe 0x21c13f457f890e 0x163625f80879082) (w 0x27d42c6862910ed 0x296a2bfc57f05da 0x1cf426184c50d06 0x1ea413f8cf10592))) (q (q (w 0x167422084470fb2 0x34946518c5f0c2e 0x1da22c6c0950c2e 0x30f4651858d059e) (w 0x254519831d18be 0x2562bf83f90c2e 0x1e3464e81451411 0x17c43c7832b0ba6)) (q (w 0x2542b987b68aff 0x2be43b48830812b 0x2a8a2c6c7fb109a 0x23b43448163125a) (w 0xa2c53b87950f8a 0x60c3b489930e6e 0xfe43c0831b123e 0x20220c1c68308da)))))) (q (q (q (w 0x60e0c1882f024a 0xa541ce8447148d 0xdec029827d0646 0x183c262892d15d2) (w 0x60439b874311da 0x20343fc87811806 0x207c41f87a10fa2 0x16340c18cb10ed6)) (q (w 0x60e34184ff07f2 0x22241d284391531 0xf945a28ab50372 0xb2c601828b0ca2) (w 0x20b44258877107a 0x1e1c3de88071036 0x1a0c29181830fda 0x20f43bc8a2e8307))) (q (q (w 0x1e1c3de881b10ee 0x1cf41d98cb10fda 0x258c2b984d50306 0x21820c1c509012a) (w 0x204a1d9c8770972 0x13144da87ad0fae 0xffc4a184b90986 0x17042698d6706fe)) (q (w 0x1b74307866916de 0x1d3c3a884ff121a 0xf4a1ffc74b0e92 0x196e49a86af0e52) (w 0x17246b2827d06fd 0x10ec32d87410d46 0x1eb40c0803d074a 0x32dc7dd0eee)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372529668),(2,16980213949),(3,968378385838825631),(4,2089179),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,963876983758012502),(12,136904634491092),(13,12581039788026109460520),(17,188186834760201105790816354310),(18,8117553797861740069022),(19,108209781791902498289950756),(20,117658147291287),(21,106663500726279),(26,106663500726409),(27,118210520432786),(28,1058466322043068575),(29,579387977797812130688010534940),(31,145138219417609),(32,1245321),(33,1376393),(38,15089778950057228369924),(39,1153060607660564669),(40,129207382008003),(41,11806479191216153272361),(45,13691617436),(49,8634062628077182607519),(50,14942214005766452543494),(51,11806195463340117188633),(52,10921215616363648040968),(53,1720444883556614191),(54,106663500832914),(55,106664373272722),(56,113812473921682),(60,833266547921559714),(61,8120729636),(66,210015244574767),(67,9298122900030586798162),(68,120960574849171),(69,9187473947590642647197),(74,76775977064526835845873832),(77,10404224894390134603803),(80,94904624722236330264117283),(85,1243008891927830546),(86,1243039678521843730),(95,9445795942808658739368),(100,1053955574180593770),(101,140203370438839),(102,193134968324319696343904960528),(103,10256777031044749778962),(104,10256777044239291965458),(106,127008022667415),(107,104465886863513),(110,15503581330),(111,968380583385489559),(114,819742003801809042),(115,963857191877664914),(116,75263528436841001277137032),(118,229253879095315),(119,153941828894725),(120,9371999958215322099796),(124,1121515618521759768),(127,9187473960785855938706),(128,9408915964910835785887),(129,140754602647735),(130,128457740315971775393415238),(133,9297996782744386895935),(134,9187446923243293974664),(135,1121513415740956808),(137,128657558921370),(139,1712331),(146,68723436609561),(149,14698102859),(152,9335034398176925941915),(156,792336636875809024012833980467),(159,15495535255487798001684),(160,116558635663509),(163,118761551306910),(164,12684894363),(165,1058466322848374946),(169,66497967581803813602001044),(171,11437233557518980227103),(172,140200215527482),(174,1270064574820999191),(176,206716306530329),(179,16711876777),(180,1693470020338655316),(185,1121499672852316308),(187,1261038684069896200),(190,180334269095953),(193,628949711471127901918792695976),(194,544967994263396374),(197,1139513518182801490),(201,15384809760547429187619),(204,927842140230500392),(205,855787295844130979),(210,1765455588378394630),(211,1315075283132653602),(212,66526158405699),(216,94569275629730),(219,1612349146650714147),(226,10846928735012546469922),(227,102816686645417),(229,8560329682881567023240),(230,8781505963632006348969),(232,1148518522038804630),(235,1116976278525124663),(236,1035923583082487970),(237,2089281327771851134103541122203652),(240,1053944575775678519),(243,115463336817676664395079716),(247,96724986320915936273833992),(248,1058466322311561403),(250,1049443179064270998),(252,136353669906501),(253,76775977064511988210581594),(254,76775977064511988210581591),(256,13209003790334295916614),(257,8560118013149324796040),(265,1342130966160039973),(266,1053944579600760895),(267,96720928442545886531616816),(268,103366643802266),(269,1044936280230928520),(270,10182985580287610781717),(272,17114833131),(275,6936839126393130021501752999804932),(279,1711507513290498174),(284,1121523865060974745),(286,1914088669464338473),(289,1144034160575946835),(291,8781505959233354866731),(292,12629004750034642023317240070635831300),(293,9445804950007913496744),(296,118211325837470),(297,1135035214638833850),(299,1342104578082299938),(301,25300672537),(303,1342104577746755623),(309,136903627448473),(311,1157553209889628323),(314,9408961005304552087735),(319,1711506411228708950),(320,1369121227842879528),(321,103911969505305),(322,9445804950007779418287),(324,97318457409704),(330,172884213165487011647700917073015084204036),(338,103366442254373),(341,124834799207883084621340695),(346,93701049016916508178088039),(348,824250551969702036),(353,139102986395804),(375,5152192608034462032235679141650488),(380,1441184319506030617),(391,995399983804268701),(398,119861130461267),(399,918837690426007708),(407,139101912670395),(421,118477608298068373619736582),(422,544996034964029478),(425,21103076649220553042591711637287256068),(427,11437553313642615029791),(428,122106156644342787438133278),(437,139650796044470),(438,66527366266918),(441,3800421137435416928281),(443,11437526295343385591830),(454,119860593516741),(455,1736901),(456,12544614679188678934565),(462,3791242392715865111832347824879312316426928132),(469,13691822274),(470,119858982281270),(472,188022327369750),(473,139654889947260),(474,1441184869865873447),(475,180326819815432),(478,2089303612203088261587729672962052),(482,8154447286008554930324),(483,126457663250626),(488,1396163717200535577),(491,792357794332224581302204989500),(496,1486237360290619461),(498,93701122785810777024946214),(502,9372022453122037629098),(504,9298217479471321538719),(506,13540207406371123019780),(508,139650460467263),(510,1071986469256953937),(511,7768702670835288657977487651176480),(516,200560190634605774638665482244),(519,1153052362061496496),(521,130306423758996),(525,180325209112584),(534,1711506412302450790),(537,981884782848458815),(542,1135035763588440154),(543,14027440332),(549,140754200363191),(554,1603328202158407701),(558,128654538793125),(567,71939646493170526301003912),(580,1612358492768493638),(585,15503450258),(597,138553297944788),(599,106395655219750747506909202),(601,1144052859521712237),(629,1139528917520294041),(635,6166545782858877084547714145001492),(637,3449189),(639,3449173),(641,1612358492768493606),(646,136904701575337),(650,752167665607172152),(656,1441211808303480877),(657,3449161),(672,139104127639708),(673,25233924121),(688,9408767321931125080118),(697,136903896236219),(702,1135035761172521014),(703,139104932552872),(704,140204713124055),(707,120410819035293),(710,76774611802785801894338644),(717,8633895951455629451327),(719,28991701042),(725,25233924151),(730,12348334101),(740,25502392365),(743,1139541012685193369),(751,1135009372893061174),(753,136901748433065),(762,633863687309299582816426991641),(763,562997786136993817),(764,23891779661),(765,17114833086),(766,14647012050793696116740),(767,120960574455877),(768,14794631044877875544068),(769,136901815623844),(770,23891632205),(771,3449113),(772,140204713017532),(773,1121525515268055208),(774,117110606168217),(775,3547457),(776,170982447603772),(778,25692736024507482068238342),(779,117661972283475),(780,1333096279047479334),(781,14610163604140780027908),(782,14794640053176776130566),(783,14942204997467551956996),(784,15975105570906134839331),(785,14351918195407746891782),(786,18444864051511679574884911520489275398),(787,14610172612439680614406),(788,9371909876325425332349),(789,118779765956988535008526340),(790,15089787958356128956422),(792,1582141848636421320928960001998854),(793,3252501),(795,3186967),(797,3252503),(799,208915598762044),(801,17114652862),(803,4464391319804625338390),(804,3547417),(805,14351972229807048187922),(806,3219739),(808,28253503538),(809,102815747006615),(810,563009331009085466),(811,3416379),(812,12349350046),(813,296761949533620591631697689052618099597337),(814,3252517),(815,188180185631299740482142339076),(816,3252519),(819,3449129),(822,3219755),(825,3416411),(830,27985068082),(831,3187055),(833,3449143),(835,3547447),(836,3383611),(837,3219787),(839,112161528783004),(840,3219821),(842,307032101584110996091390001156),(843,8154442768665032343698),(844,846777896626626708),(845,106663500726277),(846,17114316975),(850,7932928714643200041113),(851,106663500726289),(853,5704925220),(854,233650919079944),(855,3514697),(857,3187019),(858,1121499123834806441),(862,8120868946),(863,1153060608599883932),(865,46734747664434),(867,3383639),(868,76776087758510871064936572),(869,3449175),(870,3800421137436423536662),(872,981891382267494490),(873,1117013668229980356),(875,873800593164091450),(878,3514721),(879,66527836299334),(882,767598993546580010801077567526),(883,9187406393047214530718),(884,9298113878537547243672),(885,2924865),(886,986400481130938538),(888,1121523313560445097),(892,3383659),(893,3416427),(895,3481963),(897,873790697559441448),(899,1720477324451766382),(900,128656686538949),(903,15503909010),(906,927837191354384408),(909,1144020968852832382),(910,93700901641122298884218921),(911,1135013769598091388),(912,873798394140835894),(913,954869784503271508),(916,84632739837806343574781977),(917,15436726471),(921,195720317870121),(922,3800299527601094262825),(924,118210789105823),(925,1441184869328953369),(930,1441182670104338464),(931,1396148323836420134),(937,101166345371796),(939,117110337765523),(940,103365704229012),(941,66524614721561),(942,968378385838825619),(943,6973698017312745242760),(944,9187446939738250166418),(945,196819964190807),(946,8523364145387386757278),(948,572025876112670745),(950,8120844338),(952,1035932928931324066),(954,990909029701664916),(958,1941701),(960,100066833662009),(962,1139541013624758459),(964,139103053766828),(966,16980484252),(968,108208232837426736717086790),(969,195721459228740),(973,972895730032459929),(977,819747501359702073),(979,11806479189566885912624),(981,8781713157803979694253),(983,11437260581316170539046),(985,139652607492183),(987,17047437526),(989,119861129764954),(991,14631485567),(993,119861130461268),(995,140754468823260),(1001,22817759317),(1005,572017632728301606),(1007,981897980142665818),(1008,572023680311025726),(1009,572017632728244265),(1011,1144041313308000402),(1013,25233924137),(1015,94569275646117),(1017,229260523446379),(1084,12617809977),(1085,100066833408057),(1086,38387342839901100647579680),(1087,136903896244377),(1088,196825936879654),(1089,66525956866098),(1090,8560118007651766681736),(1091,25301065836),(1092,14462598659850004201478),(1093,1582191371073917402547305542893572),(1094,2089281327771555914135819929124868),(1095,1720444884026351671),(1097,23892107372),(1098,3383607),(1099,76171477256712379035877500),(1100,4464575970687882510377),(1102,1121517267924459668),(1103,14351864145614343290884),(1104,14499483139698522718212),(1105,1144051209248342203),(1106,17181941973),(1107,15906726044),(1109,229253879316500),(1110,93695551328666912121307177),(1111,93694961032856553415655449),(1112,3481957),(1113,120960977428627),(1114,140203705983135),(1115,1531327239747706931),(1116,3481959),(1117,463909248486006825),(1118,8121057348),(1120,17114833103),(1122,17114800366),(1123,9371999949412451016790),(1124,495452587819458601),(1125,136903627808918),(1126,23891451940),(1127,3383655),(1128,136901479940246),(1129,116554340130821),(1131,197370860912702),(1132,196819494297679),(1133,1369127825113989160),(1134,139103053717676),(1135,27649843256),(1136,117110606332057),(1137,3088681),(1138,8120631301),(1139,196819964190799),(1141,140204444180655),(1142,3383679),(1144,69827109437495),(1146,3416405),(1147,7248502869),(1148,103366441738322),(1149,118761684787223),(1150,100616656699542),(1151,193521361985568),(1152,66526158405688),(1153,129207314702490),(1154,113262516822174),(1155,1153058408234655928),(1156,1121523864994226360),(1157,562984042241654809),(1158,3416445),(1161,68727597400120),(1162,127008023011478),(1163,140754603008190),(1164,990910679573176515),(1165,129207314800794),(1166,3481897),(1167,25502392379),(1168,136901949841558),(1169,8486488680986473578648),(1170,13209012797539590586406),(1171,139100973129882),(1172,113261375971486),(1173,846779545894019226),(1174,210015244378174),(1175,3088705),(1176,3449209),(1177,309511306245583695217347149849),(1178,3514649),(1179,23622975513),(1180,2916357),(1181,3416421),(1182,18858582072),(1183,140754200232119),(1184,196825936937063),(1185,1441211807900737568),(1186,2891897),(1187,382849953355268116),(1188,140204444549336),(1189,17114800363),(1190,127005875314838),(1191,3137657),(1192,69827109437502),(1194,8633932013241286017178),(1196,544992184458739750),(1197,1261038683667202056),(1198,136904768684215),(1199,14429634631),(1200,544982288719872020),(1201,136904768675993),(1202,210564866203708),(1203,572025879535648830),(1204,17181909161),(1205,140754200363161),(1206,140754200232089),(1207,842274297670394025),(1208,66526158405700),(1209,128651249950725),(1210,1040432681274597526),(1211,3473529),(1212,131400163336254),(1213,3481929),(1215,3407993),(1216,12349243429),(1218,1135007170179334207),(1219,12349243453),(1221,9372067505057135509588),(1222,10330428905398617710612),(1223,153934379556884),(1224,70126220762173494508462216),(1227,7748194937405214223364851924860934),(1228,8670965130571285889173),(1229,7248453714),(1230,3121273),(1231,8389599340),(1232,23958888556),(1233,8389492821),(1234,207263646760980),(1235,25502392427),(1236,896368328881499156793367478314),(1237,27985420395),(1238,968380583385440407),(1239,66526158405709),(1240,23891640405),(1241,210015244632123),(1242,14315015698961427202052),(1243,186923084324932),(1244,15705358483),(1247,563016481123041336),(1248,1121523315103957145),(1250,1261038684740984854),(1251,14430027799),(1253,140203705983159),(1254,195721459228708),(1255,1720444883825385527),(1256,1724982023724638259),(1258,11806488197316097802265),(1259,1441185969377484837),(1261,14499438098204019703812),(1262,100616455241791),(1263,38387453335714659312222246),(1264,17114800303),(1265,1396172513293557801),(1266,8121057316),(1267,117660227166266),(1268,990912328102273171),(1269,195720251088973),(1271,139652204838981),(1272,8120868900),(1274,139104932913336),(1275,27985281092),(1276,1612345296145539113),(1278,101167352037439),(1279,11585127268431583174682),(1281,1053962723153952922),(1282,1720571878760570927),(1283,1040435979876753577),(1285,93695551328666912121307171),(1288,139102919499978),(1289,22817710162),(1290,22747005700653227370581423764514303413707520532521),(1292,12348530709),(1293,3088727),(1294,17114316911),(1295,25502916733),(1296,104466155413652),(1297,27716632626),(1298,70729171056983362311127202),(1299,115463853326510728799469615),(1300,8744810636617775857818),(1301,544982289659396116),(1302,3449191),(1303,1039908018571460211413390245892),(1304,1612349146650828841),(1306,1139539911093215405),(1307,140754200223897),(1308,1076489516310028442),(1309,963875333819523218),(1310,963886874597425235),(1311,9150544430646875717796),(1312,75264118741675052918702232),(1313,4464503925738496786487),(1314,117110606168211),(1315,186922681647181),(1316,68727597793336),(1317,1612349146650943555),(1318,27985420396),(1319,195720317820963),(1320,563010433742331991),(1321,792373505792600594162064359456),(1322,4612181473217183408169),(1323,15905824889),(1324,1711484968738431101),(1325,28317832031714857941190544562782150670487830790150),(1326,8633932013240480686234),(1327,17114685630),(1328,195720250761257),(1330,954864287280816280),(1331,17114833127),(1333,180325611864134),(1334,22817710100),(1335,96725281459813916304801824),(1336,1153058408234410137),(1337,1445712109194633257),(1338,140204444541112),(1339,11437553315291949621270),(1341,995415378645057725),(1342,886441239089080152942978261116),(1343,968378385838825625),(1344,2089281327771039405301756061679620),(1345,229254281846834),(1346,118761685704857),(1347,118211795673241),(1348,569483248557709473859642834972),(1349,1153058409375523029),(1350,307042076882410848209233641476),(1351,14647124667723489001476),(1352,136903627808791),(1353,14351949740946371952644),(1354,1396148323836420118),(1355,1720444883825049647),(1356,1477224662806372377),(1357,981901827359596693),(1358,231452902449202),(1359,195720318197796),(1360,68725315903547),(1362,462798143642073377909074563627525817286660),(1363,11585406543835483824178),(1364,77380661429852370615328892),(1365,963857191877664917),(1366,1333096278779002897),(1369,125736255201669285199405106),(1370,14499523693536048365572),(1371,180325611782152),(1372,10330559518033947336712),(1374,136903627563161),(1375,117270416679571600038821892),(1376,1612347497383387183),(1377,14462612170648886312966),(1378,9150639029325103300719),(1379,11474154070013546741786),(1380,1117005968963780728),(1381,927837192025522216),(1382,11806479191216354689049),(1384,27985420347),(1385,208915598368813),(1386,6369374840931900075437192479227932),(1387,11806488233050225704985),(1388,195721458720809),(1389,115158154280041279920726066),(1390,175925887434769),(1392,990910129816936596),(1393,10256777031044749778965),(1394,1663173),(1395,118488824206697214043758598),(1396,1441185968840581145),(1397,208915598368797),(1398,140754468315284),(1399,136904701575352),(1400,188022327492615),(1401,8781690628810994991262),(1402,927841590474686518),(1405,130857655902378),(1406,129205167038633),(1407,1121517267924459716),(1408,1765450090820255760),(1409,15503343722),(1410,100065961246871),(1411,136903627808966),(1412,136901949841574),(1413,115465624470716807497236583),(1415,1148521271623344298),(1416,13691756731),(1418,20871528498),(1419,207273646833789),(1420,1724175665335251888982071854546948),(1421,954870333856481429),(1422,7969822187946138304648),(1424,65289927187889774153334920),(1425,1747420847360221218),(1426,9445804952206936875181),(1428,8486331036854419472534),(1429,17114800318),(1430,544985588529823794),(1431,11437553313642615029798),(1433,544983389372465174),(1434,208915598770235),(1435,102770500975310554949681181),(1436,1441185969377509405),(1437,873799494055248023),(1438,8389599292),(1439,12684599417),(1441,25502392397),(1442,93696436745360302324047897),(1443,856739739813442738857416294421),(1444,117572721930475793989894150),(1445,128655343722617),(1446,140203236221103),(1447,1144045709810909342),(1448,1058450378587496602),(1450,186923084324884),(1451,186922681647171),(1452,855785096552456355),(1453,63140905975311754404091080828623306756),(1454,562984042308763680),(1455,139100771614868),(1456,139100973129898),(1457,12101528020502976995353),(1458,1441255788768591897),(1459,23891304484),(1460,1071986469256175665),(1461,1720444883825385534),(1463,25502392349),(1464,140754199961769),(1466,120960776315033),(1467,1071984268623085677),(1468,1671365),(1469,186922681393172),(1470,139104060407995),(1471,11476992165),(1472,3800421122591674408985),(1473,103366375350441),(1474,117109331099801),(1475,69521056876091378421235864),(1476,118209782268057),(1477,11437553315291949621286),(1478,1035941175671111782),(1479,463918594066292761),(1480,1135020367473262716),(1481,140754603040975),(1482,9408961000906505437342),(1483,113261375897751),(1484,1441220604195168281),(1485,102265051635863),(1486,138553297895597),(1489,7822248241954135670930),(1491,563009332552622135),(1492,968382784556425378),(1493,70730646913600100204798038),(1494,229256563884091),(1495,495455339551563846),(1496,572025879535648827),(1497,140754200207513),(1499,17181958351),(1500,8560118005452541853745),(1501,7600896327966262542399),(1503,7822257256847622438975),(1505,8120918101),(1507,963877533245440151),(1508,7896134314482937823383),(1509,140754602614959),(1510,1121509569195262110),(1513,197374686240875),(1514,140200350539951),(1516,7969961813828573528213),(1519,113812272791734),(1520,4686036004053235204121),(1521,1135028614817333420),(1522,1135028614817333413),(1524,68727597391928),(1526,130304745775252),(1528,1878102208072556626),(1530,118211795779737),(1531,121510733455532),(1532,1139541563380678826),(1533,8781695141206715383966),(1534,2089298664070889265111775794298884),(1535,207266465562683),(1536,231452902572052),(1537,1396185707164540963),(1538,963862687354896441),(1539,1053942376483864633),(1540,128653061865505),(1542,17181941980),(1543,119988322814695694584037380),(1544,1053925883809447993),(1545,100065759666233),(1546,1121523865061089449),(1547,1058466873409495212),(1549,1040432681274646678),(1550,17114800359),(1551,1139531664554655897),(1553,15503384722),(1554,25703719019),(1555,10256777044239291965461),(1556,8523364136590219919510),(1558,963883581633183830),(1559,8523364145386782736542),(1560,127006345191593),(1563,1144027566728003710),(1564,127008022913175),(1565,878301993499820183),(1566,16980582619),(1567,122113313967531487679283232),(1568,17114833109),(1569,127005808017462),(1570,981888635099136155),(1571,118210788794515),(1573,120960709206169),(1574,918837139931873428),(1575,17181941933),(1576,1612347497383321638),(1577,1612347497383321641),(1578,1441185969646010397),(1580,126458199531622),(1581,1135043461243666541),(1582,139654889914492),(1584,15348812566247399841895),(1585,139651869827258),(1587,14130777976444977340457),(1588,206720401080441),(1590,138552223965370),(1593,102265185853589),(1594,103365435662484),(1595,9298212981914779746415),(1596,9187302777266543353959),(1598,1616862092395864126),(1599,8707921659766834151599),(1600,231453036814356),(1601,112162736734356),(1602,140754602647711),(1603,128108541468858),(1606,14832672962),(1607,1810629),(1608,1794245),(1610,873803341943267476),(1611,100616321048724),(1612,140754602680495),(1613,100616656683156),(1614,14832402589),(1616,5704925234),(1618,117660227461178),(1619,117659959025718),(1621,8080516169785152913555),(1622,139652339548218),(1623,139652339761236),(1624,208922914275453),(1625,139648178307105),(1626,1053944575909773375),(1628,1135009369202589759),(1629,14698455234),(1633,1135009372893577279),(1637,128105722486932),(1639,986394981894971547),(1640,9150404808061968646292),(1641,106663500767381),(1642,139104060408012),(1644,1116992771199557683),(1645,954863182198333499),(1647,103366375317668),(1648,1720492717882990702),(1649,139654621479032),(1650,1035930177400258623),(1651,106663500800151),(1652,8634112156673470488639),(1654,792357796103193085969385381994),(1655,17114800297),(1656,69827377872955),(1658,101166345396372),(1659,136901479956628),(1660,20871880763),(1661,563006582230016041),(1662,113811936993429),(1663,127005942415508),(1664,1144050657008746559),(1665,70730646904592900950057044),(1666,4259929638372363518329334689455885696635027460),(1668,1035927978377003071),(1669,1053942376886517823),(1670,990912327766728876),(1672,8634112146777865838632),(1673,1053944575775580218),(1674,5192551894736947012324129534976025),(1676,1711507508860797053),(1677,7822239234750920949799),(1687,8633923006041897058458),(1688,8634062617630345543827),(1691,2089281329282196679820042530062340),(1692,8154447286008555012244),(1694,1035946125621051550),(1698,990912327632511148),(1700,15238064573655093862462),(1701,120410818838682),(1702,873798943896707223),(1703,14094267337698205089876),(1704,8634112156673470488634),(1705,92369178271801),(1706,10330856755609555116040),(1707,195721459048525),(1709,24025817095),(1710,27985420365),(1711,25301065757),(1712,1058458075168858268),(1713,1612358492499599401),(1714,7707630123939349222935918616297476),(1715,2883601),(1718,1058466322647072955),(1720,175926021652497),(1723,1058466323251028140),(1724,8388976681),(1725,8389304397),(1732,14020399296612423319677)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2454614 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdfc29a825d0529 0x243430785c10b92 0x196c26986d90dc2 0x1eb43bb87dd1026) (w 0xffc25c892d0bba 0x210a1ffc3450302 0xeb41ff865b8972 0xffe28489630f02)) (q (w 0x1ffa334c4d51005 0x258c1ff866b8972 0x27bc22b43ff8a12 0x1a8e426873d09fe) (w 0x1a8c2e084d50965 0xffc42688630886 0x60e04a81830766 0xbe40f781770811))) (q (q (w 0x19243078a991572 0x1b04362891d12f6 0x20fc4f7803d08ae 0x1e2c3e087f1103a) (w 0x7be22183f90972 0x2a6455a81b91585 0x115c3d78c03168a 0xe9427f86830a46)) (q (w 0x20d4409828b145e 0x1eb43bb88250fba 0x6e61fc81ef10c6 0x7be0dc865b1099) (w 0x258c0f7866b1011 0xb1c2bf8c3d0a12 0x25604a818313ea 0x11aa0f7c5f7107d)))) (q (q (q (w 0x7ee0fd88631a1a 0x5e6a288b3002d 0x310c0448ae513d1 0x1d4c04e8ba287ff) (w 0x201c4c7881a8813 0x3740388bfa8d9f 0x1f9a06ec4d90926 0x24ca249c75708fe)) (q (w 0x2164404883f0f02 0x1b861fc882f10ee 0x2bbc53a84d70925 0x141c08987b68927) (w 0x135410280290b0a 0x16e453a81cf1836 0x104577847f0a12 0x1712102c4931382))) (q (q (w 0x7ec0f745859432 0x7be25f882f1012 0xb2c3b480171065 0x7bc42c882301f2) (w 0x1edc62e848f17ee 0x2bbc23f89f514ea 0x142424981cb0436 0x5e10289c10082)) (q (w 0x10f20e5c4d51961 0x7ee25981ef8972 0xe94052898109d1 0x26da102c84314da) (w 0x81425c898b13de 0x170439e84fb09fe 0x11b426a81fb0766 0x29d457785730f6e))))) (q (q (q (q (w 0x121a0fdc01713ea 0x18c2102caef002e 0xbec22f813504c2 0x23b434489b305fa) (w 0xc6c2ce844709fe 0xe9439e8737067e 0x1ea413f8833010e 0x131426184bf0fb2)) (q (w 0x5c10280eb0c52 0x29d40fd89f518ba 0x21e53a8017195e 0xdf409ac1cf1771) (w 0x1d0c16a860f101e 0xcfc18d87690302 0x20c42c687fb123e 0x33fa102c84d1096))) (q (q (w 0x9fe4c88a6d014a 0x26cc2a58b7709d1 0x25410383a50342 0xdf421b827b04fe) (w 0x104102818109a6 0xcfc53a81fb12c6 0x1cf427f84fb0636 0x1d0436e873711da)) (q (w 0x142448f87430c1e 0xbea13fc9f5002e 0x167422382fd0c4a 0xe9422b845f1366) (w 0x1b746b3827f0f2a 0x1d0427f88ed0d12 0xcfc18d873d0e6e 0x104102848f123e)))) (q (q (q (w 0x130c262808712c6 0x7ec2848a75002e 0x2644406449393ea 0x9ec16582d5103e) (w 0x1d0c307837d06f6 0x16362ed89870b8a 0x281c58482b90811 0x1c1c2ee83371242)) (q (w 0x60453680a50b1a 0x10410284930ff2 0x1cf427f8a7512c6 0x1354658873711da) (w 0x5c28481fb010e 0x2f8c24b42b993ea 0x1ba414f82a1049a 0x8c4274424d814a))) (q (q (w 0x18aa118c281046a 0x8c41be82358632 0x192430786cf03ba 0x10ec36086c51162) (w 0x19d4126894708be 0x13142aa8b491112 0x1ef43c387ed0986 0x201c0c0883d1972)) (q (w 0x10ec12689468463 0x6043c387ed1142 0x20f418b8319100e 0x1be4095851c8813) (w 0xa7c052845f0d76 0xc542048889041a 0x1ba441e87bd0fda 0xdf409a882c8257)))))) (q (q (q (q (q (w 0x1b14476860f111e 0x93453641358d76 0x4d430783d6849b 0x8c4095824d0d8a) (w 0x21bc65c883d0302 0x130c15c8807074a 0x258c0208205098a 0x29d44fa801703f6)) (q (w 0x4ae04384d50a12 0x13fc27485b514d9 0x20fc59a873d09f6 0x4ac259887713de) (w 0x258c020820509aa 0x27d400b81fb010e 0x247a043c50914ea 0x218c41f84430d46))) (q (q (w 0x1ffc13f88348257 0x104102812b0972 0x21c3db83b312c6 0x29d44fa801703f6) (w 0xfe456640178a12 0x2acc3fb40878bb2 0x4e404387fd01f2 0x1d0c486860f097e)) (q (w 0xa52043c5d907f2 0x130c2ee825d0876 0x604574805309a6 0x1e843b5881f101a) (w 0x1b7430787f90fa2 0x1d043a1808711da 0xb1c1fc81cb0e6e 0x16fc2ec818305da)))) (q (q (q (w 0x21e00b82eb05c2 0x2dc6558d390111 0x17742a58cbb01ba 0x22626c834509ae) (w 0xffc05b8cab1a71 0x37626b84d90e42 0x2c0a07cccab1489 0x171418a80f9134e)) (q (w 0x3740448749121a 0x3554465408989b2 0x170439e87b70c0e 0x204c21e8181007a) (w 0x19ac2ec85bf0972 0x22417682c709aa 0x16fc2ec8183010e 0x142400b82e105d6))) (q (q (w 0x37602a84b08113 0x11a423381730822 0x3e600880b701f2 0x5c17689a70cd1) (w 0x13fc3e987fa8257 0x17bc39e87ff1516 0x20243fe812b0012 0x22400b82ed0a12)) (q (w 0x269c26a88708257 0xf407d8641121a 0x21640c088cb0182 0xb841638183103a) (w 0x2242df801705d6 0x164144412b8256 0xa2c3704135887e 0x320a09cc82f107e))))) (q (q (q (q (w 0x1c6c6558d3100b2 0x7f426c84d509ae 0x4ac23687b70272 0xbb417582e1183a) (w 0x22604485bf002e 0x2fd45ba84110961 0x4ae242810f10fe 0x12d441780091049)) (q (w 0x10841f14139897e 0x2ac049867c8397 0x4f420086010c6a 0x17142e084570476) (w 0x7ee48688f50886 0x7f63ee80090fe1 0x8161ee854f0a2d 0x1962118cc391299))) (q (q (w 0xbb40868a7f02d6 0x43c05d8b20821b 0x2520b5c47f05da 0x1162126c01705c2) (w 0x311c387427f8152 0x103c09a824a8573 0x20f4145882c826b 0x136438f424b8dca)) (q (w 0x11a21ebc0b709ae 0xf5c26b83dd991a 0x1c7a1ffcc5d08fe 0x11fc58884dd01f2) (w 0x102645c888081f3 0x6f415a8685160e 0x2272207c81b105a 0x2dc210c4690822)))) (q (q (q (w 0x137426d80f90e3e 0x21a423f86c9081e 0xf5c23340f998ba 0x3e60b380f907fe) (w 0x3e41d981830031 0x3e41d980190a1a 0xece175801681f3 0xdc61641838306)) (q (w 0x3c006800b097e 0x2e545188b8c806f 0x1aec46784b9186e 0x110c09a854b08ae) (w 0x1c8c1d28bcd15ea 0x3c006800b1596 0x241268018826b 0x3400581350da2))) (q (q (w 0x21a09ac969001e 0x12e436880191146 0x17c42f78b91186e 0x34007800b026a) (w 0x1f7c25c8c36810f 0x4d604385090032 0xee445d857f0dad 0x2bd438f8581185a)) (q (w 0x2e342878acb179a 0x3400580870a12 0x3221ebc135001e 0xf5c4cd852d1296) (w 0x643ef8443026a 0x2c39180870a12 0x2852043c00f001a 0x2f3457a803503ba))))))) (q (q (q (q (q (q (w 0x3c0438761185a 0x2e545c6800b001a 0xd46778702806b 0xd6005800d001e) (w 0x30b401a84bf186d 0x3400780870ec2 0x66439040358016 0xd459e8ac8810f)) (q (w 0x12441fd85c0826b 0xc8c18689b50222 0x188c09a83150642 0x1a9c34d802b098e) (w 0x1124006800f0016 0x19cc48680090fbe 0xdc61b85a30e4e 0x289209ac0351592))) (q (q (w 0x255409680550652 0x4d2194c00d0016 0xcdc2b083410686 0x2eea09ac037186e) (w 0x77409a81998332 0x4b40a28b7c826b 0x2c19489270a76 0x2c09a871f0332)) (q (w 0x240ee800f001a 0x4d619b8037186e 0x4d609a82511859 0x243ef84431201) (w 0x2b241668037186e 0x340058087006a 0x30da0ccc1dd001e 0x66439180371882)))) (q (q (q (w 0x666006800f0016 0xa041da825d09e1 0x109c2ae425186f2 0xe1427984ef0386) (w 0x1ec33e828f113e 0x19fc32e81a7151e 0x69c1468a0a834f 0x94418d86d70ac2)) (q (w 0x32433b84d5171a 0x14b430d89b51142 0x1a6c01585350a42 0x22e439381dd0d4e) (w 0x183c39288950e5a 0x2c006800f0e62 0x30dc00487df1abe 0x6645c885a3006e))) (q (q (w 0x170409a80351592 0x2b242d18727121a 0x4d60cc8b91006a 0x2c09a82cd010d) (w 0xd4564800f001a 0x2c6c4408783ba 0x1c9c486800f001a 0x4d601a8ac90b46)) (q (w 0x21c0d883310c11 0x28ac3914199801a 0xcac5af8a3f014a 0xb5c57a89e30dae) (w 0x2b2c005800f001a 0x69e01a8ac9010e 0x2b2c16b8b650c11 0xb1419b80351592))))) (q (q (q (q (w 0x2ca416f87151252 0x69c0068087172e 0x1c9444a84ed0332 0x2b243f587310c1e) (w 0x6660438acb006a 0x17b46068c9d0f19 0x66429584e50342 0x9242e341999276)) (q (w 0x355c22b83a109c2 0x158409a41a796aa 0xa9c50f8a3e826b 0x68c0d38723026a) (w 0x1a9c34d802b0342 0x2b2c56c890d11ea 0x2e4433e893b010e 0xd400487df0332))) (q (q (w 0x69e007800d0016 0x10941c283f50ab9 0xa3c146802709e6 0x4d416881bd1462) (w 0x22e40d389cd09ce 0x2b2c34d802b123a 0x19f449d85d9010e 0xd456481991722)) (q (w 0x25dc007800d0016 0x2b22013c0351592 0x21c565803505ae 0x30b42768d3c8057) (w 0x16a439380270892 0x1f7c01a8ac90056 0x176c44c40278012 0x30da043c59d1462)))) (q (q (q (w 0x1702013c027006e 0x269c06441358a66 0x16a4393890d09aa 0x2b240138b8d0056) (w 0x1f4c3914027806a 0x9c38f85ed114a 0x2b242d4872711ea 0x3c005802b006a)) (q (w 0x30dc00487df001a 0x65c0b9400b806e 0x237402d80ff029e 0x175420a8697048a) (w 0x22a006c32b0ba6 0x27c576400f80aa 0x3c35f805b1452 0x174c2ea84150022))) (q (q (w 0x127c451400f8656 0x1754007800d0012 0xa7a006c5f10656 0x1dc1b8400f85c2) (w 0xae1b3800a804f 0xb740e388dd16f9 0x22e221876c806f 0x208a064c2df14fd)) (q (w 0x200207fc8330516 0x66641b882707a2 0x2a0d3c4c910c1 0x20ba0e3c56d0ad6) (w 0x1bc0054245859a 0x11e2036c06d00e2 0x93c0d8406f891a 0x21d4678883a80e3)))))) (q (q (q (q (q (w 0xd442ee424990e6 0x278c41f424f8ab2 0x946435882f103a 0xb4602888b300d9) (w 0x2a05ac0b500d9 0xdc2194c36306c2 0xd46188830b02de 0x13fc486858516a9)) (q (w 0x2d421e8c6db0db2 0x182c5ec43d786b6 0x11e21fac14108fe 0xffe5c983fb8b66) (w 0xd440b78b050016 0xdc2207c30b0622 0x1ce21ffc07507fe 0xc341ff800b0e56))) (q (q (w 0x136c0368cd3013e 0x103c5bf82250546 0x5bc1fa422585c2 0xa7c5bf830b0622) (w 0x502112c225053a 0xc2c1ad8b051196 0x1eaa1fac2190446 0x136c0f8805907e6)) (q (w 0x137423d81b100e2 0x15cc1f941f180ee 0x136c23f80590f56 0x13740f881b100e2) (w 0x9dc58283f50546 0x88c10c830b06b6 0x1354112407180ee 0x2a2c425407180e2)))) (q (q (q (w 0x7c6224844310ae 0x8961458b150f5d 0x9de4ed839f1141 0x1eda013c075004d) (w 0x2a1cfc019157a 0x2b21fac5650ace 0x2b607d80fd011e 0x2744048283053d)) (q (w 0xcdc43a8c2301a6 0xb744a68c31002e 0x2ce059806c813b 0x34e05c82df053d) (w 0x174a141c2890b29 0x204a1ffc5d114f6 0x28ec468440f915a 0x63c27944939612))) (q (q (w 0x14b440b418f8cfa 0x10344b480be898f 0x174c00285f100b2 0xa7a05fc5f10ba2) (w 0x103c42d450d85d6 0x1a1c12884b9075a 0x2132128c3f90b3e 0x6e43ff42438486)) (q (w 0x6e61218d030886 0x20ba207c6ab1a05 0x684207883f0516 0x9340dc8251193a) (w 0x6e42c084868373 0xb84006896912d6 0x23743c4853b0f1a 0x16e416380bf0a8e))))) (q (q (q (q (w 0x2a05fc5f10b6e 0x28c03641b993c2 0x17c405f8c0c8147 0x20942fa885a817f) (w 0x204c3ff88351086 0x2efc426425190c6 0x21642248862881f 0x15862f888a48a67)) (q (w 0x29022b2c5f1146d 0x143c18e85f114e2 0x2fc2848c3d0ac2 0x210c25c82428acf) (w 0x30f42b0831d0b02 0x17c400682508ad7 0xc742c085090a1e 0x159c05f8c3d0ac2))) (q (q (w 0xc7451b856b0886 0x159e61e85f10ac2 0x28dc2b5cc3d0f6d 0x1e0468a456d8be2) (w 0x21ac41f8809105e 0x143c2f884b9103a 0x15b41d280bf0a12 0x15ac520800d07f2)) (q (w 0x2fc284850f0ada 0x1bac4ea456b88a6 0x23e40d0831509ce 0xb5412882e1170e) (w 0x114c2b385f10ffe 0x14242878813074a 0x3441a8863017e 0x28dc3dd4251987a)))) (q (q (q (w 0x17c42b5886304a2 0x9d406b4251987a 0x10342cb856f0372 0x2f2c2e7828907fe) (w 0xbb461e80bf0a1e 0x35e2f88c4f181a 0x216a0dcc3390449 0x1aec25a88cf0ec6)) (q (w 0xe9422b86c301fe 0x17c406b85e10a96 0x159c61e80bf0a12 0x15fc128858108a6) (w 0x24fa13ac0bf0a1e 0x9d42c08453090e 0x662144c2510be2 0x233c44a80ff0ec6))) (q (q (w 0x152c22b86bb0d86 0x3414485e1074a 0x17c4128858104ea 0x3fe2b380bf0a12) (w 0x8944208581081d 0x346c167828b1702 0x203c41087fb1062 0x3fc2b380bf0a1e)) (q (w 0x6662f888a5001a 0x17c40cc88a51089 0x66607f80bf0a12 0x2102128c0e90aca) (w 0x17c442184b5146e 0x9440cc80ff187a 0x2fc28780430332 0x121c06b839e8333)))))))) (q (q (q (q (q (q (q (w 0x14242f88561127e 0x3ea05fc199017e 0x196c4c540d78c0e 0x11b42c0893f08fe) (w 0x3fc61e85f1017e 0x15dc00540bf8332 0x22ac32040ff8aea 0xecc00c41999572)) (q (w 0x4e609c882284a3 0x2c1a13ac47f02cd 0xe7e2448289875e 0xffe0d989b90925) (w 0x214211cc4850471 0x153412884bf04ea 0x11340ed440f8766 0x194445782b10762))) (q (q (w 0x1cf434186cb044e 0x21c42a785510f16 0x7f44d382cb018e 0x21c405f8877091e) (w 0xffc49240c78012 0x31c41787f30dde 0x21c443b880905d6 0x11fc24288c7097e)) (q (w 0x2400c80bf02ce 0x29467b40c789da 0x1fcc320803d01fa 0x2fc43b887105c2) (w 0x240c0881d05aa 0x262c491885883b7 0x21ac063881d171e 0x21fc404882f08a6)))) (q (q (q (w 0x2954113c0090032 0x20bc05f8877103a 0xec6004886b10e2 0x59c4c5822714a1) (w 0x114c05f88770762 0x24438886b0032 0x31c5e98762844f 0x175425486be818f)) (q (w 0x1e1446e85d08763 0x16f2196c3b1065a 0x2ec64b43ff890a 0x10c0b580e8889b) (w 0x121e021810c81d3 0x2ca2249c54b0ec5 0x1b22b0c2c1033a 0x2d64036411f823e))) (q (q (w 0xce448545658eba 0x15ae0c088068acf 0x21da01acc850069 0x12d442b456d930a) (w 0x39a2bbc8610aeb 0x4407240e78022 0x46008812c81cb 0x1b2009c0130259)) (q (w 0x27c036408d811a 0x4a6094806c813f 0x1b2058c0b100d9 0x38403640af815e) (w 0x48e091806c81c3 0x1b208dc11b00d9 0x2dc036411d823a 0x2de1d9824c80db))))) (q (q (q (q (w 0x252096c12314b9 0xa9c1f240958766 0x6660548198849b 0xe641508a8100d1) (w 0x115c0bb80a5014e 0x13fc303866716aa 0x1a6221803d0e7a 0xe6626b84d919a5)) (q (w 0x7ee47a81fb16a9 0x188a1f2cd5d1a09 0x20fa2bfc42704ba 0x56626184b702b2) (w 0x266c296894b1071 0x20c405f883d0886 0x20d22c0c019106a 0x16042c2c83f0972))) (q (q (w 0x250458345818032 0x14b42e0873d145a 0x20fc30588391aa2 0x160405f883d106e) (w 0x16342878c148b1b 0xaca2c6c58108fe 0x1bdc34385979522 0x167c14484f28b3f)) (q (w 0x11fc2de82c707f2 0x9d440681bd04a6 0x2fc41b858d103e 0x94e65685850b02) (w 0x13e1d8804f0f8d 0x32c406080d70e79 0x12d4419894b1196 0x1fe416a8181007a)))) (q (q (q (w 0x2fc41e8581101a 0x2ecc1298009106a 0x35e12985810bde 0x35e06b8cef04a5) (w 0x1b2129c5ef16e1 0x5c4073428989ba 0x136426b806c81cf 0x160617080168763)) (q (w 0x35c05f80891079 0x16162ab88e681af 0x4a2c6c3c11919 0x422cfcce702da) (w 0x217a2cfc59f02da 0x1cf449885a70972 0x16d629688028b67 0x16de40d82d5100d))) (q (q (w 0x16dc26382d50b69 0x28dc25a88528b6f 0x43426488528b8f 0x10f42e385ef0966) (w 0x171e29684530032 0x2ec242810f1639 0x10c2e38847021f 0xb2462d857d002e)) (q (w 0x16dc163852d05ae 0x28dc2bb45c7898e 0x12cc08687be8b9f 0x43c00c85cf0bde) (w 0x316c2be80170086 0x171c40d82d70592 0x211a2dbc5b7058e 0x14b442945c78a5a)))))) (q (q (q (q (q (w 0x14b429b803a8b9f 0x11ee06a847a8ba3 0x3822eac28d0cf9 0x622f8c3c109b2) (w 0x14b443245f5816e 0x18a62c08c5a8c4b 0x18ae0e389050a0d 0x15a4318c4bf0965)) (q (w 0x14144ee46598b7e 0x1c94476847d0bba 0x152c4a685b70b4a 0x71c32c85cf01c6) (w 0x15a4259858118b6 0x27142da45058b7e 0x11f432cc0c101b6 0x16dc2d2872f126a))) (q (q (w 0x73c283465d898e 0x16fc282865d0a16 0x11f2283c5bf0c52 0x2c5c2d246299872) (w 0x316a32ec5bf0b6e 0x16fc285865d0a12 0xb041fd85f28cbb 0x9a432e85f10b26)) (q (w 0x16fc0ea836506b6 0xfee28385050a56 0x12cc0b7811303dd 0xf0c1fd800b06ce) (w 0xb12089c5070b7e 0x44c28387650be2 0x7b45b483d483df 0x3242da4367807a)))) (q (q (q (w 0x1cb448e897b06ce 0x14ac2df8c5b0b4a 0xb140d982bf058e 0xebc282858101c6) (w 0xb140e784c709fa 0x141c08981ef01c6 0x2425a843c8227 0x44c2e785bf039f)) (q (w 0x44c2e785bf0c62 0x12fc0e784b28227 0x15a445a41cf8b7e 0x177412e85d083df) (w 0x166c2618d5f06fe 0x60468981ef0966 0x23b416685351732 0x16ac398860f0e4a))) (q (q (w 0x16fc089857d02aa 0x11f41e0806286cf 0x7bc25984b9087a 0xd9c2da80d900ea) (w 0x3662df81cf0b9e 0x16fc08981e10af9 0xf0c15c85b483c3 0x71c18a8bd515e6)) (q (w 0x24342e281e101b2 0x44c2be85ab0e4e 0x142c26343678b7e 0x9ec13e84370b2a) (w 0xd9c0c0837f09a6 0x12ec2f485d1066e 0xb3429a852b096e 0x1cc4307872f0dba))))) (q (q (q (q (w 0xc8c0f080d9038e 0x1c9c486843d0b8a 0x24089857d0b56 0x12d42e7427d8b7e) (w 0x16fc004843d04fa 0xddc1e189c684fb 0x174412a82650016 0x357c2ee892d0b9e)) (q (w 0x12cc2cd84bf098a 0x22540f080d904fa 0x14d42d5872511da 0x3662df81130afa) (w 0x316a089c28106fd 0x3662df80d90112 0x110c5f841e18c4a 0x27e447d82b284fb))) (q (q (w 0x11fc26385b7037a 0x73c2e780d90032 0x15f4516868303c2 0x16fc00484b30b36) (w 0x640e785cf04ea 0x1964465436781b2 0x16fc0b384c70b6e 0x173c06c801908fe)) (q (w 0x1d2c1b38607039e 0x1f942ac8d6487ab 0x2dac2ee873d0f6a 0x25cc29a859b06ce) (w 0x16fc00484b303c2 0x2bfc5fb822b07aa 0x640e785cf1922 0x11fc4ae436781b2)))) (q (q (q (w 0x2c1c1c9806c87ab 0x1a8456b80d704de 0x60401e80fd0c0e 0xb842dd8a850b6a) (w 0x2fdc052836707aa 0x2bfc23484c70b6e 0x12cc23f8c9104ea 0x3642df80090032)) (q (w 0x12ca06cc1cf0b9e 0xf562f783678972 0x16fc06c843d127e 0x32c0348cb087f7) (w 0x33bc22584c70b6e 0x12e425b84b30bde 0x16d417083d11ace 0x25cc23f84830b8e))) (q (q (w 0x10f40e785cf03c2 0x1a61fd85bf01b2 0x173c24183d512d9 0x16fc06c843d039e) (w 0x227c4bd8b628197 0x115c146828f0d82 0x1ed43f289b507a3 0x14b429b83a51942)) (q (w 0xf461e886c287ab 0x171c221819907a9 0x36421e89730a6a 0x1a42be82cb03c2) (w 0x16d4263803d0b7e 0x2edc01a43d58196 0x89201ac5ef11d6 0xea10ac0d7042a))))))) (q (q (q (q (q (q (w 0x1f8c2ac8557099a 0x14dc10a80350966 0x36421e85350a5a 0x6f406585b50596) (w 0x1a42be81e1098e 0x8c0f542258b7e 0x1a143da87e5123a 0x6f429a8b2f0a5a)) (q (w 0x16fc2be81e1098e 0xd42b380d687f7 0x113c22883fb0966 0xb2c06c843d0b3a) (w 0xf42df80690afa 0xfee06585b5098e 0xd4259859b16b9 0x14b4191817b042a))) (q (q (w 0x6f42da82cb044a 0x32c2be81e1098e 0x171210ac5bf00d2 0x16fc2be859b15b6) (w 0xce408a8ac6844b 0x12cc01a80d713c6 0x16741fd8323044a 0x7840b384c7042a)) (q (w 0x36421e81cf0b9e 0x15f406585b50596 0xd9a034c5bf00d2 0x1a423f83d519de) (w 0x36421e81cf0b9e 0xb7c47040698b7e 0x13cc13284ee8197 0x12ec39485d101b3)))) (q (q (q (w 0xb640c089370872 0x1cb445c81e10a6a 0x168c39786dd126a 0x4562df806918b6) (w 0x73e6258c8f17e9 0x4542da81fb0b8e 0x173c2e28d670646 0x1cbc25a890d0dba)) (q (w 0x316c4b985a30e4e 0x16fc004843d00d2 0x14d45b785d0822b 0x22e42c28727121a) (w 0x1c9447680850e5a 0x7842df81150966 0x1a462d85a3098a 0x1a608a85bf0966))) (q (q (w 0x43a08ac3231225 0xb9c2de850f0086 0x9ac07441e1890a 0x17bc41784bf1046) (w 0x8960f082159766 0x12d441284bf044d 0x13140478d3684d7 0x3f41db85030912)) (q (w 0x190435486ef01f6 0x17bc41781810fe6 0x9ac411847f0b76 0x20a401e87670f9a) (w 0x1e044058017104e 0x9ac41143678fee 0x143c00b85bd08fe 0xbac135c22506ce))))) (q (q (q (q (w 0x1bbc1cf8ca686cf 0x12d4465882287ab 0xf544178009104a 0x293432080fb0182) (w 0x6040448827007a 0x9ac16383671016 0x20a411287f700d2 0xd9e3f98c6084d7)) (q (w 0x202a0dcc1bd0371 0xf5606b828b19de 0x20b443488c91035 0x10e626d812887f7) (w 0x13741f5849d0932 0x2cc05144839ada 0x29418a800e8967 0xb42007cb550b8a))) (q (q (w 0x104c1d542d189ba 0xbb408744c788d6 0x141634486e289fb 0x24ec47a839109cd) (w 0x141e26c806c8723 0x11fc44e8c8f08d1 0x135c0368cfe8afb 0x1b414f459b89b2)) (q (w 0x16ee17383fe8b6b 0xc2c1ae835b0015 0x21641b9882e8b8f 0xdcc2ce8b8086e7) (w 0x2afa1b9c82f10b2 0x21c21e8c3d10a6a 0x2c444868071134e 0x21ac3c882ef0dde)))) (q (q (q (w 0x202441782cf0112 0xebc05f8877103a 0x19244ad42ef960e 0xf4c44e86b1014a) (w 0xebc40483970822 0x191404481048ba3 0x29443b818101fa 0x174457f8469094e)) (q (w 0xb3c23f803d075e 0xbbc40e8809105e 0x182c4384105960e 0xb5407e86410fe6) (w 0xb8405f88770302 0x41440e8809007a 0xbbe23f8469014a 0x41617785810209))) (q (q (w 0xbbe0c082d501f5 0x3041e986b10c92 0xebc08283971196 0x2c1c40e8809007a) (w 0x15cc0078862820b 0x23d4486891f01ae 0x3e05f8877109a 0x187430c826300a5)) (q (w 0x10ec31c863d1142 0x2a6404780d10846 0xbbc07e817707a6 0x199434f86a91572) (w 0xb540c0803d0c82 0x27bc1e889a287a7 0x21343f8878b0f82 0x21ac00c82430332)))))) (q (q (q (q (q (w 0x213401e882f016e 0x2fc43b880905aa 0xf4a0ccc105103a 0x66415389ef001e) (w 0x1e2c3e080bf10ee 0x2024236881d0fe2 0x60a007c105109a 0x114c05f800f157a)) (q (w 0x171418a88f8820b 0x1f4c27f82ed0e7a 0x41400c88630486 0x114c05f8877001e) (w 0x4140b5884c820b 0x13f2007c043001e 0x643d941058086 0x3c2c0816b90b2))) (q (q (w 0x2dc0b54105820a 0x41608280e9001e 0xdcc431860b03b5 0x202442c886b096a) (w 0x224007881d020a 0x235a007c0bf10ee 0x4166b18559068e 0x4ee09d813d01f9)) (q (w 0x193c2fe8387168d 0xeaa0b5c6010c36 0xa44511418389b6 0x76e4d680a28333) (w 0xa8c16380a512c1 0xc42176c005053a 0x136c03643738252 0x17460d782a107a3)))) (q (q (q (w 0x16ec2f8c0410435 0x143c04e801917ee 0x1866004800f05ca 0x3c28783ff0be1) (w 0x3c5fb82eb0012 0x21fc2f843ff8012 0x25400c45f18a1e 0xffe004861907fe)) (q (w 0x18665c4877114fd 0x222a1c4c3890cf9 0x11f2312c7b90f06 0x1cf4117463199ce) (w 0x2fc3e984ff11f2 0xbac42688630486 0x20fa117c5f5001e 0x20bc11385f7182e))) (q (q (w 0x202425a886307fe 0xbac10d84531316 0x143c11784850082 0x31c4384227801e) (w 0x3c17584531316 0x31b45bc40c7845e 0x136c036850d08d6 0x89c10180c705a2)) (q (w 0x3c17580410a1e 0x21dc25a886307fe 0x114c4c5848510d6 0x3c1d980bf045e) (w 0x187a007c00f02ce 0x17142e083230a6a 0x21dc63b8200818f 0x16944978adc8407))))) (q (q (q (q (w 0x8be1518315044f 0xffe2d288e31559 0x1f12242c0890fd9 0x1a4524450d81fa) (w 0x8be16b822e8bef 0x7f231ec31515b9 0x35c415483450116 0x18f414e82df0f9a)) (q (w 0x3f43e280bb0faa 0x247449a860f03da 0x168c396872f0e62 0x294040807d00fe) (w 0x1212045c2d7045e 0x22e04587e9017e 0x2734117c0bf0fd9 0xb3c3e642a99276))) (q (q (w 0x2cec05888d10f8a 0x6cc26c84d70ea6 0x774040807d03d2 0x7a6163808b0342) (w 0x7a4154c2a90cc9 0x22c0d084d50076 0x17402f8061008a 0x2ab20f4c0470092)) (q (w 0x11402e803b0552 0x11c030804900be 0x135404581a103d2 0x168c22189a483d3) (w 0x68416b83fe8553 0x22e0f487e90116 0x3cc3e28b8902f9 0x234415080c1014a)))) (q (q (q (w 0x6cc0de87cd05c2 0x1fc55681ed0342 0x22c544808100fa 0x11c03080450092) (w 0x199c303805d00be 0x171a079c6a10a46 0x6540ec807704da 0x1fc20f4c6031612)) (q (w 0x7a43e683451656 0xc5418d83370fa2 0x7740798add1ae2 0x6545c440f38116) (w 0x1fc426487d90c32 0x180c3e881e906be 0x22c0ee83150636 0x1f3416a87c5058e))) (q (q (w 0x3240be41e98592 0x148c307837d066e 0x7a42e2873d0e86 0x10c08780190fba) (w 0xb5416487c50f9a 0x20403f80f3058e 0x1240458a8903ba 0x17c0238061008a)) (q (w 0x6f43e640f380ba 0x3ce079822e821f 0xa7405282df0a19 0x1cbc18a89350546) (w 0x1f403f85a5044e 0x68407987e905ae 0x3cc3f482d7155a 0x247439687ea80ff))))))))) (q (q (q (q (q (q (q (q (w 0x43a0bec0f30fd2 0xb5c0be81ed00fe 0x22c544808100fa 0x11c03080450092) (w 0x3cc3f4805d00be 0x1764a28d66808b 0x7f202fc93d01f5 0x1fa2030c4b5097e)) (q (w 0x1143e4805d0766 0x20c00d87d280fb 0xe940238049008a 0x1fa43ea80190fba) (w 0x242200dc07d00ba 0x1143e4801b0a1e 0x1f24175805d0fd2 0x6e02e87e9008a))) (q (q (w 0x6e00d80610fb1 0x217a022c1a710ad 0x171c1a84047817e 0xa7a024c07300ea) (w 0x17616e894d0732 0x303a030c11f0145 0x286c578407d851a 0xcc366407f8b52)) (q (w 0x2062248031005e 0x1eb400484bf0f81 0xdb2040c0810107 0x22e3dc80310066) (w 0x644d584830f69 0x35c19b84b90f5a 0x22e43a689b30bba 0xc401984f50dde)))) (q (q (q (w 0x3ce05f87bd09da 0xb44094806d0789 0x12e43d6410f8032 0x13b426e84db021e) (w 0x43c48f87a0821f 0x1ef43e086ef121a 0x15343da84f3017e 0x1f04018803301e6)) (q (w 0x168c3dc40f38bde 0x3ce079808a821f 0x17a08fc2e30d49 0x17e016802f0302) (w 0x28dc1708907170d 0xd1401a87c082fb 0xac4159828b01ae 0x1a1c018802f059e))) (q (q (w 0x1ea40458a370f2a 0x1e920d3c0f30102 0x5f448381a1119a 0x1e640d3879d05c2) (w 0x3cc04087a909da 0x356c377893b0dee 0x2adc3d2417d8116 0xcc0be82eb120e)) (q (w 0x1ea404580f3005a 0x356c37a86af0102 0x20404487b08103 0x20a045c0bf0f7a) (w 0xcc55b4083896a 0x22c0874033805a 0x1cb44bd803281e7 0x17a019c0f30f4a))))) (q (q (q (q (w 0x1e52079c79505b2 0x20c3d4405f80be 0x22c3dc80f301b6 0x20e04087b1129a) (w 0x24740f581a10899 0xc401685a50e5a 0xb5c019808b0f72 0x22c3dc80830f32)) (q (w 0x20c3cc82d700be 0x1ee2016c08b0f72 0x1fe224808b00fe 0xddc34387310b55) (w 0x1e74018802f068a 0xbe04587b9005a 0x11ec5fa858d1895 0x1fc3d480318902))) (q (q (w 0x1eb401980810f62 0xb3401787c10012 0x22c3dc802d0f3a 0xb43ce82cd00be) (w 0x2d7a016c08b0f72 0x4dc0ae402f96fe 0x19f2019c2fb0602 0xd5c2138a5b0132)) (q (w 0xa2c447834f14ee 0x20ea02fc01b005a 0x23dc412407f99b2 0xb0407382bc8103) (w 0x22e00d888c8107 0x228204cc01b1369 0x6c30d40e78036 0x13600d804c81e7)))) (q (q (q (w 0x1802087c01b0c3d 0x6c03241378036 0x6c30e4065805a 0x6c316415d805a) (w 0xb4311417d805a 0x6c31341a78036 0x6c44441e9805a 0xb444f41eb805a)) (q (w 0x7f601685fc83db 0xa113c02d13b5 0x6c52d4003805a 0xb41a9422f805a) (w 0xb455242cf8036 0xb454943538036 0xdb60168ab486af 0x2c021bec01b0779))) (q (q (w 0xb40d243bd8036 0xb400d8022834b 0xf160168ae68047 0x1a521ffc02d151d) (w 0x6c5fe447b8036 0xb400d8b488907 0x6c016834a890b 0x6c01689968697)) (q (w 0x6c0168d6489eb 0xb400d8b5a8a1b 0x17f601686148b1b 0xa56016801b0529) (w 0x332300c01b1519 0x6c1ce40cd8036 0x6c32f439d805a 0xb400d8b188c07)))))) (q (q (q (q (q (w 0x6c01682768c2b 0x8d600d823484ef 0xf920fdc01b03f5 0x15fa1f2c01b005a) (w 0xf4a2bfc01b005a 0x5aa1e9c01b005a 0x18920b5c02d0036 0x6c063461b8036)) (q (w 0xb6016807c8037 0x26203ec1a70131 0xa5c10340c783da 0xaac23942078536) (w 0x5e4325809888e7 0x2442f461d82fe 0x187e42a8ce3096a 0x1374588821f06e5))) (q (q (w 0xb7c6a68b288c47 0x18a312c1ad035e 0xc9c024406380ea 0x352c0048063043e) (w 0xd344354063824e 0x1a42e0462790ea 0x18c1ca849a8c5b 0x15343bf4063824e)) (q (w 0x20d231ec78b0ef6 0x8cc23d464196c2 0x12e440e464986fe 0xae1b2802a8c97) (w 0x28a32cc94901f1 0x284442f447588ea 0x32642f2465d8972 0x1b4233465f8016)))) (q (q (q (w 0x199e17486988ccb 0x372334c1ab1935 0x15bc14140dd80b2 0x1acc04c428380ee) (w 0x1a160708b288cd7 0xb541778c2701f9 0x1b1c23946878302 0x712239c59d119e)) (q (w 0xa7a34ac1e90cc2 0x1aa0a7c14f0666 0x1cf4035c50d0b1a 0x163635d84ff11da) (w 0xd1c2ac81bf0fb5 0x111404c81ed034e 0x117c22b80a70152 0xe9426284c30b1a))) (q (q (w 0x16364d185371af6 0x216a035c58500d5 0x33bc1d9800f0b1a 0x1684023458d8eee) (w 0x16362c688610d2f 0x16343ff89630f6d 0x16364b485ef0a1e 0x25a434cc5ef0f6d)) (q (w 0x16362c6884304ea 0x1fbc4fe469b890e 0x1c418a832716ba 0x216c5c3836710ba) (w 0x204c3ff82d508a6 0xb8400b82e10b1a 0xb540c0876901ae 0x1ffc007858d1026))))) (q (q (q (q (w 0x1edc34b88610d36 0x35ec2ab8294802f 0x216c6bc81050fc6 0x204c3bb82c9012a) (w 0x114c00b88250b1a 0x1684023800f10c2 0x12fc2be884e802f 0x210c26d84dd00da)) (q (w 0x2092038c00f002e 0x204c2a68c790fc6 0x1c442e40958b1a 0x2184044885b012a) (w 0x11e00785a1008e 0x1c605f808910c1 0x11a04aca731731 0x28dc4274295806a))) (q (q (w 0x25445d87ff0772 0x11c2f7858d1026 0x1c442d80bf10c2 0x213a04ac29501ae) (w 0x13f451b88431542 0x11c05f88610bde 0xa5406b858d0086 0x28b424985e6864f)) (q (w 0x247c5ae873d066e 0xd9e0c082d50636 0xe9448f890d07a5 0xd9c427847f1086) (w 0x209449f83270ffe 0x1ddc14a80d7012a 0x11c2f7858d1026 0x1c442d80bf10c2)))) (q (q (q (w 0x1c42d1885e80e3 0xc844a189be812b 0x1ffc5438824852b 0xc9e25c87bf1086) (w 0x19ea1b3c63b03d1 0x353416043b9821e 0x4c449543d385c6 0x129c46e849f065e)) (q (w 0x124e560837c8263 0x14a41b981171649 0xfd429f821f09b6 0x45e0318d7709ba) (w 0x17841b1856f0cbd 0xd9c34343738bca 0x1ff41b3c03d05f2 0x1a0c30784fd13c6))) (q (q (w 0x1cf43a188410c0e 0x10c31685cf1346 0x143c4a588511022 0x12dc1b980d70a12) (w 0x2403884b50976 0x214c63c8baa89fb 0x21446438019022e 0x12fc3db85090a1e)) (q (w 0x1c227ec4fd001e 0x12fc25a800f0012 0x20422bec8530aaf 0x155c428458d8aae) (w 0x179e27e844a8b9f 0x22462c8c6716d5 0x1634004800f068a 0x197e2f3813912d2))))))) (q (q (q (q (q (q (w 0x30742e7861113c5 0x4e418d89690b1a 0x1edc1b980d70bce 0x14ac5d645cf8cbe) (w 0x278c13d86810b26 0x13f426a8c590e6a 0x252c09c831b001e 0x163213dc5cf0afa)) (q (w 0x1d2213dc27b12d2 0x9ec2a58ce115a2 0x3c27e82f30896 0x9ee2e7857d1296) (w 0x9ec06b81170ae5 0x173c2be894b0f6e 0x16426d8622822f 0x30945b5427b9aee))) (q (q (w 0x15cc13d857d0897 0x240078139068a 0x13f40448c5889fb 0x11ba27ec009001e) (w 0x10a624d8d4b0852 0xcdc6a48737134d 0xa460d846f857e 0x8e437380410852)) (q (w 0x24007850f05ca 0x10a62b9857d00c6 0xa409484d71651 0x101c2308c4c8b27) (w 0x164c24b849b1a96 0x11840ce808288c3 0x16ec13d84290b7a 0x13f4170857309fa)))) (q (q (q (w 0x15840f08aaa88c3 0x16c4648850908d2 0x18c21484610b5e 0x15cc27e811704f6) (w 0x126c2188a0283c3 0x15cc0318029178e 0x71c17085608853 0x160c2dd842900c6)) (q (w 0x15cc13d81e109fa 0xb942374431822e 0x71c2dd84290862 0x15f427e81e10b06) (w 0x45c2b9806304f6 0x3a031c009001e 0x31620e3c0090896 0x2400781c70766))) (q (q (w 0x25945b541c78afa 0xcd40b941e198b2 0x32ec10d858700da 0x1040e384dd09b6) (w 0x18c06b833f0472 0x16fc004850f001e 0x7820e3c25105ca 0x35c19f831b0b02)) (q (w 0x786004800f00c6 0x7842be85810c15 0x33ec62c41c7838e 0x24007858d0112) (w 0x18c06b81c70272 0x1a42078bb0838f 0x786004800f0afa 0x352c65d8ccf0049))))) (q (q (q (q (w 0x2fdc0f084dd00a2 0x18c06b82eb0be2 0x9604481c70032 0x960128699022d) (w 0x12c2028c1430b3d 0x88c1878529080e 0x20b2031c00906c2 0x45e16382e10372)) (q (w 0x94c1d283d50d85 0x16e442581171036 0x240388a8b03e2 0x35c60e88690bde) (w 0x45c28783fa822f 0x1794554836301ae 0x152c2b785710016 0x45e2f78c1d118a))) (q (q (w 0x15da0dcc03d05dd 0x45e08b81c78012 0x14a20f0c19503b1 0x2e2402241f187e6) (w 0x2ec2268753032a 0x3a4173887710fe 0x143c11c4045822e 0x11fc62e4045808a)) (q (w 0xa9c28481170cb2 0x8e42c0882c8473 0x45c25f88768473 0x45c305820284a3) (w 0x191445c83af0472 0x2c1c46580c105de 0x206c0228807007a 0x94442b847f02ce)))) (q (q (q (w 0x59e08b8c5c808b 0x11fc08b804501f1 0x12e443b404582ce 0x45c0228019008e) (w 0x11408b80b6808f 0x1f4c4254045808e 0x2de58d84de808f 0x3e60d9895f09e5)) (q (w 0x3a08bc4530be9 0x45c00b41678972 0x17bc081401782ce 0x45e48f80d68207) (w 0x1f4c27f873d0206 0x8e600b800900e2 0xac128c3c30c51 0x15ec080800a84a7))) (q (q (w 0x94c2f441018af2 0x159c3fa41018202 0x1a45d3808084a7 0x8e400480710886) (w 0x252c00b803501ae 0x23c1574017802e 0x135c0588cfe8103 0x1bbc1cf408f89b2)) (q (w 0x89611280188473 0xb9e29089d713c9 0x2254476805f0e4d 0x19433d42eb8e4a) (w 0x134411a837a85df 0x6f432343638876 0x11c4067439f85ae 0x7a4147863b0556)))))) (q (q (q (q (q (w 0x2141cf8899010e 0xd14496872d1172 0xdea155c72511da 0x1c9444a834302ae) (w 0xab20abc7310c1e 0xffa1cfc1c30682 0x2fc41643b391a6 0x8541eac821002e)) (q (w 0x2fc044882c842b 0x11fc49183ac87f7 0xfec10a85571046 0x252c135421587aa) (w 0x20bc05f882d07aa 0x18e43434215842a 0x14dc29a813b01ce 0x20b42e085c502ee))) (q (q (w 0x1cbc48689350442 0x1e8c01e81610e4e 0x4e423684810fee 0x85441581dd0ece) (w 0x13cc06c86948277 0x332c5b4837e82c3 0xb640c089370512 0x85441585e9066e)) (q (w 0x171429583150ac6 0x183c110882d0b82 0x1cbc398890d0dba 0x1fdc26d85a30e4e) (w 0x4ec40582151056 0x4ec24081388277 0x9ae4ce862c8277 0x216a1acc06506b1)))) (q (q (q (w 0x16aa1d6c86b0012 0xf56038885f110e 0x23d41ea84e108ad 0x1c442f85ab0e4e) (w 0x218c52f862c87ab 0x6241568b2f066e 0x2641ea859d06ae 0xc8c16682370eee)) (q (w 0x1c9444a8727121a 0x2d0c038885f0b56 0x217c2d58727121a 0x230401543d580e2) (w 0xc2a207c5fb07f7 0xa34156442980a2 0xd0c0f54431949e 0xf962c283e48877))) (q (q (w 0x243416c8a590ffd 0x217c16385a30e4e 0xa9422a444b80e2 0xe9422b845f014a) (w 0x24342e282c7062a 0x168c393893b11ea 0x1c442f844b1086 0x112e14d8466854b)) (q (w 0x217a22ac9190cc9 0x39a230c0710b4a 0xa94230446f8a6a 0x2d14061808a88e3) (w 0x14418944d194ee 0x6cc12340518b8e 0xc6c3a387a705f6 0x5045af42478516))))) (q (q (q (q (w 0x172270c2df124e 0xf4056405d8656 0x5d406280f689fb 0x14262b489ca82eb) (w 0x18fc2abc4d510b9 0xc6c2308727121a 0x20d45338861054a 0x17b448b44618a12)) (q (w 0x15c60a180108a13 0x612098c4a90261 0x69a062c2cd018a 0x18c4188418582ca) (w 0x137426d8527085e 0x133c0ae86d48af3 0xa8c55380a2899f 0x3104431457b80da))) (q (q (w 0x1c4524885e8afb 0x137421e8861054a 0x1354316443d8afa 0x24342be88610b03) (w 0x1c442f85a30e4e 0x161e05d8c748b07 0xf3406c855d09dd 0x60405684d3083a)) (q (w 0x18cc33f85870ffe 0xc5419180f30132 0x17042e285c90a6a 0x22e449a86dd134e) (w 0x1c9c396872f121a 0x1ddc2c1885b08e2 0x15f443082a508a6 0x3cc31984fc8b07)))) (q (q (q (w 0xa54397893504b6 0x1694398860f0302 0x204c22987770646 0x1c442f82a50b06) (w 0x1ffc59e857d10c2 0x1c442f857d10c2 0x2184152891289fb 0x1636038885f0afa)) (q (w 0x6c427380dd0bfd 0x163418a82a30342 0x1c9c49d84fd0176 0xa9421e85830b4a) (w 0x1c442f857d10c2 0x115c10e845e887b 0x14d40798633074a 0x1c9c47a890d0b82))) (q (q (w 0xa942d383210646 0x1c442f88430eee 0x4f453644fd81d6 0x160e29586088afb) (w 0x218418a88631362 0x169c393893b09fa 0x10f4421807110be 0x337c0d089f08b1b)) (q (w 0xb3416b88251026 0x10f442183150b1a 0x3e22c6c07110be 0xc7407ccb8901b6) (w 0x2094230885b1426 0x1c9c47a8863059a 0x210c2d1872d1172 0x164e21e807110be)))))))) (q (q (q (q (q (q (w 0x16be0bc816506f5 0x69c1da825d0699 0xde42908b370132 0x6cc50e834c8b63) (w 0x16bc2d88337057a 0x217c523877711b2 0xaf6230885b00e2 0x5e40bf825d00f9)) (q (w 0xdec1bc85210832 0x6cc19b802b069a 0xaf44278b890192 0x1ddc23082df10b6) (w 0xaf6038885f148e 0x5fc230c61512e1 0x18222d7c37b0a42 0x14ac29b88610656))) (q (q (w 0xe8411381a48b63 0x11840bf897109a6 0x20d42d783410b62 0x209414580ed051a) (w 0x218c3bb867d057a 0x22e439388f50b1a 0x183c39786dd0e5a 0x217c42185a30e62)) (q (w 0xaf62c9843d00e2 0x21841bd83370bf5 0x27c2230cb6f02fe 0x7f406782b10312) (w 0x20d42d880f30c76 0x32441281570672 0x1c442f8777066e 0x55e392889501d6)))) (q (q (q (w 0xabc412835f0191 0xbf431d8835019e 0x14840bc861d01e6 0x3ac3bb815706f6) (w 0x167439288950cae 0x11842228441088e 0x183c2c982bd063a 0x168c393890d0e62)) (q (w 0x210c2c6807110be 0x18220abc863087a 0xfdc29a8861000a 0x55e43181570a56) (w 0x1c9c158c93b1361 0x1c442f81570b46 0x2a7a0abc43d1086 0x1ffc2a187271276))) (q (q (w 0x210c038885f02ae 0x1bc18e42bd887a 0x29407b80c11456 0xb6415e81a10546) (w 0x150c39789350302 0x1c442f81570ffe 0x218c2c1843d1086 0xce42078824857b)) (q (w 0xc54195837b106a 0x60416c8863057a 0x1ffc2a187310c1e 0xaf6038885f02ae) (w 0x233218ec41d099d 0x158c4e5882507aa 0x247c2e2862d106a 0x243449d886310c2))))) (q (q (q (q (w 0x55c3ff85430e4e 0x10f4421807110be 0x25c30e4157857a 0xbf41bd8379045a) (w 0x22543078a9505f6 0x1c9c39287310cae 0x134a04bc28b0672 0x7aa15ec1810e52)) (q (w 0xdfc269825d06c6 0x1b7419f87770302 0x26cc398860f0e5e 0xc9a1eac72511da) (w 0x12fc49683d505d6 0x169c39284c511da 0x217c0ab833f08a6 0x257c4ac42eb80e2))) (q (q (w 0x1c442f894d10b6 0xf565c481b301b6 0x1edc06d84ed0ac1 0x2c221ec2df0bb2) (w 0x216c0e98753122a 0x2e241ea82df087a 0x1ffc02f882501b6 0x1edc25f88950e4e)) (q (w 0x217c2d3872511da 0xf560ab85d900e2 0x2641d388ff13ed 0xdfc18b83190afe) (w 0x1ddc1ea818113aa 0x13143938843067e 0x1cc4307872f0dba 0x169c39288ed1366)))) (q (q (q (w 0x1c442f815705d6 0x39c1168ad485d7 0xcfc1e283750c9a 0x14069831e845b) (w 0xebc279885a862f 0x2e2423e894d0366 0x1cb445c87b701b6 0x204c3ff80950bb2)) (q (w 0xb3416b82d9104a 0x55c038885f05d6 0xdd627e85c485d7 0x25439388f514d9) (w 0xa7c06580a51086 0xb7c17588350656 0xdd61ba8860812b 0x24341ba8453064d))) (q (q (w 0x218415285a70e4e 0x55c038885f012a 0x155a04ac2a701d6 0x79c42d850d026a) (w 0x243448e88ed0556 0x1cb439284c50642 0x204c23889130e4e 0x2c4464185870342)) (q (w 0x2ec6258bf50822 0x3ac17588350eee 0x21843dd8825059a 0x1c442f8157012a) (w 0x4d42d98374826b 0x25441282cd02ae 0x8ba09ac07110be 0x28ac5bd81e7888e)))))) (q (q (q (w 0x79e2ce81e6845f 0x69c57182650565 0x24c04042a58c6e 0x2ac09e8c548103) (w 0x206152862f0102 0x177449681e71456 0x183c2628093897e 0x1c9439888ed112a)) (q (w 0xb340ab88430b56 0x11e2055c07110be 0xc442d40d581aa 0x1fac26282ab0f6e) (w 0xcac05585871026 0x2544128433026a 0x1764038885f01d6 0xc6175883502ae))) (q (w 0x1a4c192813d09ed 0x9742bf82330cea 0x24d4307837f06f6 0x16fc2d3872f0e62) (w 0x604038885f05b2 0x12b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805979736741134340),(2,16980213949),(3,968378385838825631),(4,2089179),(5,13825851550),(6,16980582587),(7,17047691390),(8,981874339568910491),(9,981891931754954907),(11,16711131221),(12,136904634491092),(13,1824166764683296772),(17,2804202359321729925138),(18,16711860349),(19,139651869827254),(20,117658147291287),(21,140201558532279),(22,1787965339641208836),(23,1139513521538924692),(24,14630985818),(25,777511577262194832877031866391),(26,17114800315),(27,9335115467919631769769),(28,1058466322043068575),(29,579387977797812130688010534940),(31,145138219417609),(32,1245321),(33,1376393),(34,16913473660),(35,1531362425999163483),(36,1144017671995867295),(38,1842014031989407748),(39,140754468823253),(40,65894058083342404176658583),(41,11806479191216153272361),(45,13691617436),(46,1139537711868600489),(47,8458710684609197477786517288443928),(48,8080547691683472654484),(49,631425591143892819641814704303),(50,222656339492894),(51,11806195463340117188633),(52,15704498285),(53,7748821411228341882467390058758148),(54,117111008805013),(55,1117010919316193430),(56,16711893082),(60,833266547921559714),(61,8120729636),(62,23576857594774246886965252),(63,1116994974384062515),(64,435612939495198313991628153483903323275285),(65,7896035226495579611288),(66,210015244574767),(67,108203546873496218693460009),(68,16711999613),(69,255039224581488759049782706180),(70,13020446739),(71,127005942415513),(73,520004632062886819282091139540655389523992),(74,626463550431153958807715168281),(75,933433993256293404051216195588),(76,1747438439814627332),(77,10404224894390134603803),(78,1144041311227420798),(79,106663500800149),(80,94904624722236330264117283),(81,873787398487720084),(86,693329840980671586912967008264),(87,873787398689071253),(88,106663500783765),(89,106663500816533),(90,959373384130732181),(91,70730646904581905028677781),(95,2072825),(98,544967994196090905),(99,22972025741072761161400324),(100,118210252169369),(101,117110606323865),(102,23576045938027306682605586),(103,10256777031044749778962),(104,10256777044239291965458),(105,103366375219353),(106,127008090284185),(107,16711630906),(108,196819494158383),(110,138553297944749),(111,968380583385489559),(112,968380584794800279),(114,819744752983539863),(115,1769956437951479812),(116,1121513417418801305),(118,229253879095315),(119,153941828894725),(120,9371999958215322099796),(121,1783467236833591300),(124,1612406876380799079),(127,140203773485214),(128,140203236450487),(129,140204444180663),(130,69825900961833),(133,9297996782744386895935),(134,1121514516997415048),(135,1823999633479925764),(137,792373505792582579763554877472),(138,68727597367325),(139,208923920908413),(141,873787398823321755),(142,873801142919995547),(143,968374536541331609),(145,873801142920011931),(146,68723436609561),(148,986394983572717723),(149,9298280527668624695432),(150,8633950029289935356063),(152,1139532216055324835),(155,1805985234970443780),(156,14362787894),(157,9408897942815610683446),(159,15495535255487798001684),(160,116558635663509),(163,118761551306910),(164,12684894363),(165,1058466322848374946),(167,139103053480093),(169,66497967581803813602001044),(171,14630764634),(172,12482895930),(174,220457316237342),(176,886396200846194710691126198302),(179,17047691355),(180,1693470020338655316),(181,3858152795753485615864901622975020390590595076),(185,1121499672852316308),(186,10330428913095131996180),(187,1261038684069896200),(190,224855362748446),(193,15772254405),(194,213860246609966),(197,1139513518182801490),(199,15386196902770717016099),(201,15384809760547429187619),(204,227054654545955),(205,855787295844130979),(210,215509715378222),(211,213860246470686),(212,66526158405699),(216,94569275629730),(219,1612349146650714147),(220,153934379556886),(226,10846928735012546469922),(227,140204645728380),(229,1486246156249423938),(230,8781505963632006348969),(231,14430150809),(232,1148518522038804630),(235,1116976278525124663),(236,1035923583082487970),(237,7932973739093594939540),(240,1035923583082487973),(244,217708537167902),(245,215509513912350),(246,1751936541212688388),(247,140203236221087),(248,589330793994149886598936281258),(250,1049443179064270998),(252,136353669906501),(253,15385147557460670873604),(254,1787965338231652356),(256,13209003790334295916614),(257,108208232936534519982293062),(258,13355929156956256428111),(259,8560140527299170836616),(265,1342130966160039973),(266,16711598134),(267,96720928442545886531616816),(268,103366643802266),(269,1044936280230928520),(270,10182985580287610781717),(272,17114833131),(274,1121522765750542390),(275,1769950939722170372),(278,520003631430117401962648896046818329329668),(279,31060366573502569631088672052626427072082266488852),(280,127008022913193),(282,1769956439092584452),(284,125737472686861167922864231),(286,1914088669464338473),(289,1144034166347645011),(290,1144014369366941753),(291,435613608145772085202281999479005579247671),(292,9372081032902474661998),(293,93701049016916505224740902),(294,11438125272444625674278),(295,1720444883556589615),(296,127008023109815),(297,50780492796995225814229032),(299,1342104578082299938),(301,25300672537),(303,1342104577746755623),(309,15704498297),(311,1157553209889628323),(314,136903627808937),(315,118779507625996565514174468),(317,129207314849979),(318,1878102208072605781),(319,1531270608053313561),(320,1369121227842879528),(321,77077728908584877448069288),(322,9445804950007779418287),(324,129206912041109),(330,11806479223651746291744),(340,66526561083412),(344,27985281109),(346,93701049016916508178088039),(348,127008023036057),(350,12987768953989453250585),(353,139102986395804),(359,314460346836157933512206548996),(360,129207382007995),(371,1441218405373247533),(373,14630469691),(374,9334971325789091045444),(375,167680758104094),(380,1441184319506030617),(391,995399983804268701),(395,9334971336788368760985),(398,4648984877825706541086),(399,918837690426007708),(404,140201558532283),(406,1153060608600088763),(407,139101912670395),(421,1765453939111059511),(422,544996034964029478),(424,9371792768990950310058),(425,6896229738623997239903726631813124),(427,1751946989861617668),(428,38084041293694983679098910),(433,118788768058170149165268996),(435,6491064345585317428149157447843865),(437,139650796044470),(438,1769961388371099652),(441,17181958331),(443,11437526295343385591830),(446,255041944849009797557095907332),(452,229252805451826),(454,119860593516741),(455,1736901),(456,1878102205388177476),(460,15503384725),(462,56493914018807785389309344066371207172),(463,11437445227251558137903),(469,13691822274),(470,126452293746778),(472,15503892629),(473,1788045606406217762),(474,1441184869865873447),(475,180326819815432),(476,1373639670742876164),(478,215509044289582),(483,126457663250626),(488,129206911778965),(489,7158160952250988773529),(491,1058448729051619482),(494,995414279200456852),(496,1486237360290619461),(498,69293758047160790948467845551450456068),(502,9372022453122037629098),(504,9298217479471321538719),(506,16040943774),(508,139650460467263),(509,140204712648887),(510,1071986469256953937),(511,1787979085415464964),(516,233659576410150),(519,17114833079),(521,130306423758996),(525,180325209112584),(528,9187451444438664585364),(532,8043636202882311872663),(534,1711506412302450790),(536,107605835413450544845873187),(537,981884782848458815),(540,1058466321505992859),(541,1765453939111026734),(543,14027440332),(549,990910679573045413),(550,117110270623897),(554,990910679573176482),(558,128654538793125),(567,14499703851815465615364),(569,15237474523479162675251),(570,65592158710368317182525588),(573,37479504587904174327562244),(577,255041340828965974745089818628),(578,1751970081485447198),(579,1121514516997537945),(580,1612358492768493638),(585,59485123284244520890231058257175265284),(597,138553297944788),(599,106395655219750747506909202),(601,873787398689079446),(611,1067474072261640340),(615,4648984877825505214494),(616,3456788386330035060783271328283228950782746628),(624,76472380365899294104281252),(629,1139528917520294041),(634,115457101723629448165965854),(637,3449189),(639,3449173),(641,1612358492768493606),(642,2924859),(643,127007888785557),(644,140204712976574),(646,114852638899376231773732868),(650,752167665607172152),(656,1441211808303480877),(657,3449161),(665,1144034166481862739),(672,139104127639708),(673,25233924121),(688,1035929081647267990),(690,7932973754488771240105),(691,562982392772878361),(693,138548666662945),(694,1144052856032034879),(696,981888633555632283),(697,136903896236219),(698,138552827412571),(699,138553096585340),(700,8670938102376452030651),(701,6369204036642313598147842804244530),(702,186922681475101),(704,25503260797),(706,196821105041487),(707,117110606209177),(715,767598087922266033607938596902),(717,127007888703656),(719,119857237680279),(725,25233924151),(729,1716007812100775992),(730,959373385875783842),(731,1135035760232996921),(733,1121523864859762841),(739,927844889882189994),(740,25502392365),(744,8670929082530800148642),(746,229253677768739),(751,1135009372893061174),(753,136901748433065),(763,128651250049080),(764,23891779661),(766,3136320315491635994658),(768,37480722275684917994291204),(769,22971214066320769101824004),(770,23891632205),(771,3449113),(773,1121525515268055208),(774,117110606168217),(775,3547457),(778,25692219515670119061798916),(779,117661972283475),(780,69521167556555820678529177),(781,614054530138126393590352691218),(783,16644751480),(784,15975105570906134839331),(786,8486376072851028746393),(787,76775940166486703441641510),(789,8560329694978141315230),(790,25503285373),(793,3252501),(797,3252503),(798,1144042963648503813),(800,9335034390480813768762),(801,17114652862),(804,53171635038373114295630696966674153476),(805,139649251762216),(806,3219739),(808,28253503538),(809,102815747006615),(810,563009331009085466),(811,3416379),(813,119860995547220),(814,9335169511116166389880),(816,3252519),(818,990910679573086370),(819,846771849044107412),(820,100616656674964),(821,1490733261054509060),(822,3219755),(825,3416411),(830,27985068082),(833,3449143),(834,69521167601592367714730146),(835,693330445517359368271074369544),(836,3383611),(837,3219787),(839,112161528783004),(840,3219821),(846,17114316975),(853,5704925220),(854,233650919079944),(858,1121499123834806441),(862,8120868946),(863,1153060608599883932),(865,46734747664434),(873,1117013668229980356),(878,3514721),(879,66527836299334),(886,986400481130938538),(888,1121523313560445097),(893,3416427),(895,3481963),(899,1720477324451766382),(900,128656686538949),(910,93700901641122298884218921),(917,15436726471),(921,195720317870121),(924,118210789105823),(925,1441184869328953369),(930,1441182670104338464),(931,1396148323836420134),(937,101166345371796),(940,103365704229012),(941,66524614721561),(943,6973698017312745242760),(945,196819964190807),(948,572025876112670745),(950,8120844338),(954,990909029701664916),(958,1941701),(960,100066833662009),(966,16980484252),(968,108208232837426736717086790),(969,195721459228740),(973,972895730032459929),(977,819747501359702073),(993,119861130461268),(995,140754468823260),(1001,22817759317),(1005,572017632728301606),(1008,572023680311025726),(1009,572017632728244265),(1015,94569275646117),(1084,12617809977),(1085,100066833408057),(1086,38387342839901100647579680),(1089,66525956866098),(1090,8560118007651766681736),(1097,23892107372),(1098,3383607),(1099,76171477256712379035877500),(1100,4464575970687882510377),(1106,17181941973),(1107,15906726044),(1110,93695551328666912121307177),(1114,140203705983135),(1115,1531327239747706931),(1116,3481959),(1118,8121057348),(1125,136903627808918),(1126,23891451940),(1133,1369127825113989160),(1134,139103053717676),(1135,27649843256),(1136,117110606332057),(1138,8120631301),(1139,196819964190799),(1142,3383679),(1144,69827109437495),(1146,3416405),(1147,7248502869),(1150,100616656699542),(1151,193521361985568),(1153,129207314702490),(1154,113262516822174),(1155,1153058408234655928),(1156,1121523864994226360),(1157,562984042241654809),(1158,3416445),(1161,68727597400120),(1162,127008023011478),(1165,129207314800794),(1167,25502392379),(1171,139100973129882),(1174,210015244378174),(1176,3449209),(1178,3514649),(1179,23622975513),(1180,2916357),(1181,3416421),(1183,140754200232119),(1185,1441211807900737568),(1188,140204444549336),(1189,17114800363),(1190,127005875314838),(1191,3137657),(1192,69827109437502),(1194,8633932013241286017178),(1196,544992184458739750),(1203,572025879535648830),(1207,842274297670394025),(1208,66526158405700),(1210,1040432681274597526),(1212,131400163336254),(1213,3481929),(1215,3407993),(1222,10330428905398617710612),(1228,8670965130571285889173),(1229,7248453714),(1231,8389599340),(1232,23958888556),(1233,8389492821),(1236,896368328881499156793367478314),(1238,968380583385440407),(1239,66526158405709),(1240,23891640405),(1241,210015244632123),(1243,186923084324932),(1253,140203705983159),(1254,195721459228708),(1255,1720444883825385527),(1256,1724982023724638259),(1258,11806488197316097802265),(1259,1441185969377484837),(1263,38387453335714659312222246),(1265,1396172513293557801),(1266,8121057316),(1267,117660227166266),(1269,195720251088973),(1271,139652204838981),(1272,8120868900),(1279,11585127268431583174682),(1282,1720571878760570927),(1296,104466155413652),(1297,27716632626),(1299,115463853326510728799469615),(1300,8744810636617775857818),(1302,3449191),(1304,1612349146650828841),(1306,1139539911093215405),(1308,1076489516310028442),(1310,963886874597425235),(1311,9150544430646875717796),(1313,4464503925738496786487),(1315,186922681647181),(1316,68727597793336),(1317,1612349146650943555),(1318,27985420396),(1321,792373505792600594162064359456),(1323,15905824889),(1328,195720250761257),(1330,954864287280816280),(1333,180325611864134),(1335,96725281459813916304801824),(1339,11437553315291949621270),(1342,886441239089080152942978261116),(1343,968378385838825625),(1345,229254281846834),(1347,118211795673241),(1354,1396148323836420118),(1355,1720444883825049647),(1357,981901827359596693),(1358,231452902449202),(1369,125736255201669285199405106),(1372,10330559518033947336712),(1376,1612347497383387183),(1378,9150639029325103300719),(1385,208915598368813),(1388,195721458720809),(1392,990910129816936596),(1394,1663173),(1397,208915598368797),(1405,130857655902378),(1406,129205167038633),(1407,1121517267924459716),(1410,100065961246871),(1411,136903627808966),(1413,115465624470716807497236583),(1415,1148521271623344298),(1416,13691756731),(1425,1747420847360221218),(1428,8486331036854419472534),(1430,544985588529823794),(1431,11437553313642615029798),(1433,544983389372465174),(1435,102770500975310554949681181),(1436,1441185969377509405),(1437,873799494055248023),(1438,8389599292),(1439,12684599417),(1441,25502392397),(1443,856739739813442738857416294421),(1445,128655343722617),(1446,140203236221103),(1447,1144045709810909342),(1450,186923084324884),(1451,186922681647171),(1452,855785096552456355),(1454,562984042308763680),(1455,139100771614868),(1456,139100973129898),(1459,23891304484),(1461,1720444883825385534),(1463,25502392349),(1468,1671365),(1470,139104060407995),(1471,11476992165),(1473,103366375350441),(1474,117109331099801),(1475,69521056876091378421235864),(1476,118209782268057),(1477,11437553315291949621286),(1484,1441220604195168281),(1485,102265051635863),(1486,138553297895597),(1492,968382784556425378),(1495,495455339551563846),(1496,572025879535648827),(1505,8120918101),(1508,7896134314482937823383),(1519,113812272791734),(1520,4686036004053235204121),(1522,1135028614817333413),(1524,68727597391928),(1526,130304745775252),(1530,118211795779737),(1531,121510733455532),(1532,1139541563380678826),(1535,207266465562683),(1536,231452902572052),(1537,1396185707164540963),(1538,963862687354896441),(1539,1053942376483864633),(1540,128653061865505),(1542,17181941980),(1544,1053925883809447993),(1545,100065759666233),(1549,1040432681274646678),(1551,1139531664554655897),(1556,8523364136590219919510),(1559,8523364145386782736542),(1560,127006345191593),(1565,878301993499820183),(1567,122113313967531487679283232),(1568,17114833109),(1570,981888635099136155),(1573,120960709206169),(1574,918837139931873428),(1575,17181941933),(1576,1612347497383321638),(1577,1612347497383321641),(1580,126458199531622),(1581,1135043461243666541),(1582,139654889914492),(1585,139651869827258),(1588,206720401080441),(1590,138552223965370),(1593,102265185853589),(1594,103365435662484),(1595,9298212981914779746415),(1598,1616862092395864126),(1599,8707921659766834151599),(1600,231453036814356),(1601,112162736734356),(1608,1794245),(1610,873803341943267476),(1616,5704925234),(1618,117660227461178),(1625,139648178307105),(1626,1053944575909773375),(1628,1135009369202589759),(1633,1135009372893577279),(1637,128105722486932),(1639,986394981894971547),(1640,9150404808061968646292),(1641,106663500767381),(1642,139104060408012),(1645,954863182198333499),(1647,103366375317668),(1649,139654621479032),(1650,1035930177400258623),(1651,106663500800151),(1652,8634112156673470488639),(1654,792357796103193085969385381994),(1655,17114800297),(1658,101166345396372),(1660,20871880763),(1662,113811936993429),(1664,1144050657008746559),(1668,1035927978377003071),(1669,1053942376886517823),(1672,8634112146777865838632),(1676,1711507508860797053),(1687,8633923006041897058458),(1700,15238064573655093862462),(1701,120410818838682),(1702,873798943896707223),(1703,14094267337698205089876),(1704,8634112156673470488634),(1705,92369178271801),(1710,27985420365),(1711,25301065757),(1712,1058458075168858268),(1713,1612358492499599401),(1718,1058466322647072955)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2454614 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ae28688ff0b81 0x1b74307837f04ba 0x16cc39787310642 0x55c3bb85a71226) (w 0x604038885f05b2 0x4d404a8860826b 0xc43ff82eb0bba 0x2a6a04ac157098a)) (q (w 0xa7c15f814102da 0x11f41d8872a826b 0x50454d807501c6 0xc409a82dd005e) (w 0x190419581570866 0xcdc1758835124e 0xec40a0416d812a 0x66c13681d9005e))) (q (q (w 0xc409a82c505ba 0x190419581570866 0xcdc1758835124e 0x20d4493816d0052) (w 0x25419b803105d6 0xa54055402f91da 0x1cc448686dd0c1e 0x21842d387270e5e)) (q (w 0x23b404a8347005e 0x217c16c81570eee 0xc43ff818100e2 0xc43ff82d911be) (w 0xb12017c07110be 0x135c09680e11852 0x26a2018c4d509b2 0x1c60e2818d0002)))) (q (q (q (w 0x2ca204ac4010c01 0x2c3a055c2c114ca 0x5540a3412d96fe 0x33c05d84810212) (w 0x2b2084c0c11012 0xf40c0875b0632 0x18e431a80430212 0x14cc12182270006)) (q (w 0x19f4221844908a2 0x123c1458a951506 0x1c9444a8727103a 0x145a001c72f126a) (w 0x12dc29783db0abe 0x1c9c37d870d01e6 0xf7c1ed80c68213 0x4d60078874818f))) (q (q (w 0x3a0a3c0d71075 0x15cc08181558cb6 0x55e0068045002e 0xc420b6c4db0d09) (w 0x66e26d851f023a 0xba0e2c3050145 0x3820f3c00f0972 0x79a119c4db09ba)) (q (w 0x89401441038206 0x25540948393160e 0xa9c3788b59057e 0x1ad4172810302ae) (w 0xa44428d4a83cf 0x224c66f40298576 0x11424b830500d2 0x306c6a486e3017e))))) (q (q (q (q (w 0x3c2dd80410052 0x40c28789090012 0x79c19b815705ca 0xa42f18bf68053) (w 0x112014c10302ae 0x89605f81e7804a 0x1a12121cb0702ad 0x90c1c984f904de)) (q (w 0x241c6488aff17ee 0x40c0ab82251212 0x40c13d82e10052 0x1014235402982ae) (w 0x149c1888b11080e 0x3fe07f8b4e8207 0xc4429484131621 0x87c181817282af))) (q (q (w 0x5c408180ff02ae 0xa426e82890146 0x11fc210410389b6 0x90e2f5832c82af) (w 0xfcc1c6840708d5 0x104c5f6805a84df 0x3fc182826f0a52 0x4a404f811d02de)) (q (w 0x40c18484db09ba 0x2bec235427b8052 0xf9c2098528852b 0x474094827b0962) (w 0xa40b780ff052a 0xc2426e84db013e 0x9c0f8427b8206 0x9ec1218541094e)))) (q (q (q (w 0x27c08e80ff052a 0x5bc26d84dd0252 0x3fe01481030612 0x16c51a84b10529) (w 0x3fc14a830f01fe 0x105420385288207 0x40e14a810303e3 0x40c26d809f0625)) (q (w 0xc4a081c0ff09ba 0x137408184db0252 0xc1c0b9410381fe 0x137426d821f013e) (w 0x13741e841738206 0x90c0ab80248487 0x54446e805b008a 0x5cc1868103043e))) (q (q (w 0x11fc0f3410381fe 0x136c0818665001a 0x3fc51c410389ba 0x48c1fa40ff8206) (w 0x40c26e80ff09b6 0x3fc2b9815481ff 0x3fe0068045002e 0x3fa081c27703d5)) (q (w 0x1a452640ff806a 0x226044804482a3 0xd40b3400d801a 0x9d40aac573005e) (w 0x8541a2896682af 0x1a40148035001e 0x5ce05f804501fe 0x293416486810b2d)))))) (q (q (q (q (q (w 0x8542a681bd1a16 0x2fc02280690052 0x340b98d1102aa 0x55c07f8035001e) (w 0x2ce40ad810284ef 0x139427181df06fe 0x232c06082b31342 0x2acc6018053051e)) (q (w 0x1a452686810d3e 0x18f4022815508fe 0x154c2aa8d09017e 0x85413b82c910ca) (w 0x340b98d110052 0x55c07f8035001e 0xa601680f2801b 0x1a02006c00d0449))) (q (q (w 0x3406b89e302a2 0xd405f8044806b 0x33bc40840359296 0x3a41294053806a) (w 0x114483850f058e 0xa9c05f85ef1292 0x14c23f800d01ae 0x3408b4035806a)) (q (w 0x2acc48680bf008a 0x35c145847f069e 0x1e02029c00f001a 0x14e153805301d2) (w 0x11b41708215006a 0x17bc0298214806b 0x542029c035120e 0x33b2074c0450c16)))) (q (q (q (w 0x3a434f82390c16 0x241c2f7800f00a6 0x10c095800d006a 0x1da406b400f817e) (w 0x85201ac2d5001a 0x4d42f78567127e 0x205440082d5006a 0x168423f812b001e)) (q (w 0x114021800d01ae 0x3040dc400f817e 0x43417080ab0ff6 0x181c34189e3042a) (w 0x203c422891f0e7a 0x10c00680d7001e 0x3e05f8045002e 0xf41db817706cd))) (q (q (w 0x85424387fb05aa 0x1a0c291860f13c6 0x247c39e87430c0e 0x11b400680d7101e) (w 0x2fc044400d802e 0x79c13a800e806b 0x59a007c0bf006a 0x94422800d19de)) (q (w 0xbc05f8045002e 0x3601a800f0032 0x2f92007c009005d 0x161c5c284eb1622) (w 0x28fa00bcbf50822 0x185200cc00d0b0e 0x9622b84590152 0x5c424d89990145))))) (q (q (q (q (w 0x10e0be8712806b 0xb1c28a40458aba 0x152c43982bf058a 0x15c41894053801a) (w 0x167a044c6530616 0x1564aa822900aa 0x6740ec85011395 0x21a2055c35f058a)) (q (w 0xb7415f405380a6 0x10a2055c0ab06be 0x22202ac95500aa 0x2ac0048055033e) (w 0x9c44e5405586be 0x1dc1af800900a2 0x50c009405180aa 0x754185831309be))) (q (q (w 0x14416281d104da 0xd7c004805500e6 0x156006861e80a3 0x20aa044c91f13cd) (w 0x2ae0068c1303ae 0x66a05fc0171895 0x229c29e8b1109ba 0x11440f68b2281af)) (q (w 0x3a633e8a83115a 0x2cc08881db1009 0x20ec41586551732 0x183c26d84dd14ae) (w 0x3429585c10e86 0xa8c0a180a281ff 0x73413c87ef0166 0x3fc081c36501c2)))) (q (q (q (w 0x35c29f88a70ac6 0x162428f84db09ba 0x3042bd40ff8016 0x110c54a81a11096) (w 0x195c33e889509ca 0x16ac39387251276 0x20b416683390516 0x3fc439883d0206)) (q (w 0x158c004802f0016 0x14fc453852b0442 0x147c26d84dd01ae 0x12ca07fc00d0b12) (w 0x1232081c0df0236 0x2be00680b5015e 0x51423580d30919 0x11e405780a30286))) (q (q (w 0x17a45ef80e10efa 0x137426d810301fe 0x342b188a701ae 0x20ec4858804815f) (w 0x178205ac00d10e6 0x2792057c563015e 0xb9c0e0828b01d2 0x20f4434882d0496)) (q (w 0x24d430785c101de 0x1cbc398890d112a 0x2d463487270e4a 0xcdc2f440b58156) (w 0x2d6004802f016a 0x34e5fa820915f5 0x2bc30f899f0aed 0x3400482210a56))))))) (q (q (q (q (q (q (w 0x35e0068510815f 0x5b207fc73906d1 0x135423e82b709ba 0x17a407f85630bd2) (w 0x26b466840ff8ac6 0x272c23e84db19a6 0x342b180ff09ba 0x165411f828281ff)) (q (w 0x10bc21585110a52 0x3426a80af0ac6 0x43626a872a8207 0x165207fc0ff0206) (w 0x136c1f984030a22 0x241b0826918fe 0x1dc057856309aa 0x158c2f4800d01fe))) (q (q (w 0x2384240844a80ef 0x1f4c4248b85002e 0x604402801785d2 0x3439e84ff16ba) (w 0x1aac146860281ff 0x5c05541039942 0x171439e80ff09fe 0xa41574017801a)) (q (w 0x13ec34185f916ce 0x28c49b80c10db6 0x14a42ca8309086e 0x2ac40281a103ee) (w 0xa8c2bc8ccb053e 0x1e0c26d82890b0e 0xc8c18a882b0652 0x17a419b80170642)))) (q (q (q (w 0x158c05784dd1396 0x21cc004802f00ee 0x40a014c00d0442 0x212422189a30a6a) (w 0x5c19183210052 0x1e0c03b81dd005e 0xcdc004822110e6 0x158c4e5882b0bd2)) (q (w 0x5bc6224017801a 0xa2405182bf053e 0x2416e84db01c2 0x34c402402989ba) (w 0x20ac19c8b9905f6 0x1f4c424802900fe 0x1d0c27f86890c1e 0x247c18d873d0e6e))) (q (q (w 0x158c01780171076 0x24110887300ee 0x158c4e54017801a 0x3fe5e1884a81a7) (w 0x243448f827d1061 0xa407f82dd12fe 0x7aa014c009005e 0x12ec26983cd01b2)) (q (w 0x1fe40c080ad02b2 0x1cb445c8453039e 0x247c39786dd126a 0x18d407385df059a) (w 0x17141918537026e 0x10b449c85c10a6a 0x168c393893b121a 0x5c0148009005e))))) (q (q (q (q (w 0x40e11084d500ee 0x247c0818bc31061 0xbc2d18727121a 0x44a081c0170012) (w 0x73c05a856b0a42 0x110c1ff884b0cf2 0xab433e839f0382 0x20b4661828b059a)) (q (w 0x22540ee8563107a 0x24e4398860f0e4a 0x1c9c49d890d085a 0xa4004802f0b46) (w 0x88426a8077002e 0xf7433240298206 0x7f42ae8a4a816b 0x14d400d80f30e22))) (q (q (w 0x6e2e285c10642 0x6c173809513c9 0xddc0e081c309ce 0x4740d080a30182) (w 0x23402d8c830266 0x22e4393890d1276 0x183c39288950e5a 0x11d200dc5a50e62)) (q (w 0x7c404ac4350612 0x106400d8407081a 0x18c2f4800b066e 0x2bf445a85d90a26) (w 0x1c9c49d893900ee 0x5c0e780ab0b4a 0xa2411080b50276 0x158c05784dd09b6)))) (q (q (q (w 0x17a200dc02901a6 0x102c111800b012a 0x11ac1d58ae515f6 0x136c14480b50036) (w 0xa42b184dd116a 0xf9c1c784168037 0x332c0fb859480c7 0x2cc5888c83053e)) (q (w 0x2bc26e806300b6 0x1dc0148afd0ac6 0x18e00482210956 0x11dc23e89ad0919) (w 0x3426e80630856 0x25619485e880c7 0xa404a84db00c5 0x7dc1fe40638ac6))) (q (q (w 0x332c14f82a309a6 0x244c39783150dba 0x200443485a70302 0x6c26d82890156) (w 0xa40698063039e 0x8842b18077002e 0x161a00bc4d5015e 0x12d4428401b967e)) (q (w 0xf9c06e87748053 0x14a426e826f0362 0x2ec065801916fe 0x18e03680b48033) (w 0x168c393890d0111 0x334409682a280ef 0x6403b84dd00da 0x240178b3d062a)))))) (q (q (q (q (q (w 0x187c0048577001a 0xf3406c4019801a 0x18cc0d380ad00ef 0x1b74079809909a6) (w 0xc8c19088b9126a 0x1cbc12d84bb096e 0xb640c08b3d0e5a 0x12d43b987fd0b46)) (q (w 0xa402a84530aee 0xbc110801709aa 0x2cf42ba40298012 0x1540148587062a) (w 0x5c05785630032 0x136c004802f0442 0x12440af809a8033 0x2435e87c28053))) (q (q (w 0x6402a85d90c2e 0x346718009802e 0x49c01c8034802f 0x9540a5800b07e2) (w 0x13745ce8b430a1a 0x17140a3832105a2 0xbc4398783123e 0x3400481350972)) (q (w 0x240c01a800a8033 0x35b4588891b0432 0x2e7421c849b07d6 0x91a01ac2d109ba) (w 0x2c41580ab06d6 0x18406f89ad01c2 0xfac5ce805b0166 0x246c24d8903092e)))) (q (q (q (w 0x4d441d833f10e6 0xe8430d4039801a 0xa4c148826108ae 0x20ec17e82ff0b3a) (w 0x24422c4061801a 0x226326836d0232 0xb1c03f80e312e9 0x2c433837905f6)) (q (w 0x9542ac825d04c2 0x16c099808903d6 0xe41f58b9d030e 0x44448d849b092e) (w 0x92419f831b00c2 0x1a2430780351076 0x1cdc3a184ff0d06 0x130c3c180190e7a))) (q (q (w 0x4d425c802f098a 0x244398849002e 0x2e743764017801a 0x126c24b83eb0a4a) (w 0x152c1fa8249024e 0x4d425c802f002e 0x219a00bc00d0012 0x344024019801a)) (q (w 0xe60068848806b 0x2152030c00d0919 0x342454089801a 0x25600688728123) (w 0x20aa04dc00d0be5 0x3443640af801a 0x2d600687828167 0xbc2069c00d1031))))) (q (q (q (q (w 0x3451f40dd801a 0x40e006889681bf 0x3402089c00d0da5 0x3438e4117801a) (w 0x4ae0068c5a8237 0x186a096c00d03f1 0x340374133801a 0x1fe006807e80df)) (q (w 0x197209dc00d19a1 0x34313414b801a 0x360068ac482a3 0xb020aac0bd098d) (w 0xf1a0abc0db05c6 0xba0acc47d0856 0x1254017415f8936 0x5b647280b482cf))) (q (q (w 0x2ca0b9cc110165 0xb7c18b4177980e 0x6762d180948337 0x180a0cfc0591899) (w 0x8430a401f803e 0x74616f8618839b 0x26320bac2cb02e9 0x5a401c41d585b6)) (q (w 0x7600e816a82d3 0xba0b5c3eb005d 0x128c01741d787de 0x76e1f4802e83b3) (w 0xba0efc49f005d 0x4840174127824e 0x79e252802e8243 0xba0f8c4a1005d)))) (q (q (q (w 0x4a401741f7893a 0x7e6667802e8253 0xba10ac497005d 0x123c097402f8932) (w 0x88624783f2825f 0x42009c48f0025 0x123c2564011891e 0xa62ce80288447)) (q (w 0x322112c2dd0ba1 0x18b2114cb8904e6 0xb2406942398012 0x239a11fc87b015e) (w 0xed462842478a9e 0xcf40ad837a8493 0x1c9c486823884a7 0x275c07442398b4a))) (q (q (w 0x23a074c2ad0382 0x135c16f8d4d1836 0x1a40e3408f89b2 0x1354321802b04a2) (w 0x9441fd850904a3 0x17a4071805284a3 0x3fa029c02b0016 0x1a72071c00f081e)) (q (w 0x96427840ff86ca 0x2b401e82810aa2 0x4dc33b837f0c6a 0x8d445c89350c1e) (w 0x1cb439787310632 0xcdc2b585ad0eb6 0x15bc40385e905b2 0x114c07f8053150e)))))))) (q (q (q (q (q (q (q (w 0x21a4298852f01c6 0x4ac4378787107a 0x24207806900a2 0x173445b405384a2) (w 0x6bc46e80b681c7 0x337c14f814f0356 0x73205bc2dd0bae 0x103c0e340ff814e)) (q (w 0x1fc650426180d2 0x4ac2f6840f06e6 0xe2136c00f0886 0x4ac2f6826d114a) (w 0x5fc0bc807c84db 0x13c40d9815682f3 0x4d20abc7630112 0x9c6136826f8972))) (q (q (w 0x3352139c1df16f9 0x11ac0a58275880a 0x85213bc13503be 0x141a13cc70919fa) (w 0x9da13dc47d0782 0xa5c15f42778762 0x2e6c4ff816f015e 0x51c18a811118e6)) (q (w 0x1d2432b8215029a 0xcfc059801916d6 0x59a0b7c135028e 0x9f6235827584ea) (w 0x175c139827702de 0x9b4295827103be 0x2220b7c12b0072 0x3840374271897e)))) (q (q (q (w 0x9ce26c84d7011e 0x1fc229828380aa 0x36c138429585e6 0x34c33484de852f) (w 0x116c6b18383014a 0x2640e6839d03da 0xd413f8019016a 0x11f4631872a83db)) (q (w 0x130c0f682970192 0x13fc5168055098a 0xa4c2ce89b30e96 0x3414882f300fe) (w 0x16a0f6c295026a 0x79c0ec80050eb2 0x339c1cc82150276 0xa5626b84d9135a))) (q (q (w 0x1a0c34f8c0314a5 0x1b0c346865706da 0x5e411a867513fe 0x30bc12a81eb034e) (w 0x4b4051811103f2 0xa54037847d0162 0xcfc22980b509ae 0x114c14180af09b2)) (q (w 0x15425c84c3098a 0xc64335412d826a 0x4ca0fcc2fb1352 0x111c0fc820d041e) (w 0x194454e86570df6 0x345b5874b0e92 0x2d419f812d0032 0x131425c81ed0166))))) (q (q (q (q (w 0x14c429781350986 0x5bc059826d0256 0x7e624285dc83db 0x67c058839900dd) (w 0x76426b805b0252 0xa5e5be84d903ce 0x51c0b784530a56 0x9bc02a812b03da)) (q (w 0xe2c24442a584da 0x7ac345851d1352 0x8440c685028557 0xd1c0f5866d0556) (w 0x1bbc32886fd0972 0x3426184c50cfa 0x2dac09a80b30032 0x2cc29886510e96))) (q (q (w 0x4d4152801903da 0x31f428142ad84da 0x130c26280b50906 0x4d415280190166) (w 0xabe0b782ad04da 0x51c295832b016d 0x55c152812b03da 0x4d4152800d0032)) (q (w 0x107c4d4415784da 0x19bc35b825f0a3a 0x6dc27884ef03fa 0x28b437d815701a6) (w 0x2d45b5874b0e92 0x6400684b90a62 0x9b409a81ed054a 0xab422284470166)))) (q (q (q (w 0x55e15780af02de 0x2dc5bf84e1170d 0x45c064832b16c2 0x11040448157066e) (w 0x9b429582a5055a 0x7b40a3816f08a6 0xb745bf41578256 0x249c0a0829f0546)) (q (w 0x51c152c32b16c2 0x762156c33708a6 0x66c039809f0026 0xa7c5bf845d032e) (w 0x2d844938145053a 0xab45be832b05be 0x27e0a38337022e 0x1ce039845d0091))) (q (q (w 0x23b45b582830031 0xcac22988b70d76 0x131449681ea832f 0xe0c11389d1055b) (w 0x6b41a880b104aa 0xa7409a80b50482 0x2bc147828d053e 0xc4410c845c855f)) (q (w 0x4c00880b08567 0x65c157805b03b2 0x53c03982b30282 0x114c09a829d053e) (w 0x9b40b78157013e 0x14ac5be832b0166 0x53e0f681470256 0xab43a584fb1199)))))) (q (q (q (q (q (w 0x88c0948383044e 0x114c05a81b100b2 0xa3c14681450342 0x76402d4197815e) (w 0x51400881ad055f 0xdc412a81968023 0x65e09a8a21035e 0x65c02d84b903b1)) (q (w 0x65e0088145026a 0x1d2c23d813d1901 0x11f45b5887d0112 0x4a426b83930032) (w 0x1640c082b70446 0xb7c0d88035054a 0x514008819705ba 0x2d414c80730566))) (q (q (w 0xcac22980b3026a 0xab2008c2c7028e 0x22202cc5dd0aaa 0x12fc25c8019052e) (w 0x114c600874b16d6 0x2d7c052852b0b3a 0x14b45be814f0022 0x55c04f8147026a)) (q (w 0x4ac136816f03da 0x14ac059852f0a62 0x27e0f382ae8023 0x6f4057823f13bd) (w 0x34c2ec80af022e 0x51622181668257 0x59a0a7c121005d 0x136c3cd415782d6)))) (q (q (q (w 0xf0c15c416f89ba 0x15640e187da832f 0x137409441b186aa 0x136c2da41c389b6) (w 0xaa404a41ed89ba 0x9560eb81668447 0x10ea0dbc1b70265 0x12ec0f5426d8682)) (q (w 0x15416681388533 0x2ac11f84eb0553 0xade19886668567 0x59a15dcc410269) (w 0xb2e23582c995ca 0x11b40ef82c90225 0xdba089c1350992 0xb040ff817104d2))) (q (q (w 0x11542b281c903ff 0x2d62134c4630752 0x4a0ffc1c903fe 0x2f43c642c180e6) (w 0xb1c14f85d70593 0x7fc0ed806c85a3 0x14165829b02ce 0x13ac02082d10656)) (q (w 0x76e0ef82b3058e 0x158416a80db0069 0x9bc0ed80d30b36 0xacc16381130112) (w 0x20e0e480828227 0x354a089cc410225 0xa7405e805b035e 0xb1c00280cb053e))))) (q (q (q (q (w 0x33d2165c1130566 0xacc22680bb058e 0xb8616b881c85b7 0x52408381f307a5) (w 0x11ac1d48d4d0146 0x2ec06582db0356 0x129c15982c7089a 0x20c22a41078596)) (q (w 0x354c16584a70122 0xb1c1598113020e 0xacc3c680368107 0x41c6a982cb00ae) (w 0x163c10340378226 0x1b41ca84170b16 0x52614d81ff04d2 0x4ba0d5c3f517f1))) (q (q (w 0x3842b280a3192a 0x7ce334846b0752 0x76c2a28c0d0292 0x354c253805705a2) (w 0x10415982c70226 0x41c16580370106 0x15e02b81f2806f 0xda041c4b91011)) (q (w 0xe5c27140379882 0x175c3c680bd08d6 0xd40c0837b062a 0x1d2c27d80111896) (w 0x11aa083c7510c1e 0x645828ae504f6 0x12e45b5814b042a 0x2bc1a280b3020e)))) (q (q (q (w 0x41e13880371896 0x41c089c4b903bd 0x5ac01741078576 0x195c17e84b90222) (w 0x51c18a89d50d3e 0x2df466a85d700fe 0x14ec01b80350226 0x310408b8135020e)) (q (w 0x2ec5708054820f 0x310409a81070226 0x136c14482a2820f 0xa7c00a80788223) (w 0x1e3405e81550546 0x5608385d70a8e 0x21f400c84b904ed 0x140a38545067e))) (q (q (w 0xdc00a83150656 0x310409a80350302 0x12fc09a40158166 0x2ec57080891882) (w 0x31041374015802a 0x175a00ac01503be 0x310429d81350226 0x2b940a54079802a)) (q (w 0x4d426d828908d6 0x13c03c85cd1882 0xb242354015802a 0x13c1cb88bc809f) (w 0x13e00a85d70a56 0x70433e83ff03d1 0xa2c0628ac1048e 0x20fc438886b0e8e))))))) (q (q (q (q (q (q (w 0x3bc25c882f1012 0x1cbc45c8895126a 0x169c393872d0e4a 0x14bc1dc828080f3) (w 0x4241ff8431036a 0x1c9444a87271276 0xf2c4ac40c584b2 0x68443581b300f6)) (q (w 0x30466f809d11fa 0x75407b80fd0c96 0x16b439789350302 0x44e00984de820f) (w 0x52e25c84b510b1 0x4ee15181af0275 0x30c1e6808b12b1 0x60449b80f701fa))) (q (q (w 0x12dc404882f10d6 0x3bc36e84b90976 0xe0c2d3872f126a 0x77c09883b100da) (w 0x2940278037002a 0x30c1d880788187 0xdc00a804f03be 0xa8c0d6813a80f3)) (q (w 0x13c46e80790187 0x12e4083880880f3 0x13c03c81df014a 0x11f207ec015006e) (w 0x339c1ad8107985e 0x67c510807309ae 0xd9a098c2a3035a 0x202441f84bb096e)))) (q (q (q (w 0x1cbc49a864b0972 0x44a09dc7310c1e 0x4ec0cf80730262 0xa8c04881ad08da) (w 0x12a40ef80fd08d2 0x1e45c185ad054e 0xdc027801511ba 0x1ce02784a716f2)) (q (w 0x1e664182c1033d 0x934001818900f5 0x12e43c5882f107e 0x16941fc8725112a) (w 0x2fd41cb83ab00f2 0x2ec06582b70296 0x77c00a803700e6 0x13c25384a911ba))) (q (q (w 0x1ce12180039882 0x129c0488b7908d1 0x1cc06188dc80f3 0x15e40d540fd809e) (w 0x432089c0490b8e 0x1d6097847d00ea 0x90407080a30226 0x1e407e82a309b6)) (q (w 0x137425481df00e6 0x1ce001804f11ba 0x9c00982210355 0x28d410f819f0092) (w 0x20fc1458b2c8027 0x12625c8859105e 0x4c024818317e9 0xdc03980bb0196))))) (q (q (q (q (w 0x129c25481df002a 0x310402788dd0006 0x59c13c84648007 0xcdc5b083f88027) (w 0x4e00984668093 0xde41bd817f0459 0x13e2ee84c51aa2 0xfe4027875b1011)) (q (w 0x1c9447687270cae 0x24d407787310c1e 0x9f2027c5a70e5e 0xc5402780738762) (w 0x14253854507ee 0xdc00a80030656 0x1e63ad8082809f 0xfe418a8015009e))) (q (q (w 0x55a027c0030656 0xc0028083894e 0xc5400a8079009e 0x3104001832b07f2) (w 0x129c0ab8012809f 0x1419580910296 0x8b43fc40138006 0x32cc0ad818102fe)) (q (w 0x183c077837906f6 0x1cc432b88ed126a 0x1e639387250e5e 0x142a284a700e5) (w 0xaac0c6825680e7 0x19c46748ce50a06 0x32d410b84c300ca 0x2461a48347067e)))) (q (q (q (w 0xcf419d8247099d 0x24441f8871075a 0xfdc18a807900e6 0x22e439386fb08da) (w 0x169c398860f0e5a 0x4c0418037002a 0x1ce001832b000a 0x183c1bd84b91965)) (q (w 0x1d405140798e62 0x137426d828901c2 0x106a03ac3330656 0x11ac01e8367072e) (w 0xa9c61883b10c96 0xb740a480568107 0x21ac12383670c96 0x151415388a50106))) (q (q (w 0x129c195883f08da 0x21c41298003000a 0xcdc25c8809107e 0x104195831500f2) (w 0x183c39688b912f6 0x169c39789350e62 0x1cc03a8037002a 0x3104001804f0026)) (q (w 0x11ac2a282748027 0x1425380130176 0x4c625814b0006 0x31040018005094e) (w 0x11ac572802e8007 0x5ac0e1802e8027 0xbe1e784e2802b 0xd6c1ae80e1020d)))))) (q (q (q (q (q (w 0xc626c803109ae 0xa9201bc26302a1 0x10c2ad404f8192 0x15e16687468087) (w 0x45a039c39309bd 0x1d60018337009e 0xdea03ccbff0b45 0x20fa041c37f11b6)) (q (w 0x289c27a40919486 0xd64133803681df 0x45c2ee403782ca 0x1d603a814681fb) (w 0x79c0ec80050d7d 0x7640ab410d8f8e 0x3034627809e8227 0x1e340908a28813f))) (q (q (w 0x4be26c82970656 0x4c629889d709c9 0x2640bc857d06f5 0x183c09dc9eb0262) (w 0x1c9c398893b11ea 0x21040aac5a70293 0x176c25f87730006 0x130c2628555090a)) (q (w 0xaa402e8c0482af 0x5ae04782a480bb 0x177419b83450272 0x169c0ab872511da) (w 0x17600184bf00ba 0xcfc25f877302a9 0x131424284c30aaa 0xaa404787fc8273)))) (q (q (q (w 0x1e425f813905b2 0x12fc420805d194a 0x2984038405d8006 0x19b4345866304be) (w 0x1e61de80650556 0x13c45b580851366 0x24ec37d88b911da 0x1b7c393872d0e4a)) (q (w 0x31642a685a311e2 0x130c25f885300ba 0x3ac037405d898a 0x225453b805f0182) (w 0x4e6393872511da 0x208416681578b4a 0x1dac09d41839062 0x183c39388f51276))) (q (q (w 0x4ea0c4c5a70e62 0x183c0c481390ece 0x1c9c398893b11ea 0xc13981830b4e) (w 0x1ab209cc555090a 0x168c1d7872d074a 0xb5c055803f0572 0x1214309813905b2)) (q (w 0xfe00182730306 0x20e4414817702ad 0xc0978273007e 0x131426184bf0bb6) (w 0x253c383403f80ba 0xfc001812f04e6 0x13c418403f80ba 0x20843f08337067e))))) (q (q (q (q (w 0x211c42280f111e2 0xb340a485aa81e3 0x15342aa8485104e 0x4e62ed84c50986) (w 0x20c29c80871335 0x22e44018c0904b6 0x194382867b0e5a 0x183c17384c3098a)) (q (w 0x8ba043c5a70e62 0x183c04380eb0102 0x1c9439888f5112a 0x21942d385590e4e) (w 0x12fc09c81771052 0x21e2ed84c50986 0x36c08f807308f9 0xb6416b88011a22))) (q (q (w 0x15342aa848502aa 0xdec2be803a80e7 0x23d44018c0904b6 0x1cc430782e70e4e) (w 0x22e407c81730b46 0x21942ac85a30e5a 0x18f42ed808700e6 0x20a01dc4c50986)) (q (w 0x1ce03281790cf6 0x1cb437d88b90555 0x1242d182090e4e 0x254468583471a12) (w 0xaac530825e810f 0x24ec37d88b900e2 0xb64393872d069a 0x198c33886b90b46)))) (q (q (q (w 0x5f441b88390ff2 0xd1c02780c900ca 0xa9c4a88337067e 0x3c42df803b010e) (w 0x131401f800300ba 0xdea01dc4b90986 0x211a01fc2e708f6 0x19243ad405d9786)) (q (w 0x38c60f40878302 0x62c04840f185d2 0x20bc166861710b2 0x246001803b109a) (w 0x29ac06783630c71 0x11f403783af01d6 0xfe454a80c102c6 0x21343c5812f107e))) (q (q (w 0x2254396897b0006 0xb34398860f0e4a 0x3b4048846d105e 0xc01d884d105e) (w 0x2cdc04340918e4e 0x16fc179816b066e 0x1cc4307872711ea 0xa4411e8024810f)) (q (w 0x1e2c043883f0526 0x1c9c47a872d109a 0x21c0478808810f 0x213404e89eb103a) (w 0x216433e87271276 0xb8413987270c2e 0x21c40018091013a 0x175424940878076))))))))) (q (q (q (q (q (q (q (q (w 0x22e4392847301da 0x246393867d0e5a 0x11ec04c8249034d 0x1e2c01b82e7166e) (w 0x183c39688b911ea 0x24ec43589eb0e62 0x1adc4d440378e4e 0xdf40fe820d0aa2)) (q (w 0x298401240ed8776 0x3640b080cd004b 0xa4c14880ed1666 0x22e437d88f51276) (w 0x12f4393867d0e5a 0x3c440440cd8122 0x27c01b82e105b2 0x12f439388f50b7e))) (q (q (w 0x33441f8003109a 0x216433e84c10122 0x2134435878b0c2e 0x139201bc7270006) (w 0x20fa048c5310e8a 0x19f4417828b0316 0xcdc01f40cd8e4e 0xfe2df82f3009e)) (q (w 0xf64298820b0a35 0x38c1c88167039a 0xa4414986fb11ea 0xb74012881c809f) (w 0x20fc1498291009e 0x20240c0827f007e 0x1e2c33e80cd01f2 0x183c39688b911ea)))) (q (q (q (w 0x21c443589eb0e62 0x27c393893b109a 0x11ec0878c3e804b 0x134c0ba831c809f) (w 0x60436e89350152 0x1c9c49d8090819b 0x1e4206cc7310c1e 0x39c0ee8899077a)) (q (w 0x20bc56080cd009e 0x1cb445c872f0f16 0x24ec4f587310c1e 0x21ac0c080d90e4e) (w 0x2a44f7845e809f 0x16fc0c0804f007e 0x1cc430788f50f16 0x1c9c49d884d13d6))) (q (q (w 0x1a3a01fc2f308da 0x307c14e80b903b2 0x13e19582e918ea 0xdb410481a30325) (w 0x22640de826d0092 0x13c3c8881d0846 0xfc40480f9105e 0x1c9c001884d0f16)) (q (w 0x1674435872d1172 0x20c11a8676807f 0x20bc1fc8ac1012e 0x183c39688b90f16) (w 0x512024c83f0e62 0xc541ca80b70b96 0x19ec0c38a6f09be 0x77404c810f06ae))))) (q (q (q (q (w 0x10740c286748173 0x134c1248a6f06f6 0x77402480b90632 0x1b7439688b90f16) (w 0x27ac398860f0e5e 0x27c393893b109a 0xdc012803f107e 0x21ac0c080d901d6)) (q (w 0xc01d8871010e 0x24ec01188cc8093 0x8e22384450e4e 0x69417b862106d9) (w 0xdec09f81e303ca 0x2ae405484d30702 0x207462980230632 0x24c43c581810092))) (q (q (w 0x1b7449a872d1172 0x27ac398860f0e5e 0x1c9c49d884d10d6 0x9401f883f0b3a) (w 0x21c404380370006 0x8d431c40238076 0x2a5404b8163019e 0x8c40480f9105e)) (q (w 0x94223803f107e 0x225439688b90f16 0x213443589eb0e4a 0x11b4393893b0006) (w 0xec4388087006e 0x202407c882e8047 0x22e401182d9059a 0x21c01b886b0e5a)))) (q (q (q (w 0xe42011c03b10e2 0x21ac07c861713de 0xb34404882f013a 0x213416382e105b2) (w 0x1cb445c87270006 0x23d43e98022804b 0xc01d884d0e4e 0x1fc33e40238b46)) (q (w 0xde02a8283025e 0x4b411a820b05f5 0x194435d868d148e 0x1fc0a380591446) (w 0x9cc0978749022e 0xc01c80b5006e 0x8c02a81350166 0xee05882a0806f))) (q (q (w 0xfe00182b10071 0xc54274850505f5 0xe9401d8c750342 0xa5403782e90162) (w 0x83c60180d309ae 0x1a043a4805906da 0x167409a80b5007e 0xe4220808909b2)) (q (w 0x51c05781170006 0x2cc008812f04e6 0xe401b84410112 0xaba01bc0230006) (w 0x4840a082c30186 0xcac02782090622 0x194437d807f0a32 0x1f8c3a5874901a6)))))) (q (q (q (q (q (w 0x4d400180af01fa 0x26cc03a85dc8077 0x8ac07f403f826a 0x76422b845900b6) (w 0x13fc13f816703ce 0x1d2c32885190322 0x1d2437d851707b2 0x3401c8055007e)) (q (w 0x2cc0018011006e 0x59a024c023026a 0x12401a82df01c6 0x194437d851707b2) (w 0xfc3a5874909fe 0x3402a809f0076 0x4405980370032 0xc01181350072))) (q (q (w 0x11f41d78bae8077 0xdb433b404981b6 0x277c1cf80830382 0x2d401a80ab0302) (w 0x139202cc0af0b3a 0x51c105820f0bfa 0x183c28c8059009e 0x1d4427d86830df6)) (q (w 0x4ac3f1874b0e92 0x4d408b80af01fa 0x13e00180390b3a 0x2dc0698d63036d) (w 0x13140a285cd0b96 0x111400680190986 0x28b404f804f088e 0x1bec28b83d90e96)))) (q (q (q (w 0xec02a803f0e92 0xdc00680190072 0x4d405980030022 0xe402a80490046) (w 0x4d4006803b009e 0x4405980370032 0x23da01bc0230006 0xe401b803b8022)) (q (w 0x20a011c0230006 0x8a01bc1810cea 0x7646b0403f89aa 0xcac5be831103ce) (w 0xda024c53b0386 0x1314213805f034e 0x353c4f184bf049e 0x23b444a860f1062))) (q (q (w 0xb3439387250e62 0x20844228169068a 0x23b444a80ee806f 0xb341458725098a) (w 0x13e41388370b46 0xb62ce8b570059 0xb43b68483165d 0x225426184c503d2)) (q (w 0x1c9c39281b111ea 0x207c3b582cd0b56 0x1d9c0d48226805b 0x167414582930522) (w 0xdfc0c0805e80b3 0x1cc414088950c1e 0xb342d588990e4a 0x2140d38675097e))))) (q (q (q (q (w 0x5e2037c4c50986 0x6bc04182ed074e 0x27c203ac22b03ba 0x21e403a40878346) (w 0x183c043880b035e 0x1d9c2d1836d0e62 0x79c02d822b00de 0x19f4089800519aa)) (q (w 0x130c26281a70cea 0x14ec04282ad00b2 0xfe4289804f005a 0xfc0118049006e) (w 0x1c9c39288ed0006 0x1314039402d8b46 0xe9c29c40378986 0x17f438089e500f6))) (q (q (w 0x18044f2404f86ae 0xc641bd401f803e 0x291c00f405982fe 0x70402c801f809e) (w 0x20fc173824d13c6 0xfc435804907f2 0x1cc447a88950c1e 0xb342d587270e4a)) (q (w 0xb43c5884d105e 0x8c28980030b7e 0x75c0f3814e805b 0xd7410f800b00b6) (w 0xf5c197830d0622 0x13c0ec8014809f 0x96c11a404f8386 0x1fec16c806f93aa)))) (q (q (q (w 0x21442081eb01f2 0x183c26184bf098a 0x1c9439888b911da 0x21143b785a30e5a) (w 0x13c001883109aa 0x3352039c023005a 0x66c0e840758226 0x13741bf81811002)) (q (w 0x10c03a825d03b2 0x26cc49684c518b2 0x1c9439888ed0c1e 0x1d2021c5130b4e) (w 0x44c0cd40978a76 0xb5c16c88151002 0x14ec26a88370086 0x10e011802d009e))) (q (q (w 0xdec07b813d0131 0x2340c0825b01a2 0x3e431d84dd0ff2 0x32940d381e909b6) (w 0x24b426284bf010a 0x23b439688b9054e 0x1dac39789350e4a 0x216398860f05ce)) (q (w 0x872046c4db01c1 0xd4c04c89af04b6 0x169c39388f502da 0x8ac04ec1a70c5e) (w 0x27e0f381d900b6 0x164127892d00ea 0x23b43078085098a 0x14ec2d387250e62))))))) (q (q (q (q (q (q (w 0x18946a94085809e 0x173402d829d035e 0x136c03a81e703b2 0x8c08684ed0a76) (w 0x8c0168085058e 0xb12021c04300e6 0xd340d984dd011a 0x20dc19b85db194a)) (q (w 0x1ce19f804f09aa 0xb643fc80f91949 0x168c39688b900e6 0x13c19f84d5106e) (w 0x10e011802d0086 0x39c07c825b1011 0x1574260870b10b2 0x1cb445c878b013a))) (q (q (w 0xa72039c4270b46 0x60440482df0c4a 0x16c039825d06fe 0x1d40f381d90b9a) (w 0x183c435851309b6 0x1ce08685a30e62 0x136c42c84dd1751 0x6fc00f40758982)) (q (w 0x25c03a809f0376 0x54427783af0846 0x14ec28985bf00e6 0x22e439388f50f16) (w 0x13c41f80590e5a 0x1cc4307886b05ce 0x168a00fc84d0b46 0x112012c043004a)))) (q (q (q (w 0x14e44d84045884e 0xef404f86910096 0x8ac02284ef0846 0x25c0f381d900b6) (w 0x24ec43585130b7e 0x168c39688b90e4e 0x13c41f833b067a 0xb426a8025003e)) (q (w 0x10c001884d0046 0x1944241824c803f 0x12bc1a940258d06 0x84c49d88f509d2) (w 0x4645c583010d02 0xe9c36184470906 0x18bc326866d0132 0x16412781a703d6))) (q (q (w 0x1a3435086db0e96 0x79c02d822b004a 0x130c262811319aa 0xe405a853b0a26) (w 0x1fc05781170006 0x1240a3803f0032 0x9600f81350046 0x1466a81e7063d)) (q (w 0xb1c11f81130a76 0x182012c023004a 0x16c23c8b8303a2 0x13740f384db01c2) (w 0x154089800519aa 0x9400184d50a76 0x12e4002c01f0046 0x7c5e1884c803f))))) (q (q (q (q (w 0x1413780050006 0x7e13f80fe800b 0x8e00285ed06e5 0xecc28b82650211) (w 0x279421880c701d2 0x225437d893b0262 0x1144398860f0e4a 0xb342d387270cfa)) (q (w 0xc5405083fe804b 0x14ac29785d301e6 0x16433e8131004a 0x20c466d80570516) (w 0x195c44a860f0046 0x1c9c39287311276 0x1dbc41082cd0b4e 0x3c2f685d90006))) (q (q (w 0x2f0c0074023800a 0xc02e8023000a 0x12011c005001e 0x140048023081e) (w 0x334c0cf8d2e8047 0x12dc14c4025960a 0x1401d800e805b 0x2401180030072)) (q (w 0x110c51e4003800a 0x854093800a800b 0x7845c4402384aa 0x7ec393403b8452) (w 0x1354034403f8b46 0x1161a38a968087 0x14dc2e1823709c9 0x12e08a83e48093)))) (q (q (q (w 0x357c027c3b90105 0x183c025815b0692 0x24ec48680490e62 0x22e450287271aba) (w 0x169439288ed0e5a 0x12e403885028093 0x5f435c886f18ee 0x21a42c281e90cc2)) (q (w 0x75c0af40578006 0x560fb801480bb 0x11ba030c5351491 0xc41e40718a6e) (w 0x1d6001881a80e7 0xcd203fc0030a91 0xc42b40858006 0x25e0018876811b))) (q (q (w 0x212a04fc00310d1 0xc40340a18006 0x25600180948153 0x26a05bc0031059) (w 0xc437409b8006 0x30e00187868173 0x31b2063c0030495 0xc65c40cd8006)) (q (w 0x346001810a819f 0x29f2071c0030205 0xc0ce40e98006 0x3be0018c7681db) (w 0xad2078c00318b9 0xc10040f78006 0x3fe00185de81fb 0x15aa081c0030ad9)))))) (q (q (q (q (q (w 0xc2db41098006 0x43600182028217 0x330a023c003008d 0xc216410f8006) (w 0x45600185748227 0x5a08cc003038d 0xc11140178006 0x7c40fb805a8007)) (q (w 0x4860f8805a823f 0xf92003c35d000d 0x49e4868aeb098a 0x20dc3b58049107d) (w 0x28c0a180848257 0xa240f680e1044a 0x38616e84db09ba 0x143201dc03b0899))) (q (q (w 0x20fc5028d5d0b92 0x24ec49c890d106e 0x22e439288ed17d2 0x4b62d287270e5a) (w 0xa9c0ee80e100ad 0x1cb445c87270df6 0x4be04b85a5098a 0x4bc01d806f0151)) (q (w 0x161450284c503d6 0x1cc445c88ed0c1e 0x25c2d2872d0e4a 0x4b4061809f00e6) (w 0x7745f4812a80df 0xcc109807a8257 0x1344338864f0712 0x29dc032815d00be)))) (q (q (q (w 0x24b45b584c51716 0x195c47688950972 0x6c42d287270e4a 0x25c05b80d10516) (w 0xce061809f00e6 0x203456c84c50095 0x1cb445c8837107e 0x24ec49c872511da)) (q (w 0x49a025c5a50e4e 0x1f202fc90d15a6 0x13141458a270986 0x17c413806115d6) (w 0x1cb445c890d15a6 0x24e4392889511da 0x17e2d287271276 0x22b407384250695))) (q (q (w 0x1845758ad91462 0x20bc40e87910516 0x2434025805f10d6 0x1c9444a872d1172) (w 0x1694393893b1272 0x11b403780330256 0x164173809c8067 0x93c26284c3019e)) (q (w 0x1c9439888ed0c1e 0x1cc04b80a10b46 0xce019812d013e 0xce019812d01e1) (w 0x20c2025c33d00cd 0x8e4019405f9362 0x19e01f87fa80c3 0x23d408a80bf008d))))) (q (q (q (q (w 0xcc00785a50e4e 0x164027406f80c2 0x30c05b810f1582 0xbbc537404f80e6) (w 0xa7418a804b0492 0xb7427282050342 0x22e4307804f00a6 0x96c06c893b0df6)) (q (w 0x169c393872d0e62 0x1cc04f800f0232 0x77401980090172 0x18403781090152) (w 0x46401d80468097 0x1694071872711ea 0x12c0308033001e 0x6e40b18366809f))) (q (q (w 0x4642368053040a 0x24d439386fb001e 0x2e4398860f0e5e 0x1c9444a89e30012) (w 0x225407b8075013e 0x13c05480ed0e4a 0xcc039809f0096 0x12e26a803380c2)) (q (w 0x74c48280b11929 0x17da027c0c91712 0xc6c02f404b8096 0x1a449d890d0b86) (w 0x26416781f880a7 0x135405c81310c0a 0x24b406184c500b2 0x24ec0678033012e)))) (q (q (q (w 0x23b4398860f0e4e 0x1cc04b85a50e4a 0x109c2af405f8096 0x18617a851904ce) (w 0x3cc18c817b06f5 0x1c2c054806113ae 0x68411381fd089a 0xe8c1cd80a10526)) (q (w 0x138c4d88b2d09ca 0x30c27680090172 0x66437d82510bb2 0x183c080808d0892) (w 0x3c393893b0e62 0xdfa030c5a50e4a 0x120402c80c50212 0x31c031810f0262))) (q (q (w 0x30c27684d909ae 0x24ec04680b90bb2 0x1cc43078725112a 0x1c9c33e84430142) (w 0x2403980b70516 0x3c59685a5001e 0x17c03080b70516 0xce02580730066)) (q (w 0x346429b853500d5 0x23b449c81130b82 0x1c9449d890d1172 0x12e2d187270e5a) (w 0x168c39c84090e59 0x2e2406481b306de 0xb64054809f0452 0x12c078804b0066)))))))) (q (q (q (q (q (w 0x16616b80748097 0xcc16680ff1679 0x18616680b680bf 0x12c02fc03300be) (w 0x36c48a804e8097 0x8c46a98a7f18c6 0x13e0258033058e 0x5c4315808f1791)) (q (w 0x142c618894d18c6 0x301425f82e080c7 0x13c019804b00c6 0x2dc16980a8809f) (w 0x1ce0cb843e80df 0x164414384d500fd 0x1ce28580730b32 0x2c403980cd18e9))) (q (q (w 0x2ac4bc84d709b2 0x26c154803310f6 0x13c12283f90096 0x8401f404b8066) (w 0x9844f2403f92e2 0x2422680bf0342 0x14c023404f8096 0x13c2d1872711ea)) (q (w 0x17c025800f0012 0x42c4cf8058809f 0xcc027804b0012 0x12c0048b4a809f) (w 0xcc16c80a88097 0x2a019c04b009e 0xc341ae804b80ba 0x1aa027c0330386)))) (q (q (q (w 0x243442285c91686 0x1c94476872d1172 0x168c393893b1272 0xf5c59f804e80a7) (w 0x9ac027c0330386 0xc44293815e80bb 0x17e01981c3167e 0x3e404f406b84d6)) (q (w 0x22e4047807381e2 0x28203dc5a30e5a 0x3c404080bf045e 0x2dc25f85dd125a) (w 0x131403d80610206 0x23d447688950c1e 0x168c39387250e62 0x1ac030c09701d6))) (q (q (w 0xfe221803e80d7 0x14a03dcb3f0195 0x9ac01f805389aa 0x6e035801b01d6) (w 0xfc18a88e11099 0xba4075801b167a 0x17da00dc06100d6 0xf92030c87b00be)) (q (w 0x174030406b8646 0x9c142405d8036 0x2dfc185835107da 0xcc48983150c1a) (w 0x35c03d887b0136 0x1c9c48685810036 0x14c42640278b46 0x9c4cf803f00d2))))) (q (q (w 0x1aa013c0eb00ba 0x23201fc845099a 0x1d4c0ca8b89097e 0x2ec04b82df089a) (w 0x3540b780e880a7 0x14c25f808d0902 0x169439688b9012e 0x14e013801b00b2)) (q (w 0xcc039803101e1 0x40c04980b68063 0x25c07584c50062 0x14c050889511da) (w 0x1c9439888b90c1e 0x9c02c85a50e5a 0x1b8036 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,68175828525076),(2,117661971996755),(3,968376736571383967),(4,2089195),(5,13825851550),(6,1053968765165699183),(7,2089050),(8,15704457325),(9,990909026345844826),(10,1058463024179273818),(11,15772319864),(12,15436021862),(13,17046904953),(14,470965917450376662092883498898317918773266),(15,841824919413302198455559725077),(17,1058466871261904986),(18,579414578224627323079304085655),(20,104582487770191247712870428),(21,140201558532279),(22,26307420206),(23,195720318165001),(25,1523833),(26,10201530392),(27,6490685532910391243422909946200068),(28,14228062292),(29,8486470664936549056665),(31,4650225384837908409491159156760106141751803908),(32,1245321),(33,15503171693),(34,210015244607535),(35,186931204816987),(36,38388007003775087203909636),(37,1058441580548145242),(38,1842014031989407748),(39,1058446526135607386),(40,140203437547703),(42,1753208),(43,60154828491331006853126323189903065118),(45,13691617436),(47,129201005863002),(48,819747499547762778),(49,9371986438618602725545),(50,222656339492894),(51,64078676812790233945014276),(52,15704498285),(54,117111008805013),(55,819738703387631673),(56,1769983380348436484),(58,11275305000),(59,1612345296883671049),(60,18180681425696775780424909959150054943059617127571607460831262),(65,96725281468821115693760544),(66,103916332482716),(67,66526158069795),(68,14362280022),(69,255039224581488759049782706180),(70,14362312790),(72,13135522991189589860384),(74,1015928),(75,17046683772),(76,1747438439814627332),(77,2105598),(79,15436054630),(80,14228095060),(81,873787398487720084),(84,10201563160),(85,12215058489),(86,693329840980671586912967008264),(87,12214796342),(89,15704457322),(90,983045),(91,12214829110),(92,15704490090),(95,118211795558553),(97,1015813),(105,11275272232),(107,15638249640),(110,101717040758936),(111,959370086938116260),(112,8670938105673846022313),(114,819744752983539863),(119,1053968765165731951),(120,17047404668),(121,1783467236833591300),(126,1612415118758232134),(128,140203236450487),(129,139650191556671),(130,69825900961833),(131,8523364131642082050198),(132,10201563169),(134,13209012799739687567430),(136,129206911991972),(138,14362312795),(139,139650191523903),(140,17114513532),(141,11438017253677828890665),(142,873801142919995547),(143,121510330466394),(144,995412629328855130),(145,873801142920011931),(146,68723436609561),(148,873801142919979098),(153,36270652577777240387076114),(154,17046683768),(155,1805985234970443780),(163,12483231802),(165,17047404635),(169,66497967581803813602001044),(172,1035946125822541974),(199,15386196902770717016099),(207,102815948292244),(211,213860246470686),(225,129205166891098),(226,58639949758828816805052564),(229,1486246156249423938),(231,14430150809),(244,217708537167902),(245,215509513912350),(246,129206911991992),(247,140203236221087),(248,121510330343514),(250,1049443179064270998),(258,13355929156956256428111),(268,103366643802266),(269,1044936280230928520),(280,127008022913193),(281,129207046168727),(287,12215189561),(297,1441184870067273759),(309,15704498297),(319,1531270608053313561),(324,129206912041109),(341,492788352830468668895249913766291731464222),(350,12987768953989453250585),(380,1441184319506030617),(422,544996034964029478),(438,1769961388371099652),(472,15503892629),(491,1058448729051619482),(496,1486237360290619461),(506,16040943774),(569,15237474523479162675251),(585,59485123284244520890231058257175265284),(637,3449189),(673,25233924121),(706,196821105041487),(746,229253677768739),(771,3449113),(775,3547457),(790,25503285373),(793,3252501),(797,3252503),(808,28253503538),(825,3416411),(830,27985068082),(835,693330445517359368271074369544),(837,3219787),(878,3514721),(893,3416427),(895,3481963),(921,195720317870121),(925,1441184869328953369),(943,6973698017312745242760),(948,572025876112670745),(969,195721459228740),(977,819747501359702073),(1089,66525956866098),(1107,15906726044),(1114,140203705983135),(1116,3481959),(1142,3383679),(1144,69827109437495),(1146,3416405),(1158,3416445),(1161,68727597400120),(1178,3514649),(1179,23622975513),(1180,2916357),(1181,3416421),(1185,1441211807900737568),(1196,544992184458739750),(1203,572025879535648830),(1207,842274297670394025),(1208,66526158405700),(1231,8389599340),(1233,8389492821),(1243,186923084324932),(1254,195721459228708),(1255,1720444883825385527),(1269,195720251088973),(1282,1720571878760570927),(1302,3449191),(1304,1612349146650828841),(1315,186922681647181),(1316,68727597793336),(1318,27985420396),(1372,10330559518033947336712),(1376,1612347497383387183),(1406,129205167038633),(1413,115465624470716807497236583),(1416,13691756731),(1437,873799494055248023),(1438,8389599292),(1443,856739739813442738857416294421),(1446,140203236221103),(1450,186923084324884),(1454,562984042308763680),(1461,1720444883825385534),(1463,25502392349),(1471,11476992165),(1496,572025879535648827),(1505,8120918101),(1520,4686036004053235204121),(1530,118211795779737),(1559,8523364145386782736542),(1560,127006345191593),(1565,878301993499820183),(1588,206720401080441),(1647,103366375317668),(1660,20871880763),(1705,92369178271801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2454614 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x9e00d800904d5 0x1c9c47a81cf008d 0x9c00d800f0b46 0x6c0078027022a) (w 0x67c08f80128037 0x2f40f881528027 0x70c588805b061a 0xcc00d8afd002a)) (q (w 0x712018c069004f 0x136c0f682bf0512 0x11e16e84dd0466 0x2b426980770059) (w 0x1c407986330302 0x14dc29a89130646 0x77400d80491012 0x24d439688b908a6))) (q (q (w 0xb62d2872f0dba 0xc401684b910d5 0x1694393893b1272 0x2144264886a805b) (w 0xcc02380aa80a7 0x12d43fe40478036 0x6c016804705b2 0x122016c03100d2)) (q (w 0x24016403185b2 0x12a016c99f00d2 0x11e16e800707ae 0xa2024c4b91099) (w 0x19f41d0802987c6 0x13409b86b90c9e 0x110c4db8b6f0802 0x170459e823b0092)))) (q (q (q (w 0x243447a803305e6 0x1262d187270ce6 0xc642680311089 0x1c9c49d89390091) (w 0x25bc00584190b46 0xb401982dd000e 0x1fea003c05f0a26 0x2f0c005c01b0062)) (q (w 0x31a4393893b1272 0x77400d805f000e 0x108c0144007805a 0x63c33e86b90c9e) (w 0x7402681370002 0x115c2e080a70802 0x14c0338b6f0642 0xbcc0028b550b8a))) (q (q (w 0x19cc48688f50066 0x24ec49c872d1172 0x17c00d85a30e4e 0x24e428981dd0016) (w 0x1c2d187271276 0x6004826b005a 0x193c5a383870395 0x100402681370d72)) (q (w 0x24343398b550b82 0xc8c190802111ea 0x168c59e89710e4e 0x16221803305e6) (w 0x482000c00104d5 0x8641888023043e 0x1e00a81c31622 0xfd406b81590b21))))) (q (q (q (q (w 0x28c08e8123114e 0x137411984db00da 0x7b2005c09b0066 0x3746a98913062a) (w 0x400580010036 0xc445bf81108017 0x5600a81c31622 0xcc000800b0296)) (q (w 0x402780608017 0x1401f884c803b 0x7452489130476 0x24ec45c88ed1272) (w 0x1694393872d0e4a 0x144c000801b1aa6 0x354c52440058016 0x1403480010036))) (q (q (w 0x1443d18a48800b 0x6c019800900d2 0x4a000c0050002 0xec426c84d70252) (w 0xcc0138014800b 0x626a80008017 0x18b2009c0050065 0x168c393890d0002)) (q (w 0x5625c80968003 0x2e00580010012 0x16145b5816500f1 0x22e44768a05021a) (w 0x1cb4392893b0df6 0x23c42d2834d0e4e 0x3c04b80ef05b2 0x6c054803305e6)))) (q (q (q (w 0x404f800b0172 0x860008014803b 0xaf42f4854b01f9 0x69c33a8083066e) (w 0x46408484bb096e 0x1cbc36e893503ba 0x22e456087310c1e 0x2a416c85a50e5a)) (q (w 0x2dc04f80b90036 0x2c00e802100a2 0x124a011c0010066 0x11cc14788b90996) (w 0x220c3968725051a 0x406184490b5a 0x39461d8b3a804f 0x152c1d788b508fa))) (q (q (w 0x22e40de8a3112b2 0x8c396807501ba 0x2dc013808d0b46 0x7416c802100a2) (w 0x6c0548033013e 0x76000800b0172 0x30c408140138026 0x540094021866e)) (q (w 0xc5401240158002 0x30bc19b847d06f6 0x136426b8b4d0bd2 0x183c25a808d03de) (w 0x1440848c690e62 0x4c16c80150ad2 0x2a4019800b003a 0x20a005c0010036)))))) (q (q (q (q (q (w 0x4e0ee80470206 0x291c04c89430e65 0x1d4043836d04fe 0x69c0f586750026) (w 0x30c0198a0501e2 0x1c9c47a893b05b2 0x1cc4307872d1172 0x42426184c50972)) (q (w 0x2a42a1872511da 0x25c00580a10036 0x135404f40138002 0x25c25c81c30026) (w 0x842009c0330002 0x15c1558671010e 0x3bc50289cf00ca 0x1bec01982f3013e))) (q (q (w 0x131425c872d1172 0x25c261872511da 0x1c9c49d81090122 0x2842a187310c1e) (w 0x6c05482d90016 0x5600080130172 0x842ee8555006d 0xb6404b80c303ba)) (q (w 0x2ae200ec01b0152 0x1d40d38099007a 0x13142618091003a 0xb640618109002a) (w 0x1cc4307872f126a 0x114393893b13d6 0x1c9447680130172 0x28400d80a90a86)))) (q (q (q (w 0x4e00080970016 0xc048801f136d 0x175447a893b0212 0x110c05b80b90e4e) (w 0x16a4398860f001e 0x4c004805100de 0x2a400580a10066 0x254000c01b0002)) (q (w 0x2e00080b48007 0x4e00080bf00a9 0xd40a380ab0ed1 0x15200ac0010006) (w 0x4d4009801501c2 0x345d840138002 0x400181350022 0xec67c811a802b))) (q (q (w 0x6e000800301a6 0x76000814700aa 0xd40c082d516b9 0x5c00980d3003a) (w 0x5409a833f0636 0x4e0008003028e 0xe400b80111345 0x440068966802b)) (q (w 0x1bbc3a48b0a803b 0x1c008800d149a 0xc0098019026a 0xc16e80150002) (w 0x7409a401f8002 0x5a00ec0010006 0x45c00e8007800e 0x12e40008013003e))))) (q (q (q (q (w 0xf8200bc001026a 0x7ac3c985170d16 0x1cfc26184fb0dfe 0x44059862d0e7a) (w 0x40018135001a 0x741a48966803b 0xc09a8011001a 0x41400980070002)) (q (w 0x5c06981350032 0x409a84b90002 0x360008054800f 0x11f403683bf0055) (w 0x1d7c06081c903ea 0x29404280f50436 0x68466f82a1029a 0x10449b89cd005e))) (q (q (w 0x2fc16e80350302 0x1cf430384fb0166 0x442e087410dba 0xc003800900a2) (w 0x18ec34340138002 0x1cec12981e903ca 0x273401a82d505f2 0x11b400980d30036)) (q (w 0x183c39e860709f6 0x1cfc37f82050e86 0x3c00c80b30b82 0x51c18d82a70022) (w 0xc003800900a2 0x4e00080550002 0x1e4c25d839b0265 0x1944146828f1582)))) (q (q (q (w 0x81439e8a2d09f6 0x642e0873f0dfe 0xc000800f015e 0x22c1e484f2802f) (w 0x113c49b84bb0f26 0x2fc01a801708a2 0x1b7439e8a2d09f6 0x1cfc37f82050e82)) (q (w 0x4c05780190b82 0x3c00480b30022 0x4001800b000e 0x2d741a181328017) (w 0xd400b818108a2 0x37c1c28bf5062a 0x6840d184f3072e 0x27340de8ac10f26))) (q (q (w 0x13ec00580d3047e 0x1bfc102873d145a 0x2bc00c85c10e7e 0x2405980110026) (w 0xc0008007001e 0x2c25a80888017 0x2e0008007001e 0x4400589a30071)) (q (w 0x400180070012 0x40e78054800f 0x1c11880628017 0x4c09280ae8027) (w 0x40a3800b006a 0x10c5f040138006 0x1c00980d305aa 0x51c09a800b006a))))))) (q (q (w 0x12009c0010006 0x4c09a80070972 0x40400340058002 0x41a006c00d000a) (w 0xbc07d8b4d0182 0x181c36e81ef126e 0x1cf43a0808909f6 0x6042e084b5028e)) (q (w 0x1c0078035024a 0x2bc00280090022 0x4006800b0156 0x5400384d90006) (w 0x30002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h32 h36 h44 h46 h47 h48 h50 h52 h58 h59 h61 h64 h89 h90 h100 h105 h114 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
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
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u96 := (R u32 Z1587 32)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2454614 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z4026,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1000,(R u6 Z1924 6),Z3323⟩,⟨(R u7 (R u6 Z318 6) 7),(R Z1186 u56 56),Z2253,Z3574⟩,⟨Z562,(R Z1454 u61 61),(R u113 Z2633 113),Z3810⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R u32 Z1613 32) u64 64),(R u120 Z2888 120),Z3930⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4066,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1041,(R u47 (R u7 Z1973 7) 47),Z3380⟩,⟨(R u65 Z405 65),(R (R u90 (R Z1319 u89 89) 90) u122 122),Z2362,Z3616⟩,⟨Z616,(R u32 Z1496 32),(R u113 Z2738 113),Z3841⟩,⟨Z845,(R u50 Z1701 50),Z3052,Z3951⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4113,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u70 Z1089 70),(R u57 Z2067 57),Z3433⟩,⟨Z474,(R (R Z1372 u89 89) u123 123),(R u48 (R u47 Z2389 47) 48),Z3712⟩,⟨(R u70 Z664 70),(R u32 Z1539 32),Z2787,Z3878⟩,⟨Z913,Z1786,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z3977⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4138,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1126 7),Z2156,Z3501⟩,⟨Z516,(R u90 Z1405 90),(R u50 Z2560 50),Z3764⟩,⟨(R u7 Z703 7),Z1575,(R u120 Z2833 120),Z3904⟩,⟨Z954,(R Z1874 u5 5),(R (R (R Z3258 u111 111) u123 123) u125 125),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4031,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1004,(R u70 Z1941 70),Z3333⟩,⟨(R u71 (R u70 Z344 70) 71),(R Z1210 u96 96),(R Z2272 u112 112),Z3589⟩,⟨Z575,Z1468,(R u120 Z2678 120),Z3818⟩,⟨(R u1 Z795 1),(R u1 Z1649 1),(R u120 Z2900 120),Z3936⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4072,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1053 u69 69),(R u71 Z1988 71),Z3386⟩,⟨Z434,Z1333,Z2374,Z3653⟩,⟨Z625,(R u90 Z1513 90),(R Z2750 u125 125),Z3860⟩,⟨Z872,Z1724,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3959⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4120,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1097 70),(R u57 Z2076 57),Z3439⟩,⟨Z490,(R u32 Z1380 32),(R u47 Z2394 47),Z3718⟩,⟨(R u70 Z673 70),(R u32 Z1544 32),(R Z2804 u114 114),Z3882⟩,⟨Z926,(R u36 Z1800 36),(R (R (R Z3184 u46 46) u58 58) u64 64),Z3981⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4156,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1144 71),(R (R Z2167 u105 105) u122 122),Z3512⟩,⟨Z526,(R u90 Z1415 90),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3780⟩,⟨(R u71 Z717 71),(R Z1581 u96 96),(R u120 Z2837 120),Z3910⟩,⟨(R Z974 u52 52),Z1883,(R (R (R Z3263 u111 111) u123 123) u125 125),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4038,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1025 u5 5),(R u70 Z1949 70),Z3341⟩,⟨(R u1 Z373 1),(R u57 Z1234 57),(R (R Z2301 u46 46) u61 61),Z3596⟩,⟨Z580,(R (R Z1479 u89 89) u125 125),(R (R Z2697 u100 100) u114 114),Z3824⟩,⟨(R u1 Z809 1),(R u65 Z1679 65),(R u120 Z2906 120),Z3941⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4079,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1069 6),(R u71 Z2000 71),Z3413⟩,⟨(R u90 Z450 90),(R Z1346 u59 59),(R Z2379 u112 112),Z3660⟩,⟨(R Z631 u69 69),(R u90 Z1525 90),(R u50 Z2760 50),Z3864⟩,⟨(R Z894 u114 114),(R u36 Z1748 36),Z3096,Z3967⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4126,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1103 70),(R u57 Z2083 57),Z3454⟩,⟨Z500,Z1384,(R u48 (R u47 Z2444 47) 48),Z3735⟩,⟨(R u70 Z679 70),Z1549,Z2819,Z3886⟩,⟨Z935,(R (R (R u36 Z1820 36) u44 44) u52 52),(R (R Z3205 u122 122) u125 125),Z3987⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4161,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1152 71),(R u47 Z2188 47),Z3524⟩,⟨Z538,(R Z1426 u96 96),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3787⟩,⟨(R u71 Z729 71),(R Z1585 u96 96),(R u120 Z2841 120),Z3918⟩,⟨Z978,Z1895,(R u120 Z3301 120),Z4013⟩⟩⟩,⟨⟨⟨⟨Z35,Z4045,Z35,Z35⟩,Z1034,Z1958,Z3373⟩,⟨(R u1 Z383 1),(R u90 Z1309 90),(R (R Z2327 u105 105) u125 125),Z3611⟩,⟨(R Z602 u5 5),(R u32 Z1484 32),(R (R Z2722 u49 49) u61 61),Z3835⟩,⟨(R u113 (R u65 Z828 65) 113),(R u36 Z1695 36),(R u120 Z2910 120),Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4085,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1076 6),(R u48 (R u36 Z2016 36) 48),Z3424⟩,⟨(R u90 Z459 90),Z1356,(R u48 (R u47 Z2385 47) 48),Z3670⟩,⟨(R u6 Z644 6),(R u32 Z1535 32),(R Z2777 u56 56),Z3874⟩,⟨Z903,(R u36 Z1754 36),(R (R Z3100 u122 122) u123 123),Z3973⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4131,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1116 7),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3488⟩,⟨Z507,(R u32 Z1394 32),(R u121 (R u113 Z2529 113) 121),Z3759⟩,⟨(R u7 Z694 7),Z1560,Z2824,Z3900⟩,⟨Z947,Z1852,Z3211,Z3995⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1158,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3547⟩,⟨(R Z551 u44 44),Z1449,(R u113 Z2623 113),Z3801⟩,⟨(R u48 (R u32 Z749 32) 48),(R (R u32 Z1609 32) u64 64),Z2849,Z3922⟩,⟨Z990,(R u6 Z1912 6),Z3319,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4027,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1001,(R u70 Z1935 70),Z3327⟩,⟨(R u7 (R u6 Z319 6) 7),(R u120 Z1193 120),Z2259,Z3575⟩,⟨Z563,Z1456,(R u113 Z2636 113),Z3811⟩,⟨(R (R Z789 u96 96) u112 112),Z1640,(R u120 Z2890 120),Z3933⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4067,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1045,(R u47 (R u7 Z1976 7) 47),Z3382⟩,⟨(R (R Z417 u89 89) u105 105),(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2363,Z3618⟩,⟨Z618,(R u32 Z1497 32),(R u113 Z2739 113),Z3854⟩,⟨(R u50 Z849 50),(R u50 (R u36 Z1705 36) 50),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3952⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4114,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u70 Z1091 70),(R u57 Z2070 57),Z3434⟩,⟨Z477,(R Z1373 u123 123),(R u48 (R u47 Z2390 47) 48),Z3713⟩,⟨(R u70 Z667 70),(R u32 Z1540 32),Z2788,Z3879⟩,⟨Z916,Z1789,(R (R (R Z3180 u58 58) u61 61) u64 64),Z3978⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4139,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1127 7),Z2158,Z3505⟩,⟨Z519,Z1409,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3775⟩,⟨(R u47 (R u7 Z704 7) 47),Z1576,(R u120 Z2834 120),Z3905⟩,⟨Z957,(R Z1875 u5 5),(R (R Z3259 u123 123) u125 125),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4033,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1013,(R u70 Z1944 70),Z3335⟩,⟨(R u71 (R u70 Z345 70) 71),(R u57 Z1229 57),(R (R Z2274 u100 100) u112 112),Z3591⟩,⟨Z577,(R (R Z1476 u89 89) u125 125),(R u120 Z2680 120),Z3820⟩,⟨(R u1 Z798 1),(R u1 Z1653 1),(R u120 Z2902 120),Z3937⟩⟩,⟨⟨⟨Z88,Z4074,Z88,Z88⟩,Z1057,(R u71 Z1991 71),Z3388⟩,⟨(R Z442 u26 26),Z1336,(R Z2376 u112 112),Z3654⟩,⟨(R Z627 u69 69),(R u90 Z1514 90),Z2753,Z3861⟩,⟨(R u90 Z873 90),(R (R Z1742 u100 100) u114 114),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z3960⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4121,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1099 70),(R u57 Z2078 57),Z3441⟩,⟨Z493,(R u32 Z1381 32),(R u47 Z2395 47),Z3719⟩,⟨(R u70 Z674 70),Z1545,Z2806,Z3883⟩,⟨Z928,(R u36 Z1803 36),Z3198,Z3982⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4157,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1146 71),(R (R Z2168 u105 105) u122 122),Z3517⟩,⟨Z527,(R u90 Z1416 90),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3783⟩,⟨(R u71 Z720 71),(R Z1582 u96 96),(R u120 Z2838 120),Z3911⟩,⟨(R Z975 u52 52),Z1886,Z3291,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4039,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1027 u5 5),(R u70 Z1950 70),Z3351⟩,⟨(R u1 Z376 1),(R u57 Z1235 57),Z2311,Z3598⟩,⟨Z583,(R (R Z1480 u89 89) u125 125),Z2700,Z3825⟩,⟨(R Z814 u49 49),(R u113 (R u65 Z1682 65) 113),(R u120 Z2907 120),Z3942⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4080,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1071 6),(R u71 Z2003 71),Z3415⟩,⟨(R u90 Z453 90),(R Z1347 u59 59),(R Z2381 u112 112),Z3661⟩,⟨Z633,(R u90 Z1526 90),Z2761,Z3866⟩,⟨Z898,(R u36 Z1749 36),Z3097,Z3968⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4127,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1105,Z2117,Z3479⟩,⟨Z503,Z1385,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3752⟩,⟨Z682,Z1550,Z2820,Z3896⟩,⟨Z939,(R (R (R u36 Z1823 36) u44 44) u52 52),(R (R Z3206 u122 122) u125 125),Z3988⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4165,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1153 71),(R (R Z2194 u44 44) u59 59),Z3531⟩,⟨Z548,Z1428,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3789⟩,⟨Z739,(R u32 Z1595 32),Z2843,Z3919⟩,⟨Z980,(R Z1900 u69 69),(R (R Z3313 u96 96) u112 112),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4046,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1035,(R u7 Z1965 7),Z3375⟩,⟨(R u1 Z385 1),(R u90 Z1312 90),(R (R (R Z2328 u105 105) u111 111) u125 125),Z3613⟩,⟨Z607,(R u32 Z1485 32),(R (R Z2725 u49 49) u61 61),Z3837⟩,⟨(R u65 Z830 65),(R u50 (R u36 Z1696 36) 50),(R u120 Z2911 120),Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4087,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1077 6),(R u48 (R u36 Z2022 36) 48),Z3425⟩,⟨(R u90 Z463 90),Z1365,(R u48 (R u47 Z2386 47) 48),Z3707⟩,⟨(R u6 Z647 6),(R u32 Z1536 32),(R u120 Z2781 120),Z3875⟩,⟨Z905,Z1760,(R (R Z3101 u122 122) u123 123),Z3974⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4134,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1118 7),(R (R Z2141 u44 44) u58 58),Z3489⟩,⟨Z510,Z1395,(R u121 (R u113 Z2531 113) 121),Z3760⟩,⟨(R u47 (R u7 Z695 7) 47),Z1571,(R Z2829 u56 56),Z3901⟩,⟨Z950,Z1860,(R u47 Z3231 47),Z3996⟩⟩,⟨⟨Z315,Z1163,(R (R Z2220 u105 105) u123 123),Z3550⟩,⟨(R Z552 u44 44),(R Z1450 u61 61),Z2627,Z3803⟩,⟨(R u32 Z751 32),(R (R u32 Z1610 32) u64 64),Z2850,Z3927⟩,⟨Z992,(R u6 Z1915 6),Z3320,Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4029,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1002,(R u70 Z1938 70),Z3328⟩,⟨(R u71 (R u70 Z342 70) 71),(R u120 Z1196 120),Z2265,Z3577⟩,⟨Z569,Z1457,Z2639,Z3816⟩,⟨(R (R Z790 u96 96) u112 112),(R u1 Z1644 1),(R u120 Z2894 120),Z3934⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4068,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1048,(R u7 Z1977 7),Z3384⟩,⟨Z421,(R (R u90 Z1321 90) u122 122),Z2365,Z3619⟩,⟨Z619,(R Z1506 u26 26),Z2742,Z3858⟩,⟨(R u50 Z858 50),(R u50 (R u36 Z1707 36) 50),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3957⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4117,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1093 70),(R u57 Z2072 57),Z3436⟩,⟨Z480,(R (R Z1374 u89 89) u123 123),(R u48 (R u47 Z2392 47) 48),Z3715⟩,⟨(R u70 Z668 70),(R u32 Z1541 32),(R u120 Z2793 120),Z3880⟩,⟨Z919,(R Z1794 u100 100),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z3979⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4153,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1129 7),(R (R Z2164 u105 105) u122 122),Z3509⟩,⟨Z521,Z1410,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3776⟩,⟨(R u47 (R u7 Z706 7) 47),Z1578,(R u120 Z2835 120),Z3906⟩,⟨Z963,Z1880,(R (R (R Z3260 u111 111) u123 123) u125 125),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4034,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1019,(R u70 Z1946 70),Z3337⟩,⟨Z368,(R u57 Z1231 57),(R (R Z2275 u100 100) u112 112),Z3593⟩,⟨Z578,(R (R Z1477 u89 89) u125 125),Z2682,Z3821⟩,⟨(R u1 Z804 1),(R u65 Z1673 65),(R u120 Z2903 120),Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4075,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1060 6),(R u71 Z1994 71),Z3390⟩,⟨(R Z446 u26 26),(R Z1344 u59 59),(R Z2377 u112 112),Z3656⟩,⟨(R Z628 u69 69),Z1516,(R u50 Z2758 50),Z3862⟩,⟨(R u90 Z876 90),(R (R Z1743 u100 100) u114 114),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3961⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4122,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1100 70),(R u57 Z2080 57),Z3443⟩,⟨Z495,(R u32 Z1382 32),(R u47 Z2398 47),Z3721⟩,⟨(R u70 Z676 70),Z1546,Z2817,Z3884⟩,⟨Z929,(R u36 Z1806 36),Z3200,Z3985⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4159,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1148 71),Z2170,Z3519⟩,⟨Z532,(R u90 Z1417 90),Z2594,Z3784⟩,⟨(R u71 Z723 71),(R Z1583 u96 96),(R u120 Z2839 120),Z3912⟩,⟨(R Z976 u52 52),Z1889,(R u120 Z3292 120),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4042,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1028 u5 5),(R u70 Z1951 70),Z3353⟩,⟨(R u1 Z377 1),(R Z1237 u26 26),(R (R (R Z2323 u105 105) u111 111) u125 125),Z3602⟩,⟨Z590,Z1481,Z2704,Z3830⟩,⟨(R u65 Z821 65),(R u113 (R u65 Z1685 65) 113),(R u120 Z2908 120),Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4081,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1073 6),(R Z2005 u111 111),Z3417⟩,⟨Z454,(R Z1348 u59 59),(R u48 (R u47 Z2383 47) 48),Z3663⟩,⟨(R u6 Z638 6),(R Z1531 u96 96),(R u50 Z2770 50),Z3868⟩,⟨Z900,(R u36 Z1751 36),Z3098,Z3969⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4129,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1110,Z2126,Z3481⟩,⟨Z504,(R u32 Z1392 32),(R u121 (R u113 Z2525 113) 121),Z3754⟩,⟨Z686,Z1552,Z2821,Z3897⟩,⟨Z942,(R (R (R u36 Z1824 36) u44 44) u52 52),(R (R Z3207 u122 122) u125 125),Z3993⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4166,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1155 71),Z2205,Z3545⟩,⟨(R Z549 u44 44),Z1439,(R (R Z2620 u49 49) u59 59),Z3791⟩,⟨(R u32 Z745 32),(R u32 Z1601 32),Z2846,Z3920⟩,⟨Z986,(R Z1901 u69 69),Z3317,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4047,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1037,(R u47 (R u7 Z1967 7) 47),Z3376⟩,⟨(R u65 Z396 65),(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2360,Z3614⟩,⟨Z612,Z1490,(R (R Z2726 u49 49) u61 61),Z3839⟩,⟨(R u113 (R u65 Z834 65) 113),Z1698,(R u57 Z2928 57),Z3949⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4088,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1079,(R u120 Z2040 120),Z3427⟩,⟨(R u90 Z466 90),(R (R Z1370 u89 89) u123 123),(R u48 (R u47 Z2387 47) 48),Z3708⟩,⟨(R u6 Z650 6),(R u32 Z1537 32),(R u120 Z2782 120),Z3876⟩,⟨Z907,Z1763,(R (R Z3102 u122 122) u123 123),Z3975⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4135,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1120 7),(R (R Z2142 u46 46) u58 58),Z3491⟩,⟨Z512,(R u90 Z1403 90),(R u121 (R u113 Z2532 113) 121),Z3762⟩,⟨(R u7 Z697 7),Z1572,(R Z2830 u56 56),Z3902⟩,⟨Z951,Z1866,(R (R (R Z3233 u59 59) u61 61) u64 64),Z3997⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u32 Z1168 32),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3559⟩,⟨(R Z553 u44 44),(R Z1451 u61 61),Z2630,Z3805⟩,⟨(R u48 Z752 48),(R (R u32 Z1611 32) u64 64),Z2858,Z3928⟩,⟨Z995,(R u6 Z1918 6),Z3321,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4030,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1003,(R u70 Z1940 70),Z3331⟩,⟨(R u71 (R u70 Z343 70) 71),(R u120 Z1202 120),(R (R Z2271 u100 100) u112 112),Z3579⟩,⟨Z574,Z1462,(R Z2645 u123 123),Z3817⟩,⟨Z792,(R u1 Z1647 1),(R u120 Z2896 120),Z3935⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4071,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1051 u69 69),(R u47 (R u7 Z1978 7) 47),Z3385⟩,⟨Z425,Z1322,Z2372,Z3620⟩,⟨Z622,(R u90 Z1512 90),(R u113 Z2745 113),Z3859⟩,⟨(R Z866 u26 26),(R u50 Z1710 50),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3958⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4118,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1095 70),(R u57 Z2074 57),Z3437⟩,⟨Z484,Z1375,(R u47 Z2393 47),Z3716⟩,⟨(R u70 Z670 70),(R u32 Z1543 32),(R u120 Z2794 120),Z3881⟩,⟨Z925,(R Z1795 u100 100),(R (R (R Z3183 u46 46) u58 58) u61 61),Z3980⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4155,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1130 7),(R (R Z2166 u105 105) u122 122),Z3510⟩,⟨Z522,Z1411,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3778⟩,⟨(R u71 Z714 71),Z1579,(R u120 Z2836 120),Z3909⟩,⟨(R Z973 u52 52),Z1881,(R (R Z3261 u111 111) u125 125),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4037,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1022,(R u70 Z1947 70),Z3339⟩,⟨(R u1 Z370 1),(R u57 Z1232 57),Z2276,Z3595⟩,⟨Z579,(R Z1478 u125 125),(R u120 Z2691 120),Z3823⟩,⟨(R u1 Z806 1),(R u113 (R u65 Z1676 65) 113),(R u120 Z2905 120),Z3940⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4076,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1063 6),(R u71 Z1997 71),Z3412⟩,⟨Z448,(R Z1345 u59 59),(R Z2378 u112 112),Z3658⟩,⟨(R Z630 u69 69),Z1517,(R u50 Z2759 50),Z3863⟩,⟨(R u90 Z882 90),Z1746,Z3095,Z3962⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4123,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1102 70),(R u57 Z2081 57),Z3446⟩,⟨Z496,Z1383,(R u47 Z2408 47),Z3724⟩,⟨(R u70 Z677 70),Z1547,Z2818,Z3885⟩,⟨Z933,(R u36 Z1812 36),Z3204,Z3986⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4160,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1150 71),(R u47 Z2183 47),Z3521⟩,⟨Z533,Z1421,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3786⟩,⟨(R u71 Z726 71),(R Z1584 u96 96),(R u120 Z2840 120),Z3917⟩,⟨(R Z977 u52 52),Z1892,(R u120 Z3295 120),Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4043,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1032,Z1952,Z3372⟩,⟨(R u1 Z379 1),(R u90 Z1307 90),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3610⟩,⟨(R Z601 u5 5),(R u32 Z1483 32),(R (R Z2721 u49 49) u61 61),Z3833⟩,⟨(R u65 Z824 65),Z1693,(R u120 Z2909 120),Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4084,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1074 6),Z2011,Z3422⟩,⟨(R u90 Z457 90),Z1354,(R u48 (R u47 Z2384 47) 48),Z3665⟩,⟨(R u6 Z641 6),Z1534,(R u50 Z2771 50),Z3873⟩,⟨Z902,(R u36 Z1752 36),(R (R Z3099 u122 122) u123 123),Z3970⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4130,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1113 7),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3486⟩,⟨Z506,(R u32 Z1393 32),(R u121 (R u113 Z2528 113) 121),Z3756⟩,⟨(R u7 Z691 7),Z1553,Z2823,Z3898⟩,⟨Z945,(R (R (R u36 Z1825 36) u44 44) u52 52),(R (R Z3209 u122 122) u125 125),Z3994⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4167,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1156 71),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3546⟩,⟨(R Z550 u44 44),Z1442,(R u113 Z2621 113),Z3792⟩,⟨(R u48 Z746 48),(R u32 Z1608 32),Z2847,Z3921⟩,⟨Z988,Z1905,Z3318,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4063,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1039,(R u7 Z1971 7),Z3378⟩,⟨(R u65 Z399 65),(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2361,Z3615⟩,⟨Z613,Z1491,(R u113 Z2733 113),Z3840⟩,⟨(R u113 (R u65 Z837 65) 113),(R u50 Z1699 50),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z3950⟩⟩,⟨⟨⟨Z162,Z4089,Z162,Z162⟩,(R u70 Z1086 70),(R (R Z2059 u100 100) u112 112),Z3432⟩,⟨Z469,(R (R Z1371 u89 89) u123 123),(R u48 (R u47 Z2388 47) 48),Z3710⟩,⟨(R Z656 u46 46),(R u32 Z1538 32),(R u120 Z2783 120),Z3877⟩,⟨Z911,Z1783,Z3158,Z3976⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4137,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1122 7),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3495⟩,⟨Z513,(R u90 Z1404 90),(R (R u113 Z2537 113) u114 114),Z3763⟩,⟨(R u47 (R u7 Z701 7) 47),Z1573,(R Z2831 u56 56),Z3903⟩,⟨Z952,Z1869,Z3246,Z3998⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u32 Z1174 32),Z2252,Z3572⟩,⟨Z557,(R Z1452 u61 61),(R u113 Z2632 113),Z3806⟩,⟨(R u48 (R u32 Z755 32) 48),(R (R u32 Z1612 32) u64 64),(R u120 Z2886 120),Z3929⟩,⟨Z998,(R u6 Z1921 6),Z3322,Z4023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
