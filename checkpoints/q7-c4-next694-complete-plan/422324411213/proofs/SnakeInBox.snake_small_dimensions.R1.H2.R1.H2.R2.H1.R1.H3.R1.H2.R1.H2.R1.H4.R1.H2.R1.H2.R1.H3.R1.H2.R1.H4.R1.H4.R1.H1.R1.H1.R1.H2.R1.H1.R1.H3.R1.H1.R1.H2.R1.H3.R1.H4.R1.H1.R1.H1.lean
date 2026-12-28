import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s2475392 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3539321) (lf 155655) (lf 155655)) (lf 97318121808009) (lf 120410282221763) (lf 69826572574767)) (node (node (lf 139273) (lf 16912449543) (lf 139273) (lf 139273)) (lf 11879702695) (lf 1744981) (lf 2072701)) (node (node (lf 87971199090824) (lf 15435874358) (lf 87971199090824) (lf 87971199090824)) (lf 31339772715033) (lf 1135028616763703452) (lf 3293455)) (node (lf 1335331) (lf 17248526513) (lf 136905372803241) (lf 3162439))) (node (node (node (lf 172037) (lf 1089543) (lf 172037) (lf 172037)) (lf 10994736881380318609451) (lf 6241755205) (lf 132507192058031)) (node (node (lf 5570256915) (lf 14630920282) (lf 5570256915) (lf 5570256915)) (lf 16174686383) (lf 14966907031) (lf 210015244632126)) (node (node (lf 120409073868947) (lf 128657088397396) (lf 120409073868947) (lf 120409073868947)) (lf 11584834534455803985946) (lf 17114587343) (lf 3359011)) (node (lf 8338730055520019054755) (lf 5570650179) (lf 131407411962059) (lf 3178841))) (node (node (node (lf 1122313) (lf 15704342533) (lf 1122313) (lf 1122313)) (lf 3020251173) (lf 5436465223) (lf 1657386792662171728)) (node (node (lf 86321931657363) (lf 116558433779736) (lf 86321931657363) (lf 86321931657363)) (lf 12550840499) (lf 12765561280206010400794) (lf 141304224751857)) (node (node (lf 14832345243) (lf 131957099724906) (lf 14832345243) (lf 14832345243)) (lf 68723570860077) (lf 6913024067) (lf 3260715)) (node (lf 810740302977712260) (lf 14295867589) (lf 7315742765) (lf 3359079))) (node (node (node (lf 253969) (lf 12080021511) (lf 253969) (lf 253969)) (lf 12684992677) (lf 16040714439) (lf 9445818464107209818288)) (node (node (lf 10256524826167014998022) (lf 136350717116456) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 103915996881045) (lf 51133398294605) (lf 3482023)) (node (lf 6375596055) (lf 12685058205) (lf 1612349146651181126) (lf 3211577)) (node (lf 127005338427555) (lf 15638077637) (lf 139104396091597) (lf 3441009)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044931881915957412) (lf 129206509461699) (lf 69826438324303)) (node (node (lf 1187977) (lf 10200743953) (lf 1187977) (lf 1187977)) (lf 16040452263) (lf 51132995624981) (lf 208915598639164)) (node (node (lf 50031738724379) (lf 16912449590) (lf 50031738724379) (lf 50031738724379)) (lf 66524279119913) (lf 6376087631) (lf 3227925)) (node (lf 2886000675) (lf 17181409456) (lf 1925227) (lf 3162443))) (node (node (node (lf 1220741) (lf 11275378728) (lf 1220741) (lf 1220741)) (lf 129204227498147) (lf 13758980293) (lf 131407411994831)) (node (node (lf 10403111059) (lf 16107044881) (lf 10403111059) (lf 10403111059)) (lf 16174686377) (lf 14899789974) (lf 141304358887647)) (node (node (lf 1286173) (lf 139652204838996) (lf 1286173) (lf 1286173)) (lf 103916399648923) (lf 6376104017) (lf 3195173)) (node (lf 3557072931) (lf 15235326147) (lf 1071986469458690250) (lf 3440987))) (node (node (node (lf 237585) (lf 16643981317) (lf 237585) (lf 237585)) (lf 4094042157) (lf 6375989323) (lf 1657386792527724592)) (node (node (lf 117108525670547) (lf 131951596797976) (lf 117108525670547) (lf 117108525670547)) (lf 12550824083) (lf 121510733373595) (lf 1157564759124410608)) (node (node (lf 12684861589) (lf 136355548954736) (lf 12684861589) (lf 12684861589)) (lf 11658617006051033448476) (lf 15504007363) (lf 3244337)) (node (lf 56627600613411) (lf 1630403) (lf 7584194637) (lf 3539303))) (node (node (node (lf 647199) (lf 14227767303) (lf 647199) (lf 647199)) (lf 1433647) (lf 7583965261) (lf 811059)) (node (node (lf 10671546515) (lf 102266661453876) (lf 10671546515) (lf 10671546515)) (lf 846776247694688404) (lf 8389369933) (lf 3211529)) (node (lf 14966595743) (lf 139100905971885) (lf 1071984270166999238) (lf 3178813)) (node (lf 1384489) (lf 1044949476048404616) (lf 1080994218401956012) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1204359) (lf 1204359)) (lf 1044931881915941000) (lf 1053955576194228418) (lf 110620845065368920025317422)) (node (node (lf 1204243) (lf 12080021521) (lf 1204243) (lf 1204243)) (lf 62125695672361) (lf 12544200348022960848916) (lf 140754468831452)) (node (node (lf 10404368998033204142098) (lf 126456320278586) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1531963) (lf 8523603999) (lf 3162395)) (node (lf 11208532131) (lf 140750106263712) (lf 13355938164705535475754) (lf 3342667))) (node (node (node (lf 73735) (lf 1089590) (lf 73735) (lf 73735)) (lf 129205167055019) (lf 14832771277) (lf 140203773452495)) (node (node (lf 1220629) (lf 16912449553) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 991257) (lf 140754603065566)) (node (node (lf 4093911069) (lf 136354072559706) (lf 4093911069) (lf 4093911069)) (lf 103366643826842) (lf 761937) (lf 3309863)) (node (lf 3557138469) (lf 1613893) (lf 1062978719843958954) (lf 3408225))) (node (node (node (lf 368669) (lf 17046683653) (lf 368669) (lf 368669)) (lf 7315365933) (lf 7449862223) (lf 141303419363537)) (node (node (lf 117110136316053) (lf 98967321215016) (lf 117110136316053) (lf 117110136316053)) (lf 33538661834789) (lf 999920078253801626) (lf 3219847)) (node (node (lf 1302559) (lf 139654620758136) (lf 1302559) (lf 1302559)) (lf 12685107357) (lf 1053968771877191842) (lf 3424565)) (node (lf 56628540137507) (lf 1892551) (lf 8389501005) (lf 3457387))) (node (node (node (lf 1695889) (lf 15435874311) (lf 1695889) (lf 1695889)) (lf 7449485359) (lf 16174948557) (lf 1851570)) (node (node (lf 3825410069) (lf 128654940913716) (lf 3825410069) (lf 3825410069)) (lf 34638307680295) (lf 139103053766869) (lf 3244301)) (node (lf 999887088878043286) (lf 34638576148511) (lf 1071983720075411622) (lf 3277119)) (node (lf 10920724719606218145828) (lf 1663051) (lf 62129856929895) (lf 3539315)))) (node (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (lf 58827831894059) (lf 5167996997) (lf 132507192090831)) (node (node (lf 5570207763) (lf 12482723857) (lf 5570207763) (lf 5570207763)) (lf 97318524526761) (lf 14765695124) (lf 139104060407996)) (node (node (lf 120409073885339) (lf 138550948364346) (lf 120409073885339) (lf 120409073885339)) (lf 34638576115755) (lf 17114587355) (lf 3375389)) (node (lf 11476983971) (lf 5570601027) (lf 131407546245347) (lf 3162451))) (node (node (node (lf 1122439) (lf 14630469637) (lf 1122439) (lf 1122439)) (lf 1053944578930204834) (lf 15906611405) (lf 8855513644349823500462)) (node (node (lf 29139004497941) (lf 92369177608216) (lf 29139004497941) (lf 29139004497941)) (lf 3691405347) (lf 51133398278171) (lf 17249067261)) (node (node (lf 85837127663781805736280084) (lf 131956831289446) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1548349) (lf 876643) (lf 3522857)) (node (lf 99517413499043) (lf 11953868503918561476612) (lf 68727060930667) (lf 3391845))) (node (node (node (lf 1417373) (lf 10200743943) (lf 1417373) (lf 1417373)) (lf 15906218155) (lf 13893198023) (lf 141303419314353)) (node (node (lf 7822230220957683957892) (lf 119858042454056) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464596172608782356) (lf 6241869909) (lf 3326211)) (node (lf 2080595991) (lf 139100906021045) (lf 195719646969892) (lf 3408183)) (node (lf 88859811120685952352403462) (lf 15637995717) (lf 132507057873101) (lf 3285391))) (node (node (node (lf 1433759) (lf 16107044871) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 5704933395) (lf 17181909224)) (node (node (lf 88520954912905) (lf 139650057355316) (lf 88520954912905) (lf 88520954912905)) (lf 11437260579116744491030) (lf 139103053717709) (lf 3162383)) (node (lf 10805829789) (lf 69823216672815) (lf 16712016103) (lf 3178821)) (node (lf 10920724719606218129416) (lf 58829979607107) (lf 69826572574823) (lf 3424633))))) (node (node (node (node (node (lf 548871) (lf 3187075) (lf 548871) (lf 548871)) (lf 128104984289445) (lf 129206375243971) (lf 69826438324327)) (node (node (lf 270353) (lf 16912539772) (lf 270353) (lf 270353)) (lf 16040468655) (lf 5704933445) (lf 68726792364093)) (node (node (lf 1269787) (lf 15704342582) (lf 1269787) (lf 1269787)) (lf 66524279136297) (lf 1135028616763637916) (lf 3326223)) (node (lf 2617548835) (lf 17248526497) (lf 16175145129) (lf 3211591))) (node (node (node (lf 303109) (lf 1089553) (lf 303109) (lf 303109)) (lf 102816082665643) (lf 7315497029) (lf 140203907735759)) (node (node (lf 82814444134824463330082835) (lf 15435874321) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686313) (lf 1818822) (lf 210015244501054)) (node (node (lf 837756402579759250) (lf 131955623329876) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584825526706189451290) (lf 17114587295) (lf 3391779)) (node (lf 1351717) (lf 6644392003) (lf 131407411962027) (lf 3277145))) (node (node (node (lf 9739988966106397196292) (lf 15704563818) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4094009387) (lf 6376005711) (lf 1657386792662171696)) (node (node (lf 99516071190675) (lf 119856968712216) (lf 99516071190675) (lf 99516071190675)) (lf 12148170915) (lf 12765570287405265141786) (lf 17249050873)) (node (node (lf 10805813397) (lf 136355146301546) (lf 10805813397) (lf 10805813397)) (lf 68723570860061) (lf 6913024035) (lf 3309867)) (node (lf 810742502000967812) (lf 954875284410613892) (lf 68726792478797) (lf 3408231))) (node (node (node (lf 385041) (lf 12080701492) (lf 385041) (lf 385041)) (lf 15906218149) (lf 16040845519) (lf 9445818464106941382832)) (node (node (lf 87421443301523) (lf 138549740404776) (lf 87421443301523) (lf 87421443301523)) (lf 103366241173668) (lf 68725718605909) (lf 3547567)) (node (lf 6375858207) (lf 16980091061) (lf 1612349146651181094) (lf 3359035)) (node (lf 783718705347707014) (lf 15637979273) (lf 139104396091565) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 129207314800843) (lf 69826438324271)) (node (node (lf 1319057) (lf 10201735192) (lf 1319057) (lf 1319057)) (lf 1071953480082866342) (lf 46734814781461) (lf 1711436585126035516)) (node (node (lf 50031738740763) (lf 17046683702) (lf 50031738740763) (lf 50031738740763)) (lf 66524279119897) (lf 8523604059) (lf 3277077)) (node (lf 3422871587) (lf 17181409440) (lf 59930565173291) (lf 3195211))) (node (node (node (lf 1351813) (lf 12080021509) (lf 1351813) (lf 1351813)) (lf 129205167038635) (lf 14832738507) (lf 131407411994799)) (node (node (lf 12013723795) (lf 16107315312) (lf 12013723795) (lf 12013723795)) (lf 8855234388183685070992) (lf 14899789974) (lf 140754603065566)) (node (node (lf 1946378261) (lf 126458467762266) (lf 1946378261) (lf 1946378261)) (lf 103916399583387) (lf 778321) (lf 3227941)) (node (lf 29140078370853) (lf 13624729795) (lf 1071986469458690218) (lf 3490139))) (node (node (node (lf 368657) (lf 16644087928) (lf 368657) (lf 368657)) (lf 7315267629) (lf 7449731147) (lf 141303419363565)) (node (node (lf 117110136283283) (lf 136349643374616) (lf 117110136283283) (lf 117110136283283)) (lf 837768498751226002) (lf 122610245001371) (lf 3162371)) (node (node (lf 14832345237) (lf 138554572243056) (lf 14832345237) (lf 14832345237)) (lf 11658900734477227884572) (lf 15504007331) (lf 3309873)) (node (lf 30239724216359) (lf 15503777987) (lf 7584194605) (lf 3359083))) (node (node (node (lf 9961593105864873607174) (lf 14228185172) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719403) (lf 12396716465226540220432) (lf 679987)) (node (node (lf 711652314142883974) (lf 116560312827956) (lf 711652314142883974) (lf 711652314142883974)) (lf 103366241058964) (lf 8389369885) (lf 3227913)) (node (lf 10671579287) (lf 139100905971869) (lf 1071984270166999206) (lf 3244349)) (node (lf 26940786663461) (lf 127556637982856) (lf 9298240007368015970476) (lf 3424627)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 1053962173398221003) (lf 110621361578709332567638062)) (node (node (lf 1543675923) (lf 12080783412) (lf 1543675923) (lf 1543675923)) (lf 11215841098488869093392) (lf 121510330671253) (lf 140754468831420)) (node (node (lf 102815008792731) (lf 128655343566906) (lf 102815008792731) (lf 102815008792731)) (lf 34638710399019) (lf 69825364451407) (lf 3195163)) (node (lf 11476967587) (lf 1597507) (lf 13355938164705535279146) (lf 3178833))) (node (node (node (lf 188423) (lf 12482723845) (lf 188423) (lf 188423)) (lf 129205167022243) (lf 15906513101) (lf 140203773452463)) (node (node (lf 29138736029715) (lf 16912621692) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 189124053729304) (lf 17114710238)) (node (node (lf 4093878293) (lf 138553095848026) (lf 4093878293) (lf 4093878293)) (lf 103366643761306) (lf 1585318752055590944) (lf 3408169)) (node (lf 88253503491431971867082756) (lf 5167947843) (lf 1071985919098699946) (lf 3490145))) (node (node (node (lf 630813) (lf 17046741118) (lf 630813) (lf 630813)) (lf 11879686315) (lf 14027448523) (lf 141303419347177)) (node (node (lf 117110136348821) (lf 11274731560) (lf 117110136348821) (lf 117110136348821)) (lf 33538661834773) (lf 120960977551514) (lf 3227907)) (node (node (lf 2214846487) (lf 139654889193596) (lf 2214846487) (lf 2214846487)) (lf 16980091067) (lf 7315677221) (lf 3473717)) (node (lf 56628540203047) (lf 13893165251) (lf 8389500973) (lf 3342701))) (node (node (node (lf 1302663) (lf 15436144742) (lf 1302663) (lf 1302663)) (lf 3154468903) (lf 1080978823360118928) (lf 2039929)) (node (node (lf 88520954929301) (lf 131953475846196) (lf 88520954929301) (lf 88520954929301)) (lf 11437260579666835947558) (lf 121510733455517) (lf 3260685)) (node (lf 1318945) (lf 69823216705591) (lf 136905372803303) (lf 3309887)) (node (lf 10920688686960707141640) (lf 58829040083011) (lf 69826572574827) (lf 3252619)))) (node (node (node (node (lf 1597603) (lf 3473791) (lf 1597603) (lf 1597603)) (lf 58827831861283) (lf 6241755211) (lf 132507192090799)) (node (node (lf 1812127763) (lf 14227767313) (lf 1812127763) (lf 1812127763)) (lf 11879702701) (lf 14295793812) (lf 2089087)) (node (node (lf 102815008776339) (lf 139650460008506) (lf 102815008776339) (lf 102815008776339)) (lf 34638576115739) (lf 14967070879) (lf 3490077)) (node (lf 12013854883) (lf 6644342851) (lf 131407546245323) (lf 3227987))) (node (node (node (lf 1237127) (lf 14630821978) (lf 1237127) (lf 1237127)) (lf 1053944579064422562) (lf 8707854109071898132676) (lf 9372026984762365821102)) (node (node (lf 46732801155093) (lf 98966247473176) (lf 46732801155093) (lf 46732801155093)) (lf 3691405331) (lf 12765570287955625001034) (lf 141304358969585)) (node (node (lf 10805813403) (lf 136354877866086) (lf 10805813403) (lf 10805813403)) (lf 33539064504365) (lf 811075) (lf 3162411)) (node (lf 99517413531813) (lf 13758931139) (lf 62129722712109) (lf 3424613))) (node (node (node (lf 1679517) (lf 10201653272) (lf 1679517) (lf 1679517)) (lf 11879686309) (lf 14966972619) (lf 9445818464107210014928)) (node (node (lf 1237015) (lf 126455112319016) (lf 1237015) (lf 1237015)) (lf 11363446580124630417428) (lf 6241869901) (lf 3350935)) (node (lf 4228112411) (lf 139100906021037) (lf 1603340847549022244) (lf 3424567)) (node (lf 96218610196643) (lf 13356277897) (lf 132507057873069) (lf 3309935))) (node (node (node (lf 1695903) (lf 16107233392) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 6107586627) (lf 2097401)) (node (node (lf 87971199107220) (lf 12482723894) (lf 87971199107220) (lf 87971199107220)) (lf 31339772813353) (lf 139103053717661) (lf 3211535)) (node (lf 10805829785) (lf 69823216672799) (lf 136904835915945) (lf 3195205)) (node (lf 92919941079177) (lf 12175256455500821782594) (lf 62129856897103) (lf 3449251))))) (node (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (lf 128104447385737) (lf 129207314784459) (lf 61030076833871)) (node (node (lf 401425) (lf 17046683655) (lf 401425) (lf 401425)) (lf 11745452199) (lf 5704933397) (lf 208915598770268)) (node (node (lf 50029859676187) (lf 16107044918) (lf 50029859676187) (lf 50029859676187)) (lf 66524279136281) (lf 1135028616360984732) (lf 3424531)) (node (lf 2885984291) (lf 17248428193) (lf 16712016041) (lf 3227975))) (node (node (node (lf 565253) (lf 10201636888) (lf 565253) (lf 565253)) (lf 129204361732267) (lf 7315628109) (lf 140203907735727)) (node (node (lf 10134659219) (lf 15436226662) (lf 10134659219) (lf 10134659219)) (lf 132503030833321) (lf 1818774) (lf 1720444884026638398)) (node (node (lf 981871590655615122) (lf 136353669906516) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834533905444192282) (lf 1144036915530023070) (lf 3457315)) (node (lf 29139809902627) (lf 13356277955) (lf 131407411765419) (lf 3359067))) (node (node (node (lf 11342651529) (lf 16107044869) (lf 11342651529) (lf 11342651529)) (lf 7315234859) (lf 7449747535) (lf 13577312605488510795824)) (node (node (lf 117108257235091) (lf 126454038577176) (lf 117108257235091) (lf 117108257235091)) (lf 12148170899) (lf 122610379350219) (lf 17249050865)) (node (node (lf 12684894365) (lf 138554169589866) (lf 12684894365) (lf 12684894365)) (lf 68723570810925) (lf 7181459523) (lf 3178801)) (node (lf 1368103) (lf 1630279) (lf 68726792478765) (lf 3424615))) (node (node (node (lf 647185) (lf 442375) (lf 647185) (lf 647185)) (lf 15906349229) (lf 1712209) (lf 9445818463007429755056)) (node (node (lf 10268893331) (lf 139649252048936) (lf 10268893331) (lf 10268893331)) (lf 103366241173652) (lf 68725718605853) (lf 3383707)) (node (lf 10805829787) (lf 16980091053) (lf 1612345298024710182) (lf 3391803)) (node (lf 1035920284480454790) (lf 127557309087940) (lf 1135039063399416012) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (lf 1044928033423917192) (lf 129207314768067) (lf 69826438291535)) (node (node (lf 1450129) (lf 11274616849) (lf 1450129) (lf 1450129)) (lf 1450033) (lf 6241820741) (lf 141304224653533)) (node (node (lf 50031738707987) (lf 116560715481146) (lf 50031738707987) (lf 50031738707987)) (lf 66524279021593) (lf 6376087583) (lf 3211543)) (node (lf 6644129827) (lf 140750106263712) (lf 61030076801067) (lf 3244363))) (node (node (node (lf 1613957) (lf 12080685108) (lf 1613957) (lf 1613957)) (lf 102816082649251) (lf 15906480331) (lf 140203773485263)) (node (node (lf 12013756563) (lf 16643981329) (lf 12013756563) (lf 12013756563)) (lf 1466419) (lf 991317) (lf 17181958382)) (node (node (lf 4093878299) (lf 128657491050586) (lf 4093878299) (lf 4093878299)) (lf 102816351084699) (lf 778273) (lf 3211559)) (node (lf 3020234789) (lf 15235342531) (lf 8781713157805590528170) (lf 3318163))) (node (node (node (lf 630801) (lf 16912449541) (lf 630801) (lf 630801)) (lf 4094009381) (lf 6375989319) (lf 141303419363561)) (node (node (lf 99516339658901) (lf 138548666662936) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 122060556427466) (lf 3187075)) (node (node (lf 14832607389) (lf 139654083887216) (lf 14832607389) (lf 14832607389)) (lf 12685107381) (lf 15772442819) (lf 3375413)) (node (lf 56628003282983) (lf 1695943) (lf 68727060930637) (lf 3391851))) (node (node (node (lf 1302673) (lf 14630469639) (lf 1302673) (lf 1302673)) (lf 3288719399) (lf 14027448525) (lf 203416228479026)) (node (node (lf 1253401) (lf 119858847760436) (lf 1253401) (lf 1253401)) (lf 34638441930791) (lf 68725718556701) (lf 3178765)) (node (lf 14966579355) (lf 9298010295745849426076) (lf 1044962122311188646) (lf 3277117)) (node (lf 31338833174565) (lf 127557309087880) (lf 1135039063399170220) (lf 3473779)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (lf 32438613270563) (lf 1679437) (lf 132507192090855)) (node (node (lf 1812111379) (lf 442385) (lf 1812111379) (lf 1812111379)) (lf 11216124826914795126800) (lf 14765695172) (lf 140754468700348)) (node (node (lf 120407194837147) (lf 131953878499386) (lf 120407194837147) (lf 120407194837147)) (lf 34638710399003) (lf 69825364451359) (lf 3244315)) (node (lf 12013838499) (lf 4765294659) (lf 13355929156955920744490) (lf 3211601))) (node (node (node (lf 319495) (lf 14227767301) (lf 319495) (lf 319495)) (lf 837765199746654370) (lf 14832738501) (lf 9372026984762366017742)) (node (node (lf 46731190509587) (lf 17046683665) (lf 46731190509587) (lf 46731190509587)) (lf 3557187603) (lf 1794139) (lf 141304359002361)) (node (node (lf 6241361941) (lf 139652607492186) (lf 6241361941) (lf 6241361941)) (lf 846779546229620890) (lf 1859683) (lf 3424553)) (node (lf 95119098552483) (lf 5704818755) (lf 1941613) (lf 3514795))) (node (node (node (lf 630829) (lf 139271) (lf 630829) (lf 630829)) (lf 11611234469) (lf 14966989007) (lf 132507057856689)) (node (node (lf 6641530511650192507012) (lf 102265856147496) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 33538930286629) (lf 122060489179290) (lf 3260675)) (node (lf 4228128799) (lf 103916399665325) (lf 195720318304324) (lf 3522869)) (node (lf 88858040197222780681601030) (lf 15503777987) (lf 110016824881924623630434348) (lf 3162479))) (node (node (node (lf 1433735) (lf 15704342535) (lf 1433735) (lf 1433735)) (lf 4228243499) (lf 6107603027) (lf 25233924152)) (node (node (lf 84122774184073) (lf 136351522422836) (lf 84122774184073) (lf 84122774184073)) (lf 11437260579666835947542) (lf 139103053766861) (lf 3293453)) (node (lf 2214830105) (lf 69823216705583) (lf 16175145191) (lf 3350935)) (node (lf 10920724715757726105608) (lf 58829979623499) (lf 62129856929871) (lf 3375481)))) (node (node (node (node (lf 873787397950718084) (lf 3506559) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994520702001000833058) (lf 7315497035) (lf 140203907735783)) (node (node (lf 5570224147) (lf 14228267092) (lf 5570224147) (lf 5570224147)) (lf 132503030849709) (lf 120960574849172) (lf 69826438225983)) (node (node (lf 120407194820755) (lf 119860995244116) (lf 120407194820755) (lf 120407194820755)) (lf 11584834534455804051498) (lf 140202699612367) (lf 3211553)) (node (lf 15235080355) (lf 5033746499) (lf 131407546245291) (lf 3277139))) (node (node (node (lf 1368199) (lf 15435874309) (lf 1368199) (lf 1368199)) (lf 1417261) (lf 1695823) (lf 9372026984762097385646)) (node (node (lf 46732801187861) (lf 10200989720) (lf 46732801187861) (lf 46732801187861)) (lf 3959840803) (lf 12765570287955625000986) (lf 17249067257)) (node (node (lf 10537361557) (lf 138553901154406) (lf 10537361557) (lf 10537361557)) (lf 33539064504349) (lf 811043) (lf 3195179)) (node (lf 6641602578041397330052) (lf 14295802051) (lf 8389501035) (lf 3457381))) (node (node (node (lf 1679533) (lf 11274616839) (lf 1679533) (lf 1679533)) (lf 12685025453) (lf 16040714443) (lf 9445818464107210014896)) (node (node (lf 30238247673875) (lf 128654135607336) (lf 30238247673875) (lf 30238247673875)) (lf 11363464594523139899412) (lf 8389369947) (lf 3416479)) (node (lf 6375596059) (lf 139100906021021) (lf 195720318058532) (lf 3473719)) (node (lf 127004935774371) (lf 15638077639) (lf 139104127639757) (lf 3375473))) (node (node (node (lf 1695919) (lf 16643981319) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 6107586579) (lf 2040040)) (node (node (lf 84122707067016) (lf 14227767350) (lf 84122707067016) (lf 84122707067016)) (lf 31339772813337) (lf 1135028616763703500) (lf 3244303)) (node (lf 10805813401) (lf 11732412989545260630046) (lf 15638257833) (lf 3227973)) (node (lf 128104447402149) (lf 12175328513094859710530) (lf 62129856897071) (lf 3473785))))) (node (node (node (node (node (lf 548899) (lf 3375485) (lf 548899) (lf 548899)) (lf 792726454291169416) (lf 120410416439491) (lf 61030076833839)) (node (node (lf 663569) (lf 17046757502) (lf 663569) (lf 663569)) (lf 16040452267) (lf 51132995625029) (lf 208915598770236)) (node (node (lf 50029725442067) (lf 16643981366) (lf 50029725442067) (lf 50029725442067)) (lf 31339638497305) (lf 1826911) (lf 3522835)) (node (lf 3422855203) (lf 12617908384) (lf 1117024664621465768) (lf 3342663))) (node (node (node (lf 1122437) (lf 11274616837) (lf 1122437) (lf 1122437)) (lf 102815948431523) (lf 14027432139) (lf 140203773485287)) (node (node (lf 10403094675) (lf 15704342545) (lf 10403094675) (lf 10403094675)) (lf 16174686381) (lf 1622166) (lf 1720444884026638398)) (node (node (lf 981886983952629915) (lf 138552693194836) (lf 981886983952629915) (lf 981886983952629915)) (lf 103916399648939) (lf 778333) (lf 3522851)) (node (lf 2751766563) (lf 13624713411) (lf 129207851638955) (lf 3391835))) (node (node (node (lf 6198790635083801870468) (lf 16107217008) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288703013) (lf 5302214727) (lf 1657386792661942320)) (node (node (lf 99516339626131) (lf 128653061865496) (lf 99516339626131) (lf 99516339626131)) (lf 12550824099) (lf 122610379350171) (lf 17249018097)) (node (node (lf 14832378013) (lf 139653681234026) (lf 14832378013) (lf 14832378013)) (lf 68723570810909) (lf 15772475619) (lf 3211569)) (node (lf 30239321546787) (lf 1468216364241534982) (lf 8389533805) (lf 3457383))) (node (node (node (lf 385055) (lf 1105974) (lf 385055) (lf 385055)) (lf 8707709976289488486564) (lf 7583965263) (lf 811091)) (node (node (lf 10671562903) (lf 12080037940) (lf 10671562903) (lf 10671562903)) (lf 99517749035156) (lf 8389369941) (lf 3178761)) (node (lf 10805829783) (lf 16980091037) (lf 1612349146650951718) (lf 3440955)) (node (lf 1035923583015338118) (lf 114362498449544) (lf 1135039063399415980) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (lf 1044931881915957384) (lf 981897982156300482) (lf 69826438291503)) (node (node (lf 1712273) (lf 11275477032) (lf 1712273) (lf 1712273)) (lf 62125695688745) (lf 5704818709) (lf 139104127525053)) (node (node (lf 10404224882845128286226) (lf 119859250413626) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11511308765289616048152) (lf 8523604047) (lf 3227927)) (node (lf 87650737709102135901454371) (lf 17181311136) (lf 13355938164705535475786) (lf 3293515))) (node (node (node (lf 1105927) (lf 442373) (lf 1105927) (lf 1105927)) (lf 129204361715875) (lf 14027432133) (lf 140203773485231)) (node (node (lf 801725406134829203) (lf 16644186232) (lf 801725406134829203) (lf 801725406134829203)) (lf 3691421747) (lf 696345) (lf 17181958366)) (node (node (lf 2214830101) (lf 131956025983066) (lf 2214830101) (lf 2214830101)) (lf 103366643826858) (lf 6376005665) (lf 3227943)) (node (lf 3557105701) (lf 1017924579749298371) (lf 1071986469458493610) (lf 3375457))) (node (node (node (lf 368645) (lf 16912523388) (lf 368645) (lf 368645)) (lf 7315234853) (lf 7449731143) (lf 132507192074417)) (node (node (lf 117108525703317) (lf 139648178307096) (lf 117108525703317) (lf 117108525703317)) (lf 31339638579237) (lf 122060556427418) (lf 3195139)) (node (node (lf 8117414157133615939732) (lf 138555109113976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12685107373) (lf 15772442787) (lf 3391797)) (node (lf 56628540153895) (lf 15503843527) (lf 68727060930605) (lf 3441003))) (node (node (node (lf 1433745) (lf 14630838362) (lf 1433745) (lf 1433745)) (lf 4228259887) (lf 16174948559) (lf 1859763)) (node (node (lf 3825410071) (lf 126455917625396) (lf 3825410071) (lf 3825410071)) (lf 31339772698647) (lf 121510733455565) (lf 3195149)) (node (lf 14966579351) (lf 34638576148527) (lf 1071984270166769830) (lf 3211583)) (node (lf 31339370061861) (lf 127557309071496) (lf 1957999) (lf 3506547)))) (node (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (lf 58827831877675) (lf 5436448843) (lf 140203907735787)) (node (node (lf 3422724115) (lf 1187894) (lf 3422724115) (lf 3422724115)) (lf 11216124826914660876304) (lf 120960574849172) (lf 1153060608667254972)) (node (node (lf 102814874558611) (lf 136351925076026) (lf 102814874558611) (lf 102814874558611)) (lf 33539064487979) (lf 14967070927) (lf 3277083)) (node (lf 15235063971) (lf 5033730115) (lf 13355938164155175485482) (lf 3342673))) (node (node (node (lf 581639) (lf 14228168788) (lf 581639) (lf 581639)) (lf 1053937981860438178) (lf 15906480325) (lf 9372026984762366017710)) (node (node (lf 46732801122323) (lf 17046839422) (lf 46732801122323) (lf 46732801122323)) (lf 3959873587) (lf 52233044189259) (lf 141304359002353)) (node (node (lf 6241624093) (lf 128658296356966) (lf 6241624093) (lf 6241624093)) (lf 102816283967642) (lf 843875) (lf 3457321)) (node (lf 99517145063587) (lf 5704884293) (lf 7584194667) (lf 3375461))) (node (node (node (lf 9887797121271134814212) (lf 1105937) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12684992683) (lf 16040730831) (lf 141303419347153)) (node (node (lf 7822122132367603810436) (lf 116559507521576) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11363464596172608782372) (lf 1810525) (lf 3293443)) (node (lf 6375612447) (lf 103916399665309) (lf 195720318304292) (lf 3359031)) (node (lf 88859811084653856798556166) (lf 15503843527) (lf 139104396091627) (lf 3211631))) (node (node (node (lf 1695879) (lf 15704580202) (lf 1695879) (lf 1695879)) (lf 7449468971) (lf 5704933443) (lf 17181909224)) (node (node (lf 88520954929289) (lf 138550545711156) (lf 88520954929289) (lf 88520954929289)) (lf 11437233557518980268054) (lf 139103053766813) (lf 3326221)) (node (lf 10625473221738958618640) (lf 69823216705567) (lf 132506789404841) (lf 3547567)) (node (lf 10920724719606218145800) (lf 58829979639883) (lf 62129856929839) (lf 3408249)))) (node (node (node (node (lf 73733) (lf 3539327) (lf 73733) (lf 73733)) (lf 10994736874783114616866) (lf 5436448837) (lf 132507192058063)) (node (node (lf 3422773267) (lf 14630469649) (lf 3422773267) (lf 3422773267)) (lf 11879702697) (lf 120960574849172) (lf 210015244632158)) (node (node (lf 120409073901723) (lf 126458065109076) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455804051482) (lf 140202699612319) (lf 3277089)) (node (lf 15235113123) (lf 5570617411) (lf 130307900137643) (lf 3424597))) (node (node (node (lf 1630343) (lf 15436128358) (lf 1630343) (lf 1630343)) (lf 3288703019) (lf 5436465227) (lf 1974385)) (node (node (lf 83418980732527781374738436) (lf 102264782405656) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959840787) (lf 12765570287955624935450) (lf 17249067249)) (node (node (lf 12684861595) (lf 139653412798566) (lf 12684861595) (lf 12684861595)) (lf 68723570860085) (lf 7181492323) (lf 3244331)) (node (lf 774711505958748292) (lf 117111747289283) (lf 7315742797) (lf 3539301))) (node (node (node (lf 918828892453732484) (lf 11275395112) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906250925) (lf 14966972615) (lf 8892402629997261095088)) (node (node (lf 30238650327059) (lf 131952670539816) (lf 30238650327059) (lf 30238650327059)) (lf 103915996995733) (lf 6241869853) (lf 3449251)) (node (lf 4228112407) (lf 12685058221) (lf 1892455) (lf 3522871)) (node (lf 127005338443943) (lf 15637995657) (lf 139104127639725) (lf 3408241))) (node (node (node (lf 927837191354318982) (lf 16644104312) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702699) (lf 12470404363979179180050) (lf 17181909224)) (node (node (lf 87971199107208) (lf 14630469686) (lf 87971199107208) (lf 87971199107208)) (lf 66524279136309) (lf 995415378645057692) (lf 3260687)) (node (lf 725166411895472272) (lf 11732696719070832476190) (lf 16712081641) (lf 3342661)) (node (lf 128104984289447) (lf 129206509478091) (lf 69826572574799) (lf 3506553))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x126a4aac0d10935 0xe9c2d449578196 0x1b7c40649598752 0x1aa4aec68512b7) (w 0x2586368895f8df6 0x1ac36788050df5 0x7440e989638012 0x259e1e884a292cb)) (q (w 0xcc24b4c3730d41 0x13324b5c2c1069a 0x177402f496d8a3a 0x200c3c9496f8bbe) (w 0x20543ab49718f12 0xbcc4bac7f512e7 0x1b2c40186ec92ef 0x724bcc00900ae))) (q (q (w 0x16c24bdc54d0a9e 0x224bec54d081a 0x17c42b146cb8d96 0x260636886ee92ff) (w 0x261637d898380ae 0x16cc132842d00bd 0xb2400e49878b56 0x13d402f4989858e)) (q (w 0x26362a386709317 0x1ef24c7c1cf05e5 0x48426747bd8dc2 0x264e29186b29323) (w 0x1fda4cac7e50f8d 0x26663dc89979016 0x266e31186b70d55 0xcca4cec3b10ab1)))) (q (q (q (w 0xca4267499f8446 0x268e21686909343 0x2696216825900bd 0x1f2a4d3c5390b2d) (w 0x26a640387cb902a 0x26ae29c85bd0b1d 0x16424d6c6150b65 0x16ca4d7c5390b6e)) (q (w 0x118403f49b18466 0x200c3bc49b38c66 0x9ac10e49b58f12 0x1b3c29d8008936f) (w 0x10ac4d146d18da2 0x26e61af805e9347 0x17362e685cf00ad 0x1f024ddc5370aad))) (q (q (w 0x15943a689bd902a 0xabc17d81cf05b6 0xac419f82d6937f 0x1d063ec87409383) (w 0x1a4a4e1c3d1094d 0x271e35c89c586c6 0x1e124cbc9970e9d 0xf442b647858fe6)) (q (w 0x272e3fd88189393 0xb6a4e6c6670ab1 0xac44e7c0230042 0x274e35c869093a3) (w 0xc743b1c6e50ec5 0x1cbe3f9872e93ab 0x1ee44ebc5370ab1 0x1a224ecc7f70dba))))) (q (q (q (q (w 0x146425549db89ba 0x1fe43fd87e093bb 0x27864de87f493bf 0x1fd44f1c8151025) (w 0x279e3de875293cb 0xb6a4f4c6c30cf5 0x27ae3fb880b0e9e 0x1d524f6c36500bd)) (q (w 0x17bc2b547558dc6 0x27c628d84aa93df 0x1f0a4f9c50b0d45 0x202c40449f58dba) (w 0x27e627c869093ef 0x1c3230ec61d0d59 0x12524fdc713100a 0x102c26a49fd877e))) (q (q (w 0x20543f349ff8a2e 0x1cda500c66d0e9a 0x26542b14a038dc2 0x1f743214a058ffa) (w 0xcc2503c8130dca 0xaa41c74a0986b2 0x28362e389ba9417 0x1bec389c8050e25)) (q (w 0x1a82507c06b0222 0x19f2508c6a308a2 0x1fe433a4a138b0a 0x1fd433a4a158dbe) (w 0x286640986e5142f 0x1a8a388c8030e21 0x1b7c3fc4a1b9432 0x287e1e08494943b)))) (q (q (q (w 0x1a82510c57f0ced 0x178c02f4a239396 0x289e40587b8944b 0x1d3a514ca190d3d) (w 0x27ac33a4a2b9016 0x28b63b4834a93d7 0x1582517c4450d3d 0x15cc33b4a31878a)) (q (w 0x28d61e885689467 0x28de29b85f90ac5 0x158251cc5370ac9 0x28f62fc8a3b8a6e) (w 0x289251fc95b0ea1 0x8c4eb4a418bc2 0x28fc3444a43804a 0x291e4f187b6948b))) (q (q (w 0x1a7a39ac7fb0e69 0x1b8c39c4a498c1a 0x1ce61b186948dc7 0x285c37287c11471) (w 0x292e0908336942f 0x1a12526c2af05b5 0x290c41e4a4f8b8e 0x294e33785aa94a3)) (q (w 0x1c0a52ac33f063d 0xb8a36dc06b0db6 0x28ba381c2c1069a 0x171c3434a2f8886) (w 0x1bfc3ec877094af 0x2966035837d0ee3 0x1eda52dc9bd0f6d 0x20343424a5d902a)))))) (q (q (q (q (q (w 0x29864f1880694bf 0x151c2b44a638d0a 0x299e3fb867494cb 0x7142b54a698dba) (w 0x29b62de884094d7 0x28a2534ca690e9d 0xf342544a6f8bde 0x29ce0ed820c94e3)) (q (w 0x83a53ac5b50ab9 0xaa41c44a778512 0x51c21c8a2494f3 0x29ee3fe8674944b) (w 0x15a2370c7370dc2 0xd8c1724737879e 0x188c237866294fb 0x262e27b898a8c47))) (q (q (w 0x24c253fc1670719 0xd944c54a818a16 0x1a52541c6910d26 0x262c02f8a8586ce) (w 0x2a1e54185e30bc2 0x78a544c4350785 0xf542b4856d0c42 0xd9c4f64a8b8036)) (q (w 0x2a3605580ea93db 0x1a5434984fb1481 0x27b42f089f8951f 0xf0a4fcc6c5151e) (w 0x1e22548c3a70852 0xfd44bc47899006 0x12ec084810d07f2 0x2a4e10b821b097a)))) (q (q (q (w 0x184438087ad0fb5 0x25743dd4a9580d6 0x2ec16c4a978aaa 0x2a6e2de86849533) (w 0x1bba365c6cd0d95 0x25743fc46cd92c2 0x1bb6376805692bb 0x2586046808b071d)) (q (w 0x165c2c8841d07f5 0x2a7e15782f4953b 0x1b3a4c2c98500d5 0x16dc2aa46cf900a) (w 0x1d6a551c5391543 0x1a1a552c2f31446 0xedc2aa4aa78b7a 0x1592554c5390b7e))) (q (q (w 0x16d434c4aab839e 0x2abe1d8849c955b 0x1332558c4e70d09 0x180c2b14ab38a0e) (w 0x256e4ad87ba956b 0xbd255bc1eb0c85 0x256c5534ab9856e 0x2af630185609577)) (q (w 0x204c37287b70aad 0x2b0620884d4957f 0x155a561c5390aad 0x1fdc562c6dd0f72) (w 0x17cc55f869e958f 0x1a7a564c5390b6e 0x17bc2b04acb8be6 0x2b3e0d782da959b))))) (q (q (q (q (w 0x275a568c3c507cd 0xea41f44ad3835e 0x642a843ad875a 0x1f9c3364ad5802e) (w 0x7442b147e78dca 0xbfc33a4ad78a6e 0x2b6e3fd87c495b3 0x1fec3ad4add9032)) (q (w 0x1fa256fc8190eb7 0x73c336856313ea 0x2b860e7856293eb 0x2241e8857907d9) (w 0x12b44574ae3811e 0x2b9e2da855495cb 0x1f1436f88190d3d 0x1b063608a208dbf))) (q (q (w 0x1d5a574c5a3066d 0x6bc4dd4a5d94ba 0x2bb656a867095d7 0xba2577c3b10935) (w 0x17bc3564af18196 0x29d653a869295e7 0x2b3257ac0b115dd 0x153c4d84acd878a)) (q (w 0x2bde258888a9363 0x2be62f8853f0ac1 0xf9a57dc3d10b0d 0x20245274afd8926) (w 0xce41c34a4f8dba 0x285650a880c95ff 0x257433a4b018d12 0x2c16530869e9607)))) (q (q (q (w 0x29843444b078d0a 0x222c06881009613 0xbfc18288931617 0xcc2586c08b0112) (w 0x18f42d44b0f8582 0x2c4e40a87dc9623 0x201a409c6411026 0x14dc5554b15937a)) (q (w 0x19d42e3895c9557 0x1b74404868492bb 0x1b9440386848dbb 0xcfc34446e58f82) (w 0x291652282d6962f 0x135258cc5c70aa9 0x2c6e206897d065a 0x2c7600c81211581))) (q (q (w 0x1a1258fc0b10935 0x1ed43d94b218b72 0x2c8e35c86ae8f67 0xadc3518adf05e9) (w 0x1bf40354b2586e6 0x2c9e2db8ac28dfb 0x225a594c7e50fc5 0x17e42b04b0d961a)) (q (w 0x1a7c4e587ea9657 0x14dc2fc89cb8cda 0x2cbe06d84a4965b 0x1584598c3c50945) (w 0x2cd64f2869e9667 0x1aaa59bc97b0ce1 0x2a41984b398d72 0x293e52787c29677))))))) (q (q (q (q (q (q (w 0xcda59ec0ad0245 0x171c3204b3f8b4e 0x640548ac09683 0x1d7e3bb875e9687) (w 0x28f25a2c0cb05c9 0x19ea372c5c70dca 0x1b1c5194b478d8e 0x2d2635e867a9467)) (q (w 0x1eea5a5c6bd0d5d 0x1b743ef4b4d8ff6 0x1fec3cf46dd8c82 0x2d3e29b8b188f3f) (w 0xb5a5a8c1a31375 0x200c3ea4b538562 0xa4016849c8fab 0x158452d855496ab))) (q (q (w 0x2d5e1d3841094b7 0x1be25acc9e705ad 0x14e449b46f99006 0x21fc03f4b5b8a6e) (w 0x6bc5ac8aea96bb 0x2d7e29186ae96b3 0xd4c34a4b6180fe 0xac415788fa96c7)) (q (w 0xa4016849a96cb 0x2882547ca8f16cf 0x1fa43364b698d76 0x2db6405847516d7) (w 0x2dbe33a89e10ac9 0x2dc627d84f900bd 0x1f125b9c99705ad 0x204c4b44a239446)))) (q (q (q (w 0x4fc4d1805e9027 0x2dd626784cd04ca 0x17a25bbc4f10d2a 0xc7a5bcc05b00b2) (w 0x24825bdc2b706e6 0x21ac41b85b7166e 0x1fec3e28562966f 0x157429d83b896fb)) (q (w 0x7ac2ab4b7f8aae 0x24842e385390c86 0x17bc0e7891f0c4e 0x2e0e40187809703) (w 0x91c14983c70e8a 0x190432183950882 0x171c2ab85550ac2 0x235c2be891f0a6e))) (q (q (w 0x17bc44d88691702 0x1ae449386bf1246 0x179402e85e69703 0x23ac1a683868bcb) (w 0x4fc4c345e785fe 0x1f7a5c2c337065e 0x158a5c3c68713ee 0x11c432f4b898a6e)) (q (w 0x249c343805f0b6a 0x1b1419c8351069e 0x227441b838f070e 0x2e362e389229717) (w 0x23025c7c409075d 0x161433f4b918962 0x2c4e58987c09727 0x81a5caca370c82))))) (q (q (q (q (w 0x155c32181a3051a 0x202c40a87b90fba 0xf9a3eec7c30f82 0x4ec0bf4b9788ca) (w 0xe541dc4b9982ca 0x155451e8641083e 0x1f943dd87c50fc6 0x14dc40c881b0ff6)) (q (w 0xf145cb4b9b8bf2 0x28f432083b1172f 0x1eec3e287e30aaa 0x206440d87fb0fca) (w 0x1f725cec5f90a6e 0x28f403f801d03b6 0x128c1e283cd0792 0x3945ce869f0a0e))) (q (q (w 0x17e429b80e7008a 0xe5422083c68fbb 0x155451e86410f02 0x1eec3e287e31006) (w 0x2e6c3fd87e50ef2 0x17e429b88191036 0xb0417f88ea8f03 0x8c426e8b8512ba)) (q (w 0x14644bd807f123a 0x17c435989210a42 0x21ac44e88370bde 0x13742f3895c8f8b) (w 0x146403f891d053e 0x23f4435889d0a42 0x1ae449386bf1246 0x190429886848bcf)))) (q (q (q (w 0x202c3fd87df101a 0x1eee2e387b90f76 0x25ee14681c5040d 0x1f8c3e386430ac6) (w 0xbfc33a87fd0fca 0x155c0d1870311d6 0x249c2e385370f76 0x1eee35f89230d72)) (q (w 0x25ea5cdc5190d65 0x155c32185630346 0x1f943dc87e30f8e 0x14dc3fb87fd1016) (w 0x179c0be812492f7 0x1f143dd4b9d8a32 0x23f4073804501ca 0x1afc49186b9124e))) (q (q (w 0x2a41c183308f77 0x1acc0758a8d0bce 0x8222f3c86b1326 0xa3413681c51702) (w 0x179c2f786430ac6 0x1f8c3e385570346 0x1ff440587e50f72 0x230418286750fee)) (q (w 0x248c49385c70f76 0x249429b86bf0d72 0x25722f3c8fd1426 0x249c17f87bb89ba) (w 0x248c1a6835311d6 0x247414186250712 0x1abc290851916c2 0x21ac44e85e70d5a)))))) (q (q (q (q (q (w 0x179e47e8a13124a 0xb043fc8ad911d5 0x1f7440c8b370ff6 0x227441b85070d3e) (w 0x1f162fc80e510d6 0x227441b8b370fb9 0x4023eec0e510d6 0xf24251499382fa)) (q (w 0x1f143ee898915b3 0x249447e886b106e 0x1f162f389291426 0x19d4176852b1729) (w 0x1e044bd86a10d3e 0x1f042b147818bf2 0x1edc49088150c06 0xea432b85590b5a))) (q (q (w 0xfac1f683b11522 0x79c1e482850512 0x68c0e28191003a 0xaa42c18211041e) (w 0x11407287c51246 0x14dc2af886b106e 0x128a2d6c5e71252 0x1f0634f86578a0e)) (q (w 0x1f023e2c2c91675 0x68c10447dd878a 0x23ac0e282f105ae 0xce41a685630d42) (w 0x20245c583870bde 0x1f1c3fb880b0e9e 0x1fec40c87fd0fca 0xaa447e86750ff2)))) (q (q (q (w 0x16b45c8474f8b06 0x1e022d6ca13124a 0x23f441a88690b8e 0x2a2421b86968f03) (w 0xf3423683e70776 0xa8c0be807f00be 0xd4c1c4838b053e 0x114435889d106e)) (q (w 0xd3c0c881c28ff3 0xe24108820f069a 0x262649182a90b06 0x1143fc89270f02) (w 0x284c492883701ce 0x2cde2d685e71252 0x1a1c14683390711 0x3aa59dc5c70c86))) (q (q (w 0xd4c1c587c502ce 0x2e2e2fc8b3a9703 0x59c5cac35102fd 0xaa43a7838902cf) (w 0x2e044938b8b1246 0x202c3f288090fc6 0xc1433a87f70ffa 0x24a42d68b371182)) (q (w 0x14dc50989250bce 0x16b647e886b113a 0x13742f78b9b1239 0x171c33a895d12f6) (w 0x30c5ce84a48bcf 0x179c17f88eb12d6 0x3f447e86b9124e 0xa4a3a7c0ff02f6))))) (q (q (q (q (w 0x11943f986470e92 0xe541dc83e70efa 0x81c0d185590762 0x28f40e281d3078a) (w 0x1ee43f187c7146e 0x202c3f285c90b96 0x7a43fb87fd12f6 0xf9a3a4c5f90a6e)) (q (w 0x1a641e483bb0866 0x9544c5801d00be 0xcbc09287030326 0x23ac160896b0186) (w 0x1b243a4867505fe 0x2274491874f1252 0x23f4435889b106a 0x284c492838502f6))) (q (q (w 0x3f407f81430706 0x26723a4c837008a 0xf1440583eb0f72 0x14dc33a8b6f0fee) (w 0x1ee6160832e8e9f 0xa143a782ff11d6 0x7140c881e70346 0x1d242c1820f0422)) (q (w 0xe141c18a13124a 0x3fc47e855f10d6 0xd341c44749808a 0x2d8417f829f11d6) (w 0x24a435785210bce 0x23f4435889d0f02 0x249c5c989251312 0x3fc0bd87490ff2)))) (q (q (q (w 0x16b62d68837008a 0x129a2f3c5070d3d 0x8cc19747498792 0x1e06301869e8e9f) (w 0x2e4449247f98a16 0x16b62d68a1312f7 0xa7c1c48b95071d 0x1abc231852316c2)) (q (w 0x1dc41bf49898d5a 0x1dc62fd85fd00d6 0x1145b0829f14ed 0x1ab435789890a42) (w 0x39c22a807e9313 0xfb40ef84a70946 0x15f41e88045041e 0x29de2be867c933b))) (q (q (w 0x22744ce867d12f5 0x16b448f857d10d6 0x2cde22a84a292f7 0x11407383ed00fe) (w 0xbda5b0c86b113a 0x19bc156856d038a 0x1f14075816b0662 0x19d43fa88150eae)) (q (w 0x24945b088c1060a 0x23f443580db14ee 0x16b448f857d07a2 0x1d5e4bd8381053e) (w 0x129a3e2ca651241 0x16b448f83d10eae 0xe3c4ce81668eaf 0x17cc3e241678712)))))))) (q (q (q (q (q (q (q (w 0x20243f18b3b0bde 0x1fdc3fe880b0fca 0x2e0418289270cea 0xa7c4918b611182) (w 0x23f41e881670552 0x247c2be89891252 0x249444e886b0b5a 0xf4425387571726)) (q (w 0xcba0b3c5ad123e 0x202434345ad84aa 0x137434247579016 0x1f8e02280fe8f8b) (w 0x23060cd8199065d 0x3624bdc1930385 0x24824c4c0a7027a 0xd4c349499d8b6e))) (q (q (w 0x1dee402877a9677 0x1df2532c3d114c9 0xee4378877d8fe6 0x294c1974b6180ae) (w 0x19b41cf83c694a7 0x202c3f485370ac2 0x1ff43f287c70fee 0x15c4c087468f8f)) (q (w 0x137459047e98526 0x1b3e36780089303 0x19025b7c5350ce1 0x160433f4b81970e) (w 0x197421986628cff 0x2e2e26e891c970f 0x295a5c9c5b90d0d 0x1bd2404c80b1012)))) (q (q (q (w 0xb6237ac0570f5a 0x17325cac0b9068e 0x144435145cd8d9a 0xbca5cfc37b173b) (w 0x15a5d0c27d04f6 0x1a141a3834509d2 0xd1c3444ba38d0e 0x15a5d3c4eb174b)) (q (w 0x201437785d10ba6 0x2e7c5d385cc9753 0x1be637c806a8b9b 0x17345cf86cd1745) (w 0xcba2e6c5ff0c02 0x176c02f46cd8456 0x289434a4bab8bb2 0x5b41984a258d26))) (q (q (w 0x1d5e3ab87f6975b 0x2e8c2e285c300ad 0x1ac37d88050dde 0x1f322e2cba70c12) (w 0x1fec3a846ef9016 0x1d462cf84d28df7 0x1f423e6c0450201 0x18a42d447d18fca)) (q (w 0x198a5d1c40b0a8e 0xe42331c46308aa 0x175c3494baf82fa 0x2ece20584cc9763) (w 0x2d5a548c02d1521 0xa44c44b578852 0x2e660458b989313 0x7020dec02b0379))))) (q (q (q (q (w 0xac0df41c18056 0x70e01581c2837f 0x79a1e1c02d0785 0xf40f241e7807a) (w 0x78e01e81e283cb 0x5fa075c03b01d5 0x8fc4db417f8116 0x11e01c8046936f)) (q (w 0x362155c08d0555 0xa406b40d98052 0xa601480d481af 0x2a32047c08f08e5) (w 0xb454440d58076 0x11ce3618b3a805b 0x11aa4bdc25512f5 0x7c021446b810e))) (q (q (w 0xee601283b88087 0x7621e3c037078d 0xd40ea41d9806a 0x75e01a81d683ab) (w 0xa4a0d9c0230365 0x8405f4293810a 0x5de0418176817f 0x26b214bc085052d)) (q (w 0x21414a49ad8a8e 0x38601980e0852b 0x28224d9c03f1365 0x1b145434a098582) (w 0x2b60568aec950f 0x2592512c08b1449 0x545454965806a 0x296e29b8a5a9513)))) (q (q (q (w 0x223b8c5f90ee1 0x1b5400446d38da6 0x1b5e36b80088dab 0x15a004c6d90011) (w 0x1bc402b46d98de6 0x15e37b80568de3 0x1aa379c6ff00d5 0x1c1c051406b8e02)) (q (w 0x28e38280a28def 0x4e237fc71b0271 0x1c840c741398e32 0x1c16393818e8e03) (w 0x63a383c723031d 0x1e6c23f418f8e4a 0x1c6e3cc847e8e33 0x19b223fc79d08fd))) (q (q (w 0x1fac33647218fda 0x1c963f7866c8e47 0x63a336c7f10cd9 0x1ed43d5418f8fca) (w 0x1bfe3da86fe8e4f 0x1c1237bc7770ded 0x20543d247058eee 0x1c0640a87008eef)) (q (w 0x1e9a3b2c80b0ec9 0x202c38347999016 0x1e6e4058b6a8e0f 0x1c8a051c7fb0145) (w 0x200c39d47238ff6 0x1c6e401871a8e77 0x1cf2394c8050e51 0x20143c5473d900a)))))) (q (q (q (q (q (w 0x1bae3f986ea8f17 0x1c3a384c7f30e11 0x1fcc395470f8fe6 0x1b4e3f986d28e57) (w 0x1b5238cc7f30e31 0x1f6436c46d58fb2 0x1bce3ec86f28db3 0x1b5a3c7c7ad0f1d)) (q (w 0x1eb403546d78f5a 0x263ba800880d7 0x7202bc77500ad 0x1dc00e403b8076) (w 0xbe017801c80ef 0x7201cc0390039 0xfc00e403d807a 0x1ce039801c807f))) (q (q (w 0x7203ac0750039 0x21bc00e477590ae 0x1e9642f801c8f3b 0x723d3c8730039) (w 0x218c00e47ab90b6 0x1ed643b801c8f5b 0x723ecc8870039 0x220c00e47e590fe)) (q (w 0x1fb6433801c8fd7 0x723f7c86b0039 0x4403f401d90f6 0x4e009807e8023) (w 0x10a00ac01500fd 0x11a018c0810062 0xac4bd4043804e 0xbe410802e8057)))) (q (q (q (w 0x1dd2013c0270071 0x20ec3ce40399046 0x1fe41487a4808f 0x1eaa3bac83f0f4d) (w 0x20b43d6479d904a 0x1e9e42187b48f4b 0x1f923d5c8530fb1 0x213c3f547ad9096)) (q (w 0x1f6641887ec8f6b 0x723f2c8370fdd 0x1524544401d908e 0x1fb60d689ba8fd7) (w 0x16ca0dec2550379 0x19f23f7c5a904b2 0x9840df47f18af2 0x32c3f9c2e705ca))) (q (q (w 0x10dc21c849e8ff7 0x2702402c5ed1007 0x64c0de480b835e 0x16a43f785ec837b) (w 0xfc01e8570902b 0x208e02d81229043 0x202c412ca3f0d0d 0x1fea418c33f0b8e)) (q (w 0x20523fdc017058a 0x16aa40ac3a7077e 0xb14338483f84a6 0x126c0a584949087) (w 0x211c2818494908f 0xbac16181be909f 0x65c171485785ca 0x15a242dc2c30ce2))))) (q (q (q (q (w 0xef41f3485f8a92 0x219e1e083e690c7 0x19c2435c54d0ce1 0x21ce2a7886f8586) (w 0x239449f8aab1215 0x21ee1b986a290ef 0x21fe2e385bd1281 0x1552441c5390aa9)) (q (w 0x25ee5ad88878b7a 0x48a544c883128d 0x17c42c74a8b82da 0x24145658902951b) (w 0x16f44a34aab90f6 0x2ad2544ca8915db 0xec2534ab58a7e 0x116c1d74b6b807e))) (q (q (w 0x15d42b44bb588be 0x16cc3f78234976f 0x2eee03e845b1773 0x16aa5decbab0b51) (w 0x25425dfc2331756 0x2f06483891710f6 0x24d20bfc16902fd 0x16f44814bc389ba)) (q (w 0x2f1e1d384d2978b 0x2f2618283031171 0x2f24469830d1179 0x34c1b082e49793) (w 0x11a423389849797 0x2f3e1198b84979b 0x2f4622a845f07d9 0x16ba5e9c4dd1261)))) (q (q (q (w 0xadc1794bd5844a 0x234417f88d297af 0xc0c18488e697b3 0x2f6e33a8bd997b2) (w 0x2f7629d853d12c5 0x1e325efc5370f35 0x14dc48f4be18da6 0x27d629b89f497c7)) (q (w 0x2f960bb86d90e3d 0x21ec5f3c79b102d 0x1c3e38786fc97d3 0x1a4434a836712dd) (w 0x1f2c549859097d7 0x4c0234bed8eee 0x11e45080150022 0x2fbe4b789ed0d25))) (q (q (w 0x2fc65f584fb09f2 0x251a5f9c5790ced 0x2fd642988b717e2 0x25e25fbc7090de1) (w 0x1b543854bf9821a 0x2fc44a146d5817e 0x19d25fdc84b115e 0x27e44a44bfd8612)) (q (w 0xddc1ba898497ff 0x16fc2e0833d1803 0x300e351869f0c12 0x272e29f86031395) (w 0x263a602c37305e9 0x2b7c5eb4c0786e6 0x21ec1b982fb039e 0x30263c486ec95bf))))))) (q (q (q (q (q (q (w 0x1de2605c1cf1569 0x6ac16b4c0d9706 0x5bc2924c0f8676 0x259c4e18a3508c6) (w 0x304e3018a289823 0x30560e681c912c5 0x151460bc47b0f35 0x14e457785589833)) (q (w 0x28ac16d8bf50162 0xc2433a87f7144e 0x2bbe15888e5035e 0x28ac2ac8af505b5) (w 0x19ec4a84af5944e 0x23e44a98aef17eb 0x306e0d78af495df 0xac433a87f70a72))) (q (q (w 0x22bc5ff4c1d8612 0x6bc564867b1096 0xa540fc484b983a 0x307e153866097ff) (w 0x308645188711309 0x24c2611c9671255 0x212c612c50b0cf6 0x300c5a9484b983a)) (q (w 0x289c51589e30aae 0xc2433a87f70fea 0x253a601c1af0a72 0x22046018c1d8cf6) (w 0x24cc285884d1162 0x2f6a425caef1096 0x309e34f8819143a 0x234c33a89e510f5)))) (q (q (q (w 0x30a628589e597b2 0x30a4615c67b11c1 0x212e577884b11b2 0x223c4148bf111b9) (w 0x2fea414c84b11c6 0x307660e8c298cf6 0x22844998bf11259 0x1f4a41dc50b1076)) (q (w 0x29d2450c5d500ae 0x2c4513849b0762 0xb5c19c8a2b05b6 0x29d60d783091456) (w 0x2bd426b86670979 0xb6c05887990932 0x108c4c14c2d9456 0x24ca617c55912be))) (q (q (w 0x1a8c18a8a75185a 0x28ac16b87f513c6 0xc2415886750fee 0x20a460e883b035e) (w 0x1b4a414caef1096 0x27e4479483b88fa 0x20b43fa89e31596 0x19ec47a8bdb1126)) (q (w 0x2fc4478484b8a16 0x224c47b88ed1096 0x20a65778829105a 0x2382416c507165d) (w 0x235c33d884b895a 0x11dc23c86ca94eb 0x2cbe21f83fc95df 0x1e440bb8533082e))))) (q (q (q (q (w 0x14f436780090e3a 0x43408583a30a72 0x12bc25e84bb0212 0x11d426c850b0e46) (w 0x2494424887d1262 0x1e6440c82b10cf6 0x105e40e87b3102e 0x2076188867b1781)) (q (w 0x207260ec5f912d1 0x155a20bc417184a 0x135c2da84bd0cce 0xc544908beb0d26) (w 0x6bc5a98c030672 0x20d441b889d0612 0x278c35188691136 0x1fd45138a2b0f32))) (q (q (w 0x247449386750fee 0x156218aca750612 0x122e16d86670916 0x303a18ac4ad0629) (w 0x29d6184881d8562 0x142c601c4ad1239 0xc564148417062a 0x254220bc28d0c8d)) (q (w 0x309633d8c0f895a 0xc5641483151252 0x15a2618c5f312d1 0x12b447a4c338c2a) (w 0xc544758c358cf6 0x13c424c43159052 0x30de0538a8a9053 0x52402f89a309a6)))) (q (q (q (w 0x9945aa8b771052 0x30e627886950d22 0x1a4a61dc45b16ad 0x13dc5f74c3d92de) (w 0x24845f5cbeb09ea 0x6bc54389231592 0x24825f7c837113a 0x2dd43484c3f9586)) (q (w 0x9dc5074b758d2a 0x31060588498941f 0x311637d8c4385b2 0x10dc2698c370939) (w 0x2dd41b389ed1346 0x1a445aa8311111e 0x2d4a447c4f10d2a 0xce440c86fb035e))) (q (q (w 0x15724d1c4f10d2a 0x2b2c4a44c37835e 0x2d544578bfb150e 0x29a45a94c4789e2) (w 0xce46238c49835e 0x311e44784f10d2a 0x141c5bb8c49115d 0xce45aa89a3188e)) (q (w 0x223c27886950d22 0x25240d78ac89347 0x2fec5ba8a870a0e 0x223c4d18309115e) (w 0x30fa447c4f116aa 0x1a4c2da85df035e 0x1fdc4c58a2706ca 0x2fbc283867516ea)))))) (q (q (q (q (q (w 0x235c1848837113a 0x2bac3078c2e86cb 0x164241bc1af0a6e 0x11a432049a38b7e) (w 0xd944924ac98b92 0xce46244365911e 0x254427883090d2a 0xd961b288e51252)) (q (w 0x1fd44f1887b1211 0x223e4a783090cea 0x87c19180950221 0x238a5bbc7130e7a) (w 0x259c49e488f911e 0x1b6c3c387c717df 0x22c444086a106ea 0x2fba3e3c7f513c6))) (q (q (w 0x312419e87c7106e 0x213445888810562 0x1fdc5158a75144e 0x238c4a783090cea) (w 0x1f1e28785110a0e 0x2fee16c812b063d 0xf23e3c7c7111d 0x254a447c0150022)) (q (w 0xc5433d83650f8e 0xcf405e82d886cb 0x8a42d547c78562 0x15143914c2f8a9e) (w 0xa3c5e64c3f88ee 0x14ca147c6430c82 0x283c18e4c4788d2 0x382625c765063e)))) (q (q (q (w 0x1c3e17a8ba10e1e 0x22b43878c4b0eb1 0x1f1c16c80b710fa 0x26c18f4c4b8562) (w 0x25cc3b182f50e1e 0x21f44568c4b0e9a 0xe6c3cd4c4b8562 0x313613b89848737)) (q (w 0x313e138827b03e1 0x2dc05d870f120d 0x241a628c8ad10fa 0xf4425380db05ea) (w 0x12143cd85371276 0x205c37d875b05b6 0x289c41b4c539032 0x31441e887591276))) (q (q (w 0x22b443e88490946 0x14dc19e833b137e 0xf44483893b1896 0x144428784a3078a) (w 0x314c35186a10a0e 0x6bc15884b5095e 0x312e0ec81f0937f 0x241a628c5391285)) (q (w 0x26fe4df8c5386e6 0x3156040808503f1 0x19ec42584ad137d 0xbec1848906937f) (w 0x26fc62cc67b18af 0x26fe612867b1096 0x1a8a1b2c365062a 0x1d6440b82f5105a))))) (q (q (q (q (w 0x30960cc8234905b 0x316e23b84790d9d 0x1b42622cc451031 0x15d451a46d18a7a) (w 0x23c42f988f298bb 0x23cc2fc88ee98bf 0x318e29c88f098c3 0x23dc61a8c3911d5)) (q (w 0xc4418a83651126 0xdcc2568906862b 0x30d637d880a86cb 0x319658b8c39901a) (w 0x442633c9950e41 0xac43e382d9016e 0x31ae17d890698d3 0x22b44af871318d2))) (q (q (w 0x12d419f84ad10fa 0x139c58b880d0df6 0x212e28785111096 0x6bc634c0bd05b9) (w 0x31be2c6821e98db 0x1d32638c3091891 0x275640e824513aa 0x444639c0b705b9)) (q (w 0x163410f80510356 0x1d8c18f831d031a 0x203440386fb0e46 0x30d43b34c758562) (w 0xac419f8277063a 0x1a8c61a881898ef 0x2fd61848bf498f3 0x7643a98a0303e1)))) (q (q (q (w 0x29240d5881d0496 0x1c6437986d9000e 0x44438a87170e5e 0xdd41b983770142) (w 0x14003847e8497 0x1b643a1821f18f7 0x92c19182450dea 0xac4293869f0b8a)) (q (w 0x1a1c5d3837506ee 0x1d9c58b84e9067e 0x1c5c088424b9032 0x207416c86d9012a) (w 0x6bc6254c7d8562 0x17fc0888295000a 0x1d1c4af87171492 0x174c4c186d90e5a))) (q (q (w 0xcfc63e87531406 0x1a7c1ba837306ee 0x634500880a9897 0x91437a8743043e) (w 0x1a7c2e28c4b0646 0x12d4158824b0a4e 0x1a1c5d3837506ee 0x1d9c58b84e9067e)) (q (w 0x3124424424b9032 0x92c624887c8ecf 0x2ffa125c33f0ece 0x312445647678062) (w 0x30d4125480b867e 0x87a125cc391016 0x15142c7458b8b16 0x260c5bb83f30b86))))))))) (q (q (q (q (q (q (q (q (w 0x1a7437e895f0da6 0xddc158833f0a1e 0x19ec12543f386ea 0x170e0d582dc8a8b) (w 0xb72405c6031275 0x310416e4a01835e 0x314a5ffc1af16ef 0xc544df85450612)) (q (w 0x30d64ad86868a8b 0x234a2a2c67b0a89 0x15162a28c4186e6 0x312e19f8c711249) (w 0x27525fbcbf7017d 0x31f418f49d58562 0x206440b86fb0eca 0x260c4af8c770d42))) (q (q (w 0x2c5c34384e913aa 0x143c28882b1067e 0x1a840598a0e98ef 0x278c16c831f063a) (w 0x203440386fb0ec6 0x1444158833f18ee 0x28fc5ca4c7f8a1e 0x27dc4164b95974e)) (q (w 0x12d41588c771903 0x320e434889b106a 0xc7c0ac84e918f9 0x27dc3b282f5162e) (w 0x206440b86fb0eb6 0xac419f8c830d46 0x320e44d8835096a 0x201c37d876317f5)))) (q (q (q (w 0x312a5fdcba7101a 0x149c58b4c4b8cf6 0x22b263ccc79190b 0x1c640018c7f0962) (w 0x2fc10f858d0e46 0x1c5438b87090e82 0x25413b85110222 0xc7435086a3034a)) (q (w 0x2d4c40e82d9063e 0x1bec3b189e3139e 0xcfc63c880d100e 0x2fea001c4b50562) (w 0xc7a2c6c2b1067e 0xbd408887590eca 0x401988650e2e 0x16341588c770db2))) (q (q (w 0x1a1c4ea8b1709d2 0x1a8a000c511067e 0x2c5c26b8c85188a 0x312c61c82b1067e) (w 0x1c6600987ac8e2b 0x313238acc590e29 0x2d4c18e86a1049e 0x1fd4515876513c6)) (q (w 0x283a3a0c2b10fee 0xc7c18e86a1012a 0x1bec3b189e305b2 0x143c642880d100e) (w 0x2234158833f0a22 0x87a40ec58d10ba 0x1c5c0888aa700ce 0x13a437a86d90e86))))) (q (q (q (q (w 0xc741208185012a 0x2d4c16c8b17063e 0x205c37d89f70eca 0x163440e86a31032) (w 0x209c44682b1067e 0x273e5ec8c2a903b 0x20724eac01300fd 0xc542a28715139e)) (q (w 0x31222a2c9bf096a 0x56c63e4715867e 0x135c1588c42903b 0x2fcc569893e939f) (w 0x24a426b84950762 0x2c5c4e787530f7a 0x239438a8951067e 0x239418a8c391252))) (q (q (w 0x4424dfc9bf0a8a 0x26fa0acc1590136 0x15162a288e517ea 0x2dc22583a312c5) (w 0x1a7c25d8723034a 0x142c23a8b5305b2 0x22b437d877713c6 0x201c498884910fa)) (q (w 0x139c58b84ad101a 0xdd41bb82b1067e 0xe8c62489248747 0x215400443a3867e) (w 0x21561fe879100ae 0x1a8a4dfc4dd18c9 0x201c4f184ad1502 0x1a8a4e7c4e7162e)))) (q (q (q (w 0x13742858b1714c2 0x26fc38a8930941f 0x26fe2a283150cf6 0x298646c8c41141d) (w 0x26fe2a28315137e 0x26fa540c4e71715 0xc54530867b18ae 0x2f0c63249bf8a8a)) (q (w 0x26fc4728bf511ca 0x1e9218ac3150a8a 0x224c00880150026 0x112c5ee87228a8b) (w 0x12f425d810d0636 0xc6e40688070eee 0x23bc0e789770ce9 0x2f6415b837312ce))) (q (q (w 0x25de468850711ce 0x25dc4dfc87b11cd 0x174c343497791ea 0x23e2569c34114c3) (w 0x23d24bbc31512ee 0x12c445d4b8b97b6 0x206450e8b8a97bb 0xc5618a897717e7)) (q (w 0x1fb24bbc2b71809 0x19ec18a4bf58ba6 0xddc1ba895e862b 0x30ae0588ace97f7) (w 0x2384621c4ad11ad 0x12bc2588924988b 0x17e44b3893a9897 0x241c4b486c51292)))))) (q (q (q (q (q (w 0x141c2568c4d929e 0xbd40498ace98af 0x1fd451589730e1e 0xdcc4b486750fee) (w 0x21a449288fd0612 0x14441588c571136 0x24e6228c4b0a1e 0x2f04567c4ad11f9)) (q (w 0xc54188809310f6 0x311636289048127 0x1a62615cc2b0931 0x1b419c841112de) (w 0xe9c21482d900f6 0x2c409e80a70246 0x125424c84cf099a 0x24aa5aac4f116aa))) (q (q (w 0x2d544b388ff180e 0x1fdc3fa8a2b12e6 0x19d428382b10622 0x29a45aa4c078612) (w 0xc4460388d917b2 0x29a628585070562 0x73c33a897517ad 0x259c484893d06e6)) (q (w 0x24c53488e30612 0x144441b49758a0e 0x73c49d4a698a1e 0x2d54515882c980f) (w 0x24c4283890705f6 0x25d46264c4b8a16 0xa24bac3150a0e 0x14ca626c13d014e)))) (q (q (q (w 0x2f344c1817709b6 0x31660d781f498af 0x31de0bb86f30e3d 0xc544ba887b1889) (w 0xac42788c2a988b 0xc2433a87f71456 0x1c7c62b88fe9857 0xdd41bb8bfb0de6)) (q (w 0x2194638833d112a 0x1ecc4e88a751856 0x19d43fb87ff1456 0xc242588c450bfe) (w 0x25d4351869f10f6 0x5b426940938126 0x21ec04988d28e3f 0x25d443d890912ea))) (q (q (w 0x24e18889751782 0x2ab24bac1090979 0xc246248c370672 0x29d6626849893a3) (w 0x2ff2556c54f0ce1 0x270a5e0c819143a 0x2f040494c2b81b6 0x238a4f2c9e51783)) (q (w 0x30144834c4597fa 0x25d2602c9c301b6 0x31ac470497589be 0x20643ad82b1180a) (w 0x24ec56f890698af 0x24c4f288e118ae 0x2f645aa88d893cb 0x1bec15883111782))))) (q (q (q (q (w 0x20644f2850b0a0e 0x206450e8c450126 0x314c6254adf8126 0x279456f88e1129e) (w 0x310a4f2c2b10622 0x2b7e40c8a1d17fa 0x30141b98c0705e5 0x23843ad82b1120e)) (q (w 0x24c40c89e515be 0x2f0623383fc96ab 0x2b7c4708c6b16a9 0xa049c09313ca) (w 0x92c2c684810496 0x1c5404940038902 0xe8c1b2824a8e2b 0x1a1c27487408497))) (q (q (w 0xcfc3fb89f7162e 0x284428886750b1a 0x209c4468c410d46 0x2864049871510ba) (w 0x9dc425436597b2 0xc5e98c648747 0xe8c351400391c2 0x278c18f831d0d42)) (q (w 0x139c58b88070ec6 0xc1258925139e 0xe470833f0562 0xa125c2b117fd) (w 0x24c1b288e118d6 0x24e38f84cc8007 0xd961b986c31211 0xa1d1c7f11279)))) (q (q (q (w 0x170a1b2c31506ca 0xa2e1c2b10676 0x2fba38ac3150d86 0x1b1c4a5471f8bf2) (w 0x1a8c28386a10e3e 0x1d065c183c68e3f 0xbec17981cf0745 0x1c7c40c875b1212)) (q (w 0xac418a83650e2a 0xdcc48443658006 0x1c563c183c68747 0x28da38fc5791469) (w 0x1b0c471484b838a 0xd96001831506ca 0x29245ac8ba917f5 0xac442288a91272))) (q (q (w 0x1fc44188879067e 0x1a8c1588307172a 0xc1b283150d8e 0x279626b8498939f) (w 0x27dc16c8b170162 0x273c40c88170df6 0xd9419f82b1060e 0x2b7e43d8904939f)) (q (w 0x260a52bc33f14ad 0x126441780b10b86 0x12ca5aac4d709d2 0x2e0e37c87a10902) (w 0x2ea619181a5043d 0x22541ba83771705 0x1b1c3398adf0bfe 0x219443d86a30d3e))))))) (q (q (q (q (q (q (w 0x21c5e64adf90f6 0x2c5c26b824a9707 0x206440b86fb13ee 0xd9419f89cf15be) (w 0x2c5a125c003062a 0xdcc48249cf89ba 0x21c041853295bf 0x1bcc3d184b2979b)) (q (w 0x22a456f8c7e8f47 0x2e542858879108a 0x191256fc2b1060e 0xa442e787531652) (w 0x2b7c18388308ea7 0x1d4c5aa4adf8d8e 0x1a742878bfb1802 0x14a427584e9112a))) (q (q (w 0xb723a9c373105e 0x190a5aac0210046 0x24025e9c2910b9e 0x2d342e387f115d6) (w 0x21943a98b17101a 0x23a9c373120a 0x22a448282fb1902 0x628582b1108a)) (q (w 0x1404a85c3043d 0x87c0d282dc97df 0x2fbc08880510256 0x1ac37987430e2e) (w 0xc7435086010be6 0x1bec3b189e3063e 0x149c58b880d100e 0xcfc158889510ca)))) (q (q (q (w 0x2fbe28785110a16 0x25407089fb02b1 0x1d8c16c82f5063e 0x203440386fb0eb6) (w 0x2fbc17d8c850b1a 0xac456f87530002 0x144428586c7067e 0xc1b283150496)) (q (w 0x270440e8ba88003 0x206440b86fb0eca 0x1bd42ff87430d3e 0x248c2dc85cf1802) (w 0x137441a889b10d2 0x2c5c34384e909ce 0xc1c5ca8375067e 0x92e1838c390562))) (q (q (w 0x2c5c34384e71719 0x248a40ec33f0ea7 0x13a42738c010bfe 0x226c2738bcc93f7) (w 0x27ee27589fa95bf 0x14ca5cac37311f9 0x1c745fd8177088a 0x2dc24287230da2)) (q (w 0x2d541bb81af05ba 0x1a7c158833f0df6 0x2d544fd8b9518da 0xac419f880d0df6) (w 0x2b7c40389e30d3e 0x5de40e88110f66 0xdcc222c4e711f9 0x27ee2ff89048e3b))))) (q (q (q (q (w 0xa4410a81d903e5 0xc423583230bf2 0x1bac39785330222 0x1bf463b87130f2e) (w 0x2dc4fd8bfb0db6 0x6ac2e1871d172a 0xac40bb805100aa 0xdd41b98377067e)) (q (w 0x1d8c40686fb0e6a 0x2b7c40389e30d3e 0x5de40e88110f66 0x6bc16e848f186d) (w 0x5dc43488790b8e 0xcfc40686fb169a 0x1e8a0bbc81d0562 0xdd41bb89230bfe))) (q (q (w 0x11d418d42158d3e 0xdd41bb8673042a 0xac440686fb16aa 0x85640389e30d3e) (w 0x21c443a85470e3d 0xdc43c8a3d1596 0x2b7c0bb84dd042a 0x278c3d9869f0bde)) (q (w 0x2034403881115b6 0x5de19f824b103a 0x1c8a10aca3f05b1 0x1f441f9818d090a) (w 0x203437d8b55101e 0x142c05b81110646 0x2f42878bfb0e26 0x201c3b1833f06ee)))) (q (q (q (w 0x1912125c2b1162e 0x92c2e782910a56 0x203c594869d1402 0xcfc58b880d0df6) (w 0x21941b989050562 0x5dc22288fd112a 0x2a620bbc3730d8e 0x27dc3a9424b860e)) (q (w 0xc6e19f86a3102e 0x23f417d858d1905 0x31a21f9ca0f123a 0x11e462d8111034a) (w 0x257c3a1871718ea 0x1bec5aa806b0de6 0xc7413b831f101a 0x9de15888070ec6))) (q (q (w 0xcc01a82f910c9 0x225417d882c8b1b 0x278c350858d04ee 0x203440389f70eb6) (w 0x143c1f984e7162e 0xcfc158831b0a22 0x40bb86c7141e 0x61b28003062a)) (q (w 0x31020bbc809102d 0xcfc0bb42778002 0x17344fb875882ef 0x6040eb88d305f2) (w 0x151c33880ab00fe 0x236c1ea80db0e5e 0x128c25286fd11ba 0x144430085f30bf2)))))) (q (q (q (q (q (w 0x1a8c50886a10a0e 0x209c44682b102ee 0x1b1c46f40ab90ba 0xc18a82770156) (w 0x1b42000c00106ca 0x162a001c1af18e6 0x30b449a40ab831a 0x6bc16d80b11052)) (q (w 0x2abc4e841779456 0x14dc49f418189e2 0x9de4b38af5031b 0xc6e00084b112a1) (w 0x43429d853d0da9 0x60449a817715ea 0x312416d833d0162 0x2144158831b035e))) (q (q (w 0x289c4a98481110a 0xc2433a87f71456 0x5de000895111ca 0x5dc28381af04ed) (w 0xc2415886750fee 0x5de00088e512a2 0x60623484230c81 0x5dc13bc4ad1251)) (q (w 0x254c361800112a2 0x31c20bbc001062a 0x1ecc299431b867e 0x1b1c4a6436582e6) (w 0x239418d89511062 0x17bc53581f287e7 0xc43788bd30522 0x2dc37486d30af2)))) (q (q (q (w 0x24a41db8003017a 0x14ec29e80b10936 0xb7449f83b10a6a 0x2ca45758c370aae) (w 0x203c5a687350df6 0x6bc2e38687101a 0xfcc18386c7129a 0x5dc19f831b12a2)) (q (w 0x214444288b511ca 0xe18a82b10002 0x239a0bbc9bf11f1 0x141c4b388ef183a) (w 0x23e43fa89e302ee 0xc18a86c511e6 0x5de00188f517b6 0xc6e2a181c90ac5))) (q (q (w 0x5de001817711ed 0xfce40c8adb1479 0x1b0c0bb458b8d42 0x5de001831511ee) (w 0x239a2c6c24f0d0d 0x2fcc35145c386e6 0x259c47745cd8b86 0x239c5ec8bd7039e)) (q (w 0x23445c587f512e6 0x170c2e6850711ea 0x23ba2e6c00311f2 0x26ea36ac5f90fe2) (w 0x1ba651b85c7156e 0x2b6c5a687f111de 0x206436a881b1652 0x1a1a36ac5c30d46))))) (q (q (q (q (w 0x1b5446845cf8b9e 0xc47985cd11f2 0x170c2c5417782ee 0xf141e888ef0bf2) (w 0xd0c344458b8946 0x162a36ac4eb0b87 0x23e447981770a0e 0xc542e686c70006)) (q (w 0x5de1d88aa28007 0xc218ac53f0f35 0x1a822c5c6f90dce 0x6bc62a45cd8be6) (w 0x1c7e30086a08e3b 0x214323437586ea 0x1ef43904753810e 0x1e8e5238aca8f2f))) (q (q (w 0x17e449b48099546 0x2c9a40ec69f1596 0x27465a689bf835e 0x12ea0bbc1770929) (w 0x87a4fdc8070eee 0xb62500c1850482 0x11d425e4997932e 0x29ae1d88494947f)) (q (w 0x292254cc6150ad5 0x5401d4ab78a26 0x19bc5dc4adf8026 0x25fe29f897e964f) (w 0x26e25aac04507d5 0xad416c49b99796 0x9e417b4b8b8166 0x152c3d34ba985ea)))) (q (q (q (w 0x5ac0754bb98a92 0x28dc5898642979b 0x17e42e3827904de 0x2f4e26b84949627) (w 0x1fa23a3c7470525 0x934210826d026e 0x1a1434387530c86 0x15545218a370dd2)) (q (w 0x2b6c4fb8b291376 0x206440b881b169a 0x1ba62fc85370b8e 0x11345f7c395078d) (w 0x203c294868497e7 0x1e1c5f985550f7a 0x171c3a986410db6 0x1a8458981630a6e))) (q (q (w 0x1ba434f844d006e 0x12341dc4b138bf2 0xe5438a84210ef6 0x2d344fb85550d0a) (w 0x113458987e10fbe 0x1ba434f85370b8e 0x14a43204b138bf2 0x15843728adb0fc2)) (q (w 0x17e4374869f1626 0x1e6a372c5c70a6e 0x2982374c53d0566 0x151c6194a61868a) (w 0x2fce3cb85549627 0xb5a5fdc4190771 0x1bec2ab8bfd8cd2 0x1e5c4df4bff969a)))))))) (q (q (q (q (q (q (q (w 0x289c3ef47978a72 0x29ae5358554980b 0x301e13981890439 0x1dc24efc9df0ce9) (w 0x158c17b82f302be 0x73c3db89bd12e6 0x1dc6157853715d6 0x30b61988257066d)) (q (w 0x1552619c2590669 0x17a61cc80d169a 0xb921b4c36906d6 0x6c45614c4181a2) (w 0x312622d84d2988b 0x25e2625c7e7100d 0x1a1a62ac3b7076a 0x209416c4c57901a))) (q (q (w 0x31962738b16904b 0x214a634c0d5094d 0x1dd400e86e51692 0x2c33e85790afe) (w 0x1b2a429c00f001a 0x1ed2636c53b0a7a 0x34005885313d2 0x2d9c3f24853801e)) (q (w 0x31c60b6833296cf 0x6bc563cac70ce9 0x1eb42568b6698e7 0x8c42d5485390a6) (w 0x34005885296cf 0x2e84350400b801e 0xa7c145400d86f2 0x143c34f400f83be)))) (q (q (q (w 0xddc5ce48538bfe 0x2e7614182aa86ef 0xba263ac34d065d 0xd4c1974c7786c6) (w 0xc0c502867498f3 0x1db41a44a05839e 0x1af43564c7d8db2 0x32061cb83fa98ff)) (q (w 0x1db2641c4b10f39 0xcc2642c34b0db2 0x321e28584bd0206 0x1a122e7c3450b9d) (w 0x174461b8c898842 0xbd40b086a29917 0xe641dc416186f6 0x1be2647c559191b))) (q (q (w 0x17cc4d74c918c12 0x325611883369927 0x158264bc72f03ad 0x12841f34c99889a) (w 0x327619c83309937 0x1a2237bc0b70ded 0x11e43cd4c9f89c6 0x135c3424ca18576)) (q (w 0x1acc32686ae9947 0x5540ab86a2994b 0x18b428e86b282af 0x133423185a8994f) (w 0x19e636186789953 0x1b22655c6030d41 0x32b61c583870cb2 0x1a8a657c6e50039))))) (q (q (q (q (w 0x189c3564cb18a2a 0x151c3158b669967 0x6a415982da996b 0x25e60d38978996f) (w 0x313c2b14cb9835a 0x1fb44bc4cbb839a 0x6240eb47ed9376 0x25e62a385708313)) (q (w 0x1f925b5c00b16d5 0x2dcc33a4cbd895a 0xe325b9c2ff055e 0x320c3d64cbf8286) (w 0x330612a82349907 0x2bf60a58afd09fd 0x2c01d803f0955 0x4fe09f81228957))) (q (q (w 0x1042661c429081d 0x139c5b04cc5885a 0x1a145d3839909d2 0x1dc2663c9f70f36) (w 0x504199477185f6 0x2c4b74cc9829a 0x261e005898692df 0x269202fc00b00bd)) (q (w 0x2c4c549a58016 0x2a1e0058a869317 0x27e24f6c00b13d9 0x2c52049f98016) (w 0x2eae0058baa9483 0x2dc25c2c00b1709 0x2c5124b718016 0x20860058820944b)))) (q (q (q (w 0xf201fc00b007d 0x2c03b403d8016 0xee005803a80ef 0x2ef2039c00b00e5) (w 0x2c03a4bbd8016 0x2f3e0058bce80eb 0x223a5dfc00b177d 0x2c541488f8016)) (q (w 0x2fae0058bea9507 0x2fc25bac00b16e9 0x2c61e4bf18016 0x2b7e0058ade987b) (w 0x26e21b4c00b06d1 0x17c4478400b8016 0x54008879c9373 0x133a3cec88b0026))) (q (q (w 0x2664551488b9892 0x8c2ae49998cea 0x15dc2f6455d804a 0xeac2b4857103c6) (w 0x20841608b27085a 0x312616285470586 0x332e16182c516d5 0x199636282a90cc9)) (q (w 0x4c00880150fb1 0x18cc3564ccd912e 0x77c2b54ccf8d72 0x25bc1b5869499a3) (w 0x3942a5803c86d7 0x270c62e856f10be 0x11ec41d4cd387a2 0x10e40a6805e9077)))))) (q (q (q (q (q (w 0x1c7e137871e99ab 0x335e16382c90fb1 0xd5e1aa835700bd 0x244a66cc2330b61) (w 0x336e47d891b1816 0x1ee266ec5b70b1d 0xd9c4b74cdf86b2 0x338e154865c99c3)) (q (w 0x33962ac866905b5 0x134a673c0d10931 0x1b0c4594ce98242 0x33b62738b2099d7) (w 0x22ac33d86e519d5 0x2b6c2b04ceb968e 0x2a5e2e38a9699df 0x1a12678c79508d5))) (q (q (w 0x16f42ab4cf38ba2 0x33de090833499eb 0x190267cc40d0999 0x1a82221c44308a2) (w 0x1a2267dc60106f2 0x18f42d54cfd89da 0x19c211ac23519ff 0x3444494d018582)) (q (w 0x70a449c0b105b2 0x340e108820f0322 0x2df2682c32d0ce1 0x172c3764b7d839e) (w 0x34260c881be9a0f 0xb8a685c4dd1535 0x155c19c8d0d8346 0x343e2de8539154e)))) (q (q (q (w 0x22965718ceb1149 0x1552571c0190051 0x22945724ceb944e 0x2242588b0a95cb) (w 0x22bc572889d0116 0x2c3444e4ae5914a 0x2c2e45784ad0cea 0x2bfc4494d11914a)) (q (w 0x23404580890202 0xf442ba8b128113 0x225c15780889127 0x22bc256889d161a) (w 0x1b45728545114a 0x1fdc515807100de 0x9e45c4406d9a22 0x2bda037c60f0d42))) (q (q (w 0x1b645288af00da 0x1c629e81830aad 0xbda044c4e7152d 0xef424a4183855e) (w 0x225e1e183ee8a8b 0x1ce244ec01b0785 0x14dc53548a58d72 0x2b9635f86ac915f)) (q (w 0x171c3b84af78c2e 0x2bfe00b80d88ee3 0x258253dc7bd14f5 0x2c3603688b70d7e) (w 0x22aa688c2330b55 0x1d5c58548ab961a 0x23404583870672 0x22e45588b30b8e))))) (q (q (q (q (w 0x22a046ca3107cd 0x1b445b89610d72 0x1d5e1ac86988117 0x2d4a455c193037d) (w 0x2d2404548b393ce 0x27ba036c06d116e 0x9240f8408b838a 0xcfc34348b7849a)) (q (w 0x279e2878a4892c3 0x2ee05d82fd05b1 0xa24f7c33f1049 0xdcc5eb4a31802e) (w 0x223e009888e9617 0x4400a80131041 0x1dd239bc73700da 0x1b40098011002a))) (q (q (w 0x2c362a38bb89043 0x33025dcc0a91799 0xa146124bcd8326 0x2ae12280aa984b) (w 0x25e2122c39717f5 0x153c66c4bfb8c4e 0x2af629f8abc9983 0x33725ddc4631775)) (q (w 0x20f46104cd98a72 0x20561d488149843 0x3052639c30918e5 0x1a6c0004c15806a) (w 0x32e60118cb88003 0xa66ec69b0005 0x16c2804d1383d2 0x1f431b44fd89fa)))) (q (q (q (w 0x4f402f45018c6a 0x1704622463580da 0x25ee2c4897a8c6f 0x3372000c2cd0001) (w 0xb346894c4583d2 0x344e540868499bb 0xa24447c06d111d 0x345e022820e9a2b)) (q (w 0xf0a68cc0450421 0x346e1f583ed085e 0x4c00a80110f69 0x18bc3564d1d80da) (w 0x148431686aa9a3f 0x319e6338af89a43 0x1412691c0e70949 0x13542668141086a))) (q (q (w 0x109c0474d259522 0x10c4282445388a6 0x114c26a84cd0282 0x39406c81009a4f) (w 0x23cc4dc88ee9a53 0x34ae29b85549373 0x2b7e036801115bd 0x1412696c0a90245)) (q (w 0x5040914d2f80b2 0x2352698c4d5099a 0x312c3424d33835e 0x34d621584109897) (w 0x34de47482b711cd 0x2a52443c539110d 0x1a7c25d827d0896 0x34e64f187770d46))))))) (q (q (q (q (q (q (w 0x25d41a1852f0dfd 0x26dc1fd810d016a 0x1cf43c58c5b0d9e 0x119c1358b8312be) (w 0x190c1da81850482 0x2a5c55485570c82 0x2d3440885bd0a72 0x201c3bb8b29101a)) (q (w 0x203c3e889af1356 0x26aa120c4e71536 0x2c1454d452f87e2 0x1e6c40b86a68dff) (w 0x2ba5c1c3731553 0x83262dc0e9023a 0x84c2c84d3b83ba 0x215609588549a7b))) (q (q (w 0x23ca69fc09f021d 0xc4744d418dca 0xdcc15b82f89a87 0x351e40b89689a8b) (w 0x19026a4c0e900e5 0xc144734d4b88ce 0x120e24185589a9b 0x128a68bc5831a2d)) (q (w 0x20244784d4f879a 0x354e08c83349aa3 0x1aca696c16b1a59 0xb1c3d24d558c66) (w 0x15f44e44d578592 0x6c20482369393 0x11641d5840e9ab3 0x3576363867e9ab7)))) (q (q (q (w 0x357e03686c317d5 0xdae036836b0d21 0x13d427b83691879 0x2b745c44d6180da) (w 0x78a352c6a51ac7 0x1be45164d658512 0x113c0af82490266 0x32ec0f882d705b6)) (q (w 0x2e242b282f305ee 0x26f44b986e30eaa 0x6bc2ac87b70f7e 0x57e17d81cf0a6e) (w 0x1334371c1411a59 0x28b622e84d513ba 0x2756036801513a9 0x359e036896f0b55))) (q (q (w 0x215a6b4c4e71535 0x98c1754d6b819a 0x2c6204d6d84ca 0x1b41ab400b80da) (w 0x1b45b885ea86af 0x147428f8b5c8bd7 0x5438c4b5d80da 0x98c174471980da)) (q (w 0x35c613081c29adf 0xea67ac53919e9 0x17a6b9c2e7036e 0x35d603684f309de) (w 0xb5a6bbc3cf0add 0x35e60d889bb04a2 0x25926bdc6b91675 0x31f24b2c47708f2))))) (q (q (q (q (w 0x1b44b74d7d84a2 0x261e036898692df 0x10a02fc06d00bd 0x1b44d2404380da) (w 0x26ce03689b2934b 0x2a1a4c5c06d1315 0x1b44f64a8780da 0x27e603689f893db)) (q (w 0x2a3a520c06d1481 0x1b45d54a8f80da 0x2e160368b849757 0x525b8c06d16e1) (w 0x1b4008401580da 0x4e03680128023 0x2f3a5dec06d1779 0x1b45df4bcf80da))) (q (q (w 0x2a0e0368a82977f 0x2dd25f5c06d17d5 0x1b45f84b7580da 0x30f60368c3c97e3) (w 0x33521b4c06d06d1 0x1b46704cd580da 0x3386062849880db 0x16c4143861913a9)) (q (w 0x153c03f49d58b52 0x424eac9d50a9a 0x2f626bfc6190c36 0x89c1974d8185ce) (w 0x34b454584a49b07 0x361624c8ce1019e 0x2a563508a111529 0x17a6c3c3f51309)))) (q (q (q (w 0x17a6c4c35d06b6 0x4a6c5c351069e 0x28544ed422f845e 0x363e2e387c49b1b) (w 0x1bbc39183170b21 0xda218bc819102e 0x1a5434885e18bc2 0x364e0db82e29b23)) (q (w 0x2ad26cac6c317e1 0xda236fc6030dbe 0x1784349869109f2 0xd6c36645e1951e) (w 0x464202805e951f 0x17a6cbc4cf099a 0x126424a8149086e 0xd841af805e9b33))) (q (q (w 0x1964329826686bf 0x32463058c909b37 0xe2c151814700bd 0x175c11b4d9d8712) (w 0xcc413f82c70556 0x97c02f81411992 0x367e36183890872 0xbaa140c2810555)) (q (w 0x15f42b742ab837e 0x368e4fb87c49b43 0x36962a585490075 0xf541eb8011007d) (w 0x36a669e832e9b4f 0x2b7a6d5c72b0de1 0x2b7a6d6c61f0c42 0x15c26d7c62b0c52)))))) (q (q (q (q (q (w 0x543d54db19b4a 0xf542b84db38022 0x36de1ea803e9b6b 0x81a6bbc6311aed) (w 0x211c0144db9853e 0xcfc5c940298936 0x36f6290888e9b77 0x334a6dfc0e5015d)) (q (w 0x148456f4cd38aea 0x37064b389c30a46 0x36826dec5231b79 0x4245fc4da187a2) (w 0x370e0738ade97f3 0xb9a6e2c1bb05d5 0x189c3594dc78cde 0x372e21a835e9b93))) (q (q (w 0x34ea6e6c42b1981 0x109c1d74d3b836e 0x134a6e7c3bb07d2 0x83a6e8c88b16ae) (w 0xe3a6e9c2a90aee 0x14fc6334dd5853e 0x36ce0098db298cf 0x375e1b7837112bd)) (q (w 0x2e244f0c9e10ce9 0x354e1ab8d529bb3 0x376e02f84051779 0x235a3cec4b10f39) (w 0x20244914ddd937e 0x25126efc9291242 0x37864a589531012 0x19c26f1c3530d31)))) (q (q (q (w 0xa8c1334de58a96 0x37a629c8c729bcf 0x250446f894911e6 0x37b616386709bd7) (w 0x254c4a286df1279 0x24e436f89409bdf 0x1dc44854df1929a 0x2214472893f11f2)) (q (w 0x73c3524df3916a 0x57e157815e9beb 0x24f4471890911ee 0x1b7a6fbc8811162) (w 0x31cc47c4df9839e 0x254c4a888e515da 0x202e40589429bf7 0x253c6558a4712f5))) (q (q (w 0x31ca6fec9431276 0x152c6f64dff8b7a 0x250c443894e9bdb 0x23c40d788dc9c03) (w 0x128a701c55912f6 0xd7c1714e0587b2 0x38264f686989c0f 0x247a705c53f1409)) (q (w 0x158a706c9210a7e 0x66c3384e0f8a7e 0x2a8c4a24e118ae2 0x29561588a549c27) (w 0x252a70ac87f0aa9 0x385670a8e139c26 0x246270bc003122d 0x4f40914e198006))))) (q (q (q (q (w 0x387637289149c37 0x3864001891b1222 0x1a8c33a89509c3f 0x1edc3de89e30ffa) (w 0x37f66fe89509c43 0x388e0018bdb122d 0x73c3db89bd12fd 0x251c4a6890b1512)) (q (w 0x38964728953127e 0x252a713cadd1815 0x38a643f89450b6e 0x1a8c40c8b4d1c29) (w 0x68270acb5b1c4a 0x12c44674e25845a 0x38b617f89989c57 0x38be4a3894d1216))) (q (q (w 0x254a718c1b904cd 0x12b44934e339512 0x38de37289489c6b 0x252a71cc87f0d0d) (w 0x402550c9451542 0x38ee0548bb91c36 0x36c625380a91b61 0x1a6271ec0a71c35)) (q (w 0x35a44a74e3f827e 0xf0a720c9251286 0x208e00a80111046 0x3802721c4ad1219) (w 0x1a8c40c8a1d0cea 0x24a2700ce211c66 0x73c4bf4e21981e 0x391e008801c9c8b)))) (q (q (q (w 0x134c724c12116d5 0x39360e082669c97 0x1262727c5170029 0x266448a4e519c7a) (w 0x24f2729c913122e 0x2daa72ac9450c06 0x145c72bc0150022 0x242c17f88f89cb3)) (q (w 0x25246dd88f49cb7 0x36ee48b8943129e 0x1da72ecd3311d1 0x1a9a72fcb57074e) (w 0x16e448a46a78c06 0xd7c1744e619226 0x311662288e29cc7 0x23e2268cd2d09a1))) (q (q (w 0x311448c4c5f98be 0x244466d88d4988b 0x24f460588e299b7 0x2bc2732c9451212) (w 0x396c33a4af1858a 0x116c6744e6792a2 0x397c2664e698022 0x208c2694e6b9322)) (q (w 0x38dc49d48239522 0x133a71bc951129e 0x2ecc0084e519ca2 0x15fc2bc863c9767) (w 0x39be4c884aa9cdb 0xba2738cdf31299 0x1a145504e7386ae 0x252273aca2713ee)))))))))) (q (q (q (q (q (w 0x39d273bc94f152e 0x14647024e759c52 0x39ee1af82e49cf3 0xb9a73ec87300e5) (w 0x68403a4e7f858a 0x23cc59088f09d03 0x145c0094e83962e 0x3a0c73086849d0b)) (q (w 0x3a0e001891a9cc3 0xb8c17582c501ad 0x16a4231863c9d0f 0xb047394e89898a) (w 0x3a2e28c84a29ce7 0x70272cc0131cb1 0xb1c5b54e8d858e 0x3a463388e8f8592))) (q (q (w 0x2c664a68b1912a5 0x39da749c22b0b61 0x3a3273bc9430a72 0x2d6c61c4e8d8582) (w 0x24e430189409d2b 0x17e42f989369d2f 0x12b44904e979d2e 0x2d5a74dc9431d33)) (q (w 0x13347288e9d80f6 0x3a8615086609d3f 0x23da751c4f10059 0xdcc6fe4ea5835e) (w 0x220a6fec917120e 0x244a753c903178a 0x180c4b44887910e 0x246449e89451212)))) (q (q (q (w 0x38cc4ad8a9a9d53 0x221a719c94712a6 0x2462443cea706e6 0x221c35143a38746) (w 0x1fd451389e31d52 0x12bc4924ea78fee 0x19d2756c8cb1d57 0x37f47538eaf9792)) (q (w 0x37f471589509bfb 0x37ec67382769bfb 0x34b42534eb192a2 0x2a44269805b1d67) (w 0x3ade0168eb58786 0x2a2c69680a701f9 0xf0c548805b09a6 0xec42838dfd005a))) (q (q (w 0x38cc26b8eb09d73 0x3f4161803a9d63 0x388c068800b0ff6 0x3ae41e08eb11d4e) (w 0x15d42c18b5b1bfa 0x141c73c83b107c6 0x289c443400b9c0a 0x380433a83a30fee)) (q (w 0x21ec52388829bfb 0x250c4a789070b7a 0x3a7c5484e01922e 0x5b471e4e23899a) (w 0x3ac66e888291d4f 0x134c02d83d91d65 0x388c75883c31522 0x34da005c00b1d46))))) (q (q (q (w 0x38f41744b6596ca 0x388e61780729a6f 0x3ae62668ea709a5 0x134a4ecc9d90ce9) (w 0x388c02f4eb39d66 0x3aee08a811d1c47 0x16c275eceb90931 0x16aa75fc54f0452)) (q (w 0x2daa760c54f045e 0x3b0e25380a5814a 0x126475c840b1d82 0x3ad600583d91d6a) (w 0x141c51483031999 0x1fc3d688231ca2 0x35fc30c80131b66 0x2c75a85ef0c36))) (q (q (w 0xcfc19148239cf2 0x208e2c18822999b 0x23a4488830913b1 0xc48b88d51cba) (w 0x34c0658e2293b3 0x39e41d8849913b2 0x15d420285831522 0x35fe00588230126)) (q (w 0xd7c02f8e3100e5 0x276424c80d30196 0x15d46bf864f0b4a 0x24c2028a910b06) (w 0x39e400583b11046 0xb4b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,92367500042293),(1,139650057699387),(4,15089733908562725355524),(5,614091105900306083376734421178),(6,115463853326510728799469615),(7,1071983716652630185),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(19,106663500726409),(20,959374484850278546),(21,12080996517),(22,121510263562434),(23,106663500726279),(24,17716936713),(28,106663500726289),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,11275534473),(35,981897980142665818),(43,15089778950057228369924),(47,13691617436),(53,14942214005766452543494),(54,139104127639741),(55,1720571878760570927),(56,195720317820963),(57,106663500832914),(58,106664373272722),(59,113812473921682),(63,873790697559441448),(68,563012082405646404),(69,1044962122310475815),(70,108206535583824275447799906),(71,131955422773452),(73,120960977551519),(81,127242468005662085500534803),(82,106663500767381),(85,1342132618984276011),(86,128658296758419),(93,93090424327065194845323289),(95,10182981046451145187346),(106,98416895131799),(107,954848893111279762),(108,954862087519248530),(112,1252017190694215698),(117,86871620378770),(156,124522753891449939326877716),(159,851282594758877330),(171,210015244001311),(172,1270064574820999191),(175,2515273827054778924394453972156422),(176,115463853326510728799469599),(179,116560783286356),(187,1603402427918065771),(191,122606352302232),(192,1657386792661917765),(193,11437233557519181594646),(196,10847144907794861588519),(198,139653412798563),(199,128451984121095870547787811),(217,10773132750418941878306),(222,98967523492005),(223,94569275629730),(224,98967322140834),(225,98967590576290),(234,10846928735012546469922),(235,10847144907794660253730),(236,10847144912193109418018),(241,95668787273890),(242,126455112851618),(243,126455515504802),(266,14056689230934203318292),(279,1058459173606678686),(282,345766766418777594156807548149522566054050),(288,2535581008154745324392071835992068),(290,178126521458757),(293,93090424327064095132295193),(315,139652204839033),(320,1080961228892078247),(327,500914421684394344904658361086213282119684),(329,1369121227842879528),(330,1369155862660497452),(331,1369155862660481064),(341,6936791017816621072532),(394,1878059875398467634),(395,948295319537619351837998555195),(397,1612349146650714147),(427,112162871140533),(431,13691756725),(434,1932132757136965712),(436,139101912670389),(437,1153060608600146101),(442,1720444884227678255),(443,210015244214303),(461,1878046129221296178),(465,1135009369202589759),(470,1044959922079948936),(476,1459212463857246274),(481,116561924366530),(483,179225630400578),(505,1724948483855409222),(523,1657421977235603536),(545,1657386792527847503),(546,116556621914166),(553,16107839691),(565,1513271052884099148),(569,139104932954299),(575,14757800629119163580434),(577,1603335349118591012),(581,881506398395621404264207106084),(597,122058811130002),(616,67103500542403732950974615),(638,138553297944788),(640,1144046262788374758),(663,1630414673927848043),(674,14765695171),(686,23891640325),(709,23575750718061234219982854),(710,1711436581904424997),(722,5030634340139770349345217422311610),(726,846779546229645477),(737,1711436584052023325),(738,517250301749835605489713145393023891324932),(742,1720444884228071486),(743,1711436585461260333),(752,1153060609002741941),(754,138554573168874),(755,210021687222382),(757,72544293987532511945261228),(782,140754603090151),(785,9445881516150992003248),(794,112161730027669),(795,195720250826797),(811,1622111),(817,9445818460807802511536),(818,9335137998565172445353),(822,237501088940082),(828,16980582632),(831,140754200436905),(850,4685968447312394436646),(851,14093884488297558556734),(864,16980582641),(869,14351864145614343290884),(870,1058449279075893421),(871,14499438098204019703812),(872,1769969080590188548),(873,14647012050793696116740),(874,208915598368797),(875,14942159955973048942596),(876,14794631044877875544068),(877,15089787958356128956422),(878,4612194985665668808784),(879,572015983461122086),(880,19932323896),(881,121508518387863),(882,69827377897575),(884,229253677752355),(885,3252489),(886,14315015698961427202052),(887,3416427),(888,14610163604140780027908),(889,14794640053176776130566),(890,14942204997467551956996),(891,1072081766720310875290756890643),(892,14351918195407746891782),(893,3449141),(894,14610172612439680614406),(895,4686036005155968368732),(896,124825206662251983023669283),(897,12550840484),(898,130869835760325128897200163),(899,126034132481866612198375459),(900,3252501),(903,3456766604104390090580079209756419800803966982),(904,3186971),(905,3219739),(906,215509514117186),(908,9150512897751291936888),(909,14351972259497553444882),(910,1333096279584350225),(911,1720444884227596335),(912,233103042428978),(913,231453774987314),(914,235302065684530),(915,3514715),(916,3219749),(917,3252517),(919,3252519),(922,3449129),(923,8781695141208057561246),(924,140754468700341),(925,3186987),(926,3219755),(928,213860246675522),(931,1765437995051483176),(932,1597590),(935,1058449279075893411),(936,8744815157811736830106),(937,202317723713553),(938,3547445),(939,1139540462862295221),(941,3449143),(943,3547447),(945,3383611),(946,3416379),(947,50516668086735676796662677470999511064),(952,2535581006037317224051904484605958),(954,1035934577795940454),(955,3383643),(957,3219781),(958,3252549),(960,1720444883825385566),(962,3252551),(964,3187019),(965,3219787),(967,3318091),(971,4169446090902021226537),(972,3416411),(973,229254751731762),(974,927837191354384505),(975,3449173),(977,1607854893543809118),(978,873797294629208116),(979,1053948976305422442),(981,1144020968852832382),(982,1116999371088609400),(985,3514721),(986,1135013769598091388),(988,103366643851434),(989,563016481458839608),(990,3481957),(992,210020009500782),(994,208915598770267),(995,11363577187812761837597),(997,3383659),(998,92919471218836),(1000,3481963),(1002,3187055),(1004,106663500726326),(1006,210015244632135),(1009,92919471218838),(1010,954869784503271508),(1011,227055728476210),(1012,188181697009966716149051817988),(1013,1085495069048856744),(1014,484580037162635844347011856612615077806084),(1015,1071985919098699949),(1016,2040039),(1017,815249400364548244),(1020,1720444883825385563),(1021,117110136438931),(1025,130306423758996),(1026,9298240007366606422164),(1028,572019282264440900),(1029,9150639029325103300719),(1033,38387564232380472663433271),(1034,76171182144862936817508547),(1038,14094366441079263076446),(1040,1035941175671111782),(1042,37782916629923850497703956),(1044,139102919499924),(1046,15348263060567642005554),(1048,4612194957624632320041),(1051,32519827679035182930103067644340899849279394332676),(1053,14647124667723489001476),(1055,8781713157805590323373),(1057,15168086163),(1059,14295793821),(1061,1612380484343308391),(1063,1135026967160651972),(1065,210015244656719),(1066,144292685089085652270550895188233391587332),(1067,846776247292067988),(1069,12617949347),(1071,1071984270166769859),(1073,959381083128357000),(1075,959381083598143624),(1077,15772180658),(1079,15168086179),(1081,15772065955),(1083,13209012797536503578694),(1085,1720444882952609847),(1087,131957099831405),(1089,195720318378052),(1091,107603031859667850687447103),(1093,120960977592474),(1095,113261375971486),(1097,16175161575),(1099,8560244127685135581320),(1102,116561924366499),(1104,2515296122368746694291070814126084),(1106,140204712886453),(1109,94569476980901),(1111,1603402427918024807),(1113,13171245517045613633572),(1115,10920747242002669969446),(1120,103366643736739),(1194,117111143178393),(1195,117111143178387),(1196,1071986469458452675),(1197,3121509),(1198,563016481458847800),(1199,14462598659850004201478),(1200,1711436585125765173),(1201,1582191371073917402547305542893572),(1202,2089298664070889265111775794298884),(1203,1892574),(1204,1720444884026351671),(1205,12550840474),(1206,1148538865957069002),(1207,139104127639708),(1208,2761035),(1209,3383607),(1210,12765570287405265018909),(1211,11437553315291949621270),(1212,1071985919434211494),(1213,1603407919570575428),(1214,1062978719374139562),(1215,1612350796187099174),(1216,1711436585461702747),(1217,14499483139698522718212),(1218,1582216129875072045039775274549252),(1219,8781708649255677542556),(1220,116560313409685),(1221,139103053766828),(1222,15772475570),(1223,93695551328666912121307177),(1224,999920078253678739),(1225,86321931649160),(1226,3481959),(1227,13909115278344526905364),(1228,544997684500004920),(1229,1148557009375445199),(1230,1053958868621434964),(1231,846779546028318874),(1232,8191345281054270775475),(1233,13355938164155175510058),(1234,130305752391836),(1235,1630363545428901930),(1236,3121515),(1237,1630371791967707210),(1238,1085496718316355754),(1239,1630365194897940522),(1240,1071985917487964323),(1241,1148549312122773662),(1242,2711877),(1243,1342104578082299938),(1244,8855491124149307170868),(1245,195720318345252),(1246,3383655),(1247,1603343596931948585),(1248,11363757331797856657444),(1249,1892502),(1250,140754468831413),(1251,140204713017525),(1252,127008760996006),(1253,4685954936513512489010),(1254,195718640336932),(1255,1711436583984914485),(1256,1896077572711030825),(1257,140204713017564),(1258,596758434229790089760484769832),(1259,195719982514212),(1260,76775940166519693489012804),(1261,208915598630972),(1262,140202431004822),(1263,24764162104),(1264,24093073464),(1265,3383679),(1266,14295400541),(1267,210015244574799),(1268,2072825),(1269,4464364296557258113044),(1270,16980213949),(1271,37782916625420250870333460),(1272,120409812099222),(1273,210015244476478),(1274,4058747612061388652585),(1275,3416445),(1276,16980517077),(1277,14056842373115293614154),(1278,120960574922947),(1279,129207314800794),(1280,1342130966160039973),(1281,3481897),(1282,4464607518428148195369),(1283,1724940787072729136),(1284,139100771754138),(1285,140753662976160),(1286,1603350194404778020),(1287,4686035994707587719221),(1288,210015244378174),(1289,2039977),(1290,25569468472),(1291,544992184458739750),(1292,25703686200),(1293,572023679438274616),(1294,3449209),(1295,14765695181),(1296,17181909233),(1297,197370860912702),(1298,1153060609002537121),(1299,3416421),(1300,572023680512278584),(1301,3416373),(1302,77077839544019370745839802),(1303,210015244394575),(1304,810737553594581141),(1305,16712081639),(1306,130857454854370),(1307,1612358493171146790),(1308,196819494158374),(1309,196819964190790),(1310,1612358493171146822),(1311,12765570287955625025562),(1312,139104396091548),(1313,23891599365),(1314,37782326334113491792052260),(1315,3137893),(1316,1720444883556876367),(1317,986391134678106259),(1318,11363446581224343371796),(1319,197370726719580),(1320,23892639749),(1321,8781713157803040268458),(1322,11585118262331840045082),(1323,1711436585461309493),(1324,193137688850243785514731831302),(1325,495455339551440964),(1326,2924855),(1327,230905831325788),(1328,208915598319661),(1329,210564866211932),(1330,130857656189159),(1331,27918278712),(1332,3969705527225974520862308460256260747385946116),(1333,1603402427918024802),(1334,128651249950725),(1335,1076430138050854968),(1336,14899863702),(1337,8560077473055761522824),(1338,990909028090732696),(1339,16711999657),(1340,140753663131817),(1341,23958855736),(1342,139100369076372),(1343,1153024870512320663),(1344,119860995530845),(1345,140754468831451),(1346,140754468700317),(1347,16980517083),(1348,13135225823437870047300),(1349,1004404981955256466),(1350,109411956125732189210689610),(1351,1139539910891815085),(1352,14228742341),(1353,470968576149796767899684002923542193684484),(1354,63473212942080005790860637184259653638),(1355,563012082405703748),(1356,8892389116999288766630),(1357,208915598762076),(1358,7343049350197241128486661276581930),(1359,11437260579666835972118),(1360,107603696185707707914534980),(1361,195720653922372),(1362,38387453335714659312222246),(1363,208915598762044),(1364,38387453497865138430525490),(1365,14094393464876050399291),(1366,15772041379),(1367,120960574455877),(1368,208915598770261),(1369,120960977551455),(1370,1612358492768493606),(1371,1720444883556851791),(1372,11437260581316170539030),(1373,196271215042620),(1374,1612358492768493638),(1375,210563725279268),(1376,70730351788226115544826010),(1377,195720318378020),(1378,229255422951460),(1379,544994935116857380),(1380,202317723713613),(1381,1720444884228071518),(1382,1612420071593664610),(1383,14228070454),(1384,114362363740231),(1385,208915598368813),(1386,128658297348243),(1387,1612349146650828835),(1388,1818819),(1389,3449191),(1390,3137895),(1391,113261375897751),(1392,13208364209366475661353),(1393,878300893853974677),(1394,17114734830),(1395,195728975347780),(1396,8818602137952718307482),(1397,1603340847884443689),(1398,1144042956669296749),(1399,14351949740946371952644),(1400,959370086870974611),(1401,17181958255),(1402,126038375449184045097173028),(1403,17114734827),(1404,1612350796187099206),(1405,1117024664621211816),(1406,66801195250985285234892936),(1407,954862087989067925),(1408,563016480049299512),(1409,563016481123303480),(1410,209465488818270),(1411,4686036005156035477596),(1412,210564866080828),(1413,11437553315291949621286),(1414,127008827916394),(1415,103366643851418),(1416,5152326321881675633144491138433198),(1417,1085496718383702214),(1418,3121511),(1419,1711436584052023349),(1420,107603770026730496950288452),(1421,71335294326897291684176051),(1422,70730351788226115544768659),(1423,14295793685),(1424,1711436585461702748),(1425,17114833118),(1426,4685896365526550503446),(1427,71939757146614470708412578),(1428,3481969),(1429,13208440776058034995270),(1430,4685981958111276711986),(1431,12175328514744127152194),(1432,1818695),(1433,1612410719772139618),(1434,207266465562718),(1435,14027448518),(1436,140204713033950),(1437,140754468831419),(1438,837767947586076827),(1439,8670992143371883397274),(1440,1657393389933281360),(1441,70730351788226115544473747),(1442,959370086871089299),(1443,2040049),(1444,2089209),(1445,17114800350),(1446,3449189),(1447,1603350194404778052),(1448,195724143591527),(1449,11363464597822077575204),(1450,1044943978355826841),(1451,128656686538949),(1452,32644797429120939409686569),(1453,15705358435),(1454,9408956492909703970936),(1455,17181958303),(1456,207996898736464508075831853060),(1457,140754468700347),(1458,12483723315),(1459,8781713157805590405295),(1460,17114800369),(1461,13020446866),(1462,1878054926790860850),(1463,1458275),(1464,139103053717676),(1465,544968543952085028),(1466,1153060607727730907),(1467,93095405637018588191014948),(1468,131957302050973),(1469,11585127268431583174682),(1470,15532653962653879164969),(1471,107606351922296704683245572),(1472,4612194985665668710460),(1473,314470019054511214022663528498),(1474,8781708649255543390378),(1475,9445818464106941358256),(1476,196819964190758),(1477,11363464596172608577555),(1478,1080980467190964308),(1479,8670987641972017627331),(1480,116558434082900),(1481,1711436585461702716),(1482,954832945628569659),(1483,107761266991175),(1484,10805797016),(1485,17114710235),(1486,1080995314088116392),(1487,210015244181535),(1488,11437481256048577101871),(1489,1062978720179642575),(1490,1711436584051974173),(1491,208915598319645),(1492,11437233557518980341782),(1493,132507057873052),(1494,1004406083547447455),(1495,1153024870512304281),(1496,1153060609002922172),(1497,71032583247640517277892755),(1498,1017936125225369795),(1499,1085498367583994054),(1500,10403119255),(1501,8670987650768714547362),(1502,8892402629447102578844),(1503,72846562340430663319314588),(1504,99740549559793661095010370),(1505,1144034160576274525),(1506,128651249950774),(1507,990912327766794394),(1508,92369178271801),(1509,117110136520861),(1510,102266259726501),(1511,8781708649255543390371),(1512,127558315794568),(1513,14295793757),(1514,8781713157803979694253),(1515,11437260581316170539046),(1516,98967321780281),(1517,206720266993785),(1518,98966248038452),(1519,229255087276082),(1520,12212041833064035303428),(1521,126458065084500),(1522,188180185373013794954013704196),(1523,210563054059570),(1524,38387010757986372278476850),(1525,140754468823259),(1526,37726237701609613682603340368872850858710633857028),(1527,179225630400581),(1528,140754468823253),(1529,486442641329258546),(1530,1603350193733214249),(1531,1703910586891928834940339568640004),(1532,15121510078609214046209153087049875460),(1533,1148547113099509926),(1534,11363640238757300838436),(1535,15532644931812305838116),(1536,21103076649220553042591711637287256068),(1537,119860995498074),(1538,3023205),(1539,1342104577746755623),(1540,12212086874558538317828),(1541,13208440772759499759657),(1542,2679109),(1543,139654620758101),(1544,1144041864204927194),(1545,4686017989107923009592),(1546,2089281327771039405301756061679620),(1547,1878054926790713394),(1548,1878059874593038386),(1549,126038375449184045097173033),(1550,14093884491596093153335),(1551,9445818464107209818285),(1552,569483248557709473859642834972),(1553,122060421251162),(1554,102266125508775),(1555,6641584541099946262622),(1556,1153060607122931818),(1557,1892375),(1558,102816283992218),(1559,1071986469458256035),(1560,14093884491596361588791),(1561,8744603470484557111450),(1562,196271215050812),(1563,1603340845535633449),(1564,209464213651524),(1565,128657827389637),(1566,1153060608599883932),(1567,1896074272699867186),(1568,959370086871089305),(1569,116559507824680),(1570,9297996781647626756220),(1571,12987016786332638355488),(1572,5111756551216446610158013136617644),(1573,4612172461069388365874),(1574,98966449619093),(1575,10920972421984172711972),(1576,136355146301539),(1577,1116962534629826619),(1578,1724175665335251888982071854546948),(1579,230905831325756),(1580,10920724722354997215240),(1581,986386185600532627),(1582,132507124949218),(1583,9372026982009962094644),(1584,8855473082259450224692),(1585,128654940856372),(1586,1711436583582261301),(1587,4169446102448839639090),(1588,108863664930968),(1589,1116958682111189033),(1590,1751954682080706564),(1591,90069069184355891866329122),(1592,1004406083547381919),(1593,544994935116832809),(1594,102816485359786),(1595,1139510223473770644),(1596,139100771729578),(1597,1801489334609272867),(1598,188185324230183448801647394820),(1599,17114800366),(1600,12175256455500821782597),(1601,1116999371088658578),(1602,307032101584110996091390001156),(1603,856711333598889031927612530770),(1604,1711436585125912645),(1605,14021128846211247677481),(1606,1459212464327065669),(1607,107606351877260708879630372),(1608,117572721930475793989894150),(1609,1630372891680661546),(1610,1058448728716075162),(1611,14647174186978827886626),(1612,13208364209366475989071),(1613,1004417079267483784),(1614,102816283836477),(1615,1711436583985127484),(1616,1878054926387961875),(1617,208922041360492),(1618,140203907686622),(1619,140203504918735),(1620,71335294344912241560248522),(1621,1720444883825385534),(1622,9372081032905629335712),(1623,72542707243241762295095399),(1624,1720444882751307807),(1625,140754603040999),(1626,1062978720179380399),(1627,1387139475112747028),(1628,188186834760201105790816354310),(1629,886454532439454422123831173156),(1630,954869784503271545),(1631,1153024870512304277),(1632,1062978718233223331),(1633,981897982089142466),(1634,1067481768373346498),(1635,69288544848913866048026034659427221508),(1636,121508585619613),(1637,13020602547),(1638,94905288791508336031121434),(1639,140204712976559),(1640,8781695141208057569449),(1641,132507124949145),(1642,130306960498860),(1643,106665178718262),(1644,1630365194897940554),(1645,108208232855467524713939002),(1646,139641936584745),(1647,139100771754154),(1648,120960574496915),(1649,9445818464107210014889),(1650,107605761446326966176481300),(1651,120960574726297),(1652,990912328102273171),(1653,229255422951492),(1654,1711436585461702741),(1655,1896075923175522374),(1656,1765472632016846924),(1657,208915598639181),(1658,195721459228708),(1659,8080520683831013228691),(1660,1058467972988494019),(1661,1720444884227645487),(1662,1711436583582269469),(1663,5152326321881675633144491138203818),(1664,15168135349),(1665,8560099994902725992584),(1666,124257364697243),(1667,117269973957713831009583108),(1668,94569275646117),(1669,208915598762075),(1670,103366241173541),(1671,14021128877004351840363),(1672,8781713157805590405283),(1673,1711487719396319340),(1674,131405465313438),(1675,1085464278562291865),(1676,1044931881915941017),(1677,1044951675071643784),(1678,1135020367473262716),(1679,140754603040943),(1680,140754603040975),(1681,14899470489),(1682,1135029166586626245),(1683,9298239999120672194769),(1684,64079709988103594253148296),(1685,195720318345284),(1686,102265051635863),(1687,1135028616360984749),(1688,8191340768108593004690),(1689,837761893560393765),(1690,1053963822665654466),(1691,56826376525932391260471451),(1692,4605276765550311644441555680910001317462802438),(1693,8560329681232299581576),(1694,13356212885382383886434),(1695,10404224894390134603803),(1696,8855247873140889280564),(1697,1144016572014460980),(1698,11437553315291882373142),(1699,1873567271356948535),(1700,106663500832919),(1701,1657386792662171727),(1702,810714457205800985),(1703,1818831),(1704,70728801847341623550705716),(1705,66196215737755668879589533),(1706,140203236507823),(1707,873801144128135220),(1708,7637866384454172639403),(1709,119860459299015),(1710,16712081577),(1711,139104932946139),(1712,9445872505652464279733),(1713,210563859537958),(1714,131402915176610),(1715,9335124487216131555484),(1716,208915598762069),(1717,6936791017816621031577),(1718,130304276013204),(1719,8744603467186022228116),(1720,103915929772194),(1721,58639580774397850370080914),(1722,121510733455532),(1723,1148545463832141990),(1724,107605761603952953134563373),(1725,140204713017531),(1726,269893900405549592242462785540),(1728,6567797585147885199417),(1729,846779546229645475),(1730,990909028493385881),(1731,145655974592827369775372087065332959723524),(1732,139101912670395),(1733,13691756731),(1734,563016479982190648),(1735,208915598811227),(1736,1153060609002799285),(1737,846776247694729379),(1738,139104932946133),(1739,8670969634721742938284),(1740,1067474072261599404),(1741,77682376290325531360313508),(1742,1153043014333464745),(1743,76473745636648622996545704),(1744,130857387237542),(1745,229256563884123),(1746,127008827957394),(1747,1040440927007817886),(1748,896325414856021191379609542754),(1749,10810134324956612395012),(1750,1085498917339250839),(1751,1076489519061254295),(1752,1071983718196101275),(1753,1144027566728003710),(1754,1071983720075387046),(1755,127006948999314),(1756,788222854663798920),(1757,940910601334190783687191593080),(1758,140202699243687),(1759,801725406336155795),(1760,17114652846),(1761,113261375856791),(1762,846776247359185044),(1763,124806717800596),(1764,140203505017054),(1765,121509256863925),(1766,8707921670213134147747),(1767,8560307176430248681608),(1768,1053963273782206618),(1769,1085494515132055688),(1770,140749233791136),(1771,118477608298068373619736582),(1772,544996034964029478),(1773,72846562340430665466871964),(1774,107602220121856116385284149),(1775,76775645036643200524779588),(1776,76776087785534663959494724),(1777,139104060407995),(1778,15503605923),(1779,8707709974640019710116),(1780,544994935720812585),(1781,74962256307203669542961260),(1782,15503679651),(1783,76776087758510867172016166),(1784,76775645036653097337471014),(1785,628943059833185561376759619642),(1786,38387453520383135225143337),(1787,76170812948735844625711162),(1788,4685954936513512267817),(1789,628949711434247903126825713762),(1790,42208100647480187694399600127302467640),(1791,4612231012812748922921),(1792,623996741834561731411793657924),(1793,881484038617951225741583335492),(1794,15638184133),(1795,112162334195876),(1796,139104060408012),(1797,4464607520627506995241),(1798,1053968770869780564),(1799,1612349146919657510),(1800,1071983720075411619),(1801,13135216819544397938756),(1802,5152356033651507408365677118521406),(1803,9372062984418702459000),(1804,9372080998817211940988),(1805,837756402512601234),(1806,8855274894738653503546),(1807,76776087785532469097693352),(1808,139654621462654),(1810,68311208692247067823997091),(1811,14130777976444977340457),(1812,138554573144173),(1813,139648178307193),(1814,4464621031424040296501),(1815,76775645036595923336593461),(1816,71333560148283137287602339),(1817,9372081025201866506308),(1818,138552693194873),(1819,9372081032906099441784),(1820,1711499815500619836),(1821,6862909458232154185864),(1822,102265185853589),(1823,76473265944722269415891090),(1824,14020660539480503648376),(1825,116560715784250),(1826,13208377722364716572713),(1827,72543150109230114912059504),(1828,986394983572717723),(1829,8117553791814291906722),(1830,584364524697841972512619298978),(1831,1004423126514516126),(1833,74962256307206961366515768),(1834,9298212981914779746415),(1835,113261375930526),(1836,1004423127252713630),(1837,1144013269855313977),(1838,837768498012176421),(1839,1053953926456688786),(1840,114856808354489731648561244),(1841,918833841732616340),(1842,108208159068491228667437180),(1843,1693493114512507006),(1844,67405731997299143102152851),(1845,70730351792736861527957666),(1846,9372067517158945046702),(1847,8191345281054606319778),(1848,628946083992463071605991383098),(1849,918837140468826260),(1850,126039814934830801083924548),(1851,76171477301774759427276868),(1852,140203370700997),(1853,112162334195860),(1854,1058452577207967890),(1855,99516809379987),(1856,559607537227072307414397386898),(1857,1144016572014461054),(1858,1004423125105139870),(1859,7822266263499604983960),(1860,42207857228854686786719680753169031342),(1861,17114554566),(1862,102816351060133),(1863,13020651699),(1864,15168192699),(1865,8707921672961711890605),(1866,1716000116324532292),(1867,1080992568865448047),(1868,128657088520298),(1869,136355147055210),(1870,128656485163167),(1871,70730351792736862601781434),(1872,9445818464107209818287),(1873,1139532216458059970),(1874,1135006070465699877),(1875,122608030015637),(1876,115461713986179004923633788),(1877,136353669906457),(1878,136353670168696),(1879,206719461556345),(1880,626468390267088644108977742010),(1881,8117553791814560333980),(1883,8080628776270659338426),(1884,990912328102264981),(1885,589330793994154389098380648603),(1886,990912328840593594),(1887,1062978718233108643),(1888,8781713157804248031390),(1889,108864671596693)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475392,get4 s2475392 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475392 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16bc5938bcd1cc5 0x1314702482397aa 0x35d42498c2f1046 0xe22411c435005a) (w 0xa9c00588230c9a 0x10d41af802d1aea 0x16942c1857513b2 0x37f2005c3b11cf2)) (q (w 0x36046fe45a59792 0x5c0df8e211c02 0x24c2838a8b167a 0x17426684d31d72) (w 0xb41e18a9100b6 0x95c17448238762 0x276622e8b5684af 0x3a7c6e88ea70931))) (q (q (w 0x35fe1618de497ab 0x2dac28380e50b49 0x161c6bf84a3094e 0x2a5a2d2ce771c66) (w 0x386448989150a72 0x2f5426b85a50006 0xec41ec8e791046 0x2b454545a58016)) (q (w 0x16c2be84cd09a6 0x3752411c3c31522 0xa7c1c4417f82fe 0x221e52388869b03) (w 0xb8a523c6e51209 0x2f544114dd58376 0x39d440b87c09047 0xf642be8b5b1d2e)))) (q (q (q (w 0x39e441184d71c66 0x169600583b10b4a 0x1f0635989d90999 0x3092411c95b12c1) (w 0x36bc2d58571044a 0x128c4e1851b15be 0x161c1ec85471746 0x23ba6fec5a50016)) (q (w 0x3806488893914ae 0xa8c0da819b040d 0x38ce25888cc9c47 0x20840098b4f0039) (w 0xe325a7c0111a3a 0x394603a8ec10506 0x8d672880130469 0x8d2728c54f1d85))) (q (q (w 0x17c0a480c90286 0x32bc6d941439ca2 0x8d668e88210026 0x8d20c6c18d1631) (w 0x6d410342358022 0x16ac1448ec31633 0x39440a18299044a 0x5fa0a1c517046a)) (q (w 0x1d433780af01ca 0x131c1128ebf0b62 0x12642798d75098a 0x3adc1e083e30286) (w 0x15f428b823507b2 0x244443d89008287 0x241443d891482ff 0x50a14cc17f0bf2))))) (q (q (q (q (w 0x37f47028e790d92 0x381428d800b0b4a 0xbfc18588bc8017 0x16a414385b08287) (w 0x240c40489048b4b 0x3adc1e08e08995f 0x2e0058ea307b2 0x241a4cbc9970ce9)) (q (w 0x36ac0d94d1d856e 0x32fe0a48cbe9b57 0x17a0ffc1ff070d 0x9d410f4dfd822a) (w 0x44218fc323063e 0x3a0431e4e5182b6 0x8bc731c5ab1a2a 0x39d614d8266845f))) (q (q (w 0x102c6544225844a 0x3a0606784989953 0x1a7a74fcacb1229 0x2a401d4eb58532) (w 0x245400088f29d8b 0x2aac74f89129d8f 0x3a7e2dc86429227 0x3aa2764c4ad123d)) (q (w 0x2cf2754ce6515ba 0x252a765c4d30126 0x16843384ecd89ce 0x134626884a48b43) (w 0x2c462d28ca91621 0x2d5c767c07b1c79 0x6fa768ceb91ba2 0x14dc0444ed3832e)))) (q (q (q (w 0x254c49f894d1252 0x3ade1ec8eb68113 0x12641ec88731d85 0x3adc24c8ed11d6e) (w 0x1dc03982349dab 0xbac0dc823580ea 0x1fec76a84931aea 0x2c2c28e7906be)) (q (w 0x161470f8eb70782 0xe1a3fdce790016 0x15fc3fd4eb781e6 0x1fee00585790016) (w 0x1fec75186c30d21 0x169431e400b8016 0x389400947fb8b52 0x3a8e03789849c4b))) (q (q (w 0x3b5601d89dd0469 0x25ea65eccbd0f59 0x8b463a4abb9576 0x133404985170026) (w 0x2a4467482c1197a 0x139c4904cbd8016 0xcbc0c982e29daf 0x15e476a834d0582)) (q (w 0x1d5c1ec8cbd0afe 0xb40058a9119d2 0xcbc1138c82805b 0xf04160835700be) (w 0x339c24c80d30196 0x3102641c00b005a 0x154265ec2c1069a 0xcbc33882270456)))))) (q (q (q (q (q (w 0xb041e0835700be 0xb424c800b01a6 0x39ca2a8cc830af2 0x124c6ba83570b5a) (w 0xb040168551086a 0x8cc19b402d8016 0x16b637785908aa3 0x254a641cecd1245)) (q (w 0x2512766c94b0be6 0x37a647188f71bd2 0x2c12752cea511c5 0x26fc4694ed99d2e) (w 0x1e9c40487aa9db7 0x7840094edd803a 0x1f020f0c54b1c4a 0x141c76e47c18a32))) (q (q (w 0x15c276ec3b11cd6 0x281a76fc45f08c6 0x3b72503cacb0be6 0x374409087c11bda) (w 0x2e6a6f6c5750016 0xc245144ee18c4e 0x3b9616486709dc7 0x365c773c35b0d31)) (q (w 0x3b945b54ee98016 0x3bae6f685470016 0x8cc009811f066d 0x2e8c65a8eeb058e) (w 0x1f626f6c00b1bda 0x46402f4eeb85fe 0x3bb626684cf0852 0x3bbe00585191cd5)))) (q (q (q (w 0x3bac7778c130f55 0x1eb43d287750f4e 0x39ac2838c3b19d2 0x304e6f6800b005a) (w 0x3a8631286bf1d41 0xf8c338819d040d 0xcbc12e8587036a 0x9761638eed044e)) (q (w 0x2a24777ce970d3d 0x20344038b4d13c6 0xcbc1168e849de3 0x3bc471c83391d0b) (w 0x141c16383b11bc2 0x97461d80931bc6 0x2c6f68c131cf2 0x89c1a7832e84bb))) (q (q (w 0x2c60982c71dda 0x27dc6138e409bc3 0xa2c2f7869f102e 0x67428b80130542) (w 0x17c1e085070ce2 0x46404982c7069e 0x134c1958b5b1bf6 0x145c7124c279876)) (q (w 0xcbc46081bd033e 0x37b460982c7184e 0x378461d809304ba 0x67e73c802d0016) (w 0x6f64a38abb12a5 0x67e12e8583033d 0x67e0cf8de30015 0x294c746864f04cd))))) (q (q (q (q (w 0x37b42c3834f065e 0x67c0058d970456 0x230653d8b4e84bb 0x3a2c731854f0469) (w 0x47c4c889a104c2 0x3bac4604a7b8456 0xb1c6ab87ad00ea 0x9742c18a7b065e)) (q (w 0x102c08f822b07b2 0x13342678d971dd2 0x2c01683b11322 0x39a212ec19f1bda) (w 0x147c1648121192a 0x29ee0b780ae9183 0x16c22a8c2c70aa1 0x16aa55dc4d30656))) (q (q (w 0x1eb43d58bd914de 0x3b8a537c2c9064e 0x1eb43d287ab0bde 0x33a404985a913aa) (w 0xc9c03a8cfe93ab 0x17e45144c138592 0x1dd400e87ab1dd6 0x39a2613c7ad0f4a)) (q (w 0x17c0a48c2714f6 0x304c19b822b0462 0x132c2a88ca90a0e 0x3b0c24c4a7b9576) (w 0x2bdc28389d51522 0x9740cf800b005a 0x392419849d587b2 0x275600589d50cde)))) (q (q (q (w 0x27523a7c2c70e9d 0x67c005874f0b06 0x8ac1a8805e93ab 0x141c5378337184f) (w 0x16aa537cabb0996 0x10a45378617184e 0x132c59f46179576 0x2dcc3ec4a6f8cde)) (q (w 0x1eb43d2807f035e 0xce430b8a6f19d2 0x330426585508c2f 0x2cfc0168616967f) (w 0x2754005819f04ba 0xb2476a46178b06 0x2cfc26586990662 0x185c1ec800b04ba))) (q (q (w 0x3b524eac19f1bda 0x1fec2d486a90d2e 0x2cfc65489d519d2 0xf64005819f04ba) (w 0x3b5234bcded0c2e 0x1a5c537869919d2 0x2c0cf825d167e 0x1a5e6f6861707b2)) (q (w 0x2cfc53d88c11da9 0x275655d84291b12 0x289c3548691169d 0x19d42d787f70c7a) (w 0x1d403b832b1dd6 0x134c04987ad0f4a 0x1a5c4ea8a6f19d2 0x97459f861707b2))))))) (q (q (q (q (q (q (w 0x37b4005802d0762 0x9762bf819f833e 0xcc42bc82c90469 0x34142d846178996) (w 0x134c11a85470c7b 0x1d3c0cf861719d2 0x1fa30bc25d0016 0xcc42c28cd70ee2)) (q (w 0xe401783110996 0xe619685b0805f 0x19bc19785a318fd 0x1ed401784d30c7a) (w 0x23043ba801d0f4a 0x67c01686171dc2 0x39bc12e800b0e9e 0xbe005874f0d32))) (q (q (w 0x29bc2bc8c130ce1 0x2c59f819f08b6 0x185e2a382348997 0x2cfc2658ce91576) (w 0x30d42aa44cb8016 0x743da85370b8e 0x132c77088c10eea 0x97401783390762)) (q (w 0x392a00ec00b167e 0xd741ad805f0852 0xbc0058b3f003a 0x39b430b85aa803b) (w 0xd762bf840b00ea 0xd742a781e1045d 0x7862bf840b0016 0x9840f085a10d65)))) (q (q (q (w 0x3ba44d0811f0656 0x264426684cf1b2e 0x67c005802f003a 0x1fc6fc87d8803b) (w 0x33a43d387ab0eea 0x2372017c5730b02 0xb1c742407f8f02 0x24c283802f03c3)) (q (w 0x15e411a422f9876 0x7841aecc3b19d2 0x146461d8093045e 0x3bb41638d8283c3) (w 0x2c34c81e11cd6 0xd720f0c01d033e 0x146461d8507005e 0x27dc71c8aa0805f))) (q (q (w 0x1a7c40c8817169a 0x9745ad81bd1d2e 0xbc6f285070762 0x30ec26983290672) (w 0x2c0cf81e1003a 0x2c239819f1692 0x3a5471c402f833e 0x15fc71485851bee)) (q (w 0x3bb44d08de506b6 0x78419c802f1cd6 0xc4401683b1003a 0x5200ec19f0016) (w 0xb60498ca90b4a 0xbe22a84630cc1 0x99a0cfc463183d 0x67c00a8223053a))))) (q (q (q (q (w 0x17c6c5801b0382 0x4641f083bb0b06 0x741d384d30126 0x94c0178014833f) (w 0x17c1ab832f0446 0x4640cf82c10776 0x741d384d30126 0x67e0f18ede805f)) (q (w 0x366c0dec2231c9d 0x6c0e083bb00be 0x8be2738b0683c3 0x17a0f0c58303c1) (w 0x12b40b341bd837a 0xcbc1dd81bc84bb 0x362a0dec1e10582 0xbc08c81bd0776))) (q (q (w 0x741d3809309a6 0x6f61118e74805f 0x78615186c90711 0x250c4a487a31105) (w 0x6f4746832e86bb 0x17a0f0c1e10446 0x540f083e18776 0x19c20f0c1190a2e)) (q (w 0xea40f084cb8652 0xe9c2698093005e 0xd72017c519003a 0x7864a189490b6e) (w 0xd7647581af11ad 0xbc1d484cb0d31 0xbe00e83a709a6 0x132e14282870ae1)))) (q (q (q (w 0x4ec049813f1959 0xe9c26980191516 0x160628c801d005e 0x160426980931c7d) (w 0x741d38019005e 0xbe00e83a7099a 0x25122c0c13f1a6d 0x2d1c01745a18a72)) (q (w 0x362c0de805e8c2f 0xcbc13f8388837b 0x3a341dd81bc8c7b 0x393c2c283a90ce2) (w 0x134c08c8093005e 0x52330c01d074e 0x3bba34bc5170a36 0x22470a8ea9110e))) (q (q (w 0xec45ea85850af2 0xe9c1d4802d005e 0x198430b8507003a 0xca409f402d8a32) (w 0x1a6426980930ce2 0xbc01684cc805f 0x7400c83a70752 0xb1c1138336803b)) (q (w 0x30b41648b6a805b 0x131c6ba802d805a 0x7400584350786 0x13142d286968017) (w 0xbe00583a9003a 0x2a044cd8b0665 0x1464656413f877a 0x4fc282814d028e)))))) (q (q (q (q (q (w 0x267a262c01d086a 0x27b41c4461786b6 0xa7421a86c50cc3 0x13144c5800b0d2e) (w 0xa8c330400b803a 0x12b40f08950853b 0x4fc1d885071bbe 0x2e01785190016)) (q (w 0x1b0c541402f8afe 0x24140e78df083c3 0xe1a262c8df1272 0x534664827f84fe) (w 0x262a3bac505028e 0x387a30bc7750c2e 0x1640a5814d10ae 0x2b7c30b81e10a0a))) (q (q (w 0xf642c28579094e 0x146428b851b027e 0x742638435005e 0x362c133400b8016) (w 0x1d3c0e0801d854e 0x3812017cd8b0456 0x73c47e400b8016 0x47c26a413f91ae)) (q (w 0x2af44a141c1802a 0x17469746179276 0x1e8e20380768eeb 0x69415981c90e01) (w 0x1be43a28294834b 0x1e966168d748e03 0x1e9e20586190b51 0x1c623dac61b16cd)))) (q (q (q (w 0x27dc5c947198022 0x215e6ba84948fb3 0x35d40a6842b0a09 0x2644616833109aa) (w 0xfc426648878242 0x251457c894a9183 0x27561e483ae933f 0x185a537cd750939)) (q (w 0x1a8253dc3c515b6 0x11843fd4a6394c6 0x2a0e20683af0b52 0x4a545c2c919ed) (w 0xcdc1458aa1823e 0x1e8c4b64abb858e 0x2cfe6ba84ce8f47 0x2d3e1a78259065d))) (q (q (w 0x2225b3ce970d41 0x304e2698bd58b3e 0x307e19f82b10639 0x23f2537c0d314dd) (w 0x2af2613c8eb05fe 0x110c22687e115b6 0x30d63e8881a8887 0x32a648a89691209)) (q (w 0xfa656c0cb0939 0xc5c3ec4ce98792 0x14bc2664317902e 0x1bbc4fb8a9b09ae) (w 0x180c51485070a5f 0x1f665ed87f717b2 0x23bc67bc1af19e9 0x1fdc51387d911b6))))) (q (q (q (q (w 0xf1432b47d997b6 0x205c3ee8abc99ff 0x37fc47747dd8f86 0x183441b4d0591b6) (w 0x1f663ec8e98906f 0x11340b18cdd14b1 0xb446634cdd9956 0x1f7630187dc998f)) (q (w 0x1e2402b80651901 0x4dc12287790efe 0x2a9c4d58421049a 0x380c67a8a431536) (w 0x1f7451389f70dde 0x12045ad84b50c06 0x15823eecb5b1a0a 0x12c40184d0599fe))) (q (q (w 0x1d2c375829503f2 0x18fc5d386f50de2 0x17442e98841114e 0x32ec3fb89f718e6) (w 0x19d43fe89951406 0xee265dc1af0612 0x32ec46e4d2f8efe 0x1f643ee893711e2)) (q (w 0x337455e47d996b6 0x7340e7899513c6 0x28a46ec87fd0fea 0x395447b83090cea) (w 0x22c449e894511c6 0x12523ecc7d91102 0x32ee32987dd8016 0x269a3ecca870fb1)))) (q (q (q (w 0xafc18c8c15073a 0x33761cf83c6982b 0x30543cd4d37889a 0x1dcc3c2837d1a6e) (w 0x73401a806b0dfa 0x58c22686ef039e 0x37640e78a29112a 0x1fdc5138a430c06)) (q (w 0x32ac3fe8995157a 0x305633a87f513c6 0x343e51389f71a1d 0x2ad40f68cf51cc9) (w 0xe7418c85969aaf 0xdf469b83c70e42 0x1ac37e87730f0a 0xc66226803702c6))) (q (q (w 0xf1c1fd878b0f05 0x9d44d389a3073a 0x2a6a18cc44d0632 0xc0c4fb89090a4e) (w 0x1ef43e583188a4f 0x2af46558d570f6e 0x12d429387c3102e 0xc66181860316b6)) (q (w 0x23341d889551c69 0x7b45a68cf50ab2 0x180c34f86df1032 0x225418c41ed861a) (w 0x2a1c1818b5b03da 0x2af20f6cb5b182a 0x238c29787c31662 0xc6654385070c06)))))))) (q (q (q (q (q (q (q (w 0x4dc2238c091901 0x2a9c4d58421049a 0x2d3437f8cf512f6 0x205c37789f71032) (w 0x2a1c47145278d3e 0x206456d8abd0a4e 0x209c44683190d3e 0x1f6425a860303da)) (q (w 0xc662248c8083db 0xc644d585111921 0x4dc02b86ed0f22 0x2a6c553824d0842) (w 0x27dc3778cf512f6 0x20f443888a3144e 0x19d418189008b2f 0x13c465d85e09347))) (q (q (w 0x1fdc2cb893d1d92 0xd222cbc4b51346 0x1a7c35186091802 0x23121a4c6d90eda) (w 0x1234186891f12aa 0xd2440c8a1d0cea 0x6b41d88421026e 0x33d44bd8a9b154e)) (q (w 0x228c1668a2713ee 0x268a1a4c83d10e2 0x2a1c49e448d8fee 0x236c2cb848d0692) (w 0x15520f6c7d903da 0x15921a4c3b70ba2 0x72600381c9078e 0x2a246c2551155)))) (q (q (q (w 0x33ca2cbc3b115ce 0x12c446345e189d2 0x289c2cb89551157 0xc0c48149a78fee) (w 0x3a644d388dd0cea 0x7b65ad87d903da 0x365a3ecc34719f9 0xc2438e49a79316)) (q (w 0xd42b24ae79122 0x32246954b31806e 0x30264fb8a270ba2 0x155260ac22b00bd) (w 0x183c5c44c89884a 0x12b444d41cd839a 0xc409f81f69977 0x1b9c3a282950962))) (q (q (w 0x12b428785110df2 0x73429b8b311406 0x289c5fa87fd132a 0x18fc71a8cbb0fee) (w 0x1d161818ace827f 0x1d1433a413f827e 0x7c209fcc43027e 0x313c350826f04f2)) (q (w 0x2a1c09f8ec884df 0xcbc08c8c14827f 0xd5c1608c158662 0x170e27685c2989f) (w 0x30023c9c79308d5 0xdec47e4cf38daa 0x313c4758ba7106e 0x278c3518cf3121a))))) (q (q (q (q (w 0x30245138bf50fea 0x183433a87f713ee 0x20de43488351452 0x1f9434481211939) (w 0x3304337854d09ae 0x10142388ddb0876 0x20dc02d805d0bb2 0x2fd43518cf3121a)) (q (w 0x27dc60489e30b2e 0x1fd42f7860d144e 0x14dc33a8a290fee 0x1a8a3f2c83510d2) (w 0x2fd436a8a491802 0x289c4fb8c0913c6 0x23f241bc7f70fea 0x12b449387e50606))) (q (q (w 0x310c65d813f03da 0x1f961b48698827f 0x158264ec4c90669 0x2a1c09f44418882) (w 0x32742d7413f9d92 0xb0424a8d750456 0x1a746824c9d86ae 0x127475d8e1a99e7)) (q (w 0x32b62678cf9195a 0x3932017c02f1ae9 0x365c153822b185e 0x362c2838c9d005e) (w 0x305458d8cd6993b 0x362c64e85ef15c2 0x12c445f4b1b8a0e 0x195c0658ce8917f)))) (q (q (q (w 0x12c44444c158936 0x35d46178c1499af 0x1a842f78507195a 0x2fd45d38a68982b) (w 0xc70c8ae711d2 0x280c4fb86a1182a 0x2cc43fb8a271486 0x33cc29b87fd132a)) (q (w 0x4fc3fe89951636 0x29a6005853703da 0x3274326864f0711 0x2f2258dc00b1b16) (w 0x2c6c6a18c1592aa 0x4fc53486750612 0x2f6a534c00b03da 0x287458dc675182a))) (q (q (w 0x2c09f8a691032 0x34dc17887e694d3 0x2e24350856106fa 0x14dc1888c9d0bde) (w 0x8f402f42f193c6 0x235436a8983108e 0x1bf43b9878505e2 0x278c037895f00d6)) (q (w 0x1fd44fb8c09132a 0x217441387f70ffa 0x238c288850f111a 0x7b409f8a691636) (w 0x18d424c42f18016 0xbc42ed8d75167e 0xbc60f6813f0a0e 0x11c41e084ef0875)))))) (q (q (q (q (q (w 0x1292413c5d9080a 0x186430d882114fe 0x32746c5864d0c9e 0x193e0058507104e) (w 0x1a8413d8bd71201 0x1a142e88c211802 0x17c26b830d047a 0x25544238495118a)) (q (w 0x193c48880030daa 0x20f443888a30016 0x27dc288850f127a 0x1fd44b989e30fee) (w 0x209c17888db1346 0x125a13dc1ed027e 0x35d459f86351c0a 0x209c283827b0bb6))) (q (q (w 0x1d9a13dc1ed027e 0x22fa178c74b0dd6 0x313c66b8497906e 0x26545218b311c66) (w 0x14dc3fb87fd144e 0x1bae4358b6a8c9f 0x2c4aa864f1d5d 0x209c01784948c9f)) (q (w 0x1bd417886f0805f 0x2fd424b8ba701da 0x290c50189f71812 0x14dc59887f7144e) (w 0xc243fe8995039a 0xbc72e88e91c32 0x18fc3fe8a0315ce 0x2c3278bdb0006)))) (q (q (q (w 0x7b409f882704f6 0x255425888b884f7 0xc01788d485e3 0x4fc005827b05e2) (w 0x12c4462427b83da 0x125e005895505e3 0x125c001802f1221 0x7b409f800b04f6)) (q (w 0x35d40698498805f 0x125e08c8c1284f7 0x125c4748c7311a9 0xc6ba85b50a6e) (w 0x125c488464f84f6 0x35d413d80030c9e 0x209c01785db1756 0x1f72017c1ed027e))) (q (q (w 0x4fc01784f10bae 0x10344ea402f83da 0x8a4718413f8a9a 0x193e6ba8d9683db) (w 0xd243b3c95b1561 0x4843d647dd8ba2 0x1e9c00a48379982 0x20dc08f82310a9a)) (q (w 0x313c4b5832f080a 0xc8241bc2c1069a 0x1d8c08181c9043e 0x203440384cf15b6) (w 0x4a436a83430a0a 0xc8639e85891306 0x1d9e5fa85d30ecd 0x257c37e87850641))))) (q (q (q (q (w 0x183c51181cc8643 0x1292190c5370642 0x16c20284d51a5a 0x143c2888c530642) (w 0x22b443e88490a0e 0x1d9c41b89170fba 0x23844a789250a6e 0x1c8a45cc02f1276)) (q (w 0x21240e48aef1a3a 0x241a0e4cadb10fa 0x1e1c0e449a390f6 0x27dc36a80570dda) (w 0x21244d18819102e 0x1d9c29b87dd115a 0x2b6c57089068393 0x7243068a491032))) (q (q (w 0x20dc48b88b90a6e 0x253c49d88e1124a 0x21cc25541c9805e 0xa9c0f687ac906f) (w 0x125424d8d750196 0x724413835f027e 0x221a0e4c02f0016 0x10146c541ed8592)) (q (w 0x14ca45cccc10e9e 0x55e4af846b02ae 0x268e2a782c7179d 0xcdc28d82310021) (w 0x484164888713fe 0x22e409f87ad110f 0x7240058003122e 0xf1430b41c9805e)))) (q (q (q (w 0x180c29784a30f86 0x253c283893b1286 0xed427687ec9173 0x32844bd83491536) (w 0x302c3e18a2713ee 0x185a1a4c5bd0a6e 0x2124293869f15ba 0x24ec4a18603115a)) (q (w 0x253c0e485279172 0x12520e4c02f096a 0x123c16d461789e2 0x1fb625788ca891f) (w 0x257a0e4ca870391 0x20344c18adb039a 0x144455887dd0ece 0x141c59f89250a1e))) (q (q (w 0x14dc456887d1092 0x22e608c81290b6a 0x55a511c1550a65 0x1ecc3ca81cd1492) (w 0x20444c18adb13c6 0x1f743b3880d100e 0x21244928ab109ce 0x16d429b88ad10fa)) (q (w 0x23844a788b90252 0x35d424b41579276 0x176c5d585d902ae 0x149c01781c90c7e) (w 0x55e017894f096a 0x1f743b38c010641 0x2124492850f0a22 0x253c29b88ad10fa))))))) (q (q (q (q (q (q (w 0xa190c507122e 0x245c470832104f6 0xd841c843218252 0x14cc524846a892f) (w 0x260c4f187b30f2a 0x1f743b388071022 0x1e5629b8ab109ce 0x5cc3ca827b1249)) (q (w 0x4a41908003092e 0x18fc2ed8bab0bb2 0x238449d88ad1092 0x72432a86530b6a) (w 0xbc0ab8917129e 0xbc25a894f0a4e 0x354c02f402f950e 0x1ed40e041578582))) (q (q (w 0x7262a6840d0f4e 0x330213dcba71d45 0x10343f74321880a 0x8a413344978a9a) (w 0x2b345de4527836a 0x1e562a6840d075e 0x1e9c009861b1d81 0x298437648b98a9e)) (q (w 0x29fe03b841094d3 0x8ac54585270f59 0x2b9e0628dbe959b 0x2c6e31b895b14c1) (w 0xc7a017c583005d 0x13cc2694bcf8352 0x1e5620687950232 0x304e2ac84230ba9)))) (q (q (q (w 0x125256acad51dc9 0x6ec1034c159d62 0x28ac245879a989f 0x1f2c3db448b944e) (w 0x3276111832e98a7 0x302c656c48b0f85 0xabc29b81af05f6 0x33ce163833499af)) (q (w 0x36cc3d582311515 0x1d3c3d54cfd9172 0x1eaa682c99119f2 0x350e26481211d7e) (w 0x89e11381b91b35 0x38aa6a9c02f1c41 0x25446a98d57997a 0xbc6074d83805e))) (q (q (w 0x6d474683349b2f 0x2a2c00e8d430f56 0xd3c2ed822b0392 0x7262c18dfa803b) (w 0x24a46ba84ef003a 0xbc49f85371b2e 0x1764190401d9b06 0x341467c8d8b0f56)) (q (w 0x360c00e81c91322 0x76017893f0a6e 0x3440e4cd6d0015 0x254425888cf12aa) (w 0xc8601780031aea 0xc861908ce71c55 0x7448d89510006 0x762c1802f1aa6))))) (q (q (q (q (w 0x743d5c9f904ed 0x33f200ec02f12a2 0x26543ca85170a36 0x16d46c587fd0016) (w 0xc2463988270cea 0x354c6ab88f91bf6 0x7449f853712a2 0x388200ec02f11ca)) (q (w 0x7448d80030642 0x2fa00ec02f12a2 0x160c00e43218132 0xbc3d58950803b) (w 0x1b94493401d803a 0x2b64665402f9246 0x3b24256802e8f2b 0x209e17f8a9e8f57))) (q (q (w 0x2a2e4d188870469 0x36e2015c02b040d 0x17e459a4a9f83b6 0x17bc67c8a8a966b) (w 0x1a7c40e84d71222 0x27dc4f1868512c2 0x24f449c87f70fea 0x339c6e58c4099f3)) (q (w 0x1b9471a4cfd92aa 0x1e5467e87aa9a0b 0x12c446447ab8a0e 0xbc43728e329a87) (w 0x1eae3d58d431aa7 0x165c25689551245 0x248c65e82989aaf 0x355a14cc69f095a)))) (q (q (q (w 0x14dc14c8819169a 0x332a14ccd431272 0x33f64aa8cfd077a 0x341614c8d051d91) (w 0xa646828cfd1aa5 0x298413d42998f56 0x27dc604899513c6 0x19d43fb87fd0fea)) (q (w 0x143c288890505fe 0x9ee43c88451152 0x17bc09f8a8b1229 0x3bbc3518a491802) (w 0x165c5308ba70d3e 0x289c4fb8c0913c6 0x211445487f70fea 0x24e429b894b10f2))) (q (q (w 0x19d417f89048f57 0x24e44a5827b0f56 0x33ec610427b91e6 0x13ac4fb89e314c2) (w 0x25743fb87f509d2 0x143c28882ff0cea 0x1eae37288ef1202 0x28f4545cd370f35)) (q (w 0x1ff437e89950f0a 0x376433a81d30fee 0x143c28882ff055e 0x23dc48485370bf2) (w 0x1eac44088b1127a 0x208419c8d808f57 0x27dc28b851b0d0e 0x2402410c7f719f2)))))) (q (q (q (q (q (w 0x208467cc67505fe 0x208637285c711de 0x1eac4108b351279 0x38dc364829904f6) (w 0x242259ac01d0b0e 0x23dc59a867505fe 0xa6413d87ab1042 0x742c38e370d92)) (q (w 0x25540e48d7484f7 0x35d20e4cce701a2 0x33f471542999ada 0x38dc25689290f57) (w 0x27dc66386869043 0x4841648ae6966b 0x158c2f78b8495cf 0x8cc16381a1038a))) (q (q (w 0x1fbc32741a18a9e 0x28340d88b34970b 0x22d43fb8a27031a 0x208447c85c710a2) (w 0x25344a9893f0a6e 0x2084733827b003a 0xdaa0c6c27b003a 0x23c1f3427b9ac2)) (q (w 0x3362663c3c91043 0x149c0f348c19182 0x6ec1518c4f044a 0x9ec1b1898b0d1a) (w 0x9ee0668992844b 0x114112869912de 0x6ec743422586c6 0xd8c278898b09ee)))) (q (q (q (w 0x4643a881569327 0x3ae42068b6a82af 0x25bc2ef8157018e 0x31e1b186990bba) (w 0x1e541e4851b18d1 0x6dc0638a7d1996 0xb0c06341579326 0x55c1b182e305d6)) (q (w 0x742c382251326 0x1a3413340c7831a 0xb0c0f382850712 0x6ec1518c4f05c6) (w 0x2daa0abc3631316 0xf9c26983c9015a 0x17c2198437085a 0xf9a112c1bb036e))) (q (q (w 0x332c2298a910756 0x89438182e31d96 0x1a645bc804519ce 0x55e1b1804502ae) (w 0x1252102c2050449 0x3b2c16180d71cbe 0x1c0c17182eb058a 0x264c34c8b79040a)) (q (w 0x161c1b180c702ae 0x3aaa063c18d003a 0x12b4491415789e2 0x15845cb8640840b) (w 0x1edc51389bd0fbe 0x89629b85f91376 0x14dc2fc85970119 0x2ca43208465011b))))) (q (q (q (q (w 0x206440d8b4d15b6 0x264e56d8ab48ea3 0x8125cbc4f10409 0x25bc0be8101019e) (w 0x2e5e0228b970d32 0x1a4475c83830f99 0x27b403684f5080a 0x17a5cbcb9706a6)) (q (w 0x3b74163800b169e 0x33c1e083bd1da2 0x13c46708499092a 0x6345cb84ad1246) (w 0x1da5cbc01d0b0e 0x2cdc0474c698242 0x265451e808d078a 0x2cde3fb87fd144e))) (q (q (w 0x19d4670c4ad184d 0x161c02280c7166e 0x13c427a8b97003a 0x1a640c64b37831a) (w 0x2a4464d4d05966e 0x27fc04784d3099e 0x40407f80cf027a 0x17744b78c9b82fa)) (q (w 0x6340228b371a0a 0x3aca59bc01d0b0e 0x1014005843b07ba 0x27b41b3806d09ea) (w 0xf760c68b3706a6 0x16dc3a8896911f9 0x17e40b38921121a 0x13c4682c4ad166f)))) (q (q (q (w 0x354c24a8d049aa7 0x2e5c1ee800b008a 0x341600e8587031a 0x98c4de884b040d) (w 0x165c2f487b70546 0x12b459b84950782 0x341429b80451aa6 0x161c0c68b9707ba)) (q (w 0x13c476443dd803a 0x3ae469680fc8b2f 0x27b41b3840509a6 0x1254764484b86a6) (w 0x326a59bc00b0b2e 0x2e5e2ee896f09ee 0x2aca59bc045166e 0x278c66c8acb07e2))) (q (q (w 0x33e43fb87f50dde 0x24dc74b89390b2e 0x31c1ee88ef166e 0xf7600e8587031a) (w 0x241c1e283f312d1 0x26244ff808f07ce 0x1eb448b80e501fa 0x27b41518527159a)) (q (w 0x11427884f51316 0xfce09f89490bf2 0x2c1f9884b0d31 0x161c0c68045018e) (w 0x2e5c00e83dd1276 0x742c3818d008a 0xa140cc81e687e7 0x68c13382070b2f))))))))) (q (q (q (q (q (q (q (q (w 0x2c2db8045044a 0x2d345a88206844b 0x27b415182248f5b 0x161c0c684f51316) (w 0x25241f989431276 0x1f3a112c01d07ba 0x114c66c83e714f6 0x1e0428384cd07e2)) (q (w 0x17e42c380450ea2 0xfcc4a185b71276 0x2c00e83dd1292 0xa343d64225844a) (w 0x1b7c5038819038a 0xe223d6c5b71dde 0x212e4c5868d0546 0x1f3c5a68adb0119))) (q (q (w 0x13341f8845319b2 0x25a448b83531096 0x141c1128751120e 0xfcc4a185b70f5a) (w 0xf7449d89490bf2 0x63400e8587008a 0x23c22b85a8811b 0x12b45c8422588a6)) (q (w 0x6341f9c4f107bb 0x12541ee47ad811a 0x1eb6046800b0f5a 0x212e00e808d1a85) (w 0x15c1ca8787078d 0x60451e81b108ce 0x26ec69587530c82 0x289c59489951486)))) (q (q (q (w 0x290e2fc87f70ffa 0x212c52181430ce9 0x16d44b7812917ba 0x634063808d0f5a) (w 0x12546268dd08f5b 0xfcc3d683dd0932 0xfce0c680c7011a 0xbc61f9808d05e1)) (q (w 0x3ae21f9c08d1d5a 0x12746f18e09080a 0x2c1f987ad89e2 0x179c26743f3831a) (w 0x12641f18c4d0ea2 0x12bc49285f9092a 0x16d44b784f70bcf 0x232c063818d07e6))) (q (q (w 0x24ec00e8949011a 0x1e3c3a543f385e2 0x179a425cc810ea3 0xfcc4a185b702ae) (w 0xbc449d89491196 0x63400e80c7011a 0x2c3d68e21011b 0x9b43214157831a)) (q (w 0x265459485fd1712 0x24a47408e2a84db 0x55c4b784f7095a 0x55e0468951031a) (w 0x23e424a83b11c5d 0x303c49484f1018e 0x2344a8818d02ae 0x39401d401d803a))))) (q (q (q (q (w 0x31e02c8a6e811b 0x12720abc0a70935 0x268c03a418d9c7a 0xfce28c86ae85e3) (w 0x1e922f3ced71289 0x146465247a5898e 0x189435647ad803a 0x1e9e5d587a69487)) (q (w 0x2e12113c355044d 0x33bc4064a6f8816 0x6360c684ce94f7 0x1ca559c42b09a9) (w 0x189435841ed83da 0x2b360228ad08d63 0x2cfc2a78e230ce1 0x2b7c074816b0956))) (q (q (w 0x4fc1ef8b9b0c5e 0x2cde2528e051d16 0x2cda5a8c2a3070d 0x743d685871a9e) (w 0x2e16359801c966f 0x3a2c69683c91581 0x63427984ef094a 0x745c2863900f2)) (q (w 0x2cdc2f2800b1a9e 0x2b7c252418d8f5a 0x2cde0db82ea9583 0xf745c8cdc30949) (w 0x133c0b584a4972f 0x2e143178b969937 0x2e5e6a7818d003a 0x2b6c2b08acd07b9)))) (q (q (q (w 0x320c46085e6994b 0x1f3c406868509ae 0x17bc7148d27194a 0x6342c38b851d92) (w 0x2e5c2f2800b16b6 0x1d4414948c18f5a 0x6344608e348ea3 0x15841e28e8a831b)) (q (w 0x2a3629f8a8c9183 0x133a5c2c3cd1d15 0x2a45a184d50856 0x28b62308a2c8153) (w 0x2d0e03d80790c71 0x32225cbc53711dd 0x3a456f4c898842 0xfce35c83f2994b))) (q (q (w 0x13520c6c18d003a 0x1ec00c84070246 0x8644258292880f 0x1174208484b887e) (w 0x33e65cd801c99df 0x2a344d782471095 0x203c5a687d1141a 0x39dc590841f101a)) (q (w 0x16dc3218641129e 0x212e4a489430be2 0xbac71e8165070d 0x36ec5c981a30672) (w 0x1f445a6880f141a 0x13341f889ab0f9e 0xa3442584d7099e 0x12d429787df0c86)))))) (q (q (q (q (q (w 0x16dc2f8891703d2 0xa364a789491286 0x2b6c29b88c10039 0x171c26b8685101a) (w 0x17bc49d87ad1292 0x326c0c6894f19f2 0x33e4316862f0e32 0x74591801d031a)) (q (w 0xa34591801c9097 0x24ec3d685871096 0x1b8c26a418d831a 0xbec47a428d899a) (w 0x212e4cd87188dc7 0x24a2460c4f116e9 0x2432301c9210c06 0x15fc0c6499b972a))) (q (q (w 0x2dd60e78d448aff 0x1fca5c9ce1d1235 0x12944398b95814a 0x326e25183c90f2a) (w 0x248c46f83491209 0x253442288791152 0x2c546b443499282 0x1b94494894710ee)) (q (w 0x326c25183c50692 0xd260c685850afe 0xd2467ccb4b0319 0x1d7c5ba89088693) (w 0x36c1e28a3b0f92 0x246447184a50946 0x252c67c89530bf2 0x6342c283490afe)))) (q (q (q (w 0x24147138ca88693 0x391a5bac94111be 0x2e641c34ca98026 0x2a0c16f84d504be) (w 0x8d42a6886b081a 0x32c24a8d7510e6 0xb7e2bf89550936 0x98c57888730469)) (q (w 0xf041de85ed04ca 0xb7e2bf82df0016 0x2e6674b85f1128d 0x216c11a8407198d) (w 0x255402180c706be 0x126c065849509de 0x15fc16f85e50016 0x1dc41043498692))) (q (q (w 0x33e41a44821807e 0x387a1a4c18d0b0a 0x17b21a4c3490afe 0x17e44a94cc78872) (w 0x3b1c4a64d059296 0x6342c283489a4f 0x326a1a4c18d1696 0x240264dc18d0b0a)) (q (w 0x201c4f18d4592d2 0x24f42dc891f1562 0x24fc64d89371d2e 0xd24488857f1272) (w 0x6342c280029937 0x33e41a489111936 0x14bc40b8d449937 0x244416f89371d2e))))) (q (q (q (q (w 0x24f42bf893f1936 0x161400042df8692 0x24440c682df11de 0xb7e67c8349127e) (w 0x33121a4ce9716e9 0x11640f086c317d6 0x129414684a30756 0x1a4a0c6c18d05be)) (q (w 0x13d44c5836904c6 0x6467784d483c3 0x23c2056c0ad05bf 0x63433e457f8b6e) (w 0x29c09e80d696eb 0xbe017892881af 0x4f62d28bcd0b61 0xd264a683491271))) (q (q (w 0xc7a5f5c42d0bd1 0x74c7074c9b812a 0x99466a46078c0e 0x330e1d38cc2998b) (w 0x3562640c4191901 0x106418c4cd580fa 0x1ac635f86b08633 0x17aa5dfc54f177d)) (q (w 0x9946cc45eb8872 0x33361588ccc99f3 0x2e620d2c5430349 0xa8c62745438abe) (w 0xbc631782f09733 0x1bda627c4f31d01 0xac44f746f788f2 0x35162498ed093df)))) (q (q (q (w 0x367a6a9c0591ad5 0x152c708468f8d1e 0x35660b58e3a9aaf 0x2082380c0850e01) (w 0x15745bf4821804e 0xa3e3a9828e96ff 0x150a67cccc519f1 0xad437b45438c7e)) (q (w 0xd861b08d528def 0x3052347c68f08e5 0x11407e4c1589e2 0xc5e2dc83169aa7) (w 0x2cd22e2c60b0b89 0x6c44dd4b358046 0x1f443904d618b96 0x10ce219808e9ad7))) (q (q (w 0x24626c0c5f11241 0x1afc3574d839726 0x365c5218b5c9b2f 0xadc5f44b5d8d7e) (w 0x24226ccc53717d3 0x17bc4d14a47948e 0x1dd46634d9b8d3e 0x367e20685b28eeb)) (q (w 0x18bc11882f10a9a 0x36ce20681c085e3 0x154403c851f03da 0x48464a41ed823e) (w 0x1aba178c2f10592 0x6ac0fc451f8a3e 0xc637386ed0062 0xcca0d5cc2d046d))))))) (q (q (q (q (q (q (w 0x46458742378992 0x34921abc35700be 0x2c4454185a51d12 0xbc48f46e7881a) (w 0xbc40f68012805f 0x2c4615d86d29507 0x3a4a10ac2150d11 0x2ee426a4237846e)) (q (w 0x325625184a50756 0x349648185b71209 0x39626dcc57f11e5 0x346a6dfc5170a36) (w 0x133a1d4c3eb0752 0x2ee469ac4d51a6a 0xfac217808e9b87 0xf346e14dcb87da))) (q (q (w 0x325625184a5192a 0x179a556c2c71559 0x179e34486870b7a 0x129a6e1c5bd11e1) (w 0x2daa6edcb6b01ca 0x1a3c5b14ddf8186 0x221c255468f8d86 0x378625183c9155a)) (q (w 0x17bc6fb822f1ce1 0x16cc1d8802f0b6a 0x4fc11885a50582 0x1a5c435854d081a) (w 0x141c1888aad16d6 0x27a45098de1110e 0x229c4c245a5968e 0x247a34bc84110ea)))) (q (q (q (w 0x67455d46038c06 0xcbc33d86710702 0x140411a822d058e 0xf341e480a915be) (w 0x128c2528b4701ce 0x2a64f485a5192a 0x238c48481cf1bdd 0x3b64342419d927a)) (q (w 0x20342a18b7c8703 0x1a1449f88e51216 0x13140ce84e70702 0x2d1c0178b5b1c52) (w 0x1694280c9e91426 0x17b2054c0a90a0e 0x3b2c2d2c05b00b2 0x1b9e20686e70eea))) (q (q (w 0x23bc47c8d4111ed 0xb1437382348eeb 0xe8c6fa46e78cde 0x254c47189091a0a) (w 0x293c43b4841927a 0x2cac4644875929a 0x20642578adb118a 0x30c1e288751d6a)) (q (w 0x1fcc11a85351d86 0x139c373886b0ce2 0x284c70f884110e6 0x141c6af8b47005e) (w 0x141c28080a916ea 0x2d2a054c0a916ea 0x2a605482358a32 0x140603c807b1b65))))) (q (q (q (q (w 0x1b9e4858a471201 0x210646286e51191 0x244205dc2af0175 0x98c0e148759b06) (w 0x26161648a4a910f 0x2332523c53f0b21 0x11642b448419082 0x34542b44a4b88ba)) (q (w 0x177c34c4a4f8ada 0x268633889a71342 0x13dc4b7822b046d 0x8de27a8d891316) (w 0x15b255dc6c316c5 0x1a8201ec03d007e 0x14e4595c58f186a 0x2c725a5c5f30b6e))) (q (q (w 0x264609089911566 0x2ace11585db0b55 0x15ae14282870ad5 0x15a20d5c1ab066d) (w 0x1a7a22fc45f08c6 0xb240d54b099612 0x2a20d5c07900e6 0x15e405442c98fe2)) (q (w 0x13340a08406963b 0x18ac2d9440789aa 0x2df63158cd096eb 0x19f2602cc050c81) (w 0xa644aa8cd18016 0x21aa14ccce701a2 0x350600c801b0596 0x29d26afcb1f1049)))) (q (q (q (w 0x2e026c1cb3f1aea 0x540134b818be2 0x15346344db38022 0x18b42058a6f09aa) (w 0x2d34506451d8a3a 0xd5412a833494df 0x15ba634c2c11ce6 0x16c6964de183be)) (q (w 0x379614684111a6a 0xf926f6cdd10929 0x13bc410808f0796 0xfc6e54def892a) (w 0x26446f783bd004e 0x250c2de894e804f 0x292c2a587a29bdf 0x15242a580728f47))) (q (q (w 0x23dc63988e29be3 0x4c116832e9beb 0x34417542c7858e 0x230635c88c09bef) (w 0xcae19589a50d31 0x1aca163c339058d 0x39441914df99686 0x37ee35c8bf08647)) (q (w 0x3b9a6ffc62f1735 0x1472701c4f10bbe 0x1476316840b1362 0x2c9c0658bcd04ad) (w 0x102c20380770b5e 0x1c6203bcc2f00fa 0x152c03a425783da 0x1142c344078a92)))))) (q (q (q (q (q (w 0xeba4d8c3e507ce 0x380449e4bcd8796 0x1f941b48d6e985f 0x37ac4ae8de89adf) (w 0x32026f4ce2917b2 0x35ba4dac245136a 0x1f945bc85e9167a 0x12544ec86b28fcb)) (q (w 0xf9a6b7c519099a 0x35544d980131b66 0x5ec12983869367 0x26cc08f80891b16) (w 0x35d43598631011e 0x2b344cf425389de 0x2d6c7148df5127a 0x6f60d181bc933f))) (q (q (w 0x24244cf82ff13c1 0x6f42ab499f91ee 0x267c52f81bd969a 0x23c5ad8e290bca) (w 0x13cc27784f100fa 0x35bc1298d6f09ae 0x18e4359499f8a32 0x26c24d9c5190c73)) (q (w 0x26cc359846108ae 0x94c4cf8b490a32 0x259a129cd6f0a32 0x2b54014499f8a32) (w 0x9a129c253133e 0x276431884d51542 0x2422013cd550d66 0x25144a588f71c5a)))) (q (q (q (w 0x1d4163868a9363 0x1e40de8991101a 0x353c4d941bd80fa 0x9c5ad89b1037a) (w 0x94c1d883bd0016 0x13bc27984d70a32 0x35bc2788e290bca 0x6f608f8c2c804f)) (q (w 0x94e2668d4f16ad 0x26aa163c4f10c2e 0x135c1f88b211352 0x1c6408f84cf09aa) (w 0x355435985ef0c62 0x18c65a4894f1292 0x203c3e889b51355 0x264629c8b21152e))) (q (q (w 0x26ac3e78b4d14d5 0x264426b84cd07e2 0x14bc3ef864108ce 0x253c318893b0be2) (w 0x252429c85b7058e 0x120425a80271286 0x2082013c5191692 0x353c3ce42c7802a)) (q (w 0x32740de851912aa 0xb0424a8d7506aa 0x117435941bd804e 0xf041de84cd0822) (w 0x4840dc84aa8f3b 0x35d42498c691ce6 0x6f41de83c10f3a 0x26420dec0270a32))))) (q (q (q (q (w 0x1f7c320846717a6 0x18c449d85f10a5e 0x120425a8617129e 0x250c4a485b70a32) (w 0x94a297cb49037a 0x135c54b425389e2 0xec4129894f0f3a 0x2dbc0de89490a5e)) (q (w 0x9c16085191692 0xa8c68c8028804f 0xb2c0ca8de90afa 0x2d246988df10ce2) (w 0x9c2788d7509ae 0x55c24a84c90a32 0x1524165867082af 0x9c24a84ef14fe))) (q (q (w 0x65628c815709aa 0x104467784591aad 0xb7c35941bd8036 0x125427781bd032a) (w 0x55e28c815709aa 0x9c28c828d0949 0x11641d58d34832b 0x114c26483e504a7)) (q (w 0x14640ab818d032a 0x26420abc495004e 0x17c45468b81087e 0x203c3e8899f1276) (w 0x253c48b8dbb067e 0x55c4a1894911ea 0x125426b84f11c52 0x9c5a48481096a)))) (q (q (q (w 0x9c6a2882882af 0x1f040ab419582ae 0x26c461c8e60851b 0x135c4cf8b5b1c52) (w 0xec40138195051a 0x30e46dd428d82ae 0x252429c85b7032a 0x55c1d8828d1286)) (q (w 0x128a0abc0271692 0x2b4698812304a6 0x31c28c86b31686 0x1254277802702ae) (w 0x3a743f240c7933e 0x351427884cf099a 0xd7c16282e4832b 0xa362668b570f46))) (q (q (w 0xb2e26a8b3d1cf5 0x4746f8886f00e5 0x78a08ec4d50596 0x397c1f68e7f03f6) (w 0x2d5c0de82531aee 0x13cc08e84530992 0x2c6a283bd051a 0xf040ca8d550bca)) (q (w 0x2d0c0568d30823b 0x4741e086b313b2 0x55c0138519018e 0x50c6a688ba804f) (w 0x31e59a8d2a815b 0x126c1f780f50949 0x18bc359411d831a 0xb1a0abc0270287)))))))) (q (q (q (q (q (q (w 0x9c28e8a8303da 0x265451d8c2e832b 0x6f63fb87fd13ee 0xa3603d840b1a61) (w 0x654146808f0239 0x9c6e484f109de 0xa428c849502ae 0x14740f680108053)) (q (w 0x353c65284a4823b 0xa628c81570052 0x24f20abcb151471 0x29ec34241959476) (w 0x24ec163c5c70a6e 0x9c09f88368597 0xa44ab80290a32 0x24ec4118d2a8053))) (q (q (w 0x4fe47a8917129e 0x48a16fcdc9004d 0x360a091c05f1c06 0x9c0918059189e) (w 0x13c426780290782 0x361426741238a32 0x48c08f8a7509e2 0x48e28c84f1099e)) (q (w 0x9c25581430025 0x104628c8029077a 0x82a22ccdfd167d 0x4fa105c1b50546) (w 0x4fe4a4894f0b8e 0x66c10581bd17b5 0x19c41e283db0bde 0x116409f84a31736)))) (q (q (q (w 0x7b4039818d0a9e 0xec401381230822 0x146416f83c1077a 0xa32091cb490052) (w 0x1464091813f8a3a 0xbc408e4123804e 0x3a40a18010823b 0x48c0138d4f094a)) (q (w 0x98c57840e98a32 0x124c267412384ca 0x994131858105d2 0x1d476082c30bda) (w 0x4fc03c82f10c5e 0x9c1de83c11182 0x4c01f89dc80eb 0x9c1de813f15be))) (q (q (w 0xa4074851900ea 0x3a41de80271cfa 0x48c2f6403f8052 0x48e6ff802680eb) (w 0x2ecc31680771ae9 0x1d40918c5b0022 0xb140658dfb023a 0xf040748519007e)) (q (w 0x2232008c0270052 0x1eb2013c8910e3a 0x94c26a40298aea 0x14646cb8010807f) (w 0x1d62be8de08023 0xd7c132814506d9 0x1de1c4838f1b16 0x14640088d551d91))))) (q (q (q (q (w 0x59c50288d681d3 0x35542568e0d11fa 0xbc40748b9b0bde 0x3792074c5190022) (w 0x146474584a50792 0x14640a180e900fa 0x14fc2f78b3281d3 0x2494676880d15b6)) (q (w 0x250c6aa893b0022 0x2d744a486b30c5e 0x146407483f3129e 0x8742ca40e9846a) (w 0x16ec1488642823b 0x4fe0e98b888247 0x1fca0a1c51f1095 0xbfc47941458a96))) (q (q (w 0x6440f3418d920a 0x8ac2d7419b9a32 0x102c4b689a70d1a 0x7b611b89a0837b) (w 0x7b403985a31309 0x1aaa0f6c11f0aa2 0x1aca0dec62d037a 0x6f438c850103da)) (q (w 0x6660cc81e2837b 0xf7209fc5fd027d 0x3a456080111a46 0x128a0f6cb850a32) (w 0x47c69a420b88c2 0xf5c1ea8719046f 0x94c1e6863884a7 0x50a0dec4a3037a)))) (q (q (q (w 0x3a428c81bd0d6e 0x82c38c414383da 0x26ac1f884d5023e 0x3a428c86b30bde) (w 0x253c6b4880f0fa2 0x440f689250286 0x95a0dec1ed1286 0x7b407481bd194e)) (q (w 0x348c3f641438286 0x3a438c8011124a 0x2ce2074c1ed0a32 0x50c28c80e9145a) (w 0x17bc165894881d3 0x3a44a784e71736 0xf140f68011124a 0x460f68b5d07a2))) (q (q (w 0x128a074c2fd0429 0x4611a85190022 0x291a0a1c17b071d 0x5465441bd8426) (w 0x176c41f865c802b 0x82e008827683db 0x185a11ac2051291 0x95e4cc82538762)) (q (w 0x396c1828ce7119d 0x44485894704ae 0xef4748425789e2 0xa365738b0d0c2e) (w 0x28243388121080d 0xa3445541218582 0x1fd44f189131596 0x1c0c6a8428d8cea)))))) (q (q (q (q (q (w 0x378c21b863504c6 0x20a460a83b11ba2 0xb2e27885070c2e 0x141c12b828d05fe) (w 0xa341298cae851b 0x472129c50704ae 0x1e2c31b81a91902 0x155c44188f30e7a)) (q (w 0x18242da812112be 0x2aac34f8b9f1bc6 0x289c37789e31226 0x13c425a87f70fea) (w 0x253448288791152 0x9a44a085390022 0x232467388f2823b 0x19d4090c30505fe))) (q (q (w 0x146c28b8015023a 0x94c48284f10a0e 0x32041358750802b 0x19040f78247087e) (w 0x2ca42ab8cd9135e 0x206c5038b4d0dde 0x16dc5148819102e 0x17cc56588090a72)) (q (w 0x141c25a8e9b023b 0x5600a82050416 0x7be47882ff1451 0x240c0f782cd0595) (w 0x3a5c28384b5023a 0x48451441ef84ae 0x7bc4a689051d2e 0x486283801109e2)))) (q (q (q (w 0x12d4105811d1d31 0x48410281210a0e 0x4744a54015802a 0x12d400a8953128a) (w 0x202200ac5070022 0x16dc3208467136a 0x1bbc66c881b1652 0x12042f98acb102e)) (q (w 0x25444a48507096a 0x2f8208ec9430022 0x119c1da8c81030a 0x14e432088090aae) (w 0x2ca440c8b4d0b6e 0x1bbc4d78cd91036 0x32842f98acb102e 0x212425a811d124a))) (q (q (w 0x205c29c890710fa 0x25444a485071596 0x5600a89430022 0x4760aa815305e9) (w 0x12a2090c5f319b1 0x391446b415381ea 0x5567648adb095a 0x25a44888e0b11a9)) (q (w 0x150c50241ef9d2e 0x7bc472893f0a7e 0x23d20aac1551032 0x24d20f7c91713de) (w 0x2cc16d420b88ea 0x17a129c30b056a 0x10bc12bc35f1b8a 0x1f341f683eb02fa))))) (q (q (q (q (w 0x2a04344428d808a 0x77c14f820e8597 0xbc65a8805e85bf 0xfac21782f586be) (w 0x1f341e580cd07da 0x34ec071817b00e6 0x28d2039c57d008a 0xfb406884570752)) (q (w 0x1cc56f83cf051a 0x1ce022857d05be 0x38e05283bb05e9 0x29cc00983cd1a35) (w 0xfaa1b6c01b036e 0xdb405280e30792 0x11406880cd01e6 0xf2425084aa81c7))) (q (q (w 0xa7c68c81b701ca 0xf3456f436d851a 0x39c071828d06da 0xb0c1b182e281c7) (w 0x4400e428d836e 0xdb629084a2803b 0xe3e01784ad1c6d 0x6dc54f8adf06da)) (q (w 0x33417a83bb014a 0x39c2c180450f9a 0x38c1ec858500e6 0x332c6b943a999fa) (w 0x79c5cc805e879f 0x1f41e7801b0776 0xec0db8a9e879f 0xf3c56f82570776)))) (q (q (q (w 0x1141d480f302fa 0xea607380e500e6 0xf341f3846d1c0d 0xec0db8a9f15be) (w 0x3cc17a43cf9996 0x5f412b42f5819a 0x14ca17ac2f50f9a 0x1ec43ef86411906)) (q (w 0x7f414585ef158a 0x5cc0798dc70346 0x38d44a741738a6a 0x248c5c0892083fb) (w 0x25fc4a143db923e 0x12b41f9c9491276 0xb2c4068adb07b6 0xb8410381c503fa))) (q (q (w 0x5cc3e683870672 0x25ac71482390a0e 0xebc14f854d15b2 0x11b4213812515be) (w 0x119417a805b00ba 0xf3c00d83c907ce 0x742c180450752 0x1cc67e80e701ca)) (q (w 0x1f320b9c0e30b0a 0x8e606681fd82fa 0x13fa165c3cd06d9 0x2294170c6930872) (w 0x17ac3630d72 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,92367500042293),(1,139650057699387),(4,15089733908562725355524),(5,129758010237125),(6,115463853326510728799469615),(7,1071983716652630185),(8,2089179),(9,113261375938718),(10,9150666053128334041212),(14,136355080093915),(19,1333164457022914577),(20,136355616989403),(21,6641620594089442721928),(22,106665178669210),(23,9372081028507381694548),(24,528167416438742332364419928394006614114308),(28,71335294344902343807885467),(29,106663500767378),(30,8560329705972988919954),(31,1053964373293850778),(33,11275534473),(35,981897980142665818),(43,15089778950057228369924),(47,13691617436),(53,14942214005766452543494),(54,139104127639741),(55,1720571878760570927),(56,195720317820963),(57,1040431031067549847),(58,1071983718196175017),(59,1153060058978418864),(63,115461049606098145554186280),(68,112162736783514),(69,1044962122310475815),(70,106663500783767),(71,131955422773452),(73,120960977551519),(81,127242468005662085500534803),(82,106663500767381),(84,136904634491092),(85,1342132618984276011),(86,98966248038457),(93,11363577188362450542617),(95,10182981046451145187346),(99,69293230127625294488727193038730076176),(106,98416895131799),(107,116558635663509),(108,954862087519248530),(112,1252017190694215698),(113,1044934630694920343),(116,309512817329053221160864653332),(117,86871620378770),(142,11437233557518980227103),(144,1630372891680661578),(145,13577312605488443400233),(156,124522753891449939326877716),(158,8707921672961711882405),(159,1612350795918270511),(161,140749300818073),(162,8523418178686975017108),(169,999907979196276873),(170,345766766378200390107469254534626959777847),(171,209463877877798),(172,1270064574820999191),(175,2515273827054778924394453972156422),(176,115463853326510728799469599),(179,116560783286356),(185,1135006623242330263),(187,1603402427918065771),(191,14094348402491497693278),(192,1657386792661917765),(193,11437233557519181594646),(196,10847144907794861588519),(198,1080962874736508985),(199,128451984121095870547787811),(202,13209003790334295916614),(204,95668988608679),(205,70126183832651601798291609),(206,76776087758510870125051998),(207,69823805015482679592026274),(208,108207531667487255836811362),(210,15237474504785585840163),(213,8633950027638990168218),(217,10773132750418941878306),(222,13356212885382383886439),(223,94569275629730),(224,67103463590368790980288686),(225,98967590576290),(228,1049459123996237977),(230,1612358492499599401),(234,10846928735012546469922),(235,10847144907794660253730),(236,10847144912193109418018),(240,9445872497955748356261),(241,95668787273890),(242,126455112851618),(243,126455515504802),(246,77380144857965714686623917),(247,614074481177551579073395228692),(254,92919269892244),(255,1049442078613102752),(258,131955623403632),(261,1144034160575946835),(266,37782326334113491792052244),(274,8855500134100428792012),(275,77682376290324982141395107),(279,4686036005156035477589),(282,136355549708400),(283,70730351788226114873680031),(284,99517144998041),(288,2535581008154745324392071835992068),(290,178126521458757),(293,93090424327064095132295193),(297,11363739314099469885459),(299,918833841128571028),(302,116560783286393),(310,1914091971288031279),(311,115463336817676664395079716),(315,139652204839033),(317,99516339658888),(319,103365838463136),(320,1080961228892078247),(326,139100369002659),(327,61146779990770794055744428843531812868),(329,1369121227842879528),(330,1369155862660497452),(331,1369155862660481064),(332,1121516718034165913),(334,1153060606519386281),(341,6936791017816621072532),(355,4612194985665333264454),(356,16711901396),(357,2089167),(367,1044962118888398984),(368,77380587503252942859239580),(376,918837689419301020),(378,9408979008158592049308),(394,1878059875398467634),(395,948299853193923863182257569851),(396,1486240109874995269),(397,1612349146650714147),(399,6369414459848786694579663816376346),(400,10182981076687983411221),(401,52177918696914427649436388845980712978),(405,76472675572351267673178267),(420,76775645036653102304133232),(427,986400481131012268),(430,954862088324022309),(431,13691756725),(432,99517077889177),(434,1932132757136965712),(436,139101912670389),(437,1153060608600146101),(442,1720444884227678255),(443,210015244214303),(448,594281949503504287544094998620),(455,9372081032906099441876),(461,1878046129221296178),(465,1135009369202589759),(470,1044959922079948936),(476,1459212463857246274),(481,116561924366530),(483,179225630400578),(494,14228324473),(496,108314982973596),(505,108208011521562439939194918),(523,1657421977235603536),(537,131957301846222),(544,13208364209366475874383),(545,38387564223372725196677199),(546,116556621914166),(553,16107839691),(559,1044962122311393487),(565,1513271052884099148),(569,139104932954299),(575,14757800629119163580434),(577,1603335349118591012),(581,126034132639500296744484900),(582,11476992165),(583,93090424367598141247471652),(587,1071985918628880557),(597,122058811130002),(610,76775645036653101095714910),(613,1040455772025512107),(616,8191345281055143182492),(638,138553297944788),(640,8670969634170376511647),(659,71335294173751263377039523),(674,14765695171),(680,129205166956698),(686,23891640325),(693,1044962122311000235),(703,1053941276435390516),(709,23575750718061234219982854),(710,1711436581904424997),(715,15436439719),(720,138554169589859),(722,138554573168797),(726,15385080012813586153514),(737,1711436583582261277),(738,63140905975321729185755990396451733508),(742,1720444884228071486),(743,1711436585461260333),(752,25502392397),(754,138554573168874),(755,14020660531782445146172),(757,8855504637149964837036),(769,9371999958215322099796),(771,1612347497383387183),(782,140754603090151),(785,9445881516150992003248),(794,112161730027669),(795,195720250826797),(798,1153024871250673839),(807,8670969634171584471212),(811,1622111),(816,140754468569264),(817,9445818460807802511536),(818,9335137998565172445353),(822,237501088940082),(828,16980582632),(831,140754200436905),(839,139104932552872),(843,579387977797812130688010534940),(850,4685968447312394436646),(851,14093884488297558556734),(856,140203907596463),(864,16980582641),(869,14351864145614343290884),(870,1058449279075893421),(871,14499438098204019703812),(872,1769969080590188548),(873,14647012050793696116740),(874,208915598368797),(875,14942159955973048942596),(876,14794631044877875544068),(877,15089787958356128956422),(878,4612194985665668808784),(879,572015983461122086),(880,19932323896),(881,9150395774467387613225),(882,69827377897575),(883,1144052859925217334),(884,229253677752355),(885,129204562968722),(886,14315015698961427202052),(887,3416427),(888,14610163604140780027908),(889,14794640053176776130566),(890,14942204997467551956996),(891,15975263202939601338387),(892,14351918195407746891782),(893,3449141),(894,14610172612439680614406),(895,4686036005155968368732),(896,33852800861986789043453958),(897,12550840484),(898,130869835760325128897200163),(899,126034132481866612198375459),(900,3252501),(903,3456766604104390090580079209756419800803966982),(904,3186971),(905,3219739),(906,215509514117186),(909,14351972259497553444882),(910,1333096279584350225),(911,1720444884227596335),(912,233103042428978),(913,231453774987314),(914,235302065684530),(915,3514715),(916,3219749),(917,3252517),(919,3252519),(922,3449129),(923,8781695141208057561246),(924,140754468700341),(925,3186987),(928,213860246675522),(930,116556353183785),(931,1765437995051483176),(932,1597590),(935,129205234262179),(936,1490718417781882920),(937,202317723713553),(938,3547445),(939,1139540462862295221),(941,3449143),(943,3547447),(945,3383611),(946,3416379),(947,563006583974764585),(952,2535581006037317224051904484605958),(954,9372081028507381432372),(955,3383643),(957,3219781),(958,3252549),(960,1720444883825385566),(962,3252551),(964,3187019),(965,3219787),(967,3318091),(969,1747458233507364940),(970,14899650739),(971,4169446090902021226537),(972,3416411),(973,229254751731762),(975,3449173),(978,8228243272802927861938),(979,8892389113699948421276),(981,1144031415488200825),(985,3514721),(986,8892393622247847714991),(988,103366643851434),(989,563016481458839608),(990,3481957),(994,208915598770267),(995,11363577187812761837597),(997,3383659),(998,92919471218836),(1000,3481963),(1002,3187055),(1004,1711436583582212125),(1006,68726054101069),(1009,92919471218838),(1011,227055728476210),(1012,188181697009966716149051817988),(1013,1085495069048856744),(1015,1071985919098699949),(1016,2040039),(1017,815249400364548244),(1020,1720444883825385563),(1021,628946084214071732561583390922),(1025,130306423758996),(1026,9298240007366606422164),(1028,572019282264440900),(1029,9150639029325103300719),(1033,38387564232380472663433271),(1034,76171182144862936817508547),(1038,14094366441079263076446),(1042,37782916629923850497703956),(1043,11437526295343385714710),(1046,15348263060567642005554),(1048,4612194957624632320041),(1053,14647124667723489001476),(1056,9298240003514221715480),(1057,15168086163),(1059,14295793821),(1063,1135026967160651972),(1065,210015244656719),(1066,144292685089085652270550895188233391587332),(1067,120410819035308),(1069,12617949347),(1071,1071984270166769859),(1073,959381083128357000),(1075,959381083598143624),(1077,15772180658),(1081,15772065955),(1082,9372081028507381481530),(1083,13209012797536503578694),(1085,1720444882952609847),(1087,131957099831405),(1089,195720318378052),(1091,130304208838818),(1093,120960977592474),(1095,113261375971486),(1097,16175161575),(1099,8560244127685135581320),(1102,116561924366499),(1104,2515296122368746694291070814126084),(1106,140204712886453),(1109,128653061988458),(1111,1603402427918024807),(1113,13171245517045613633572),(1115,10920747242002669969446),(1116,8892393622247377756318),(1119,102264782921786),(1161,14094393464880010092638),(1194,117111143178393),(1196,1071986469458452675),(1197,3121509),(1198,563016481458847800),(1199,14462598659850004201478),(1200,1711436585125765173),(1201,1582191371073917402547305542893572),(1202,2089298664070889265111775794298884),(1203,1892574),(1204,1720444884026351671),(1205,12550840474),(1207,139104127639708),(1208,2761035),(1209,3383607),(1210,12765570287405265018909),(1211,11437553315291949621270),(1212,1071985919434211494),(1213,1603407919570575428),(1214,1062978719374139562),(1215,1612350796187099174),(1216,1711436585461702747),(1217,14499483139698522718212),(1219,8781708649255677542556),(1220,116560313409685),(1221,139103053766828),(1222,15772475570),(1223,93695551328666912121307177),(1225,1896085269292834854),(1226,3481959),(1227,4464382312605236477972),(1228,544997684500004920),(1229,954865384107442239),(1230,1053958868621434964),(1233,130857655820451),(1234,130305752391836),(1237,1630371791967707210),(1238,1085496718316355754),(1239,1630365194897940522),(1242,405370151186817093),(1243,1342104578082299938),(1244,8855491124149307170868),(1245,195720318345252),(1246,3383655),(1247,1603343596931948585),(1248,11363757331797856657444),(1249,1892502),(1250,140754468831413),(1251,140204713017525),(1252,127008760996006),(1253,4685954936513512489010),(1254,195718640336932),(1255,1711436583984914485),(1256,1896077572711030825),(1257,140204713017564),(1258,124258371535043),(1259,195719982514212),(1261,208915598630972),(1263,24764162104),(1265,3383679),(1266,14295400541),(1267,210015244574799),(1268,2072825),(1269,4464364296557258113044),(1270,16980213949),(1272,120409812099222),(1273,210015244476478),(1274,4058747612061388652585),(1275,3416445),(1276,16980517077),(1277,14056842373115293614154),(1278,120960574922947),(1279,129207314800794),(1280,1342130966160039973),(1281,3481897),(1282,4464607518428148195369),(1283,4685981960860928294960),(1285,140753662976160),(1286,1603350194404778020),(1287,4686035994707587719221),(1288,210015244378174),(1289,2039977),(1290,25569468472),(1291,544992184458739750),(1292,25703686200),(1293,572023679438274616),(1294,3449209),(1295,14765695181),(1296,17181909233),(1297,12986931216839401267231),(1298,1153060609002537121),(1299,3416421),(1300,572023680512278584),(1301,3416373),(1303,210015244394575),(1304,810737553594581141),(1305,16712081639),(1307,1612358493171146790),(1308,196819494158374),(1309,196819964190790),(1310,1612358493171146822),(1311,12765570287955625025562),(1312,139104396091548),(1313,140754603090095),(1314,37782326334113491792052260),(1315,13355938164705535516714),(1316,1720444883556876367),(1317,1044962122311262411),(1318,11363446581224343371796),(1319,8560329705973794521246),(1320,23892639749),(1321,8781713157803040268458),(1322,11585118262331840045082),(1323,1711436585461309493),(1324,193137688850243785514731831302),(1325,495455339551440964),(1326,2924855),(1328,208915598319661),(1329,4686036005156035461182),(1330,130857656189159),(1331,27918278712),(1332,960756323050346804231322861572),(1334,128651249950725),(1335,1896084170183860260),(1336,14899863702),(1339,16711999657),(1340,140753663131817),(1342,139100369076372),(1344,119860995530845),(1346,140754468700317),(1347,16980517083),(1348,13135225823437870047300),(1349,15386052784834734514226),(1350,13355951675504417628234),(1351,1139539910891815085),(1352,14228742341),(1353,470968576149796767899684002923542193684484),(1354,63473212942080005790860637184259653638),(1355,563012082405703748),(1356,8892389116999288766630),(1357,208915598762076),(1358,7343049350197241128486661276581930),(1359,788222854529573000),(1361,195720653922372),(1362,38387453335714659312222246),(1363,208915598762044),(1364,38387453497865138430525490),(1366,15772115107),(1367,120960574455877),(1368,208915598770261),(1369,8892402629447102455981),(1370,1612358492768493606),(1371,1720444883556851791),(1372,11437260581316170539030),(1373,139104932823227),(1374,1612358492768493638),(1375,210563725279268),(1377,195720318378020),(1379,544994935116857380),(1380,202317723713613),(1381,1720444884228071518),(1383,14228070454),(1384,114362363740231),(1385,208915598368813),(1387,1612349146650828835),(1388,1818819),(1389,3449191),(1390,3137895),(1392,13208364209366475661353),(1393,878300893853974677),(1394,17114734830),(1396,8818602137952718307482),(1397,1603340847884443689),(1398,1144042956669296749),(1399,14351949740946371952644),(1401,17181958255),(1402,126038375449184045097173028),(1403,17114734827),(1404,1612350796187099206),(1405,1117024664621211816),(1406,66801195250985285234892936),(1407,954862087989067925),(1408,563016480049299512),(1409,563016481123303480),(1410,209465488818270),(1411,4686036005156035477596),(1412,4686036005155095937084),(1413,11437553315291949621286),(1415,103366643851418),(1416,119988322814695694584037380),(1417,1085496718383702214),(1419,1711436584052023349),(1420,6494033129601171218568),(1421,68726657818669),(1422,136904835817684),(1423,14295793685),(1424,1711436585461702748),(1425,17114833118),(1426,4685896365526550503446),(1427,71939757146614470708412578),(1428,3481969),(1429,38387453542908282603651134),(1430,4685981958111276711986),(1431,12175328514744127152194),(1432,196819494387719),(1434,8458074322377180914065677656301584),(1435,846776247090700436),(1437,140754468831419),(1439,999919528095088794),(1440,1657393389933281360),(1442,959370086871089299),(1443,2040049),(1444,2089209),(1445,572019282264277054),(1446,3449189),(1447,130304678707373),(1448,103365704229024),(1449,11363464597822077575204),(1450,1044943978355826841),(1451,128656686538949),(1452,32644797429120939409686569),(1453,15705358435),(1455,17181958303),(1456,207996898736464508075831853060),(1457,140754468700347),(1458,12483723315),(1459,14094393464882962882622),(1460,17114800369),(1461,13020446866),(1462,1878054926790860850),(1463,1458275),(1464,139103053717676),(1465,544968543952085028),(1466,8671010170415783207082),(1467,93095405637018588191014948),(1468,131957302050973),(1469,11585127268431583174682),(1470,8671014676765800259753),(1471,13135541006139734458404),(1473,314470019054511214022663528498),(1475,9445818464106941358256),(1476,196819964190758),(1477,11363464596172608577555),(1478,1080980467190964308),(1479,8670987641972017627331),(1480,122059616534681),(1481,9372026955617991974970),(1482,7158151949999670575255),(1483,126455917600820),(1484,815246651652620424),(1486,1080995314088116392),(1487,210015244181535),(1488,11437481256048577101871),(1489,1062978720179642575),(1490,1711436584051974173),(1491,208915598319645),(1492,11437233557518980341782),(1493,132507057873052),(1494,1004406083547447455),(1495,1153024870512304281),(1496,1153060609002922172),(1498,1017936125225369795),(1499,1085498367583994054),(1500,10403119255),(1501,8670987650768714547362),(1502,8892402629447102578844),(1503,8892402629444485013660),(1504,99740549559793661095010370),(1505,1144034160576274525),(1506,128651249950774),(1507,990912327766794394),(1508,92369178271801),(1509,117110136520861),(1510,1040455772294119619),(1511,52178243255081260602010120081843200026),(1512,127558315794568),(1513,14295793757),(1514,8744815149014570197146),(1515,11437260581316170539046),(1516,98967321780281),(1517,206720266993785),(1518,98966248038452),(1519,229255087276082),(1521,126458065084500),(1522,188180185373013794954013704196),(1523,210563054059570),(1524,4685914399168258334775),(1525,1080994218401947820),(1526,37726237701609613682603340368872850858710633857028),(1527,179225630400581),(1528,140754468823253),(1529,486442641329258546),(1530,1603350193733214249),(1531,1703910586891928834940339568640004),(1532,15121510078609214046209153087049875460),(1533,1148547113099509926),(1534,11363640238757300838436),(1535,15532644931812305838116),(1536,21103076649220553042591711637287256068),(1537,119860995498074),(1538,1607847196761096272),(1539,1342104577746755623),(1540,229256563843149),(1541,13208440772759499759657),(1542,2679109),(1543,139654620758101),(1544,1144041864204927194),(1545,7383678546518012194749183076696100),(1547,1878054926790713394),(1548,1878059874593038386),(1549,126038375449184045097173033),(1550,14093884491596093153335),(1551,11585118262331840045098),(1552,569483248557709473859642834972),(1553,122060421251162),(1554,102266125508775),(1555,954862085169905721),(1556,1153060607122931818),(1557,1892375),(1558,102816283992218),(1560,14093884491596361588791),(1561,8744603470484557111450),(1562,3137899),(1563,1603340845535633449),(1565,128657827389637),(1566,1153060608599883932),(1567,1896074272699867186),(1568,959370086871089305),(1569,116559507824680),(1570,9297996781647626756220),(1571,12987016786332638355488),(1572,5111756551216446610158013136617644),(1573,4612172461069388365874),(1574,98966449619093),(1575,120410818715801),(1576,136355146301539),(1577,2974053),(1578,1724175665335251888982071854546948),(1579,230905831325756),(1580,10920724722354997215240),(1582,132507124949218),(1583,9372026982009962094644),(1584,8855473082259450224692),(1585,128654940856372),(1586,1711436583582261301),(1587,4169446102448839639090),(1588,7527113854721228750996),(1589,1116958682111189033),(1590,1751954682080706564),(1591,90069069184355891866329122),(1592,1004406083547381919),(1593,544994935116832809),(1594,102816485359786),(1595,1139510223473770644),(1596,139100771729578),(1597,1801489334609272867),(1598,188185324230183448801647394820),(1599,17114800366),(1600,1486237360290619461),(1601,1135039061720694877),(1602,307032101584110996091390001156),(1603,856711333598889031927612530770),(1604,195719647174733),(1605,14021128846211247677481),(1606,1459212464327065669),(1607,107606351877260708879630372),(1608,117572721930475793989894150),(1609,1630372891680661546),(1610,128657760411800),(1611,14647174186978827886626),(1612,13208364209366475989071),(1613,52178243255081260601996605983754985491),(1614,846779546229661869),(1615,1711436583985127484),(1616,1878054926387961875),(1617,208922041360492),(1621,1720444883825385534),(1622,108504708255088173711245348),(1623,8855491067518686625846),(1624,1720444882751307807),(1625,140754603040999),(1626,1062978720179380399),(1627,1387139475112747028),(1628,188186834760201105790816354310),(1629,14228070417),(1630,117110539198617),(1631,140749300801685),(1632,1062978718233223331),(1633,119860593516741),(1634,15906611389),(1635,1135039063399309484),(1636,121508585619613),(1637,13020602547),(1638,11585118260682169860122),(1639,140204712976559),(1640,136905037144261),(1641,132507124949145),(1642,932356736383549611),(1643,38387342839913744695730217),(1644,1630365194897940554),(1645,108208232855467524713939002),(1646,179225966002247),(1647,139100771754154),(1648,116560313131065),(1649,9445818464107210014889),(1650,107605761446326966176481300),(1651,120960574726297),(1652,13355991186),(1653,229255422951492),(1654,1711436585461702741),(1656,1765472632016846924),(1657,846779545692692634),(1658,195721459228708),(1659,1603350194001715241),(1660,15906545853),(1661,1720444884227645487),(1662,14295670937),(1663,778311),(1664,15168135349),(1665,8560099994902725992584),(1666,9372081028500267327591),(1667,117269973957713831009583108),(1668,94569275646117),(1669,208915598762075),(1670,103366241173541),(1671,1878100562362212459),(1672,8781713157805590405283),(1673,1711487719396319340),(1674,131405465313438),(1675,1085464278562291865),(1676,1044931881915941017),(1678,136347495391283),(1679,140754603040943),(1680,140754603040975),(1681,14899470489),(1682,131957099700278),(1683,9372026955621683495024),(1684,64079709988103594253148296),(1685,195720318345284),(1686,102265051635863),(1687,1837514832556367938),(1689,837761893560393765),(1691,179226771349575),(1692,4605276765550311644441555680910001317462802438),(1694,13356212885382383886434),(1695,10404224894390134603803),(1696,129205704016052),(1697,131951596871792),(1699,1873567271356948535),(1700,106663500832919),(1701,1657386792662171727),(1703,1818831),(1705,92919001432212),(1708,837757502024245384),(1709,119860459299015),(1710,16712081577),(1711,527421698712905554112838803506),(1712,1603343596663513133),(1713,210563859537958),(1714,131402915176610),(1715,9335124487216131555484),(1717,199567937781810),(1718,130304276013204),(1720,103915929772194),(1722,121510733455532),(1724,107605761603952953134563373),(1725,140204713017531),(1726,269893900405549592242462785540),(1727,15503630499),(1728,8634031051746929598548),(1731,145655974592827369775372087065332959723524),(1732,139101912670395),(1733,13691756731),(1734,563016479982190648),(1735,208915598811227),(1736,1153060609002799285),(1737,846776247694729379),(1738,139104932946133),(1739,17114734814),(1740,4685936917166395187255),(1741,14094370921041806483550),(1742,1153043014333464745),(1743,8781708649257691013290),(1744,130857387237542),(1745,229256563884123),(1746,127008827957394),(1747,1040440927007817886),(1748,896325414856021191379609542754),(1749,1541591888941272553707278082113540),(1750,1085498917339250839),(1751,1076489519061254295),(1752,1071983718196101275),(1754,1071983720075387046),(1755,127006948999314),(1756,1080992565509857332),(1758,140202699243687),(1759,14967070894),(1760,17114652846),(1761,1053941277240696884),(1764,140203505017054),(1765,1080991467743789192),(1766,8707921670213134147747),(1767,8560307176430248681608),(1768,1053963273782206618),(1769,1085494515132055688),(1770,846776247694762153),(1771,118477608298068373619736582),(1772,544996034964029478),(1773,108864671596697),(1774,107602220121856116385284149),(1775,873797844385079445),(1777,139104060407995),(1779,8707709974640019710116),(1781,74962256307203669542961260),(1782,1053963273782337690),(1783,1135043461243666541),(1785,628943059833185561376759619642),(1786,76168968220261088685293666),(1787,959370086870974617),(1788,9408920470160737550495),(1789,140204713009365),(1796,139104060408012),(1798,1053968770869780564),(1799,1612349146919657510),(1801,13135216819544397938756),(1803,9372062984418702459000),(1804,9372080998817211940988),(1812,138554573144173),(1813,139648178307193),(1817,138548666663033),(1818,138552693194873),(1819,9372081032906099441784),(1820,1711499815500619836),(1825,116560715784250),(1828,986394983572717723),(1829,8117553791814291906722),(1833,74962256307206961366515768),(1834,9298212981914779746415),(1835,113261375930526),(1837,1144013269855313977),(1843,1693493114512507006),(1847,8191345281054606319778),(1853,112162334195860),(1856,120960574529689),(1857,1144016572014461054),(1863,13020651699),(1864,15168192699),(1865,8707921672961711890605),(1867,1080992568865448047),(1868,128657088520298),(1869,136355147055210),(1871,13577366650333441122352),(1872,1148550411970019503),(1873,4259929638372363518329334689455885696635027460),(1874,1135006073419169829),(1875,122608030015637),(1878,136353670168696),(1882,14094393462680986837086),(1883,846773497237790869),(1886,990912328840593594),(1890,106663500800151),(1892,126458065264742),(1894,9372081028500267327595),(1895,113811936993429),(1897,124806113853605),(1901,13134838447348187054133),(1903,1040455773703495846),(1910,8191345281054807646380),(1911,14094393464882962882654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475392 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x79c1f38b9907c1 0x14941b6c07d08aa 0xf2417a80e7008a 0x5cc072828d0076) (w 0x161400e8cfd0472 0xf24251807301c6 0x3940b9828d0076 0x10cc21886988077)) (q (w 0xfac1f3858308da 0xec25440738776 0x30c1468ce881c7 0x38c01d804501fa) (w 0x7417a852481c7 0x34642be858506da 0x1cc02f81bb0546 0xa345b580e30792))) (q (q (w 0x30c068823906c6 0x1f8c0bd804501fa 0x2a7c00940738076 0xec25340e3836e) (w 0x3f406180e319d2 0xec3f1817b008a 0x6ee256802e82e7 0x15f42c28521071d)) (q (w 0x3440b98bd10b06 0x1cc01d804501fa 0x1cc01d8a7080e7 0x12a41e484aa82e7) (w 0x5ec039817301c6 0x11407e87e30186 0x66c107403b8076 0x19bc1d74073808a)))) (q (q (q (w 0x34640ee81c28187 0x11401d82a91ba6 0x38c1308b5081c7 0x374c68c888f02f6) (w 0x38e02282df0552 0x83c10682a30385 0x24cc26c892682e7 0x7ac6d5419b9502)) (q (w 0x26ec3218071048e 0x8365a688ae8387 0x17a107c5c91a0d 0x28f448842399baa) (w 0x4b46be428d922a 0xb7e3428689083a 0xbd64a98d050d3d 0xdb649985bd1259))) (q (q (w 0x24221c7caed12a5 0x111448443a9978a 0xf6e5e18952879f 0xf864a9850b1265) (w 0x140a203c5471a01 0x141c4b3441180b2 0x10be5ff8c56883b 0x22d2222c51b0945)) (q (w 0x163a22bc89f0022 0x36b222cc3f70c0a 0x11864e18c5d01ce 0x293a236cd650ad9) (w 0x254a249c4a102de 0x1262255c92909ce 0x2ec228cc49b086a 0x4c72b451d8d8a))))) (q (q (q (q (w 0x147e283887a8027 0x159a297c96f0d31 0x150e524860d089a 0xb5c09982511909) (w 0x2d7c009425185b6 0x1af42b3cd1f1a42 0x16163bb8c868b03 0x259c2d1cbd11b95)) (q (w 0x18d22ddc3d10af2 0x17f624a8499086e 0x1a8a302cd811245 0x219230bc69f04fa) (w 0xce01980350306 0x18b629185210025 0x201a317c0e71385 0x30942d946318eee))) (q (q (w 0xb5c0998bf68c73 0x1aae0d48005196e 0x78a35bc4751895 0x34c02f47198322) (w 0xf4403a80128e7b 0x2ef203ac5210a46 0x151c54c479d8a8e 0x1e9c4b78cc68f47)) (q (w 0x18a42a38ba30fde 0x102c28b84cd0282 0x73c50b47a793fe 0x239c4688bd90f5b) (w 0x188430f80128f83 0x45608a84d28c43 0x176432f84270f39 0x254a3cec61500b6)))) (q (q (q (w 0x10dc24f47e58d0a 0x5e44b78257198e 0x35b4402449f9ada 0x102459347ed8aee) (w 0x2cdc58782c516d6 0x25bc0368a7d0276 0x127c00986290fda 0xf6424e413b8aee)) (q (w 0x35b42a38b710ae2 0x35b431581df100a 0x80c1c343d98aee 0x4ec3f6806d05d6) (w 0xef424e413b87b2 0x29f459b82c516d6 0x80e6b6806d16e2 0x39ec2f686151891))) (q (q (w 0x2df410188031ada 0x2f3209dc5470276 0x166c2b44203885a 0xef41e58bcd07b3) (w 0xb0c0658547007a 0x10e424a413b8276 0x18ec00884128813 0xf2c5e685691496)) (q (w 0x17a4151820903be 0xef420485e904c6 0xb0c337803d13f2 0x104e2be813b058a) (w 0xf2c2b4864b00ed 0xb14161866f007a 0x15f409d85e50552 0x19bc01e82030826)))))) (q (q (q (q (q (w 0xef42be82c50586 0xb0c162857d007a 0xd7c11c403d8cde 0x10dc20440779796) (w 0xf601e80770277 0x80e2bb82a90411 0x232211cc5f31291 0x242a204c905060a)) (q (w 0x29f2209c8cf060a 0x19bc2a4854b1bbe 0x18a43158012893f 0x10b46ad83d88b37) (w 0x18e45fd43d98a8e 0x293a2f6c5470c4e 0x98c0df445f88be 0x67e0cf80128c73))) (q (q (w 0x231a1eec3dd1d59 0xf9231dc8cf0be6 0x150460b464b877a 0x1fb64fd87c48a83) (w 0x8cc679480389ba 0xbd617a893c900b 0x2daa410cd8b0661 0x17746ce40c98192)) (q (w 0x2aec23986c30d1e 0x142c583447386a6 0x35842e581c28bbb 0x26bc54989b68387) (w 0x1e341fe85b7140e 0x27c22386d30e7e 0x2ca451f84bb0ea6 0x205c40d87990dde)))) (q (q (q (w 0x1c8c598869f0316 0x11d451b85f9147a 0xed41db802515b6 0x136449a409f8a6e) (w 0x205424b88568b97 0x1a3e21a849a892f 0x16ac2d9842d081d 0x20a616083349047)) (q (w 0xabc5758a5d131d 0x1b3c1d98982906f 0x20de17d8836907f 0x11062fd84410c81) (w 0x4a425c1cf1215 0xb9230cc6190c36 0x142c565485781ae 0x223e56e8ae090df))) (q (q (w 0x15a2170c2e10d29 0x17cc409446d88da 0x1a5637288da8ad3 0xc62457c5bd11b9) (w 0x1d0c3c7806b0a2a 0x1a9a28ac449043a 0x82c49446a786e6 0x2be0578b6a8417)) (q (w 0x24a23c7c83b0de1 0x11d448f48bb9336 0x142c48e48c19256 0x25b61fb8d8692af) (w 0xb161628db708d9 0x11b6497850b0989 0x233a262c5cb1251 0x18c425e45cb9082))))) (q (q (q (q (w 0x21061b98a0e8c63 0x2daa42fc3d510bd 0xe224c2c5490a96 0xb0c162499184be) (w 0x128a4cdc66f058b 0x18842b7499f8a2e 0x19bc5a289848adf 0x37441e08634930b)) (q (w 0x26866ba84950932 0x26dc286847d12e9 0x1cec37c86cb00ae 0x36923bfc7790efe) (w 0x1a430840e581ca 0x72405449a780ce 0x2fa423a89228393 0x1c0c173891501a2))) (q (q (w 0x26a60c881e485cf 0x2fa423a8cfd1245 0xb9c2468c749363 0x142c4d88b930582) (w 0x24e44f4894b0a6e 0x23cc01d89050fe2 0x3162173cb49129a 0x1c024d8c1cf05f6)) (q (w 0x7c40b081cd0a86 0x1ccc3ac87c3102e 0x1aac3c74701839e 0x28ac3cd848b1916) (w 0xd1c3808a2713ee 0xbec0d78a45068a 0x211429b8a1311be 0x253415788a910f2)))) (q (q (q (w 0x1fc449c89051692 0x252c26e82e701da 0x162a173c67b0d86 0x26c40e6854302c2) (w 0x1d6439981cf05f6 0x237a0e6c8170f86 0x21e40e685439426 0x253449c80ed1152)) (q (w 0x1fc4173892f0022 0x2a414c88f3055e 0x736173892f0fe2 0xabc29b82fb1835) (w 0x24e40e685430b17 0x1fc4054829911e6 0x73648282e7125e 0x14ba173c4dd0bb9))) (q (q (w 0x36c0c145438672 0x151c3f785ec8bbb 0x51c12f805e8bdb 0x1aae21c838b0712) (w 0x199c34284870aa9 0x10e42f584fe890f 0x52c0f0826312de 0x7861b187390d26)) (q (w 0x350a2f5c2af1209 0xd8c4a482351882 0x8d615685eb11e6 0x2df400986290e6d) (w 0x18a642186ea8bd7 0xbd2375c1cd1191 0x5c07542f587c2 0x5e00b812481d7))))))) (q (q (q (q (q (q (w 0x362092c0190249 0x2445b540198032 0x29e0538b6a8123 0x2daa062c0c516d5) (w 0x46c5b540c18182 0x45e08b8b6a81b3 0x6aa065c0cb16d5 0x14fc22c411b81b2)) (q (w 0x116631385ec8357 0x37e22f6cccb1729 0x14dc220473782da 0x55631f81548883) (w 0x36ba0e1c0550385 0x152c052473982de 0x6a441f40a58a92 0x1e3e36885570aaa))) (q (q (w 0x1fbe15a80b705b5 0x16ea41fcc091d45 0x27a448c45bb8086 0x2d244888b471726) (w 0xe9c24a48438fe2 0x26c643980ca9193 0x26ce4218e43122d 0x1e6c50682d10d0d)) (q (w 0x26de29b8a2713ee 0x7b63d181ed1849 0x276617f82af02c1 0x32624eec1a90ab1) (w 0x4924f0ca490c1a 0x5a4f7cec502d6 0x187200bc9ef02d6 0x11bc32d461d8d7e)))) (q (q (q (w 0xa9c02f49ef8aea 0x231e2de88c693f7 0x38a24ffcb471bdd 0x27fa504cdef168e) (w 0x27fe71483a90606 0x16f44904a0f91c6 0x229c41f8936945b 0x22ba51ac5bd0ba6)) (q (w 0x197a457ca0f13fe 0x39422f49ff8c42 0x39625384a301ce 0x210a101c1b70405) (w 0x22bc5804a0f8006 0x2d1c43f4a3d8d02 0x292e2de89369493 0x1dc73d814b0a09))) (q (q (w 0x29760d7826e949f 0x21fc2588cd3118d 0x231a52fc87f0c42 0x18be52f84b10c5e) (w 0x21fc3178a331bdd 0x292e525862f8d02 0x18b252fc4e51749 0x29ae43f85b51d42)) (q (w 0xce43ff83650719 0x160c4578a3d0cea 0x18b415086250cba 0x16d42838a6b08ca) (w 0xdb426e887f0d7e 0x21fa1b2c6810022 0xea21b2c3651b2e 0x370c5d38a35173e))))) (q (q (q (q (w 0x12b44638a2d19fa 0x27dc3178a6d0962 0xd941c78a4b13ce 0x26544f18b310d02) (w 0x2d6c3fb87fd0fea 0xea21b2ca4b0c5e 0x231c67e8dc305fe 0x19d425684b1145a)) (q (w 0x2d521b2c68106ca 0x37ba1b6c3c9077a 0xd9634083651492 0x2e421c6c3c90c95) (w 0x2f4a1c7c62d1a9e 0x27dc2aa86850762 0x357446943a9944e 0x18be0928e8e8c4b))) (q (q (w 0x2512325c5471d21 0x1baa32ec94b1926 0x12c445e487f895e 0x17fc2898a28915f) (w 0x2fc0028c9a918f 0x91c13887e8945b 0x2ff2138c6410c92 0xcc22c6c3450b1a)) (q (w 0x2c741624a35823e 0x363a162c5470ce2 0x25a41464a3d93ee 0x1fd44ca89e310ee) (w 0x341449e428d8ffa 0x252c2f889449493 0x2d2449f4a4b927a 0x29ae2bc8e970be2)))) (q (q (q (w 0x3a5c5358b49128d 0x2d244a64a6b8af2 0x29ae53585791d2e 0x26465b88cc51321) (w 0x24b2536cccf0c59 0x19f2539c92f0be6 0x152c0654a6b94d6 0x1d44b34a758a92)) (q (w 0x29fe06582e494f7 0x27a44a68ced12a5 0x162c3e14a81928e 0x2a6666884949507) (w 0x363c54d893509ae 0x27a44a989290bca 0x2a064a3894d1502 0x24d4105850d17d9))) (q (q (w 0x90433e85790152 0x214444289290956 0x254c29c85b7116a 0x26d43bf82449543) (w 0x19042338aa10902 0x1c0c42182191d3e 0x69c0d683970832 0x254c67a8a890346)) (q (w 0x16dc4d78cd913d2 0x25345358a1311ca 0x22d44288885128e 0x1f44594880d169a) (w 0x2a044038777101e 0x2a044e8880c9543 0x2a8447c8947129a 0x2a0450988e49503)))))) (q (q (q (q (q (w 0x16c422e840e9503 0x28cc550440f8b56 0x2a2162c0a9058a 0x1f141d8893512aa) (w 0x24fc3db88071a56 0xafc421445d8b8e 0x69c3c187030d9e 0x113c50683c70346)) (q (w 0x15945c483b5169a 0x26f43f38a97101a 0x24a410584c51a26 0x212c67e81c908ba) (w 0x24fc29b8851110a 0x27a44a985c70cfa 0x17b20e4cb47129a 0x19c443584a70a9e))) (q (q (w 0xab429b8565078a 0x1176537880c857f 0x212e49f884b11c9 0xea434280a90989) (w 0x212c15f87c313ee 0x171c540893f0a6e 0x27a45a3894d12a6 0xf142188866857f)) (q (w 0x125442385650a06 0x20341d8820b15b6 0xf6c6c78a971896 0x254c2e38537126a) (w 0x129c24b85ec898b 0x15945c483c50bde 0x1f0a24bc8730a6e 0x131416284970752)))) (q (q (q (w 0x171c540893f0a6e 0x724021894d12a6 0xafc47289e9168e 0xafe21883e68393) (w 0x7263f8884b0391 0x2532162c45d1b1d 0x24fc0d782c5168e 0x254a22ec0a9126a)) (q (w 0x72447c845d13d2 0x37ca22ec7f111ca 0x28343de880f12c2 0x24fc47281af0b8e) (w 0x23e45a3894d0fe2 0x36544a941c98392 0x11745a38a810392 0x1176285892e8393))) (q (q (w 0x142c1f086e51255 0x27c40c43e188ba 0x24cc49e82f51012 0x38a41c0894b128a) (w 0x27a41f0819b005e 0x72433e85790152 0x111c04b88548703 0x12ec56481ad073a)) (q (w 0x65418d8491097a 0x27c3cc8b2913ae 0x2d343cf8adb0e46 0x14dc40c88171036) (w 0x24f452482f508ea 0x2134471894b1266 0x124404a86d0812f 0xed41fe4095952e))))) (q (q (q (q (w 0x257c3c580950832 0x1a8c30b85ff02b6 0x278c406879f0d3e 0x12f42e38685100e) (w 0x1fb44038777012b 0x20f445188710d0a 0x1b942e388c11256 0x162404b887f0152)) (q (w 0xbc0cd83e10702 0x19f42bc80a913d2 0x12bc2e540978392 0x6c2a7840e813f) (w 0x45420680ae8637 0x254a08ac14d0292 0x12ea1c0c3db0d12 0xf6e1e38447089a))) (q (q (w 0x5c21f0cc0d0771 0xf2415f440f975a 0x211c02180cb00be 0xafe4aa84950936) (w 0x24a44678cfd1ccd 0x11364a884ad0962 0x28346b08537018d 0x289c45a89c3127e)) (q (w 0x5ca063c5c711f2 0x14dc00e81a30342 0x124a0b9c55f141a 0x151c3d389670afa) (w 0x9c20b9c173127e 0x2e9c67a84e90a62 0x7140b989470d0a 0x396c06380db0306)))) (q (q (q (w 0x12c446780451216 0x289c4a888b510a2 0x258448d87c5126a 0x254c2e389f711f2) (w 0x13ac34540c783d2 0x322c5b04173868e 0x31cc184853b0b1a 0x5cc06388e5186e)) (q (w 0x254445a885111f2 0x27dc51389530b8e 0x265459487f71456 0x11343fa89730ffa) (w 0x2542063c481129a 0x1f92063c0c70f56 0x1fdc4fb80c70956 0x25344a985c7089a))) (q (q (w 0x270c0b780ea818f 0xf4400e40eb92ce 0xc7a0c1c3e707de 0x2b8c24d41a1867a) (w 0x284c0e44271877a 0x2c02226c0110393 0xe641cd445d89ca 0x12464fb8c648737)) (q (w 0x27dc19f89e50d11 0x2252248c4911136 0x2c416c849785fe 0x28ac19f82b10922) (w 0x22d46ae80008923 0x1b9445a44ab9692 0x22a44fb8a56898b 0x124624888ad0956)))))))) (q (q (q (q (q (q (q (w 0x27dc340819b162d 0x1bac12588de8957 0x16aa125c5730af6 0x1b1c2b981ed83da) (w 0x179c49185470c2a 0xc444b085b514ae 0x2a44fb833f0d02 0x18540f644e58956)) (q (w 0xc444b085e70b6a 0x295c125833f0d02 0x12ac05484e513ee 0x7b6158833f1456) (w 0x92e3408c83162d 0x1a040f685470bcd 0x92c25580a9067e 0x92c36389f714ae))) (q (q (w 0x4420f6c9f714ae 0x12ae500824b80ce 0xbf460f89c11716 0x1c5c4828b7b06e6) (w 0x13ac37a86d90e86 0x2a9c375884513b6 0x1a242128a5714c2 0x28ac4fb833f12c2)) (q (w 0x2c92272c4910eca 0x284255453185fa 0x18941b98be9183e 0xc7c08184cf0a0e) (w 0x1bd436c87430e2e 0x8c0d781a90aa6 0x276c24887650562 0x29842c48425174e)))) (q (q (q (w 0x258419f868909ae 0x28ac1588b7713ee 0x1a2426b84e503da 0x27dc4b08365067e) (w 0xc1c33f88d88957 0xac45a982dd145a 0x12043b28a2b067e 0x6bc6ae88d8860f)) (q (w 0x1b1c3a1870b060e 0x12ac41c86f50db2 0x13940f6849114c2 0x1a242128ba713b6) (w 0x25841b28589067e 0x273c49741ed93ee 0x11360f6844c860f 0x27dc19f86810701))) (q (q (w 0xc1a0f6c44d03da 0x25842268b690b8e 0x258a0f6c1ed13ee 0x307a183c87d1092) (w 0x92c05543819402 0x4440ad8c1f14aa 0xac424480b70f36 0xcfc34489610eca)) (q (w 0xc7c27189f70fb2 0x1c5c3858743145a 0x298437486d90dea 0x8424887650562) (w 0x1a2409a8961084a 0xcfc16e89f7067e 0x25841b285891456 0x29a2055c2b113ee))))) (q (q (q (q (w 0xc2c059887d18da 0x7b4248879b0156 0x2584212802116a6 0xb744fb8689026a) (w 0x2ae51582b1067e 0x12443858a610db1 0xcfc3448961084a 0x3c405f41ed93ee)) (q (w 0x2ac244809903da 0x1a2409a802116a6 0xac419f82dd13ee 0x12c446140ab9456) (w 0x19c0ad8380817f 0x2a9c18f80a10222 0x1b6438b87650562 0x124401186f50e86))) (q (q (w 0x93c19f8689084a 0x3c605589f712c2 0x307c52a81850972 0xcfc34480ab0eca) (w 0x27dc36a411193ee 0x140c2832283db 0x1c5c3cd811101e2 0x93c21286d90aa6)) (q (w 0xac44ed89610d12 0x12443b289f7067e 0x2ae0f680ab0046 0x169c2028d8b0669) (w 0x15342a78e490cde 0x3c43da801281e3 0x72460740f18816 0x332c03b41119252)))) (q (q (q (w 0x92e065849883db 0x93e4a98e550329 0x129a149c71f0525 0xf542b884a30e72) (w 0xef424d42dd8a8e 0x263416e8cca8617 0x20401381f7038a 0x1ff450181e9010a)) (q (w 0x15e445640278cea 0x226a013c02705bb 0x222444884ad19fa 0xb74186c30d0612) (w 0x1b8438e4027804e 0x147216ec8ad0612 0x16a432d842713da 0xc8e2a386150bae))) (q (q (w 0xc8a1c0c1c50f45 0x7da226c0270d8a 0x2ca450187530116 0x21404086750ffa) (w 0x113445480270a8e 0x19e4456408b861a 0x1e8a045c0270116 0x2040f9444d804e)) (q (w 0xf620f9c1af010a 0x26b42d58bab0232 0x1ccc2488899066a 0x151c22681c503e6) (w 0x1854448808b1162 0x2ac39943d9804e 0x71474781f31132 0x2c4c3d189ad0756)))))) (q (q (q (q (q (w 0x1136013808b1162 0x124444c8351130d 0xe040f943518e66 0x151c22683d906a2) (w 0x224404588b1004e 0x15ac0cc41f38c2a 0x9c2a381e90f46 0xbec44a41f383e6)) (q (w 0x22443f087350e3a 0x7cc45485c70c92 0x22c4588085010e 0x226c67e88888117) (w 0x22b40f9c4ad0962 0x9e013808b0cfa 0x21404385b70c89 0x18434b863f14d6))) (q (q (w 0x19402680630092 0x1fc4456408b8096 0x1f821c0c1f306a3 0x29ac32283d993a2) (w 0x1a5c04280871152 0x134031804900c2 0x28cc013804b00ca 0x12403086970b7a)) (q (w 0x12c032804d00c6 0x113601383811122 0x18434b83d90115 0x19402680630092) (w 0x9c1c088910096 0x113445886c11152 0x9e1c0889105ba 0x171c3248a3d0fbd)))) (q (q (q (w 0x1a6c22b8085010e 0x30842628b471152 0x194024804d004e 0x22a403080630096) (w 0x2b8444a408b968e 0x1d4c3f08adb0a6e 0x22c436088a90bf2 0x1340138c210116)) (q (w 0x18c02580650092 0x142c777408b80c2 0xe065a488b485bb 0x73c44a408b8116) (w 0x3084042808103ee 0x194024804d004e 0x1b8403080630096 0x1d4a013c08b115a))) (q (q (w 0xc34013408193be 0x2c62013c08b115a 0x125c448408b8546 0x45c02f41f383e6) (w 0x12c468b888883ef 0xc36013888d0552 0x345a1c8ca250721 0x137429943d98552)) (q (w 0x1acc35c85071162 0x17e445a84570d5a 0x2ca43d986470bde 0x22a433a87fd0ffe) (w 0x2140418087061a 0x2dc434c408383e6 0x202186c22b1976 0x35244e1408183e6))))) (q (q (q (q (w 0x17bc04088a90c42 0x27246d0854b0a92 0x9c44680831146 0x22d435c86ac8107) (w 0x17bc04181c5146e 0x36f4359444d8102 0x9c44681df0106 0xc342d544898106)) (q (w 0x22641a985ef0a8e 0x20c0e288b51616 0x228c24481f3112a 0x171c45388b1089a) (w 0x19242f785b50b6e 0x2ca404280870102 0x1fd44b987fd132a 0x103a040c1f30cea))) (q (q (w 0x3a3c08b81791a92 0x362c02f885f1b4e 0x20c0ee81df1566 0x1e7458986150a8e) (w 0x9c44685770552 0x2c2c30e88b4810b 0x22540f980851132 0x1fd44b98083038a)) (q (w 0x20445481f30cea 0x121c24e889a810b 0x1e6c1d386351992 0x17645d585db0b66) (w 0x19bc1568e8f0b6a 0x289c199832f14a6 0x22a433a87f713ee 0x17bc29b85970102)))) (q (q (q (w 0x7140428c211bb2 0x19402481f30106 0x12c026806100c6 0x125464f889a810f) (w 0x16bc0788cc3113e 0x362c58085d909ae 0x1fdc4fb80870672 0x165c04088a90cea)) (q (w 0x268c0f3807900fa 0x2146108dd90bde 0x1240f98083038a 0x134030806300ca) (w 0xd4c28e40878096 0x3c404388b081e3 0x22d2043c0811152 0x21c44c8b0b15ca))) (q (q (w 0x2146108dd90bde 0x25cc04181c5112a 0x19402486750fea 0x12c026806100c6) (w 0x21604088a903e6 0x226c4fc8d0b1161 0x2c2c3cd845708ea 0x22540f98899056e)) (q (w 0x14e44fb8083038a 0x18c03280490d2e 0x21e025804d00c2 0x18746108af31bb1) (w 0x20c0e281f30d7e 0x18403180650092 0x22a445a804b009a 0x36fc73740f18102))))))) (q (q (q (q (q (q (w 0x77c685889f10be 0x22342bb808303ba 0x5e654d84d7004e 0xfc425b81c1113d) (w 0x1a7c4d5811b0a0e 0x5e42f7861f0c42 0x278c37789f71536 0x25cc04088a9010e)) (q (w 0x7740ef87f70fea 0x1a5c0788ab51146 0x19d43fe8995010a 0x18403180650092) (w 0x7140f9804b009a 0x20e0418027111a 0x22c436283530721 0x1fd44b980870106))) (q (q (w 0x19d404282a90fee 0x223404088a903e6 0x20e1a88081804e 0x21604089e91159) (w 0x13404186e51841 0x18c02580650092 0x3574454404980c2 0x223404088ad0092)) (q (w 0xe0404288b1004e 0x24c2013c081115a 0xc8a024c92f0d82 0x14e449d89430aea) (w 0x12e36286c10a6e 0xb5a026c58319c5 0xce43f3874d18d6 0x11d41a989170562)))) (q (q (q (w 0x249431f8a870092 0x12c36086c517e2 0x160c3324049835e 0x1b04238804911c2) (w 0x23d434989ed0bae 0x175c36086c5138a 0x44c201805e8093 0x12e119822b01b2)) (q (w 0x2182030c2b91621 0x55c6c740338066 0x1aec436888110f2 0xd401b80110d6a) (w 0x1b94361888080c7 0x21e2031c063110a 0x285a031c0630d8e 0x21f401ac035006e))) (q (q (w 0xbfc432403780c6 0xde031887d006e 0x12c44348cfd10b1 0x2184031887d095a) (w 0xec42e4037806e 0xd417f830310c2 0xc1401a406390ca 0xd6432806310b2)) (q (w 0xb04357863d0c59 0x290c3164063869a 0xd443e40658d5e 0x21c201ac0370cf6) (w 0x39201bc0350fe2 0x21f2040c57d07a2 0x20e4348037095a 0xd601a808110e1))))) (q (q (q (q (w 0x21f2042c6b10025 0xca043c0370cea 0x25cc258885919fa 0x21f404180870fea) (w 0xd45ec4033806e 0x21f4258885919fa 0xce0418033006e 0x310a01ac5ef12d1)) (q (w 0xc2a01bc03b19fa 0x252041cccb01a2 0x201c4f187771596 0x11d42e387ed0d0a) (w 0x21e013803309c6 0xde67e8745006d 0xd8c04acc41159d 0x3c60418ace81cb))) (q (q (w 0x3c404a40e581ca 0x242401b8b010672 0x339c1e7409581ca 0x256072809509ae) (w 0x1ee2072c0831881 0x105c1c340f184fe 0x4b40ac41138d3a 0xb8208dc31d064a)) (q (w 0x566362815786c2 0x5e61b183610a5d 0x55e1b186b902ad 0xd220e0c3630715) (w 0x2eec76f8e9b02aa 0x25cc17b8525038a 0x129c3fa80db01ce 0x332c3ca83c90cea)))) (q (q (q (w 0x19bc15682c10586 0x65c2b841558ce6 0x29c423181bf0b0e 0x1c641f283e701ea) (w 0xe1a0cbc07d079a 0x34240f9c571173a 0xd8c01d849f07a2 0x9fe2c383e48467)) (q (w 0x3bbc5b3852b0225 0x9fc1e2887708da 0x1fd4594899513c6 0x19cc3fd86750ffa) (w 0x3b4c1b180370076 0x10d421581970466 0x33427f805d0862 0x1a640aa8a7d05c6))) (q (q (w 0xd8c04a80370ce6 0x44e01d8cfd02ae 0x65e0d18b5b158d 0x34240cb83d103e5) (w 0xdc17182631da6 0x1a340bc85b506c6 0x17a20cbc03b0382 0x2ed421b838704be)) (q (w 0xf2425380e70a4a 0x65c3378ccb0f2a 0x55c1b1868d02f2 0x44c01d81c119fa) (w 0x19d42f7828c8227 0x64c66f81978516 0xf241c289a91bbe 0x12a417083c507a2)))))) (q (q (q (q (q (w 0x25401b85250026 0x5f401d8cfd02ae 0x3cc1b182e302f6 0x15c20c9c11314fa) (w 0x2f442318587093e 0x1f41e68a710e32 0xb8c07c80f30326 0xd8c01d867314fa)) (q (w 0x25401b81550226 0x56401d8cfd02ae 0x44e1b18cfd0076 0x262c0aac29b070d) (w 0x1a0400a8dbf02f2 0x377a0abca8706c6 0xb8c4c581b915b2 0x2faa0acc3630f2a))) (q (q (w 0x1a640bc84cd04c6 0x55c3ca82e302b2 0x2a1c1b1803b0ce6 0x29f40ab879482b3) (w 0x55e01d867302b2 0x123431c897d0029 0x29f442d8ccb0f2a 0x2a1c1b1868105d6)) (q (w 0xf2442d8dde802b 0x1ee40cb41598b46 0x7844d48385091a 0x12a41718013078a) (w 0x740ac879514e2 0x5407c80f31386 0x44543815702f6 0xec33983630226)))) (q (q (q (w 0x18f200ac095006e 0x286475a401d869a 0xf441e48ccb003a 0x19cc36480c7006e) (w 0x36c592401d802a 0x4406384a71c86 0xb0431e41138ce6 0xdc00e8113069a)) (q (w 0x19cc3648cfd012a 0x36fc2838011002a 0x33f41e881ba803b 0x7425180150022) (w 0x1ee41168e488227 0xf241e680130662 0x373a0abc2c1069a 0x392423880f9075a))) (q (q (w 0x88c11683570556 0xd3401d83310f72 0x36fc25141598582 0x5660bd815702b2) (w 0x1e5425480f305c9 0x65e07984a68327 0x34b40468bc707d5 0xbac0dc84a701ee)) (q (w 0xd7c282805f032e 0x129a0ddc17d19fa 0x11c41f681c181ee 0x6ee01481590376) (w 0x2e1c2f78a290221 0x44617280110706 0x60c214843509a1 0x44428384a501ee))))) (q (q (q (q (w 0x5f467e803708e2 0x332c339802902b2 0xf3400982a10792 0xf246658e7b02f6) (w 0x17c0dc82e28223 0xd466d41e186be 0x60c21b88b90cbe 0x278c43b81e108e2)) (q (w 0x19d43fe87f5132a 0xa8408880f91bbe 0xf241e68ccb0026 0x5640dd83c507a2) (w 0x5f40bd81130052 0x4404a80370076 0x31ba01ac0150ce6 0x1e6c5bd83250486))) (q (q (w 0x1ac04e809b0e86 0x340b084510e1e 0x25a443d837312ee 0x9c0198765056e) (w 0x24443d688d48137 0x1144002870e8223 0x21ec1b9809b02c2 0x21dc08882b712d2)) (q (w 0x1fd44ca89e312e6 0xcc33a87f70ffa 0x3d42534111804e 0x3b408883c507da) (w 0x11c433980290022 0x10a421a84d28227 0x4420acc05b1a5a 0x3ec0ac83e5078a)))) (q (q (q (w 0xdc01d80ed0226 0x19cc0148011012a 0x152c046411388e2 0x11841e887eb094e) (w 0x19cc014811302b3 0x10d477641138076 0x3c40ab8dbf07ca 0x44c1a682c1146a)) (q (w 0x174339802908e2 0xf141e881108053 0x741c5834d0946 0xec07680290d92) (w 0x19cc0088095006e 0x55a014c035002a 0xf246658111146a 0xec07683c507a2))) (q (q (w 0x3c60088095006e 0xe1a089c0e713e1 0x4c251801d0542 0xd7c0788113133e) (w 0xe2a00ec0350052 0xe1a014c6730d92 0xa401ac38b0cb2 0x53c6d885868053)) (q (w 0xa6c140805f019a 0xe2c1c380350d52 0x13f433980290c5a 0x5467e803b0946) (w 0x55402f4029803a 0x40407380cd0026 0xa41e683df01fe 0x88c0f2828a8053))))))))) (q (q (q (q (q (q (q (q (w 0xf340888013044e 0xd63268575078a 0xccc078c017094d 0x44e0cb82ea8223) (w 0xadc43d820b0f35 0x5540888cda82ab 0x44c12a85af16b6 0x64c283852508b6)) (q (w 0x3b4329864d006a 0x5ec0be80950076 0x1ff44ca87f7003a 0x33f433a87f513c6) (w 0xe241538575006e 0x2bec0c94035854e 0x44c12d83888223 0x1b240888525079a))) (q (q (w 0x5401d8673006a 0x394a01ac17b003a 0xec44ac82f7056e 0x2341f3896b038a) (w 0x36c07b80170516 0x129c12a82630372 0xa6c0be86730226 0x23c3fa897315f6)) (q (w 0xe2435f86a90cea 0x19cc290862d0536 0x5e0be805f0076 0x128c08883cd0109) (w 0x5ec02f8035002e 0xec339802902fa 0x5e00e8095006e 0xe1c14d8b9d0d65)))) (q (q (q (w 0xf0c04783ef01ee 0x12941e680130d62 0xec2518d2315b2 0x22740df402999fa) (w 0xbac25083e5006b 0x23c02f80cd01f6 0xe2c1c386bf0536 0x18b42908cfd0076)) (q (w 0x129c07b85a2810b 0xbac0dc80ae812b 0x3e444b40af9996 0x332c64e8127015e) (w 0x23c04a83c90942 0x17c14d83890d7e 0x18b4291808502fa 0xa667e80290a42))) (q (q (w 0xe1c06689fb0d91 0x12840bd80fb0716 0xa8436440858a4a 0x39c009838b070e) (w 0xbaa04ac673094a 0x1294079808d0372 0x21404a817d00be 0x5433983c9079a)) (q (w 0x21600e80170052 0x96c1c340958946 0xf94175803505d6 0x14945e8845501ea) (w 0xa467e803b01ce 0x254042801d002e 0x2f4201ac085094e 0xd40bd85250382))))) (q (q (q (q (w 0x5c0148085012a 0x216c0df4017803a 0xa600b805d0076 0xf9c21380c305c5) (w 0x332c17140358776 0x129c07a8035010b 0x5e01482eb002e 0xa400b83c90109)) (q (w 0x66c5808e34802f 0x5400e80170672 0x352200accfd006e 0x17aa00bc5490a96) (w 0x78a00ec57d0a8e 0x149441180790036 0x66200dc5b308b6 0x1a9200dc01b0996))) (q (q (w 0x241c2fc81cf06e6 0x252449d88e112a2 0x24ec6cc89068053 0x24fa01ac951122e) (w 0x347448b403782fe 0x2562ef85fc810b 0x2be01980271525 0x33601380330b89)) (q (w 0x260a07ac0270dd9 0x9c37840f7804e 0x15e013805681f3 0x1b6207dc0270de9) (w 0x9c0354111804e 0x9c379406b8066 0x9c36d41138066 0xcc37c41278066)))) (q (q (q (w 0x9c37e4155804e 0x9c4af41578066 0xcc365417f8066 0x64e01986d28307) (w 0x220cbc0330d9d 0xcc36b40098066 0xcc013870e8337 0x9c0198c008377)) (q (w 0x786019828e8383 0x2bba0f2c0330da1 0x9c3b841f38066 0x9c65c420b8066) (w 0xcc41d42278066 0xcc0138bec845b 0xcc0138d388467 0x9fe013896484b7))) (q (q (w 0x57a140c0271af9 0x9020afc0270066 0x3242120c0270066 0x31b2145c033004e) (w 0x9c5fc428d8066 0xcc6eb428f8066 0xcc54a429b804e 0x9c59a42a1804e)) (q (w 0xaae0138c7c854f 0x2282018c0270061 0x9c3f442c3804e 0xb8e0138daa85c3) (w 0xb7a128c02704a1 0x9c62a42df804e 0x9c107430b8066 0x70e01381c2841f)))))) (q (q (q (q (q (w 0xc3601980270a29 0xc760138033107d 0xc8e019802714b1 0x1e3a192c0330e01) (w 0x25b21a4c0270066 0x1dfa1a8c0270066 0x2f921abc033004e 0x9c1834381804e)) (q (w 0xce0198060804f 0x3d2030c15501e9 0x21ec16f43078306 0x203440c84bd0976) (w 0x1b8c48342df8f52 0x3e21c2cbd911c2 0x130c25f822d09be 0x15c08381968717))) (q (q (w 0x1e1c3c18d610352 0x154408a805e820f 0x47c1988c2d080a 0xe46553894e822b) (w 0x37b211cc2391285 0x1ec11b87a5023e 0x45404942379d1e 0x8dc747816f0f4a)) (q (w 0x4540168b3e822b 0x376449f402d823e 0xd94342411592a2 0xeb62df8250846f) (w 0x250c47882ff1205 0x19bc1e58bb68787 0x3a4c1328c70879f 0x15340498d750456)))) (q (q (q (w 0xb60168501081a 0x1e46df803f0889 0x1c0a016c02d023e 0x29ac11c403f836e) (w 0x15842238a8c8127 0x206440b8adb0dde 0x14fc2fc84430d3e 0x8e60b780d4836f)) (q (w 0x274c34984f913d9 0xf7e3c5817e84cb 0x25ba1f2c5491799 0x10421f5c68d1d02) (w 0x31c429243ed80ba 0x103e3c2815687df 0x86610c821706a1 0x270c2ba861f0925))) (q (q (w 0x379a208cc5d12ce 0xc044c7441793da 0x55c39781d4884f 0xcbc39b862e8887) (w 0xe22222c0110112 0x1ab4357862d0506 0xb0463a42838d72 0x30e0618e8e888f)) (q (w 0x11361d583d30ff5 0xc92228cd630d41 0x17fc0bf44578916 0x1b943f8892a88c3) (w 0x11b60e489e91266 0x11b62368b47125d 0x2d6451585d30649 0x6bc15782fb05ae))))) (q (q (q (q (w 0x11b65a4846c890f 0x912031c6bd00c5 0x291c564864306ae 0xf1a244c5f1151a) (w 0x5ac07f440f881e 0x6bc4f540ff82ca 0x165c30d85aa82cb 0xc240b2416b83ce)) (q (w 0x13c4114831a82cb 0x25320f3c4f916e2 0x117a114c9471332 0xc6e4b383d10a36) (w 0x3af4297840513d9 0x7f222fc4f1189e 0x37ec00141fd819e 0x3141e48afc8923))) (q (q (w 0x3f41de808c8927 0x79c11284930936 0x287c4f6449389f2 0x23407e44978a5e) (w 0x124c2a680fd818a 0x7f44b7849703ce 0xc4422f8491008a 0xf4e1e98b8e8923)) (q (w 0x28a41848d5311a9 0x2344e189110bf2 0x2fc41f5849903ce 0x243c2858d95122e) (w 0x117e6fd891b08be 0x33c06281e7092d 0x35045f883eb08be 0x79e24888e9122a)))) (q (q (q (w 0x8941f7815307cd 0xf242a683d30936 0x3a3c1974153877a 0x13e4278822b02a6) (w 0x79c6f1835316e2 0x54e5f883eb1bf6 0x79e1608bcb12dd 0x378c5b8822b19bd)) (q (w 0xa448b41e783ce 0x89626b82368053 0x2de05b80bd060d 0x1c520ccc2850331) (w 0x2b5c2208285832e 0xf4e3e187df1476 0x23da1f5c5030931 0x206c17a82990b16))) (q (q (w 0x252c51b87c3132a 0x24f40e7867b0d8e 0x2d244a989090fe2 0x325214cca1311c6) (w 0x2d2414c819d0a0e 0x21ac06587f2833b 0x1d7c58589190582 0xc040e78ae10f92)) (q (w 0x23340ce88731212 0x24f429b8a490532 0x6764718b4912a6 0xfbe29b8a8315c1) (w 0x238c0ce88f71212 0x284c5a4893d1492 0x2b6c5708908833b 0x14dc52482f51032))))))) (q (q (q (q (q (q (w 0x284c471819d127a 0xee42ac419d9692 0x117e05981e485eb 0x29dc0ce82990b75) (w 0x5543c9419d833a 0x2d1c0ce4299945e 0x18040e58aa4833b 0x124606c83308397)) (q (w 0x2d2404bca13012d 0x3ad20cecb47033a 0x27a249c1c90fe2 0x20f4043409f8d02) (w 0x142c04f81cd0dca 0x72424080a908da 0x14ca043c7f1168e 0x2c1411b409f8532))) (q (q (w 0x56c19140a994d6 0x1a8c30b89e7097a 0x125e28589e30eee 0x200a043cb49010d) (w 0x5fc2f8850d07fa 0x65c22083d30f22 0xaec1da83b70012 0x61c56d8b2904da)) (q (w 0x203c4fb8c4b152e 0x363c2e382c5101a 0x2629b847509ce 0x1e3200cc0190119) (w 0x1fc46d41878326 0xaee36289c480ff 0x127e1fa84e10975 0x7e2255c2af1751)))) (q (q (q (w 0xc5200fc01f0046 0x12220fcc92508ea 0xc5654681ab07f2 0x1b1c5a489e90dcd) (w 0x19c225bc7f10cf6 0x332c31444b994ea 0x13164fb82368987 0x1e7403b83cf03d9)) (q (w 0x17a265c2a90c2a 0x125424c83c10192 0x134630a865e8193 0x606321818105c1) (w 0xb5433a82a70fed 0x11b44988537068a 0xb8617f88fe85ab 0x11b449882d5158e))) (q (q (w 0x39446142d58a6e 0x24c425684b1123a 0xce416a88ed08da 0x16540c2821c85ab) (w 0x3d439d87891902 0x220c29c85f70842 0x10862e38b2119ea 0x1c603882b905e5)) (q (w 0x23b215ccc9702ad 0x1386236893105c2 0x139629b89e10639 0x11b4498803b017d) (w 0xc0c47f44e189c2 0x11b449884e111b2 0x13864fe824a8607 0x13f623686751261))))) (q (q (q (q (w 0x13f2280c5d101ed 0x33540fb44fd8606 0x8ac025801307fe 0x1fdc27e404b8462) (w 0xabc00641f78156 0x1416231801287ff 0x110413687511901 0x16dc4cc858f0c86)) (q (w 0x265459486ef137e 0x1fdc5138d610ffa 0x286c49845158cea 0x1514125451d88da) (w 0x3262a280c88497 0x148649683651105 0x171c69582d50d0d 0x24b4145869e85ab))) (q (q (w 0x24c400a80be8517 0x1afc032453b88da 0xd3416082e480cb 0x27dc51382d48a8b) (w 0x24c418186750fee 0x19449742d588da 0x2b6404642d585aa 0x15465cf88fe8a97)) (q (w 0x2e9c4f38a61063a 0x1fd44fb899513c6 0x24d427e87f70ffa 0x14ec476883905aa) (w 0x14dc2f8851485ab 0x154e35c85668a2b 0x13e427d82590889 0x1ae45b1869316e2)))) (q (q (q (w 0x9664fc83531bf6 0x24bc49682ff0a29 0x23b416a893313f2 0x23fc23689310a76) (w 0x14ec0a980be888b 0x11144fc846d1262 0x24c460182d51266 0x8c402340bf88da)) (q (w 0x3a3c198832f01b2 0x62408d40478e9e 0x2fc20e892a81b3 0xb5605f8c228313) (w 0x14ec47682e11451 0x217a170c46d1262 0x7fe1ea857103fe 0x29b449a818905c1))) (q (q (w 0xb8605f892b05aa 0x7605f801d1255 0x1ec0b481ff008d 0x21ec4878353003a) (w 0xbfc33a87f513c6 0x17bc539854711fe 0x24c429d88ed05c2 0x29b449a818908da)) (q (w 0x18fc05f892b05aa 0xb540b789c2803b 0x3b7a0c4c0bf1256 0x14941eb84630036) (w 0x26fc49685470312 0xc2433a87f7144e 0x14ec476801d11b2 0xb54536846d1262)))))) (q (q (q (q (q (w 0x24aa00dc0bf1256 0x6c49780bf1126 0x243c2da8b3a803b 0x23b446c800318e6) (w 0x29b423689310a76 0x282c05f892b05aa 0x5a636282d502d2 0x62615485770cc5)) (q (w 0x236463985b513dd 0x5a429286210312 0x1b1400e892d0a72 0x14ec476801b125e) (w 0xb54536846d1262 0x22200dc0bf1256 0x2dd42d28125085a 0x151c1188cb51d22))) (q (q (w 0x6042fa8420803b 0x24b42908cf71636 0x1bbc5948173003a 0x1fdc3fe8a2713ee) (w 0x187449786750b8e 0x14ec4768839121e 0x6c49983031262 0x24ac316826908da)) (q (w 0x14ec47681f7017e 0x5fa00ec01b1266 0x17845d380f70aa2 0x9f44fb89e314c2) (w 0x147451487f70fea 0x14ec476883909fa 0x6c49983031262 0x149421e812588da)))) (q (q (q (w 0x76283801d126a 0x1e7442f8d8b008d 0xa2c49782a90aee 0x49407a85ef0bfe) (w 0x17845308ba70d3e 0x141c05f892b1072 0x27dc00e815100f6 0x2ac48787f513c6)) (q (w 0x6c49984fd0fee 0x24d20b4c53b11da 0x7446c81690a46 0x5ce291801c82d3) (w 0x71419c8db5008d 0xa541be81f116e6 0x17bc2ff874b0ee6 0x2e9c34f812501f6))) (q (q (w 0x178428e826f14c2 0x24b42a38173126a 0x243c0b48cf7035e 0x27dc0558a0313c6) (w 0x1fdc3fe87f5144e 0x23b4498883909fa 0xc0c05f892b0a76 0x141c236801b1266)) (q (w 0x6e00e815100f6 0x27dc4f180cd0d3d 0x1a7a00ec7f70fea 0x5fa023c511134e) (w 0x259a00ec01d0a1e 0x6e05f892b0036 0x2dc205fc2b50325 0x33634c8a530456))))) (q (q (q (q (w 0x46a092c18707f5 0x140dd411b843e 0x26e50882b70136 0x352a0a8c54f1a21) (w 0x3dc67841698bf6 0xb5c099820e82e7 0x6260d78c7302ca 0x164a0ddcac901e9)) (q (w 0x1cec3c4821d1902 0x7fe152826683ef 0x233a10fcb710191 0xc1a133c4b10102) (w 0x2542145c3f907ea 0x210c48b42a58392 0x137428580a8856b 0x368c40b40a98392))) (q (q (w 0xb86214849485ab 0x17c3378a8f07d5 0x2acc40a849a8607 0x17c1818e911ace) (w 0x16ba181c4991992 0xc0c183c4390856 0x362c52943038932 0xf5c4b7850287af)) (q (w 0x16ca183ccc9060e 0xc1c3378e8f1192 0x21ac0538336860f 0x268c181830707af) (w 0x21ac72483368607 0x19bc6cf8e8e860f 0xc0e4d18303060e 0x222c725832d10d5)))) (q (q (q (w 0x193c6ba801308b6 0xcb6118822b005a 0x268c43580a70931 0x45c053805f0d1e) (w 0xc0c4d1886b0456 0x172c15780e8866f 0x31463f8b470eea 0x21ac25b80b11362)) (q (w 0x135c19c86710a8e 0x2dc40ce83370662 0x126c18189a30456 0x8ac0a6805f086a) (w 0x32419b83310606 0x3264d183030456 0x1b1c65f86550ced 0xefc40a895900be))) (q (q (w 0x10ac2d440e99b2a 0x53624a884f0872 0x51c33b8655070d 0x3a402f86c70932) (w 0x5341df881512b2 0x19bc74783271b2a 0xc0c115832d0192 0x33242fe40c99346)) (q (w 0x3adc25340e980b2 0x125424c83a5189a 0x128c26383ec828f 0x3adc252414d874a) (w 0x126c62683ed098e 0x25bc12f8147029a 0x3a4419980e900be 0x4ec2ce8cf91a02)))))))) (q (q (q (q (q (q (w 0x3c2074c0c90b32 0x3a3c749897d0756 0x8ac19783330cde 0xca4183850281e3) (w 0xd6c115805d155a 0x140a0a3c0e901e2 0x51c6168e8f12fa 0x3c41ad822b00ba)) (q (w 0xe9c74940f181d2 0x12641eb866f1d1e 0x2ab411580f1092a 0x100c01c40f181d2) (w 0xe6053886b0a9a 0xefc20183c90185 0x29e078805f10d6 0x51e7478ae91d21))) (q (q (w 0x17c28c8039014e 0x3a455680c901e2 0x29e1de88468073 0xe40538117028d) (w 0x128a01cc0c9155a 0x123419740a78a4a 0x326160834d0e06 0x674043803902ce)) (q (w 0x1f40cf40e988e6 0x3a441ea80a70946 0xe40b382c90b02 0x151c239819d010e) (w 0x18545c682e6814f 0x3a446da80f18bde 0xb2400d85810392 0xe4239819d010e)))) (q (q (q (w 0x29c03c81e30a8e 0x674043891f02ce 0x31fa03cc03908e6 0x16d416a40a78c4e) (w 0x3c403c81511b36 0x29c0e489570036 0x11cc0ce8087123e 0x34ba03cc0390592)) (q (w 0x15044eb85e100ae 0xd141928a2713ee 0x2bdc0e48487068e 0xabc17d820b1246) (w 0x1e407488eb06ba 0x21c41a816711ae 0x12dc1888473033a 0xe601c82c90036))) (q (q (w 0x67203cc3651b45 0xc52053c0390152 0x3543a440a995ae 0xd3c64e40d59d1e) (w 0x35464a89a11b7e 0x782016c02d0072 0x2d3459483470aba 0xdec406880f104a)) (q (w 0x298c342823d0162 0x35d417d849b055e 0x1a54005877509ae 0x73433e8cbd1532) (w 0x12dc053801b005a 0x17940ce8a6b1426 0x2d240e480391c52 0x82c475400b8fe2))))) (q (q (q (q (w 0xbc48f88d700c6 0x674043800b1246 0x284c3f884b70622 0x1b1c510800b93d2) (w 0xb6507800b8016 0xbe2c882190b1d 0x128c01cc239094d 0xe2c26d84be80c7)) (q (w 0x1e541e48038810f 0x4400d40399996 0xb6509802c8023 0x206451c8cff0925) (w 0x109c3ae875b132a 0x172c50988df039e 0x1fc401689e919fa 0x12dc1b982b7168e))) (q (q (w 0x29e0e4800b1086 0x17e40e783011549 0x67450980a70d2a 0xb44f48cfd0b96) (w 0xdcc15b8b470fe2 0x7240058843096e 0x20b45b783a8814f 0x24e446d85c70602)) (q (w 0xe415b8373014e 0x7240058843096e 0x33f42e5819d1426 0xb45a387f113d2) (w 0x2d1c04b400b9692 0x2c8a005cb490016 0x150c114402d94da 0x2c406783b1132e)))) (q (q (q (w 0x25e1528499092a 0x1de41a580530771 0x11f411681830ed6 0x6a405889970f36) (w 0x30641d88ac70936 0x8a43fb85b70a72 0x8f40a98675128e 0x25c2788b710036)) (q (w 0xc444288481055e 0xa9431f88cf12a6 0x242c65e8e5b11f2 0x253204bc8cf054a) (w 0x25e4a9809713f2 0x29e1aa82231051 0x250c08681090515 0x33e0058849122e))) (q (q (w 0x12e2d5804b0b51 0x33aa06ace8f0921 0x256c67b40e98762 0x250c47088f51302) (w 0x12fa078c00b129e 0x2c1ee4109821e 0x45e50a87c4821f 0x2b5c50b844f0c25)) (q (w 0x137447b414783a2 0x13040ae8d3e829b 0x2c49d415d8976 0x72600588ca833b) (w 0x24920e6c00b11e9 0x2c4a741e38016 0x86600589488417 0x250a111c00b120d)))))) (q (q (q (q (q (w 0x2c42442398016 0xa2e00588e084bf 0x38da164c00b1c2d 0x2c73342d58016) (w 0xc0e0058dea85f7 0xfca0f7c00b03dd 0x2c11a43078016 0xc960058c50846b)) (q (w 0x9a01ac00b0069 0x2c04240278016 0x31e00580c6810b 0xe42014c00b0051) (w 0x2c08a43278016 0xca60058384822b 0x7e2196c00b0785 0x2c40541f98016))) (q (q (w 0x1e0461a89ae8017 0x3a5c10c819d0472 0xd5626a801a866f 0xa921c2cbd90515) (w 0x309c0f1438b9cb6 0xe965ee81cc8723 0x82a1d3c4f9143d 0x151c5ba43a99c66)) (q (w 0xf0e66286aa8757 0x31a21e4c5491b69 0x8c17143d780ba 0xc2e012830a85c7) (w 0x2da071c57d01c5 0x17420b40b78042 0xfae23a849e87bb 0x7321f6cdf50415)))) (q (q (q (w 0x2040ac43f38f82 0xfd6346899082b3 0x132a18dc31b1821 0x20c01c44178b06) (w 0x20e2ae83488073 0x72a1a4c54d0899 0xbfc1ff41cb86f2 0x7e00f803087ff)) (q (w 0xd5a018c04f0385 0x101400d404f847e 0xd5e206801a8387 0x6a202c5170035) (w 0x146c00d440b8816 0x108627a801a881b 0x6a200c4010035 0x47c00d442989e2))) (q (q (w 0x46608c801a823f 0x6a216c4c90035 0x13cc00d443989ee 0x1116277801a887b) (w 0x6a226ce490035 0x133400d445b899e 0x6e269801a88c7 0x1492236c4b509fd)) (q (w 0x12d42814473896a 0x99635c8264890f 0x12a0a2c66f0289 0xf541a4404b82a2) (w 0x576335815c8693 0xa5a018c0510061 0x9ac02740518526 0x77e0ef856e809f))))) (q (q (q (q (w 0x2db20acc57502b1 0x2fc465988eb172e 0xc52149c6b90022 0x181c4bf8ad70062) (w 0x11d401688ef1372 0x15fc63188830f36 0x44473829311e2 0x1bbc3cc8a271056)) (q (w 0x1ff44ca8b290fee 0x5b428242938c7e 0xcc435686af050e 0xab45b28c7906a6) (w 0x23da0b6c2930d72 0x1fdc0b689f71b1e 0x5b603288f30022 0x346468182610711))) (q (q (w 0xca415480450b06 0x19d435f81cd015a 0x2f6a130c16d039a 0x61402742938102) (w 0x2b2432183f9048a 0x155c2c789af0356 0x289c3cc86ef0fc2 0x2be452d87c315b6)) (q (w 0x1f7c6d188f68357 0x1194219864104ca 0x12b447582cb0022 0xa5e13081cd11e6) (w 0x376c02f81db0115 0xf1414b886310ce 0x23c44dc857f0356 0x23bc1c7882b0022)))) (q (q (q (w 0x2e5c5ed81fd008a 0xe9425688eb0526 0x7340b6826111e6 0x114c2a683ae8117) (w 0x28e41e283e71bb6 0x2b6c54f8207038a 0x2a5c40681a30762 0x23dc0a68d8f058a)) (q (w 0x445cb808b0aa6 0x2f6c14f804511de 0x23cc1d2838f0526 0x22e0e6816d04c2) (w 0x2c0a0b6c2870475 0x16e410c423b829a 0x267449142618472 0x8e42db8218850f))) (q (q (w 0xa5e6ec89388527 0x1e6c51f82bd051d 0xfe425d42bd8f32 0xa4a15ec799057a) (w 0x27e40f142cb80ca 0xe9621484988713 0x30ec5ab8ecf08b5 0x118c753801a8867)) (w 0x124421984948923 0x12462148433874a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,92367500042293),(1,139650057699387),(4,37783101291038615171162116),(5,1053968765165699183),(6,115463853326510728799469615),(7,1071983716652630185),(8,2089050),(9,13825851550),(10,12147957881),(11,127008828022935),(12,64079709997110793507889301),(13,120959836307546),(14,7951638009809082923611800402640900),(15,7870307809691761916345654851108888),(19,36270652577777240387076114),(20,76775645018614513330487390),(21,6641620594089442721928),(22,17114833127),(23,60149798141751235799932432834730622980),(24,111234309995293603218694183),(25,1787965339641208836),(26,9371981919621382651986),(27,14094456513075769819230),(28,14295670963),(29,12148088985),(30,1067480119575486633),(31,102816485286051),(33,11275534473),(35,115465919361877774017806367),(36,139104396075128),(37,8781713157805590405275),(38,1153054011731837097),(39,57495702826147462303601497234519375876),(40,14094681636423095124008),(43,1842014031989407748),(47,13691617436),(48,23576857594774246886965252),(49,13289021592),(50,2089201),(53,222656339492894),(54,139104127639741),(55,1720571878760570927),(56,107605835413450544845873187),(57,8560325174884228735129),(58,1148548762367156393),(59,959378882964111529),(60,229263878889563),(63,115461049885343864050139176),(64,15503532185),(65,118790096345335697382801426),(66,12483231795),(67,856682920299884805994901094404),(68,112162736783514),(69,17114234932),(70,106663500783767),(71,131955422773452),(72,13020446739),(73,1080992561953177711),(74,9335119983616101884059),(75,9371905358977876066328),(77,567654464948785534241815476311057653547032),(79,63477776521380841688984074809751371806),(81,127242468005662085500534803),(82,127008827957397),(83,842272647866065050),(84,18482006830440572325053774924261289746575751070917423268200452),(85,229256563482677),(86,98966248038457),(87,7017978670445036409790575547867140),(91,25692477869176789232009237),(93,11363577188362450542617),(95,14647012061241271402500),(96,873787398689071253),(97,909835989534859443),(98,959373384130699413),(99,139654890127486),(100,12550840488),(101,959373385405841557),(102,76473339803783100018163899),(103,579412157863798495400436187163),(106,873801694353571999),(107,116558635663509),(108,3501617215090162736899945286100056214966951959),(112,1252017190694215698),(113,1085494517615108249),(114,117110606307481),(116,229261395722338),(117,15503483032),(120,76170960522688434034057307),(122,1747438439814627332),(123,1769956437951479812),(124,1783467236833591300),(125,1823999633479925764),(126,959373384130699400),(127,87421577535624),(131,484616424981911408774748528937828031356932),(132,57494830689966377311292556309455667218),(135,1736856),(136,1805985234970443780),(137,220457316237342),(138,9371981886635362418726),(139,563016481123295288),(140,102814874558554),(141,3501622659608114601553775306775470912531873815),(142,11437233557518980227103),(143,102815008776282),(144,1630372891680661578),(145,13577312605488443400233),(146,222852783929093840212819329028),(147,224855362748446),(156,124522753891449939326877716),(157,15906545869),(158,8707921672961711882405),(159,1612350795918270511),(161,140749300818073),(162,1040456320640417940),(163,498232870680948510899144528944730409910307),(166,1135006068385734708),(168,1071986469458370723),(169,9335133494414513963161),(170,213860246470686),(171,217708537167902),(172,16175128729),(174,856739739850376759401481920540),(175,37480500743609352773345321),(176,115463853326510728799469599),(178,544964695325745172),(179,116560783286356),(180,1657386792527913039),(181,72846488553456570121642146),(182,1076488966285648034),(185,33852911673072113168908292),(187,1603402427918065771),(188,9335110968167892320409),(191,215509513912350),(192,61146779990770794978104158224533127172),(193,1751936541212688388),(195,1490727762825199620),(196,64473805077341989827605427143385096196),(198,1080962874736508985),(199,128451984121095870547787811),(201,1787965338231652356),(202,13209003790334295916614),(203,1769950939722170372),(204,11476992167),(205,1823994135250616324),(206,15436021862),(207,69823805015464537247465630),(208,52178243255080958149180773441946755098),(210,15237474504785585840163),(213,18777576772945729440300421613802274820),(217,10773132750418941878306),(219,4685981960860928368719),(221,117279381815224514161901572),(222,13356212885382383886439),(223,94569275629730),(224,314460346836157933512206548996),(225,129206375243866),(228,10201530392),(229,38387563989156953713926185),(230,12080578612),(234,10846928735012546469922),(235,10847144907794660253730),(236,10847144912193109418018),(239,72846340961471986327167134),(240,7464206541842137946257864849063940),(241,14228062292),(242,216060678782980),(243,1139539912636719285),(246,959378883836551337),(247,56221692002962723429613588),(249,1751946989861617668),(251,4337987688260583427149951919310364642023669794),(252,126038338654803130382508082),(254,117109331042457),(255,72846488341756047795757220),(257,8892371074559071535267),(258,131955623403632),(261,16912449656),(262,1896136403697107047),(263,1747458785141817348),(266,37782326334113491792052244),(268,16107110512),(271,139102516510882),(273,983094),(274,208922914562173),(275,2804202359321729925138),(276,76775645036595923336593464),(278,1787979085415464964),(279,4686036005156035477589),(281,562164749229097570219685738814962668101636),(282,139104327958579),(283,208922913775708),(284,15704457322),(285,623976186073945330224055386164),(288,37783101322572608655572996),(290,178126521458757),(293,120960574726306),(295,108208232936534519982293062),(296,51177793126404014208789262432135839748),(297,11363739314099469885459),(299,918833841128571028),(300,1148557008637173947),(301,68623971425746554798507030023783464990),(302,116560783286393),(303,983045),(304,1080992561818959981),(306,140204713017557),(307,1144041310287544441),(310,1914091971288031279),(311,115463336817676664395079716),(312,959373935094497432),(315,139652204839033),(317,99516339658888),(319,255041340828965974745089818628),(320,32946032764349315459284996),(321,17114833084),(322,2878011867358398922756),(323,1080992567657341012),(325,11275272232),(326,213861655527428),(327,225328059175747842285173432324),(329,131957099790445),(330,1369155862660497452),(331,72544035224148791821533222),(332,115457101750639501997621278),(333,1765453939111059511),(334,1153060606519386281),(336,945824577541351404649922805790),(338,17046683768),(339,1032479775680808217049032917029),(341,22971841336692315527544836),(346,12483231802),(348,30830486299436118354182174),(349,139104396083381),(350,4649851031031626809348995711492684581479743492),(351,7859195780444580020386),(353,307042983687591149205452980228),(354,563012082741239844),(355,4612194985665333264454),(356,1144016572014461048),(357,140203436998765),(362,1144052859925217400),(366,14094393464882962882651),(367,69787045954241170062310506688334430212),(368,120960574922955),(369,22971509232241996432949276),(371,572025879535648859),(376,918837689419301020),(378,107606351877260708409786404),(381,206725233148030),(385,8855491096660711178348),(387,13208949749344904347686),(389,3136257265096450080786),(390,2576101250941131395784070798860322),(394,275403362832066760837184323448685361310642763087495172),(395,948299853193923863182257569851),(396,1486240109874995269),(397,139653547876578),(398,567654465922341199449848743887566182514692),(399,6369414459848786694579663816376346),(400,10182981076687983411221),(401,2877975834164675854366),(402,15704457315),(403,1711506404919828540),(404,12080971833),(405,76472675572351267673178267),(406,128654940913721),(411,72544183289001987889938474),(420,9372026983113165430979),(424,264946674236686412472698241028),(426,122059347935322),(427,129206240960602),(430,954862088324022309),(431,13691756725),(432,99517077889177),(434,15704498285),(436,139101912670389),(437,1153060608600146101),(438,1044952224625926297),(442,1720444884227678255),(443,210015244214303),(448,22971214034791723016847364),(450,98967321255976),(452,139104395133012),(453,139650057355321),(454,127557644714179),(455,17114185881),(456,116560312827961),(461,229252805451826),(465,1135009369202589759),(466,139102516314202),(467,16980287693),(468,16912679036),(469,1058472919582498986),(470,51177793126413383383891275808239812612),(476,1459212463857246274),(481,17181810909),(483,179225630400578),(484,130857387450534),(487,1085498367583740083),(489,8437762202817418392333456498638852),(491,842272647731691668),(492,132502493905049),(493,104584111088182681240395842),(494,9335115445928258248868),(495,181974409265182),(496,1472723262739357762),(498,127007150604483),(501,12765628835850292469837),(502,9297969753449839820898),(503,7858808427987819995177),(505,810740298816208948),(506,139104127525077),(511,115463853326546462927396911),(512,112713566543962),(514,14966972506),(515,129208119943349),(516,1080947481573720121),(517,129206509461594),(518,14966579290),(519,351319808027246622),(520,16175128802),(521,1143997876692525113),(523,8892389116448324624553),(526,1892447),(528,139103053652058),(531,93695551328666362029875225),(532,139103053717594),(534,121509659238490),(535,4612172440176251281444),(537,9335106464570412580954),(540,139103053258842),(542,121510330343514),(544,13578415989046484197455),(545,23576045938032805247467550),(546,121510330736730),(547,12550840490),(550,873801142919979098),(552,572017632728301606),(553,16107839691),(555,1416249783722873482257833098845181039866093604),(556,9408897950511454011578),(557,122060555894874),(558,4612231004014105788445),(559,14499586727437553278980),(560,14462819373070820950046),(561,122060556288090),(565,1513271052884099148),(566,995412079572910171),(569,1144036914724323419),(575,14757800629119163580434),(577,1603335349118591012),(579,1135028615823720539),(580,18482006821439823091943128905249836893707718684069031437418500),(581,126034132639500296744484900),(582,11476992165),(583,93090424367598141247471652),(584,1139539362880897114),(587,1022576859644940531926141714486),(597,11437233557519181668374),(604,1040448624059105429),(609,1058470170266607778),(610,229263878889564),(616,72846488553457669969150128),(624,990909029768667298),(626,69293758047160790948467845551450456068),(640,14499703851815465615364),(652,14295867540),(655,1720497661725335607),(659,71335294173751263377039523),(663,1139539913106489500),(664,38386863026392951834222614),(672,1878057675569782834),(674,12550840468),(677,122056663572631),(681,17114833131),(686,23891640325),(691,17181958379),(692,38387564223372723652878391),(706,1022595298863129988764095176786),(715,15436439719),(717,131407411994782),(720,138554169589859),(726,15385080012813586153514),(737,1711436583582261277),(741,9372081028507381202968),(742,1720444884228071486),(743,1711436585461260333),(750,11437661400033671946278),(752,25502392397),(754,138554573168874),(766,1067474072261460123),(769,9371999958215322099796),(770,8855491114249071943764),(771,1612347497383387183),(779,210015244501039),(780,132507192090782),(785,9445881516150992003248),(790,17114587310),(792,14056842373115293614106),(795,195720250826797),(796,130303403532450),(797,9371999915327724838936),(805,129208120000699),(811,1622111),(814,109417084915129651878133802),(816,140754468569264),(822,237501088940082),(850,4685968447312394436646),(851,115457101728133599696740407),(859,37782916801080430097506354),(870,1058449279075893421),(874,208915598368797),(878,4612194985665668808784),(879,572015983461122086),(882,69827377897575),(883,1144052859925217334),(887,3416427),(891,15975263202939601338387),(893,3449141),(895,4686036005155968368732),(897,12550840484),(898,130869835760325128897200163),(899,126034132481866612198375459),(900,3252501),(904,3186971),(905,3219739),(909,14351972259497553444882),(911,1720444884227596335),(912,233103042428978),(913,231453774987314),(914,235302065684530),(915,3514715),(916,3219749),(917,3252517),(919,3252519),(922,3449129),(926,959378882964062357),(928,213860246675522),(931,1765437995051483176),(935,129205234262179),(938,3547445),(939,1139540462862295221),(941,3449143),(945,3383611),(946,3416379),(947,563006583974764585),(954,9372081028507381432372),(955,3383643),(957,3219781),(958,3252549),(960,1720444883825385566),(962,3252551),(964,3187019),(971,4169446090902021226537),(972,3416411),(973,229254751731762),(974,8892389116999288594608),(985,3514721),(989,563016481458839608),(990,3481957),(994,208915598770267),(995,11363577187812761837597),(997,3383659),(998,92919471218836),(1000,3481963),(1002,3187055),(1006,68726054101069),(1009,92919471218838),(1011,227055728476210),(1015,11363577186163292930067),(1020,1720444883825385563),(1025,4612172458870298001482),(1026,1058449279075770522),(1028,572019282264440900),(1033,38387564232380472663433271),(1038,14094366441079263076446),(1040,112162736849050),(1043,11437526295343385714710),(1044,846779546430947482),(1046,15348263060567642005554),(1048,4612194957624632320041),(1051,3984960624771434192937),(1056,4686035994707386359861),(1065,210015244656719),(1067,7822266263500544499864),(1071,130857454854339),(1077,15772180658),(1079,1720444884228071515),(1081,15772065955),(1082,9372081028507381481530),(1083,13209012797536503578694),(1085,1720444882952609847),(1089,195720318378052),(1091,130304208838818),(1095,14130701413051953242153),(1097,16175161575),(1106,140204712886453),(1109,128653061988458),(1111,10201538614),(1113,13171245517045613633572),(1115,10920747242002669969446),(1117,1144030866067587135),(1119,102264782921786),(1123,4686017992405652463672),(1161,14094393464880010092638),(1194,117111143178393),(1198,563016481458847800),(1203,1892574),(1204,1720444884026351671),(1205,12550840474),(1207,139104127639708),(1208,2761035),(1209,3383607),(1210,12765570287405265018909),(1211,11437553315291949621270),(1212,1071985919434211494),(1213,1603407919570575428),(1218,1040456322788065461),(1220,116560313409685),(1222,15772475570),(1223,93695551328666912121307177),(1225,1896085269292834854),(1226,3481959),(1227,4464382312605236477972),(1228,544997684500004920),(1229,1044962119291134120),(1234,130305752391836),(1235,13503521126143666995231),(1237,1630371791967707210),(1238,1085496718316355754),(1239,1630365194897940522),(1240,1058463023441027221),(1241,14228602938),(1242,405370151186817093),(1243,126035128889809657284673589),(1245,195720318345252),(1246,3383655),(1247,1603343596931948585),(1249,1892502),(1251,140204713017525),(1253,4685954936513512489010),(1254,195718640336932),(1258,124258371535043),(1259,195719982514212),(1260,115463853326546462927396895),(1261,208915598630972),(1262,1603335347977494563),(1264,14094924830806597451855),(1265,3383679),(1266,14295400541),(1267,210015244574799),(1270,16980213949),(1273,210015244476478),(1274,4058747612061388652585),(1275,3416445),(1276,16980517077),(1279,72846488539946319787458718),(1280,1342130966160039973),(1281,3481897),(1282,4464607518428148195369),(1283,4685981960860928294960),(1284,138554169557101),(1286,1603350194404778020),(1288,210015244378174),(1291,544992184458739750),(1292,25703686200),(1294,3449209),(1295,14765695181),(1297,12986931216839401267231),(1299,3416421),(1300,572023680512278584),(1301,3416373),(1303,210015244394575),(1304,810737553594581141),(1307,1612358493171146790),(1308,196819494158374),(1311,12765570287955625025562),(1312,139104396091548),(1314,37782326334113491792052260),(1315,13355938164705535516714),(1317,9298240005718479437935),(1318,11363446581224343371796),(1319,9298154420829597089961),(1320,23892639749),(1321,8781713157803040268458),(1323,1711436585461309493),(1326,115463336817676664797782057),(1327,1711436583984865309),(1328,208915598319661),(1329,4686036005156035461182),(1330,130857656189159),(1331,27918278712),(1338,1040456322788008085),(1340,140753663131817),(1341,140203706343593),(1342,139100369076372),(1343,7859186777094220038306),(1346,140754468700317),(1348,13135225823437870047300),(1349,15386052784834734514226),(1350,13355951675504417628234),(1351,1139539910891815085),(1352,14228742341),(1355,563012082405703748),(1357,208915598762076),(1358,7343049350197241128486661276581930),(1361,195720653922372),(1362,38387453335714659312222246),(1364,38387453497865138430525490),(1366,15772115107),(1367,120960574455877),(1368,208915598770261),(1370,1612358492768493606),(1371,1720444883556851791),(1372,11437260581316170539030),(1374,1612358492768493638),(1375,210563725279268),(1377,195720318378020),(1379,544994935116857380),(1380,202317723713613),(1381,1720444884228071518),(1383,14228070454),(1384,114362363740231),(1385,208915598368813),(1387,1612349146650828835),(1388,1818819),(1389,3449191),(1392,13208364209366475661353),(1397,1603340847884443689),(1402,126038375449184045097173028),(1407,954862087989067925),(1408,563016480049299512),(1409,563016481123303480),(1412,4686036005155095937084),(1413,11437553315291949621286),(1415,103366643851418),(1421,68726657818669),(1423,14295793685),(1428,3481969),(1429,38387453542908282603651134),(1430,4685981958111276711986),(1431,12175328514744127152194),(1437,140754468831419),(1440,1657393389933281360),(1445,572019282264277054),(1446,3449189),(1447,130304678707373),(1448,103365704229024),(1452,32644797429120939409686569),(1453,15705358435),(1458,12483723315),(1459,14094393464882962882622),(1464,139103053717676),(1465,544968543952085028),(1468,131957302050973),(1471,13135541006139734458404),(1473,314470019054511214022663528498),(1483,126455917600820),(1487,210015244181535),(1488,11437481256048577101871),(1491,208915598319645),(1493,132507057873052),(1495,1153024870512304281),(1500,10403119255),(1503,8892402629444485013660),(1504,99740549559793661095010370),(1508,92369178271801),(1511,52178243255081260602010120081843200026),(1514,8744815149014570197146),(1515,11437260581316170539046),(1517,206720266993785),(1519,229255087276082),(1521,126458065084500),(1523,210563054059570),(1524,4685914399168258334775),(1527,179225630400581),(1528,140754468823253),(1529,486442641329258546),(1530,1603350193733214249),(1535,15532644931812305838116),(1538,1607847196761096272),(1539,1342104577746755623),(1540,229256563843149),(1541,13208440772759499759657),(1545,7383678546518012194749183076696100),(1548,1878059874593038386),(1550,14093884491596093153335),(1552,569483248557709473859642834972),(1556,1153060607122931818),(1557,1892375),(1560,14093884491596361588791),(1561,8744603470484557111450),(1563,1603340845535633449),(1566,1153060608599883932),(1567,1896074272699867186),(1568,959370086871089305),(1570,9297996781647626756220),(1571,12987016786332638355488),(1573,4612172461069388365874),(1574,98966449619093),(1577,2974053),(1583,9372026982009962094644),(1584,8855473082259450224692),(1585,128654940856372),(1587,4169446102448839639090),(1593,544994935116832809),(1595,1139510223473770644),(1596,139100771729578),(1597,1801489334609272867),(1600,1486237360290619461),(1604,195719647174733),(1605,14021128846211247677481),(1606,1459212464327065669),(1607,107606351877260708879630372),(1615,1711436583985127484),(1616,1878054926387961875),(1617,208922041360492),(1621,1720444883825385534),(1622,108504708255088173711245348),(1623,8855491067518686625846),(1624,1720444882751307807),(1626,1062978720179380399),(1627,1387139475112747028),(1630,117110539198617),(1632,1062978718233223331),(1637,13020602547),(1638,11585118260682169860122),(1643,38387342839913744695730217),(1644,1630365194897940554),(1645,108208232855467524713939002),(1646,179225966002247),(1648,116560313131065),(1649,9445818464107210014889),(1650,107605761446326966176481300),(1651,120960574726297),(1658,195721459228708),(1659,1603350194001715241),(1661,1720444884227645487),(1662,14295670937),(1665,8560099994902725992584),(1666,9372081028500267327591),(1669,208915598762075),(1670,103366241173541),(1671,1878100562362212459),(1674,131405465313438),(1676,1044931881915941017),(1682,131957099700278),(1683,9372026955621683495024),(1684,64079709988103594253148296),(1685,195720318345284),(1689,837761893560393765),(1691,179226771349575),(1694,13356212885382383886434),(1697,131951596871792),(1699,1873567271356948535),(1705,92919001432212),(1708,837757502024245384),(1711,527421698712905554112838803506),(1712,1603343596663513133),(1715,9335124487216131555484),(1717,199567937781810),(1720,103915929772194),(1724,107605761603952953134563373),(1725,140204713017531),(1727,15503630499),(1732,139101912670395),(1733,13691756731),(1734,563016479982190648),(1735,208915598811227),(1736,1153060609002799285),(1737,846776247694729379),(1741,14094370921041806483550),(1745,229256563884123),(1748,896325414856021191379609542754),(1756,1080992565509857332),(1760,17114652846),(1764,140203505017054),(1766,8707921670213134147747),(1772,544996034964029478),(1774,107602220121856116385284149),(1775,873797844385079445),(1777,139104060407995),(1787,959370086870974617),(1789,140204713009365),(1796,139104060408012),(1798,1053968770869780564),(1799,1612349146919657510),(1801,13135216819544397938756),(1804,9372080998817211940988),(1812,138554573144173),(1813,139648178307193),(1820,1711499815500619836),(1834,9298212981914779746415),(1857,1144016572014461054),(1863,13020651699),(1864,15168192699),(1865,8707921672961711890605),(1867,1080992568865448047),(1868,128657088520298),(1871,13577366650333441122352),(1874,1135006073419169829),(1882,14094393462680986837086),(1892,126458065264742),(1894,9372081028500267327595),(1901,13134838447348187054133)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475392 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2822249c0851705 0x2121c4c2930712 0x12bc0e4449f8622 0x6a40e887048947) (w 0xf6225ac5390436 0x2ec0e486a5038a 0x12d40f980f5067a 0x97c0e68cd70516)) (q (w 0x2aa440f85c10b7e 0x1a9c40c86fb06e6 0x2c15d82230a72 0xe2424f82a5033a) (w 0x8e450482930596 0x56408740bb8b6a 0x27b215dc48102b3 0x127e34986910842))) (q (q (w 0x101400944b78d8a 0xaec05d4405881a 0x12da05dc2930712 0x28242da80bb0a16) (w 0x2ee16582a50526 0x29c05284050949 0x152402f844d07ae 0x35fc33884390842)) (q (w 0x272a053c7570582 0x2cea165c50b08ea 0xa4c2da82b50d8a 0x17a05dca090176) (w 0xfc423142938842 0xf5e2a584a48713 0x111a149c4390525 0x141c22d44b78426)))) (q (q (q (w 0xbf617e81c88983 0x28fc15a81030669 0x11d412f8799057a 0xb341848384857b) (w 0x10c422a808e8613 0xf444b3804307ce 0x6a021c49512aa 0x338411143858232)) (q (w 0x131e25682228863 0xe3c1d3829f0cc1 0xca426388fd0d72 0x28e2263c223015a) (w 0x11ec23e8285850a 0x81c6258441038a 0x6a41678adb1652 0x14dc406880f0346))) (q (q (w 0xa7c2e38d8f058a 0x13740408901071e 0x20bc0c684c71212 0x2b4194804511ce) (w 0x338a167c0110446 0x84468a8191110e 0xf6435f81430c46 0x11416782a90b06)) (q (w 0x50e11180ad0652 0x1f423789ff00e5 0x3f2167c5830552 0x88c25688fd06da) (w 0x187c07140fd808a 0x160c154828900e6 0x64407e428987b2 0xf6402282a90422))))) (q (q (q (q (w 0xca411180ad0b06 0x2a4422983e681fb 0x11be08089890036 0xca4263c1fd19c1) (w 0xca2264c223015a 0x132e11180ad0102 0xf041dd8aff0119 0x4043f184c905e2)) (q (w 0x88c0568329008a 0x6657f801885e3 0x6424a8b5116e1 0x1143f1810105e2) (w 0x132411180ad0652 0x3f40a184cb0dce 0x2a8c2958c048033 0x54c1968d25195e))) (q (q (w 0x1b9c1d881018862 0x634480838b0bf2 0x88c05683290102 0x3382178c0fd0286) (w 0x115425480f30936 0x1141e682f107ce 0x88c05683290032 0x17e408086e68033)) (q (w 0x2040c689010716 0x50c11180ad0652 0x2b440d540f381fa 0xcb46928429011e) (w 0x12040a98495074e 0x14dc3738045105e 0x6340a1838b0bf2 0xca4040890101fa)))) (q (q (q (w 0xec400c8223015a 0x661118ce101e6 0x27b425683a711f9 0x23e2af82230dce) (w 0x5ec07f840d02e1 0x50c04740f381ce 0x240200cc01901fa 0xad200cc0190996)) (q (w 0x23e1b983871b16 0x6a07ec367175d 0x20140a780c106ae 0x131c4b740c18232) (w 0x86c02740ff8652 0x26bc32189b5048a 0x2ca455184ad0742 0x2d3439187990dde))) (q (q (w 0x205c40d846708d2 0x30c42b48b4b1032 0x20ac5b288e906e6 0x1de402781f68203) (w 0x914135818508ce 0x19045648397048e 0x12b409089af0c86 0x1bbc5948aa30aae)) (q (w 0x205c40d8b4d0f32 0x10a40bb404f9032 0x12b43e18391144e 0x142c04088ef146e) (w 0x13c2e68acb05da 0x20ac2da81010622 0x6417f808b11f2 0xcb462f8c630652)))))) (q (q (q (q (q (w 0xbfc045818d01fe 0x2043ba40ff8032 0xbfc04580ff0287 0xb5207fc0190652) (w 0x128422d414f8102 0x3043f1846f1ab2 0x3060fe817d008a 0x142c59680810339)) (q (w 0x3020b8c2af08ea 0x7f41c881710872 0x8640e6896f00da 0x6407f838b029e) (w 0x6a4186406d8652 0x1644090871f0183 0x2b2c4b485570c6e 0x205c3db87d10c86))) (q (q (w 0x1f9c3908bf30fbe 0x32020b8c2af0f36 0x155c09081a9030e 0xf4c51386ef1a56) (w 0x11dc040819d036e 0x6720bbc25f08f2 0x15f40e289bd146e 0x220c10882070f6e)) (q (w 0x17c1d882a304c6 0x78c2148a1f092a 0x61e02285b502ee 0x2ca4136823f0151) (w 0xcdc56d87990dde 0x206440b881b033a 0x20245658a070102 0x5c40c384750a16)))) (q (q (q (w 0xcb40498b79064a 0x64194814f00da 0x8640e6825f0b6a 0x1e82036c38b01fe) (w 0xe64259847d0306 0x34ac0048c4b0352 0x2040ce8537058a 0x20345a6825f01da)) (q (w 0x82c00884dd1b1e 0x8642da81cd055e 0x3fc194806d0032 0x65a054c06d0aa6) (w 0x1e0c17781070dee 0xf6c1838ad70aae 0x1edc39383b7076a 0x19b45f98c670f86))) (q (q (w 0x13640fc87e70e4a 0xabc12f848108ea 0x41e10c819d0be2 0x7de1d389ed0505) (w 0xc94016810703c6 0x44054832d0bca 0x7342da801900da 0xbf40e6406d81fe)) (q (w 0x842054c019015a 0x1142c18d0304c6 0x290436280fc815b 0xaa405640fd8552) (w 0xca4054806d015b 0x404188804e80db 0x36e470484290ff2 0xe9c5cb88ef065a))))) (q (q (q (q (w 0x20ac036808102a6 0xbfc04588f9031a 0x13e05483290032 0x13a07fc2890099) (w 0x3146a9404f93f2 0xdb468c8191011a 0xaa4054858307b2 0x50c67080c58652)) (q (w 0xbfc04580a9009e 0x13e67083290032 0x2a2080c4290d31 0x3182083c3290102) (w 0x33840278107018a 0x6417f808b11f2 0x38c03d82ce809f 0x2e7c230869e80f7))) (q (q (w 0x180423040c599f6 0x50e747882081c7 0x70c0098d8b01a9 0x5442d4840b06ae) (w 0x22206accb50a8e 0x5461158e93085a 0x4e20c6c06d0d21 0x1434017852d067a)) (q (w 0x85c05780cf016e 0x11d412f82b50436 0x2de1fc80bb0b22 0x2dc6bd82cb0715) (w 0x1f9c3d487cf151a 0x2ec2f8853f0e46 0x734157806d065a 0x11d426b84150032)))) (q (q (q (w 0x67427c83910842 0x142c59640cf809e 0x7341578d7b0716 0x13c03682190032) (w 0xe2c28580348273 0x33c09c8553009e 0x11d40278219033a 0x63427c83910842)) (q (w 0x33e19480a90102 0x142c0838b2d0339 0x13e4210839108ea 0x86400c81cd055e) (w 0x33c35c838b009e 0x11469487e2820f 0xae2cb802a8273 0xe9c09c83830d31))) (q (q (w 0x2a4194806d00b6 0x2b2a02dc107019e 0xabc196832517ce 0x33e00c804f039a) (w 0x11b40be814b0f99 0x5443378a8e820f 0xcd209cc43900be 0x52e337854d089a)) (q (w 0x4e401a418d82a2 0x1b434d804f019e 0x20645a68482819f 0x8642fc80cf0d3e) (w 0x68c027819d0a6e 0xa8c040802b07ba 0x17c03680a9008a 0x33e194805b0872))))))) (q (q (q (q (q (q (w 0x6d4067850707ad 0xa8c040802b07ba 0x114083843900be 0x16c19480a900da) (w 0x41c00840cf8722 0x41c067838a820f 0x33e02d83290152 0x2d3405d83250aad)) (q (w 0x23c351881902a6 0x10a42858b710546 0x2ec55f881c811f 0x142c10c808102a6) (w 0x33c132838b0852 0x13c19480a900da 0x359c2cd819c820f 0x41c29a8537064a))) (q (q (w 0xf740d1808f02f6 0x7f402d804f0032 0x33c132838b16e2 0x23e19480a900da) (w 0x954015857d1a31 0x33c5b882a3011e 0x1a640548329008a 0x16e036805b13da)) (q (w 0xca2047c4751659 0x16c34d80a9029e 0x71414240cf809e 0x312c1cc820708fa) (w 0x34ac22081a30352 0x67414f82c50a6e 0x2b6c5948081071e 0x363c406880f169a)))) (q (q (q (w 0x734157825f0b8e 0xca402282190032 0x16c10584dd0152 0x13c06782a50022) (w 0x205c28f84a480b7 0x21041ab80ab011a 0x2362d78a53056a 0x8ba067c0ab1a8d)) (q (w 0xdb456c83910a0e 0x33c15a8333089a 0x23405d800b05ce 0x1b141c5820b1ae2) (w 0x34642cb81db0d7e 0xa241ec804d00e6 0x2a400c807b0b06 0xaa402781cd00da))) (q (q (w 0x114200cc32900b6 0x1361bc860f03a6 0x13e1ab854d0b51 0x4640278bbf0899) (w 0x12e025896a80b7 0x29fa036c4e30d6d 0x2a6337854f0a9a 0x41e6658d930195)) (q (w 0x103a09cc5830411 0x291c2888273073a 0x383c55e89e10b1e 0x67400587810a7e) (w 0x53e05d8239054a 0x2d9a0bdc40b08c5 0x1a6422d809512ce 0x2564f985070852))))) (q (q (q (q (w 0x64600d89a50665 0x1a8a0dac3bd07c9 0xb842314095812a 0x2544f686a30a0e) (w 0x19d204ac9f30852 0x25440c8a1d0032 0x124c15a41f986c6 0x52434c41fd8446)) (q (w 0x82602f8b710932 0x259c6e0863300e9 0x6742f881aa80eb 0x2d6c12f82390176) (w 0x8262f482088357 0x28a210bc50d02fd 0x1004065421b8a16 0x21ac4d882e8845f))) (q (q (w 0x201402c821e847f 0x28c410f42558a5e 0x313412a814906b6 0x1a6210fc4990293) (w 0x362474782091866 0xef41e08149189a 0x47c30c4149892a 0x70c00d805b80b6)) (q (w 0x1f603e84728387 0x33212ac13305ad 0x6d2066c69f0bde 0x6a418a41b586ae) (w 0x1cfc0d080f884e7 0x686158822d051e 0xbe03385f7005d 0x2c3a033c2b3017d)))) (q (q (q (w 0x62c0ea40bf81ae 0x62e1e8897881af 0x1a4a142c00d0541 0x21bc478428f86b2) (w 0x2a8c6408120853f 0x43a159c6ef144e 0xda461e42cb8102 0xb3e1b584390842)) (q (w 0x840118ce51055 0x6b42ab4021804a 0x86a012c5390b82 0x25c423541ad8c06) (w 0x29040a0833085af 0x36441ac82c1051e 0x38343028a048283 0x2c3a147c91f11ae))) (q (q (w 0x142410b42e19772 0x7441108706842f 0xbb60e285dc85d3 0x1c340bf80e10955) (w 0x35ac2c842ef832e 0xbf6052849885e3 0x2b2c09085070711 0x248445d85cc85ff)) (q (w 0x23ac0b38ddc861b 0xabc5ef43159242 0xca648288f31272 0x24da186ca190619) (w 0xcb648188dd15c2 0x87c346850b0199 0x1262066cbf106a6 0x2ee4198421f8292)))))) (q (q (q (q (q (w 0x151c18d43379386 0x142c48943598afa 0xe9c01c807686b7 0x3ad462684c086cf) (w 0x3ad21b4c3590932 0xda21b5c0cd0a16 0x278c1b58429043e 0x641ac86750fea)) (q (w 0xcdc16e436986ce 0x87c27d82711d1e 0x9c61ad83a713da 0x87e214821f0865) (w 0x19d43fa89e304e2 0x9c61b3801906d2 0x19c419bc3d500c5 0x31e21adc5470c96))) (q (q (w 0xe141ab859f1d1e 0xda61a986990a5e 0x8ac15185270319 0x10e4210896f00be) (w 0xeba0c6c36906a6 0x29921a4c3570692 0x47c009436b8afa 0x248a009c17b08b6)) (q (w 0xdcc06c411f861a 0x30745858977056e 0x5ee138810e81b3 0x2f6c3fa89e30199) (w 0xda2066c1e702f6 0x33606682718852 0x17c11588571051 0xb041b484390842)))) (q (q (q (w 0x334087430d86a6 0x59422f8188819b 0xabc0aa863b11ba 0x231c10d8acb018a) (w 0xdec1bc850b053e 0x30dc6268aae8313 0x2de40c888dd11e2 0x10a434c82ff0b6a)) (q (w 0x2541a980210312 0x278c3778a2b1792 0x1fdc51380cd0fea 0x626087817b17b6) (w 0x6244818edb11cd 0x2f6c3fb8a27019a 0x6bc1d6418982f6 0x237c4798303046a))) (q (q (w 0x28ac0c488451282 0x2f243408bdb0fee 0x626066831102f6 0x2664429850b1369) (w 0x1bbc46e8acb0242 0x19d43fa89e30fee 0x3a5c5ad832c846b 0x278c56588aa865b)) (q (w 0xcac231436d8fea 0xdb4283850b0852 0x111c2468c7701a6 0x62416080cd12d6) (w 0xcae0bd8bc90cea 0xdb62f984b7135d 0xde623a84d90b09 0x35fc05f863918ed))))) (q (q (q (q (w 0xde41608353014e 0xcac1b68921065a 0x1ff43fa86ef132a 0x5ec5e486750fee) (w 0x62416080cd06a6 0xdcc45f40a79a86 0x1fd44f180a7012a 0x2560bd8bc90cea)) (q (w 0x151c33883371995 0x22bc04a810e814f 0x4e2028012812b 0x12b40b381e702a5) (w 0x5400c40bf812a 0x92402a801e819b 0x2dcc09987690696 0x27640d7816502aa))) (q (q (w 0x1ff45018681055e 0x1fd44f18cfb12e6 0x235c475801f8cea 0x231c256815300ab) (w 0x17a0bdc31101da 0x151c6f1842102a2 0x12b402a415192de 0x19d43fa89e310a6)) (q (w 0xc44076817b04e2 0x2b3a02ac095017e 0x254064805502a6 0x15604a80cd017e) (w 0x1fd44f1808105b9 0x3a3c5a740bf8cea 0x64424a85fd077a 0xd4c214869916f2)))) (q (q (q (w 0x25400c80bf04ba 0x2fe04a801500aa 0x231c4df801f1205 0x7a064c019053e) (w 0xbfc48188f110a6 0x120411a80c90852 0x1fd44f186ef0622 0x645ed87f7144e)) (q (w 0x7c2568314803f 0x545ed87f7144e 0x15404a80ed017e 0x2540a98204803f) (w 0x25400a801f00ab 0xbbc0d48af4817f 0x278c4b9847d173e 0x1fd43048c190f36))) (q (q (w 0x3b433a8a290fee 0x142c1578539108a 0x33621484948193 0x15f40e28e97052d) (w 0x98c0228211040e 0x33421b85e90546 0x250406484290d32 0x3242da8100819b)) (q (w 0x23cc4a080cd0606 0x25400c82050193 0x7c05f890506a6 0x25200fc095002a) (w 0x12b445d40bf82a6 0x3363fa89e313e6 0x1c4c39780d91365 0x33ec0b0817f02ae)))))))) (q (q (q (q (q (q (q (w 0x25cc4f1876510a6 0x7a433a87f70fea 0x19d45b280bf019a 0x26ca066c01f0032) (w 0x2fc00f80cd0006 0x47a05fc0bf159e 0x244c2858491095a 0x19d43fa89e3017e)) (q (w 0x25400a801f0032 0x32202ac055017f 0x24541b9809503f2 0x15400f8019120a) (w 0x5405f8205017e 0x10a4297401f812a 0xd5a02ac36301a6 0x153402e85b108da))) (q (q (w 0x2562468ddf037e 0x2fe1b4843902a1 0x110a064c28f11f9 0x7c71540cd98f6) (w 0x3640a9827681b3 0x5a42444101803e 0xcf449f802f023f 0x246c04082d91832)) (q (w 0x125404b80b10852 0x214434084810936 0x1bbc3cc8a2b055e 0x23941d886370a72) (w 0x16dc56181a9137e 0x9dc0768947144e 0x2ca4080822901b2 0x6417d87f70ffa)))) (q (q (q (w 0x7c4a688f91216 0x12c407288ce805f 0x9dc00f802f06c6 0xbe016801f803e) (w 0x25e1d3829d0bd1 0x25a06cc4b5023d 0x7c6fd82650d72 0x18dc30380d8812f)) (q (w 0x247c1438c191332 0x3a641578315121a 0x29442a98acf095a 0x1e643778b29132a) (w 0x1fdc3fe8801144e 0x7c04580110cea 0x25c01780d98032 0x4062a9801e81db))) (q (q (w 0x25e07680970409 0x7c01781f701b1 0x1f2c2f7859281b3 0xc4c3db86ad06a2) (w 0xcf419d836f06e2 0x24545ac883715d6 0x4413282590b6a 0xabc49c88450d72)) (q (w 0x237c4a084ad1246 0xbc08080d9120a 0x7c04580970612 0x271c1fa88a4805f) (w 0x1ae41e189c6812f 0x7c01780d9914a 0x1edc4f18c1c803f 0x5242da8d2b056a))))) (q (q (q (q (w 0x125424c86990762 0xe9c4f6801f0432 0x68411582b481db 0x2b5c0d18ac907ba) (w 0x2b6c3b28af51652 0x206440b881b08f6 0x142c11e869f165a 0x3b4214868d16e2)) (q (w 0xd640ce85f90a6e 0x54c00c8223055e 0x73410c825f1852 0x4062c4801f054a) (w 0x142c047411f8596 0x1f1c0f981ba811f 0x1bec3918b291ac2 0x206440d81d1169a))) (q (q (w 0xad41b98c1d154a 0x97c29b808f031a 0xa940ce85f9055e 0x88c08f801f0432) (w 0x4040f181cd0032 0x17e41f74101803e 0x8640a9835b033a 0x7c111828b039a)) (q (w 0x10439a81f4823f 0x2a4425d83e70f52 0x6642d983f108a6 0xf442a3818b038a) (w 0x166c07384a68083 0x136425183d10082 0x6bc05f850b08ea 0x78c00c81cd0516)))) (q (q (q (w 0xa9408082c9023e 0x32b451b4041803e 0x1040ce81cf0a6e 0xb24157811f03c6) (w 0xa9410c80190446 0x734080828b035e 0xcd415a4041803e 0x27b406d8bb90a62)) (q (w 0xe9c4e183d100c6 0x205c37789af0426 0xa9410c850b1596 0x87c00f81c90446) (w 0xa940498239039a 0x18e040801f0082 0x1b7c3c181d1032d 0x142c23e847b078e))) (q (q (w 0x6740db825f0356 0x61a05fc0bb0472 0x824076869900b2 0xe9c4f680bf0852) (w 0x88c031819d02e2 0x24c05d81cd0432 0x10419282a50472 0x128a02cc481003e)) (q (w 0x674047817102ee 0x73411182af0596 0x1640f183250176 0xa9402080930472) (w 0x7dc02cc01f0432 0xfc40618c7880c7 0xec41db8a8d016e 0x84c3d487cf078a)))))) (q (q (q (q (q (w 0x1c8c3f38c6717e6 0x78c23a84d905e2 0x88c15780bb00c6 0x17c4008853f039a) (w 0x67435c85670472 0x7c10c8059005a 0xb401d810e805b 0x2a12016c02d06ce)) (q (w 0x127c2f18a410526 0x43c07e80fe80b3 0xb44fc802d0d8a 0xc40c08554805b) (w 0x1b1402c40318a6e 0x18e29e855680b3 0x23e13b84ad0359 0x280c45b81330585))) (q (q (w 0x5943fe8b730846 0x31cc1ae81cf02be 0x247c15780030cea 0x20d447588d717c6) (w 0x23c2c484ad159e 0x18fc00c802d0d02 0xbc0ac802f00ca 0xbc4fc802f00b2)) (q (w 0x32dc05e81e0805f 0x143c01387550246 0x11e423b87bf0fbe 0x2afc2458b9f0d3e) (w 0x24c0e58797137e 0x6bc157825f0432 0x8e419280bb0516 0xd4c141408f854a)))) (q (q (q (w 0x335c15d819c816f 0x88c00c8239011e 0x78c0e6802d0516 0x102047c02f054a) (w 0xbc04780418092 0x8643cb8238811f 0x1ae4032856708ea 0xb4145808f0022)) (q (w 0x78c0e68223055e 0x259c0a7408f805e 0x2b2c4de87cb0a0e 0x8644df8abf0f6e) (w 0x2ec11c832513f2 0xa2c0d782a5011e 0x10401781cd005a 0xce44594041805e))) (q (q (w 0xa0c15a81af137e 0x27e405b8c290432 0x73404780410d72 0xb400c802f0516) (w 0x1063628140805f 0xbc047c015021d 0x89c0e3818e816f 0xfe4086810b004e)) (q (w 0x25d405784bb097a 0x182c30487a907d6 0xad40fe87230e42 0x136423a850b010a) (w 0x97c01780590082 0x78c016828b0446 0x34f415e4041816e 0x205c14883b70dde))))) (q (q (q (q (w 0x2b2c50388090582 0x136423a850b03fa 0xb4145802f06c6 0x2dc020821903c6) (w 0x155c629836c815f 0xd8c1608d0d017f 0x32840d381248187 0x206440b8abf187e)) (q (w 0x30c45a5846708d2 0x21415a83730ad2 0x86404980af0186 0x97c01782a50082) (w 0x78c016828b0446 0x2dc19282390176 0x252020c02f01b2 0x1c0c4b7846d1b9a))) (q (q (w 0x1514087817906c2 0x2be0178041005a 0x1c0c0dc809514f9 0xc3434682930872) (w 0xb0405782cf06d2 0x256020802f005a 0x83c321829103c1 0x42c0f2828d01c6)) (q (w 0x2ca44ba84bd021a 0x21ec40b881b0f32 0x136423a850b17d2 0xf8c079859a815f) (w 0x332c4cd8349009e 0x29c0bc86710d1a 0x29e167802d0a8e 0x6742fc888f1839)))) (q (q (q (w 0xa2c1118667014e 0xa0c152802d0432 0x27d2061c3630092 0x29c0ce40d98bf2) (w 0xad405780c301b2 0xa0c1528095010a 0xd8c02080490432 0xa2c111825f005e)) (q (w 0x10605b81e3005a 0x12602089f9003d 0x10a04ac9f90081 0x7ac18388090762) (w 0x281c40c8abf15b6 0x142c04a82191596 0xa2c020802f054a 0x8e419280bb005a))) (q (q (w 0x68c38140498092 0xc941528491017e 0x7c10c80bb0472 0x10404b804900b2) (w 0x30ac4bb4049805e 0xb4014828b0602 0x88c43d88190eb6 0x7c15281e7056a)) (q (w 0x10404b804913f2 0xd8c0724029805e 0x142c02a83a4805b 0xa9401681c90052) (w 0x25c02489f9003e 0x234a00fc02f0082 0x156a014c3ff14ba 0x1f9c3db874d091e))))))) (q (q (q (q (q (q (w 0x4645d5805a805b 0x2c0409a8996805f 0x2f410a4041868e 0x88a024c34709da) (w 0x185406a4055855e 0xc744ec88fc80b3 0x25cc5308ba713ce 0x1fd44fb899513c6)) (q (w 0x247c33a87f70ffa 0x7c493883502b2 0x16c032892880b7 0x16e00c84ad11d6) (w 0x115a03dc0ad00f5 0x25629b8767035e 0x203424286fb05b5 0x23405d8237005a))) (q (q (w 0xac0ed81a31ae2 0x1141ec80731a32 0x160c1548289015a 0x14dc11180950516) (w 0x18fc15282bb033a 0x43c02a820b09ce 0x7c02d81cd03c6 0xaec0f1402b80ca)) (q (w 0xae00c802a805b 0x23f40148b9f02fd 0x26cc42980f702ce 0x278c4b9892914c2) (w 0x444fb80ab1406 0x13ac3fb87fd0fea 0x257433a84e909ba 0x23ac0158923106a)))) (q (q (q (w 0x6400f84ad124e 0x38c5178b40808b 0x6c45ff405582fe 0x1fbc185405b868a) (w 0x6bc03181af186e 0xa2a031c6fb169a 0x203402d80630102 0x7242e384e70d0a)) (q (w 0x82c11182af0092 0x8640e684af003e 0x6402281e30056 0x88c157806c8093) (w 0x171c0e6801f0416 0x78c008819d0a6e 0xb5410c801f0416 0x7c01580450092))) (q (q (w 0x11600f814c8057 0x2e7c0988617013d 0x2c0400182810a16 0x20ac47b85d1008a) (w 0x1fd44f188e711f2 0x7c33a87ff0f66 0x11600f88f70476 0x2d941b981610509)) (q (w 0x16f430a80d511d2 0x23dc2af85b506ca 0x23cc4b989e311ce 0x167c1994049803e) (w 0x3545d58119070a 0xaac01288f10c2a 0x4dc00188e909d2 0x2c0c34384d70672))))) (q (q (q (q (w 0x23e441588f70092 0x1fd43fb89f7144e 0x11447988d10cea 0x9345bf4025803e) (w 0xc0ab82ab0efa 0x289c2748853173e 0x23e43fa89e319f6 0x171c34381371056)) (q (w 0x257433a87f713ee 0x1204012801f11ee 0xa02012c8e70056 0x1ecc43d85330262) (w 0x2c043fa87ff13c6 0x11940a6850b0cea 0x16d41b285d109a2 0x239c47c882b11ee))) (q (q (w 0x7c01282a90aee 0x3403881d6808b 0x1cb415b83731616 0x1fdc51380f70556) (w 0x19d43fa897313c6 0x7c11d88f680c7 0xe12022c8f3008a 0x35402f811917aa)) (q (w 0x23a447886150f3a 0x8f41268ad319ea 0x135c09b84e900c6 0x27dc02486850d0e) (w 0x19d43fb87f5144e 0x239c41588f70abe 0xaaa024c01f11e6 0x1ce4b485910486)))) (q (q (q (w 0x15dc0f482a90091 0x9447c804511e6 0x9343bd8b7e808b 0x13a45cf806300aa) (w 0x33ec3fe8b29144e 0x1a1c09b87f513c6 0x171c33a87f713ee 0x940f4804512ba)) (q (w 0x23dc41588f911ce 0x7c2af802b0902 0x1c29e82f4804b 0x9bc14a81f103b2) (w 0x273412d4007835e 0x142c2df8423084a 0xabc4ec800304a2 0x278c2af8ea51212))) (q (q (w 0x28ac01087f512e6 0x7c33a87f7144e 0x8b4289825a808b 0x27640e3868302fe) (w 0x6bc00381f116e6 0x278c3fe8a03144e 0x3dc2de87f512e6 0xa5407c877d0e62)) (q (w 0x297c2e880fb0e96 0x174c33a87f713ee 0x14cc2588380800f 0x5fc517851309ba) (w 0x3dc00388d313b2 0x174c2e88a5f0052 0x25cc3d98021008a 0x27dc5158a0313c6)))))) (q (q (q (q (q (w 0x1ff43fa87ff144e 0xac24086750fee 0x1682003c0250abe 0x1c4a583ed1126) (w 0x1e0038117003e 0x33dc4a388931299 0x239433a87f7144e 0x94003801f12a6)) (q (w 0x104417e89c2800f 0x7c03d83a88043 0x7c00380299296 0x8dc05289e4808b) (w 0x12644984111386 0x1c3e2835906c9 0x19d402287f713ee 0x1161578908800f))) (q (q (w 0x1644a285bf04a2 0x28ac48c884d0b6a 0x15600f86750fee 0x2c45d5843d0939) (w 0x16841d8816500b2 0x1541f68c370cd2 0x246433a87f7144e 0x1c01288e31d4a)) (q (w 0xe00f80030056 0x19d43fb89f70091 0x2dfa001c02b0006 0x1a7c2f780d50b6a) (w 0x1df402381550a1e 0x250407a80f90faa 0x29842f08ba704de 0x27dc50189e319ee)))) (q (q (q (w 0x1fdc3fe87f5144e 0x349c46f8675035e 0x1204001894b108a 0x1c012855f0056) (w 0x1641b24003803e 0x77c20240498b6a 0x259c1e889c3002e 0xae200bc5770822)) (q (w 0xdcc5858a1100e2 0x7c014800280ab 0x17bc2878a288053 0x2e7c1ff80d502aa) (w 0x278c4b980f5122a 0x1fdc3fa80410156 0x17444828675055e 0x21142da83650ba6))) (q (q (w 0x18ac118800e8083 0xffc00e89410026 0x3dc26b8905173e 0x17845d38685122a) (w 0x2ac4f1897314c2 0x21143fb87f513ee 0xa400b80410cea 0xe0018007004a)) (q (w 0x3e43be804916fd 0x27dc5308ba71916 0x6bc33a87f7144e 0xac24088e51d06) (w 0x25344a98007004a 0x99c00f800310a2 0x107456540038006 0x5bc03e819e800f))))) (q (q (q (q (w 0x31146cd89671386 0xdac00f85470a16 0x17bc76689e3128a 0x18fc33a821b0fea) (w 0xc3dd801f0006 0xc640b183de801f 0x2b2c2e682750892 0x2514709865d0242)) (q (w 0x192a014c01f0c7e 0x278c014802b036a 0x1fdc51386ef0fea 0xc622800f0cea) (w 0x278c0148359003e 0x1fdc3fa8a270dde 0xa600780030cea 0x289c11a81af16fd))) (q (q (w 0x3e43be86750fee 0x8dc2ae8ba709d2 0x18fc01584811c52 0x1fdc4fb85cf144e) (w 0x9400180290cea 0x192c6994041803e 0xac24081b516fe 0x1fdc51389f70bc2)) (q (w 0xd1c07c877d0cea 0x171c2f0855d0d0e 0x173c5138001001e 0xa433a87f713ee) (w 0x602080250006 0x192429480c51205 0x1d2c3c880510566 0x214c07d805701ee)))) (q (q (q (w 0x2ca44f1855d0b9e 0x1fd42758a2713ee 0x19d427487f70ffa 0x18fc71481e912ba) (w 0xa40008359003e 0x60128003001e 0x400f863f018d 0x1944a540018006)) (q (w 0x3722001c001003e 0x8dc2da8cb50c5a 0x19448a84dd0f8a 0x19d43fb89f70156) (w 0xc000808b0022 0x16ac0cc818a8007 0x251431385470b6a 0x289c04588e3137e))) (q (q (w 0xbb40c5400f803e 0x2c7c0b240259386 0xfb461b86690762 0x22c01588e3001e) (w 0x19d43fb8a270002 0x2332007c01f0006 0x3c00f84b10102 0x19d43fb89f71b1e)) (q (w 0x600080110006 0xe15782551499 0x8b40d48c131375 0x1f4c033879b1af2) (w 0x14dc426812702ae 0x3e00f8a2b144e 0x302418e81c11961 0x27dc569853713c2))))))))) (q (q (q (q (q (q (q (q (w 0xa41a1845c8053 0x278c3fe89950fee 0x155a014c6750fea 0x1062e98687049a) (w 0x12619485c7136d 0x1fdc29b80450f35 0x11600f893d0cea 0x46a007c47b001d)) (q (w 0x25dc65589f303a2 0x1d0c48483a31616 0xddc089806b0e2e 0x27844b987651232) (w 0x1fd44f1806f0a6e 0x19ac6bc87fd132a 0x1fdc5138a2b008a 0x14600f893d0cea))) (q (q (w 0x1fe40078b9f1211 0x278c037853713c2 0x1fdc3fe89950fea 0x2a72007c01f0cea) (w 0x251472a824f073e 0xc8202cc01f12a6 0xd2c16c80638962 0x28ac6bc85d500a6)) (q (w 0x1db438587f7144e 0x58409387d30226 0x278403789730cd6 0x278c29b87fd132a) (w 0xd52033c6750fea 0x2441188357080a 0x265c19c88050666 0x34ac1cc847f0132)))) (q (q (q (w 0x1642c4802f00ce 0x31ec3c88743043a 0x584089812700d6 0x144188800f1212) (w 0x1bc022866b1af2 0x26544f1897313c2 0x1fd45138a2b0dde 0x14dc33a87f70ffa)) (q (w 0x120447b893d12a6 0x7c31f80010056 0x1374023825a801f 0x1464f1850b1a16) (w 0x101202cc2af1201 0xd5c2d983550462 0x28a46cd85ef0122 0x1c61ff890080cf))) (q (q (w 0x11c033850f1842 0x2d6c29c828d005e 0x14402c879b0a6a 0x244407b80f50fae) (w 0x25cc2f08ba714c2 0x1fd44fb80ab13c6 0x20f431f86750fee 0x592028c00111de)) (q (w 0x42202cc66b00c6 0x185c308844b134e 0x86c685847d09ba 0x19d43fa89e30a16) (w 0x27425880e080c7 0x74150837d05ee 0x278c3b7870d0cd6 0x75c33a87f512e6))))) (q (q (q (q (w 0x1cb407c870900b2 0x3d4388806318f6 0x1e6405580f70fae 0x20f42f08ba70222) (w 0x33d200ec9f714c2 0x11c2de897b054e 0x278c5138667003a 0x3dc3eb86750fea)) (q (w 0x298441e85e1174e 0x278c4b9807113ee 0x23bc31f86750fea 0x14401584810002) (w 0x3c000893f14ce 0x13945cf88e6803b 0x1fd44f187fd132a 0x1fdc51389f70082))) (q (q (w 0x11e47c85370cea 0x1614028c02f0661 0x23a411b86890672 0xab402386d509d6) (w 0x27dc29b800f0f36 0x1fdc5138a510fea 0x23e400e80010cea 0x14cc16b83fc80b3)) (q (w 0x13ac285847b097e 0xe7c04e847e80c7 0x23441f981cf05ee 0x323a033c8e70cd6) (w 0x1dec63d81e90366 0x5fc08980670e52 0x4c403188e702c2 0x13ac54d8689025a)))) (q (q (q (w 0x1bc02c866b008e 0x120447c8c0913c2 0x26543cc863f0056 0x1fd44b989e30ffa) (w 0x452887ff0f66 0x1fdc51389f70082 0x3c00e85370cea 0x94c1cc8182808f)) (q (w 0x1660d781a513ae 0x1fa033c4dd092d 0x70a038c36518e6 0x208403dc4450bb2) (w 0x2d94038807d805e 0x2d92038c2ad0056 0x2fbc695836500fa 0x1c40f480d7142e))) (q (q (w 0x1cbc3cd82ad00ce 0x14445cf80f90f0a 0x27840378ba709ca 0x1fd44f187fd132a) (w 0x27dc02080ab1812 0x1fdc5138a510a6e 0x1c601586750002 0x19ac0b280590641)) (q (w 0x13741fe84be80b3 0x337450b407d88f6 0x16403e8c7b03aa 0x1e04110815b00e2) (w 0x1e143a187910d46 0x14445cf87090e5e 0x3ec02b811101ea 0x1bc5d384e501f2)))))) (q (q (q (q (q (w 0xac2408c0913c2 0x1ff44ca87991456 0x452887f513c6 0x14dc51389f70082) (w 0x16633a87f70156 0x1c62e884e91605 0x158203fc2af1215 0x18fc034861319ba)) (q (w 0x1a62c487850a6e 0xbc03d83930285 0x74404e822d0326 0x1a41bf82f3104e) (w 0x25cc3fe89951216 0x1fdc3cd891b0fea 0x2a22034c5370cea 0x2ac2408069191a))) (q (q (w 0x1f6c3b980f90efa 0x1045d3807101f6 0x1fdc3cd8a2713ee 0x452034c5370cea) (w 0x242c040cba103a6 0x1fd44b9807f00d2 0x19d43fb8a2714a2 0x3c00e804700b2)) (q (w 0x1b9a007c0010056 0x29845d384e513b2 0x289c528897313ee 0x278c3fe89950fee) (w 0x7c06386750fea 0x1141b980cc803b 0x1a8470c887503d2 0x1444089821b0ac6)))) (q (q (q (w 0x1dd400e8d051452 0x2784037802b0902 0x1fd44f180c70a6e 0x3c33a87fd132a) (w 0x2a2a022c01f0002 0x1141888323055e 0x65428881270f0e 0x746828a290d42)) (q (w 0x14dc4f087f70eea 0x278c3fe899500de 0x31c00086750fea 0x240200ec01f001e) (w 0x4c1348c2113b2 0x21d426b82ff126e 0x2e9c4ae8d8f10a6 0x24e403880ab14c2))) (q (q (w 0x278c4b9801d127a 0x1fdc3fa89f70dde 0x3c06387750cea 0x194007c01f0002) (w 0x1c1c13e8220803b 0x6a40e88ad705e6 0x124482866b045a 0x363c07c80fb0e86)) (q (w 0x25cc3fe899500e2 0x289c02080ab0fea 0x1fdc4fb8a5f0a6e 0x162404580110cea) (w 0x2944007801100f2 0x7433a87f7144e 0x6a417440458002 0x3e407d822d0e86))))) (q (q (q (q (w 0x1922023c2af0a6e 0x12663980830e8e 0x11f402384690b92 0x2424157813f0f36) (w 0x358429b80110b12 0x158a023c01f144e 0x292c1368c730062 0x265459485371c52)) (q (w 0xc600f894b14a2 0x6843be81a905e9 0x289c6b0876501f2 0xac42a085370f36) (w 0x12202cc6750fee 0x16423485c904da 0x11c158879b08fa 0x4424080310b12))) (q (q (w 0x1ff44ca8b290a6e 0x289c4a58d6114a2 0xc600f86750fee 0x4ac2998bc1010d) (w 0x11e26f8053025e 0x4c40438b2f0a65 0x85c0238997025a 0x11f411681970f1a)) (q (w 0xc3cd85410352 0x162448482af027e 0x26543cc8a2b0a6e 0x35843ff87b30ffa) (w 0x14c33a87f7144e 0xe00f801109be 0x25141368273158d 0x1e6429b8e291c26)))) (q (q (q (w 0x29443fe8b290dde 0x1fdc513894b1ac2 0xc2023c01f0cea 0x289c4a58a510006) (w 0x4402386750fee 0x22c015801f0902 0x740228001001e 0x257403289388007)) (q (w 0x44001893d09ba 0x600f8001001e 0x17c1ab843d0035 0x224198822b1d1e) (w 0xe03d802f1b16 0xac427580b90429 0x174c280400f867e 0x6c45a680828037))) (q (q (w 0x7bc217880d0166 0x97c007801b0d0e 0x82c0e682b5067e 0x4ac5e7400f803e) (w 0x201c10a8a450ec6 0x174c00d8ba709d6 0xc8200ec33f0562 0x1c8c3b18ccd0256)) (q (w 0x10bc40688071402 0x3c00e868703de 0x1ac0bf87090e86 0x2784037837702ae) (w 0x2ac19f87c3102e 0x82c12f82b50562 0x3e00f8537039a 0xb4c168824519c9))))))) (q (q (q (q (q (q (w 0x1e645158a2702ba 0xee44ee822c803b 0x289c00e85410f36 0x5fa00ec77d0a6e) (w 0x1bc35181731446 0x1ec43e1881713c2 0x3e42858537003a 0x1a2400d81110e2e)) (q (w 0xa9431f825f174e 0x17442e984dd0622 0x125a00ec01f0416 0x5fc5cf815b00fa) (w 0x137402b801b0f22 0x1a8c3bb85d10ba6 0x88a017c50b13c6 0x5d42594031973e))) (q (q (w 0x82c26e82990a66 0x5543d0801f0a16 0x1bc01780318062 0x2b6c4f187b313c2) (w 0x7440688071022 0x18fc105825f0ba2 0xa9418885890a6e 0x2e7c033401d803e)) (q (w 0x3e407b822d02fe 0xbe00f820b04be 0x21c23e815b004d 0x97c20c83b31006) (w 0x82c3e288070eee 0xc40174045803e 0x155c2aa81a9008a 0x183c3518b4d00b6)))) (q (q (q (w 0x205c40688070c1a 0x368c3e282e70f62 0xc44001850b003a 0x82c2408589001e) (w 0xa9429b863f039a 0x6a42214003803e 0x278455a806f06ee 0x2d643e18817085e)) (q (w 0xac4055833f019e 0x301c2d6400f8a6e 0x763c086df102e 0x26ac13c89930f9d) (w 0x118c0bf83f11656 0x74283850f0a22 0x135c07d80f70e86 0x14dc2f08a9b174e))) (q (q (w 0x1a7a00ec2e71636 0x26ac523806f0182 0x1f444f1897b0aae 0x203c4038b4d15b6) (w 0x2c6c007801d101a 0xc05d82390016 0x82c12f855f0a6e 0xe00f82a5039a)) (q (w 0x254a007c01f1231 0x7c493401d803e 0xc600f88cc805f 0x2422022c01f0415) (w 0x7c1d14047803e 0x14e00f82d48093 0x293a02cc01f0b95 0x7c063405f803e))))) (q (q (q (q (w 0x1a600f832680cf 0xea2037c01f01e1 0x7c43a4079803e 0x7e00f848680f7) (w 0xac00188930339 0x135c010407f8002 0x4022802b1536 0x185c30480268043)) (q (w 0x5c28582e708fa 0xabc0b087e70732 0x220c14581a90446 0x1d6c4f18cf719ea) (w 0x844068807169a 0xc9400081cd008a 0x67403f80bb0472 0x4152802b0006))) (q (q (w 0xddc1ba80548007 0x11437285c70446 0x1d6440b8b4d054a 0x295c0558831101a) (w 0x4a00bc0450432 0x4e34287c509ae 0x2afc5a682a71105 0x2c6c2e38819102e)) (q (w 0xd6411c8325000e 0x14c0228219054a 0xeac1ab8e90800f 0x151c3e280130462) (w 0x7842f780248027 0x2ca44f18223173e 0x203440788070eb6 0x5c15a825f0026)))) (q (q (q (w 0x6bc2178347068a 0xa9410c85c70516 0x2e7c0f04013808a 0x2afc51387df0446) (w 0x8e41928093137e 0x10bc1a283470026 0x97c003828b035e 0x171c02982a5039a)) (q (w 0x402280030432 0x357a003c0650007 0x4e0228223055e 0x3e4283811d188d) (w 0x8b43598223004e 0x312c2f7847d08f6 0x4c1a382d10302 0x20443d9875b04be))) (q (q (w 0x11041d881a900b6 0x28346958aeb15b6 0x203c594853704da 0x171c6c7880d169a) (w 0x4e008804509ba 0x20343ad80250445 0x11410c80111b1e 0x864009819d0c4e)) (q (w 0xac0e68003000e 0x1d403740178002 0xac009819d002e 0x1c10c80030022) (w 0x600c8001039a 0x27dc36a837709c9 0x138c31886848007 0x4e1a786cc800f)))))) (q (q (q (q (q (w 0xa00bc2cd0001 0x343c49b89470082 0x6600089f7144e 0x5ac1ab813d0271) (w 0xaa433888731996 0xb7a010c0010152 0x84285802580c6 0xce4098812d1756)) (q (w 0x13ac58082371536 0x27845cf831d0252 0x26544f187b30082 0x287451389f70f32) (w 0x1fdc3fe87f50ffe 0x18fc29b867500e2 0x244441988fb1236 0x25a2013c01700f6))) (q (q (w 0x143c15b800d0c22 0x3ec01b89010fb6 0x10942e386d50006 0x1ff44ca8b010d0e) (w 0x2b4c3fa897313c6 0xae33a87f713ee 0x278c3fe89950005 0x1fdc4fb8ad30fea)) (q (w 0x3461040558cea 0x240403883770a1e 0x19c41568055006e 0xac19c83430152) (w 0x278c3fb89f715a6 0x162433a87f512e6 0x1fdc5138a510002 0x28418f402b8cea)))) (q (q (q (w 0xe6c010871b0672 0x6cc4dd85590b6a 0x3d463d872b0e86 0x1f9c08880f901f6) (w 0xadc03886d50082 0x24fc48580670a6e 0x7a424085890056 0x29443b289f70fea)) (q (w 0x5c33a87f7144e 0x1f9c002871a8043 0xab41cd82e301ea 0x642aa85571912) (w 0xd0c4f18a270902 0x5c4fb86870682 0x27dc1b28b5b046e 0x26540108a2714a2))) (q (q (w 0x19d43fb87fd0fea 0x111450f400583d2 0xa428580368033 0x8b43ed81468043) (w 0x2043cd80f901f6 0xadc31f80711a16 0x24fc48580670a6e 0x36341a083430042)) (q (w 0x278c3fe899513ee 0x289c52887f512e6 0x14010c6750fee 0x12c404d4005804e) (w 0x278c4b986a106ee 0x12433a87f70fea 0x3e007801d008e 0xce46658c41117d))))) (q (q (q (q (w 0x13ac5d58b01009e 0x376418e85ef0252 0x73c5fa8b9f13ce 0x23ec48d88d519b6) (w 0x1ff44ca807b1222 0x289c52887f513c6 0x7600086750fee 0xe4fb8ad30005)) (q (w 0xadc006850f00c1 0xdc03886d506ee 0x27dc56980031202 0x25cc4f187fd132a) (w 0x1fdc5138a510fea 0x113c14d40038cea 0x2fd4570898f01ee 0x14dc15b80710daa))) (q (q (w 0x24fc48588e510ee 0x26544fb801d0006 0x29443fa89730ffa 0xe33a87f7144e) (w 0xc74098812d0049 0x2e7c4ed84dd0a16 0x2adc6048c0b17ea 0x23ec48d88d50c7e)) (q (w 0xc010807b1222 0x26544f187b314a2 0x287451389f70f32 0x1fdc3fe87f50ffe) (w 0x5c00780050cea 0x294402a8ec88007 0x26cc33a87f7144e 0x1600182770006)))) (q (q (q (w 0xc00284ad005d 0x1612580008007 0x3621d822f0939 0x2007c03b0001) (w 0x2a4338401d802a 0x8dc19c80010072 0x27dc00884dd13b6 0x43c00186750fee)) (q (w 0xe00e8079003a 0x3ac125898d0449 0x1fdc4fb80010072 0x400180150cea) (w 0xe0008015021e 0xd5c2bb81991359 0x21cc26183c910be 0x8600086150a8e))) (q (q (w 0x1e2012c3610001 0xe0008003002a 0x2c22013c0390001 0x135c08383390a16) (w 0x197c24a849b0bde 0x11c41e0813b071a 0x104c01380770032 0x415480150b06)) (q (w 0xa6000808f0006 0xc01480151791 0xc1448040158002 0x7403c4029918a) (w 0x80a00ac0150057 0xc2017c00103ba 0x32018c047060a 0x197c2f782e7088a)))))))) (q (q (w 0x3600084710782 0x7ec0ff873d05d5 0x19442b683e902da 0x29e41e583cf077a) (w 0xd7c03b81ed130a 0xf420b8365001a 0x401782a90aee 0xbe2588058801b)) (w 0x1da00ac00f002a 0x9c18d8a750a32 0x5404780010afa 0x158002))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,180),(1,12483239992),(2,14765695138),(3,37782916783065481429532698),(4,37783101291038615171162116),(5,1053968765165699183),(6,72846303986912448142631037),(7,1384601),(8,2089050),(9,129205167079597),(10,139650460360825),(11,53),(12,14295867482),(13,1769983380348436484),(14,1253497),(15,121509726355547),(16,132506923622490),(18,11275575449),(19,1745075),(20,1035911485299933241),(21,1015929),(22,132506655031416),(23,1144046262183723129),(24,83571206201401),(25,1787965339641208836),(26,9371981919621382651986),(31,102816485286051),(33,8855477604005650538664),(34,1015928),(37,8781713157805590405301),(38,69825901027375),(40,8892389092807079772250),(41,139654084739192),(43,1842014031989407748),(47,995407679983075497),(48,23576857594774246886965252),(50,2089201),(52,208915263217724),(53,222656339492894),(54,4612172461069321281586),(57,34897388199037962686445561363029571942702590951428),(58,17114652841),(59,959378882964111529),(62,57495804322383866378292173406414143514),(66,12483231795),(73,1080992561953177711),(81,127242468005662085500534803),(84,1058470721297547445),(93,15704457325),(100,72544183289048720355565652),(101,959373385405841557),(116,229261395722338),(117,15503483032),(122,1747438439814627332),(124,1783467236833591300),(125,1823999633479925764),(131,7859186777094219964565),(135,1736856),(147,224855362748446),(162,1040456320640417940),(165,71032767570948473843105882),(170,213860246470686),(193,1751936541212688388),(205,1823994135250616324),(206,15436021862),(222,13356212885382383886439),(223,94569275629730),(228,10201530392),(241,14228062292),(262,1896136403697107047),(267,215510655131694),(268,16107110512),(273,983094),(278,1787979085415464964),(281,562164749229097570219685738814962668101636),(283,208922913775708),(284,15704457322),(287,8670929084730360348836),(288,37783101322572608655572996),(299,918833841128571028),(303,983045),(304,1080992561818959981),(310,1914091971288031279),(317,99516339658888),(319,255041340828965974745089818628),(320,32946032764349315459284996),(325,11275272232),(326,213861655527428),(332,115457101750639501997621278),(338,17046683768),(341,22971841336692315527544836),(346,12483231802),(351,7859195780444580020386),(354,563012082741239844),(355,4612194985665333264454),(368,846779546430800023),(371,572025879535648859),(395,948299853193923863182257569851),(402,15704457315),(431,13691756725),(434,15704498285),(443,210015244214303),(444,124828527693253172456546389),(476,1459212463857246274),(489,8437762202817418392333456498638852),(496,1472723262739357762),(515,129208119943349),(516,1080947481573720121),(520,16175128802),(531,93695551328666362029875225),(544,13578415989046484197455),(546,121510330736730),(556,9408897950511454011578),(582,11476992165),(604,1040448624059105429),(610,229263878889564),(624,990909029768667298),(674,12550840468),(737,1711436583582261277),(752,25502392397),(811,1622111),(874,208915598368797),(878,4612194985665668808784),(895,4686036005155968368732),(897,12550840484),(913,231453774987314),(928,213860246675522),(935,129205234262179),(941,3449143),(955,3383643),(957,3219781),(964,3187019),(972,3416411),(990,3481957),(1000,3481963),(1006,68726054101069),(1011,227055728476210),(1025,4612172458870298001482),(1033,38387564232380472663433271),(1046,15348263060567642005554),(1077,15772180658),(1085,1720444882952609847),(1095,14130701413051953242153),(1119,102264782921786),(1194,117111143178393),(1205,12550840474),(1218,1040456322788065461),(1222,15772475570),(1239,1630365194897940522),(1240,1058463023441027221),(1249,1892502),(1258,124258371535043),(1265,3383679),(1267,210015244574799),(1275,3416445),(1299,3416421),(1308,196819494158374),(1311,12765570287955625025562),(1320,23892639749),(1329,4686036005156035461182),(1341,140203706343593),(1355,563012082405703748),(1362,38387453335714659312222246),(1366,15772115107),(1368,208915598770261),(1372,11437260581316170539030),(1385,208915598368813),(1389,3449191),(1392,13208364209366475661353),(1408,563016480049299512),(1409,563016481123303480),(1428,3481969),(1445,572019282264277054),(1446,3449189),(1453,15705358435),(1487,210015244181535),(1493,132507057873052),(1508,92369178271801),(1515,11437260581316170539046),(1524,4685914399168258334775),(1527,179225630400581),(1530,1603350193733214249),(1541,13208440772759499759657),(1560,14093884491596361588791),(1615,1711436583985127484),(1617,208922041360492),(1630,117110539198617),(1632,1062978718233223331),(1644,1630365194897940554),(1651,120960574726297),(1658,195721459228708),(1662,14295670937),(1691,179226771349575),(1735,208915598811227),(1745,229256563884123),(1748,896325414856021191379609542754),(1760,17114652846),(1764,140203505017054),(1787,959370086870974617),(1820,1711499815500619836),(1871,13577366650333441122352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475392 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2f2401bccfd0001 0x43a00ac0150006 0x5600a8039803a 0x8041c3403b80ca) (w 0x95c6fb817d04f6 0x339c4aa843506be 0x1f201ec00101a2 0x1e240aa82170216)) (q (w 0xf4c3bc877b0be2 0x1f9c23e847b0772 0x110402f82b7082a 0x9b43bb8027117a) (w 0x12c456d820d1652 0x203c40389f70046 0x363c1628a97101a 0x120400a801109ba))) (q (q (w 0xc42e38537117e 0xa420480010006 0x1d4001803b007a 0x56007810f002a) (w 0xc00a801d1791 0xd3416080508007 0xd3400040158002 0xa616080008047)) (q (w 0xc3a018c2e50001 0x344000403b802e 0x1060698000807b 0x2023c0170501) (w 0x339c000404992aa 0x14665e8000809f 0x202ac0170555 0x1dc0004059828a)))) (q (q (q (w 0x17e4c2800080b7 0x2031c0cb0001 0x1c0c000406792d6 0x1c615f800080df) (w 0x201fc03f0001 0x15140004075880e 0x1e64d8800080ef 0x203dc4e10001)) (q (w 0x2a4000407d820e 0x12e025800080ff 0x2040c23f0001 0x12e400040438086) (w 0x5e00b80728107 0x52a000c2e10001 0xa433840738a9e 0xefc20189d4810f))) (q (q (w 0x16c03b807f00fa 0xc03ec0290046 0x328a045c3650113 0x155c3de807b101e) (w 0x1bc0d1808916b6 0xc014803f00b6 0x3a424a406f8116 0x2c0c33a84d70fee)) (q (w 0x22e222807a8113 0x12037c06f0071 0x1c2046c003155a 0x17421584351982) (w 0x11a02ec003003e 0x16d402e85d10252 0x23426b8b031602 0x1fdc5138a510622))))) (q (q (q (q (w 0x1bc00e8bc90cea 0x11e01c8003002a 0xbe023801d005d 0x21c040848d00e5) (w 0x222023c0290046 0xd94037801d1792 0xbe01c802f16b6 0x6fc040405d80ca)) (q (w 0xa4011874f0026 0x14d404440138006 0x1c600180290ce2 0x4e01c806f0025) (w 0x2c0c27180710191 0x441b2801d1792 0x1bc009802f00ba 0xc014898d0027))) (q (q (w 0xfc045805a805f 0x10ac03d40398052 0x18c1df83d5075e 0xfc02d805f0062) (w 0x4c00180290046 0x135c04184988063 0xc0148bc91606 0xbc1b28013003a)) (q (w 0xac00e810f0062 0x97a009c0450007 0x6402d401d8006 0xddc0304019804e) (w 0x20645fa85e10daa 0x1d6c3068a2713ee 0xc042138aa50eb2 0x7402681cf06e6)))) (q (q (q (w 0xdc0e4402b8026 0x67400c828b0056 0x21411182b5054a 0x2b4c07a40198006) (w 0xbe009801d0b86 0x1c8c13f8d371471 0x1e1c017880d15b6 0x279c3518155024e)) (q (w 0x1f74026837306ee 0xc6009801d0a6e 0xbe00985e1005d 0x1d02007c00f021d) (w 0x159423b802f0c1a 0x2b6c39189f715c2 0x73c0188819102e 0x640f1800f0516))) (q (q (w 0xa9415a8223010a 0x3e001819d0a6e 0x13ac00b40198072 0x2ec005823700d2) (w 0x1f3c0ce85370472 0x74009880d0bc2 0x302c56d88190006 0x6414580470472)) (q (w 0x3c152819d0446 0x6f419740178006 0x2c11b880f0fa2 0xa40ce82390176) (w 0x8c00a80030026 0x3c00b81e309ce 0x3e0018013054a 0xa9411c800b0dfd)))))) (q (q (q (q (q (w 0xea005c0030026 0x7445eb82f901de 0x6c07a87610306 0x368c2f086d515a6) (w 0x206440b875b13ee 0xdcc43d847d08f6 0x7a41118085006a 0x3c152850b033a)) (q (w 0x4c00e8003056a 0x9421a801e802b 0xac0e48049009e 0x541458223010a) (w 0xad4152800f033a 0x11d401a40158006 0xa94285801503c6 0x12a00ac003001e))) (q (q (w 0x1da00bc02300fe 0x1a7a00ccbab0082 0x6400b401b911e 0x1f4145801b0bde) (w 0xc28585370446 0x205c5cf8298802f 0x28fc3cc8223009a 0x154098812d0a66)) (q (w 0x2ac42f08c9f0ba6 0x78c1bc88070f5e 0xc440148023002e 0x1374285800b002a) (w 0x3c152819d0c7e 0x2e009801d0006 0x2ac440787d11b51 0xc009802903c6)))) (q (q (q (w 0x2e032800a801f 0x2c15280510019 0x104200ac0030026 0x5401e800b00b2) (w 0x34152401580ca 0x3600180130016 0x1441684d70989 0xc009822301d6)) (q (w 0xdcc042800b0042 0xa2c1118301056a 0x1600180150392 0x3e4116828d17d1) (w 0x1b540e380dd01ea 0xbcc55c85e115a6 0x206440b875b13ee 0xc041b9850b10f6))) (q (q (w 0x2140028013003a 0xa9400a81c90446 0xc006828b056a 0x600089c2800b) (w 0x2c00a80050046 0xc005802d00ca 0x140018218800b 0x1400180528017)) (q (w 0x126c4358078801b 0x2a5c0f183b1004e 0x88c00884dd0012 0x4c00580030a6e) (w 0xc0ce800d003a 0x2fbc1ca83e0802b 0xb1c54b846708d2 0x2c26e80090dba))))) (q (q (q (q (w 0x44111801d0026 0x17c429f8261001a 0xc0ce80150472 0x2600280130016) (w 0x3600585c70025 0x242a380270ce1 0x88c32b887a802b 0xf44558880713c6)) (q (w 0x2400181e30b8e 0xad4152800b0026 0x2403a8003002a 0x200c2838dc8802f) (w 0x11d41e8845907e2 0x171c008801503c6 0x4c0048003002e 0x5600480750016))) (q (q (w 0x5e00a80030471 0x1e441fd843f1025 0x38e4569834300ae 0x2d2c4fb83a10836) (w 0xdcc40b831714c6 0x88c15280931862 0xc00b8005064a 0x4c00e800d0016)) (q (w 0x1440004019802a 0xc00c82b50046 0x24c192800f0012 0x6415a8023054a) (w 0x14001800d002e 0xa9404982e7002a 0xc0028013001a 0x3e0088001802a)))) (q (q (q (w 0x240028a7b0085 0x137454b40058002 0x3c19280050762 0x54001800b0026) (w 0x212008c5ef000b 0x141c00340198006 0x11d403381030d66 0x4007800d0026)) (q (w 0xc9403685ef0032 0xc006801103c6 0x1e0078013002a 0x246e086330009) (w 0x143412040018002 0x4c00e800b001e 0x11d415a8233002e 0x8dc0038325100e))) (q (q (w 0xc00081e309c6 0x3c0068017003a 0x28a002c0150026 0x66c06f8105016a) (w 0x1cfc019806b01f6 0xc4410e82230e86 0x91c002818507ee 0x3a7c4d78cd904d6)) (q (w 0x2d3459487d119ea 0x2034407841f076a 0x138c11b86dd152e 0xc9400081e308ea) (w 0xc00e800f000e 0x4c0058017002a 0x1a 0x0))))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h48 h50 h52 h58 h59 h61 h64 h91 h92 h95 h96 h100 h105 h107 h112 h114 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475392 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3864,(R u1 Z9 1),(R u1 Z9 1)⟩,Z989,Z1883,Z2815⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3975,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1142 71),Z2117,Z3158⟩,⟨⟨(R (R Z579 u92 92) u108 108),(R Z4071 u91 91),(R (R Z579 u92 92) u108 108),(R (R Z579 u92 92) u108 108)⟩,Z1383,(R Z2378 u112 112),Z3388⟩,⟨Z792,(R u96 Z1628 96),Z2691,Z3642⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3897,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1028 u5 5),(R u6 Z1923 6),Z2839⟩,⟨⟨(R u1 Z386 1),Z3998,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u96 Z1198 96),(R u107 Z2214 107),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z625,Z4118,Z625,Z625⟩,(R Z1452 u61 61),(R u107 Z2425 107),Z3477⟩,⟨Z840,(R u1 Z1658 1),Z2738,Z3725⟩⟩,⟨⟨⟨Z141,Z3929,Z141,Z141⟩,(R u6 Z1063 6),(R u7 Z1965 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z448,Z4021,Z448,Z448⟩,(R u121 Z1249 121),(R Z2301 u61 61),Z3301⟩,⟨⟨(R u70 Z668 70),Z4158,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1490,(R u57 Z2502 57),Z3522⟩,⟨(R Z895 u114 114),(R u100 Z1730 100),(R u50 Z2760 50),Z3784⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3947,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1100 70),(R u71 Z2003 71),Z2909⟩,⟨⟨(R Z496 u43 43),Z4045,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1312,Z2334,Z3335⟩,⟨(R u7 Z704 7),(R u96 Z1519 96),(R (R Z2615 u52 52) u59 59),Z3582⟩,⟨Z937,(R u100 Z1837 100),Z2793,Z3828⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3874,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z999 u92 92),Z1890,Z2820⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3979,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1155 71),Z2124,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z590,(R Z4075 u91 91),Z590,Z590⟩,Z1390,(R u48 Z2384 48),Z3415⟩,⟨(R u1 Z804 1),(R u96 (R (R Z1635 u92 92) u95 95) 96),Z2700,Z3661⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3906,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1037,(R u70 Z1938 70),Z2844⟩,⟨⟨(R u65 Z405 65),Z4007,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u96 Z1207 96),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3245⟩,⟨⟨Z633,Z4122,Z633,Z633⟩,Z1460,(R u48 Z2437 48),Z3489⟩,⟨(R u50 Z854 50),(R u65 Z1676 65),(R Z2747 u125 125),Z3737⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3933,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1071 6),(R u7 Z1973 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z454,Z4028,Z454,Z454⟩,(R u121 Z1261 121),Z2311,(R Z3311 u112 112)⟩,⟨⟨(R u70 Z676 70),Z4162,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1502 u32 32),(R u121 Z2528 121),Z3547⟩,⟨Z902,(R u107 (R u100 Z1774 100) 107),(R u50 Z2765 50),Z3792⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3957,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1110,(R u48 Z2025 48),(R u57 Z2927 57)⟩,⟨⟨(R u107 Z513 107),Z4049,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1320 u122 122),(R u48 Z2343 48),Z3352⟩,⟨(R u71 Z721 71),Z1525,(R Z2641 u123 123),Z3598⟩,⟨Z951,(R u100 Z1848 100),(R Z2802 u114 114),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1003 u92 92),(R Z1901 u69 69),Z2829⟩,⟨⟨Z368,Z3983,Z368,Z368⟩,Z1176,(R Z2142 u58 58),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z602 u5 5),Z4084,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1428,(R u48 Z2392 48),Z3441⟩,⟨(R u65 Z821 65),(R u96 (R Z1639 u92 92) 96),(R Z2722 u61 61),Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3910 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1045,(R u70 Z1946 70),Z2849⟩,⟨⟨Z421,Z4011,Z421,Z421⟩,(R u57 Z1223 57),(R u48 (R u44 Z2242 44) 48),(R (R Z3262 u95 95) u123 123)⟩,⟨⟨(R u6 Z647 6),Z4137,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1477 u95 95) u125 125),(R u48 (R u44 Z2446 44) 48),Z3505⟩,⟨(R u50 Z863 50),Z1693,(R Z2751 u125 125),Z3759⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3937,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1077 6),(R u7 Z1978 7),Z2893⟩,⟨⟨Z463,Z4032,Z463,Z463⟩,Z1274,(R Z2326 u125 125),Z3320⟩,⟨⟨Z686,Z4166,Z686,Z686⟩,(R u96 Z1510 96),(R Z2537 u114 114),Z3566⟩,⟨Z913,(R u107 (R u100 Z1780 100) 107),(R u50 Z2770 50),Z3806⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3967,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1120 7),(R u100 Z2049 100),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u44 Z543 44),Z4058,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1333,Z2361,Z3375⟩,⟨(R Z735 u95 95),Z1546,(R Z2646 u123 123),Z3610⟩,⟨(R Z973 u52 52),Z1852,Z2807,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1019,(R u6 Z1912 6),Z2835⟩,⟨⟨(R u1 Z377 1),Z3987,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1190,(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z616,Z4088,Z616,Z616⟩,Z1439,(R u107 Z2420 107),Z3451⟩,⟨(R u65 Z830 65),(R u1 Z1649 1),Z2727,Z3697⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3921,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1055 u69 69),(R u70 Z1951 70),Z2855⟩,⟨⟨Z433,Z4015,Z433,Z433⟩,(R u57 Z1231 57),Z2283,(R u96 Z3294 96)⟩,⟨⟨Z656,Z4154,Z656,Z656⟩,Z1481,(R u57 (R u50 Z2493 50) 57),Z3515⟩,⟨Z876,(R Z1715 u36 36),Z2755,Z3776⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3943,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1093 70),(R u71 Z1997 71),Z2903⟩,⟨⟨Z472,Z4039,Z472,Z472⟩,(R Z1292 u58 58),(R u48 Z2330 48),Z3327⟩,⟨(R u7 Z697 7),Z1514,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3574⟩,⟨Z924,(R u100 Z1828 100),Z2782,Z3823⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3971,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1127 7),(R u57 Z2074 57),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z564,Z4062,Z564,Z564⟩,(R Z1348 u59 59),Z2372,Z3382⟩,⟨(R u96 Z768 96),Z1552,(R u100 Z2681 100),Z3632⟩,⟨(R Z977 u52 52),Z1869,Z2811,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3866,(R u1 Z11 1),(R u1 Z11 1)⟩,Z990,Z1884,Z2817⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3976,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1146 71),(R u44 Z2119 44),Z3178⟩,⟨⟨Z580,(R Z4072 u91 91),Z580,Z580⟩,Z1384,(R Z2379 u112 112),Z3390⟩,⟨(R u1 Z795 1),(R u96 Z1629 96),(R u100 Z2692 100),Z3644⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3901,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1032,(R u6 Z1924 6),Z2840⟩,⟨⟨Z391,Z4003,Z391,Z391⟩,(R u96 Z1200 96),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z627 u69 69),Z4119,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1453 u61 61),(R u107 Z2427 107),Z3479⟩,⟨Z845,(R u1 Z1659 1),Z2739,Z3729⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3930,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u6 Z1065 6),(R u7 Z1967 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z450,Z4023,Z450,Z450⟩,(R u121 Z1251 121),(R Z2302 u61 61),(R u96 Z3303 96)⟩,⟨⟨(R u70 Z670 70),Z4159,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1491,(R u57 Z2503 57),Z3524⟩,⟨(R Z896 u114 114),(R Z1744 u114 114),Z2761,Z3786⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3948,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1102 70),(R u71 Z2004 71),Z2910⟩,⟨⟨Z501,Z4046,Z501,Z501⟩,(R (R Z1317 u92 92) u122 122),Z2335,Z3339⟩,⟨(R u7 Z706 7),(R u96 Z1520 96),(R (R Z2616 u52 52) u59 59),Z3589⟩,⟨(R Z945 u91 91),(R u100 Z1841 100),Z2794,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1000,Z1892,Z2821⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3980,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1158 u95 95),Z2126,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z596,(R Z4076 u91 91),Z596,Z596⟩,Z1391,(R u48 Z2385 48),Z3417⟩,⟨(R u1 Z806 1),(R u96 (R (R Z1636 u92 92) u95 95) 96),Z2707,Z3663⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3907,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1039,(R u70 Z1940 70),Z2845⟩,⟨⟨(R u65 Z408 65),Z4008,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1212,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u6 Z638 6),Z4134,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1462,(R u48 (R u44 Z2440 44) 48),Z3491⟩,⟨Z856,(R u65 Z1679 65),(R Z2748 u125 125),Z3739⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3934,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1073 6),(R u7 Z1974 7),Z2887⟩,⟨⟨Z457,Z4029,Z457,Z457⟩,(R Z1263 u91 91),Z2317,Z3317⟩,⟨⟨(R u70 Z677 70),Z4163,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1505 u32 32),(R u121 Z2529 121),Z3550⟩,⟨Z903,(R u100 Z1775 100),(R u50 Z2766 50),Z3801⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3958,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1113 7),(R Z2034 u36 36),(R u57 Z2928 57)⟩,⟨⟨(R Z521 u91 91),Z4052,(R Z521 u91 91),(R Z521 u91 91)⟩,(R (R Z1321 u92 92) u122 122),(R u48 Z2345 48),Z3353⟩,⟨(R u71 Z723 71),Z1526,(R Z2642 u123 123),Z3601⟩,⟨Z952,(R (R u100 Z1849 100) u108 108),Z2803,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1004,(R Z1902 u69 69),Z2830⟩,⟨⟨(R u1 Z370 1),Z3984,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1184 u32 32),Z2161,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z609,Z4085,Z609,Z609⟩,Z1430,Z2396,Z3443⟩,⟨(R u65 Z824 65),Z1640,(R Z2724 u61 61),Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3911,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1048,(R u70 Z1947 70),Z2850⟩,⟨⟨Z424,Z4012,Z424,Z424⟩,(R u57 Z1225 57),(R u44 (R (R Z2247 u36 36) u43 43) 44),(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨⟨(R u6 Z650 6),Z4138,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1478 u95 95) u125 125),(R (R u48 Z2459 48) u64 64),Z3509⟩,⟨Z866,(R u50 Z1699 50),(R Z2752 u125 125),Z3762⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3938,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1086 70),(R u71 Z1988 71),Z2896⟩,⟨⟨Z466,(R Z4033 u91 91),Z466,Z466⟩,Z1275,(R (R Z2327 u105 105) u125 125),Z3321⟩,⟨⟨(R u7 Z691 7),Z4167,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1511 96),(R u50 Z2548 50),Z3568⟩,⟨Z916,(R u107 Z1783 107),(R u50 Z2771 50),Z3817⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3968,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1122 7),(R Z2061 u112 112),Z3052⟩,⟨⟨Z554,Z4059,Z554,Z554⟩,(R Z1344 u59 59),Z2362,Z3376⟩,⟨Z739,Z1547,Z2678,Z3611⟩,⟨(R Z974 u52 52),Z1858,Z2808,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3884,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1022,(R u6 Z1914 6),Z2836⟩,⟨⟨(R u1 Z379 1),Z3993,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u96 Z1191 96),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3211⟩,⟨⟨Z618,Z4089,Z618,Z618⟩,Z1440,(R u107 Z2421 107),Z3456⟩,⟨(R u65 Z832 65),(R u1 Z1650 1),Z2729,Z3701⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3922,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1056 u69 69),Z1952,Z2856⟩,⟨⟨Z437,Z4016,Z437,Z437⟩,(R u57 Z1232 57),(R Z2297 u61 61),Z3295⟩,⟨⟨(R u70 Z661 70),Z4155,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1486,(R u57 (R u50 Z2496 50) 57),Z3517⟩,⟨Z882,(R u100 Z1720 100),Z2757,Z3778⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3944,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1095 70),(R u71 Z1999 71),Z2906⟩,⟨⟨Z474,Z4042,Z474,Z474⟩,(R Z1293 u58 58),(R u48 Z2331 48),Z3328⟩,⟨(R u7 Z700 7),Z1516,(R (R u50 Z2566 50) u58 58),Z3575⟩,⟨Z925,(R u100 Z1829 100),Z2783,Z3824⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3972,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1129 7),(R u57 Z2081 57),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R (R Z576 u92 92) u108 108),(R Z4063 u91 91),(R (R Z576 u92 92) u108 108),(R (R Z576 u92 92) u108 108)⟩,Z1377,Z2374,Z3384⟩,⟨(R u96 Z771 96),Z1553,Z2682,Z3633⟩,⟨Z980,(R Z1874 u5 5),Z2812,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,Z993,Z1886,Z2818⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3977,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1148 71),(R u44 Z2121 44),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z584,(R Z4073 u91 91),Z584,Z584⟩,Z1385,(R Z2381 u112 112),Z3405⟩,⟨(R u1 Z798 1),(R u96 Z1633 96),(R u100 Z2693 100),Z3645⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3904,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1034,(R u6 Z1925 6),Z2841⟩,⟨⟨(R u65 Z396 65),Z4004,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1202,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z628 u69 69),Z4120,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1454 u61 61),(R Z2432 u112 112),Z3483⟩,⟨Z847,(R u65 Z1670 65),Z2742,Z3733⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3931,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u6 Z1067 6),(R u7 Z1968 7),(R Z2883 u64 64)⟩,⟨⟨Z451,Z4026,Z451,Z451⟩,(R u121 Z1252 121),Z2304,(R u96 Z3305 96)⟩,⟨⟨(R u70 Z673 70),Z4160,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1499,(R u57 Z2505 57),Z3545⟩,⟨Z898,Z1746,Z2762,Z3787⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3949 u91 91),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1103 70),Z2011,Z2911⟩,⟨⟨(R u107 Z504 107),Z4047,(R u107 Z504 107),(R u107 Z504 107)⟩,(R (R Z1318 u92 92) u122 122),Z2339,Z3341⟩,⟨(R u71 Z714 71),(R u96 Z1522 96),(R (R Z2618 u52 52) u59 59),Z3591⟩,⟨(R Z948 u91 91),(R (R u100 Z1846 100) u108 108),(R Z2800 u114 114),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1001 u92 92),Z1895,Z2823⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3981,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1163,(R u44 Z2128 44),Z3198⟩,⟨⟨Z599,Z4079,Z599,Z599⟩,Z1395,(R u48 Z2386 48),Z3424⟩,⟨(R u1 Z811 1),(R u96 (R Z1637 u95 95) 96),Z2713,Z3665⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3908,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1041,(R u70 Z1941 70),Z2846⟩,⟨⟨(R u65 Z411 65),Z4009,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1216,(R u48 (R u44 Z2235 44) 48),(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨⟨(R u6 Z641 6),Z4135,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1471,(R u48 (R u44 Z2442 44) 48),Z3500⟩,⟨(R u50 Z858 50),(R u65 Z1682 65),Z2749,Z3756⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3935,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1074 6),(R u7 Z1976 7),Z2890⟩,⟨⟨Z459,Z4030,Z459,Z459⟩,Z1269,(R (R Z2323 u105 105) u125 125),Z3318⟩,⟨⟨(R u70 Z679 70),Z4164,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1508 96),(R u121 Z2531 121),Z3563⟩,⟨Z905,(R u107 (R u100 Z1777 100) 107),Z2767,Z3803⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3961,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1116 7),(R u100 Z2038 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z527,Z4054,Z527,Z527⟩,Z1327,Z2348,Z3372⟩,⟨(R u71 Z727 71),Z1532,(R Z2644 u123 123),Z3602⟩,⟨Z953,(R (R u100 Z1850 100) u108 108),(R Z2805 u114 114),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1009,Z1905,Z2833⟩,⟨⟨(R u1 Z373 1),(R Z3985 u91 91),(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1187 u32 32),(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z610,Z4086,Z610,Z610⟩,Z1431,Z2398,Z3445⟩,⟨(R u65 Z826 65),(R u1 Z1644 1),(R Z2725 u61 61),Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3917,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1051 u69 69),(R u70 Z1949 70),Z2853⟩,⟨⟨Z428,Z4013,Z428,Z428⟩,(R u57 Z1226 57),Z2276,Z3291⟩,⟨⟨(R u6 Z651 6),Z4139,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1479 u125 125),Z2488,Z3510⟩,⟨Z872,(R u50 Z1701 50),Z2753,Z3763⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3939,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1089 70),(R u71 Z1993 71),Z2898⟩,⟨⟨Z468,Z4034,Z468,Z468⟩,Z1280,(R (R Z2328 u105 105) u125 125),Z3323⟩,⟨(R u7 Z694 7),Z1512,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3570⟩,⟨Z919,(R u107 Z1786 107),Z2777,Z3818⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3969,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1124 7),(R u57 Z2070 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z555,Z4060,Z555,Z555⟩,(R Z1345 u59 59),Z2363,Z3378⟩,⟨(R u48 Z752 48),Z1549,(R u100 Z2679 100),Z3613⟩,⟨(R Z975 u52 52),Z1860,Z2809,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3885,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1025 u5 5),(R u6 Z1915 6),Z2837⟩,⟨⟨(R u1 Z383 1),Z3994,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1193,(R (R Z2168 u105 105) u122 122),Z3231⟩,⟨⟨Z619,Z4114,Z619,Z619⟩,(R Z1450 u61 61),Z2422,Z3470⟩,⟨(R u65 Z834 65),(R u1 Z1653 1),Z2730,Z3703⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3927,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1057,Z1958,Z2857⟩,⟨⟨Z440,(R Z4017 u91 91),Z440,Z440⟩,(R u57 Z1234 57),(R Z2299 u61 61),(R u96 Z3297 96)⟩,⟨⟨(R u70 Z664 70),Z4156,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1487,(R u57 (R u50 Z2497 50) 57),Z3519⟩,⟨Z892,(R u100 Z1721 100),(R u50 Z2758 50),Z3780⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3945,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1097 70),(R u71 Z2000 71),Z2907⟩,⟨⟨Z477,Z4043,Z477,Z477⟩,(R Z1294 u58 58),(R u48 Z2332 48),Z3331⟩,⟨(R u7 Z701 7),Z1517,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3577⟩,⟨Z928,(R u100 Z1831 100),Z2787,Z3826⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3973,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1130 7),(R u57 Z2083 57),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R (R Z577 u92 92) u108 108),(R Z4066 u91 91),(R (R Z577 u92 92) u108 108),(R (R Z577 u92 92) u108 108)⟩,Z1378,(R Z2376 u112 112),Z3385⟩,⟨(R u96 Z777 96),(R Z1555 u32 32),(R u100 Z2683 100),Z3635⟩,⟨Z981,(R Z1875 u5 5),Z2813,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3873,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z998 u92 92),Z1889,Z2819⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3978,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1152 71),Z2122,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z587,(R Z4074 u91 91),Z587,Z587⟩,Z1389,Z2382,Z3410⟩,⟨(R u1 Z800 1),(R u96 (R (R Z1634 u92 92) u95 95) 96),(R Z2695 u114 114),Z3651⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3905,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1035,(R u70 Z1935 70),Z2843⟩,⟨⟨(R u65 Z399 65),Z4005,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u96 Z1204 96),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z630 u69 69),Z4121,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1459,(R u48 (R u44 Z2436 44) 48),Z3486⟩,⟨(R u50 Z849 50),(R u65 Z1673 65),Z2745,Z3735⟩⟩,⟨⟨⟨Z188,Z3932,Z188,Z188⟩,(R u6 Z1069 6),(R u7 Z1971 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z453,Z4027,Z453,Z453⟩,(R u121 Z1260 121),Z2306,(R u96 Z3308 96)⟩,⟨⟨(R u70 Z674 70),Z4161,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1500,(R u121 Z2525 121),Z3546⟩,⟨Z900,(R (R Z1768 u36 36) u43 43),(R u50 Z2764 50),Z3789⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3950 u91 91),(R u7 Z295 7),(R u7 Z295 7)⟩,Z1105,(R u48 Z2019 48),(R u57 Z2926 57)⟩,⟨⟨(R u107 Z507 107),(R Z4048 u91 91),(R u107 Z507 107),(R u107 Z507 107)⟩,(R (R Z1319 u92 92) u122 122),(R u48 Z2341 48),Z3351⟩,⟨(R u71 Z717 71),(R u96 Z1523 96),(R (R Z2619 u52 52) u59 59),Z3593⟩,⟨(R Z950 u91 91),(R (R u100 Z1847 100) u108 108),(R Z2801 u114 114),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1002 u92 92),(R Z1900 u69 69),Z2824⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3982,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1170,(R u44 Z2132 44),Z3204⟩,⟨⟨(R Z601 u5 5),Z4081,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1401 u32 32),(R u48 Z2390 48),Z3425⟩,⟨Z814,(R u96 (R (R Z1638 u92 92) u95 95) 96),(R Z2721 u61 61),Z3668⟩⟩,⟨⟨⟨Z88,(R Z3909 u91 91),Z88,Z88⟩,Z1043,(R u70 Z1944 70),Z2847⟩,⟨⟨(R Z417 u105 105),Z4010,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u57 Z1220 57),(R u48 (R u44 Z2236 44) 48),(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨⟨(R u6 Z644 6),Z4136,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1476 u95 95) u125 125),(R u48 Z2444 48),Z3501⟩,⟨(R u50 Z860 50),(R Z1687 u105 105),(R Z2750 u125 125),Z3758⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3936,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1076 6),(R u7 Z1977 7),Z2892⟩,⟨⟨Z460,Z4031,Z460,Z460⟩,Z1271,(R (R Z2325 u105 105) u125 125),Z3319⟩,⟨⟨Z682,Z4165,Z682,Z682⟩,(R u96 Z1509 96),(R u121 Z2532 121),Z3564⟩,⟨Z907,(R u100 Z1778 100),Z2768,Z3805⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3962,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1118 7),(R u100 Z2043 100),(R u121 Z2943 121)⟩,⟨⟨(R u44 Z537 44),Z4057,(R u44 Z537 44),(R u44 Z537 44)⟩,Z1330,Z2360,Z3373⟩,⟨(R u71 Z730 71),Z1545,(R Z2645 u123 123),Z3608⟩,⟨Z962,(R (R u100 Z1851 100) u108 108),Z2806,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1013,(R u6 Z1909 6),Z2834⟩,⟨⟨(R u1 Z376 1),(R Z3986 u91 91),(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1189 u32 32),(R (R Z2165 u105 105) u108 108),(R Z3208 u125 125)⟩,⟨⟨Z612,Z4087,Z612,Z612⟩,Z1433,(R u107 Z2419 107),Z3446⟩,⟨(R u65 Z828 65),(R u1 Z1647 1),(R Z2726 u61 61),Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3918,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1053 u69 69),(R u70 Z1950 70),Z2854⟩,⟨⟨Z431,Z4014,Z431,Z431⟩,(R u57 Z1229 57),Z2278,Z3292⟩,⟨⟨(R u6 Z653 6),Z4153,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1480 u95 95) u125 125),(R u57 (R u50 Z2490 50) 57),Z3512⟩,⟨Z873,(R u50 Z1710 50),(R u50 Z2754 50),Z3775⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3941,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1091 70),(R u71 Z1994 71),Z2899⟩,⟨⟨Z469,Z4037,Z469,Z469⟩,(R Z1291 u58 58),Z2329,Z3325⟩,⟨(R u7 Z695 7),Z1513,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3572⟩,⟨Z921,(R u107 Z1789 107),Z2781,Z3820⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3970,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1126 7),(R u57 Z2072 57),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z558,Z4061,Z558,Z558⟩,(R Z1346 u59 59),Z2365,Z3380⟩,⟨(R Z760 u32 32),Z1550,Z2680,Z3620⟩,⟨(R Z976 u52 52),Z1866,Z2810,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3886,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1027 u5 5),(R u6 Z1918 6),Z2838⟩,⟨⟨(R u1 Z385 1),Z3997,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u96 Z1194 96),(R (R Z2169 u108 108) u122 122),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z622,Z4117,Z622,Z622⟩,(R Z1451 u61 61),Z2424,Z3472⟩,⟨(R u65 Z837 65),(R u1 Z1655 1),Z2736,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3928,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1060 6),(R u7 Z1962 7),Z2859⟩,⟨⟨Z443,Z4018,Z443,Z443⟩,(R u57 Z1235 57),(R Z2300 u61 61),(R u96 Z3299 96)⟩,⟨⟨(R u70 Z667 70),Z4157,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1488,(R u57 Z2499 57),Z3521⟩,⟨(R Z894 u114 114),Z1724,(R u50 Z2759 50),Z3783⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3946,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1099 70),(R u71 Z2002 71),Z2908⟩,⟨⟨Z486,Z4044,Z486,Z486⟩,Z1301,(R u48 Z2333 48),Z3333⟩,⟨(R u7 Z703 7),(R u96 Z1518 96),Z2594,Z3579⟩,⟨Z931,(R u100 Z1835 100),Z2788,Z3827⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3974,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1139 71),(R Z2086 u43 43),(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨(R (R Z578 u92 92) u108 108),(R Z4068 u91 91),(R (R Z578 u92 92) u108 108),(R (R Z578 u92 92) u108 108)⟩,Z1379,(R Z2377 u112 112),Z3386⟩,⟨(R Z787 u112 112),(R Z1558 u32 32),(R u100 Z2690 100),Z3641⟩,⟨Z984,Z1881,Z2814,Z3863⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
