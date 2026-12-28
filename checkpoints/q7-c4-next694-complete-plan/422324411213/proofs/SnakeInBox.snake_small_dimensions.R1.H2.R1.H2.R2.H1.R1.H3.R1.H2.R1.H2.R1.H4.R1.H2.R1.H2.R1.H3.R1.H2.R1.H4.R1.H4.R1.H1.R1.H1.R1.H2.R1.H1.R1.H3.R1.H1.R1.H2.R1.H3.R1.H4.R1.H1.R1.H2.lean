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
private def s2471879 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126458065109076) (lf 286725) (lf 286725)) (lf 7315234859) (lf 120960574849172) (lf 1157564759124410608)) (node (lf 139273) (lf 11363464596172608782356) (lf 140202699612319) (lf 3350935)) (node (lf 50031738707987) (lf 12685025441) (lf 1062978719843958954) (lf 3449251)) (node (lf 1351717) (lf 129207314768067) (lf 9372026984762097385646) (lf 17046683655))) (node (node (node (lf 172037) (lf 139653412798566) (lf 172037) (lf 172037)) (lf 3288719403) (lf 1794139) (lf 3178765)) (node (lf 12013707411) (lf 66524279119913) (lf 6913024035) (lf 3211601)) (node (lf 6241361947) (lf 13624713411) (lf 8389501005) (lf 3473791)) (node (lf 56627600613411) (lf 15906513101) (lf 9445818463007429755056) (lf 15704662122))) (node (node (lf 6198790635083801870468) (lf 1450033) (lf 6241869909) (lf 3244315)) (node (lf 117110136283283) (lf 103366643761306) (lf 1612345298024710182) (lf 3514795)) (node (lf 4228128799) (lf 1630403) (lf 69826572574827) (lf 15436128358)) (node (lf 31339370061863) (lf 14966989007) (lf 208915598770236) (lf 131951596797976))) (node (node (lf 253969) (lf 3557187619) (lf 139103053717709) (lf 3244331)) (node (lf 1237139) (lf 16980091067) (lf 136905372803241) (lf 3285391)) (node (lf 10805829785) (lf 127556637982856) (lf 132507192090799) (lf 11274616839)) (node (lf 58827831861283) (lf 1080978823360118928) (lf 1720444884026638398) (lf 119858847760436)))) (node (node (node (node (lf 9518817198302440767492) (lf 138552693194836) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234853) (lf 120960574849172) (lf 3219847)) (node (lf 1187977) (lf 103366241173668) (lf 778333) (lf 3227973)) (node (lf 120407194837147) (lf 17181409440) (lf 68727060930667) (lf 3219847)) (node (lf 29140078370853) (lf 5167996997) (lf 13577312605488510795824) (lf 11274616849))) (node (node (node (lf 1220741) (lf 139653681234026) (lf 1220741) (lf 1220741)) (lf 3154468903) (lf 12765570287955624935450) (lf 3293453)) (node (lf 1220629) (lf 34638710399003) (lf 15504007331) (lf 3424597)) (node (lf 6241624093) (lf 1613893) (lf 132507057873101) (lf 1187973)) (node (lf 96218610196643) (lf 8707854109071898132676) (lf 203416228479026) (lf 16644186232))) (node (node (lf 368645) (lf 11216124826914795126800) (lf 68725718605909) (lf 3211553)) (node (lf 117110136348821) (lf 33539064504365) (lf 1071984270166999238) (lf 3457381)) (node (lf 6375858207) (lf 1892551) (lf 69826572574799) (lf 16107217008)) (node (lf 10920724719606218145800) (lf 16040714443) (lf 139104127525053) (lf 98967321215016))) (node (node (lf 647199) (lf 12550840499) (lf 1135028616360984732) (lf 3309873)) (node (lf 1677893641) (lf 139100906021021) (lf 1925227) (lf 3441009)) (node (lf 2885984291) (lf 58829040083011) (lf 140203907735727) (lf 14228185172)) (node (lf 102816082665643) (lf 6107586627) (lf 17181958366) (lf 136351522422836)))) (node (node (node (node (lf 1204359) (lf 131956025983066) (lf 1204359) (lf 1204359)) (lf 12684992683) (lf 1622166) (lf 3350935)) (node (lf 1204243) (lf 103366241058964) (lf 1585318752055590944) (lf 3227975)) (node (lf 120407194820755) (lf 1597507) (lf 7315742765) (lf 3441021)) (node (lf 88253503491431971867082756) (lf 7315497029) (lf 132507192074417) (lf 12482723857))) (node (node (node (lf 319495) (lf 138555109113976) (lf 319495) (lf 319495)) (lf 7449468967) (lf 122610379350171) (lf 3244303)) (node (lf 29139004497941) (lf 11584834534455804051498) (lf 7315677221) (lf 3391835)) (node (lf 12684861595) (lf 11953868503918561476612) (lf 139104396091597) (lf 11275378728)) (node (lf 11745419427) (lf 7449747535) (lf 25233924152) (lf 17046839422))) (node (node (lf 9887797121271134814212) (lf 132503030849705) (lf 8389369885) (lf 3227941)) (node (lf 1237015) (lf 68723570860061) (lf 1071983720075411622) (lf 3457383)) (node (lf 10671579287) (lf 15637995717) (lf 61030076833839) (lf 16912523388)) (node (lf 792726454291169416) (lf 8781650092566125297862) (lf 1153060608667254972) (lf 126455112319016))) (node (node (lf 1695889) (lf 1466531) (lf 8523604047) (lf 3473717)) (node (lf 87971199107220) (lf 16980091053) (lf 13355938164705535475754) (lf 3391859)) (node (lf 87650737709102135901454371) (lf 12175256455500821782594) (lf 140203773485263) (lf 15704342535)) (node (lf 129204361715875) (lf 5704933445) (lf 17249067261) (lf 119859250413626)))) (node (node (node (node (lf 1597587) (lf 128658296356966) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 696345) (lf 3547567)) (node (lf 3422773267) (lf 11946737814) (lf 811075) (lf 3244363)) (node (lf 981871590655615122) (lf 5033746499) (lf 7584194637) (lf 3359103)) (node (lf 99517413531813) (lf 14832738507) (lf 9445818464107210014928) (lf 14630920282))) (node (node (lf 1368199) (lf 16040468655) (lf 122060556427418) (lf 3227925)) (node (lf 99516071190675) (lf 103916399648939) (lf 195720318058532) (lf 3318163)) (node (lf 14832378013) (lf 14295867589) (lf 1080994218401956012) (lf 14228168788)) (node (lf 8486285992611741450374) (lf 6375989319) (lf 2040040) (lf 116558433779736))) (node (node (lf 1417373) (lf 16174686377) (lf 139103053766869) (lf 3424553)) (node (lf 10671562903) (lf 11658900734477227884572) (lf 16712016103) (lf 3441003)) (node (lf 2214846493) (lf 15637979273) (lf 69826438291503) (lf 1187847)) (node (lf 1400875) (lf 12396716465226540220432) (lf 210015244632158) (lf 138549740404776))) (node (node (lf 1433759) (lf 1482805) (lf 14967070927) (lf 3440955)) (node (lf 1269787) (lf 9298010295745849426076) (lf 129207851638955) (lf 3252619)) (node (lf 11476983971) (lf 129207314784459) (lf 9372026984762366017742) (lf 16643981319)) (node (lf 1053937981860438178) (lf 5704818709) (lf 141304224751857) (lf 136351925076026))))) (node (node (node (node (node (lf 548871) (lf 128657088397396) (lf 548871) (lf 548871)) (lf 3288703013) (lf 14765695124) (lf 3162371)) (node (lf 270353) (lf 11363446580124630417428) (lf 17114587343) (lf 3547567)) (node (lf 10404224882845128286226) (lf 17248526497) (lf 1071985919098699946) (lf 3473785)) (node (lf 29139809902627) (lf 981897982156300482) (lf 1974385) (lf 17046757502))) (node (node (node (lf 303109) (lf 131957099724906) (lf 303109) (lf 303109)) (lf 3288719399) (lf 51133398278171) (lf 3195149)) (node (lf 10403111059) (lf 66524279119897) (lf 7181459523) (lf 3342673)) (node (lf 4093911069) (lf 15235326147) (lf 8389500973) (lf 3506559)) (node (lf 56628003282983) (lf 14832738501) (lf 811091) (lf 16107044881))) (node (node (lf 237585) (lf 62125695688745) (lf 6241869901) (lf 3277083)) (node (lf 99516339658901) (lf 846779546229620890) (lf 131407277777063) (lf 3375461)) (node (lf 6375612447) (lf 15503777987) (lf 69826572574823) (lf 15704342533)) (node (lf 10920724719606218145828) (lf 16040730831) (lf 208915598639164) (lf 136349643374616))) (node (node (lf 385041) (lf 3557187603) (lf 139103053717661) (lf 3260715)) (node (lf 1302679) (lf 103916399665325) (lf 16175145129) (lf 3309935)) (node (lf 10805813401) (lf 127557309087880) (lf 132507192058063) (lf 12080021511)) (node (lf 10994520702001000833058) (lf 6107603027) (lf 141304358887647) (lf 126455917625396)))) (node (node (node (node (lf 1204357) (lf 139652204838996) (lf 1204357) (lf 1204357)) (lf 7315365933) (lf 14966907031) (lf 3227907)) (node (lf 1319057) (lf 103366241173652) (lf 6376104017) (lf 3342661)) (node (lf 102814874558611) (lf 140750106263712) (lf 62129722712141) (lf 3375485)) (node (lf 3020234789) (lf 7315497035) (lf 1657386792661942320) (lf 11275477032))) (node (node (node (lf 1351813) (lf 136355548954736) (lf 1351813) (lf 1351813)) (lf 4228243499) (lf 12765561280206010400794) (lf 3326221)) (node (lf 29138736029715) (lf 33539064487963) (lf 15772442819) (lf 3178841)) (node (lf 85837127663781805736280084) (lf 5167947843) (lf 132507057873069) (lf 10200743941)) (node (lf 11342766243) (lf 5436465227) (lf 1859763) (lf 16912449553))) (node (node (lf 368669) (lf 11879702701) (lf 68725718605853) (lf 3277089)) (node (lf 6641530511650192507012) (lf 33539064504349) (lf 1071984270166999206) (lf 3359079)) (node (lf 10805829787) (lf 13893165251) (lf 69826572574767) (lf 16643981317)) (node (lf 10920724719606218129416) (lf 14966972615) (lf 140754468831452) (lf 102265856147496))) (node (node (lf 9961593105864873607174) (lf 12148170915) (lf 1826911) (lf 3375413)) (node (lf 3825410069) (lf 12685058221) (lf 59930565173291) (lf 3457393)) (node (lf 2886000675) (lf 58829979623499) (lf 140203773485287) (lf 14630469639)) (node (lf 102815948431523) (lf 6107586579) (lf 17114710238) (lf 138550545711156)))) (node (node (node (node (lf 1335431) (lf 136354072559706) (lf 1335431) (lf 1335431)) (lf 15906218155) (lf 14899789974) (lf 3416479)) (node (lf 1812111379) (lf 12013854871) (lf 1859683) (lf 3342663)) (node (lf 120409073901723) (lf 4765294659) (lf 68726792478797) (lf 3473789)) (node (lf 95119098552483) (lf 7315628109) (lf 141303419347177) (lf 14227767313))) (node (node (node (lf 581639) (lf 139654620758136) (lf 581639) (lf 581639)) (lf 7449600047) (lf 121510733373595) (lf 3260687)) (node (lf 46732801155093) (lf 11584834534455804051482) (lf 195720318304324) (lf 3440987)) (node (lf 14832345243) (lf 13758931139) (lf 139104396091565) (lf 12080021509)) (node (lf 127005338427555) (lf 5302214727) (lf 17181909224) (lf 92369177608216))) (node (node (lf 1286289) (lf 16174686383) (lf 68725718556701) (lf 3211559)) (node (lf 10268893331) (lf 68723570810925) (lf 136905372803303) (lf 3539303)) (node (lf 14966579355) (lf 15638077639) (lf 69826438324303) (lf 17046683653)) (node (lf 1044931881915957412) (lf 1712209) (lf 139104060407996) (lf 128654135607336))) (node (node (lf 1302663) (lf 1466515) (lf 8523603999) (lf 3522869)) (node (lf 84122707067016) (lf 16980091037) (lf 13355938164155175485482) (lf 3424627)) (node (lf 11208532131) (lf 12175328513094859710530) (lf 140203773485231) (lf 15704580202)) (node (lf 129205167055019) (lf 5704933397) (lf 141304358969585) (lf 126456320278586)))) (node (node (node (node (lf 1597603) (lf 131956831289446) (lf 1597603) (lf 1597603)) (lf 15906218149) (lf 8120868889) (lf 3383707)) (node (lf 5570256915) (lf 1360022) (lf 811043) (lf 3293515)) (node (lf 1286173) (lf 5570617411) (lf 7584194605) (lf 3383707)) (node (lf 774711505958748292) (lf 15906480331) (lf 9445818464107210014896) (lf 15435874321))) (node (node (lf 1630343) (lf 11745452199) (lf 120960977551514) (lf 3277077)) (node (lf 117108257235091) (lf 103916399648923) (lf 1892455) (lf 3408225)) (node (lf 12684861589) (lf 954875284410613892) (lf 1135039063399170220) (lf 14630469637)) (node (lf 1384489) (lf 7449731143) (lf 17181909224) (lf 119856968712216))) (node (node (lf 1679517) (lf 8855234388183685070992) (lf 121510733455517) (lf 3457321)) (node (lf 1253527) (lf 12685107381) (lf 136904835915945) (lf 3457387)) (node (lf 2214846489) (lf 127557309087940) (lf 110620845065368920025317422) (lf 1187975)) (node (lf 32438613270563) (lf 14027448525) (lf 210015244632126) (lf 139649252048936))) (node (node (lf 1695903) (lf 33538661834789) (lf 17114587355) (lf 3277117)) (node (lf 50029859676187) (lf 69823216705583) (lf 1071986469458690250) (lf 3375481)) (node (lf 12013854883) (lf 120410416439491) (lf 9372026984762366017710) (lf 16644104312)) (node (lf 1417261) (lf 12544200348022960848916) (lf 17249050873) (lf 138550948364346))))) (node (node (node (node (node (lf 286739) (lf 131955623329876) (lf 286739) (lf 286739)) (lf 7315267629) (lf 14295793812) (lf 3187075)) (node (lf 401425) (lf 11363464594523139899412) (lf 17114587295) (lf 3178821)) (node (lf 10404368998033204142098) (lf 12617908384) (lf 1941613) (lf 3506553)) (node (lf 2751766563) (lf 1053955576194228418) (lf 1657386792662171728) (lf 10200743953))) (node (node (node (lf 565253) (lf 136355146301546) (lf 565253) (lf 565253)) (lf 4228259887) (lf 12765570287955625001034) (lf 3244301)) (node (lf 12013756563) (lf 66524279021593) (lf 15772475619) (lf 3227987)) (node (lf 4093878293) (lf 13624729795) (lf 110016824881924623630434348) (lf 1089543)) (node (lf 10846892702916925472774) (lf 15906480325) (lf 811059) (lf 16107315312))) (node (node (lf 368657) (lf 62125695672361) (lf 8389369947) (lf 3490077)) (node (lf 117108525703317) (lf 102816283967642) (lf 131407143526567) (lf 3391845)) (node (lf 4228112411) (lf 1695943) (lf 62129856897103) (lf 15704563818)) (node (lf 10920688686960707141640) (lf 13893198023) (lf 1711436585126035516) (lf 138548666662936))) (node (node (lf 647185) (lf 3959840787) (lf 995415378645057692) (lf 3309867)) (node (lf 1253401) (lf 103916399665309) (lf 16712016041) (lf 3375473)) (node (lf 725166411895472272) (lf 127557309071496) (lf 132507192058031) (lf 12080701492)) (node (lf 10994736874783114616866) (lf 5704933443) (lf 140754603065566) (lf 128654940913716)))) (node (node (node (node (lf 1335429) (lf 126458467762266) (lf 1335429) (lf 1335429)) (lf 11879686315) (lf 1818822) (lf 3260675)) (node (lf 1450129) (lf 99517749035156) (lf 778321) (lf 3162439)) (node (lf 120409073885339) (lf 17181311136) (lf 8389501035) (lf 3391869)) (node (lf 3557105701) (lf 5436448837) (lf 1657386792527724592) (lf 12080021521))) (node (node (node (lf 1613957) (lf 138554572243056) (lf 1613957) (lf 1613957)) (lf 7449468971) (lf 12765570287405265141786) (lf 3162383)) (node (lf 46731190509587) (lf 34638576115755) (lf 15772442787) (lf 3277145)) (node (lf 10805813403) (lf 5704818755) (lf 139104127639757) (lf 10201636888)) (node (lf 11745435815) (lf 5436465223) (lf 1851570) (lf 16912621692))) (node (node (lf 630813) (lf 132503030849709) (lf 8389369941) (lf 3359011)) (node (lf 7822122132367603810436) (lf 68723570860085) (lf 1044962122311188646) (lf 3408231)) (node (lf 10805829783) (lf 15503777987) (lf 69826438324327) (lf 16644087928)) (node (lf 128104447385737) (lf 16040714439) (lf 140754468831420) (lf 116559507521576))) (node (node (lf 1302673) (lf 12148170899) (lf 8523604059) (lf 3391797)) (node (lf 84626873552489231146975240) (lf 12685058205) (lf 61030076801067) (lf 3482023)) (node (lf 3422871587) (lf 58829979639883) (lf 131407411994831) (lf 15435874311)) (node (lf 129204227498147) (lf 12470404363979179180050) (lf 141304359002361) (lf 139650057355316)))) (node (node (node (node (lf 1597575) (lf 138553095848026) (lf 1597575) (lf 1597575)) (lf 11879686309) (lf 14899789974) (lf 3449251)) (node (lf 3422724115) (lf 1458342) (lf 843875) (lf 3162443)) (node (lf 120409073868947) (lf 5033730115) (lf 68726792478765) (lf 3506557)) (node (lf 99517145063587) (lf 14027432139) (lf 132507057856689) (lf 14228267092))) (node (node (node (lf 1122439) (lf 139654889193596) (lf 1122439) (lf 1122439)) (lf 11879702699) (lf 122610245001371) (lf 3293455)) (node (lf 46732801187861) (lf 11584834534455803985946) (lf 195720318304292) (lf 3490139)) (node (lf 10805813397) (lf 14295802051) (lf 1135039063399416012) (lf 12080685108)) (node (lf 15503515811) (lf 6375989323) (lf 17181909224) (lf 98966247473176))) (node (node (lf 1417361) (lf 11879686313) (lf 105181121517887267174711324) (lf 3227943)) (node (lf 10268893331) (lf 68723570810909) (lf 16175145191) (lf 3359083)) (node (lf 14966579351) (lf 15637995657) (lf 69826438324271) (lf 17046741118)) (node (lf 1044928033423917192) (lf 7583965263) (lf 2089087) (lf 131952670539816))) (node (node (lf 1433735) (lf 12550824099) (lf 69825364451407) (lf 3359035)) (node (lf 87971199107208) (lf 139100905971885) (lf 130307900137643) (lf 3473779)) (node (lf 11476967587) (lf 129206509478091) (lf 140203773452495) (lf 16107044871)) (node (lf 129205167022243) (lf 51132995624981) (lf 17249067257) (lf 128655343566906)))) (node (node (node (node (lf 873787397950718084) (lf 136354877866086) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906349229) (lf 991257) (lf 3211529)) (node (lf 10134659219) (lf 11946737814) (lf 7181492323) (lf 3342667)) (node (lf 1946378261) (lf 6644392003) (lf 68727060930637) (lf 3408255)) (node (lf 810740302977712260) (lf 14027432133) (lf 9445818464107209818288) (lf 15436226662))) (node (node (lf 9739988966106397196292) (lf 16040452267) (lf 122060489179290) (lf 3490073)) (node (lf 99516339626131) (lf 103366643826858) (lf 1612349146651181126) (lf 3440993)) (node (lf 14832345237) (lf 1630279) (lf 1957999) (lf 14630821978)) (node (lf 26940786663461) (lf 14027448523) (lf 2072701) (lf 126454038577176))) (node (node (lf 1679533) (lf 1466419) (lf 139103053766861) (lf 3162411)) (node (lf 10671546515) (lf 12685107373) (lf 15638257833) (lf 3342701)) (node (lf 2214830105) (lf 114362498449544) (lf 132507192090855) (lf 10200743943)) (node (lf 58827831877675) (lf 16174948559) (lf 210015244501054) (lf 102266661453876))) (node (node (lf 1695919) (lf 33538661834773) (lf 14967070879) (lf 3277119)) (node (lf 50031738724379) (lf 69823216705567) (lf 1071986469458690218) (lf 3408249)) (node (lf 15235080355) (lf 129206509461699) (lf 8855513644349823500462) (lf 16912449543)) (node (lf 3288703019) (lf 121510330671253) (lf 17249050865) (lf 139650460008506))))) (node (node (node (node (node (lf 548899) (lf 136353669906516) (lf 548899) (lf 548899)) (lf 4094009381) (lf 120960574849172) (lf 3195139)) (node (lf 663569) (lf 99517816152213) (lf 1144036915530023070) (lf 3195205)) (node (lf 102815008792731) (lf 17181409456) (lf 7584194667) (lf 3187075)) (node (lf 3557072931) (lf 5436448843) (lf 1657386792662171696) (lf 10201735192))) (node (node (node (lf 1122437) (lf 138554169589866) (lf 1122437) (lf 1122437)) (lf 7449485359) (lf 12765570287955625000986) (lf 3260685)) (node (lf 801725406134829203) (lf 1531963) (lf 15504007363) (lf 3277139)) (node (lf 6241361941) (lf 1017924579749298371) (lf 139104396091627) (lf 139269)) (node (lf 10847144907794593103878) (lf 15906611405) (lf 679987) (lf 16643981329))) (node (node (lf 630801) (lf 11215841098488869093392) (lf 6241869853) (lf 3522845)) (node (lf 117110136316053) (lf 1548349) (lf 131407143297191) (lf 3424613)) (node (lf 6375596059) (lf 15503843527) (lf 62129856897071) (lf 16107044869)) (node (lf 10920724715757726105608) (lf 14966972619) (lf 141304224653533) (lf 139648178307096))) (node (node (lf 385055) (lf 1482931) (lf 1135028616763637916) (lf 3211569)) (node (lf 2214797333) (lf 139100906021037) (lf 1117024664621465768) (lf 3408241)) (node (lf 2617548835) (lf 1663051) (lf 140203907735759) (lf 14227767303)) (node (lf 10994736881380318609451) (lf 5704933395) (lf 17181958382) (lf 131953475846196)))) (node (node (node (node (lf 1597573) (lf 128657491050586) (lf 1597573) (lf 1597573)) (lf 11611234469) (lf 1818774) (lf 3326211)) (node (lf 1712273) (lf 846776247694688404) (lf 6376005665) (lf 3211591)) (node (lf 102815008776339) (lf 140750106263712) (lf 7315742797) (lf 3416479)) (node (lf 3557138469) (lf 6241755205) (lf 141303419363561) (lf 12080783412))) (node (node (node (lf 73735) (lf 139654083887216) (lf 73735) (lf 73735)) (lf 4228243495) (lf 122610379350219) (lf 3211535)) (node (lf 46732801122323) (lf 34638576115739) (lf 1053968771877191842) (lf 3359067)) (node (lf 10537361557) (lf 5704884293) (lf 139104127639725) (lf 11274616837)) (node (lf 15503532199) (lf 6376005711) (lf 2039929) (lf 17046683665))) (node (node (lf 630829) (lf 11879702697) (lf 8389369933) (lf 3522851)) (node (lf 7822230220957683957892) (lf 68723570860077) (lf 1071984270166769830) (lf 3424615)) (node (lf 14966595743) (lf 15503843527) (lf 61030076833871) (lf 16912449541)) (node (lf 128104984289417) (lf 16040845519) (lf 140754468700348) (lf 119858042454056))) (node (node (lf 1433745) (lf 1532083) (lf 6376087583) (lf 3424565)) (node (lf 84122774184073) (lf 16980091061) (lf 13355938164705535475786) (lf 3359091)) (node (lf 6644129827) (lf 58829979607107) (lf 131407411994799) (lf 15436144742)) (node (lf 129205167038635) (lf 1744981) (lf 141304359002353) (lf 116560715481146)))) (node (node (node (node (lf 1335443) (lf 139652607492186) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 991317) (lf 3482023)) (node (lf 5570207763) (lf 1458326) (lf 876643) (lf 3195211)) (node (lf 837756402579759250) (lf 5570601027) (lf 8389533805) (lf 3539325)) (node (lf 99517413499043) (lf 13758980293) (lf 141303419314353) (lf 14630469649))) (node (node (lf 1237127) (lf 11879702695) (lf 122060556427466) (lf 3326223)) (node (lf 83418980732527781374738436) (lf 11584825526706189451290) (lf 195719646969892) (lf 3342685)) (node (lf 12684894365) (lf 117111747289283) (lf 1135039063399415980) (lf 14227767301)) (node (lf 15503581351) (lf 7449731147) (lf 2097401) (lf 102264782405656))) (node (node (lf 1679505) (lf 16174686381) (lf 121510733455565) (lf 3408169)) (node (lf 10671562903) (lf 11658617006051033448476) (lf 132506789404841) (lf 3391851)) (node (lf 1318945) (lf 15638077637) (lf 69826438291535) (lf 139271)) (node (lf 1044931881915957384) (lf 7583965261) (lf 69826438225983) (lf 136350717116456))) (node (node (lf 1695879) (lf 12550824083) (lf 69825364451359) (lf 3391803)) (node (lf 87971199090824) (lf 139100905971869) (lf 131407411962027) (lf 3539315)) (node (lf 15235063971) (lf 129206375243971) (lf 140203773452463) (lf 16107233392)) (node (lf 837765199746654370) (lf 6241820741) (lf 17249067249) (lf 131953878499386)))) (node (node (node (node (lf 73733) (lf 138553901154406) (lf 73733) (lf 73733)) (lf 8707709976289488486564) (lf 189124053729304) (lf 3227913)) (node (lf 10403094675) (lf 31339638497305) (lf 6913024067) (lf 3178833)) (node (lf 4093878299) (lf 13356277955) (lf 68727060930605) (lf 3441023)) (node (lf 1368103) (lf 14832771277) (lf 9445818464106941382832) (lf 15704342545))) (node (node (lf 11342651529) (lf 16040452263) (lf 1810525) (lf 3195163)) (node (lf 117108525670547) (lf 103366643826842) (lf 1612349146651181094) (lf 3490145)) (node (lf 14832607389) (lf 1468216364241534982) (lf 62129856929895) (lf 15435874309)) (node (lf 31338833174565) (lf 14027448519) (lf 208915598770268) (lf 128653061865496))) (node (node (lf 918828892453732484) (lf 3959857203) (lf 139103053766813) (lf 3195179)) (node (lf 10671546515) (lf 12685107357) (lf 16712081641) (lf 3162479)) (node (lf 10625473221738958618640) (lf 1044949476048404616) (lf 132507192090831) (lf 10201653272)) (node (lf 58827831894059) (lf 16174948557) (lf 1720444884026638398) (lf 116560312827956))) (node (node (lf 927837191354318982) (lf 11363464596172608782372) (lf 140202699612367) (lf 3309887)) (node (lf 50031738740763) (lf 1432179320012783646) (lf 1071986469458493610) (lf 3424633)) (node (lf 15235113123) (lf 129207314800843) (lf 9372026984762365821102) (lf 16912539772)) (node (lf 3020251173) (lf 14765695172) (lf 17249018097) (lf 119860995244116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x101241bc0c70809 0x6bc26648398182 0x20f606d84109077 0x20fe191832109f5) (w 0x16fc420c6150e21 0x2116317806a9087 0x1ac30387090c5d 0xd2420648478012)) (q (w 0x20ee2d5883a9093 0x17a425c47f086d 0x1a7a426c52f0a5a 0x1882427c6950e0e) (w 0x2402886030e0e 0x12ac256801c90a3 0x180e301800890a7 0x14442ac6090c45))) (q (q (w 0x17a42cc62f10af 0x13f4281821d0736 0x217622e805e90b7 0x1b2242fc4a50b59) (w 0x45421c46c98c2e 0x218e37686d090c3 0x2196362870f0df9 0x159e2b385ef0bc9)) (q (w 0x10e2433c1e90581 0xe6c2e548698576 0x21b624b84f290d7 0x1c2c36ac71b0da9) (w 0x125c28684ee90df 0x125c28384f090e3 0x21d60fa850290e7 0x21de2bb83cd00fd)))) (q (q (q (w 0x21e634a87070d09 0x2243dc22103c5 0x182630486070932 0x17a435c39910d5) (w 0x125425a487d85d6 0x220638d86ca90ff 0x220e12f82cd04fd 0x1042331c6e10cc5)) (q (w 0xbbc2e648858692 0x1a42444c5f1110f 0xd2426646918df2 0x2236380871e9117) (w 0x223e01180210505 0x17c42e5489184be 0x19d630d86749127 0x1be432a48958562))) (q (q (w 0x225e37687028cab 0x170a44cc495096d 0x11ec20a489b888a 0x227e44086fa913b) (w 0x1bec450c71b0e31 0x1b2433848a38bb6 0x229e2fd85b6914b 0x1bf4387866d0505)) (q (w 0x22ae178805e9153 0x132a30cc6190ce5 0x11f420a46738a7a 0x225e44b865a915b) (w 0x1772457c267052d 0x1c3c38648b188da 0x22d623085ca9167 0x10f245bc33707fd))))) (q (q (q (q (w 0x1bba45cc47906fe 0x22ee2d4866b0e36 0x161a45ec6170cb5 0x22fe38c861b0dca) (w 0xc32460c26f052d 0x8cc17f48c384b2 0x145c43f48c58bb2 0x9bc17082be918f)) (q (w 0x18fe384863e9193 0x232e03581050c5e 0x16c2466c4e50b71 0x16c2467c6150dfe) (w 0x1c6430d88d18df6 0x235630a86fe91a7 0x16ca46bc33907fd 0x22342ed48d989be))) (q (q (w 0x16c42a188a291b7 0x18f6360863c9147 0x1b1246ec53300bd 0x234c2ec48df8e1e) (w 0x2386387866c91a7 0x1762454c8a90b61 0xcf425e48e38762 0x239e26985b291cb)) (q (w 0xafa474c3490991 0x150c25f48eb84de 0x125426048ed892a 0x23c624a84bc91df) (w 0x210433748f38a86 0x237629888dc91eb 0x23de01280231131 0x1b0a47cc8f50b85)))) (q (q (q (w 0x1c0432c48fb9142 0x23f62ab85d88cb3 0x23ba47fc2ef0b9d 0x2346468861b0d96) (w 0x16fa480c1150589 0x23dc39f49038a2e 0x241e2d584fc920b 0x18da484c2cd0565)) (q (w 0xc12308c06b0c22 0xb6c144463784b2 0x93c182490b84d2 0xebe1d788e2921b) (w 0x19f2471c5170b81 0x1ac17f86330dc2 0x243e450870a8cfb 0x184c488c6fd0b61))) (q (q (w 0x24560cf84ca9227 0x19b248bc50d0e85 0xd14209466d9226 0x246628284b89227) (w 0x16c248dc259060d 0x185e32d86170e06 0x217232dc2ef0515 0x534185485d88be)) (q (w 0x1734178885c923b 0xbcc2e7491f8b96 0x14c442e805f1243 0x22aa491c91f0a66) (w 0xb1c18748ab85e6 0x173423188dc924b 0x14c445a49278b9e 0x22d62fe89271156)))))) (q (q (q (q (q (w 0x24a619083970675 0x214234ac7070d29 0x3f4080836f06d6 0x7740f08427084a) (w 0x12cc42186c683bb 0x24b605982809257 0x180a497c50d0b7d 0x210c37f46038c0a)) (q (w 0x188631080508c0b 0xa0237fc4dd0991 0x22c18648438162 0xe2c1b84931811a) (w 0x1aa1c5c4f309e2 0x1c24303485990b2 0x125c28384b28c0f 0x24d628685c09267))) (q (q (w 0x125c287832f0965 0x24e628285d2926f 0x16fa49dc329080d 0x153425f493d889a) (w 0x25061338288927f 0x161a420c8410d8d 0x153425e4943837a 0x186c36184b4928b)) (q (w 0x12bc2d649478e32 0x252e1c2843c9293 0x12d24a6c4970969 0x1b1637e86130d8a) (w 0x253e2a089470bb1 0x13424a8c1b50999 0x141c4a74953836a 0x15042ec494f892e)))) (q (q (q (w 0x255e29e84bc92ab 0xd724acc18d0505 0x63444c495b867a 0x12ba4afc32912bb) (w 0x16a24b0c0170032 0x11a2377c61b0dde 0x3d24b1c05700a6 0x22c044896581b6)) (q (w 0x25a638086ce92cf 0x13641b1496b8e3e 0x25b604780890692 0x12ca4b7c4170f51) (w 0x23941b149718a0a 0x253a4b9c08f0112 0x12fc3c585071286 0x1b94367897309ca))) (q (q (w 0x1c6438f861b0c2a 0x25ce2a1849d0bb2 0x140c2d6826f03ed 0x1bc02a801b0956) (w 0x185438f85d892eb 0xcf425e86158d9e 0x12544ba833b06ba 0x16042a189730f42)) (q (w 0x15c394896d0f3a 0x23c044807100de 0x25bc3d8858308d6 0x14c232842f0f2a) (w 0x17e446c406f80ae 0x1e9420b87a90677 0x1be4b1879500de 0x14c037847b08c9))))) (q (q (q (q (w 0x63443f406f80ae 0x258e4b085ac8bf3 0x17324b7c3290809 0x2a44b749199232) (w 0x255e19e895692e7 0x16da4bac26f0579 0x12b443a49778bda 0x25e620e878690eb)) (q (w 0x102c4bdc3fd06b9 0x22c04480f501ee 0x1ea44bc806f011e 0x15c23d846712ee) (w 0x1164243405780a6 0x226037807100da 0x140c17c82b90b59 0x1e843ce8305094a))) (q (q (w 0x17644aa853d0a86 0x234045805500a6 0x170c163830480a7 0x14c38c861b0e16) (w 0x14e3d6808d0116 0x604429894f0f41 0x1ca414582890182 0x243c2e240558eb6)) (q (w 0x214c3d0850912aa 0x15416388af01c2 0x1e9402982670b5a 0x16e4243842f09be) (w 0x1c4036875b0e52 0x1eb4037846b087e 0x14e02b87b10112 0x170c02ac8cf0e21)))) (q (q (q (w 0x1be30285b080af 0x1c63d4896712f1 0x243c2ec405380a6 0x170a15cc5bf0113) (w 0x160427d45c5921e 0x1b9638d86e48e33 0x1812394c8810e15 0x16fa302c5b10a2e)) (q (w 0x16fa309c6130e1a 0x186e365861b0e16 0x24c23adc2cd0b85 0x23e413f47a18bea) (w 0x6408a894a90a7 0x23e628485be919f 0x17a235fc6c10d7d 0x18c403549318be2))) (q (q (w 0x25de283894c8c63 0x1772375c6ed0dd5 0x1e1a4bec8f312d6 0x2234379496792ce) (w 0x150c446c5a90bb2 0xcf4206497f892a 0x260e2f885e49303 0x25e620780db12f1)) (q (w 0xb124c2c0a5022d 0x30414544f989f2 0x26261638056930f 0x23ca4bcc05312f1) (w 0x1e7430dc5170c36 0x1ec44b687a5067a 0x1e862db85ff0f42 0x10324c5c2670b59))))))) (q (q (q (q (q (q (w 0x1ea4029843f0f42 0x16da3d0c7ad12f2 0x17fc473498d8bfe 0x263e2fa85b691cf) (w 0x1e824c8c5f50bd1 0x1e864bc87a9114e 0x16b2363c7010d8d 0x184c373497984de)) (q (w 0x1c0435446138b0a 0x264e12f827e8d53 0x101a36fc7070dbd 0xe124cac029005a) (w 0x229413f49978642 0x18b6383862c914b 0x266624a84971031 0x17e24cdc77b00fd))) (q (q (w 0x17a2452c18d114a 0xb842e7499d890a 0xa40168404933f 0x2362493c9271343) (w 0x1bc42d448d98be6 0xa2409d80cc9347 0xd5420849a5851a 0x118c230805e934f)) (q (w 0x1b3e46d86ce9353 0x17a46dc4a912a1 0x10dc10e813110d6 0x11642e789518872) (w 0x16c02c85389357 0x26be0da829c935b 0xcc24d8c1af0529 0x26ce25a84b90932)))) (q (q (q (w 0x14da346c7070d19 0x216a29ac53500ba 0x14de16282bd0262 0x201242dc495097d) (w 0xdf419349b58a2e 0x26e620e87b8936f 0x592365c6e50d95 0x17aa372c14b025a)) (q (w 0x58c07b49bb88f6 0x26fe235840c937b 0xaf24e0c33d0bb2 0x11ac2ec49c384d2) (w 0x271e0fa82bc938b 0x11b44e4c54d0bb1 0x273626e85b89397 0x3d24e7c4450b7d))) (q (q (w 0x4bc06749d1807e 0xb842e649d3813e 0x1a1e384868693ab 0x1894344c6f90d11) (w 0xaf24ebc0510662 0xc6c19f4907920e 0x1bc424a84bd0b52 0x1bb436886fd0e1e)) (q (w 0x215433346d18e06 0x22378c24700a2 0x124c2d646078c0e 0x255448788f890ab) (w 0x16ee27085ba93b3 0x17024edc4450ffd 0x1c3447149dd8a12 0x1ae4314470d8e1e))))) (q (q (q (q (w 0x49c140462980a2 0x2c416a828093bf 0x278e23985dc93c3 0xb54169844f00a1) (w 0x170a4f2c5c10b7e 0x27a622889e785aa 0x188c290852300a1 0x18b403549eb8e12)) (q (w 0x27b60f782bc8c5b 0x17a4f7c5050b0d 0x1424f8c5290a56 0x188c4f285150a26) (w 0x154c035862f0e12 0x4b4184451593d2 0x18be38786d68c47 0x10ea337c7010cdd))) (q (q (w 0xfc07b46d789ea 0x1b6e37686da93cb 0x167e1e783c10b3d 0x1342376c5270b99) (w 0x9bc4d849f3869e 0x6540cc81f893eb 0xb6016892893ef 0x274a494c397132d)) (q (w 0x22c37249978052 0x676015819c8dcb 0x6e2015c02b0335 0x22c0b2419b8072) (w 0x5960fe887a8117 0x96a020c0350081 0xa4067408d811a 0x33601480cc819f)))) (q (q (q (w 0xf82014c0290195 0x17ec4ea408f811e 0x6e604383d88197 0xcc200fc01f0079) (w 0xcc19f403d804a 0x69e01881a683fb 0x6420d2c0310349 0x21412341918046)) (q (w 0x2de01080b6848f 0x9220afc08302bd 0xec43b4249810a 0xcc613889ae84b7) (w 0x258a19fc5fd1245 0x182c00440a5814a 0xf86306800887b3 0x142004c60f0011))) (q (q (w 0x1894028460b8c4e 0x14631580508c1b 0x1aa307c63300d5 0x1914095406b8c6a) (w 0x4ae323812a8c4b 0x5c2313c64d02e1 0x1a941f641718c9e 0xfb635383ec8c57)) (q (w 0x16a2319c6f50b51 0x1bdc2d446358de6 0x191636086b48b53 0x4aa312c6c10c49) (w 0x1a0c0b8412b8d06 0x191e38d86ae82e3 0x19da313c71b0c4d 0x1c3c358464d8e1e)))))) (q (q (q (q (q (w 0x19de38789a28c9f 0x197231ac7010c69 0x1c2432f465d8e0e 0x1a0e38486968cbf) (w 0x18e230fc6f90c3d 0x1be432846398df2 0xf6637c83d88ca3 0xf82315c6f90c55)) (q (w 0x1b8430543e18dc2 0x183e370860e8c17 0x1aa34bc6b90d35 0x1a04004406b8d72) (w 0x14634080508013 0x7201bc0370039 0xd400e407780ee 0xe601c801c806b))) (q (q (w 0x7201dc03b0039 0x1d400e407380e6 0x1a063b7801c80eb 0x7234dc75f0039) (w 0x1dcc00e46a58eca 0x1abe3c1801c8d4f 0x72358c77b0039 0x1da400e46b58efe)) (q (w 0x763bb801c8d73 0x1fa008c01100fd 0x5403f40138026 0x204017801e802b) (w 0xbe0138040803f 0x1a02013c0270069 0x1cb434d40358e82 0x1fe39a86a48083)))) (q (q (q (w 0x1aba340c7450d4d 0x1d34358469b8eaa 0x1a9e3a886b48d4b 0x72357c7390d71) (w 0x62c43f401d8e92 0x1ad622287f08d63 0x1ae627d82130a05 0x16e2360c381064d)) (q (w 0x1ad42df46e189b2 0xa2c10c802a8d6b 0x1bce0608219851a 0x10bc22d86b900bd) (w 0x101420183a30deb 0x1be60c688828def 0x1c0627d86b90a75 0x1c1e01d803909a1))) (q (q (w 0x10ec380805b022d 0xdc01c829a8e03 0x1c3e47a85c08e13 0x1c6e16685170df2) (w 0x1bce00b826d0de5 0x1f82396c20d09f9 0x1d062e082cd088a 0x38414b47459206)) (q (w 0x14c22b86f48ebf 0x101409e83fe80a7 0x1ad43a085be8deb 0x1d0628b87448d6b) (w 0xaa3a2c1170875 0x1d96145829104d6 0xd723b4c4a70991 0xce41ae476f866a))))) (q (q (q (q (w 0x1dde25585ac8ee7 0x1dee256826b0b59 0x1dfe28b850d1045 0x12ca3c1c4970965) (w 0x20a243bc9990a1a 0x54c08b487b8f06 0x258e29f84ee9247 0x21ec4d1c50d1051)) (q (w 0x24fe24e893e90f7 0x221425384a9006d 0x1ae40fb49af89ce 0x274e03e83c70a06) (w 0x13f24fcc9f109f5 0x13424fdc1f513e2 0x53c04541b38366 0x27fe222881693fb))) (q (q (w 0x280606482ed0515 0x280e1eb83d510b1 0xd8a29bc1f50a6d 0x52502c3c10796) (w 0x204a503c483090a 0xc7c2084a09888a 0x126c4234a0b880a 0x283e31f8844941b)) (q (w 0x2832508c0b312b1 0x125433b4a0d8932 0x2856138819a9427 0x172c2e782f31099) (w 0x283e5078102942f 0x191c36a81dd09e1 0x286e12f86769433 0x287642688ab0b99)))) (q (q (q (w 0x118e50b846308c2 0x20a22d9c4d90b65 0x287e3aa87b108c6 0x2142510c6390c19) (w 0xf8431d4a238202 0x118c41243e1816e 0x16c2512c74d0f52 0x22d44154a278542)) (q (w 0xbf417d88589453 0x143c28882cb1457 0x28b62ee85d90aa6 0x2232517c71d0bb1) (w 0x1882446c49d0a9a 0x3f41b98a318d2a 0x223424f83870756 0x223631a8425084e))) (q (q (w 0xf644c982cb0c19 0x97c44781a1037a 0x3fc4234a338062 0x9fa51ac3eb07d2) (w 0xa5a51bc2c90312 0x5542434a3981b6 0x212444288e9079e 0x68c0d088469477)) (q (w 0x28fe1f48676947b 0x12da520c0db081d 0x287c054849712de 0x1bf446f88e10506) (w 0x1f6c0c682a10b62 0x25cc1414a1f84be 0x25ce46f88e1096e 0x287c521c5b71065)))))))) (q (q (q (q (q (q (q (w 0x1bf250fc7ed106a 0x25ca522c5b112e6 0x1bf424b8a47831a 0x2926150825f0b62) (w 0x16dc3a687a91451 0x28a6524818d129e 0x1672525c2490395 0x1db442c4a4d84ae)) (q (w 0x21244064a4f8f36 0x11b42db881294a3 0x264a514ca491452 0x238445084b5145a) (w 0x16c437e86fb11be 0x28b60c684970542 0x28b4524c5b71061 0x11b43a787ab0efa))) (q (q (w 0x28a650f8a29102a 0x294e25e833d1079 0x1c7c20e89690f66 0x2956236854d0bb2) (w 0x1ecc52bc0db1109 0x29543e88a59883a 0x16dc3eb4a55892e 0x28a43e78a5514b7)) (q (w 0x118c3e94a29943e 0x28a43ec878b0e62 0x29242db8a2494ab 0x2054231880e9493) (w 0x1e66236873d0f32 0x29760c6849512e5 0x237c20283291231 0xb1c47082830152)))) (q (q (q (w 0x63415088e104fe 0x10fc2d184269233 0x2a4327840312e6 0x215a52fc8e10506) (w 0x298625b88450722 0xaa448c8a5f1029 0x9fc37d88a10bba 0x97c2d886fd11c2)) (q (w 0x29243cc818d0542 0x1e6650f8a2914aa 0x1f9a48cc3eb07b1 0x1bec4508955116a) (w 0x2512514c78f0e6a 0xcf43f1854d0c2a 0x1ed406d8411110a 0x1fa451485b1054a))) (q (q (w 0x11b43e484970b6e 0x28a423187e49453 0x1cd43c787eb0fc2 0x1eca3ccca1f0f32) (w 0x36c0784a1f8832 0x16dc20b87d681e3 0xf9c3014a298f9a 0xeac1b94a4987ca)) (q (w 0x1a740af8491070e 0x126c30380090c92 0x40407f831d092e 0x3fe213842501fa) (w 0x1e40cd43878832 0x103c1a6834b090e 0x9c413980390822 0x295606d82970536))))) (q (q (q (q (w 0x1d3420c8a638f86 0xe1a532c5b7100e 0x1c8c31a864f0d7e 0x12d21c3c71f0e3a) (w 0x10fc28284270b46 0xaa44018a170b9a 0x6344c98a2d058e 0x1cdc39c87950542)) (q (w 0x22842ee87670f26 0x1bec46f88e10c9e 0x1ffc40485b10dfa 0xaa620b8a290542) (w 0xa84514c25f146d 0x299e20b87fe946f 0x1e6453282a908da 0x299620b88328553))) (q (q (w 0x1e64154880b0b6e 0x29a62ae84c88553 0x29ae2db84170fd1 0xaa63cc82a90fbe) (w 0x248a3ccc4590805 0x21ac21d8a6d813e 0x26ac3cc813b00be 0x173c2e5821d132a)) (q (w 0x117c50e4a6f88b2 0x200c50bca1708ba 0x63419f8805129e 0x200a50ec7390f2a) (w 0x25442e54a71929a 0x8b446549518b9e 0x14435b84549197 0x1ade054840288ab)))) (q (q (q (w 0x29d63378a738502 0xe9421d8a6d080d 0x254417988ab10d6 0x172c4ca82a70f16) (w 0x264a435c4590b9e 0x1c7c3378a6d831a 0x29de22c85cf058e 0x20aa53cc18d0971)) (q (w 0x1ea4512833f12aa 0x264a53dc459132a 0x29ec53ec18d0cda 0x21ac22c85cf058e) (w 0x26ac53e87a894f7 0x265453b8a7b08d6 0x11642e785cb058e 0x6344a749ab90d6))) (q (q (w 0x254419f846b1056 0x26ac15087a9144a 0x21ae22c899510d6 0x1414297818d14e1) (w 0x217446f82f10b9a 0x11ac2d889510dfa 0xa8439c8795143a 0x57c24842f18f9a)) (q (w 0x17e42ac8a60929f 0x13c24a8c18d092a 0xf5c2c249ab8a1e 0xbc44034a1d8a32) (w 0xb1c53e42f190d6 0x20cc22c82a10b9e 0xbc617887db1016 0x13ec282896f0971)))))) (q (q (q (q (q (w 0x9c413986a70702 0x297440f84a50b5a 0xa0c51680a9104e 0x1eac3be825f031a) (w 0x1bf447088df0e9e 0x1bec45085d90a7a 0x21ae41882a10b62 0x79415b80930209)) (q (w 0x1f624b7c63f0cbe 0x207a435c80910d6 0x1a4c3688a259092 0x1df42ed82fb0c22) (w 0x1b4637d88a10f56 0xb2c36889511449 0x1eac3be825f14fa 0x238451b88df0e9e))) (q (q (w 0x20c415085b10dfa 0x11c4239846b0fb2 0xa0408e82b28da3 0x1b46368886a945b) (w 0x21ae00a80110071 0x16dc17886d11069 0x7b427e42f18552 0x90c50146d1895a)) (q (w 0x70a121c5870b0a 0x2902113c2270462 0x69c0e14a6188d6 0x29de24b882494e3) (w 0x9c413983410e11 0x29ee06d82970822 0x29fe3a684190f86 0x2a0604080850395)))) (q (q (q (w 0x29fe2db841714fd 0x21aa541c74d14f5 0x21aa542c1b5069e 0x2a140da841508f2) (w 0x2a0e54187c2950b 0x7da178ca7f05e1 0xf9c303417982f2 0x29d438f43e587ca)) (q (w 0x182624d860894eb 0x1f7a543c4d511d1 0x1e3c3f58a6b14de 0xaa615382a905e2) (w 0x2cc178c4171505 0x19bc12f82cd0502 0x29ae226875b0e22 0x1c44541c66f0df1))) (q (q (w 0x1f0a545c75b1513 0x105c20c8a8d9482 0xa12548c46b151f 0x2a560c68a93816a) (w 0x19aa54bc2a114f9 0x22565148201112a 0x41454cc0af0509 0x13b40f2804b0312)) (q (w 0x19d415982b102de 0x1c44385866f0c6a 0x2a0c33c4a9b84be 0x97c166822d0562) (w 0x1774541871e953b 0x290e1508a42953f 0x69c33888bd0385 0x23f40c48a29040a))))) (q (q (q (q (w 0x18ac307860b000e 0x41432086430caa 0x81617d82fd0136 0xfb6002800707d9) (w 0x18a4305866503ca 0x145410282b70402 0xbf412f84890bb2 0xb342e089e905f6)) (q (w 0x1c7c33c875b089e 0x24c3218104840b 0x97c51482810c16 0x140c68a709543) (w 0x23f42a481050492 0x194c33388450c86 0x22f429188570c16 0xbf41668aa10ce2))) (q (q (w 0x1be2329c5d905f6 0x19940f2816f1176 0x194c15b82010c52 0x81424485d90a2a) (w 0xbec17e842104be 0x113c16685c113d2 0x81638f86790eb6 0x1de228aca7d0e95)) (q (w 0xb3428a820514fa 0x145600f8a4a840b 0x194e1668a7d0f4d 0x2a243298a830409) (w 0x194e52087b8840b 0x13ba275c4eb03c9 0x25bc1b485130946 0x18c442283d910ae)))) (q (q (q (w 0x97c16684710bae 0x8121b4c2fb05fa 0xc7c01c44a38b6e 0xa6c138827307fe) (w 0x144e06d82970822 0x144a33cc1890509 0x1d343ad88bb887e 0x2072525c8070f86)) (q (w 0x20941a68a718a9a 0x9c413980530072 0x104414d82970b56 0x14f43a68a4101b6) (w 0x2a8e0c682849507 0x63435bc6b70509 0x1764541ca83154b 0x1c44385866f1142))) (q (q (w 0x201c3e18a611496 0xa7c150825f059a 0x16dc1548a7f0946 0x1cc453d87b28947) (w 0x296c553c41d1497 0x201a251c4a31553 0x2da555c2cd152e 0x97c44a4a219442)) (q (w 0x193455082b2912b 0x176c38f871d0cde 0x225442b8845153a 0xb343ad85c1089e) (w 0x2256238847304be 0xac42ed80ab1195 0x19d445082810566 0x2254388870b0cde))))))) (q (q (q (q (q (q (w 0x11c4239825f059a 0x27a447a89e0912b 0x19bc33a8a2c93c3 0x28b64f487110e16) (w 0x1d6a54ec5b71555 0x2a7e54f8aab8912 0xc44a841d0f4d 0x79427686350c56)) (q (w 0x190c31c8663016e 0x8b423981050c82 0x176c2ee81830126 0x28a414082b30562) (w 0x19d4450888f1326 0x2a7c388870b0cde 0xe210825f059a 0x13b612f82cd1459))) (q (q (w 0x10fc5558a750bb9 0x2a2412f82cd0eb6 0x29843e1462b953a 0x1a92331c5b70c83) (w 0x1d342894a2d8026 0xa1404980b694eb 0x1e9c3068639031a 0x113c10085b70e96)) (q (w 0xb343ad89e90b82 0xacc15888b304be 0x1c7c38e866f0c9a 0xa8414f86630bba) (w 0x18ae12f82cd0c56 0xac42ed80931195 0x19d445082810566 0x2aac388870b0cde)))) (q (q (q (w 0x97c166847308e2 0x198e27687610f12 0x24d43b0c06703c9 0x182c3328643020a) (w 0x5a4049844f0c52 0x1d6c15982b103fe 0x22cc32689930502 0x177438f871d0cde)) (q (w 0x97c16684ed0cc6 0x1eca331c72f0f12 0x296c465c2a314c2 0xa8c28987b2953b) (w 0x296c54fc7cd0e62 0x1c74459875b087e 0x18ac3318a9d0bba 0x29fc21082a90946))) (q (q (w 0x18ae1668a7c8947 0x29ca331c1451541 0x2082539c43f04be 0xffc19485b312ba) (w 0x19c4364880b087e 0x20cc166875b14e6 0x2a2440587db0c56 0x29fc25187db0552)) (q (w 0x128e25187db1486 0x2bc1db831d108d 0x176421286350306 0x11b41f189930502) (w 0x1e9c33786471142 0x1c2c409874b0ef2 0x11343ad84170e22 0xbec17e825f059a))))) (q (q (q (q (w 0xc7453e8806863b 0x1d5c004431d859a 0x16ce1b9869d00a2 0x17724aec4451515) (w 0x1114236875b121e 0x25743158812921f 0x2aa425182a90b6e 0x257622689da8553)) (q (w 0xa7c251874d14c5 0x276e2db82a90542 0x1cc41518a550f65 0x128c15489db14b6) (w 0x54009807e8553 0x18d2251c78f0022 0x40415783b7141a 0x1c2c3238427084a))) (q (q (w 0x148c2e043b78e22 0x29ea506c2cf13b7 0x1074521c7b50e6a 0x1ed2154c2a90fd2) (w 0x148c3584a5b883a 0xaa62db82a88d63 0x298e17e82fb1089 0x29ce3e285fd0f81)) (q (w 0x29ee23584171519 0x194a53fc0a912b1 0x22b2546c46b14f6 0x6dc3848a85069a) (w 0xa5c14d833104e6 0x295c40048ad81b6 0x1ee42fe88050a86 0x2a342ec82f11012)))) (q (q (q (w 0x105c3e64a858552 0x2a7650e8856951b 0x210e12f82cb1085 0x2a1420c841d100d) (w 0x277e16589de950b 0x29ca554c4171025 0x97c4ef4aab9482 0x29fe53f840293bf)) (q (w 0xb1c1c2884d0ba5 0xe5c140807b00da 0x4bc04f81170642 0x100c21c84370152) (w 0x1b622c899507fe 0x1b41cbca410f75 0x97c15386fd11c2 0x2ab615085b108d6))) (q (q (w 0x1f3c465866d00d9 0x11ac12f82a7155a 0x29043e2466d88da 0x11ac542866d155b) (w 0x38409780288cdb 0x11c42398950955f 0x19b620e866c92a3 0x3942078aaf0805)) (q (w 0x204c22c84390c82 0x19b4418846b08da 0x27c014466d950a 0x6c414a4aaf825e) (w 0x2ace520875c9563 0x215c0af84430921 0x29043de4ab59406 0x17642a18849156f)))))) (q (q (q (q (q (w 0x2aee52087849573 0xaa420e8ab91555 0x12b44944aab8cda 0x248c138843b0b5a) (w 0x2ec23c87091573 0xffc2018335018a 0x2af61538459132a 0x2afe0af860f0c95)) (q (w 0x29cc55e89a114a9 0xaa45428aab083a 0x97c22c8a7e94e7 0x16c437e88e114ff) (w 0x29543ae4aab8542 0x280c4a74abd8e4a 0x253c45d87ba929f 0x298c307864b156a))) (q (q (w 0x1e12325c2fb05fa 0x2a5c165864b14aa 0x28dc5558abd1342 0x1c1447086bf1122) (w 0x29cc2a485b10dfa 0x17742ec82a1083a 0x1042325ca850cda 0x274c1a6848702aa)) (q (w 0x105414984d09123 0x54c21d4293869a 0x1cc43c588ac9177 0x10743d9873114aa) (w 0x17f43ea85430fa2 0x19b42ec82a90c96 0x27e42a688268c97 0x116c217881f0b56)))) (q (q (q (w 0x36c28988ad052e 0x1eb43a885d90a7a 0x1f143a88a550f8a 0x180420e87c51482) (w 0x19b454282a90c96 0x10ec55786f68c97 0x9cc13887070702 0x1bde25284590b5a)) (q (w 0x9cc13888910e0d 0x1bde25286f70b5a 0x9cc13882930e0d 0x14f407286f70b5a) (w 0x209425287a90e9a 0x20ac2a1881d12aa 0xa9c2ec82a90bfa 0x9c419a86a48527))) (q (q (w 0x1bde2d683ff04e6 0xa4c3e188ad14a9 0x17f44158543103a 0x192c418874d0f52) (w 0x2a14154866d0bb2 0x192e07e84268527 0x29f453c82c71271 0x12b42d6466d8542)) (q (w 0x289a49cc2711123 0xea4e9c71f11aa 0x36c208831f1572 0xffc4ca8a4108f2) (w 0x116420180bb018a 0x10744e987b3132b 0x124c5234a37854e 0xa7c22c825f0dee))))) (q (q (q (q (w 0xa4c51b871d0fae 0x11561c984548def 0x26524afc95f07fd 0x28dc37b87c3054e) (w 0x289c41846f78526 0x1c7c46a86f70fb2 0x289c3d946f78526 0x274e4e98292932b)) (q (w 0x26544e9873114a9 0x1c7c46a86f7083a 0x26bc4a949958526 0xf3c502876f0d4a) (w 0x55407084870782 0x1d3444283491092 0x26be3d480e5005e 0x22341eb83e91465))) (q (q (w 0x39c0e381cb0922 0x63414180ab01d2 0x26bc40e895f087e 0xa7c51485fd1056) (w 0x1964363825f0552 0x1c74327871f0cde 0x1d2c3eb87230d7e 0x192a074c8130f4e)) (q (w 0x295c3e141c7888e 0x294a446c0e90c97 0x20ac2a18a130b46 0x1f0c38e871f12d2) (w 0x2074418825f0bfa 0x265441880e9111a 0x3a614982a90dee 0x204c320829f00d9)))) (q (q (q (w 0x11b44ca87d71062 0x97c15380e908d6 0x1b6149871f0cde 0x2a32074c2730b59) (w 0x168e38f88d5144e 0x1bde38f866f1421 0x1f5c403825f0c96 0x12fc0cf829a8c97)) (q (w 0x223640e80db092a 0x20742a186f70f86 0x1c7c4b4825f0c96 0x1f5c40385fd1056) (w 0x1ea43a688ac8c97 0x168c32588308def 0x192e149806d0552 0x19da37bc6f70f85))) (q (q (w 0x204c1f1844101fe 0x1c74327825f0dee 0x1de43a587230d7e 0x150c44640ff900e) (w 0x1c7c4b480ff103a 0x17f453d882b0f86 0x20c4403864b053e 0xaa403685a30fae)) (q (w 0x814001406d8526 0xfbc10284ed07de 0x3fe315806c8007 0x81618e8a6b0409) (w 0x1f4a07fc0ff154d 0x10bc2a685ab13f2 0x144c3e8829708b6 0x14f452c80db1482))))))))) (q (q (q (q (q (q (q (q (w 0x1ecc398878b0bb2 0xa4e15088cb0546 0x22cc3ad843f153d 0xfbc15082930e3a) (w 0x1b42de860114aa 0xa843d987310552 0xa8454680ff0546 0x282454540ff81fe)) (q (w 0x1772001c7d70006 0x1d6c38588a11522 0xc1028807089a 0x10fc53a40038fae) (w 0x1b4001829f0f86 0x2a0a102c0ff0fae 0x8143ad87110cde 0x1f0c166825f0bb2))) (q (q (w 0x1b4001829f0c82 0x2a92102c0ff0fae 0x1c7c337829384be 0x22cc3ad843f059a) (w 0x1b43eb82050e3a 0x1f0c3a68a5501fe 0x1f5c0368003053e 0xbc4403420581fe)) (q (w 0x1f5c001829f040a 0x10da001c06d01fe 0xe04380806d9176 0x9cc13886a701ff) (w 0x209c40f84a50b5a 0x17ec41689550a86 0x8162ec853d0bfe 0x9cc13883810d4d)))) (q (q (q (w 0x207c25285ad0d72 0x20b44aa8543104e 0x11643a8805f0bfe 0x81422b87a108b6) (w 0x10e2102c5d90a7a 0x1012178c403155e 0xbc422d802906a2 0x103c20685b901c2)) (q (w 0x11ac18ec0e505e3 0x168e153820509db 0x81423585fb1559 0x207a102c2a70b46) (w 0xa022d1c5430dc2 0x55c0738305058e 0x90c12084550922 0x210c50185a30b16))) (q (q (w 0x223c17d82fd07de 0x1eac3be8a2904be 0x150c456881e81cf 0x18ae3e287ad0ea2) (w 0x277c22ac4550485 0x1906514825f111e 0xa044c9818312dd 0x215c182850b058e)) (q (w 0x1244324824102ae 0x280c4a782430b16 0x142e514825f111e 0x190428582cb14d9) (w 0x10841f780e70c56 0x1eac3be82fb05fa 0x11ac18e8aac81cf 0x29fc2ff882d01ce))))) (q (q (q (q (w 0x1c74326871f0cde 0x1c8c35f87210dd6 0x39e1548003040a 0xb2612f82c90cf1) (w 0x10fc22a84030152 0x192218ec42107de 0x1eac3be894f153a 0x161a22ac29f0e9e)) (q (w 0x1152285c2450a36 0x1d3c3d5877d063a 0x226440f431d8a16 0x2a420283290dc2) (w 0x97c18e82cb050a 0x20b43158a61031a 0xa7c2fd87c50bfe 0x19bc37586bf01ce))) (q (q (w 0x1c7c39087230d8e 0xaa417e82fb040a 0x17ec00140e78006 0x150c51242058552) (w 0xc742ff882c863b 0xc762ee846b0bb6 0x11563708a5d103d 0x1152285c25f053e)) (q (w 0x168c416445584be 0xf5434681fc8c57 0x70401e858b0d0a 0x287447684b70626) (w 0x1b8440f849512fa 0x1154315818d07de 0x142c3e2882d14c2 0x1b1c4b486eb0bfe)))) (q (q (q (w 0xc7438f871d0e42 0xc15480e7040a 0x210c514885681cf 0x168c2ec41c1853e) (w 0x17fc416846d063b 0x1154285871c88ab 0x1f143a88a548a17 0x81415488150a16)) (q (w 0x2562073c00301ce 0x816059829f04be 0xa5a285c68f03f9 0x376435827301ba) (w 0xc762ff831d1059 0x1f122d1c4d911d1 0xc7618e841914c2 0x81638f866f0409))) (q (q (w 0x18ae3d687511159 0xa6c320c19f11d9 0x25a4315881f01b6 0xc7438f82050f8a) (w 0x1152102c5ff105a 0x11b41f18441070e 0x1df412f8205102a 0x39c2fd88090e9e)) (q (w 0x1f62073c0030552 0xc15480e70bf6 0x22944f58a6281cf 0x1d1c3d1881b11fa) (w 0x1c6c3ba82cd04be 0xa7c4f082058dc2 0xaa42ff85dd04be 0x100a18ec00301ce)))))) (q (q (q (q (q (w 0x1d6c0548387887e 0x1c7433788b30502 0x97c14f831d0e3e 0x208a18ec0e7059a) (w 0x206c2d5854d00a6 0x144c06d88ad052e 0x1e943a487c11482 0x1caa029c5d90a7a)) (q (w 0xb3447144558a26 0x2a416488568c57 0x10fc227840308aa 0xfbc20f464b9342) (w 0x79233cc62d0d56 0x19e237bc2b70306 0x1e6a33cc2fb05fa 0x268433c8785115a))) (q (q (w 0x14c2a4854312ce 0x17742ec85ff0b5e 0x150c456876c80a7 0x1c943ac875d0eea) (w 0x14e2ff85d900a6 0xa4a33cc0871405 0x19bc459875b087e 0xc74029871f0e3a)) (q (w 0xc15480e7059a 0x1c2c450820480a7 0x2044222890f0eb6 0x81612f829f13c2) (w 0xa4e38e88b30e81 0x81218ec4450eb5 0x8162ff829f0e36 0x17fc3a48a550f81)))) (q (q (q (w 0xc0738053040a 0x1e5c51547018552 0x113c222851f0e76 0xa9c3ad89e90d6a) (w 0x1cf452a87ba8d6b 0x20c2484725888a 0x1ab420f473d810e 0x1c9439e86ad8c1e)) (q (w 0x16bc35a87150d7e 0x14c154820507de 0xbec17e800301ce 0x1c042ec85490bba) (w 0x39c0298205157a 0x1c0414982a90006 0xda2029c0e700a6 0x1622102c0ab0306))) (q (q (w 0x91428f86710dd6 0x298c51581c10527 0x1c9652087c08e03 0x298c51582930c95) (w 0x11ac55d85d708e2 0x11542458451089e 0xa12149c9a1087e 0x161a22ac0210046)) (q (w 0x1ef2325c2450a3e 0x1034370833d0c36 0x2acc149846b1482 0x1c92149c46b0e4a) (w 0xb240f2474188d6 0xa123a4c0050126 0x12c08e81e50306 0x19943218749020a))))) (q (q (q (q (w 0x152c2a0806b0c1e 0x228415982b10bb6 0x1c44385866f0cea 0x2aec55984890eb6) (w 0x11b423582cd04be 0xa4c3a0847108e6 0x90a149c5ff09da 0x1bac0e08a290a3a)) (q (w 0x298c38887130cde 0x278444a85d70d6a 0x11c4239825f053e 0x11b43cb876b0e76) (w 0x11b41498811072e 0xaa42ff805308d6 0x1bda029c00301ce 0x19bc32688830cc6))) (q (q (w 0x19942ec871f0e3a 0x147c51586290a92 0x1e4c3b388050a12 0x113c22684450e6e) (w 0xbec166875b0b82 0x2a2412f829f13c2 0x11344da41c1853e 0xb34149c75b0b82)) (q (w 0x28ac2a48804872f 0x1cf2276c44f089a 0x13b2331c793089a 0x22b440044ed88a2) (w 0x1ee43ff86b58a86 0x1bde3ca8739100a 0xec4248473d8bb2 0x18243248a6302be)))) (q (q (q (w 0xa1405783f30c6a 0x19bc22a82fd031a 0x2a542ec825f059a 0x19bc22a84ed0e7a) (w 0x176412f82cd0e22 0x1afc331870b1142 0x1ee20afc3970e2a 0x1e5439c88050d6a)) (q (w 0x206a1d8c44d12ba 0x15242ab87c114ae 0x76c0d381c489db 0x6e415b8543048a) (w 0x19542488105003e 0x2afc31f86a30c3e 0x13b453186110c62 0xb241d886f7015e))) (q (q (w 0x57c025804f0312 0xbec17e82cd04be 0x19d4388866f0cb2 0x198c38588a10bb2) (w 0x57e1cb87150d7e 0x63414283f914f1 0x57c3b387750a2e 0xb34388866f0d8e)) (q (w 0x1ab20afc39704be 0xbec17e88050a92 0xf8c1db41898bb2 0xbec17e85af0312) (w 0x97c388866f08aa 0x62638588a10bb2 0x1db43b884a50b45 0xcc3ba88f312aa))))))) (q (q (q (q (q (q (w 0x198c0af84450312 0x228435f85d90a7a 0x1c44385871512d2 0x57e16681c1072e) (w 0x122c39b87011009 0x175c238844f089a 0x62612f829f13c2 0x220c1408a290409)) (q (w 0x19bc36d867508aa 0x1d6c38887130e16 0x278423682cd0312 0x1e4a0c4c25f053e) (w 0x23d414041a78832 0x1134059875b0383 0xa7c0d381890ece 0x194a059c2cd04be))) (q (q (w 0xfcc31a4189889a 0x1c4c36d836902de 0xadc388866f08aa 0x18fc23680af020a) (w 0xbf405a847114c6 0x1d6c3858675059a 0x12342c441db84be 0x2a8c0ed851f048a)) (q (w 0x19bc38986eb0bae 0x97c166875b0e22 0x2aec559846b0e4a 0x11ac05981890ca6) (w 0x24b2059c5ff02be 0x19943b0415f853e 0x113c28486291542 0xacc15888050306)))) (q (q (q (w 0x220c514875b0b82 0x22cc326845502be 0xb3438f871d0cde 0xa7c0d3825f13c2) (w 0x1cdc3b388948313 0x69c12f89e1121e 0x23d43ad41a7853e 0x17740d3844d02be)) (q (w 0x243c166825f0312 0x1c7445982928313 0x194a0d3c2cd0bba 0x6240d381db88d6) (w 0x4140c18a92840b 0x190c54d83e707ca 0x1ac30788450cca 0xacc388866f08aa))) (q (q (w 0x1c2c33a82b1045a 0x176c5598abb04be 0x11343ad870b1142 0x11ac2398471040a) (w 0x243c1668189034e 0xaa402980b30bfe 0x1c22029c0e70006 0x16b4139827101fe)) (q (w 0x150c3e987d1094a 0x1cc42ec89550a7a 0x1c3438e40b38faa 0x10fc22287cf0166) (w 0x2ce3ea85bd054e 0x17642a186e10fa1 0x1d6c38588a101ff 0x1f5416680b38166))))) (q (q (q (q (w 0x11b417887ce8313 0x39c072818908d6 0x14c00182a90bfe 0x1ecc53080b28313) (w 0xaa42ff87d50312 0xc02980e7059a 0x11ac5208a1e8167 0x22842ff87d501fe)) (q (w 0x1f34226875b0e16 0xaa407380530166 0x2a6430440038006 0x5bc2754053831a) (w 0x1e6452f88168167 0x23840c682830152 0x116449d866c81cf 0x25cc24a882081ff))) (q (q (w 0x1074419416f9092 0x126c1f041898006 0x39c4b981010932 0xb2c05480ff102e) (w 0x6240c68a7d0506 0xfbc3c0875304be 0x1bf447088df106a 0x20cc3ed82a10b62)) (q (w 0x6340b740e78006 0x16c437e80e708d6 0x1f6c41982a104be 0xe442c240e78006) (w 0x105c40540ff87ae 0xc41980e702df 0xc15488350bf6 0x6261668a9681cf)))) (q (q (q (w 0x55c0d3c6bf0921 0x1c6c2ff882e840b 0x8b63ed81891066 0x91429e89150389) (w 0x136400f860d0c96 0x2d4057861d07b2 0x1014405832f00a6 0x124c24c849b0152)) (q (w 0x12d414288210652 0x19bc37585f914f2 0x1c4438986c70cb2 0x20bc0c685170b82) (w 0x20cc116829f0bfe 0x1f6c07382cd0312 0xc3a987810f5e 0x1fa2029c2a904be))) (q (q (w 0x14c5218053083a 0x12840d084be816b 0x1fac2fd80b481cf 0xa6a116c0530552) (w 0x37401c424581b6 0x6d40db8343068e 0x129426c84cb0992 0x15042a187e50fc6)) (q (w 0x3763c787350a7a 0x240c22885170485 0x1c8445986eb0c96 0xbf406e85d90e3a) (w 0xa4e3c687630e66 0x23b428b894310fd 0x1b1c37087e30593 0x37439086eb12d2)))))) (q (q (q (q (q (w 0x37614985dd0e3e 0xb3c149c51f0b81 0x1fb406e87c8859f 0x8b402987e7016a) (w 0x8b61388ab081bb 0x38c07084a300fe 0x103420783450682 0x114416885c280ff)) (q (w 0x113c28e85be85e3 0xd1e16782f10c42 0x14c06e846b00fd 0x14e15480b50bfe) (w 0x1fe12f82cb1525 0x2a0205ac5410bb5 0x152c2ed40dd831a 0x2142c542a985f6))) (q (q (w 0x23ec4aa4369810e 0x25da1d8c933072f 0xf8636383b7831a 0xf9e38586470849) (w 0xfce0b481ff03c9 0x132a1fcc3e3084d 0x11d447e44558aba 0x4c00a8036891b)) (q (w 0x128e500887c8927 0x132e24185750bd5 0x89447686cb0b0d 0x13ae2a18517045e) (w 0x91a276c43f07fd 0x4a4378451d8cce 0x161c103838f0446 0xb242df85c106d2)))) (q (q (q (w 0x21fc25988f711da 0x1b1c4b488b30dd6 0x145c38f871d0e42 0x7f2164c543092a) (w 0x152e1dc851f8626 0x1b24389848b0b7d 0x1844349854b0966 0x125428b83690b0a)) (q (w 0xcc2ed84eb0292 0x150c16485d90772 0x1a1c1fb803c89d7 0x16fc189850b071e) (w 0x1b9c36388b30966 0x145c1dc84eb0dd2 0x150c16485d9092a 0x1ba4245858489d7))) (q (q (w 0x13ac25e861b12d2 0x12542a182c90bb2 0x98433b42c98a2e 0xb4c4ed448b8936) (w 0x142e2528a6889d7 0x9fa2a5c3890079 0x1b1c33784b50b4a 0x8a40b581e28b17)) (q (w 0xafc10882c48b47 0xba41d2805e8423 0x11642e785cb05ce 0xbdc02f461b94de) (w 0x31c145461d85ea 0x19260c7894c8c7f 0x1c2a1e3c3c70875 0xcb4428464b8dde))))) (q (q (q (q (w 0x1c442e04663865e 0x19b638782808ccf 0x1d52337c44d0eb5 0xd400e82c9131e) (w 0x2c2dc84d909be 0x180a343c00f001a 0x1a9a24cc4990936 0x340058687114e)) (q (w 0x26843574687801e 0x1ab60a982c08d47 0x63435ac6c50b61 0x1a9420b86a28d8b) (w 0x7cc27e46878d0e 0x3400586868d47 0x6b414d400b801e 0x152423885d8801b))) (q (q (w 0x1a1e17e89e2801f 0xb5a365c2e10579 0x179a37bc60b0cf6 0xc541b847018bea) (w 0x1c3e2fe891a8e1b 0xb6616c860b0cf5 0x11b421380f9057d 0xa4e16982928e4b)) (q (w 0x29e4398c38f0b7d 0x154c31647358a42 0x1cf62a088728e73 0x13f23a0c1f30589) (w 0xee425e47498476 0x1d46205835c8e9b 0x16fa3aac2c7057d 0x36c4604759887e)))) (q (q (q (w 0x17ac2c785e88ec3 0x5040a185dc8f17 0x15c423f85ea8287 0x10dc1e784fa8f1f) (w 0x16d62fd85b48f2b 0x176a3ccc5ef0bd1 0x165c30047a18a9a 0x1d223d4c309060a)) (q (w 0x723a4c19b047e 0x38c14e47cd8592 0x21f623b85dc90a3 0x1a8a441c56b0bcd) (w 0xa5a446c4a50ade 0x984141488f81c6 0x89c25f4895830e 0x2c38448ad8346))) (q (q (w 0x22ee10781f68e13 0x232e09e897b08c9 0x2c01b803b0829 0x23a6098811691c7) (w 0x275a47ac39b0709 0x27a418b844f089a 0x23ee45986770b7e 0x240e09f81330581)) (q (w 0x17a426c00b1099 0x2c42e405f8016 0xcfe005833e90bb 0x22d2455c00b1155) (w 0x2c46e48b58016 0x243e00589a491bb 0x26a248ac00b13e1 0x2c383491b8016)))))))) (q (q (q (q (q (q (q (w 0xee005803a8e0f 0x1da01cc00b0071 0x2c01b40778016 0x1ce0058072806f) (w 0x1d2496c00b13f1 0x2c29b40758016 0x24ee00589fa8a6f 0x247a435c00b10d5)) (q (w 0x2c50b491f8016 0x144e00585129287 0x124a231c00b08c5 0x2c30e44938016) (w 0x128e00584a28c3b 0x102005c00b0c35 0x1e1c00980150022 0xf1e1e384388c37))) (q (q (w 0x1e1e2d888651265 0x12e601280230971 0x2196135826d0e11 0x25362fe82590b41) (w 0x253e2f885770bcd 0x10940a28121141d 0x12a401c4121885a 0x2a1c267876901aa)) (q (w 0x2462267c349110a 0x4fc02f491987d2 0x19143914959874e 0xb8c172805e8c8b) (w 0x257e0fa850085cb 0x13ba4b3c0190199 0xbcc426496f8a0e 0x12dc2d2828292e7)))) (q (q (q (w 0x25ee063840292ef 0x1eb24bec1150875 0x113447c47ad8bf6 0x16dc16487ac932b) (w 0x12f23d2c98d0f4a 0x145c49547ad92d2 0x268635081b89257 0x12d24d2c5210b7d)) (q (w 0x45416149a98a1a 0x26d62fe88fe935f 0x243e146809d121d 0xa6a4e9c381086d) (w 0x170a4ebc297142a 0x5cc015445388a6 0x277e0c0828893b7 0x125c49a84b5058e))) (q (q (w 0x99c14a49e18a1a 0x25b43d2879c93c7 0x1e9600c80288f3b 0x142e1a484d50a15) (w 0x15642ed822f10b5 0x1e763ce807092db 0x59e24d81670969 0x23fa24dc33507fd)) (q (w 0x6ac14a48ff8be2 0x27c60fa84fc93d7 0xaa472c8e506b9 0x263c03849f982ea) (w 0x19ca038c79d0f62 0xb342e04673833e 0x1ec623888fc8f3b 0xa5a336c2cd0cd9))))) (q (q (q (q (w 0xa2487c267121e 0x36c4eb49fb802e 0x99c06d82989407 0x283e13782949413) (w 0x1c1a435c01310d5 0x1c400880150026 0x4400a80348e0f 0xd9201ac0710026)) (q (w 0x22ea1dfc361077e 0x8ec0bc417582ea 0x2ce10080b282f3 0x257a100c3150a95) (w 0x12a40d9454b895a 0x22ee24e89448367 0x293a4a2c49712dd 0xa84362495f8e7e))) (q (q (w 0x25be0188a3c8d8b 0x14a001c5d50005 0x6ec0294a118baa 0x15e403e857a9427) (w 0x1c4097805e8af3 0x1d7e139875e8af7 0x21da324c5110c91 0x9e4001487789d2)) (q (w 0x28460dd8a108007 0xa72509c2791425 0x4401cc039006e 0x1c42428a070026) (w 0x21ae038886a942b 0x443534a17847e 0x1a9e0388013002a 0x179250fc5730bcd)))) (q (q (q (w 0x285a512c4830ae2 0x6b414a4a2782aa 0x28ce06c840e9453 0x10dc09983a308d1) (w 0x23a51bc02d087a 0x11a21dec3bd072a 0x10f421b8133073e 0x12542594a3d877a)) (q (w 0x1c400884929487 0x291e05181168927 0x45a527c05908d1 0x294e21e84370266) (w 0x16fa52ac18d0f95 0xe641c2464b8c96 0xb44247862494b3 0xdc408080ad038e))) (q (q (w 0x1a0c1f2860702ca 0x88433c88450cbe 0xcb40b481ff07aa 0x24dc25a85850b0e) (w 0x1c5428684971256 0x191c37587110d8e 0x1b6c43988710e16 0x2b6226892f0e26)) (q (w 0x24ba080c36710e1 0x1c742f041ff8112 0x4742d942218cee 0x40e04c810287cb) (w 0x1f72247c2c90fcd 0x15343f245b380a6 0x19e61a2840c8c4b 0x291a49bc10d0585)))))) (q (q (q (q (q (w 0x15dc2f54a4782a2 0x297e070829c94bb 0x7e2445c4dd1115 0x16ea531c01b06fa) (w 0x17ec4a14a698bfe 0x4cc5234a6b80e2 0x10f444e843714db 0x1134497489d8792)) (q (w 0x87410d829094df 0xb9603882e494e7 0x29d62f38a170539 0x1c423f84811335) (w 0x1c400a8a2c9337 0x26a624b89a8945b 0x1c422d845700bd 0x21fc105827e94f3))) (q (q (w 0x1c44264a7b831e 0x17e038805e909b 0x96a017c071005d 0x1c442e425b80e2) (w 0xcfe038833e90bb 0x22d2455c0711155 0x1c446e48b580e2 0x249e038892691bb)) (q (w 0x246a48ac0711229 0x1c4503491b80e2 0x560388014940f 0x4a008c0710021) (w 0x1c4496401380e2 0x14de0388536925b 0x247a49dc0711275 0x1c44a1491f80e2)))) (q (q (q (w 0x118e03884629287 0x128a30ec0710c39 0x1c400544a380e2 0x256603889588017) (w 0x100a038c07112e5 0xdac42c49738176 0xba4173805e86d7 0xb7c16e805e85d3)) (q (w 0x7c60f8801294fb 0x187253fc517139d 0x173c2e585318a62 0x2a0e0ca82888b9f) (w 0x24fa542c5fb08c5 0x187230ac54d0c2a 0x14c42e685cb08c2 0xb9c4f64531924e))) (q (q (w 0x4341bc805e924f 0x17a4f6c439086e 0x87a544c2ed05d6 0xa622cbc5970b26) (w 0x30c1454a8b835e 0x15562aa87389523 0x13fc27d817f03ed 0x23429381f882ff)) (q (w 0x240c15f823504ea 0xe9c10b805f0266 0x124a0fbc5fb060e 0x23239cc5750aee) (w 0x22cc4e74a93842a 0x12a42538036952b 0x2a661338a28952f 0x12a4009857513e5))))) (q (q (q (q (w 0x99c4d841b5836a 0x38c263841493e7 0x19443064a9b890a 0x15bc2b684928ca3) (w 0x15be07084148adb 0x2a7600880150d35 0x1dbe42483c10edd 0x2a7e44280e1152d)) (q (w 0xdc550c34d09a1 0xa7452f8739152e 0x38c39c4aa390a2 0x2a961a6803a8e73) (w 0x742553c0d70535 0x1bd40144aab849e 0xb344ee4029880a 0x2ace20e8ab69563))) (q (q (w 0x105255ac27100e5 0x17ac39c8331154a 0x17ac2638a5e8663 0xcc6198856f04e6) (w 0x15dc50381b50e11 0x6d62f38331090a 0x6d4070827314e9 0x6d61988483090a)) (q (w 0x9cc00881b714bd 0x2a8c20581b2882b 0x13420d9c1b7053a 0x6cc2d58271154a) (w 0x12142418415036e 0x28542d587068367 0x120c0da85e30366 0x6d619881b3890a)))) (q (q (q (w 0xcc613982710e11 0x133a20ac48310d5 0x121420a44c789aa 0x3f607e8a22882b) (w 0x17aa267c0d90925 0xe8c544456b8ad6 0x17c5448a908adf 0x157c2b084928aef)) (q (w 0xf1c494843a8bc7 0xbd429985cc878f 0x1c1e0098a9c85eb 0x15460d18551097d) (w 0x1ce642d889f0b61 0xbe602d805d05f1 0x24b244fc2e5126d 0x186a49bc05f06f2))) (q (q (w 0xec4402461b883a 0x174a503c80b1006 0x18544114a1585c2 0x1fb2511c82f1036) (w 0x20cc3ed89a30d8a 0x29c44124a5f906a 0x29d628686c494e3 0x21dc3f2818d0fa5)) (q (w 0xd442064a9d896e 0x2a9654482889547 0x200255cc8ab0ba5 0x127425f4abb8c2a) (w 0x3d409a80ce957b 0x24cc41340cf81e6 0x242612f8908957f 0x1fe255fcabf1059))))))) (q (q (q (q (q (q (w 0x14c3fd4ac180a6 0x2b1609781169587 0x2a94064819700bd 0xb243fb4ac784e2) (w 0x14c3fe87f31593 0x141c4164acb9586 0x1f1a566c77f104e 0x65c10f4acf883a)) (q (w 0x2b4e20b880895a3 0x170256ac2c91055 0x27c5624ad78efe 0x2b6e47485d295b3) (w 0x1fba56ec5fd0b39 0x2b860298adf882e 0x202a32dc2670cb5 0x4543844ae394ca))) (q (q (w 0x2b9e0ce821e95cb 0x100a574c4790029 0x153440f4aeb95b2 0xd2c01d4aed904e) (w 0x2bbe206849301c2 0x2bc600a80110e11 0x18943f14af388f2 0x20ac55887e88c4b)) (q (w 0x2ac63fc88251062 0xa3257aca550fb9 0xc8403b4af784ce 0x28443ec4af99252) (w 0x128c1444afb8ff6 0x2be421b44a384ce 0x2b5440e4afd90c2 0x10e256ac8331062)))) (q (q (q (w 0x21844714aeb95d6 0xb941474aff93a6 0x20c4495882a851f 0x2c0e13382189603) (w 0x1ff2552c2671549 0x9b40664b0580a6 0x1602583c2890522 0x2c2621784fb079e)) (q (w 0x1032147c269051d 0x4c5794b0b88f6 0x2c3e13a819c961b 0x2c4613b82750e11) (w 0x7bc2804b138b5a 0x209424b8b00962b 0x2c3e1348b0e9603 0x2c5e40d854d1045))) (q (q (w 0x2c5c2a185411031 0x2c6620b8802962f 0x10dc575807b1251 0x2c6e008811695d7) (w 0x1faa58ec2530b39 0x10644034b1f831a 0x1042591c7c31643 0x8b43844b25948e)) (q (w 0x11f4208875f0926 0x2c9e551835108f2 0x124a0a9c15315b1 0xa5c14a80370362) (w 0x2ca636880728363 0x2cae21b81530875 0x16b407084ad006d 0x2c9421d4b2d8822))))) (q (q (q (q (w 0x444594805e964b 0x2cac20141118212 0x12b40f685009653 0x12b40f884fc965f) (w 0x2cc604e870883e3 0x157c50b85e30535 0x2cce16682b68bc7 0x100a59ac3c91251)) (q (w 0x54e57583c702a6 0xa22575c0e10e11 0x9cc55a4b378332 0x64c0bd81d084e7) (w 0x1d6c3f3417b84aa 0x10743e24ab58fee 0x4c3e687069673 0x1f3600886a7006a))) (q (q (w 0x8f627d823d0a01 0x188a0c8c6510321 0x8ac0f241318262 0x412159c2b70566) (w 0x92c10f4623828a 0x19461bf87948497 0xda3cac0c50805 0xc3f340a38146)) (q (w 0x14242c34b3b8fee 0x2cfe20b8800967b 0x243e1338a39121d 0x261621d806d1309) (w 0x8625a0c44d1059 0x99c57b85ad02ee 0x8f4328871882ef 0x24a403d8ad88e33)))) (q (q (q (w 0x243a5a1cb2b078e 0x243e133829513b6 0x1f320dbc1b70529 0x276e03a807700e6) (w 0x160627d823d0b01 0x200a5a2c96d10b1 0xb6c31f4b47889a 0x7d41624b4984d2)) (q (w 0x2d3631784f09697 0x1f625a0cb411009 0x2c5c0444b1f963e 0x1a041d8869a969f) (w 0xca457e846b003a 0x25542a088be803b 0x22fe13b85ac8d03 0x2bf62b485f71639))) (q (q (w 0x271a58ec2751695 0x10d427c49c784ea 0x25f401c44358b56 0x1f4a21ac5ab086a) (w 0x8f400a44f99392 0x1672328c06d0ca2 0x29322cec3c1079e 0x93410f497d879e)) (q (w 0x6744be801503d2 0x138c02f8a7d0036 0x1b408683570666 0xd5e59383210876) (w 0x7a4106859d0029 0xccc02f82e5057a 0x1b4086835704d2 0xd5e59383210876)))))) (q (q (q (q (q (w 0x165c2cec1e915d1 0x6c0ce833300be 0x167402f459789c6 0x165c13482bd0666) (w 0x165c1998a7c8b2f 0x1b421d8357021a 0x92a1abcb270642 0x1804183424b83d2)) (q (w 0xe5c3c1459784aa 0xaf21cbc8251056 0x165c0f4824b161e 0x165c199805e8b2f) (w 0x165e0868479002a 0x165c2cec2bb0b59 0x10ec03683570646 0xd5e23d8b270642))) (q (q (w 0x20944158507072d 0xc8c2ce85d2872f 0x2c9c190843b06ae 0x1b447487a886af) (w 0x10ec00c8923025a 0x11ec59383570642 0x10ec0368ada825b 0xc8400c8357025a)) (q (w 0x14343fa412d964e 0xc84096843686af 0x125c413412d964e 0x16764c6812c8b2f) (w 0xccc53e824b00bd 0x139419185ad161e 0x434036812d15d2 0x92e59383210876)))) (q (q (q (w 0x522bfc3cf0afd 0x862491c47908fa 0x243e4878059019a 0x104406d8acb04ce) (w 0x640a984e509b2 0x1944096831f0036 0x167459383210646 0x23a2096c47b0496)) (q (w 0x10ec03685ad0576 0x4b421b41538ba6 0x64190832302a6 0x7ac162412d964e) (w 0x9dc384415384ea 0x248a0a9c1530422 0xc8c096842f047a 0x29f416041eb964e))) (q (q (w 0xaee19a8b268497 0x4fc09c847b0f51 0x4b41d182bb08d2 0xb9e1738866863f) (w 0xe8c2fe88ab060d 0x21745938923049a 0x20ca126c12d063e 0x11ac5038417072e)) (q (w 0x11ec12682bb0652 0x93626f81eb83d6 0xc1218fc5fb123d 0x4e409f8903046a) (w 0xb9c42e432188d2 0x1d9456542e78642 0x11a402c813d027e 0x104424982e7063e))))) (q (q (q (q (w 0xaec1a884e509b2 0x93423d847908fa 0x7ac09684310746 0x95c53e821e825b) (w 0x7bc4e3819d03d7 0x4b4551419d94fa 0x93630e8288825b 0xb9e00a81130879)) (q (w 0xc8640e88bb1049 0x189a191c05d149d 0x60e0c182610342 0x13ea1a8c21114f1) (w 0x1a8a1cbc37f0abe 0x44516442f8ac2 0x18760ec82bc8b3b 0x29e409f839908d1))) (q (q (w 0x218410882bf087a 0xd9c21b4627822a 0x1d961a083268d47 0x16023d4ca79080d) (w 0xe0419384fb079a 0x219e13b89ae8b03 0x10e2474c1130025 0x84c15e490394f2)) (q (w 0x13d4125421385ba 0x29f447544f58876 0xa8415287b4923f 0xb3412f82b08f6b) (w 0x1ea606487a88563 0x1c8201bc0d3006d 0x30420340d38db6 0x25f61a0803a9247)))) (q (q (q (w 0x40421b40e181c2 0x18bc459892f087e 0x26be0c689a88203 0xb1c278826f0c39) (w 0x26a449a850d15ea 0x237c459862f00a6 0xcf44df461d8a9a 0x1c744e088ba940f)) (q (w 0x153430e89c18d9a 0x67c14a461d9332 0x1f8a516c6cd127e 0x1874526c7d114ea) (w 0x19f230ecb191332 0x1e841dc81491426 0x23ee13d88fa9427 0x1c324e0c54d1381))) (q (q (w 0x1a2c34a805100ca 0x81c09482010d0a 0x24bc49a8871071e 0x18bc54e89a911ee) (w 0x15344e088df1166 0x29341f789990842 0x281c25e46959332 0x72c20e801e9383)) (q (w 0x1834334861f0492 0x1e7c2c189e90c52 0x1b1429085230e86 0x22f445686fd1166) (w 0xa842d8870310c6 0x1a2c01e401f831a 0x1f9400f87d28397 0x266430e86951032)))))))))) (q (w 0x228450988ba803f 0x1c0c37d81a310c6 0xa842d888d30e72 0x209c3ec8aed0fd6) (w 0x7c3be87ab103e 0x3f 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,92367500042293),(4,15089733908562725355524),(5,1153060607526346949),(6,11745435798),(7,210015244656719),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,42207857223898392751795614838162735250),(15,42208100630149028768132118371432915065),(19,106663500726409),(20,959374484850278546),(21,94569275629730),(22,14228742341),(23,11275534473),(26,1035941175671111782),(27,106663500783767),(28,106664574599314),(29,109414427410578),(30,1459212463857246274),(32,873787398353469464),(40,15089778950057228369924),(41,139650057699387),(42,25569468472),(43,563016480049299512),(47,13691617436),(53,14942214005766452543494),(54,120960977551519),(55,563016481123303480),(56,139104127639741),(57,106663500832914),(58,106664373272722),(59,113812473921682),(63,11363577187812560371741),(68,209465488818270),(69,88521290514584),(70,1080961229026328744),(71,131955422773452),(81,106663500800151),(82,128658296758419),(86,2535581008154745324392071835992068),(89,1342132618984276011),(90,1720444884228071486),(91,10182981046451145187346),(101,139104932954299),(102,954848893111279762),(103,7822230219308483625096),(105,3137899),(110,1333096279584350225),(112,13355991191),(115,1612349146650714147),(116,1851539),(120,10738671764),(126,15121510078609214046209153087049875460),(127,1657386792661917765),(128,15385584476995955048555),(129,10404224894390134603803),(136,589330793994154389098380648603),(144,3858156880637391879129872562009310750438457350),(149,130869614444426742494085140),(150,129758010237125),(152,17181155483),(161,210015244001311),(169,106665178669210),(175,93090424327064095132295193),(178,1342104578082299938),(179,195720317820963),(183,139652204839033),(184,130869835760325128897200163),(186,102266259726501),(187,12148080788),(188,102266125508775),(189,806239452397854856),(191,71939794188730202393526444),(193,124825391345871549815398435),(196,563016477834649641),(200,1541591888941272553707278082113540),(205,1035923583082487970),(206,596758434229799107406576591016),(210,1324083581899038754),(211,1932095923363119136),(216,927848187812888722),(217,17114652895),(218,2089191),(219,15503605935),(220,1513271052884099148),(224,14056689230934203318292),(227,12765570287405265018909),(229,1837514832556367938),(237,116554608574488),(238,470968576149796767899684002923542193684484),(245,72846488413821338616414372),(248,8781713157804248031390),(251,76473745636648622996545704),(254,179225630400578),(255,4686036005155968368732),(256,178126521458757),(258,1932132757136965712),(264,102816283992218),(265,130304678707373),(268,815249400364548244),(272,38387453497865138430525490),(275,10920972421984172711972),(278,1433763),(286,1062978719843958959),(289,500914421684394344904658361086213282119684),(290,1360025),(291,1369121227842879528),(293,112162736783514),(294,1139522868058931364),(301,1148549312122773662),(313,13020586143),(327,918837140468826260),(329,1711436585461260333),(340,1720444884227678255),(344,11585118262331840045098),(345,6369414459848786694579663816376346),(348,4686036005156035477596),(349,128107803222213),(356,69827377897575),(359,1711436585461309485),(364,307032101584110996091390001156),(370,112162871140533),(371,67103463590368790980288686),(372,139101912670395),(376,208915598368797),(378,1153060609002479789),(380,1135019818724311220),(398,1711436583984914485),(399,139104932954331),(400,108208011494538636239503430),(401,138553297895597),(408,1589427),(413,16980582641),(415,16980517083),(419,117279824591127128993562628),(424,8154447286008555126938),(427,1053944575775580218),(436,202317723713553),(437,145655974592827369775372087065332959723524),(451,14295400541),(453,7343049350197241128486661276581930),(459,8892393622247847977167),(471,210015244394575),(472,572019282264440900),(475,1603343596931948585),(478,16107839691),(479,127557241962632),(483,1053963273782206618),(492,14647012050793696116740),(496,1896077572711030825),(498,144292685089085652270550895188233391587332),(499,14056842373115293614154),(502,1801489334609272867),(505,1342130966160039973),(508,12765570287955625025562),(522,140202699243687),(535,8892393622247847714991),(538,581900433232630628610278383778),(553,1711436583582269469),(554,8892389116999288766630),(561,140754468823253),(581,229253677752355),(582,1720444883556851791),(583,8855247873140889280564),(585,113261375897751),(588,1751954682080706564),(589,14765695171),(593,117111680049316),(604,23891640325),(611,132507124949145),(613,17114652879),(615,113261375856791),(629,208915598319661),(630,14295793757),(634,71637525772793750327091354),(636,115461049606098145554186280),(645,16175161575),(649,14765695129),(650,50516668086735676796662677470999511064),(654,1765437995051483176),(655,179225630400581),(664,1153060609002741941),(666,138554573168874),(667,8781708649255543390371),(677,1062978718233223331),(680,13208350698567593484329),(682,117572721930475793989894150),(691,1148557009375445199),(693,140203505017054),(694,1076489519061254295),(695,121509256863925),(699,918833841732681881),(700,1144046262788374758),(701,112161730027669),(703,9372026984762365960366),(704,5152326321881675633144492010799299),(709,15532644931812305838116),(715,138554169589859),(718,1117005968963780728),(719,9445818460807802511536),(721,1342104577746755623),(724,237501088940082),(729,1144016572014460980),(730,16980582632),(733,140754200436905),(738,210564866080828),(743,1153060609002799285),(753,132507192090782),(764,1603340847884443689),(769,14351864145614343290884),(770,563016481458847800),(771,14499438098204019703812),(772,1769969080590188548),(773,14794631044877875544068),(774,14610163604140780027908),(775,14794640053176776130566),(776,15089787958356128956422),(777,4612194985665668808784),(778,572015983461122086),(779,19932323896),(780,3547445),(781,927837191354384505),(783,3252489),(784,14315015698961427202052),(785,10404369016175146000402),(786,8634112153374935605300),(787,9298158932675964321939),(788,14942204997467551956996),(789,1711436585461309493),(790,14351918195407746891782),(791,3416427),(792,14610172612439680614406),(793,233103042428978),(794,231453774987314),(795,132503768998048),(796,3252501),(798,3514649),(799,959370086871089305),(800,1612380484343308391),(802,3137883),(803,3383643),(804,195720250826797),(805,4612172461069388365874),(806,3416379),(807,3416411),(808,71335294344912241560207555),(809,122060018450456),(810,3252519),(812,3449129),(813,16980025492),(814,3186987),(815,3219755),(817,1724175665335251888982071854546948),(819,230905831325756),(822,37782916625420250870333460),(823,1711436583582261301),(825,1044962122310475815),(826,3383611),(827,229254751731762),(828,1818831),(830,23576378033472625478598662),(832,4685981960860928294960),(833,3219787),(835,210015244214303),(836,3252549),(838,3187015),(840,3252551),(843,3318091),(845,1144020968852832382),(849,122060556427339),(850,1116999371088609400),(851,1135020367473262716),(852,3449173),(854,1004406083547381919),(855,954869784503271508),(856,1603350193733214249),(858,544994935116857380),(859,93095405637018588191014948),(860,1071985919098699949),(863,3514721),(864,8670987648569087393987),(866,544994935116832809),(867,3449189),(868,3481957),(869,139100771729578),(871,197370860912702),(872,1071986469458256035),(874,3383659),(875,8744815157811736830106),(877,3481963),(879,3187055),(880,2040039),(882,10805797016),(885,3481969),(886,1153060609002922172),(887,227055728476210),(888,188181697009966716149051817988),(889,117110136438931),(890,14295793821),(891,188185324230183448801647394820),(892,11363757331797856657449),(895,1071983720075411625),(896,17114800366),(899,1144027566728003710),(900,13020446866),(902,12175256455500821782597),(903,139104395690153),(908,5152326321881675633144492078096586),(909,4612194957624632320041),(914,856711333598889031927612530770),(916,3121511),(918,8781713157805590323373),(920,1711436585125912645),(922,14021128846211247677481),(924,544996034964029478),(926,1630372891680661546),(928,1058448728716075162),(930,66499000662538279307149458),(932,71335294362929935181734050),(934,13208364209366475989071),(936,1004417079267483784),(938,102816283836477),(940,208922041360492),(941,1711436584052023349),(943,147),(944,1532057),(946,124258371535043),(948,1071984270166769859),(951,8523355142587185389704),(953,959381083598143624),(955,15772180658),(957,15772065955),(959,131957099831405),(961,195720318378052),(963,544997684500004920),(965,140203907686622),(967,140203504918735),(970,120960574529689),(972,140204713058526),(974,1711436585125765173),(976,1720444883825385534),(978,878300893853974677),(980,8080633278769701159069),(982,1896075923175522374),(984,210015244574799),(986,810731503931039785),(998,628949711139081997844359790750),(1051,117111143178393),(1052,117111143178387),(1053,1044962120431984809),(1054,1622169),(1055,1071986469458452675),(1056,3121509),(1057,11363460092572981239833),(1058,14462598659850004201478),(1059,1582191371073917402547305542893572),(1060,1892574),(1061,1148538865957069002),(1062,139104127639708),(1063,2761035),(1064,11946737823),(1065,37782326334113491792052260),(1066,1458275),(1067,14499483139698522718212),(1068,1582216129875072045039775274549252),(1069,196819964190758),(1070,139103053766828),(1071,15772475570),(1072,999920078253678739),(1073,3481959),(1074,13020602547),(1075,986391685037899923),(1076,8191345281054270775475),(1077,113261375971486),(1078,1630363545428901930),(1079,3121515),(1080,1630371791967707210),(1081,1630365194897940522),(1082,1071985917487964323),(1083,1603407919570575428),(1084,2711877),(1085,13135225823437870047300),(1086,1720444882751307807),(1087,195720318345252),(1088,3383655),(1089,140754603040999),(1090,1892502),(1091,140754468831413),(1092,140204713017525),(1093,127008760996006),(1094,1062978720179380399),(1095,1458335),(1096,15772041379),(1097,140204713017564),(1098,1387139475112747028),(1099,3088681),(1100,195719982514212),(1101,208915598630972),(1102,77077839544019370745839802),(1103,66196215737755668879589533),(1104,3383679),(1105,4686017992406457630776),(1106,32644797429120939409686569),(1107,2072825),(1108,4464364296557258113044),(1109,16980213949),(1111,1482902),(1112,210015244476478),(1113,3416445),(1114,16980517077),(1115,120960574922947),(1116,129207314800794),(1117,1612358492768493638),(1118,3481897),(1119,15168135315),(1120,1532054),(1121,140753662976160),(1122,115464148474436799410159646),(1123,1603350194404778020),(1124,16980074650),(1125,66801195250985285234892936),(1126,2039977),(1127,70730351788226115544768659),(1128,544992184458739750),(1129,572023680512278584),(1130,3449209),(1131,14765695181),(1132,17114800369),(1133,127558852591779),(1134,139104396091548),(1135,3416421),(1136,3416373),(1137,122058811130002),(1138,108206535583824275447799906),(1139,16712081639),(1140,8080601748624037404827),(1141,12617998490),(1142,1612358493171146790),(1143,196819494158374),(1144,196819964190790),(1145,1612358493171146822),(1146,1067481768373346498),(1147,23891599365),(1148,1711436585461702748),(1149,567611759402302390665724437346007442915332),(1150,1720444883556876367),(1151,140204712886453),(1152,986391134678106259),(1153,999919528095088794),(1154,23892639749),(1155,8781713157803040268458),(1156,11585118262331840045082),(1157,12550840484),(1158,103365838446752),(1159,64079746962663132638675090),(1160,27918278712),(1161,14899863702),(1162,132507057873052),(1163,128651249950725),(1164,14647124667723489001476),(1165,139103053717676),(1166,1153024870512320663),(1167,13691740314),(1168,140754468700317),(1169,990909029164687507),(1170,140749300826173),(1171,1139539910891815085),(1172,128656686538949),(1173,563012082405703748),(1174,8892402629447102578844),(1175,208915598762076),(1176,17114833118),(1177,195720653922372),(1178,208915598762044),(1179,72846562340430665466871964),(1180,1925283),(1181,72846562340430663319314588),(1182,208915598770261),(1183,1612358492768493606),(1184,12617949348),(1185,140754468823259),(1186,1630365194897940554),(1187,210563725279268),(1188,1053968769662468258),(1189,70730351788226115544826010),(1190,9335137998565172445353),(1191,140204712976559),(1192,3969705527225974520862308460256260747385946116),(1193,1071983720075411619),(1194,1720444884228071518),(1195,1612420071593664610),(1196,130306960498860),(1197,114362363740231),(1198,119860995530845),(1199,569483248557709473859642834972),(1200,128658297348243),(1201,109411956125732189210689610),(1202,10738671752),(1203,954870333856481429),(1204,3449191),(1205,3137895),(1206,1720571878760570927),(1207,2089281327771039405301756061679620),(1208,195728975347780),(1209,120960574496915),(1210,12617998506),(1211,107605761446326966176481300),(1212,1851579),(1213,120960574726297),(1214,13355991186),(1215,4685981958111276711986),(1216,1818695),(1217,140204713033950),(1218,8117553791813754970268),(1219,959370086871089299),(1220,851249057170686008),(1221,1851573),(1222,2040049),(1223,2089209),(1224,17114800350),(1225,11363464597822077575204),(1226,1711436585461702741),(1227,116560313409685),(1228,15705358435),(1229,9408956492909703970936),(1230,17181958303),(1231,140754468700347),(1232,1765472632016846924),(1233,1144042956669296749),(1234,208915598639181),(1235,15637594249),(1236,195721459228708),(1237,13355938164155175510058),(1238,131957302050973),(1239,1603350194001715241),(1240,15503605929),(1241,107606351922296704683245572),(1242,139104395952309),(1243,8670987641972017627331),(1244,116558434082900),(1245,17114710235),(1246,86321931649160),(1247,1622111),(1248,1612349146651181151),(1249,103366643851434),(1250,210021687222382),(1251,129205234262179),(1252,1720444883825385566),(1253,1720444883825385563),(1254,16711999657),(1255,208915598770267),(1256,92919471218838),(1257,1058467972988494019),(1258,140754468831419),(1259,126455515512982),(1260,4686036006805235810396),(1261,76776087785532469634416786),(1262,1711436585461702716),(1263,103366241173541),(1264,14021128877004351840363),(1265,1482918),(1266,92919471218836),(1267,1711436584051974173),(1268,208915598319645),(1269,11946762403),(1270,8670969634721742938284),(1271,1657454962584436784),(1272,8781713157805590405283),(1273,15503630505),(1274,15503679657),(1275,8633891473697612832933),(1276,94569476980901),(1277,810737553594581141),(1278,122606352302232),(1279,1144034160576274525),(1280,117110136520861),(1281,126455515512985),(1282,127558315794568),(1284,12148064409),(1285,117111075815572),(1286,208915598368813),(1287,1532070),(1288,98964569808937),(1290,139104060407995),(1291,131405465313438),(1292,37726237701609613682603340368872850858710633857028),(1293,1878054926186668085),(1294,202317723713613),(1295,140754603040943),(1296,1703910586891928834940339568640004),(1297,76775645036653097337471014),(1298,140754603040975),(1299,1076482920313839767),(1300,11946811561),(1301,21103076649220553042591711637287256068),(1302,1873595310044700775),(1303,228706942304350),(1304,12212086874558538317828),(1305,14899470489),(1306,15121652085187000624538223610226065412),(1307,1135029166586626245),(1308,1458329),(1309,1144041864204927194),(1310,9298239999120672194769),(1311,1878054926790713394),(1312,1818777),(1313,195720318345284),(1314,64379764447928394629660708),(1315,102265051635863),(1316,14351949740946371952644),(1317,11274616856),(1320,122060421251162),(1321,8191340768108593004690),(1322,837761893560393765),(1323,1892505),(1324,1053963822665654466),(1325,98966248038452),(1326,140203236507823),(1327,628949711434247903126825713762),(1328,1253471),(1329,7637866384454172639403),(1330,139654620758101),(1331,119860995498074),(1332,16712081577),(1333,139104932946139),(1334,121508518387863),(1335,208915598762069),(1336,9150639029325103300719),(1337,130304276013204),(1339,136355146301539),(1340,121510733455532),(1341,107605761603952953134563373),(1342,13691756731),(1343,208915598811227),(1344,1333096278779002897),(1345,846776247694729379),(1346,139104932946133),(1347,132507124949218),(1348,13691756725),(1349,127005539770518),(1350,116559507824680),(1351,16644816981),(1352,846776247694631065),(1353,1080961229026295973),(1354,229256563884123),(1355,127008827957394),(1356,12148138153),(1357,1148549312122511519),(1359,1892579),(1360,1071983720075387046),(1361,15638184133),(1362,13691691172),(1363,11141374105),(1364,136354072313941),(1365,788222854663798920),(1366,138553364283416),(1367,98966449619093),(1368,940910601334190783687191593080),(1369,126458736353382),(1370,114856808138313647308800092),(1371,126458736197656),(1372,139104060408012),(1373,69521056619344413252550694),(1374,1612349146919657510),(1375,13135216819544397938756),(1376,9372062984418702459000),(1377,9372080998817211940988),(1378,837756402512601234),(1379,959378882963988629),(1380,8855274894738653503546),(1381,76776087785532469097693352),(1382,138554573144173),(1383,139648178307193),(1384,71333560148283137287602339),(1385,138552693194873),(1386,9372081032906099441784),(1387,1711499815500619836),(1388,102265185853589),(1390,9335137999664952508592),(1391,116560715784250),(1392,9371900854832117121145),(1393,139654621462654),(1394,986394983572717723),(1395,584364524697841972512619298978),(1397,13020446871),(1398,9298212981914779746415),(1399,999894785660797079),(1400,113261375930526),(1401,1004423125105131678),(1402,837768498012176421),(1403,12148048020),(1404,1053953926456688786),(1405,9297996781647626756220),(1406,1148550411970019503),(1407,8670969634721742938274),(1408,76171477301774759427276868),(1409,99517077930132),(1410,1144016572014461054),(1411,7822266263499604983960),(1412,42207857228854686786719680753169031342),(1413,17114554566),(1414,1004423127252713630),(1415,102816351060133),(1416,13020651699),(1417,15168192699),(1418,8707921672961711890605),(1419,1080992568865448047),(1420,128657088520298),(1421,7600896323567142273179),(1422,129205166956698),(1423,1135006073419169829),(1424,136353669906457),(1425,136353670168696),(1426,8117553791814560333980),(1428,990912328840593594),(1429,990912328102264981),(1430,129205905408178),(1431,1062978718233108643),(1432,106663500767381),(1433,94905288791508336031121434),(1434,131407344656581),(1435,846776247694762153),(1436,138548666663033),(1437,8855274923878597517424),(1438,13577366650333441122352),(1439,126458065264742),(1440,1135039061720694877),(1441,8634067138823836876949),(1442,4259929638372363518329334689455885696635027460),(1443,1053958869426716765),(1444,117110539198617),(1446,15385080012813586153514),(1447,14057499976735543779422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471879,get4 s2471879 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471879 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x164c124c12d07fd 0x7e19f801e8c3b 0x1a5654483a50259 0xab44b7831910d9) (w 0xc6c0fe426584ca 0x19da456c3b90637 0x1a4417f88ad04ca 0xc403586310cfe)) (q (w 0x5241dc862f0346 0x1eac13389e084cb 0x153439c88d304ca 0x1bf446f88f71166) (w 0x1e8438188631176 0xcfc2d886fb1142 0x237c45989e084cb 0x27861338a2d12df))) (q (q (w 0x24fc0df89a91559 0x13ca503c46b054a 0x7f43198319055a 0x19fc34882ff115a) (w 0xcc0a4806b0c62 0x1a0c34742ad8772 0x26ac18c81fd06e2 0xee4156822b10da)) (q (w 0x2ab4244892e855b 0xbfe23582a51166 0x1b0c36486d50559 0x1c7445d87a1140e) (w 0x266421082ff0d9a 0x20dc56942ad8a9a 0x26a425b87c50652 0x185438f81bf0d8e)))) (q (q (q (w 0x6fe152854d0bb2 0x6fc15689e10f55 0x2664132833f1332 0x1b344c088ba837f) (w 0x11ac2a687d90202 0x28c43864265867e 0xe3c10381290766 0x26a443b893510e2)) (q (w 0x22cc38f86c703fe 0xab62ec871d0c5e 0x22ec156833f0fb1 0x9942ec871f12d2) (w 0x15340df872f0f12 0x1c320dfc01f0842 0x11cc2aa4265876a 0x188434e826510e2))) (q (q (w 0x81c1c7812900a2 0x26a443b892f126a 0x1e6c46f88b30c5e 0x2ada17fc73f0eda) (w 0xdc623585b1054a 0x2cfc22c861d0a61 0xdc437e82ff103e 0x28ac16b42ff8842)) (q (w 0x19ec2ec85dd0aa6 0x20dc3de42d78c16 0x16c41fb82a51002 0x4a416b871f11aa) (w 0x24d40c58329071e 0x22cc4d48877125e 0x1db43cd827911be 0x99c51c41298e7e))))) (q (q (q (q (w 0x16c415287bd05af 0xcfc40f438f8dfa 0x1f4417f838f0252 0x12ca094c01f037e) (w 0x13020dfc32f0a42 0xbfe00381a103fa 0x4b21c7c20f13f1 0x26921dcc32912e2)) (q (w 0x10743df43f7889e 0x237c1dc88370913 0x1a5431f44f38dfa 0xa943df8267106e) (w 0x2c6427987d30b62 0x7e4cc801f0252 0x27b2094c2d508a5 0xa8406e445390ba))) (q (q (w 0xc426044f38f1a 0x1cc452145318066 0x154e45988df0a42 0x216a2aac1ef00bd) (w 0x1e4a0d1c1a30ab2 0x12ac360461d882e 0xd043af81b08cf7 0x194a0d8c267068a)) (q (w 0x194e2358417083a 0x176c112822f0385 0x4342aa41c3844e 0x9a4112c2bf057a) (w 0x1a7c0dc422785ca 0x1a3e1788a2a8aab 0x10740f98a030f71 0x1f7c2fc8505120e)))) (q (q (q (w 0x1fbc29e8a7d044e 0x1bec45085dd0d1e 0x22cc2a988df0d62 0x234c2ab85b10dfa) (w 0x1d52113c7670e6e 0x10fc35785c3022a 0xea42a585ab0956 0x14a41bc83df126e)) (q (w 0x1fbc113805b00ba 0xee435885dd0d1e 0x237c45985531142 0x1bf437d853d0aae) (w 0x1d9c24a85b111a6 0x28ac2ee42278e6e 0x228435882f111fa 0x1bec46f88b30aa6))) (q (q (w 0xb5c3dc46958dfa 0x89c15082a50fbe 0x194c00f84171012 0xb0a113ca8d0c3a) (w 0xeb425e461d8866 0x2cfc19f8226875b 0x7bc30e84fe844f 0xb9413483ff14f2)) (q (w 0x175e2eb89c085cb 0x248c20381111589 0x29e2088c43913a6 0x1b44573419d833a) (w 0x6744f6825703de 0xb9653e846b05ca 0x89653e826f0449 0x25f230ec41d0f6d)))))) (q (q (q (q (q (w 0x194e20289bf0182 0x194a34fc41d0f09 0x11ac0888a790da2 0x2542088c5db0a7a) (w 0x13cc3ee86b113d2 0x176c08880531586 0x237c47b88bd1166 0x1c0c43185310dfa)) (q (w 0x218c11285d7092a 0x125400f82270e06 0x16441834111825a 0x4b453e82e50b1e) (w 0x10341a080408baf 0x20dc3798405158e 0xa942eb85b30083 0x11ac08885b10542))) (q (q (w 0x446096801f044e 0xa940208a410f69 0x44438f88d50b62 0x106096822708d6) (w 0x10420e8a410f65 0x15ec201404188d6 0x1042958a791206 0x10600f822708d6)) (q (w 0xf7c19c84570751 0x103a088c52906f2 0x157c2b08035123a 0xb9453e858f0b22) (w 0xb96096846b0222 0x257c0e181810945 0xa940fd85bf0a42 0xffc3de805f087e)))) (q (q (q (w 0x14c17888370dea 0x207c09682e50fe6 0x1bf4459847308e2 0x1bec4508703117a) (w 0x44402087d106e2 0x1002020c01f044e 0x29e4481857b1546 0x44423580410a56)) (q (w 0x1452020c01f044e 0x18720fdc6690c3e 0x1ddc38442e58d2a 0x10143798267158e) (w 0x6741ff4371825a 0x7ec306419d8222 0xb944f480e50c52 0x22f445985530d62))) (q (q (w 0x14c437e88df11ee 0x1c0c43181a3092a 0x2bd43ee8ac30542 0x1c0c45e84f3033a) (w 0x1f720fdc0530b06 0x16c415087b50ec2 0x4b41b8805303f6 0x7c11381110082)) (q (w 0x20dc20e87b28083 0x14c0ce87ca83f7 0x89c096804103f6 0x10743de4041803e) (w 0xb96096883703f7 0xb94029819d0fe5 0x7c113812d0082 0x32606484028083))))) (q (q (q (q (w 0x43427a419d94f2 0x1f7436287ca85cb 0x29e4282849505ca 0x1fca1b8c19d00a6) (w 0x674029837105ca 0x104295891514f2 0x10600f82270222 0x10422c85270491)) (q (w 0x1d9200fc01f044e 0x2b42020c4ab0702 0x29e44f6422783da 0x1006420893c86e3) (w 0xad20dfc521037e 0x19d407c82ff03ca 0x1c44385843912d2 0x46c17882d108d2))) (q (q (w 0xad632f84e910ae 0xbfe35885230801 0x211431886910569 0x156436781a2856b) (w 0x1a9215ac495056a 0x16742b081f10ebe 0x2a3c020847d08f2 0x100600f812d100e)) (q (w 0x1a92251c77b11c5 0x29e40608257044e 0x2a2402083ff080a 0x7c09684010222) (w 0x100613b8626844f 0x152c4e3837914f9 0x6e40a1849089e7 0x9d429b4143908a)))) (q (q (q (w 0x7cc00844f5895a 0x189c45c82c508fa 0x104352811504ee 0x4b402987f909e6) (w 0xc82113c01f044e 0x40420686cd067a 0x11ac40e88250a9a 0x25ac19044f39062)) (q (w 0x1e9c3a582ad0bb2 0x13cc40e88250a9a 0x10844188227055b 0x11641ff4227803e) (w 0x13ce20c87c28643 0x2112113c33f044d 0x1c4442b89690346 0x11cc49e81bf05fe))) (q (q (w 0x11ac481880708e2 0x12543d387790e96 0x1456086811b0a0a 0x50a0a0c1410921) (w 0x1afc35081a311fa 0x1c5442b89691142 0x6fc17f87110e16 0x1d2c403893d089a)) (q (w 0x141424a87a70ef2 0x1f5c41885150236 0x29e41724143903a 0x14ac48a85290286) (w 0xab400f82270b06 0x50e00f88310842 0x6fc17f8a2b0569 0x1d2c403847108e6))))))) (q (q (q (q (q (q (w 0x20c424a87a70ef2 0x14a15ac46b0ff2 0x1fe43eb82b5033a 0xbb418742b58236) (w 0x124447e81b885cb 0x215c45086bf0d42 0x6fc17f870b0e2a 0x6fe24a893d089a)) (q (w 0x55c0df819d100d 0x46c15a805305ca 0x160c29589150a52 0x1f5c40e87a70e96) (w 0x89c2ca85930a0a 0x7c0a187f91062 0x7c2108831055a 0x227c02f401f867e))) (q (q (w 0x10bc173411b84d2 0x50e2558381072e 0x87a0abc3790a95 0x24b20cec19303da) (w 0x12ac1c0832712ae 0x4c2b081f0837f 0x188210fc4ad072e 0x1dc1c2422789d6)) (q (w 0x192442084ea855b 0x7e271801e856b 0xaca172ca0d0d1d 0x3457942ed830e) (w 0x43422d843a85ff 0x27aa0dfc381037e 0xe44292430f84e2 0x22ac3874397896e)))) (q (q (q (w 0x14563af8708885f 0x258445f4525861e 0x152e36a86c28a6f 0x1bba0f4c1e90579) (w 0x7cc433454d84be 0x87e10f87070d36 0x21844e989c70d35 0x454597869a8ac3)) (q (w 0x7c571458f8866 0x164e5a48ace8b23 0x165600f88330b22 0xb0a2ebc01f14c9) (w 0x163c34d8193161e 0x7bc0a1886703d6 0x297a0a1c2dd0a56 0x115c0a1819389c6))) (q (q (w 0x12542eb880b14f2 0x50e2ca801f1042 0x29f434d852902ad 0x64c430856113a6) (w 0x208424a85950286 0x29cc0964143803e 0x10743e38837018e 0x7c0298a791066)) (q (w 0x55c4bd8ace82af 0x1ff4419805302af 0x138c00f85910286 0x64e45a816e8287) (w 0x50e00f88330286 0x6fc23c847d043d 0x29f4381812d10c6 0x1b1408885b10a0a))))) (q (q (q (q (w 0x164c3f68a5f0542 0x208424a88330b22 0x44600f87db0286 0x1ff4029815715c5) (w 0x44600f88330222 0x4420a1c097016d 0x64c419411189c6 0x202200fc111003e)) (q (w 0xa2a088c8050592 0x2aaa09ac135026e 0x15bc31f41378352 0x1f020abc83712f6) (w 0xb2459c4193883a 0x99c0ab41a983f6 0xd04009803a82af 0x11e4208800d0022))) (q (q (w 0x290406d8965029e 0xd20dfc193007e 0x36c23c847d001a 0x1a9a01ac2c91566) (w 0x36c23c847d001a 0x2b540df80351482 0x6fc0d4801f09ce 0xd600f8ad509ce)) (q (w 0x17020d4c157159d 0xdc20dfc8b311f6 0x3438341eb8d72 0x290406d847908fa) (w 0x2b3c01a801f09ce 0xd600f8ad5006a 0x251210fc08f06b9 0x66455243718d46)))) (q (q (q (w 0x26f22b0c45d10ba 0x15842e9884d0186 0x2c1a2b7c2ef007e 0x116442e845f0332) (w 0x1b5c08d458f85de 0xe04384411b821a 0x14bc08d80bd1656 0xbbc2e9852d109a)) (q (w 0x163c0ca865b017b 0xa4413580bc8237 0x163c08d82ef0512 0xd400f84e70ade) (w 0xd040528708817b 0xe941cd835d0876 0x6640ca805f0742 0xb4192835c8237))) (q (q (w 0xa244c28865077a 0xfc4bd811b1216 0xbbc2b085d3135a 0x46e0e6811a8737) (w 0x9ac0668af907fd 0xa24148826d130a 0x174c4d6811b1216 0xbbc05e839b0b1e)) (q (w 0x2f601a801f09ce 0x2012066c4591641 0xee4472411b882e 0x16141e984950a86) (w 0x1c8436389690dd6 0x25a449f41cd8e3e 0xe6e22c811a84db 0x58c07b80c50235)))))) (q (q (q (q (q (w 0xfc1cd85d3109a 0x2cac18189e48237 0x1c422e83790b96 0x46e08d82e11156) (w 0x9d4096821300bd 0xce419a8b43003a 0x25cc20183ff018a 0x46c20b880508b2)) (q (w 0x7600f84e7006a 0xbfa08dc11500ed 0x259406d8a4102c2 0x67400f84e7007e) (w 0xd442e852f04aa 0xd217fc01f09ce 0x1d42181c2ff0ba6 0x23c21d8439005a))) (q (q (w 0x3d4062812f1172 0x2134016c16301ee 0xfc17f83030a5a 0x3de00f84e7006a) (w 0x4b41d483531649 0xbcc038845d06f2 0xd407b82e11156 0x7340ed89c880e3)) (q (w 0x3de2a188030a0e 0x76e22c812f882e 0x3940ed83ff025d 0x74038812d007e) (w 0x4be00f84e7006a 0x86c440864103a1 0xee429c86c304aa 0x105c07b83ff0672)))) (q (q (q (w 0x125401f80e503b6 0xd400e8071025e 0x2cfa00ec01f09ce 0x291c079407188b2) (w 0xbcc1bc843b1656 0x2cfa072c2e11156 0x3de096807107fe 0x14b4426845f0059)) (q (w 0x3de01f80f7005b 0x100c1ff87611685 0x3dc03884171002 0x7c2738035003a) (w 0x22e40068010803b 0x3cc07a899702c2 0x9540ce86a501aa 0x116422e885d1156))) (q (q (w 0x174a038c041007e 0x2f4096807101ca 0x742738035007e 0xd401f802d003e) (w 0x28ba016c01f09ce 0x29844e440719436 0x141c2a1803f039a 0xb4412881d09ce)) (q (w 0x7600f801d1056 0x21742e38255060d 0x1f7415187b6805b 0x23c1e184fa81cb) (w 0x105c4dc40f7877a 0xffa0cec459025f 0x740ce812f0576 0x74591819d806a))))) (q (q (q (q (w 0x2ae41bc8b2a83a3 0x76e22c8407142a 0x74601a812d03a2 0x2abc0e689c50871) (w 0x150c1ff840306b2 0x117c0e6c419100e 0xd40e88505109a 0x20ac00e87c3017a)) (q (w 0x7460ce881d003e 0x1c3410dc6970cd1 0x141c06681cc8577 0x20ac3e181d1104a) (w 0x2f400e819d103a 0x2b8c00ec035003e 0x2f601a812d03b6 0x151c42d82230b0d))) (q (q (w 0x2b3a066c8630dd6 0x117c20b880b0f2a 0x20cc01a80bd109a 0x116412440bd803a) (w 0x7401a8a651016 0x14e41378212833b 0x100c1ff83a51686 0x29944058459033a)) (q (w 0x7c00e8035017a 0x7e02c87a8803b 0x194201ac45b0191 0x101205ec4ab0702) (w 0x2b64203409f813e 0x1d627a80748193 0x252a0cec47b0bd1 0x209a0e6cb1b002a)))) (q (q (q (w 0x10c41a841d1968e 0x84e23d878a83b7 0x72111c2a10df1 0x15a42f342138426) (w 0x7ae1bf81ea8493 0x10e2179c7ad0e21 0xe6421e40c98192 0xc0e200807285ff)) (q (w 0x16b21a8c03f12b5 0x238c48184ad02f6 0x15cc24980df02a2 0x2c2c02083551376) (w 0xc120bdc40f1546 0x19e40bd425584aa 0x5ee00e821309ce 0x252a1a9c5eb0039))) (q (q (w 0x103c5858a470682 0x1e4064845b08ae 0x19e400e83530afa 0x84c0bd8535025a) (w 0x5ee249840e8193 0x4bc1aac4cf081d 0x10e40a8840e86b3 0xd4c2b983588737)) (q (w 0xd6633c80c9003a 0x25a425e8351025d 0x2d041b881d086a3 0x1b6438885bf087e) (w 0x14f45668a3d06a2 0x3242738353167e 0xd6429a812d1332 0x86c12343518426)))))))) (q (q (q (q (q (q (q (w 0x3241a88ad28437 0x12f419e8b0a8193 0xd4e24e896286a3 0x22721acc3451615) (w 0x1e42be4371879a 0x6644a043a980f6 0x100606f84928773 0x32400e85f10339)) (q (w 0xdec08b843c8193 0x91a0cec07b0032 0x91e1d581df0576 0x7215dc3c90709) (w 0x80c12343ab9376 0x1b6c463835310e6 0xe3438887130d8e 0x16144188b0111f2))) (q (q (w 0x209429f85070b0e 0x52c18242479056 0x604163829115b2 0x1c4c4638ab113ba) (w 0x21c436c86db0d8e 0x10fc21c843706ce 0x1b9c2c38241048e 0x1fe40dd84210202)) (q (w 0x20ac41285070a7e 0xd4400e414b9062 0x16fc3888969092a 0x84c4158517087e) (w 0x20c41d5853d103a 0x15cc2ce839b0192 0x7406483ab0ae2 0x72123c01d1262)))) (q (q (q (w 0x139c123814b1262 0x326064881d0426 0x52e21b8a6d0879 0x1fb2109c5670b39) (w 0x12ac59842478c4a 0x99c0bb85ad052e 0x137c06441778ef6 0xd4656487fc8523)) (q (w 0x103c1c6c0e30361 0x1dc10f439b881a 0xa4456540778076 0xe9c29d421f8736) (w 0x20b42a188348523 0xeae59d882e8737 0x264406484e5043d 0x22ac016421f8192))) (q (q (w 0x23d2016c45d063e 0xf1418f85fb1286 0x103c0a5840d064a 0x10f2064c0c9043e) (w 0x29410fc0190576 0xc7e06485b8814b 0x1032088c1111015 0xaca070c40f01c2)) (q (w 0x8744ac44318126 0x137e1c4870c899f 0x99227ac07d14c5 0x12b449d42658712) (w 0x151e25489528a5b 0x60a2b0c25f1665 0x15cc03a41838942 0x128622d879480eb))))) (q (q (q (q (w 0x15422b3c25f0cd9 0xd143b74551893a 0x163e13c8a108adf 0x1f320fbc5c903ed) (w 0x9c03b4591802a 0x164e25c89b280ef 0x32a121c3690485 0x99c12641f783ee)) (q (w 0x165601f80f2849b 0x21fa0dfc023037d 0x23a2e4c51b031e 0xd443fd43a18742) (w 0x187e2fb85e88baf 0x17dc30f82491335 0xa4619182908c4b 0x1d425583810a05))) (q (q (w 0xb9a03ac57303e6 0x120418182e78702 0xc0e0898b1d00f2 0x1d413b81150e81) (w 0x3a64b080e880eb 0xb02240c4810bd1 0x2c2451b42c18866 0xe0438c8581047a)) (q (w 0x4460888800847b 0x1d603a83030025 0xe3a281cb170bbd 0x7042e1458193ee) (w 0xb061608b148383 0x2c322efc26f1451 0x10e2313c47908fa 0x33a320c43d14b2)))) (q (q (q (w 0x269c16b80db0ebe 0x23a067c0db0b72 0xd8e1b18361073a 0x22421cec5df0c4d) (w 0x14340e8427584ea 0x124a0e8c5c30b82 0x14343f2449381c6 0x194605c87088c93)) (q (w 0x94612881ad03ad 0x17fc12c84e10b41 0xe9c1e8867b0af2 0xb4234839f0746) (w 0xd2c21e8437021a 0xc3c435870906f6 0x1d7c507839d0bbe 0x267a016c8c101c6))) (q (q (w 0x1ef20fbc5fb03ee 0x10643e387bf0c2a 0x17fc08880e108d6 0x8ec16286e5061a) (w 0xe40cd8777046e 0x67c3af897902fa 0x7dc1378a39141e 0x1e7c42c402d805a)) (q (w 0x16fa01cc7430ee2 0x16429d40e1969e 0x8f4148898500b6 0x276c3bb84ab0702) (w 0x7de2c8875f045a 0x1f8c3f6848f0fd5 0x29ac4c681f6847b 0xb418f847d08f2)))))) (q (q (q (q (q (w 0xe7c02d874483ef 0xd041ae83bd011e 0x1d7c017822d13b6 0x23342dc812d019e) (w 0x263445385910a6a 0xc7c23e847903ee 0x38c577402d805a 0x7de23d8990819f)) (q (w 0x1ec173402d805a 0xb243e0429180f2 0x175c3f942c58f7a 0x9de13b890085cf) (w 0x1f12186c49d09e1 0x285c26442c5858a 0x14bc2e9431f899a 0xdee2d6845310d2))) (q (q (w 0x117c42681ef0581 0xb0622e82e910ba 0x34e27780d30bb5 0x45443082ff119d) (w 0xf2c1e784c885d3 0xe762e285d885ff 0xc821d1c6e10059 0x4b42dc400b8016)) (q (w 0x4400a802687a3 0x10f4255811a88d3 0x11fc2b8837f03d6 0x7ae36388c68237) (w 0x73223fc5051485 0x29742ba84c3154e 0x83c16141cd8bd6 0x83e134828f05c6)))) (q (q (q (w 0xe14320805b148d 0xf1c1ff405b8296 0x23c1a1835a8587 0x123e1ff845700ee) (w 0xcd4013803b06c5 0xee1748027891e 0xba6412850d1061 0x1ca247c1610609)) (q (w 0x1f62261c4a70952 0xada264c7eb0d8a 0x17c423142b78c46 0xd1e3168346899b) (w 0x15c41bf88750235 0x1386181859c8237 0xd7e273802f06bd 0xd6c1ae803f09cd))) (q (q (w 0xd0e1a1832689e3 0x14be100887909bd 0x17aa29dc62f0619 0x11ec21b83ff166a) (w 0x4c234835c8af3 0xc1212dca5d04b6 0x92c53e8161041a 0x15d4047825b0226)) (q (w 0x96e22b8a790bd6 0x17ac137823f0529 0x15f42f5446988f6 0x13c22d0c47b0b23) (w 0x16842f583cd0786 0x96c234898f08f6 0x212212dc57908f6 0x14dc01443c388f6))))) (q (q (q (q (w 0xea12dc25b0786 0x2cd42ba843d11d2 0x283a01dca5d0bd6 0x9bc2d684af02fa) (w 0x96c19a812d0076 0x15e422c853508f6 0x96e08982108077 0x13c621b86791251)) (q (w 0xd9c47c886f10e1 0x44c21c843d087e 0x17ac29e85750b3a 0x263c418882b14ba) (w 0x1b6c29788708a6f 0x125c47c892b0e26 0x5600a80768af3 0x11ec41b86790c35))) (q (q (w 0x29e417181e904b6 0x1de01d826907fe 0x10dc1c283c90bd5 0x238a0f4c339066a) (w 0x83c1478115032e 0xce40f48a7907fa 0xec23d8077066a 0xf54276857880ef)) (q (w 0x14fc08086e70b0a 0xc844188537103a 0x141c23d83ef0842 0x263c03b88251056) (w 0x45622c84f08203 0x20c40f4843f1255 0x20ac0808329022a 0x11ec4c7885500ee)))) (q (q (q (w 0x9ca01dc03b04d2 0x294c26185ad0686 0xffc219847b0076 0x7340134077813e) (w 0x116c156819d0052 0x10f401d83ff08ae 0x151a013c47b00ee 0x6c1c282bb078a)) (q (w 0x9c10f85ea813f 0x10f41ff8457013e 0x103a013c47b00ee 0x1de01d847b0296) (w 0x27e1e283250c81 0x1dc1de843306b6 0xec23d80270192 0x2cd4529402787fe))) (q (q (w 0xf0c2f580e90752 0x9e013803b08f6 0x294c08b809f0819 0x11ec2f583a9014a) (w 0x115c01d8027003e 0xa7200fc3c307fe 0x15d425384c500b6 0x1de13385ad0bd6)) (q (w 0x2cd41d480a514a5 0x7c03b83390bd6 0x7e013803b08f6 0x10141b280ef081d) (w 0x15cc2f540278192 0x5203bc01f0077 0x7c08d80750606 0x1ec1bf8a52802b))))))) (q (q (q (q (q (q (w 0x1d4047802680eb 0x15ac22c8457002a 0x11ec1ff8077003e 0x100420740158052) (w 0x11ec03b80150cf2 0x9e39488ee802b 0x16fa014c8f1103d 0x207428b849505e6)) (q (w 0x7c02084a280ef 0x5441c801508f6 0x238c01d8012802b 0x11ec00a8335003e) (w 0x10449c80728083 0x5600a8335003e 0x11ec00a811b00e9 0xec0084015803e))) (q (q (w 0x7c33c840f01be 0x1e22008c47b002a 0x94200ac78d01ba 0x8ec15e401f807e) (w 0x1d604f843c8083 0x4623d861f0021 0x2c2c207834100b5 0xec234807d08f6)) (q (w 0x1204109403b88f6 0x171c0f784fe80b7 0x23e1bf884b08a6 0x9da04fc2c106f5) (w 0x2c7404f807309ee 0x23c2f240738226 0x1cc2f5408f8ae2 0x1ce047859d0522)))) (q (q (q (w 0x5ec0088a33025d 0x23e1ac847b0076 0x190204fc3cd0819 0xd342ce80a58226) (w 0xd142c840df869e 0x1ce206807301be 0x11ec03985ef00b5 0x167202dc08f0076)) (q (w 0xd9c21e8113013e 0x11ec2f5853d10e2 0x29bc38986db0076 0x23c403805b1062) (w 0x1ce04788250022 0xec039878f09c1 0x214202dc05b011e 0x28cc27940739536))) (q (q (w 0xec2ce8011100e 0x260a01dc08f08f6 0x16c23d803b06e2 0x14f403b882a8077) (w 0xec418844d1376 0xcf40478011100e 0x103404786250692 0xc32008c1f708f6)) (q (w 0x1cb42cd403b83b2 0x15044a2405b8a56 0x23e077841280ef 0x37e3fc85670fd1) (w 0xa0a074c3e3102d 0x3be15182630156 0xa22080c24f03ad 0x654135811585de))))) (q (q (q (q (w 0x76008801c822f 0x2b5208dc4830819 0x27920a5c111082e 0x30e061816382c6) (w 0x174a08dc3450235 0x138c1ed83a1073e 0x5ee199836106ba 0x5ec02f81990499)) (q (w 0xbbc08b87090682 0xfc07980b90186 0x4dc00940c381b6 0x25f441e4117832a) (w 0x3cc05c8117026f 0x36c4e88161007e 0x1394241814a82f7 0x5ec50284e309ba))) (q (q (w 0x36c01f80f3018e 0x36c48940c38186 0xd04471414b8186 0x30c0a581170826) (w 0x3cc4e880b902c2 0x202205cc0db007e 0x30e4ae88150882 0x59c10181bd0321)) (q (w 0x222a08bc87f0b0e 0x2cdc02f414b835e 0x20d41cd85d882cf 0x2054286880e82f7) (w 0x6764d188348323 0x27610c809d121d 0x20520dec9ff1069 0x21220e6c83508da)))) (q (q (q (w 0x162c33341e988d6 0x80e23e840c83ef 0x83e3cb80110f5d 0x84e1b6854f09dd) (w 0x87e2058155063d 0x936405844d1069 0x2bc2127c5fd0dd9 0x21342e940138026)) (q (w 0x96e457805284a3 0x9fc092820b05b1 0x2674009420b8506 0x1c92135ca1f144a) (w 0x28141b142738c8e 0x9de1a484d91092 0x8ce2ec82330bb9 0xa2624284830025))) (q (q (w 0x2882147c0d91109 0x1444a827f024a 0x8340464125830e 0x8362528454811b) (w 0x9fe2b285630025 0x20d2084c1090875 0xe9c1ff429d8b7e 0x28045448166855b)) (q (w 0xab61d282ac82cf 0xc7a15dc5411055 0x4bc59142c185fe 0xb6619a835a825f) (w 0x273a171c49f147d 0xbfe22282f387ce 0x207a045c1350115 0x11cc1a3413582f6)))))) (q (q (q (q (q (w 0xc0e53e82be82f7 0xae205fc0bf0e11 0x146c08b42b988da 0x7740b241178b92) (w 0xdcc283868110e6 0xecc1ec86610d32 0xfe421283690132 0x1c84327862f0dd6)) (q (w 0x14c42ec816d0e3a 0x23b42a188f30c6a 0xcbc012896907c6 0x2a2a04cc495065a) (w 0xcac42b41dd9076 0xeb42c2431f8c0e 0xd0441e43218a8a 0xcbe3228426864b))) (q (q (w 0x28e43af8271026d 0x1f241518a4a826f 0xcce28687d284e3 0x1a5c035847704c9) (w 0x78e1da81e30cca 0x1c22074c0e91015 0x178c56e40a7814e 0x2002180c30102c2)) (q (w 0x1ffa1a3c80d07c6 0x35c4eb434f88da 0xdb41b543598026 0xdb620a857e86d7) (w 0xdc62b885730025 0xe8a162c2c50f8d 0xd343b4400b8016 0x129c254870886f7)))) (q (q (q (w 0x15ea1c2c5ab130e 0xffc20183c70672 0xfac0e343a194f2 0x180c028816508de) (w 0x1a14345865d0c5a 0x35606a8a9682cb 0xea603380690ab5 0x229c06d88c11595)) (q (w 0xeb637088cd04f2 0x263c1d682d70fcd 0xae622282b8875b 0x17a1dec0c715ed) (w 0xc241838139042e 0xeb43e04139874e 0x4d60e68134842f 0x46200bc0170231))) (q (q (w 0x24438440198032 0x28605087088123 0x1c2205dc0bb0e11 0x42c384410f821e) (w 0x30606087088217 0x2a4208cc26f0e81 0x1274109430984ce 0xf0e1988b2c8427)) (q (w 0x45a190c4950641 0x5542b6404f809e 0x129c2548b30822f 0x12cc0c3831e878b) (w 0xa0a18fc609096a 0x2d12141c263015e 0xbc13b43c78aa6 0xd4445387fa84ef))))) (q (q (q (q (w 0x1b844c787f3131a 0xd4456f87f886a3 0x83402d8178879b 0xf9e0c384b680b7) (w 0xfe647e85570e99 0x6605181510031 0x5e00c8151002d 0x6626a83dd0b31)) (q (w 0xba2051c50d0f7d 0x1f141528151931a 0x2b321fecacd0fb2 0xa94200c2e9131a) (w 0xff61fe80a30666 0xa840a8441385ae 0x1f6420987eb02a3 0x14344014413959a))) (q (q (w 0xccc0a88648882b 0x20620a8c413159a 0x1434291879f078e 0xff416b81508667) (w 0x36406a82c082a3 0x2baa06ac411081a 0xd4206cc27f06f6 0x54402b437b80a6)) (q (w 0x26343bf43fd8b7a 0x10ce28688188827 0x236c44280e301b1 0x28a06cc4d50692) (w 0x9fc3bf841d098e 0xa3c05144538efe 0xba2147c453083a 0x16f43bf828f11ce)))) (q (q (q (w 0x279a219c433051f 0x2bf4144444b8896 0xc2a229c77f0a0a 0x16c41638705040a) (w 0x166c271815107fa 0xf4c14482530ad2 0x17dc282846b08a6 0x440c884450efe)) (q (w 0x187c3bf41918b7a 0x1d841ab41918322 0x19244f483330d0e 0x105c051841502ae) (w 0x22cc1478917083a 0x6440ce84330f62 0x218c45085310b7a 0x266437e87030df6))) (q (q (w 0x4a0c8c433051e 0x7c502819d829e 0x81601f8a4112ca 0x54420e84e30146) (w 0x16f43bf81910b62 0x54605d80f28147 0x16f4051841305d1 0x130411884bc8147)) (q (w 0x8c61a082d88323 0x94e144867906a9 0x12cc2df832909d9 0x2baa147c8df1166) (w 0x12944bc42d9894e 0xc2e2528b1285d3 0xcce416873d104d 0x10c21aac419042d))))))))) (q (q (q (q (q (q (q (q (w 0x29fa1abc0b7000a 0x10d457f43fd9166 0x207a209c9791272 0x1ddc20944158736) (w 0x5dc59d441384de 0x10c6008882f119a 0x89620984570449 0x14fc41344138862)) (q (w 0x2082218c81f105a 0x136458b853f131e 0x10cc4c788288867 0x20ba219c4d9162e) (w 0x10cc26c8b17131e 0x10d64a782888867 0x114e4088541101d 0xa2a219c4330b71))) (q (q (w 0x265441a44558182 0x11a641488a7105e 0x205c21f83d107fd 0x202c29a8a7f125e) (w 0x20bc23488a7106a 0x11bc50c43d19052 0x1364016881701d2 0x202c12680ad0b72)) (q (w 0x141c3d787530f02 0x802056c835092e 0x2b41f7852f02ca 0x77c59e858507aa) (w 0xc541c4890b06a2 0x21ec0c081850316 0x251445388351352 0x23343ed850710e6)))) (q (q (q (w 0x1e04414882f0866 0x1c4436387af0ea6 0x191c38986db0dd6 0x1c42056c3d10e16) (w 0x20a441783d107c2 0x1f6a056c0ad0fda 0xe0a056c0ad119a 0x3a627e85010792)) (q (w 0x77e4c681770159 0x7ae53f81eb0e21 0x6340f5898d105d 0xe0e01688171042) (w 0x1fb41c188a71069 0xe0e37087db03be 0x1c4c3ce822506a1 0x231c0f586c9102e))) (q (q (w 0x20843ed818d0a2e 0x2634056882f0dc2 0x77e0ef87ed0706 0x2b40ef8a851069) (w 0x2042056c383131a 0xb2440641df88da 0x7360ef846d039a 0x4d41d880990e3d)) (q (w 0x20b44138815103e 0x30c0888acd01c2 0x136401688a7039a 0xf920efc0ad0b72) (w 0x62c18c83b3012a 0xfec2138425143a 0x1bac44c802901ce 0x25a431a80990c9e))))) (q (q (q (q (w 0x1c7439086c70d52 0x4d41f184950e3e 0x20b440a881f082a 0x182204ac74f0fb2) (w 0x24e49583fb0126 0x24c1c4832d06e5 0x15240a288450d06 0x1aa42ec85dd0466)) (q (w 0x16fc38588a10e22 0x191c049c4270a2e 0x1db42df82f30e16 0xd1c406873f0f36) (w 0xd5401682c90a2e 0x7340ef84e9012a 0xb445381110186 0x25605685b909b2))) (q (q (w 0x3a204cc4190589 0x1fc200dc01b095a 0x3a63e787e10b1e 0x4ec0848381014d) (w 0x170c41a40a7827e 0x340ce4109837a 0x1f6c1a2803f12ca 0x44652080db107a)) (q (w 0x1f1c0ab87ed0542 0x16c420b841d1016 0x1d843e3413b9066 0x1ff4419813f883a) (w 0x145c45987ed0f3a 0x20bc09d86fd106a 0x6740d48832833b 0x674126829c833b)))) (q (q (q (w 0x145c09d86fd1166 0xaca09dc82f106a 0x135c00e419d8596 0x6a63bb80c0803b) (w 0x6f619a87a50809 0x44056c8cd0159 0x936459866e83bf 0x22cc16683870b85)) (q (w 0x74a14ec24d0f26 0x2f400e80bb0356 0xb2e33082b2803b 0x743cb84231232) (w 0x10fc3d1867704b2 0x141405185170962 0x22cc3ce85c3126a 0x1e4c3ab87270c9a))) (q (q (w 0x88c3c485af049a 0x11414281870302 0x2a414082a30f0a 0x2384166825f053a) (w 0x1ebc5348002803b 0xb243d74223931e 0x1e8c459862a849b 0x7600e87a70446)) (q (w 0x22cc2de80c30eb5 0x85c0af87d48447 0x13f210bc4d309b6 0x17fc269805b80b6) (w 0x74440284a50aba 0xa9c3ce85050c56 0xb445982cd0b7a 0x157402d42818446)))))) (q (q (q (q (q (w 0xa9c3ce81d10a0a 0x18ac10b82cd0b7a 0x88c01682811166 0x16e12f82cd11c2) (w 0x85e2de8b410eb5 0x16f402d84a503a1 0x85c111802d059a 0x85c2ff88b30c56)) (q (w 0x41202dc8b30c56 0x104c40841d180ce 0xb343158ad71136 0xac210bc05b1166) (w 0x41403382fd03ca 0x190c15989390122 0x61c314860b0cca 0x74326825f0046))) (q (q (w 0x13a41c989e91136 0x170c21f80bd09d6 0x22cc3ce8505059a 0x16c470825f0d6e) (w 0x28c16685c3087e 0x1f3a048c8b30f3a 0xa141ab829f0b76 0x2384166825f1326)) (q (w 0x1f3a05ec3ef0c9a 0x18ec05e818d14d2 0x18a430585ff0cca 0x7427580910e76) (w 0x27a444d821700b6 0x13a416685c30726 0x16e459879d0146 0x77a048c31d1021)))) (q (q (q (w 0x16f408440bd80b6 0x2f402d88b3059a 0x236428b809080b7 0x16c459879d017a) (w 0x1de43a5884680b7 0x2f61f982b08123 0xac448481d10165 0x2bc33b8105028a)) (q (w 0x1e74326825f07ea 0x22cc09482cd0b86 0x19941ab82b30892 0x182c31486430c76) (w 0x193412f84eb0916 0x1e741c98021003a 0x22cc16685c3024e 0x13a447082cd050a))) (q (q (w 0x97c459879d0146 0x1de424c8226815f 0x19dc05782a30156 0x844c9805b003a) (w 0x170c093879d0726 0x97c16682851166 0x13ac305405b91c2 0x1e741c9801d0c76)) (q (w 0x2be45982cd0b86 0x25c05780eb016d 0x844c9805b07ea 0xa1445985c3024e) (w 0x16e470825f059a 0x2f204bc41d0f75 0x26c0828067028a 0x193412f89350566))))) (q (q (q (q (w 0x18a4332860b0c86 0x170c1c9801d0046 0x22cc3ce8209059a 0x5a4211806780b6) (w 0x16c32682b11212 0x26e45982cd0b86 0xada057c8b305e1 0x26c033800502d2)) (q (w 0x182c25886430cee 0x1e742e182090726 0x22cc166825f1136 0x16c011801d0c9a) (w 0xeec0fe4005815e 0x16e07381a111de 0xa2033c0c10805 0x1042014c83515da))) (q (q (w 0xd34268840d022e 0xcd4202409b894a 0x217c04d8864815f 0x20400a81c9033e) (w 0x1c0c45e81bb010a 0x13643d340158b62 0x1e4a00ac0150137 0x1e143c6841702ae)) (q (w 0x26c059c2a50542 0x185c06e4015802a 0x2de3d382a10137 0x16641ca88ab049d) (w 0x12942ae852709f6 0x37600a85fd017b 0x22f41b486730391 0x2042d887030dd6)))) (q (q (q (w 0x1e8c00a84a5010a 0x262c3c640dd81ba 0x37625280dd0542 0x5406e85b50f4d) (w 0x16c444b8a8081bb 0x21404081c481d7 0x4c400b4105831a 0x741748790802f)) (q (w 0x8340cf81050cae 0x1e3406e87ab002a 0x1e440cf8a0e820b 0x1b9c32c801d038a) (w 0x63404280810dd2 0x163406e87ab0f1a 0x21c08287a30a2e 0x7606e87ab010a))) (q (q (w 0x10743c981570f09 0x16e43d380dd882e 0x162200ac015003a 0x10cc04280870a0e) (w 0x10c03080390b06 0x114032804700c6 0x41637087a6803b 0xf84374410981ba)) (q (w 0x1e8c2198589022f 0x18401c8085010e 0x19402380630086 0x14344738015008a) (w 0x18c02180610072 0x1e340228065008e 0x72093c0150212 0x10c0308039022e))))))) (q (q (q (q (q (q (w 0x114032804700c6 0x1e8c00a81090f1a 0x2dc09387ab0676 0x282200ac1090f1a) (w 0xff4373401d82e6 0x21404385170b1a 0x26343d185d5041e 0x11c00a895f049a)) (q (w 0x18c02280650086 0xe64c687a300c2 0x17e43c885050195 0x67c4f1878d0006) (w 0x25a436381bb11da 0x1e8c2a183690dd2 0x257c01c87ab0676 0x1940218047002a))) (q (q (w 0x560308063008a 0x5401cc98f0f5d 0x5404d87a6802b 0x26e1338114810f) (w 0xbbc13389df1501 0x1e9c30b80870f1a 0x6243c84087802a 0x67c50487610f1a)) (q (w 0x16c438188bd0392 0x543d380870f56 0xa3205bc0850102 0xa6406880ed0152) (w 0x1e440c4878d04ce 0x3ac0c08083141e 0x7240cf87050c7a 0x1eac2d88703117a)))) (q (q (q (w 0x20400a87a7010e 0x2cc05b8785010a 0xcc200ac0150f4e 0x28e434f40818936) (w 0x21637a81bc8107 0x106c3c98087866a 0xcc406e83250f0a 0x42c02f40838106)) (q (w 0x2de04181048167 0x32e04188a70f4d 0x11c05b82c912bd 0x18c02280650086) (w 0x29a43d1404380c2 0x1e2404187a70086 0xe406587ab002a 0x204a00ac0830f4e))) (q (q (w 0x2f201cc8110676 0x125c40e882509aa 0x10e2fe833b092a 0x1f0c054830101e1) (w 0x201c293815f050a 0x97c16385fd08c6 0xf7c19d82e10ff2 0x97c377866b1156)) (q (w 0xe41f182e10ff2 0x118c4038583067e 0x634021833b0bfa 0x1f5c271894c8073) (w 0x149c19d83df0072 0x221c3f485cd1156 0xe6293833b0bfa 0x43c083837700bd))))) (q (q (q (q (w 0x29fa021c1f503de 0x1dac3be8775004e 0xcc00885ed0be6 0x17ec3be40278062) (w 0x9e01387810592 0x9e01385ff0ee9 0x1de4018803311a1 0x4dc3ae4031804e)) (q (w 0x9c3bc80310546 0x1d9c0ab875c8063 0x9c3bc8417083a 0x1d72013c0310ec6) (w 0xa22018c137083a 0x1de2019c5e90492 0x9c2db80318062 0x9c370876c804f))) (q (q (w 0x13741a480d4804f 0x77446d82d8808b 0x11e1a484dd0296 0x2ba013c0270061) (w 0x24a018c865018e 0x1c2c450864712aa 0xf8c28b82f30b7e 0x18600a80270892)) (q (w 0x232018c0310c7d 0x8541824063846a 0x20e271835a80cb 0x215a046c0150c41) (w 0x543064093802a 0x14600a80508153 0x182a057c0150c51 0x5403540b7802a)))) (q (q (q (w 0x54307406b804e 0x5430840bd804e 0x9c31640cb804e 0x5431840d1802a) (w 0x5442240d5804e 0x9c30140dd804e 0x3b601383d881d7 0x3c601380151469)) (q (w 0x28aa004c0270011 0x90a082c015004e 0x9c5244107804e 0x45601389188213) (w 0x45e01380150241 0x3f6013801501f9 0x1bda090c015037d 0x9c1724127802a))) (q (q (w 0x543784129802a 0x52e00a820a8263 0x57e01380150cc5 0x5a6013801502f5) (w 0x13a092c0150249 0x540f1404f802a 0x9c1e3417b804e 0x5433e4189802a)) (q (w 0x9c18f41bf804e 0x9c1b541c5802a 0x540b241c9802a 0x540484027804e) (w 0x45422380a8802b 0x722048c42d0852 0x29c02f4165838e 0xafc1088379163a)))))) (q (q (q (q (q (w 0xaec41240a78226 0x76c08982c2838f 0x1ee588807b014a 0x5540ed80a700d9) (w 0x240a03dc07b1622 0x1ee089807b02a6 0x1ab2052c0a30b7d 0x29e40f78b15043a)) (q (w 0xa441c084ab00da 0x1d4101406d80f6 0x1b408980790c4e 0xa5411d858080db) (w 0x9a416d89411386 0x1ee0ca890a80eb 0x1402053c433038d 0x11844554153895a))) (q (q (w 0x3720aac8930b9a 0x95c18341c78d06 0x72646e85d11236 0x21320e8c4a70685) (w 0x121a0edc5c70f2a 0x1a4406a41dd8d5a 0x13542b1821e83bf 0x78e5438849110a)) (q (w 0x79606a86550349 0x4f609e82f70515 0x205416486e11019 0x2042101c0ad114e) (w 0x23aa101c203131a 0x80a00bc8c1002e 0xf6c1b24203931e 0x8540eb42098672)))) (q (q (q (w 0xdc0a841d583aa 0xcd40ea81ab02a3 0xfc104805f077e 0x35e06b89d08357) (w 0x6ac00981ad0201 0x9c1004101807e 0xd4c1868a1d0b0e 0x77c0fe40278a7e)) (q (w 0xa840c688a8835b 0x11640f6801a83ab 0x72a00dc4611236 0x98413184b70012) (w 0x11f416040098b4a 0x22aa0e5c8490692 0x1284594825106f2 0x3140b141d788b2))) (q (q (w 0x77e266805282c7 0x7b605d83411195 0x10140798335006d 0x118400d80f703da) (w 0x94446b88aa81e7 0x3cc255815083db 0x58c42681ed0036 0xa9c0eb81df007e)) (q (w 0x5461a589b681e7 0x234c15085950f95 0xdc44287f30a86 0x118c0ed84030036) (w 0x1fc42368a850ff2 0xde26687fd03ae 0x31405d801b03d9 0xc9423181db006e))))) (q (q (q (q (w 0x6e07987dd0fee 0x3dc0ee808f06b9 0xd042558151080a 0x2c4415e4037866a) (w 0x118422c81ef006e 0x6c50a82e11236 0x6e23181db099a 0x86201bc1730335)) (q (w 0x99c06383bd003a 0x1d844c78ac2803b 0x2a92047c8cd003a 0x115c4fe82eb00ca) (w 0x1d41ff80c914f2 0x14d42dc812d006a 0x4a01ac177011e 0x19657281191172))) (q (q (w 0xb740be80410335 0x25e4020c3a1141e 0xd4561826f044a 0x2b2a01ac8cd131e) (w 0x23b40cf8a0f13c6 0x207c09a871f12d2 0x20d44668035105a 0xf425b4035931e)) (q (w 0xd4047827680eb 0x155201ac035139a 0xd2047c3af01a2 0x259c4a44035931a) (w 0x31e08782be8177 0x263c04ac8cd0129 0x5a01ac98d006a 0x289a005c00b05c2)))) (q (q (q (w 0x17a450788c1079e 0x26200bc7010bea 0x1cfc03040998b7a 0x11b404c83ad0592) (w 0x2b41f7802d0406 0x292016c6e1131a 0x6fa030c4330112 0x8cc3d88427028a)) (q (w 0x11b445086470bba 0xb64c7802c8113 0x221a04cc4f90fa1 0x7c00940f38bfa) (w 0xdbc013401f8356 0x792013c3530426 0x3de24a88ef0322 0x100c19c80bf00bd))) (q (q (w 0x80c55440bf87fe 0x9241448798821f 0x3fc098412d8bde 0x1d843dd40ff8b0e) (w 0x43c3ff4131883a 0x35e0b080d6821f 0x40200fc4e3003d 0x94a080c16301ae)) (q (w 0x205c09ac0db001a 0x40426e880d0592 0x58c06b801f1022 0xa8c3e787bb021e) (w 0x80c40987e10542 0x12541fc8188803f 0x406372863681af 0x80c40980b9012d)))))))) (q (q (q (q (q (q (q (w 0x743dd4097803e 0x25c3e782a514ce 0x7600f82031026 0x22ba00fc8b700cd) (w 0x19e182808b029a 0x1074409408b84ce 0x16c440940978406 0x1484049414d8406)) (q (w 0x7600e814c82c3 0x4c1ba84f50165 0x10e0f981ef0086 0x1fc400286fd0039) (w 0x27240a481be803b 0x154424e83f90f42 0x33410d84de8167 0x1e1c27785870642))) (q (q (w 0x1bac31783b70a0e 0x237c2e4870310c6 0x2fa0a6c5b10dfa 0x67c42840bf8936) (w 0x1ce039801282c7 0x25d42f581f30511 0x62609b87ba82fb 0x19e13382d700cd)) (q (w 0x25e04b82d70f75 0xa2a019c5f70065 0x204a0c8c2db04d2 0x74098c2030262) (w 0x62200ec0970fc2 0x80c40981898546 0x5320cdc0970fc2 0x20420a6c4950a7e)))) (q (q (q (w 0x20540cd814d116a 0x1f841018813003a 0x792087c10f012e 0x61c17d82fd08e2) (w 0x291445188d30e72 0x20442c785430336 0x205426688b5102e 0x1f843f8825f003a)) (q (w 0x12541018813012e 0x9aa087c10f101e 0x43c533414d8be2 0x43e09882031026) (w 0xcc4071856d1541 0x12940d789b10536 0x43c0f4880c8263 0x6ae0878a508337))) (q (q (w 0x25c3f0818911a5 0x205c0cd82031026 0x43c40681ab086a 0x62409884528313) (w 0x20340d58435102e 0x203a0c4c583021e 0x1bf446f83b705d2 0x1f3c07482a10b62)) (q (w 0x204c04b87e10312 0x6ac21a88170406 0x2032074c10f101a 0x3a4408810f0a16) (w 0x1fc428289d48313 0x1f843e780530d8a 0x10d41018813012e 0x230c087880d0356))))) (q (q (q (q (w 0x66e2fe81ab029e 0x6be12c84d70b3d 0x1f3c36285050031 0x66c243827f035e) (w 0x17f40c4880f092e 0x25c3f080e91022 0x6ac21a82031026 0x205200cc10f101a)) (q (w 0x176200cc019003a 0x3b200ec4730752 0x1c1c5409784c6 0x27c2074c1a502d6) (w 0x24c4d040ed895a 0x2fe48d80be821f 0x11620e80450f8d 0x1fe20b5c0ad1065))) (q (q (w 0x17ec005418986a2 0x66e25585148017 0x239c55d41ab84ea 0xd3c0cf89d9100a) (w 0x200c1d18a0f0186 0x2c01a80ad005a 0x6ac4bc402d802e 0x182016c02d0187)) (q (w 0xba4056844508da 0x2baa030c01911ce 0x6ae137877704ea 0x11140d580a301c1) (w 0x16f400c80ad039a 0x1864c688c100c2 0x5c030800b0069 0x16b437080408017)))) (q (q (q (w 0x2334005826f005a 0x1ddc49c8064802f 0xb4005806d002e 0xe6427f400b84de) (w 0x28c54a4017874e 0x106005837a805b 0x18604884430851 0x62032c2870351)) (q (w 0x11c40b440118022 0x246050894880db 0x22ba020c8cd0081 0xffc1cf835d071a) (w 0x12cc0c08329154a 0x23340ab802f096a 0x5dc23585028143 0x1c4c53f80190192))) (q (q (w 0xa3c38e80a10d92 0x2334056800b10aa 0xd428b82670b72 0x1b8440d8041114e) (w 0x152408340c9931a 0xfdc16782f10252 0x28437386c90e26 0x229c01a8517051e)) (q (w 0x2e005835105fa 0xf0401b87731549 0x2a01bc48700fa 0x206c3e880c910aa) (w 0x263437080ad0e7e 0x2e0208267119a 0xd645382c90069 0x26fc5118413006d)))))) (q (q (q (q (q (w 0x67c07181b1081a 0x2c4f188af006a 0x23340208157005e 0x26344c780ad0dc2) (w 0x2c4c680948017 0x10d4498400b931e 0x13f402184fa806b 0x10658880c6806f)) (q (w 0x4ba04acaeb081d 0x1544e740a18016 0x2b60628a0a80ab 0x40a062c4450fd5) (w 0x31e212842b028e 0x139a064c00d04b5 0x2c40e40e18016 0x41e00587c28207))) (q (q (w 0x201a097c00b0fd1 0x2c41841478016 0x5de005860082d3 0x20920d4c00b1055) (w 0x2c3a541ab8016 0x73600587d6835f 0x2b520ebc00b1581 0x2c1af41db8016)) (q (w 0x37e00580de83bb 0x520efc00b14ed 0x2c09d40158016 0x2e0058a708277) (w 0x7320f6c43d0031 0x296c09741fd84e2 0x39607281888407 0x10a104c46111ad)))) (q (q (q (w 0x2ce40b4404383ea 0x82e11f836c83eb 0x54209cc4cf0271 0x940af41518956) (w 0x816271820482bf 0x28ea106c4c902d1 0xfdc09441cb8396 0x71625c81c48253)) (q (w 0x16a000c0010249 0x1240274007800e 0x13e1bc80188093 0x6202dc3810031) (w 0xdfc00c412588f2 0x84623e8018841f 0x6210bc45d0031 0x43400c41138226))) (q (q (w 0x86622f8018821b 0x6210dc45b0031 0x2b9400c421d88ae 0x88e21c8018843f) (w 0x62112c4370031 0x108423240198876 0x8d62108486844f 0x55211dc42108cd)) (q (w 0x3b401b41558be2 0x31e2d380c6806f 0x122000c2610001 0x143e240498096) (w 0x12e13c82a301ca 0x80a067c289019d 0x14240d4423f826e 0x297403942438356))))) (q (q (q (q (w 0x99c0d984cb0bd6 0x141c0d44073847e 0x12ac04a41b38356 0xa2413389390b5a) (w 0x9262838488812b 0x6540cc891b0175 0x174c4a0828b027a 0xa242f540bb84ce)) (q (w 0x66404f857c8333 0x1cc11f8289012a 0x66c3a440958066 0x1f42b981f113c6) (w 0x6ca04fca9900f2 0x27c0d981930492 0x141411f809505ae 0x6ca039c0730066))) (q (q (w 0x22d40a340958066 0x28204fc1b30802 0x9741f781999472 0xbf40b284248337) (w 0x18d411086b305f6 0x41a0b2c3e30882 0x99c51c81f18832 0x10bc10b85ca8443)) (q (w 0x5c436942498bfa 0x9240e681a101ce 0x5c624b81e1030e 0x19c436483f11131) (w 0x7320d0c18d00fe 0x42404681a10492 0x594287850502e2 0x4260d784970a22)))) (q (q (q (w 0xa0c0d0c29f020d 0x1fc0cf815f048a 0x7340c6889910b6 0x1b0c43181710492) (w 0x16a42a686330c32 0x40c110812f0212 0x6cc0cd800b02ca 0x2540b5809f0a0a)) (q (w 0x6bc0d584970a22 0x295c050407f8802 0x85c455410987de 0x17f40afc5cd0b96) (w 0x5c652b81f082cb 0x66e10881250025 0x1fe04f810900fd 0x141403f846d02c9))) (q (q (w 0x2540b581b30802 0x6242fe89d480ff 0x100403f81b30a0a 0x25610b805e80ff) (w 0x169c236832f0bb1 0x4261b38224813f 0x91204ac2190129 0x17c449885e70416)) (q (w 0x6dc249829682cb 0x9e415081fc8367 0x82e0278224836f 0x1020bdc18702f5) (w 0x16c027801314fa 0x129407684fb041e 0xf8c4bf4041911a 0x16c25584fa81db))))))) (q (q (q (q (q (w 0x844296821e8423 0x12ac22a4211821a 0x30210cc5ab095a 0x74a110c8651506) (w 0xc640d641d389c6 0x13bc18684730452 0x127455e88bb07f2 0x5ac081800b1392)) (q (w 0x8920d6c07f0356 0xcd40e84229841e 0x169c157842683a3 0x9260738014848b) (w 0x9240f0853b0d99 0x786274807f002a 0x2fa124c46d11a5 0x44c2f1405980b2))) (q (q (w 0x13c00c82118422 0x74602d81d0809f 0x8d4575802f0add 0x2a7c07185470dfe) (w 0x2214424834914ae 0x61c013424d8a7a 0x19840ce80a8849f 0x3f612f811501fa)) (q (w 0x69204bc261012d 0xecc212416d82da 0x137c03b419d88ea 0x94e31788df1266) (w 0x8401189770e65 0x85c1054021804a 0x173c17a80948047 0x14440c584b4804b)))) (q (q (q (w 0x213c0dc418b892e 0x82e1e284028373 0x255403b846b0211 0x85e3da81fc8213) (w 0x72e26e84a50395 0x8a411181130025 0x3c236852e8447 0x1f4c4aa80770f0e)) (q (w 0x1bec45086fd0c5e 0x66c111425b8b62 0x101c19a810a8447 0x271c493891b04a2) (w 0x42e13788c905c2 0x246c12089ef1429 0x27d412a8305162e 0xedc3df424185c2))) (q (q (w 0x90412d8203083a 0x1bf438188df0dd6 0x42c37283ef0b62 0x7e2120c8c9155e) (w 0x85c4868255061e 0x1b94365810b0482 0xb84464826f155e 0xc3c02c81bc83f3)) (q (w 0x14c30e40598a4a 0x42a0fcc1f900b2 0x8a085c8c9155e 0x17c25584fb079e) (w 0x43410f8013109a 0x7e405040238226 0x7cc02180228227 0x9bc4e389270d96))))) (q (q (w 0x44a011c2e11192 0x2b1c0324043826e 0x28404d865b0412 0x89c02d40658086) (w 0xac255805d0a02 0x15da089c38f0ca2 0x44c0cb81530732 0x213412880b9071e)) (w 0x99c17783090062 0x10c032809b0cb6 0xcb 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,762596454446163486473525157912),(1,92367500042293),(2,229256563482677),(3,1612467893906513955),(4,881438698217605028860584558596),(5,1053968765165699183),(6,11745435798),(7,210015244656719),(8,2089050),(9,13825851550),(10,36270652577777240387076114),(11,1071985918763180202),(12,120959836307546),(13,9335133494414513963161),(14,115465919361877774017806367),(15,990909029768667298),(16,1603450804214628357),(17,139103993028698),(18,1153060609002479706),(19,275403362832066760837184323448685361310642763087495172),(20,108208232936534519982293062),(21,94569275629730),(22,229263878889563),(23,11275534473),(24,117110606307481),(25,2089201),(26,17114833127),(27,8781713157805590405275),(28,139104396075128),(29,13356212885382383886439),(30,1459212463857246274),(32,8781713157805925949530),(33,76776124678993124766195825),(34,1144041310287544441),(35,1892521),(36,111234309995293603218694183),(37,126039814691591342772396085),(39,72846488553451071154380890),(40,1842014031989407748),(41,139650057699387),(42,563016481123295288),(43,563016480049299512),(44,1139527815794073752),(45,129206240960602),(47,13691617436),(48,856682920299884805994901094404),(49,131953275003048),(50,76776124679023361335959665),(51,12617949360),(53,222656339492894),(54,940872817863856750815674220548),(55,563016481123303480),(56,38387453497865138430500917),(57,17113653300),(58,107606351877260708409786404),(59,1630372891680661578),(61,102816485286051),(63,15704457325),(64,14765695155),(65,1085481872694739113),(66,959374485857140888),(67,117111076061336),(68,124826276812126529776140346),(69,103366241157272),(70,1747438439814627332),(71,115457101750639501997621278),(72,1053968769662337173),(73,1769956437951479812),(74,139103053381722),(75,1787965339506991108),(76,115461049885343864050139176),(77,16980025508),(78,64079746962663132638675095),(79,4685968441264879067162),(80,1736856),(81,15704498285),(82,208922913775708),(83,1080992561953177711),(84,1783467236833591300),(86,959373933550968982),(87,1823999633479925764),(89,115465624213969845684224041),(90,1720444884228071486),(91,1805985234970443780),(92,12148088985),(93,626468995135871839996870992024),(94,220457316237342),(95,139102516510882),(96,959373385405841557),(97,1925307),(98,1135006068385734708),(99,856739739850376759401481920540),(100,139649722007611),(101,224855362748446),(102,1914091971288031279),(103,140199410811031),(104,213860246470686),(105,38387453542908282603651134),(106,217708537167902),(107,69293758047160790948467845551450456068),(108,1974503),(110,215509513912350),(111,56221692002962723429613588),(112,131957033582760),(114,837768496938434617),(115,1612349146650714147),(116,492783703919645825499339243800034619490343),(117,1751936541212688388),(118,38387564200847579428855858),(119,11363739314099469885459),(120,225330175238654026754770034692),(121,139104396083381),(123,108202661236107751830339614),(126,427412266969547655196163672719884716097540),(127,61146779990770794978104158224533127172),(128,1085470875631968408),(129,15436021862),(130,314460346836157933512206548996),(131,10201530392),(132,115465772206768196493860954),(133,9335110964320004374680),(134,102814874558554),(135,33852911673072113168908292),(136,139648245415976),(138,1787979085415464964),(139,57491017589530227767376192838092308498),(140,129205167055002),(141,2089167),(144,1032479775680808217049032917029),(146,14966972506),(147,22971841336692315527544836),(148,114852638899377332426334212),(149,130869614444426742494085140),(150,17114833137),(151,12080578612),(152,15772475561),(154,17114144921),(155,153),(156,17181810909),(157,139654890127486),(158,1139532213907767453),(159,139650527117433),(160,12986931216839401267231),(161,10182981076687983411221),(163,14228062292),(165,51177793126404014208789262432135839748),(166,17114833131),(168,129206509404355),(170,140204713017557),(171,14295670937),(175,140754468831322),(176,14499703851815465615364),(177,11946680359),(178,1148557009308434585),(179,959378882964111529),(180,16912449656),(181,17046683768),(182,1324086331080769575),(183,139652204839033),(184,15503130709),(186,102266259726501),(187,141304291885296),(188,102266125508775),(189,21103421447709748394294634281234161701),(190,1148548762635305147),(191,71939794188730202393526444),(193,15237474504785585840163),(196,12483231802),(197,195720250761257),(200,12550840468),(201,131951596871792),(204,1736882),(205,14966702170),(206,104576769284041344838918215),(208,684613117883621417),(209,1612358492499599401),(210,1324083581899038754),(211,1932095923363119136),(212,16107110512),(213,15704457322),(214,115465772828334772180533368),(215,983045),(216,13356146846),(217,15503835314),(218,2089191),(219,92367097372725),(220,1490753054747246668),(222,959373935094497432),(223,351315409443864606),(224,37782326334113491792052244),(225,115463336817676664395079716),(226,118790096345335697382801426),(227,181974409265182),(228,9445872508950462038172),(229,139653749203113),(230,11275272232),(232,1058472920320860250),(233,1085464278562291876),(234,544964695325745172),(235,1144016572014461048),(237,1144052859925217400),(238,72544035616009244175040664),(239,15704457315),(240,163353815177465371870982481053980805021714),(241,16175128802),(242,2877899263074399174686),(244,1892447),(245,563012082741239844),(246,122059347935322),(248,10201530453),(250,16912679036),(251,4612172440176251281444),(253,126454038732902),(254,98967321255976),(255,4686036005155968368732),(256,178126521458757),(257,12080840756),(258,16174620825),(260,16980287693),(261,1040456323258032279),(262,9297969753449839820898),(263,129206509461594),(264,8892393622245230207066),(265,13355929156956256428111),(267,810740302104961081),(268,1058470721297547445),(269,121510330343514),(270,121510330736730),(272,7859186777094219964565),(273,1058466871261904986),(274,122060556288090),(275,995412079572910171),(276,1058467972988395610),(278,1433763),(280,127557644714179),(281,210015244501039),(282,1144036914724323419),(285,1135028615823720539),(286,9372081028507381432372),(287,1474612),(289,1080992561818959981),(290,104575551798932478733279283),(291,9371999958213174616116),(292,572023680512254008),(293,112162736783514),(294,1144041313240211547),(295,2256104348320290904778213977691630479856817041510335029252),(297,126042692117933022031593550),(301,579406717955999775483310309416),(306,1486240109874995269),(310,1896085269292834854),(313,1022595298863129988764095176786),(329,1711436585461260333),(340,1720444884227678255),(342,15906545869),(346,68726657818669),(348,572025879535648859),(354,9372081028507381202968),(356,69827377897575),(357,8032611661429480801512135193804826),(363,1482905),(369,1878057675569782834),(371,9372081028507381481530),(374,52178243255081260602010120081843200026),(376,208915598368797),(380,1135019818724311220),(383,4612172458870298001482),(385,112162736849050),(389,129208120000699),(390,13355938164705535516714),(391,1384611),(397,179225966002247),(400,13578415989046484197455),(401,138553297895597),(408,1589427),(409,109417084915129651878133802),(428,1035941175671193753),(433,1080991467743789192),(440,140203773485214),(450,1040456322788065461),(451,14295400541),(455,11476992165),(459,7383678546518012194749183076696100),(461,9372081028500267327591),(462,4686036005155095937084),(469,9372026955621683495024),(475,1603343596931948585),(476,103366241132713),(481,15772205250),(482,127008827957397),(486,14228602938),(499,1603335347977494563),(502,1801489334609272867),(505,1342130966160039973),(507,25502392397),(508,14094924830806597451855),(536,9298240005718479437935),(549,1711436583984865309),(575,195728975388740),(582,1720444883556851791),(583,103365905473689),(585,13825851543),(604,23891640325),(614,140204713009365),(615,15906611389),(629,208915598319661),(645,16175161575),(649,14765695129),(654,1765437995051483176),(655,179225630400581),(658,1589417),(677,2974053),(681,229256563843149),(688,11585118260682169860122),(709,15532644931812305838116),(713,13135541006139734458404),(715,138554169589859),(721,1342104577746755623),(729,1144016572014460980),(740,1603343596663513133),(751,12550791337),(753,132507192090782),(764,1603340847884443689),(770,563016481458847800),(777,4612194985665668808784),(778,572015983461122086),(782,102264782921786),(791,3416427),(794,231453774987314),(796,3252501),(799,959370086871089305),(803,3383643),(805,4612172461069388365874),(806,3416379),(807,3416411),(810,3252519),(813,16980025492),(826,3383611),(827,229254751731762),(835,210015244214303),(836,3252549),(838,3187015),(840,3252551),(856,1603350193733214249),(858,544994935116857380),(863,3514721),(866,544994935116832809),(867,3449189),(868,3481957),(869,139100771729578),(874,3383659),(877,3481963),(879,3187055),(885,3481969),(887,227055728476210),(909,4612194957624632320041),(922,14021128846211247677481),(924,544996034964029478),(940,208922041360492),(944,1532057),(946,124258371535043),(955,15772180658),(961,195720318378052),(978,878300893853974677),(984,210015244574799),(986,810731503931039785),(1054,1622169),(1055,1071986469458452675),(1057,11363460092572981239833),(1065,37782326334113491792052260),(1069,196819964190758),(1073,3481959),(1080,1630371791967707210),(1081,1630365194897940522),(1083,1603407919570575428),(1086,1720444882751307807),(1087,195720318345252),(1088,3383655),(1089,140754603040999),(1090,1892502),(1092,140204713017525),(1095,1458335),(1100,195719982514212),(1101,208915598630972),(1104,3383679),(1106,32644797429120939409686569),(1109,16980213949),(1111,1482902),(1112,210015244476478),(1113,3416445),(1114,16980517077),(1118,3481897),(1120,1532054),(1122,115464148474436799410159646),(1123,1603350194404778020),(1124,16980074650),(1128,544992184458739750),(1129,572023680512278584),(1131,14765695181),(1134,139104396091548),(1135,3416421),(1136,3416373),(1141,12617998490),(1151,140204712886453),(1154,23892639749),(1157,12550840484),(1160,27918278712),(1162,132507057873052),(1167,13691740314),(1168,140754468700317),(1170,140749300826173),(1173,563012082405703748),(1174,8892402629447102578844),(1175,208915598762076),(1176,17114833118),(1180,1925283),(1183,1612358492768493606),(1184,12617949348),(1187,210563725279268),(1194,1720444884228071518),(1203,954870333856481429),(1204,3449191),(1206,1720571878760570927),(1207,1878100562362212459),(1210,12617998506),(1211,107605761446326966176481300),(1220,851249057170686008),(1228,15705358435),(1238,131957302050973),(1239,1603350194001715241),(1242,139104395952309),(1252,1720444883825385566),(1253,1720444883825385563),(1255,208915598770267),(1259,126455515512982),(1265,1482918),(1268,208915598319645),(1273,15503630505),(1274,15503679657),(1277,810737553594581141),(1278,122606352302232),(1280,117110136520861),(1286,208915598368813),(1287,1532070),(1293,1878054926186668085),(1295,140754603040943),(1300,11946811561),(1308,1458329),(1312,1818777),(1313,195720318345284),(1322,837761893560393765),(1323,1892505),(1325,98966248038452),(1341,107605761603952953134563373),(1342,13691756731),(1343,208915598811227),(1348,13691756725),(1353,1080961229026295973),(1354,229256563884123),(1359,1892579),(1362,13691691172),(1370,114856808138313647308800092),(1375,13135216819544397938756),(1377,9372080998817211940988),(1379,959378882963988629),(1382,138554573144173),(1383,139648178307193),(1392,9371900854832117121145),(1397,13020446871),(1398,9298212981914779746415),(1405,9297996781647626756220),(1409,99517077930132),(1410,1144016572014461054),(1416,13020651699),(1423,1135006073419169829),(1439,126458065264742),(1444,117110539198617),(1446,15385080012813586153514)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2471879 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x14e425782ad12cd 0x99c05d85ad135a 0x65417783b90cb6 0x19402189f30136) (w 0x2ee10a808a80cb 0x10c04d82ef0056 0x5cc14a402b80ca 0x10c04d82670056)) (q (w 0x19611b8a928057 0x64c02182d70055 0xfb40f2402b826e 0x44e0158ace8087) (w 0x1b1408841538036 0x54c41484970a0e 0x44c015882f0fda 0x1f1a088c02b02de))) (q (q (w 0x444177841d0062 0xae015816f0056 0x5340154031806a 0x27ec3d280908223) (w 0x22ac26783a50812 0x8e40aa89ad060e 0x24c40b283cf0afa 0x284048c5f10bce)) (q (w 0x444015803102ca 0x17c409c88888063 0xac018811191fe 0xc600d80588057) (w 0x2322076c46d01d9 0x1c404f818901f2 0x11b41f1844101da 0x125401581a90a86)))) (q (q (q (w 0x3b601880a080e3 0x36c064819b1481 0x1c4011818901da 0xc40a381310206) (w 0x8e015816b025e 0xac00d810b03ad 0x1d840f8401b8046 0x6c0a3802b03ae)) (q (w 0x16200dc0230056 0x4dc0504023826e 0x282011c0230063 0x2fa02cc0230172) (w 0x82432d83b9158e 0x8e01182ef00b2 0x14cc46e80951241 0x7c40a3405982be))) (q (q (w 0x12407f84b280e3 0x17f402c4049892a 0xedc2a5887280b3 0x76400d80a70356) (w 0x4bc0eb826f0d96 0x5ac01181cd0352 0x1944f1401b8056 0x6c177809b00ce)) (q (w 0xd64038401b8046 0x8c50f84cd1106 0x24c42f885e7079e 0x594048807080cb) (w 0x6c0888065006a 0xae02c801b8056 0xfac1f482fd03c1 0x1bbc2f081a30426))))) (q (q (q (q (w 0x1b0c45088810daa 0x6ac081800b0bf2 0x5c40a3403584be 0x8c0e68035116a) (w 0xd6236803900fe 0x6243b088b500e1 0xae00d802b006a 0x77c015812d02d5)) (q (w 0xae00d8039025e 0x4b4015802315c1 0x282011c01b116a 0x6c0118761116a) (w 0x17f450081c88047 0xe9c113402b85de 0x944da80f3027a 0x8c133802b0bfa))) (q (q (w 0x2454108401b8036 0x622012c10d0047 0x1574020402b8ec2 0xe610280a0806b) (w 0x41a02cc10111d5 0x63c2c540658ec2 0x11c0e6406785a6 0x3144c488ea80e3)) (q (w 0x12942ae8041006e 0x6c3f585050146 0x43401187e4806f 0xb1c09382bf0316) (w 0x1bc2e089cf08a2 0x16cc1fb826f006e 0x1ccc3f587c900a6 0x1bf445988df0fce)))) (q (q (q (w 0x8e023801b0b62 0x9bc15e8063060d 0x160c0bb85b3006f 0x1bf445985c1058e) (w 0x1fac01185170b62 0x4a42ee40638036 0x1f74154806d001e 0x6c3f5873313ea)) (q (w 0x1bec45988a100c6 0x1fb401185b10dfa 0x18e3b081f48047 0x1b600d80530ff6) (w 0x11b4458801d1189 0x14057867f0dc6 0x112c28685230a42 0x2384450802100da))) (q (q (w 0x1bf437d88df1166 0x8601184bb0b62 0x20b4106850b0b2d 0x8402a801b0042) (w 0x20a4285882e8043 0x16c437e88df135e 0x8400d88350fb6 0x82c44240218046)) (q (w 0x11c010405583c6 0x2941e283868043 0x22cc28581e3110a 0xc403685b10dfa) (w 0x104282859280db 0x34423885d90a7a 0x2a436f8689003a 0x27a40e18823011a)))))) (q (q (q (q (q (w 0x22844d784eb07ee 0x1bec46f88b3117a 0x16c40c686fd0e06 0x20b43a383ab0faa) (w 0x12ec01883ef00da 0x7600d80210046 0xd628280350145 0x164a00ec0470039)) (q (w 0x1cd40548689006a 0x237c45984eb13d2 0x2c140c685b10dfa 0x8c01883ef0fb6) (w 0x1d4c41788350042 0x74022801b003a 0x860f48954803b 0x92201ac9f50fe9))) (q (q (w 0x71a020c031049a 0x8ac1da82650292 0xccc03b8955016a 0x6c2c18827157e) (w 0xc40e8830a808b 0x18bc37d88a1008a 0x1042d886fd11be 0x72c00d801d15f6)) (q (w 0x237c31788a1008a 0x742d886fd0df6 0x6342c940458082 0x16c437e88df04b6) (w 0x27a422780a90d12 0xfbc56680a50972 0xa4c46f85830062 0x1142d886fd1166)))) (q (q (q (w 0x1b600d8023003a 0x7442c9830b14a9 0x22cc1fb803107de 0x1a242d886fd11be) (w 0x12e42e082d50152 0xc020851707ee 0x1bf4459829311be 0x8c00e80450b62)) (q (w 0x94c01a400380da 0xa4c00780510d3a 0x22cc00288a10972 0x1bf437d845111be) (w 0x2b3430285b1089e 0xc0e5801b0b06 0x8c00e8041008a 0x6c2c1813a8007))) (q (q (w 0xe0da801d0006 0x218c01483130011 0x17e428788990e9e 0x3e00d8827103e) (w 0x4540c3839710fd 0x1b7404b867714f6 0x12543a780cb01aa 0x7600d88e111be)) (q (w 0x148c2e082070969 0x45c18a80088047 0x98c2d3846d1162 0x6c3a783910296) (w 0x247c10e804e8013 0x52c0078009004a 0x2b0c44c85050722 0x1f6458f820d00a6))))) (q (q (q (q (w 0x1fac3a7803107de 0x1bf432788e111be 0x22844b6849507f2 0x16c438188630df6) (w 0x6c41a8003103e 0xca423f883e8013 0x4c29e8aed02a2 0x23040cf80e30e72)) (q (w 0x1fec29285df141e 0x1bf446f84951436 0x3e00d881f0b62 0x2bb44e580e9127d) (w 0x1954065869d104e 0x6c40f83f901aa 0x761f4801c8053 0x3dc19e883d03e9))) (q (q (w 0xa4274801d07da 0x6ec317858307de 0x1a1c05e86fd001e 0x1c0c43183f912da) (w 0x16c437d88a1092a 0x6c3fd801b103e 0x7400d8062803b 0xc43f588350012)) (q (w 0x7ea004c01b0006 0x1f8c00287f30ec2 0x7600489110006 0x31411180250231) (w 0x154c0938057087e 0x234c3ee82470036 0x218c06b84730d0e 0x8c37d88a10e06)))) (q (q (q (w 0x16c437e88df1166 0xafa014c7ed092a 0xb1c1398035804a 0x11443ee80a50b86) (w 0x19dc12e802905e2 0x1bec45984950012 0x16c437e88df120a 0x1063f6801d0006)) (q (w 0x10a424881b906e5 0x116228846d07d2 0x48c022802511d5 0x2942e182c7023e) (w 0xbc422887dd125e 0x154c1fc80410052 0x218c32785830fda 0x1afc37d88a10e06))) (q (q (w 0x22cc00189050e0a 0x12542d886fd11be 0x3aa014c009003a 0x60c44c80ef062e) (w 0x28e430e4041831a 0x1114044404584ba 0x28c362809880c7 0x874294804e80db)) (q (w 0x1b40128303009f 0x11612e8031008a 0x147c52183c30145 0x6ec0b688d1067a) (w 0x25c1888063008a 0x2a434886550cee 0x25b44f480d708e6 0x2284381886307f2))))))) (q (q (q (q (q (q (w 0x8c00285530df6 0x237c48284951166 0x1162d880030dfa 0x169c0ea80410285) (w 0x11141b984288083 0xc6c468406d87d2 0x10403683ed034a 0x27240f38145008a)) (q (w 0x1a44332869d0bba 0x23423986390caa 0x2a40578051016e 0xfe44b689e901ae) (w 0x238401883ef0aa6 0x228438188630c9e 0x8c00189050df6 0x1424a88df1166))) (q (q (w 0x1ff2020c5b10dfa 0x16c437e8005027e 0x2400e80290082 0xb9c3b081928013) (w 0x16c437e80050592 0x3a00ec01b0276 0x12fc56181bb0086 0x234c23980bd0492)) (q (w 0xfbc11e801d0736 0x12541fc896d0062 0x218c37d88a10276 0xc00485b10e06) (w 0xa9c0df400f8036 0x234c2ed8473001e 0xfe411e801d0736 0x1c0c431896d092a)))) (q (q (q (w 0xc2d886fb1142 0x3e00d80090276 0x206411181f312e9 0x170421f82c70212) (w 0x145c3028a7f05ce 0x3c40f881b000a 0x1bec459862f1142 0x4ec11e85b10dfa)) (q (w 0x2600d80030012 0x58c42d400f8066 0x9bc0be853d06e2 0x29fc55a85c3058e) (w 0x22cc3818863088a 0xb400885b10dfa 0x16c437e80090022 0x14742c6401d801e))) (q (q (w 0x1fea014c6c5038a 0x12fa016c01b0186 0x10c406686c50092 0x218c3758495159a) (w 0x10600d882d120a 0x3f4344818700e9 0x237c2e4864d0152 0x97c17184950cee)) (q (w 0xa2021c5b10dfa 0x10c1eb8519019a 0xb412f867707d6 0x441f7804109d2) (w 0x241438186eb092a 0x1bf446f882d0b92 0x1ad2014c01b0b62 0x2afc41380cd049e))))) (q (q (q (q (w 0x18bc3278495159a 0x172448287030dd6 0x16c437e88df105a 0x407e402d8036) (w 0x97c421867705c6 0xa402680c30ff6 0x241432688e1092a 0x1bf446f882d0b92)) (q (w 0x4401684e90b62 0x8fc018801b07de 0x3c00e80030012 0x1814019881a8003) (w 0x44000881f088a 0x600d80030012 0x17c02d821b0031 0x92c15f81ef1622))) (q (q (w 0xe027802514fa 0x97c22880b10381 0x148c0b04009859a 0x63c36381c4801f) (w 0x37c0fb87110156 0x6bc004800f0b82 0x5a40978189059a 0x47417640098036)) (q (w 0x1c2c0e088530cea 0x148c00789e908a2 0x50a00cc2cd04be 0x18d433a8561023a) (w 0x7dc388870b07e6 0x2400c85c101be 0x1ac06e86390cca 0xfe44b6868701aa)))) (q (q (q (w 0x1416686cd0e3a 0x5a40d7818904be 0x2600d8495025e 0x9f413d820112ed) (w 0x193c47088df018e 0xf41f381148033 0x237c00c82e30cee 0x37200cc689092a)) (q (w 0x762ee810f0282 0x1b3438e83f912da 0x11b424a80190d76 0x3c05b86430152) (w 0x160c0d789e90b86 0x148c22282a702d6 0x6600d81690a42 0x3740a2806d0111))) (q (q (w 0x1114028800f0d3a 0x177432385210a46 0x192012c46d1142 0x56407d812b0162) (w 0x6c0b482d5088a 0x12440ae841e8053 0x11b40b48445011e 0xa406886ab0036)) (q (w 0xfe44b680250053 0x1c5c4b488a10d7e 0x64388870b0e2a 0x160c0b481af0a42) (w 0x5ac15384e9092a 0x45403140198036 0x6c0b481af0152 0xfac0a28014804b)))))) (q (q (q (q (q (w 0xe2419582ff00c2 0x273c3858647035e 0x9200ac01b02d2 0x12cc0c380150052) (w 0x17743638067096a 0x1c2c38b85570ab2 0xae435d871d0e22 0x11b400c8a95139e)) (q (w 0x13a400482a70006 0x160c097816907de 0xe00d816b092a 0x25b4343818703c9) (w 0x1c740fb83f9127e 0x1416688a50d9a 0x2d32002c49504be 0x272430a871d0b46))) (q (q (w 0x8bc13686d88013 0x3741b380d310e2 0x11ac2388473044a 0x2bc04986650012) (w 0xfdc49789e9087e 0x2615c82b5092a 0xc344b6817b0bb1 0x228443b84b510e2)) (q (w 0x1c2c36389690db6 0x1400487110e26 0x1fc0d5800b056a 0x6bc25d84950006) (w 0x6c0b5812f02d2 0x1600d87d88007 0x1f12004c01b1011 0x6c0b440158036)))) (q (q (q (w 0x9600d81768033 0x76a014c01b05f1 0x6c191402d8036 0x10600d82c4807b) (w 0x12a021c01b03e9 0x6c11d40458036 0xc28581028037 0x152024c0010062)) (q (w 0x64018892f087e 0x26bc038404b8002 0x6402587110d8e 0x1240d58001025e) (w 0x401880030206 0x1ec4119801c8007 0x124200ec6bd0e3e 0x126034815b021e))) (q (q (w 0x9bc4608a290925 0x14941ee82308097 0x1c6c038404d8096 0x1e0a027c0190352) (w 0x1c744a386c70242 0x8415a85170e3e 0x5ac0e581ab03be 0x8601680190352)) (q (w 0x6340fb82c7006d 0x13c0c48021039a 0x145c012802d025e 0x400c80030352) (w 0x8602380528007 0x13ac1fb89e90125 0x13e0198002806f 0x192c08a80f10595))))) (q (q (q (q (w 0x46c025405184be 0x640d780510312 0x622028c4e90022 0x46c02882cd0096) (w 0x7340c380670cea 0x231c2fc89690642 0x1bac3858495019a 0x29fc38886c70e26)) (q (w 0x4400c84450a2e 0x14401381aa80a3 0x3344638a43030e 0x1bac36381af07de) (w 0x1c2c32387130db6 0x4453f871100ce 0x40a013c0190a2e 0x13c0d48027036a))) (q (q (w 0x4018812f0006 0x9e3b080588007 0x3406481b70fb9 0x964014848e801b) (w 0x66c1ac80130036 0x28e419880ad001a 0x1d84289883d0796 0x3600180db1482)) (q (w 0x18d41f6831b01ed 0x2f434880370e22 0x1ec434380d501ba 0x97c366871d12da) (w 0x543da80e5008a 0x13424a82a30e56 0xc10b83ef09c6 0xc15187c70f7a)))) (q (q (q (w 0x35a009c031001a 0xa645982f10d0e 0xc4006801314b5 0xde07182348027) (w 0xcd40a88411081a 0x272c29287bf0682 0x1f1c10b80450e3a 0xb7c01340458546)) (q (w 0x12ac2f1837d125a 0x14940cf86150f7e 0x9bc447804b141e 0x1f1c3de846d008a) (w 0xc400682170546 0x3410180130006 0xd04292400d8062 0x1d8406481888027))) (q (q (w 0x9e520819b01b6 0x53c07a803f13ad 0xf2c013823500f2 0x9e06d8a41107a) (w 0xcc4040821b0379 0x4c206819b1452 0xc083829f039a 0xf7401b403f825e)) (q (w 0x4c1188411081a 0x73401f852509c6 0xc40138107053e 0xcc006812f0006) (w 0x11c0db823e801b 0xaa013c00d0006 0x4bc14f81070042 0xc006804703fa)))))))) (q (q (q (q (q (q (w 0x4ba006c033004e 0x2010c7b50342 0x21c0504001842e 0x4dc00081370a4a) (w 0x9e17e887c8003 0xae00680010059 0xc409a80850a49 0x40c0f5818d039a)) (q (w 0x340d480110032 0x24ac1948001025e 0x40c00681a9092a 0x640158011088a) (w 0x840e6400d8002 0xc000804714ae 0xe13c8001801a 0x28a4009819b0819))) (q (q (w 0x15a006c00104ce 0xd6c01281cf124a 0x27f421f808306ba 0xffc07182350782) (w 0x3419c8411081a 0x99c0b38a010026 0xa2006c0010172 0x25bc40c88290046)) (q (w 0x266400088b311be 0x1ddc0608b028033 0x2cc3fa80219272 0x99c3f987fd0f96) (w 0x99c01040238002 0x241413380190002 0x218c011800111be 0x1bf437d88a10e06)))) (q (q (q (w 0x52006c00d0b62 0x360068137083a 0x228438188630051 0x1bf44598a0d0df6) (w 0x87446b40198b62 0x241400c8b3e8043 0xf342d886fd11be 0x3c06e4019801a)) (q (w 0x3400c816e801f 0x6420b80088033 0x55c3db4009801a 0x2006c001083a) (w 0x1cc4e740198172 0x1bf445980030022 0x4dc02180090b62 0x99c54f85ac8007))) (q (q (w 0xe00180098002 0xf32011c1370085 0xce41ad400d801a 0x4c01c816707be) (w 0x4e000826709c6 0x2a2455280bb00bd 0x6640ab80211402 0x452012c00104ce)) (q (w 0x91434986ef000e 0x9c45880cb01aa 0x2204323896d091a 0x11b422284951142) (w 0x6c29e8016804f 0x18d41ff82ab013e 0x1c25b81150652 0x25044b48181071e))))) (q (q (q (q (w 0x2a4163868d003a 0x226c1fb808d0126 0x1c2c35880a505e2 0x111423680270d86) (w 0x1f1c39587b3092a 0x4dc0508a010f7a 0x420e802504ce 0x1e00685830026)) (q (w 0x360008493115d 0xf4099891502fd 0x49410781ed0452 0x5e40e9401380fa) (w 0x1f6c15287c6802f 0x1e00380228037 0x1600282a50029 0x5600082670365))) (q (q (w 0x102003c0d9000d 0x11c00c8007083a 0x760ab80008033 0x145c3de824d0571) (w 0x64c012841d0592 0x7400380050036 0xe01880190006 0xc3c51480cf115d)) (q (w 0x4001800584ce 0x540708362800f 0xcc07181b10236 0x4dc00188af005e) (w 0x2001c001000e 0x9a401a4005800a 0x2003c00105b6 0x9a4000401585b6)))) (q (q (q (w 0x6e14580008033 0x200ec2670001 0x28040004025915e 0xa631f8000804f) (w 0x2015ca890001 0x6c400040359692 0xf604e8000806f 0x201fc1670001)) (q (w 0x3040004041870a 0x1164a080008087 0x2023c90b0001 0x22c000404b80f6) (w 0x13e0c88000809b 0x200fc01f0001 0x86400040518442 0xcdc1bb87648003))) (q (q (w 0xfc027800100a2 0x60018019002a 0x1c4c3ac404f8146 0x266425a86c9003e) (w 0xfc02381810002 0x13c00180190096 0xe3c02240018062 0x4022c01512ea)) (q (w 0xe6400f40018006 0x10c19b834d064e 0x12c01f80410036 0x40018019002a) (w 0x402280028003 0x601181370142 0xe0c281150ddd 0xaa00dc001035d)))))) (q (q (q (q (q (w 0x7e0148513043a 0xac02f82570099 0x7400f80270042 0x4e2af8012803f) (w 0xf2010c01f0071 0x4dc0068025045a 0x6b2009c01d0026 0x1c2c4b486db1142)) (q (w 0x4c05287110e26 0x8400f8147089a 0x112009c0010046 0xd400a88eb0202) (w 0xaf2010c013003f 0x29438986db0076 0x40c0d5807f0016 0x1c00080230032))) (q (q (w 0x840a3844d002a 0x4011816b0026 0x13fc0ba8016800f 0x28a4006855f06ea) (w 0xfc294805d04b2 0x2c0ff4013803a 0x4011816b0356 0x11140b5846d0026)) (q (w 0x2e0118001000e 0x41438a815d034d 0x1a1c2ee808f0252 0x8c00d85210a46) (w 0xbc4024800e8027 0x1c7439188b30d7e 0x6c29185210026 0xc06a400f8046)))) (q (q (q (w 0x1a1c2ee887f048a 0x1c2c38e86c70c8e 0x12544e78a950e22 0x15642ab846d088a) (w 0x156400780230036 0x62423684450aae 0x3a001c0010046 0x39c25e8115033a)) (q (w 0x25a432780a90346 0x148438f871d05a2 0xae42ec839d0a46 0x11b422284950006) (w 0x4011801b0312 0xc09b81068007 0x40e6816b0206 0xc400385830016))) (q (q (w 0x7c3b080a08007 0xe06c80330006 0x1e00180010351 0x2e00180010059) (w 0xc3c57581510019 0xca4012801d1452 0x111408184951256 0x8c000800b0022)) (q (w 0x102c1b0400d800e 0x38c01783710bd6 0xca400680e101b6 0x9408184951256) (w 0x8c0058011088a 0x3600380030002 0x772002c0050015 0x184c49583d30652))))) (q (q (w 0x90c0058011088a 0x340d5853f093a 0x1c01180030206 0x4dc07180370002) (w 0x48005004a 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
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
  have u27 := (R u91 Z1322 91)
  have u32 := (R u96 Z1587 96)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471879 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4117,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u6 Z1067 6),(R (R Z2165 u105 105) u108 108),(R Z3311 u112 112)⟩,⟨(R u7 (R u6 Z316 6) 7),(R Z1292 u58 58),Z2424,Z3613⟩,⟨Z599,(R u96 Z1627 96),(R Z2751 u125 125),Z3861⟩,⟨Z845,Z1895,Z2857,Z3977⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4157,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1113 7),Z2276,Z3372⟩,⟨(R u65 Z402 65),Z1390,(R u57 Z2503 57),Z3690⟩,⟨(R u6 Z642 6),(R u65 Z1673 65),(R u50 Z2770 50),Z3884⟩,⟨Z902,(R u70 Z1947 70),Z2911,Z4006⟩⟩,⟨⟨Z188,Z1163,(R u48 Z2330 48),Z3445⟩,⟨Z457,(R (R Z1478 u95 95) u125 125),(R (R Z2618 u52 52) u59 59),Z3763⟩,⟨(R u7 Z694 7),(R u107 (R u100 Z1774 100) 107),Z2808,Z3928⟩,⟨Z956,(R u71 Z1993 71),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4028⟩⟩,⟨⟨(R u7 Z285 7),(R u57 Z1225 57),Z2372,Z3521⟩,⟨(R u107 (R u91 Z516 91) 107),(R u96 Z1511 96),Z2691,Z3823⟩,⟨(R u96 Z771 96),(R (R u100 Z1849 100) u108 108),Z2836,Z3945⟩,⟨Z1022,(R Z2061 u112 112),(R (R Z3237 u59 59) u61 61),Z4054⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4121,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1076 6),(R (R Z2169 u108 108) u122 122),Z3320⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R Z1317 u92 92) u122 122),(R u48 (R u44 Z2436 44) 48),Z3635⟩,⟨Z610,(R u96 (R (R Z1636 u92 92) u95 95) 96),Z2755,Z3868⟩,⟨Z856,(R u6 Z1912 6),(R Z2883 u64 64),Z3981⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4161,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1122 7),(R Z2300 u61 61),Z3378⟩,⟨Z421,Z1431,(R u121 Z2529 121),Z3710⟩,⟨(R u6 Z653 6),Z1693,Z2782,Z3902⟩,⟨Z925,Z1952,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4010⟩⟩,⟨⟨(R u6 Z259 6),(R Z1187 u32 32),Z2335,Z3470⟩,⟨Z466,Z1486,(R Z2641 u123 123),Z3780⟩,⟨(R u7 Z706 7),(R u107 (R u100 Z1780 100) 107),Z2814,Z3932⟩,⟨(R Z976 u52 52),(R u71 Z2000 71),Z3204,Z4032⟩⟩,⟨⟨(R u7 Z296 7),(R u121 Z1249 121),(R Z2381 u112 112),Z3550⟩,⟨(R u44 Z542 44),Z1517,Z2700,Z3828⟩,⟨(R u1 Z798 1),Z1858,Z2841,Z3958⟩,⟨Z1032,(R u57 Z2081 57),(R (R (R Z3260 u95 95) u123 123) u125 125),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4136,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1091 70),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3328⟩,⟨Z368,(R (R Z1321 u92 92) u122 122),(R (R u48 Z2459 48) u64 64),Z3645⟩,⟨Z619,Z1640,(R u50 Z2760 50),Z3876⟩,⟨Z866,(R u6 Z1924 6),Z2892,Z3987⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4165,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1129 7),Z2306,Z3385⟩,⟨Z433,(R Z1450 u61 61),(R u50 Z2548 50),Z3735⟩,⟨(R u70 Z667 70),(R Z1715 u36 36),Z2793,Z3906⟩,⟨(R u91 Z935 91),(R u7 Z1968 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4014⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1196,(R u48 Z2345 48),Z3491⟩,⟨Z474,Z1491,(R Z2646 u123 123),Z3789⟩,⟨(R u71 Z723 71),(R u100 Z1828 100),Z2819,Z3936⟩,⟨(R Z998 u92 92),Z2005,(R Z3208 u125 125),Z4042⟩⟩,⟨⟨(R u71 Z303 71),(R u121 (R u91 Z1257 91) 121),(R u48 Z2390 48),Z3568⟩,⟨(R (R Z576 u92 92) u108 108),(R u96 Z1522 96),(R Z2722 u61 61),Z3835⟩,⟨Z814,(R Z1874 u5 5),Z2846,Z3969⟩,⟨Z1043,(R u44 Z2119 44),(R u96 Z3294 96),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4153,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1100 70),(R u48 (R u44 Z2236 44) 48),Z3339⟩,⟨(R u1 Z385 1),(R (R (R u91 Z1372 91) u92 92) u123 123),(R u57 (R u50 Z2496 50) 57),Z3665⟩,⟨(R Z628 u69 69),(R u1 Z1653 1),(R u50 Z2765 50),Z3880⟩,⟨Z882,(R u70 Z1940 70),Z2906,Z3998⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1146 71),(R (R Z2325 u105 105) u125 125),Z3415⟩,⟨Z450,Z1459,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3756⟩,⟨(R u70 Z674 70),(R u100 Z1730 100),(R Z2802 u114 114),Z3918⟩,⟨Z947,(R u7 Z1976 7),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4021⟩⟩,⟨⟨(R u70 Z277 70),(R u96 Z1207 96),Z2361,Z3510⟩,⟨(R u107 Z507 107),(R Z1505 u32 32),(R u100 Z2681 100),Z3805⟩,⟨(R u48 Z743 48),(R u100 Z1841 100),Z2824,Z3940⟩,⟨Z1004,(R Z2034 u36 36),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4046⟩⟩,⟨⟨(R u71 Z311 71),Z1269,(R u107 Z2419 107),Z3593⟩,⟨Z580,Z1532,Z2745,Z3854⟩,⟨(R u65 Z830 65),Z1886,Z2853,Z3973⟩,⟨(R Z1053 u69 69),(R u44 Z2132 44),Z3301,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4118,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u6 Z1069 6),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3317⟩,⟨(R u7 (R u6 Z317 6) 7),(R Z1293 u58 58),(R u107 Z2425 107),Z3620⟩,⟨(R Z601 u5 5),(R u96 Z1629 96),(R Z2752 u125 125),Z3862⟩,⟨Z847,(R Z1900 u69 69),Z2859,Z3978⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4158,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1116 7),Z2283,Z3373⟩,⟨(R u65 Z405 65),Z1391,(R u57 Z2505 57),Z3696⟩,⟨(R u6 Z647 6),(R u65 Z1676 65),(R u50 Z2771 50),Z3885⟩,⟨Z905,(R u70 Z1949 70),(R u57 Z2926 57),Z4007⟩⟩,⟨⟨(R u6 Z255 6),Z1170,(R u48 Z2331 48),Z3446⟩,⟨Z459,(R Z1479 u125 125),Z2627,Z3775⟩,⟨(R u7 Z695 7),(R u100 Z1775 100),Z2811,Z3929⟩,⟨(R Z973 u52 52),(R u71 Z1994 71),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4029⟩⟩,⟨⟨(R u7 Z286 7),(R u57 Z1226 57),Z2374,Z3522⟩,⟨(R u107 (R u91 Z519 91) 107),Z1512,(R u100 Z2692 100),Z3824⟩,⟨(R u96 Z777 96),(R (R u100 Z1850 100) u108 108),Z2838,Z3947⟩,⟨(R Z1025 u5 5),(R u57 Z2070 57),Z3245,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4122,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1077 6),(R u107 Z2214 107),Z3321⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R Z1318 u92 92) u122 122),(R u48 Z2437 48),Z3641⟩,⟨Z612,(R u96 (R Z1637 u95 95) 96),Z2756,Z3873⟩,⟨(R u50 Z858 50),(R u6 Z1915 6),(R (R Z2884 u52 52) u64 64),Z3982⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4162,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1124 7),(R Z2301 u61 61),Z3380⟩,⟨Z424,Z1434,(R u121 Z2531 121),Z3725⟩,⟨Z656,(R u50 Z1699 50),Z2783,Z3903⟩,⟨(R u91 Z926 91),(R u7 Z1962 7),(R u121 Z2943 121),Z4011⟩⟩,⟨⟨(R u6 Z261 6),(R u96 Z1191 96),Z2339,Z3472⟩,⟨Z468,Z1487,(R Z2642 u123 123),Z3784⟩,⟨(R u71 Z714 71),(R u107 Z1783 107),Z2815,Z3933⟩,⟨(R Z977 u52 52),(R u71 Z2002 71),(R (R Z3205 u122 122) u125 125),Z4034⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z1251 121),Z2382,Z3563⟩,⟨(R u44 Z543 44),(R u96 Z1518 96),Z2707,Z3829⟩,⟨(R u1 Z804 1),Z1860,Z2843,Z3961⟩,⟨Z1035,(R u57 Z2083 57),(R (R (R Z3263 u95 95) u123 123) u125 125),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4137,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1093 70),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3331⟩,⟨(R u1 Z373 1),(R u91 Z1362 91),Z2488,Z3651⟩,⟨Z622,(R u1 Z1644 1),Z2761,Z3877⟩,⟨Z872,(R u6 Z1925 6),Z2896,Z3993⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4166,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1130 7),Z2311,Z3386⟩,⟨Z437,(R Z1451 u61 61),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3737⟩,⟨(R u70 Z668 70),(R u100 Z1720 100),Z2794,Z3907⟩,⟨Z937,(R u7 Z1971 7),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4015⟩⟩,⟨⟨(R u70 Z271 70),(R u96 Z1198 96),Z2348,Z3500⟩,⟨(R u91 Z503 91),Z1499,Z2678,Z3792⟩,⟨(R u71 Z727 71),(R u100 Z1831 100),Z2820,Z3937⟩,⟨(R Z999 u92 92),Z2011,(R (R Z3209 u122 122) u125 125),Z4043⟩⟩,⟨⟨(R u71 Z308 71),(R u121 (R u91 Z1258 91) 121),(R u48 Z2392 48),Z3570⟩,⟨(R (R Z577 u92 92) u108 108),(R u96 Z1523 96),(R Z2726 u61 61),Z3837⟩,⟨(R u65 Z821 65),(R Z1875 u5 5),Z2847,Z3970⟩,⟨Z1045,(R u44 Z2121 44),Z3295,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4154,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1102 70),(R u44 Z2239 44),Z3341⟩,⟨(R u1 Z386 1),(R (R (R (R u91 Z1373 91) u92 92) u95 95) u123 123),(R u57 (R u50 Z2497 50) 57),Z3668⟩,⟨Z633,(R u1 Z1655 1),(R u50 Z2766 50),Z3881⟩,⟨(R Z894 u114 114),(R u70 Z1941 70),Z2907,Z4003⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1148 71),(R (R Z2327 u105 105) u125 125),Z3417⟩,⟨Z451,Z1460,Z2594,Z3759⟩,⟨(R u70 Z676 70),(R Z1744 u114 114),(R Z2805 u114 114),Z3921⟩,⟨Z951,(R u7 Z1977 7),(R (R (R Z3103 u92 92) u108 108) u123 123),Z4023⟩⟩,⟨⟨(R u70 Z278 70),Z1212,Z2362,Z3512⟩,⟨(R u107 (R u91 Z510 91) 107),(R u96 Z1508 96),Z2682,Z3806⟩,⟨(R u48 Z746 48),(R (R u100 Z1846 100) u108 108),Z2829,Z3942⟩,⟨Z1009,(R u100 Z2038 100),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4047⟩⟩,⟨⟨(R u71 Z312 71),Z1274,(R u107 Z2420 107),Z3602⟩,⟨Z584,Z1549,(R Z2747 u125 125),Z3858⟩,⟨(R u65 Z832 65),Z1889,Z2854,Z3974⟩,⟨Z1057,(R Z2142 u58 58),(R u96 Z3303 96),Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4119,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1073 6),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3318⟩,⟨(R u7 (R u6 Z318 6) 7),(R Z1294 u58 58),(R u107 Z2427 107),Z3632⟩,⟨(R Z602 u5 5),(R u96 (R (R Z1634 u92 92) u95 95) 96),Z2753,Z3863⟩,⟨(R u50 Z849 50),(R Z1901 u69 69),(R (R Z2880 u52 52) u64 64),Z3979⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4159,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1118 7),(R Z2297 u61 61),Z3375⟩,⟨(R u65 Z411 65),Z1395,(R u121 Z2525 121),Z3701⟩,⟨(R u6 Z650 6),(R u65 Z1679 65),Z2777,Z3897⟩,⟨(R Z919 u27 27),(R u70 Z1950 70),(R u57 Z2927 57),Z4008⟩⟩,⟨⟨(R u6 Z256 6),Z1176,(R u48 Z2332 48),Z3456⟩,⟨Z460,(R (R Z1480 u95 95) u125 125),Z2633,Z3776⟩,⟨(R u7 Z700 7),(R u107 (R u100 Z1777 100) 107),Z2812,Z3930⟩,⟨(R Z974 u52 52),(R u71 Z1997 71),(R (R Z3182 u61 61) u64 64),Z4030⟩⟩,⟨⟨(R u7 Z287 7),(R u57 Z1235 57),(R Z2377 u112 112),Z3524⟩,⟨Z527,Z1513,(R u100 Z2693 100),Z3826⟩,⟨(R Z787 u112 112),(R (R u100 Z1851 100) u108 108),Z2839,Z3948⟩,⟨(R Z1027 u5 5),(R u57 Z2072 57),(R (R Z3258 u123 123) u125 125),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4134,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1086 70),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3323⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R Z1319 u92 92) u122 122),(R u48 (R u44 Z2440 44) 48),Z3642⟩,⟨Z616,(R u96 (R (R Z1638 u92 92) u95 95) 96),(R u50 Z2758 50),Z3874⟩,⟨(R u50 Z860 50),(R u6 Z1918 6),(R (R Z2885 u52 52) u64 64),Z3983⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4163,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1126 7),(R Z2302 u61 61),Z3382⟩,⟨Z428,Z1439,(R u121 Z2532 121),Z3729⟩,⟨(R u70 Z661 70),(R u50 Z1701 50),Z2787,Z3904⟩,⟨(R u91 Z929 91),(R u7 Z1965 7),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4012⟩⟩,⟨⟨(R u6 Z262 6),Z1193,(R u48 Z2341 48),Z3477⟩,⟨Z469,Z1488,(R Z2644 u123 123),Z3786⟩,⟨(R u71 Z717 71),(R u107 Z1786 107),Z2817,Z3934⟩,⟨Z993,(R u71 Z2003 71),(R (R Z3206 u122 122) u125 125),Z4037⟩⟩,⟨⟨(R u71 Z301 71),(R u121 Z1252 121),(R u48 Z2385 48),Z3564⟩,⟨Z548,(R u96 Z1519 96),Z2713,Z3830⟩,⟨(R u1 Z806 1),Z1866,Z2844,Z3967⟩,⟨Z1037,(R Z2086 u43 43),Z3291,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4138,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1095 70),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3333⟩,⟨(R u1 Z376 1),(R (R (R (R u91 Z1370 91) u92 92) u95 95) u123 123),(R u57 (R u50 Z2490 50) 57),Z3661⟩,⟨Z625,(R u1 Z1647 1),Z2762,Z3878⟩,⟨Z873,(R u70 Z1935 70),Z2898,Z3994⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4167,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1139 71),Z2317,Z3388⟩,⟨Z440,(R Z1452 u61 61),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3739⟩,⟨(R u70 Z670 70),(R u100 Z1721 100),(R Z2800 u114 114),Z3908⟩,⟨(R u91 Z939 91),(R u7 Z1973 7),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4016⟩⟩,⟨⟨(R u70 Z272 70),(R u96 Z1200 96),Z2354,Z3501⟩,⟨(R u107 Z504 107),Z1500,(R u100 Z2679 100),Z3801⟩,⟨(R u71 Z730 71),(R u100 Z1835 100),Z2821,Z3938⟩,⟨(R Z1001 u92 92),(R u48 Z2019 48),Z3211,Z4044⟩⟩,⟨⟨(R u71 Z309 71),(R u121 Z1260 121),Z2396,Z3589⟩,⟨(R (R Z578 u92 92) u108 108),Z1525,Z2736,Z3839⟩,⟨(R u65 Z824 65),Z1881,Z2849,Z3971⟩,⟨Z1048,Z2124,(R u96 Z3297 96),Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4155,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1103 70),(R u48 (R u44 Z2242 44) 48),Z3352⟩,⟨(R u65 Z396 65),(R (R (R u91 Z1374 91) u95 95) u123 123),(R u57 Z2499 57),Z3670⟩,⟨(R u6 Z638 6),(R u1 Z1659 1),Z2767,Z3882⟩,⟨(R Z895 u114 114),(R u70 Z1944 70),Z2909,Z4004⟩⟩,⟨⟨(R Z163 u36 36),(R u71 Z1152 71),(R (R Z2328 u105 105) u125 125),Z3437⟩,⟨Z453,(R (R Z1476 u95 95) u125 125),(R (R Z2615 u52 52) u59 59),Z3760⟩,⟨(R u70 Z677 70),Z1746,Z2806,Z3922⟩,⟨Z952,(R u71 Z1988 71),Z3158,Z4026⟩⟩,⟨⟨(R u70 Z279 70),Z1216,Z2363,Z3517⟩,⟨(R u91 Z512 91),(R u96 Z1509 96),(R u100 Z2683 100),Z3817⟩,⟨(R u48 Z752 48),(R (R u100 Z1847 100) u108 108),Z2833,Z3943⟩,⟨Z1013,(R u100 Z2043 100),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4049⟩⟩,⟨⟨(R u71 Z313 71),Z1275,(R u107 Z2421 107),Z3610⟩,⟨Z590,Z1550,(R Z2748 u125 125),Z3859⟩,⟨(R u65 Z834 65),Z1890,Z2855,Z3975⟩,⟨(R u6 Z1060 6),Z2161,(R u96 Z3305 96),Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4120,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1074 6),(R (R Z2168 u105 105) u122 122),Z3319⟩,⟨(R u7 (R u6 Z319 6) 7),Z1303,(R Z2432 u112 112),Z3633⟩,⟨Z609,(R u96 (R (R Z1635 u92 92) u95 95) 96),(R u50 Z2754 50),Z3866⟩,⟨(R u50 Z854 50),(R u6 Z1909 6),(R (R Z2881 u52 52) u64 64),Z3980⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4160,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1120 7),(R Z2299 u61 61),Z3376⟩,⟨(R Z417 u105 105),Z1428,(R u121 Z2528 121),Z3703⟩,⟨(R u6 Z651 6),(R Z1687 u105 105),Z2781,Z3899⟩,⟨(R Z924 u27 27),(R u70 Z1951 70),(R u57 Z2928 57),Z4009⟩⟩,⟨⟨(R u6 Z257 6),(R Z1184 u32 32),(R u48 Z2333 48),Z3458⟩,⟨Z463,Z1481,Z2639,Z3778⟩,⟨(R u7 Z701 7),(R u100 Z1778 100),Z2813,Z3931⟩,⟨(R Z975 u52 52),(R u71 Z1999 71),Z3198,Z4031⟩⟩,⟨⟨(R u7 Z295 7),(R u121 (R u91 Z1246 91) 121),(R Z2379 u112 112),Z3546⟩,⟨(R u44 Z540 44),Z1516,(R Z2695 u114 114),Z3827⟩,⟨(R u1 Z795 1),Z1852,Z2840,Z3957⟩,⟨(R Z1028 u5 5),(R u57 Z2074 57),(R (R (R Z3259 u95 95) u123 123) u125 125),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4135,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1089 70),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z3327⟩,⟨(R u71 (R u70 Z345 70) 71),(R Z1320 u122 122),(R u48 Z2444 48),Z3644⟩,⟨Z618,(R u96 (R Z1639 u92 92) 96),(R u50 Z2759 50),Z3875⟩,⟨(R u50 Z863 50),(R u6 Z1923 6),Z2890,Z3984⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4164,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1127 7),Z2304,Z3384⟩,⟨Z431,Z1440,(R Z2537 u114 114),Z3733⟩,⟨(R u70 Z664 70),(R u50 Z1710 50),Z2788,Z3905⟩,⟨(R u91 Z933 91),(R u7 Z1967 7),Z3052,Z4013⟩⟩,⟨⟨(R u6 Z263 6),(R u96 Z1194 96),(R u48 Z2343 48),Z3486⟩,⟨Z472,Z1490,(R Z2645 u123 123),Z3787⟩,⟨(R u71 Z721 71),(R u107 Z1789 107),Z2818,Z3935⟩,⟨Z996,(R u71 Z2004 71),(R (R Z3207 u122 122) u125 125),Z4039⟩⟩,⟨⟨(R u71 Z302 71),(R u121 (R u91 Z1255 91) 121),(R u48 Z2386 48),Z3566⟩,⟨Z555,(R u96 Z1520 96),(R Z2721 u61 61),Z3833⟩,⟨(R u1 Z811 1),Z1869,Z2845,Z3968⟩,⟨Z1039,Z2117,Z3292,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4139,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1099 70),(R u48 (R u44 Z2235 44) 48),Z3335⟩,⟨(R u1 Z377 1),(R (R (R (R u91 Z1371 91) u92 92) u95 95) u123 123),(R u57 (R u50 Z2493 50) 57),Z3663⟩,⟨(R Z627 u69 69),(R u1 Z1649 1),(R u50 Z2764 50),Z3879⟩,⟨Z876,(R u70 Z1938 70),Z2903,Z3997⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1142 71),(R (R Z2323 u105 105) u125 125),Z3390⟩,⟨Z443,(R Z1453 u61 61),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3749⟩,⟨(R u70 Z673 70),Z1724,(R Z2801 u114 114),Z3917⟩,⟨(R u91 Z942 91),(R u7 Z1974 7),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z4018⟩⟩,⟨⟨(R u70 Z273 70),(R u96 Z1204 96),Z2360,Z3509⟩,⟨(R u91 Z506 91),(R Z1502 u32 32),Z2680,Z3803⟩,⟨Z739,(R u100 Z1837 100),Z2823,Z3939⟩,⟨(R Z1002 u92 92),(R u48 Z2025 48),Z3231,Z4045⟩⟩,⟨⟨(R u71 Z310 71),(R u121 Z1261 121),Z2398,Z3591⟩,⟨(R (R Z579 u92 92) u108 108),Z1526,Z2739,Z3841⟩,⟨(R u65 Z828 65),Z1884,Z2850,Z3972⟩,⟨(R Z1051 u69 69),(R u44 Z2128 44),(R u96 Z3299 96),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4156,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1105,(R u44 (R (R Z2247 u36 36) u43 43) 44),Z3353⟩,⟨(R u65 Z399 65),Z1389,(R u57 Z2502 57),Z3689⟩,⟨(R u6 Z641 6),(R u65 Z1670 65),Z2768,Z3883⟩,⟨Z898,(R u70 Z1946 70),Z2910,Z4005⟩⟩,⟨⟨(R u100 Z187 100),(R u71 Z1155 71),Z2329,Z3443⟩,⟨Z454,(R (R Z1477 u95 95) u125 125),(R (R Z2616 u52 52) u59 59),Z3762⟩,⟨(R u70 Z679 70),(R (R Z1768 u36 36) u43 43),Z2807,Z3927⟩,⟨Z953,(R u71 Z1991 71),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4027⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z1223 57),Z2365,Z3519⟩,⟨(R u107 Z513 107),(R u96 Z1510 96),(R u100 Z2690 100),Z3818⟩,⟨(R Z760 u32 32),(R u100 Z1848 100),Z2835,Z3944⟩,⟨Z1019,(R u100 Z2049 100),(R (R Z3236 u59 59) u64 64),Z4052⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1291 u58 58),Z2422,Z3611⟩,⟨Z596,(R (R Z1555 u27 27) u32 32),(R Z2750 u125 125),Z3860⟩,⟨(R u65 Z837 65),Z1892,Z2856,Z3976⟩,⟨(R u6 Z1063 6),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u96 Z3308 96),Z4114⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
