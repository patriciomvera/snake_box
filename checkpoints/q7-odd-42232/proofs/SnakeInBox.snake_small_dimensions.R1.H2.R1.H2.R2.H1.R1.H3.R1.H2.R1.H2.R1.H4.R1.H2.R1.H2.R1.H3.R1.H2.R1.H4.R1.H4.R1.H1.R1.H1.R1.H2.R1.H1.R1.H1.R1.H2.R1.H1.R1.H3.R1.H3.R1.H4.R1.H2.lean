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
private def s2462924 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 11275378728) (lf 286739) (lf 286739)) (lf 127005875364007) (lf 8486466157489772093574) (lf 132507192090855)) (node (node (lf 1695889) (lf 14630920282) (lf 1695889) (lf 1695889)) (lf 16040468655) (lf 1712209) (lf 3227907)) (node (node (lf 118209782210711) (lf 128656283091016) (lf 118209782210711) (lf 118209782210711)) (lf 170427993604118) (lf 6241869853) (lf 3309875)) (node (lf 14966579355) (lf 1135011022429913244) (lf 1612349146651181094) (lf 3342685))) (node (node (node (lf 172037) (lf 15704563818) (lf 172037) (lf 172037)) (lf 101716705222821) (lf 12175328513094859710530) (lf 132507192074449)) (node (node (lf 1712273) (lf 117657945423896) (lf 1712273) (lf 1712273)) (lf 132503030849705) (lf 14698569875) (lf 3260685)) (node (node (lf 6789122479188201341064) (lf 131956831289446) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297241) (lf 52232909938719) (lf 3506491)) (node (lf 3422871587) (lf 1597507) (lf 128108608430249) (lf 3457383))) (node (node (node (lf 40134926082057) (lf 12214919222) (lf 40134926082057) (lf 40134926082057)) (lf 129205167038635) (lf 6241787981) (lf 3080313)) (node (node (lf 1220629) (lf 136350717116456) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 1761481) (lf 3424537)) (node (lf 120409073868947) (lf 103916399648923) (lf 1810641) (lf 3162439)) (node (lf 29140078370853) (lf 5167947843) (lf 129207851638955) (lf 3539315))) (node (node (node (lf 1417349) (lf 16912539772) (lf 1417349) (lf 1417349)) (lf 499757) (lf 5302214727) (lf 140754468700348)) (node (node (lf 30238650343447) (lf 126456051843126) (lf 30238650343447) (lf 30238650343447)) (lf 1387137825643986964) (lf 1558297154224209946) (lf 3211559)) (node (lf 12684894365) (lf 4094074925) (lf 15772475619) (lf 3375445)) (node (lf 56628003282983) (lf 56630687899719) (lf 1024077) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 12214902838) (lf 1204357) (lf 1204357)) (lf 26940786663461) (lf 44535120453641) (lf 132507192058031)) (node (node (lf 1433759) (lf 15704662122) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 12396716465226540220432) (lf 3449251)) (node (node (lf 1253401) (lf 119861129461846) (lf 1253401) (lf 1253401)) (lf 101717107859607) (lf 8389369885) (lf 3473717)) (node (lf 8191210140627843104918) (lf 105015911309471) (lf 131407277777063) (lf 3318163))) (node (node (node (lf 1220741) (lf 16644087928) (lf 1220741) (lf 1220741)) (lf 6789194545579406164104) (lf 129206375243971) (lf 1153054011731804336)) (node (node (lf 3422724115) (lf 131951596797976) (lf 3422724115) (lf 3422724115)) (lf 1466419) (lf 22817767444) (lf 3211535)) (node (node (lf 50031738707987) (lf 136355146301546) (lf 50031738707987) (lf 50031738707987)) (lf 136901614182553) (lf 6376054815) (lf 3375425)) (node (lf 11208532131) (lf 13356277955) (lf 136904835670185) (lf 3342701))) (node (node (node (lf 110512261243017) (lf 13422878792) (lf 110512261243017) (lf 110512261243017)) (lf 129205167022243) (lf 761933) (lf 3080313)) (node (node (lf 29139004497941) (lf 109963242962996) (lf 29139004497941) (lf 29139004497941)) (lf 12282388643) (lf 14430052505) (lf 3195163)) (node (lf 2214830107) (lf 855787295844155546) (lf 1712289) (lf 3375433)) (node (lf 88253503491431971867082756) (lf 598085) (lf 129207784521898) (lf 3424633))) (node (node (node (lf 1679533) (lf 11275477032) (lf 1679533) (lf 1679533)) (lf 11879686309) (lf 7449731143) (lf 3129438)) (node (node (lf 47832447049751) (lf 138550679928886) (lf 47832447049751) (lf 47832447049751)) (lf 103916265447573) (lf 121510733373595) (lf 3408169)) (node (lf 1302559) (lf 8389107741) (lf 15772442787) (lf 3490133)) (node (lf 88858040197222780681601030) (lf 98530627489893313900199942) (lf 7584211051) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 13422862408) (lf 1335431) (lf 1335431)) (lf 1333091880732508196) (lf 1477224663142154248) (lf 1080995317645164718)) (node (node (lf 1187857) (lf 16644186232) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 132505178579145) (lf 3383707)) (node (node (lf 18143619751945) (lf 136353804124246) (lf 18143619751945) (lf 18143619751945)) (lf 828762948696850582) (lf 14832853149) (lf 3408183)) (node (lf 10625473221738958618640) (lf 105015575691422) (lf 1044962122311188646) (lf 3391845))) (node (node (node (lf 73735) (lf 1105937) (lf 73735) (lf 73735)) (lf 8560118009301034107016) (lf 129207314800843) (lf 1153054011328954544)) (node (node (lf 10134659219) (lf 100066832859176) (lf 10134659219) (lf 10134659219)) (lf 3557187603) (lf 1761367) (lf 3326223)) (node (node (lf 102815008792731) (lf 138555109113976) (lf 102815008792731) (lf 102815008792731)) (lf 1116994424494424216) (lf 14967070879) (lf 3506497)) (node (lf 12013854883) (lf 14161600707) (lf 1117020816129196200) (lf 3441009))) (node (node (node (lf 237585) (lf 15435874311) (lf 237585) (lf 237585)) (lf 3288703019) (lf 14027432133) (lf 16712016057)) (node (node (lf 83417800140907063963435012) (lf 128654940913716) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 6863008549520194945170) (lf 2039961) (lf 3178785)) (node (lf 6241394717) (lf 4094124085) (lf 876643) (lf 3490121)) (node (lf 99517413531813) (lf 109964384813188) (lf 876621) (lf 3539321))) (node (node (node (lf 647185) (lf 12215001142) (lf 647185) (lf 647185)) (lf 1433647) (lf 14966989007) (lf 17249050873)) (node (node (lf 87421443301523) (lf 126456320278586) (lf 87421443301523) (lf 87421443301523)) (lf 846777897163571348) (lf 999920078253867210) (lf 3260715)) (node (lf 2080595991) (lf 103916399665309) (lf 6644342821) (lf 3424599)) (node (lf 100616656707747) (lf 127007486189767) (lf 7584211023) (lf 1089543)))) (node (node (node (node (lf 1597603) (lf 14630821978) (lf 1597603) (lf 1597603)) (lf 1333091880732491784) (lf 128107132035269) (lf 7584210993)) (node (node (lf 663569) (lf 98966247473176) (lf 663569) (lf 663569)) (lf 7583703085) (lf 14698602707) (lf 3293449)) (node (node (lf 1261025489527685128) (lf 131956025983066) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101717107974297) (lf 16980353181) (lf 3522871)) (node (lf 2617548835) (lf 21475328032) (lf 132506789404873) (lf 3539301))) (node (node (node (lf 1122439) (lf 11274616839) (lf 1122439) (lf 1122439)) (lf 10994736874783114616866) (lf 1679437) (lf 1859763)) (node (node (lf 14161207443) (lf 119858042454056) (lf 14161207443) (lf 14161207443)) (lf 3959840803) (lf 188022327394326) (lf 3227927)) (node (lf 120409073885339) (lf 1414163272302936090) (lf 122610245099679) (lf 3391811)) (node (lf 29139809902627) (lf 8338874188302428700867) (lf 7449960491) (lf 3391859))) (node (node (node (lf 1286289) (lf 16107044871) (lf 1286289) (lf 1286289)) (lf 4094042157) (lf 5436465227) (lf 208915598639164)) (node (node (lf 810733705035423876) (lf 102266795671606) (lf 810733705035423876) (lf 810733705035423876)) (lf 29140480991253) (lf 52233044189211) (lf 3326241)) (node (lf 85837127663781805736280084) (lf 33539064504349) (lf 6913024067) (lf 3342667)) (node (lf 1368103) (lf 47833655337027) (lf 925773) (lf 3391869))) (node (node (node (lf 647215) (lf 13422960712) (lf 647215) (lf 647215)) (lf 7449468967) (lf 14966972615) (lf 3162371)) (node (node (lf 118209782161559) (lf 138550948364346) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 999919527894007962) (lf 3309873)) (node (lf 10805829787) (lf 139100905971885) (lf 61029808365639) (lf 3359067)) (node (lf 127005875314855) (lf 127008023109831) (lf 7449960495) (lf 1187973))))) (node (node (node (node (node (lf 548883) (lf 12080021509) (lf 548883) (lf 548883)) (lf 6715398561535624495238) (lf 8486466157489704943750) (lf 132507192090831)) (node (node (lf 1302663) (lf 15435874321) (lf 1302663) (lf 1302663)) (lf 11745452199) (lf 62127843434569) (lf 3293443)) (node (node (lf 6715326495144419672198) (lf 131954818023496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1396146124410372118) (lf 68725718605901) (lf 3375413)) (node (lf 12819095703) (lf 1135011022429847708) (lf 1612345298024710182) (lf 3162463))) (node (node (node (lf 303109) (lf 16107044869) (lf 303109) (lf 303109)) (lf 128104984289445) (lf 12175328519692063703115) (lf 132507192074417)) (node (node (lf 1204243) (lf 119856968712216) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 981902380672499858) (lf 3293453)) (node (node (lf 1269787) (lf 136354877866086) (lf 1269787) (lf 1269787)) (lf 101716973658265) (lf 6376087631) (lf 3522875)) (node (lf 6644097059) (lf 4765294659) (lf 136905372803273) (lf 3506535))) (node (node (node (lf 79790579942186610048679940) (lf 12482723847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 102816082649251) (lf 663629) (lf 3080313)) (node (node (lf 29138736029715) (lf 138549740404776) (lf 29138736029715) (lf 29138736029715)) (lf 12148170915) (lf 2040023) (lf 3490073)) (node (lf 837756402579759250) (lf 105015911211163) (lf 2105565) (lf 3211591)) (node (lf 3020234789) (lf 565315) (lf 130857656139978) (lf 3252619))) (node (node (node (lf 1679493) (lf 10200743953) (lf 1679493) (lf 1679493)) (lf 11879686315) (lf 6375989323) (lf 16980345020)) (node (node (lf 47830836387863) (lf 128655075131446) (lf 47830836387863) (lf 47830836387863)) (lf 1387141674136010772) (lf 122610379350171) (lf 3227943)) (node (lf 12684861589) (lf 4094074909) (lf 15504007363) (lf 3391829)) (node (lf 56628540153895) (lf 56630151012419) (lf 1024045) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 12482723845) (lf 1335429) (lf 1335429)) (lf 22542605918217) (lf 44535120437257) (lf 131407411994831)) (node (node (lf 1695903) (lf 16107044881) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 132505178595529) (lf 3482023)) (node (node (lf 18143619768341) (lf 126458199326806) (lf 18143619768341) (lf 18143619768341)) (lf 105015642742935) (lf 12839492372788972978204) (lf 3506485)) (node (lf 1318945) (lf 105015844192430) (lf 1071984270166999238) (lf 3342687))) (node (node (node (lf 1351813) (lf 16912449541) (lf 1351813) (lf 1351813)) (lf 8560081976655523119240) (lf 129207314784459) (lf 1085498367650955440)) (node (node (lf 1812127763) (lf 136349643374616) (lf 1812127763) (lf 1812127763)) (lf 3691421747) (lf 22817570836) (lf 3244303)) (node (node (lf 10404224882845128286226) (lf 138554169589866) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 833265998702641304) (lf 12913148743045081579550) (lf 3408193)) (node (lf 11476967587) (lf 13624713411) (lf 1117024664621465800) (lf 3285391))) (node (node (node (lf 6198790635083801870468) (lf 14362001415) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 837765199746654370) (lf 14027432139) (lf 3080313)) (node (node (lf 1946361877) (lf 117659824472116) (lf 1946361877) (lf 1946361877)) (lf 12282388627) (lf 16711868569) (lf 3277083)) (node (lf 1946378261) (lf 846779546229620890) (lf 1153043565163184288) (lf 3408201)) (node (lf 95119098552483) (lf 630853) (lf 1071985919098699946) (lf 3449251))) (node (node (node (lf 918828892453732484) (lf 12080021521) (lf 918828892453732484) (lf 918828892453732484)) (lf 12685025453) (lf 7449862223) (lf 25636487262)) (node (node (lf 84022336846697872777953286) (lf 109963645616186) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103915996881045) (lf 122610245066907) (lf 3424553)) (node (lf 2214846491) (lf 68723570810909) (lf 1053968771877191842) (lf 3539285)) (node (lf 88859811084653856798556166) (lf 98531217785703672605851654) (lf 7584211047) (lf 3473791)))) (node (node (node (node (lf 1597575) (lf 14362001413) (lf 1597575) (lf 1597575)) (lf 10920688686960707141640) (lf 1477224663142137864) (lf 1076488969238724782)) (node (node (lf 139273) (lf 16912449553) (lf 139273) (lf 139273)) (lf 3288719401) (lf 16174948557) (lf 3178761)) (node (node (lf 10330320810210796666888) (lf 138552827412566) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 855785096552431766) (lf 139103053766861) (lf 3424567)) (node (lf 10805829785) (lf 4094042145) (lf 1071984270166769830) (lf 3424613))) (node (node (node (lf 188423) (lf 1187975) (lf 188423) (lf 188423)) (lf 1400875) (lf 129207314768067) (lf 811059)) (node (node (lf 10403094675) (lf 102265856147496) (lf 10403094675) (lf 10403094675)) (lf 3959873587) (lf 52232641372183) (lf 3178773)) (node (lf 120407194837147) (lf 1531963) (lf 14967038159) (lf 3522881)) (node (lf 15235080355) (lf 15235342531) (lf 1117024664621220008) (lf 3457393))) (node (node (node (lf 368657) (lf 15436144742) (lf 368657) (lf 368657)) (lf 3020251173) (lf 14832738501) (lf 140754200363192)) (node (node (lf 99516071190675) (lf 131953475846196) (lf 99516071190675) (lf 99516071190675)) (lf 1482805) (lf 16711753881) (lf 3211553)) (node (lf 4093878293) (lf 4094124077) (lf 811075) (lf 3539273)) (node (lf 774711505958748292) (lf 112163408068740) (lf 876589) (lf 3187075))) (node (node (node (lf 385031) (lf 12482723857) (lf 385031) (lf 385031)) (lf 3288719399) (lf 16040730831) (lf 17249050865)) (node (node (lf 100615582834835) (lf 128655343566906) (lf 100615582834835) (lf 100615582834835)) (lf 828761849185206420) (lf 999920078253867162) (lf 3309867)) (node (lf 6375596059) (lf 139100906021045) (lf 565285) (lf 3473751)) (node (lf 127004935774371) (lf 127008023060679) (lf 7584210991) (lf 1106053)))) (node (node (node (node (lf 873787397950718084) (lf 15435874309) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104447402149) (lf 15638012101) (lf 62129856716849)) (node (node (lf 1187977) (lf 100065759117336) (lf 1187977) (lf 1187977)) (lf 7583703081) (lf 14430134467) (lf 3178765)) (node (node (lf 1261025489527668744) (lf 136354072559706) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136901614297269) (lf 1826911) (lf 3359035)) (node (lf 2885984291) (lf 175925887369248) (lf 132506789404841) (lf 3359079))) (node (node (node (lf 1237127) (lf 11275395112) (lf 1237127) (lf 1237127)) (lf 102816082665643) (lf 6241755211) (lf 1728691)) (node (node (lf 12013756563) (lf 126455112319016) (lf 12013756563) (lf 12013756563)) (lf 3959840787) (lf 122609976631447) (lf 3277079)) (node (lf 102815008776339) (lf 1414162721943142426) (lf 1004422578034032798) (lf 3424579)) (node (lf 2751766563) (lf 1613893) (lf 7181459531) (lf 3424627))) (node (node (node (lf 1417361) (lf 16107233392) (lf 1417361) (lf 1417361)) (lf 401453) (lf 5436465223) (lf 17181941980)) (node (node (lf 1237015) (lf 109963377180726) (lf 1237015) (lf 1237015)) (lf 33538661720085) (lf 1558297154291458122) (lf 3227941)) (node (lf 10805813403) (lf 68723570860085) (lf 6913024035) (lf 3178833)) (node (lf 30239321546787) (lf 56629748359235) (lf 925741) (lf 3416479))) (node (node (node (lf 9961593105864873607174) (lf 14362001425) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702699) (lf 16040714439) (lf 3187075)) (node (node (lf 100615985488019) (lf 117661166649416) (lf 100615985488019) (lf 100615985488019)) (lf 30239992635415) (lf 1810525) (lf 3162419)) (node (lf 12819112095) (lf 139100905971869) (lf 61029808365607) (lf 3391835)) (node (lf 100617059360931) (lf 7896134315035445444742) (lf 7449927759) (lf 10200743941))))) (node (node (node (node (node (lf 548899) (lf 12080685108) (lf 548899) (lf 548899)) (lf 8486285992611741450374) (lf 1646665) (lf 132507192090799)) (node (node (lf 1433735) (lf 15436226662) (lf 1433735) (lf 1433735)) (lf 12819226795) (lf 62127843418185) (lf 3350935)) (node (node (lf 7895918115861830975622) (lf 136352864600136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107957927) (lf 68725718605853) (lf 3391797)) (node (lf 14966579351) (lf 1135011022027194524) (lf 1612349146650951718) (lf 3244383))) (node (node (node (lf 565253) (lf 16107217008) (lf 565253) (lf 565253)) (lf 128105521160357) (lf 129206509478091) (lf 132506789224625)) (node (node (lf 1543675923) (lf 126454038577176) (lf 1543675923) (lf 1543675923)) (lf 797232803100295312) (lf 6241689621) (lf 3326221)) (node (node (lf 50031738724379) (lf 138553901154406) (lf 50031738724379) (lf 50031738724379)) (lf 136901614280873) (lf 6376087583) (lf 3277117)) (node (lf 3422904355) (lf 5033730115) (lf 136905372803241) (lf 3178861))) (node (node (node (lf 79791760533807327459983364) (lf 12483354682) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129204361715875) (lf 6241755205) (lf 3080313)) (node (node (lf 1677893651) (lf 100067638165556) (lf 1677893651) (lf 1677893651)) (lf 12148170899) (lf 1761433) (lf 3522841)) (node (lf 981871590655615122) (lf 855787295844221098) (lf 1810593) (lf 3227975)) (node (lf 3557105701) (lf 5167980613) (lf 130857656139946) (lf 3375481))) (node (node (node (lf 1417373) (lf 10201735192) (lf 1417373) (lf 1417373)) (lf 11611234469) (lf 7449731147) (lf 25636487262)) (node (node (lf 47832447000599) (lf 131953610063926) (lf 47832447000599) (lf 47832447000599)) (lf 101716973740197) (lf 121510733439179) (lf 3309863)) (node (lf 14832345237) (lf 8389107765) (lf 15504007331) (lf 3424597)) (node (lf 56628540137507) (lf 56630687883331) (lf 13429788193594112835628) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 12483338298) (lf 1597573) (lf 1597573)) (lf 26940786663433) (lf 1477224663142154308) (lf 131407411994799)) (node (node (lf 1695919) (lf 16107315312) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 16174948559) (lf 3514795)) (node (node (lf 13745439023113) (lf 128657222615126) (lf 13745439023113) (lf 13745439023113)) (lf 855785096552530086) (lf 14832853197) (lf 3522869)) (node (lf 2214846489) (lf 105015844192414) (lf 1071984270166999206) (lf 3514795))) (node (node (node (lf 1613957) (lf 16912523388) (lf 1613957) (lf 1613957)) (lf 8560118005452542083208) (lf 120410416439491) (lf 1153054011731607728)) (node (node (lf 3422740499) (lf 138548666662936) (lf 3422740499) (lf 3422740499)) (lf 3959857203) (lf 186923151294484) (lf 3260687)) (node (node (lf 10404368998033204142098) (lf 136355548954736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1116994424628740264) (lf 14967070935) (lf 3440961)) (node (lf 15235063971) (lf 15235326147) (lf 1117024664621465768) (lf 3309935))) (node (node (node (lf 7379382255801213173892) (lf 14362402902) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053937981860438178) (lf 13758980293) (lf 17249018089)) (node (node (lf 3556974613) (lf 119858847760436) (lf 3556974613) (lf 3556974613)) (lf 12550824099) (lf 2040009) (lf 3522845)) (node (lf 2214830101) (lf 855786745484361882) (lf 1859683) (lf 3424585)) (node (lf 99517145063587) (lf 112713432342723) (lf 925803) (lf 3473785))) (node (node (node (lf 253969) (lf 12080783412) (lf 253969) (lf 253969)) (lf 12684992677) (lf 14027448523) (lf 25636487262)) (node (node (lf 84023517438318590189256710) (lf 117660227125306) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 6936804533563976614036) (lf 122610245001371) (lf 3457321)) (node (lf 2214846487) (lf 95509714816837451367415836) (lf 811077) (lf 3359063)) (node (lf 88859811120685952352403462) (lf 98531217821735768159698950) (lf 62129856897103) (lf 3539327)))) (node (node (node (node (lf 1335443) (lf 14362386518) (lf 1335443) (lf 1335443)) (lf 1333088032240467976) (lf 114912455614601) (lf 1974385)) (node (node (lf 270353) (lf 16912621692) (lf 270353) (lf 270353)) (lf 7583703087) (lf 16174948553) (lf 3211529)) (node (node (lf 1261025489527685140) (lf 126458467762266) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 855784546461073558) (lf 139103053766813) (lf 3473719)) (node (lf 725166411895472272) (lf 175925887369248) (lf 1071983720075411622) (lf 3457381))) (node (node (node (lf 319495) (lf 10200743943) (lf 319495) (lf 319495)) (lf 32438747504683) (lf 981897982156300482) (lf 24831082546)) (node (node (lf 14161191059) (lf 109962437656616) (lf 14161191059) (lf 14161191059)) (lf 3691405347) (lf 188022797295686) (lf 3227925)) (node (lf 102814874558611) (lf 1414163272303001642) (lf 14967038111) (lf 3547567)) (node (lf 8338730055520019054755) (lf 14161633475) (lf 1925227) (lf 3482023))) (node (node (node (lf 630801) (lf 15704342535) (lf 630801) (lf 630801)) (lf 368683) (lf 990906280989769924) (lf 2072701)) (node (node (lf 99516339658901) (lf 136351522422836) (lf 99516339658901) (lf 99516339658901)) (lf 33538661834789) (lf 136353804779672) (lf 3244321)) (node (lf 6241361941) (lf 4094124061) (lf 811043) (lf 3162443)) (node (lf 810742502000967812) (lf 112163609419908) (lf 8389484621) (lf 3219847))) (node (node (node (lf 385055) (lf 12483436602) (lf 385055) (lf 385055)) (lf 7449485359) (lf 13893198023) (lf 17249018097)) (node (node (lf 118207768879251) (lf 131953878499386) (lf 118207768879251) (lf 118207768879251)) (lf 846776247694688404) (lf 999920078253801626) (lf 3178801)) (node (lf 6375596055) (lf 139100906021037) (lf 195719646969892) (lf 3490135)) (node (lf 100617059377319) (lf 127007486173379) (lf 7449960551) (lf 1187845)))) (node (node (node (node (lf 1089541) (lf 15436128358) (lf 1089541) (lf 1089541)) (lf 101716705222823) (lf 8560226109437932765320) (lf 1657386792661942320)) (node (node (lf 1319057) (lf 102264782405656) (lf 1319057) (lf 1319057)) (lf 91882494582086001678942224) (lf 14430134419) (lf 3195149)) (node (node (lf 10268893321) (lf 138553095848026) (lf 10268893321) (lf 10268893321)) (lf 101717107875993) (lf 52232909938767) (lf 3391803)) (node (lf 3422855203) (lf 21475229728) (lf 136904835915977) (lf 3408231))) (node (node (node (lf 1368199) (lf 12080021511) (lf 1368199) (lf 1368199)) (lf 129204361732267) (lf 630859) (lf 15168323762)) (node (node (lf 14161240211) (lf 128654135607336) (lf 14161240211) (lf 14161240211)) (lf 92484965266054652776169490) (lf 118211661586583) (lf 3375385)) (node (lf 120407194820755) (lf 105016045559979) (lf 1827025) (lf 3457347)) (node (lf 29140078338083) (lf 4899512387) (lf 7181459499) (lf 3473779))) (node (node (node (lf 1679505) (lf 16643981319) (lf 1679505) (lf 1679505)) (lf 4094009381) (lf 6376005711) (lf 17181941948)) (node (node (lf 30238247673875) (lf 117659958689846) (lf 30238247673875) (lf 30238247673875)) (lf 1387141674136125476) (lf 1558297154291458074) (lf 3309861)) (node (lf 10537361557) (lf 68723570860077) (lf 7181459523) (lf 3211601)) (node (lf 56627600613411) (lf 47834058006599) (lf 8389533773) (lf 3441021))) (node (node (node (lf 1302673) (lf 14362484822) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 16040845519) (lf 3195139)) (node (node (lf 118208171532435) (lf 119860189937736) (lf 118208171532435) (lf 118208171532435)) (lf 170427993702438) (lf 6241869901) (lf 3227955)) (node (lf 10671579287) (lf 851282596235411612) (lf 61029808136231) (lf 3490139)) (node (lf 127005338427555) (lf 8486430125394151096454) (lf 7449927727) (lf 10201636888))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12214255621) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 40136939708425) (lf 132507192058063)) (node (node (lf 1695879) (lf 15704342545) (lf 1695879) (lf 1695879)) (lf 16040452267) (lf 12396576851988690042896) (lf 3416479)) (node (node (lf 7896026202252887867526) (lf 138551887888456) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 105015777091751) (lf 8389369933) (lf 3424565)) (node (lf 14966841503) (lf 105015911309487) (lf 128108608643271) (lf 3277151))) (node (node (node (lf 1122437) (lf 16643981317) (lf 1122437) (lf 1122437)) (lf 128105521225897) (lf 120410282221763) (lf 1153054011731804368)) (node (node (lf 1812111379) (lf 128653061865496) (lf 1812111379) (lf 1812111379)) (lf 1080961229026328720) (lf 22817767492) (lf 3162383)) (node (node (lf 50031738740763) (lf 131957099724906) (lf 50031738740763) (lf 50031738740763)) (lf 136901614280857) (lf 6376054863) (lf 3350935)) (node (lf 6644129827) (lf 11880144576919061954627) (lf 132506789159081) (lf 3309933))) (node (node (node (lf 79791760605864921497911300) (lf 13422362631) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129205167055019) (lf 630853) (lf 3080313)) (node (node (lf 3556941843) (lf 102266661453876) (lf 3556941843) (lf 3556941843)) (lf 12550856883) (lf 16711868617) (lf 3162395)) (node (lf 1286173) (lf 855787295844221082) (lf 2105553) (lf 3342663)) (node (lf 3557138469) (lf 5167980613) (lf 130857655943338) (lf 3408249))) (node (node (node (lf 1679517) (lf 11274616849) (lf 1679517) (lf 1679517)) (lf 12684992683) (lf 6375989319) (lf 3129454)) (node (node (lf 47832446984211) (lf 136351656640566) (lf 47832446984211) (lf 47832446984211)) (lf 103916265447589) (lf 121510733439131) (lf 3375401)) (node (lf 14832607389) (lf 8389107757) (lf 15772442819) (lf 3473749)) (node (lf 56628540203047) (lf 56630687948871) (lf 1957999) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 13422362629) (lf 1204359) (lf 1204359)) (lf 26940786647049) (lf 1477220814650114056) (lf 1080995317913600174)) (node (node (lf 927837191354318982) (lf 16643981329) (lf 927837191354318982) (lf 927837191354318982)) (lf 8781505959783715651750) (lf 14027432137) (lf 3547567)) (node (node (lf 18143619768329) (lf 131955757547606) (lf 18143619768329) (lf 18143619768329)) (lf 855785096552530070) (lf 16980353243) (lf 3359031)) (node (lf 2214830105) (lf 105015844126878) (lf 8781695141208057757862) (lf 3375461))) (node (node (node (lf 1105927) (lf 1187847) (lf 1105927) (lf 1105927)) (lf 8560118009301034123400) (lf 129206509461699) (lf 9445818464106941382832)) (node (node (lf 3422773267) (lf 98967321215016) (lf 3422773267) (lf 3422773267)) (lf 3557187619) (lf 186923151294484) (lf 3293455)) (node (node (lf 10404369013426366930962) (lf 138554572243056) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1116994424628641944) (lf 14967070927) (lf 3473729)) (node (lf 11476983971) (lf 13624729795) (lf 1080992019110232232) (lf 3342703))) (node (node (node (lf 7379454313395251101828) (lf 14630838362) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1417261) (lf 14832738507) (lf 17249018041)) (node (node (lf 3557007381) (lf 126455917625396) (lf 3557007381) (lf 3557007381)) (lf 12550824083) (lf 1646745) (lf 3522847)) (node (lf 4093911069) (lf 1548349) (lf 843875) (lf 3457353)) (node (lf 99517413499043) (lf 918844288368394372) (lf 1024107) (lf 3506553))) (node (node (node (lf 385041) (lf 12214255633) (lf 385041) (lf 385041)) (lf 846773498580123812) (lf 14027448519) (lf 141304224751857)) (node (node (lf 84023517546408279781031942) (lf 119859250413626) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 846777897163571364) (lf 120410684874907) (lf 3195179)) (node (lf 6375612447) (lf 103916399665325) (lf 811045) (lf 3408215)) (node (lf 96218610196643) (lf 127007083520195) (lf 62129856897071) (lf 1105925)))) (node (node (node (node (lf 1597587) (lf 14630469637) (lf 1597587) (lf 1597587)) (lf 1333091880732508168) (lf 15638012103) (lf 7584211025)) (node (node (lf 401425) (lf 92369177608216) (lf 401425) (lf 401425)) (lf 3288703017) (lf 8855378520966094717072) (lf 3227913)) (node (node (lf 1261021641035644936) (lf 128657491050586) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101717107974313) (lf 16980353229) (lf 3506487)) (node (lf 1335331) (lf 21475328048) (lf 136905372803303) (lf 3506533))) (node (node (node (lf 581639) (lf 10201653272) (lf 581639) (lf 581639)) (lf 58827831894059) (lf 1053955576194228418) (lf 1859795)) (node (node (lf 10403111059) (lf 117659019165736) (lf 10403111059) (lf 10403111059)) (lf 3691405331) (lf 188022797295638) (lf 3277077)) (node (lf 120407060603027) (lf 1414163272303001626) (lf 122610245099727) (lf 3359043)) (node (lf 1351717) (lf 15235375299) (lf 7449960523) (lf 3359091))) (node (node (node (lf 9887797121271134814212) (lf 15704580202) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288703013) (lf 1695823) (lf 8389369917)) (node (node (lf 702645114753925252) (lf 138550545711156) (lf 702645114753925252) (lf 702645114753925252)) (lf 33538661834773) (lf 1794139) (lf 3277089)) (node (lf 6241624093) (lf 8389107771) (lf 7181492323) (lf 3195211)) (node (lf 810742502202318980) (lf 1630279) (lf 1024113) (lf 3375485))) (node (node (node (lf 647199) (lf 13422362641) (lf 647199) (lf 647199)) (lf 7449468971) (lf 16040714443) (lf 141304157634800)) (node (node (lf 100615985504407) (lf 136351925076026) (lf 100615985504407) (lf 100615985504407)) (lf 846777897163456660) (lf 990912328639266970) (lf 3211569)) (node (lf 10551960966121102983190) (lf 139100906021021) (lf 1892455) (lf 3539287)) (node (lf 127005338443943) (lf 127008023044291) (lf 7449960527) (lf 1089553)))) (node (node (node (node (lf 73733) (lf 15704342533) (lf 73733) (lf 73733)) (lf 128105521160359) (lf 1663051) (lf 141303419363561)) (node (node (lf 1450129) (lf 109961363914776) (lf 1450129) (lf 1450129)) (lf 132503030849709) (lf 14698569923) (lf 3244301)) (node (node (lf 12416393365) (lf 128658296356966) (lf 12416393365) (lf 12416393365)) (lf 136901614297257) (lf 6376087639) (lf 3440955)) (node (lf 2886000675) (lf 175925887369248) (lf 136904835915945) (lf 3424615))) (node (node (node (lf 1630343) (lf 12080701492) (lf 1630343) (lf 1630343)) (lf 129204227498147) (lf 5436448837) (lf 2039929)) (node (node (lf 7748434236364146507923) (lf 131952670539816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282405043) (lf 999917328870719638) (lf 3408153)) (node (lf 120409073901723) (lf 105016045559963) (lf 2105567) (lf 3490115)) (node (lf 3557072931) (lf 4899512387) (lf 131407411765419) (lf 3506547))) (node (node (node (lf 1286277) (lf 16644104312) (lf 1286277) (lf 1286277)) (lf 368677) (lf 7449747535) (lf 140754468700348)) (node (node (lf 47830433718291) (lf 119858981978166) (lf 47830433718291) (lf 47830433718291)) (lf 1387141674136125460) (lf 1558296054712582170) (lf 3162407)) (node (lf 12684861595) (lf 68723570860061) (lf 7181459491) (lf 3342673)) (node (lf 30239724216359) (lf 56630151028807) (lf 8389533741) (lf 3473789))) (node (node (node (lf 1433745) (lf 14630469649) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 8781650092566125297862) (lf 3219847)) (node (node (lf 118209782145171) (lf 126457259802696) (lf 118209782145171) (lf 118209782145171)) (lf 170427993702422) (lf 8389369947) (lf 3277107)) (node (lf 12819095707) (lf 1135011022429913260) (lf 1612349146651181126) (lf 3195229)) (node (lf 127005875298467) (lf 8486466154191170060422) (lf 110620845065368920025317422) (lf 11274616837))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f12499c1f90b21 0x18d432187b70fca 0x24de34487dc926b 0x1aa249cc6a900f5) (w 0x1c03d867d0faa 0x7960f281e71277 0x1d6a499c6391265 0x1f14320493d8fa6)) (q (w 0x1db44a0c691127f 0x24f649e86a69287 0x1f144a2c7e50e1d 0x252632382fd128f) (w 0x15c33c87d30d35 0x33c4a6c0071297 0x159c21985c8929f 0x254e33c800692a3))) (q (q (w 0x1a724aac67b018e 0x1aa44abc0570cfe 0x1a743ea86d292b3 0x1aa34ec0570322) (w 0x71c4a5495b8a26 0x1a443b0494b800e 0x1a1c3b184a892bb 0x25862b0863c92bf)) (q (w 0x258e343870505bd 0xbf24b2c95d0ed9 0x39417f496783c6 0x25ae345879492d3) (w 0x12a24b6c14109e5 0x1ed43d0496f8182 0x1f1a4b9c71512e3 0x25de3c889758fb6)))) (q (q (q (w 0x25e631d834109e5 0x1b9e3cd87e50dcd 0x172a4bdc28d011d 0x167c2c8497d8c02) (w 0x9242e5497f83e6 0x25ee23d897a9303 0x19fc33e8553000d 0x260e227865a8cff)) (q (w 0x1e6a4c2c3c90ae9 0xd6c16e49878fca 0x1eac3784989855a 0xafc18d83108de3) (w 0x25d64ba87049317 0x1f8c333498d8c8e 0x1f144c8c691131f 0x136a4cac64b1327))) (q (q (w 0x1f8c334499789f6 0x266e3e289998d22 0x1f0c3a2499d8c96 0x267e3e587e88e8b) (w 0x11ac2bf49a18ee2 0x192a4d1c3e7096a 0x1d424d2c68b0f9a 0x269437647518d1a)) (q (w 0x8c01082e0934b 0x26a61548634934f 0x1fbc1c48387011d 0x1a4438d49ab8fea) (w 0x26b613c86668e37 0x1f32371c7c30dc5 0x15d24d7c74f0f6a 0xf7c2bf49b18a9e))))) (q (q (q (q (w 0x25de4bb86469367 0x261c3e249b58aea 0x1f943f149b78afe 0x26524ddc7c51373) (w 0x25ac38449bd8bd6 0x27063ed8762937f 0x1e3438549c38e96 0x1d9a4e3c769138b)) (q (w 0x272625587950f6a 0x12ac4e5c68d0ed1 0xafc18b8310939b 0x1f6c38282e0939f) (w 0x19124e8c6470f8e 0x1f1c32249d39376 0x275e3b189d58d0e 0x1632386c68f0e19))) (q (q (w 0x250438749d98bce 0x1a1c3b184aa8e1f 0x844eec7c713b7 0x269410a49df804a) (w 0x278e4a2870293c3 0x279601280210955 0x1f1c4f3c7db0fb1 0x27ae325865913d3)) (q (w 0x1eda4f6c3f7097d 0x27be31a87030fca 0x1962376c68b0dd9 0xc6c18749f186ae) (w 0x123431649f3857e 0xf840fc881a93eb 0x1d2c10a840f0ffe 0x12ac3b186870dd2)))) (q (q (q (w 0x7c4c584cd101e 0x27de01280230042 0x27e625a84690cc9 0x1b224fdc9990e05) (w 0x4b435486c98faa 0xb041a346a980f6 0x19a4235866693fb 0x1f243e5872c93ff)) (q (w 0x1b1e3e986c69403 0x199a501c6890f91 0x267c3334a058bd6 0x28263c686c2940f) (w 0x1f6c3c84a0b8f9e 0x1992506c74b0f23 0x1f6c3824a0f93a6 0x284622f86648e0b))) (q (q (w 0x23a509c7050e55 0x7e44e74a158512 0x28661f9858a942f 0x27de4c581d913ed) (w 0x160250dc1f90b19 0x160a50ec54f0bd6 0x153c2bf4a1f8a9e 0xf84511c5eb1443)) (q (w 0x289e49b8764944b 0x26c249bc9370e0d 0x2612514c0250046 0x1e3c2ba4a2b9392) (w 0x1962516c7e30d22 0x1f2c3754937926e 0x28be2fd86648dd7 0x24fc348879b143d)))))) (q (q (q (q (q (w 0x28ce0a0834c9463 0xd1a51ac41f09bd 0x130c4094a37869e 0x28ee514881a9473) (w 0x208a51ec6390b89 0x19c433a882b0bae 0xd9432e882a947f 0x1a3438582e3069e)) (q (w 0x27dc40189e50ed2 0x36c51f80230042 0x27de51c80e5100e 0x1a1603d86850d61) (w 0x277c32246b18f16 0x1e0e3e9878293bf 0x27de4fb89df104d 0x1912508c45d1421))) (q (q (w 0xaac4e849dd93ba 0x15fa4e8c0230042 0x28fe2ab8a3987c2 0x1e3a520c5971475) (w 0xa6c10c4a43930e 0x27dc26887fa948b 0x1db63f2876c948f 0x1b9e2c186e70429)) (q (w 0x12d23b8c7cb0ee1 0xa6c1cb4a499342 0x291e52388269497 0xc42526c9b90fad) (w 0x15842c54a4f83b2 0x1a2c3ca857494a3 0xc9c3294a538ece 0x15340ec858c94ab)))) (q (q (q (w 0x296613a839c94af 0x165252dc5cf103d 0x179c5074a5d83b2 0x1d3e3da874e94bf) (w 0x189a530c1f10621 0x1992531c6310502 0x16642c64a658bce 0x29a61f8858a94cf)) (q (w 0x21f228ac51512b5 0x1824317495b8986 0x133426188fa94d7 0x29be4c1843494db) (w 0x29c630481fd0b19 0xdfa539c1f9045d 0xf4a1bfc38100ca 0x1d521c0c3ab089a))) (q (q (w 0x1e243d647558fa6 0x1eb603d85ff0d5e 0xb7a3ecc9d50fb1 0xd9432c4a75819a) (w 0x1f3c4e584a894ef 0x29ee1f084b494f3 0x12a24a9c67b12a5 0x19044484a7d819a)) (q (w 0x2a0628d854a94ff 0xc52541c69b00ad 0xd4416e4a8583f2 0x7642c04a87855a) (w 0x1e6a544c22b0bce 0x33425549419282 0x1fc309862c9517 0x15dc050809f0102))))) (q (q (q (q (w 0x2a3e2fa8580951b 0x19043e286910f36 0x8c40ec864d1122 0x154404f809b0452) (w 0x2a4e2fa86669523 0x19043e286910fc6 0x2a443278891152b 0x2a360db8889151a)) (q (w 0x3a4548c2ab05fd 0x2a662e6888c952f 0x12e2546c889151a 0x95c1cb4a9b81ca) (w 0x1ea54fc25d153b 0x1f5433e495992b2 0x2a861b183988cfb 0x101e25c8407022d))) (q (q (w 0x18aa54cc59b1531 0x1f8c3338aa38bce 0x27c32287c50d22 0x2a642e6888d0142) (w 0x2a6654688851112 0xbf4552ca070e25 0x21b41558634954f 0x8c40fc832510e2)) (q (w 0x2a64448859f0456 0x27c04d8a8d110a 0x1ee40db88890aa2 0x21d41598634951b) (w 0x19bc32d4a9986e6 0x314065894c9553 0x2aae41787f50122 0xf24556c4cd10f1)))) (q (q (q (w 0x12ac06082f2955f 0x129a558c5511352 0x22345548ab389f6 0x2abc2e785cd112a) (w 0x46a554c7631112 0x12aa557c39f041e 0x251c17f4ab58792 0x2ade0f18582928f)) (q (w 0x21c255cc4fb0cc5 0x47c18c82f51532 0x15c0c78aae9533 0x1c33c867b0d36) (w 0x1fd404883c3094a 0x19e60dd81c3105e 0x223433dc6730cb5 0x225427d869b8b9a))) (q (q (w 0x2aaa557c8890b9e 0x174425384a90786 0x225454c8865155e 0x15444d481b70b9e) (w 0x70c0dd81c510da 0x1d8c3dc8a8d10d2 0x1b0c33c4a999112 0x1f3c344868d0e5a)) (q (w 0x35c05186470f92 0x21e425484cf10ca 0xbbc1e480c1069e 0x26a454c8ab105e6) (w 0x154402c87f90ba2 0x1ee43b181b71112 0x2a3443481c510da 0x103a33ccaa91122))))))) (q (q (q (q (q (q (w 0x19e2346c3bf07b2 0xafc17746c393aa 0x25743db49a98636 0xbf24aec6350956) (w 0x130c44849d58556 0x2a6633a862c951b 0x199c2f385e9111a 0x1a1c3f386c31122)) (q (w 0x2224050809f0cf2 0x1b0e2e788948cf3 0x17d42bf4aa99112 0x1a3e3478732955f) (w 0x13e2399c98d05c5 0x143c32f4ab1886e 0x2af60ff85909577 0x194a55fc1ff0b29))) (q (q (w 0x25dc4c24ac1864a 0x2b0e18f831092ef 0x1c0a562c4a10285 0xc7c5394ac78eda) (w 0x15fa564c09f0136 0x13ec32d4acb8bce 0x1a2c3b384a7159b 0x21e41e489850f2a)) (q (w 0x19e44448551099a 0x21c2554caa90c9a 0x19b2567c0db13e6 0x18bc2a585e70a36) (w 0x28404f809d0cea 0x152c33886c295a3 0x22342f4866d0a36 0x1d9c25384fb15a2)))) (q (q (q (w 0x1e54348868b0fc6 0x21e41e489850f1e 0x1544050809d099a 0x1a2e55486791112) (w 0xb7a361c3c9094d 0x250c25b4795958e 0x20cc05c81049287 0x39425b4aa980fa)) (q (w 0x2b463b687c4958f 0x26c2569c29b042d 0x7145224ad5838a 0x7141714ad78082) (w 0x2b6e1a7865895b3 0x1fe420183d30839 0x26c040883300ba 0x259425344038142))) (q (q (w 0x25961f083c9096a 0x2b763b787db0f71 0x2b7e00a80170ad5 0x1a4634887b70c69) (w 0x1ede3ba878d0e2d 0x2672570c351066d 0x29e43234ae38a36 0x2612572c0cd14f3)) (q (w 0x2b9e0e282dd137e 0x1fa4574c7cb0f3d 0x1c4e3e5871295d7 0x19a417e8aed8fd2) (w 0x2bc60f1858095df 0x1b0a579c0cd05c1 0x1992343c6870ec6 0x1a263cf86890fd2))))) (q (q (q (q (w 0x2b2a57acadf0c79 0xaac16e4acb87ae 0x26062b4898095ef 0x1f5a57cc1c505b9) (w 0x2bf632c8afb9332 0x293432c4aff86ca 0x2c062eb888c949b 0x29da49bc93705b9)) (q (w 0x5045584b038fb2 0x173c4444ab1802e 0x2c1e2f3862c960b 0x1e863da87a10afd) (w 0x2c261f084b50ee6 0x1902585c7e90cd1 0x1aac03d49b7936e 0x190434387c68d57))) (q (q (w 0x2c3628f899c8d0f 0x25143b04b0f9102 0x5400c84a29623 0x2b1c3db82fe9627) (w 0x292433247b781ca 0x2c5e2f583e1162b 0x170a58cc3e11441 0x2214532868b0ac2)) (q (w 0x147c26d8965083e 0x1d843f287790fc6 0x133443c83c9094e 0x220427d8b0f1122) (w 0x275e4eb84a68fc7 0x1da63b489c505bd 0x1304448868710f1 0x13ec3f1887d12b6)))) (q (q (q (w 0x1ece3da87b28fc7 0x16324e2c5e70ccd 0x18044444a6583e6 0x28404f85cf0c56) (w 0x19944cf87ba961f 0x267e2a785eb0c6a 0x199258dc7b30e5d 0x25c43b94b1d9376)) (q (w 0x2c8628787e2963f 0x1712591c3c90819 0x175c44a4b258bce 0x50a594cb21164f) (w 0x15844444b2b8176 0x2cb62f585e9110a 0x1c62597c5c10699 0xaac4a347198e6a))) (q (q (w 0x2cc61a789ea928f 0x18b2599c70f0601 0x1f2c3f48b35938a 0x190c050809f0f92) (w 0x1f26594888d0a86 0xe723a6c7cb0e99 0x170427c4b378536 0x1f244ad88908b83)) (q (w 0x1e863d087ea8f93 0x1e4a360c7cb0d81 0x17a44c747938f96 0xb1c31e495b8fca) (w 0x165c594888c931f 0x2ce621985c29653 0x2cee2b0858b07f6 0x2c023b2c7cb0ec9)))))) (q (q (q (q (q (w 0x2042028b3b0c02 0x225459484b11066 0x1f2434587e30a1e 0x169431747e3955a) (w 0x179c020888d10d2 0x1d2c2bf840f0bae 0x1d8c3f287db0f36 0x153c1e484a70ec2)) (q (w 0x21e41f080a1013e 0x150c26884cd10ca 0x1f243f1888509f6 0x13ec4f84763912a) (w 0x1d8e59087628f37 0xb723e4ca53094d 0x1eac35d47e3855a 0x2ab603d80eb0d5a))) (q (q (w 0x2234587c599161d 0x275c1e488790bae 0x22543b1889109f6 0x2b7425a4b299642) (w 0xeac21b4add8c6a 0x1a9e3e986a69677 0x2cf62a78551123d 0x13cc27a83b5086d)) (q (w 0x2cfe0c184be876b 0x2d0615682ab11b1 0x28525a1c3c90f91 0x28342074a15807a) (w 0x270e4e1840e941b 0x2b023dcc7b90c69 0xacc17e4b458b4a 0x2d261ab88f2968f)))) (q (q (q (w 0xbcc177816301ad 0x2d360c3838e9697 0x2d3e033806906f9 0x1aa5a8c45b0969) (w 0x25ea5a9c5170a32 0x11ec3154b558712 0x1e7a5abc3fb08de 0x2d662c28a07940e)) (q (w 0x2d6e31987a10ccd 0x19a255ec5651579 0x2241c54b5d8a52 0x7fc18a438b871a) (w 0x2d7e1598336871b 0x1e7e3e5879f0b01 0x1d025b0c1f90619 0x2f457a47418fa6))) (q (q (w 0x2bd62a78580817b 0xd125b1c4990c79 0x24f403d4b658492 0x2d9e141834c927b) (w 0xbf25b4c2470689 0x28f41a24b6b84e6 0x19f633e8006947b 0x12d25b6c63b068d)) (q (w 0x1e243514b6f8a3e 0x15842ca46a380ae 0x2dce13c82fc96e3 0xd1a353c6a700f5) (w 0x1f2c3834b758302 0x170a5bbc2dd0e0f 0x2de621885610c16 0x11ce31484730c61))))) (q (q (q (q (w 0xe125bdc3f90b29 0xb41c04b7d80d2 0x11362268b3a8703 0x7520e9c02b03a5) (w 0xb41ea41d58056 0xf3e01683ce87ab 0x8121e9c02d07a5 0xac0eb4205807a)) (q (w 0xa9e04f82a683af 0x80a06cc02901b1 0xec0834203807a 0x41601d8104820f) (w 0x25ea081c03b0205 0xe4026497b807e 0x12e01c804a809b 0xa920cac09d0329))) (q (q (w 0xa406b42a5813e 0x125e050849681af 0xf42027c039009d 0xfc1fe43d1805a) (w 0x100601f840087fb 0xfea1ffc03f07fd 0x167c56443fb807e 0x34601080d09593)) (q (w 0x1222023c01f008d 0x7c02144898132 0x11600f80448087 0x121a4bfc56512fd) (w 0xdc1f544878132 0xfb601b83ec87d7 0x7b21f4c03707d1 0xd40f441ed806a)))) (q (q (q (w 0x7ae01a81ea83d3 0x3ba075c03301d5 0x8c0e440ef8066 0x64604a81908393) (w 0x25f214ec0970539 0xcc076497d8ac2 0x29c62b28a7081db 0x2d521c6c2c90719)) (q (w 0x12845584b3b807e 0x2f605d80bc9563 0x7925aac03f16ad 0x1a0400341e5806a) (w 0x1e34180068d03 0x15a341c6a100ad 0x1a9402b469f8d3e 0x1a86356807a80af))) (q (q (w 0x56203dc6af00f5 0x1b3c0bb41598d9a 0x1a9638082bc82ef 0xaf2356c6fd0579) (w 0x1bfc15e46af8df6 0x1b3639b83a6857b 0xe9a367c73f074d 0x1ce41d346fb8e76)) (q (w 0xe9e39e83a68dfb 0x18d237fc7bd0c69 0x1efc31a47018f76 0x18d63e086348e6f) (w 0x1dd21d3c7b5074d 0x1e343be47398f1a 0x1b3e3c686ce8e77 0x1c8a362c7350d89)))))))) (q (q (q (q (q (q (q (w 0x1cd40ac47238e6a 0x5de39a817682b3 0x1b3239ac7e50ef1 0x1f6c38e46cd8fca) (w 0x1cf63ed877a8e3b 0x1ee237ec7db0df9 0x1f2c37d473f8fb6 0x1c063e587008df7)) (q (w 0x1aba36fc7d30dbd 0x1f5437746af8fa6 0x1d5e3ea87568ddf 0x1a5a3bac7d50efd) (w 0x1f0c35a46978f86 0x1ae63e186b88d6b 0x1a0236dc7c30db5 0x1f0c35646818f86))) (q (q (w 0x1a0e3d586828d5b 0x1a62350c7ab0d41 0x1e2400346998f12 0x1ee3c4807a800f) (w 0x15a36cc7270db1 0xec00d40578e4e 0x21e043801a8077 0x6a393c7ef0035)) (q (w 0xe400d402f805e 0xf601e801a8073 0x6a01fc03f0035 0x21400d40838106) (w 0x1de6418801a810b 0x6a3bdc8330035 0x211400d477d909e 0x1e2641d801a8eff)))) (q (q (q (w 0x6a3c6c8530035 0x20fc00d47ab906e 0x1ee6424801a8f6b 0x6a3ddc8570035) (w 0x218400d47bd90be 0x1f06420801a8f7f 0x6a3e1c84d0035 0x3c047401b90b6)) (q (w 0x46008808e801f 0x23a009c013011d 0xc4023408f8fe6 0x10e0188042808f) (w 0x11a022c0310089 0x24c02140478126 0x11604980448087 0x12a026c0270099))) (q (q (w 0x9c027404b804e 0x1c9e00e8726809f 0xe2017c7f1005d 0x1fdc3bc4039804e) (w 0x1dee3fc877a8ef3 0x1df2047c7f9011d 0x20343bf477d9032 0x1e2640087888eff)) (q (w 0x1eaa3c6c81d0f19 0x20143da47ab8ffa 0x1ee640887b88f6b 0x1ef23ddc8210f75) (w 0x20b43df47bd9052 0x1f0640487c08f7f 0x6a3e1c8150f85 0x10cc1dc401b904a))))) (q (q (q (q (w 0x1f4e1568af88f97 0xbcc178826d03a5 0xfc01e85948fab 0xac01482f68fb7) (w 0x1fbe03381428fcb 0x16342ca84170b65 0x1fce13185c4882f 0x237a3fcc0ff061d)) (q (w 0x13a40cc8a301ca 0x158c2c5404f8136 0x20c60c28104905b 0x18f2419c5670c79) (w 0xbca41bc5690586 0x249a41dc02b0052 0x2a3a41fc5d70b9e 0x16642c548418aae))) (q (q (w 0x212612485c4908b 0x8620fec1fd0b29 0x6040a2484d8082 0x214e2e788e2909f) (w 0x1f4a42bc23d0b8d 0x216e4fd87d386a2 0x1cfc42fc54f1215 0x27ee1e584a690c3)) (q (w 0xab431a870d0fa5 0x2be639f87e6951f 0xfaa5abc7e70cd1 0xab439f43eb8786) (w 0x2e0638187d296ff 0x4c00780110ef9 0x112454148819102 0x2e16094894c9707)))) (q (q (q (w 0x194a5c3c2b315f1 0x11ec1fd4b898b2e 0x2e3634787ec9717 0x21025c7c29b0c39) (w 0x70416e4b9183c6 0x2e5607c830e9727 0x2e5e4608a4b1259 0x2e660f081dd1275)) (q (w 0x2e6e441885112b1 0x2e762f280570f51 0x1fb24f1c9e30fa5 0x17a433347238e46) (w 0x2e86300858a973f 0x199a5d1c4fd13f5 0x9dc3544ba58bf2 0x7144c687e28d53))) (q (q (w 0x2e9e0208412931b 0xf25d4c041042d 0xb7a5d5c013001e 0xab41ac8bad819e) (w 0x15a411f85c486b3 0x15762ae8700975f 0x12aa5d8c5511219 0xf042534bb3818e)) (q (w 0x9d413c82108783 0x2ede09184f2976b 0x2ee604980970431 0x2eee0ff83f91755) (w 0x8525dec7690951 0x254c34b81dd008a 0x33c0638a830d3e 0x2f060d7824a977f)))))) (q (q (q (q (q (w 0x33425484450955 0x1a9c3688a830322 0x9dc2358149052e 0x19a41cc839702e6) (w 0x1cac19b83350cce 0x1c1438d89b91396 0xd4415687030e16 0x19fe2aa867e8e37)) (q (w 0x2f0e54183c10cf9 0x26125e2c0cb018a 0x166450c4bc78a9e 0x2f261e4840e9433) (w 0x234a5e5c0cb0235 0x233a5e6c8d10bd2 0x23425e7c8d30bd6 0xf2c4ac4bd18aa2))) (q (q (w 0x1a9c5e1893897a7 0x149c5248a2e9787 0x2f5e23484b497ab 0x1bfa4fcc52713f1) (w 0x31c2544bd992e2 0x2f762f1895697b7 0x2f7e3858a09022d 0x8400f89f7022d)) (q (w 0x2f862de823893ef 0x201a5f1c0a5096d 0x443de49d193a2 0x2f9e008878897cb) (w 0x4b25f4c6c90259 0x1ed20b8c1710156 0x21b400780130022 0x2fb61e2841297d7)))) (q (q (q (w 0xbfa4a4c1e31291 0x95419a4bef8566 0x8cc2e2435d86ba 0xf5c208887697e3) (w 0x24e4377823897e7 0x2fde224895697eb 0xcd406381730d51 0x1aa615682df066e)) (q (w 0x15542a984491299 0x2fee38e872a97f3 0x16525fec1fb0619 0x1a8436b4bff8402) (w 0x6060c084f69803 0x1382601c041081d 0x18f221dc4dd0876 0x301e1648c058ad2))) (q (q (w 0x302625082cb0c79 0x10da0c0c18109e1 0xd445254c0b88ea 0x10441de83ec981b) (w 0x12da607c041174e 0x1db43a44c1181b6 0xf7c3d08a2e9827 0x1c1c16f47a18bf6)) (q (w 0x2f860d38be0982b 0x1032600cc010321 0x1a5c34f4c179826 0x306e1f0840c9833) (w 0x30762ad81dd0b01 0x85a60fc1e3168d 0x2ff2610c27504f2 0xd7c32c4bfd8592))))) (q (q (q (q (w 0x190c1a88b969847 0x1c3438287d10e56 0x13f42534b978fa6 0x1e1c2958957078a) (w 0x2a0a612c6a11272 0x15c3af495592aa 0xdc01984b8984f 0x30ae2a886909853)) (q (w 0x2ee2616c3c50819 0x17cc3334c2f838a 0x26404b861c9863 0x30d64b586fe9867) (w 0x2eaa61bc0c10955 0x2fd261cc5350a66 0xcdc0df81c702e6 0x1c1438e8a87066a))) (q (q (w 0xd4415686430f8e 0x30c433389ff0bd2 0x230445f89d30cd2 0x2e5e5cb88671072) (w 0xfea4e3c9c70955 0x14aa5fac3af08ea 0x33455a46b18d62 0x30f60208bc89877)) (q (w 0x1344454871b14e9 0x2164411888b06a2 0x26443944c3f855a 0x1c143958c0c9883) (w 0x196a61fcc3f0fa6 0x30fc5cb4c438a1e 0x134453a8896987f 0xd4433487e90e0e)))) (q (q (q (w 0xa541cb4c45855a 0x31264e58736988f 0x22dc28f8c431171 0x230c3388c450986) (w 0x199a5cbcb97187e 0x2442622c3350b72 0x1b143bb4c4b8a4e 0x269c5ef87fa989b)) (q (w 0x291e010801f148e 0x2f7e38f87e91889 0x31160b982771271 0x2c52627c9910fad) (w 0x8e258ac5f107ba 0xb7a129c19b04a6 0x25d6066864512ea 0x22fa628c2530669))) (q (q (w 0x2e5e5cb8c3f0bae 0x21da629c5230cc9 0x315604c80930826 0x28ba62bc6010b19) (w 0x4c01d4c598a46 0xefc4a64c5b8022 0x15d42f085e318bb 0x3240618633055e)) (q (w 0x1c1c3c982e305ba 0xac416f40c986ca 0xc7c11640c38186 0xf6425c4c5f83f2) (w 0x158c2b287ba98c3 0x40e0be810298c7 0x156406e80e103c9 0x251434882ff05fa))))))) (q (q (q (q (q (q (w 0x319e18d830c98cb 0x31a62aa82af0e7d 0x252a5d0c5611741 0xb8c061894b837e) (w 0xabc3804c6b86ca 0x18cc16e4c6d8aaa 0xda40c7839e98df 0xd1c133834c98e3)) (q (w 0x258e4b1871098e7 0x1cfc3884c7585fe 0x1da63b484aa98ef 0x31dc17f4c79819a) (w 0x1d844a282fe98f7 0xde41bd806a98fb 0xf941f3893a98ff 0x1ddc38c83009903))) (q (q (w 0x78c07283e11536 0x12e458f85829907 0x2014160877e963f 0xafc163837c990b) (w 0x322634887d6990f 0x2532645c5d70035 0x323e1e58c8d8786 0xe0c3f24c91819e)) (q (w 0x18402f82c1064e 0x325628f86689927 0x129c3b08c979372 0x143c3be83c91933) (w 0x2054004800d0016 0x13343dc4c9b89f6 0x2c0048c9b193b 0x147c3db4c9b801a)))) (q (q (q (w 0x3343ca8ac6993f 0x25e428f877c8f2b 0xb4c3ca82d10a36 0xaa4006800b0012) (w 0x2d7a168c2f9069e 0x1df438e84f30246 0xbfc28f851b0e22 0x2014160880d0f6e)) (q (w 0x2c00480e505a2 0xd3c154863b001a 0xf2463c42d18cbe 0xb4464387c08f2b) (w 0x326c32f84d10f56 0x3400580090ce2 0xb4640a806100be 0x321e39b87391535))) (q (q (w 0x322a64dc54f07c2 0x2464d881d0b2e 0x1334408800d0016 0x202440a82a90ca6) (w 0x3416887bf057e 0x80a64dc0090016 0x1eec2c585910c1a 0x20446418551103a)) (q (w 0x205431c8651099a 0x2c00487891012 0x18d425c83d7001a 0x1c5c39c8719064a) (w 0x20240728c9b05fe 0x326e1548815057e 0x1c4c3c4872d1495 0xd5c3f282ff064a))))) (q (q (q (q (w 0x326c33a83830036 0xaa4030805f01ca 0x2c00682d10f7e 0x2024160880d0012) (w 0x1ff264dc815057e 0x324e1688c9b1926 0x45a64dc64d0a95 0xd9463c4c4d989a)) (q (w 0x1eac26688110792 0x1efc64987b509a2 0x34005800905a2 0x15544a642d18552) (w 0x130c1684c938aa6 0x328614d821085a3 0x16943c68ad50f11 0x3400580090b2e))) (q (q (w 0xf244e382e095ab 0x9f415349c7838a 0x9c015822d0462 0x15544a94ca380c2) (w 0x25c450e4ca58aa6 0x2c1a653c2fd0e2a 0x104c2c082910902 0x1bb43a78971042e)) (q (w 0x153c0f18b470e2a 0x16443048202960f 0x9f41524ca98b16 0x1d443984cab8b1a) (w 0x32b64ce87bc8e63 0x34005800905a2 0x32c625b8814995f 0x2f0c36484fd02e1)))) (q (q (q (w 0x524128893912ae 0x5cc13b819f0156 0x2d1c17f8399072e 0x2d7c19a866713fe) (w 0x1c744dc89450d1e 0x1f1c3e287d11382 0x1fdc3f8801d0c8a 0x2416887bd0552)) (q (w 0xd3c657800d0016 0xafc3f2880d1012 0x62c09040ab8582 0xbfc1cc80db02e3) (w 0x1f143e889450d1e 0xaa401480270c8a 0x2c00482d10f7a 0x13645e1419f801a))) (q (q (w 0x95c13b81730d52 0x27fc1cb80c70336 0xcd419b86670cd2 0x1a3c16f82dd06b2) (w 0x2704382871d1372 0x19143e387c50fa2 0xaa43fb87f1003a 0x2c00482d10f7a)) (q (w 0xb1c406819b801a 0x25d43fe819f0f82 0x2416887bd0552 0x2ac3da800d0016) (w 0x67e0058009001a 0x1efa128c3f31039 0x67c1a783650cba 0x2c00480ab0f6a)))))) (q (q (q (q (q (w 0x19043de40ab801a 0x2c00482d1033f 0x15b42534257801a 0x28621acc9c10e7e) (w 0x129417043f38c02 0x12cc25f87c28d53 0xbfc33580db0a36 0x2c00482a90c76)) (q (w 0xf5c4a289b9001a 0x28662f389928fcb 0xb443de8cb38c86 0x32d6006800b0012) (w 0x76418282fd1011 0x153c39f43058552 0xaa431c858d0f1a 0x251418287c7196a))) (q (q (w 0x2c00482570f8a 0x1ff2182c0ab001a 0x1f4c4008975063a 0xb1c3da880d06a2) (w 0xb443de82a9057e 0x25d6006800b0012 0x1204206857d0fc9 0x20443c683c90c5a)) (q (w 0xcb411385a70b36 0x34005800905a2 0xb464048cb50156 0xc8c3c68c650f55) (w 0x2c00e80090b36 0x17fa196c7f7001a 0xcb43c481e31856 0x1854006800b0012)))) (q (q (q (w 0x1ebc4a28b7305fa 0x27fc0ba8b730d0a 0xbf416886690cce 0xc144ba880905fe) (w 0x1c1415487f70fe2 0x26e43e6874f0f8e 0x2ac12b87c5128a 0xb4612385c48157)) (q (w 0x3112182cb730ccd 0xe640a8850712ae 0xd744ff8337066a 0x741ab866713e2) (w 0x2562196c7f70fe2 0x27fc0b6827904be 0xe640a885070cce 0x29dc17f82fd05ba))) (q (q (w 0xb1c3da880906ca 0x74196877f0582 0x2415487f70fe2 0x1c144f3800d0016) (w 0x25144dc87c70e3a 0x95c3e8868f0f8a 0xd8416e432d995e 0xd440cd47e5838e)) (q (w 0x25d633987be8337 0x2c00480ab065a 0x5d449c40ab801a 0x13143fe4c4592ae) (w 0x13143e14c658f86 0x2c562938b14995f 0x34005832d0f7d 0xd84642432d8012))))) (q (q (q (q (w 0x34005800906a6 0x2ac00d8299072e 0x2412b87d10d1e 0x8aa642c00d0016) (w 0xa9c400881d0b42 0xac13881df03ce 0x32d60ec8061004e 0x2407480e118c9)) (q (w 0x12a2632c00d0016 0x12a265bc15702a6 0x32dc1cc8151029a 0x10fc22084a69973) (w 0x1a9c22e8b509977 0x7465c8cbb1506 0x1f1c4e087f70fe2 0x32143e8868f0eda))) (q (q (w 0x1f144a282ff18ca 0x12ba5a8c2a904ae 0xe6408d81570816 0x24e44ab818f0196) (w 0x1eac40884850906 0x2d443e184c50982 0x6c3fb87f1003a 0x28243e389c10156)) (q (w 0x32143e8868f0f9e 0x1f144a282ff18ca 0x34005800904ae 0x13ec361440b8552) (w 0xe5c408834f0cc6 0x6c2058295196a 0x1f1c4e0832d0156 0xaa417e87d10d1e)))) (q (q (q (w 0x2412b87c5128a 0x1872196c00d0016 0x6a205c29516e6 0x2c00480ab0be2) (w 0x264c12b4483801a 0x7454186a70906 0x319464287f70fe2 0x2514196840b05fe)) (q (w 0x95c3e687b30f8a 0x2c00480ab0036 0x6a196c2a9001a 0x2c00480ab0bb2) (w 0x53c1cb40ab801a 0x32e4196414f873a 0x1a3c3e389c10156 0x2042055c2570fa2))) (q (q (w 0x149c33542578082 0x13ec254432d8be2 0xafc0cd87b48817 0x20340058009001a) (w 0x2c05587c1058e 0x32c2055c009001a 0x45a0cdc0db01f2 0x154449a4483808e)) (q (w 0xf842a78adc9327 0x12ac2b8873e95bb 0x1a0c3924b519382 0x191456884b88e4b) (w 0xf1c220840c95a3 0x319607082fe878f 0x19a2642c0a70255 0x32d617f8cb182ea))))))))) (q (q (q (q (q (q (q (q (w 0x32f634980cd0089 0x255a65fc5f70d4d 0x19c432f4cc18382 0x241a783650f7e) (w 0x101a661c00d0016 0x1c0c385876d1412 0x101e0668c7905be 0xaac6618c7d0815)) (q (w 0x2054066880901ca 0x101c64e4c7d8986 0x130c40a80e518fa 0xaac006800b0012) (w 0x1f7453b4c7d9012 0x1ee2662c2df0e0e 0x27fc3584cc78982 0x1fdc3f88cc98cd2))) (q (q (w 0x3345a882e09997 0xaac32187c70e0a 0x2c4048c7d0f7a 0x204263ec009001a) (w 0x12fc26083d71792 0xf0c3404ccd8a5a 0x129c5fc8574999f 0x2fe63fb87f1003a)) (q (w 0x2fb64ab8cbb17d9 0x334629383dd0969 0x334e3228a010731 0x103c2208cc10085) (w 0xef41ec84a7081a 0x2fb2220c7f7003a 0x19f40dc81bd0086 0x1fdc3f8801d0882)))) (q (q (q (w 0x1d3c16f82dd018e 0x191c3e387cd0e0a 0x31c16d8bf88373 0xd844ab83c50956) (w 0x1e443fb801d0372 0x6e632387c71382 0xb72220c3631759 0x1a7c33e8361037a)) (q (w 0x39c20683c5077a 0xf7425a84b908ba 0x6e434986970d4e 0x20443fb87f1003a) (w 0x1f143b687cd0e9e 0x191c3e387050882 0x1ef463e87fd099e 0xaac006800b0012))) (q (q (w 0x117459141bd9012 0x6f449c83dd096a 0x1d3c40887f70fe2 0x191c3e2876d0f9a) (w 0x1ef463e87fd099e 0x6f6006800b0012 0x1b4c36a86970371 0x6f45b5839d0322)) (q (w 0x25143478441152e 0x1f1c3e287d10e0a 0x1ef426788110c8e 0xaac006800b0012) (w 0x6e64048c7d0ffa 0x2bba0dec365072d 0x13440dc43dd8a3e 0x2bfa0dccc7d0ffa))))) (q (q (q (q (w 0x6f222ec4ff0a3e 0x1a3c16e82fd0412 0x1fa43f687070e26 0xe42104c3650556) (w 0x1fa44e24697851a 0x2bfe37181ea8dab 0x32ba5b5c2830b89 0x24006800b0372)) (q (w 0x15fa0dccc7d0ffa 0x91c1a64bad88ce 0x31f60fb859297db 0x2a761b08a9d05b9) (w 0x12a25c9c3611725 0x13fc32c4caf89fe 0xf2c22484a69983 0x11a449c895719ab))) (q (q (w 0x1fc400e85830b02 0xf0c2534cd78fee 0x336e1a782f499b3 0x1eac66ec0e50601) (w 0x33861b982f499bf 0x338e05580290056 0x13ec240818b1501 0x129c5d38119096e)) (q (w 0x27043a78a090e72 0x10438887150e2e 0x2a0626187c28317 0x1dc42618ac71029) (w 0xc9c3d586690fd2 0x2ac014802b05e6 0x2400581b9100a 0x3182672c809001a)))) (q (q (q (w 0x1aac340868d1826 0xbfc0ed81df056e 0x1041e4818b0602 0x149c29484cd1022) (w 0x1fdc3f8801d01ca 0x1eac19287890c9e 0xa401582f3064e 0x2c0dc88050156)) (q (w 0x3394404800d0012 0x34004800b1502 0x2a060ec83008c9f 0x1f0c2608ab51021) (w 0xc8c3d580e50216 0xe5c1cc829b1002 0x27044a2868f05fe 0xacc3e387c50fa2))) (q (q (w 0xbd4406864b069e 0xa40158ce305e6 0x20240dc88050156 0x2c004864f0f7a) (w 0x175c3df4ce5801a 0x34005800919ca 0xa40158cda99cb 0x6e4673c8050156)) (q (w 0x193c34387bc99d3 0x33ae006800b0012 0x33b6207845b0911 0x8341e48cef8826) (w 0x1d3c6728273053a 0x255c3ae86f70f9a 0xe5c12d839902a2 0x19143e8868f19d2)))))) (q (q (q (q (q (w 0x2c004864f0f7a 0x33ac224801d001a 0x116c3534cf18fee 0x83c1498413081e) (w 0x1a041df85750392 0x5b431982b7056a 0x1b6c678830105fa 0x544224869f1506)) (q (w 0x1fc400e825b19d6 0x1f1c3c881b90fee 0x1f144a287cd0e9e 0x1a3c6748399072e) (w 0x1ef440486450fa2 0x3400580090c9e 0xac2d3822a99d7 0xadc39f4cf1804e))) (q (q (w 0x33d626087c299e7 0x1a3c3e389c11971 0x1ef467bc6450fa2 0x3400580090c9e) (w 0x1ff426487c299f3 0xadc17f80dd01ce 0x2024006800b0012 0x1a9c5c18bc281bb)) (q (w 0xc0425c846703b6 0x74072818d158e 0x132640487f70fe2 0x33e426484cf0ff9) (w 0x1f1c4e087890526 0x3741cb825b0eda 0x130440a87c5128a 0x33a41cc8ceb0f72)))) (q (q (q (w 0x1ef432287d10d1e 0x3400580090c9e 0x7641918cde81bb 0x3742d38cf10462) (w 0x33ac3dc84c1102a 0x1a3c67483970522 0x19143e287d1128a 0x6e440280270056)) (q (w 0x1ef467288251012 0x3400580090c9e 0x6e6139839681bb 0xc3418a80f90661) (w 0xc52139c0dd0156 0xac439f44c9840a 0x24275884e8c9f 0x12e440a480980be))) (q (q (w 0xf5c25e80db109f 0x3740558595062a 0x2e0e4f3872a897b 0xa9a5e1c2890409) (w 0x5bc3344cdf84fe 0x13c423e85c299cb 0x33ae179880499d3 0x7e45b08cdf0451)) (q (w 0xf5c1fc884e99e3 0x2ac188859501b6 0x5c41cd484f81ba 0x37401480270616) (w 0xe6e2cf8c5e82e3 0x317e06e80270056 0x13ec67cc6710cb5 0x33f633a865299f7))))) (q (q (q (q (w 0x170a41dc0ab1075 0x2c7a67fc4310c06 0x3e40ec881507c2 0x2ac187830d01b6) (w 0x12da680c54f01ba 0x12242064d038a3e 0x15c635875f07b2 0x175c2f185070a12)) (q (w 0x1c343ee8cd114ee 0x1dac3b2876d0e9e 0x33425587610ece 0x134426187ab102a) (w 0x1fdc3f8801d0792 0x24006883b0f6a 0x2c0048c9d0016 0x28943c64c6b801a))) (q (q (w 0x6c56b880118be 0x261c4b586ed15aa 0xf2425587610ece 0x1eac4088815019a) (w 0x194c26884cd0986 0x1ed463587bf0ce2 0x3400580091076 0x9c0158cf0944b)) (q (w 0x2b5606e80ab00c2 0x8a456bc1d91439 0x184013802b19be 0x2b543c687cd12e2) (w 0x34004800b0c2a 0x317c56b830c98bf 0x3740558ad50f1a 0x1ef432587cd12e2)))) (q (q (q (w 0x340058009144a 0x182c4274ad58c2a 0xc341c48387011e 0x1eec3bf81d90ac2) (w 0xa6c2e687d30422 0x2b543c485ad038a 0x1c1406e80ab0c2a 0x1db43e686ed0f8e)) (q (w 0x28943de864b0f8a 0x16b6006800b0012 0x12ac2208b9312a9 0x18cc2aa85530892) (w 0x741e489850d86 0x213e0e287f70fe2 0xb845c980cd177d 0x7143fb87f1003a))) (q (q (w 0x2b5e12d821895ab 0x740668cbd177e 0xf2c0e287f70fe2 0xd8c34f4b938786) (w 0x1a045c982e306c2 0x2b5415882af12a6 0x1e344d883cb0786 0x71442787b90b32)) (q (w 0x34005801d0012 0x103a62fc7f70fe2 0x254c0218c6b87b6 0x744ab8a830d2a) (w 0x10a65ec7f70fe2 0xf0420989530d26 0x33c65e84430892 0x6fc4ed80c7019a))))))) (q (q (q (q (q (q (w 0xf242a7898504be 0x169c2cd88110f1a 0x16b44128c5f1002 0x27043c887f1003a) (w 0x1d3c37687c70e0a 0x28943de864b0f9a 0x33ac006800b0012 0x10e05580290056)) (q (w 0xe121e0ca110911 0xac030805f05e6 0x1eaa2d6c0ab0052 0x130407c88111876) (w 0x374006800b0012 0x284468188149423 0x310c3be4a1181b6 0x3400580091422))) (q (q (w 0xa442394a118ce6 0xe241c38397011e 0x3740558a11061e 0x1db43e389c10086) (w 0x19143e8868f0f8a 0x1ed43398a250f7a 0x2c004800d19c6 0x32f614883969423)) (q (w 0x28442d64cf18462 0xf2460d45ad869e 0x284624084951022 0x293a60dc1d90459) (w 0x2ac25c8a3101b6 0x125420e4a4f81ba 0x23a682c02d004e 0xc4410083f10712)))) (q (q (q (w 0x293c06d881d061e 0x2ac68283d70972 0x1f143b6804301ba 0x2451287bd0c8a) (w 0x293a682c00d0016 0x8b40fc878d07c2 0x3414408884f1002 0x1e444e087050eda)) (q (w 0x9c32287c70f8a 0x10c51287bd01ba 0x2ac01482ed0f6a 0x2c004800d0056) (w 0x5c46804a4f8b5a 0x276c06682db0ffa 0x1e34148854f130a 0x200411681f90462))) (q (q (w 0x2704382868f109e 0x192c3e387d10f22 0x374013802b0792 0x2c0048a250f7a) (w 0x23a0b8c043001a 0xb6e06e8389070e 0x293c3e18171198d 0xac2d682ed0f6a)) (q (w 0xa4006800b0012 0x1a3c67842ed8156 0x19144c687d11002 0x28943de80270056) (w 0x20ec3da83510086 0x20340058009001a 0x16b2176c2ed0b5b 0x36c1f8830f05b6))))) (q (q (q (q (w 0xf5c51184b9103a 0x1f143b680dd0156 0x6c32587cd12e2 0x2451287bd05da) (w 0x20722d6c00d0016 0x179c2f587bb14a2 0x10742408b8f0b9a 0x9c006800b0012)) (q (w 0x9443e14027805a 0x9c1eb85ad1446 0x192c3e687b312e2 0xbb400d8ca30f12) (w 0x2451287bd0086 0x33aa013c00d0016 0xac013881102e2 0x254a013c0ab0052))) (q (q (w 0x1fc400e82b1055e 0xefc2a98574805b 0x5c6148862a8087 0x7144e386331309) (w 0x8141458b6a84a3 0x16b62938a2e85db 0x20ee07180df1901 0x1322427c5250cd1)) (q (w 0x2ac00580890202 0xd3c66049c781ba 0x9cc5b38204944b 0x293e2bb80ab0016) (w 0xf0c5b3c02d1505 0x1fdc00e8b6b888e 0x33451b82e2971f 0x71452783210f56)))) (q (q (q (w 0x9c06e80ab05a6 0x3400580090f12 0x279c5128346946f 0x1ef43df86410f8e) (w 0x374055831b19c6 0x34005877d004e 0x33ec3df4a258012 0x1eac0668caf0952)) (q (w 0x1f1c32588290642 0x28dc38587051396 0x9c06e8a250f6a 0x514006800b0efa) (w 0x2402f8577138e 0xda42828658938f 0x178c2f08a83144b 0x199c29285fd0d4e))) (q (q (w 0x1f144f389b90cd2 0x1ef43df86410f8e 0x74004831b19c6 0x1fdc3f8800d0016) (w 0x18aa51bc02701ba 0x199c2f3848d18be 0x270438286ed1372 0x1f343e288250f22)) (q (w 0x1ef432089bd0f8e 0x2400687b50f12 0xd845b34a4f8016 0xb8c22383c30a02) (w 0x1c1439f89b10952 0x1fdc00e87911382 0x27d25b3c1c50a9e 0x179c2f588250cea)))))) (q (q (q (q (q (w 0x3345b387e70cce 0x37452783210f56 0x343da8789004e 0x330a527c00b0012) (w 0x2d9e06682e30816 0x115c1528a37149d 0x1844e382db070e 0x34005877d01ba)) (q (w 0x32c0ac44578012 0x1a7c2808125031e 0xf0c34882bb0d02 0x1fdc3f8801d0796) (w 0x1f1418c87ab0a9e 0xc6c3de86410fa2 0x2c004802701ba 0x24d20acc80d001a))) (q (q (w 0xc6c0ac87bd0572 0x2c0048a8f100a 0x153c01380dd001a 0x1046354159901a) (w 0x11245418953198e 0x12ac4eb80cb018a 0x27043a789b10376 0x19043e387cd0f22)) (q (w 0xc6c18c87bd0f56 0x3743fb87f1003a 0x1df422b8159004e 0x3400580090f12) (w 0x1f44347839682b3 0x5643de825b0c82 0x37454788050636 0x115c406854f004e)))) (q (q (q (w 0x3400580090f12 0x271e1a88ce682b3 0x56622b880d02b2 0x1fdc3f8801d0e35) (w 0x332a22bc80d0fa6 0x199c1cc85fd031a 0x1f444dc868f138e 0x1ef43d586410f8a)) (q (w 0x115c402831b0632 0x243c48027101a 0x374258800d0016 0x2e3a22bc15909ae) (w 0xb8c170826106c6 0x7143c887051362 0x28de3c889848e37 0xf0c5c9802d15a9))) (q (q (w 0x2b5638d8a4f888e 0x309a5c9c4c30661 0x45c2f083c10196 0x26140208ba704be) (w 0x36c26088110792 0x1e242a787f7003a 0x338c3df85d70f56 0x1d3c3e3879108ae)) (q (w 0x28243e289b90f9a 0xc6c3de86410f9e 0x9c06e84c51726 0x115e006800b0012) (w 0x115c66684c104ad 0x1f343a787ab0f12 0x2e4c18d87bd0c82 0x3740ac8499098a))))) (q (q (q (q (w 0x340058009004e 0x95e1f08c3c82b3 0x33438d874b193a 0x1e2401387b50662) (w 0x2c3d58159102a 0x335a22bc00d0012 0x85410b81c30526 0x38c06f818f1732)) (q (w 0x1fc400e81170236 0x12ac1e1854f0fee 0x10f42db84229727 0x24e41e186cf0eae) (w 0x38c06f81e11732 0x7425c8a310afe 0x268c3e787f70fe2 0x1f344b887c50eda))) (q (q (w 0x243c4854f0c82 0x56440a800d0016 0x1fc400e883a8b6f 0x2f7428546cf8fee) (w 0x12ac08a83cb031e 0x32043ba80c50952 0x1fdc3f8801d1272 0x1dd60f081dd0d9e)) (q (w 0x20ee08c820d0739 0x7743678775031a 0x28243e389c103c2 0x268c3e8868f0f9e) (w 0x1f344b887c50eda 0x243c4854f0c82 0x56440a800d0016 0x2f4c5fc47758b6e)))) (q (q (q (w 0x7414b8293041e 0xe745e9c7f70fe2 0x45408c80cb018a 0x3400580090f12) (w 0xa5c0e1821097f3 0x63c2fe8cd698bf 0x1e4425b852917f2 0x1f3c50487c71382)) (q (w 0x1db44d187d10d1e 0x153c4b885810f8a 0x1dd462f8159102a 0x1f3437684d70f56) (w 0x115c18d87bd0c82 0x243c4802701ba 0x18b25fcc00d0016 0x20942848a1112ea))) (q (q (w 0xa4414d8bd30952 0x6ec10a8211021a 0x38c06f85fd0d9e 0x1dd42c085e717f2) (w 0x25c43b689a30b6e 0x1e444e086ed0e9e 0x19043e387cd0f8a 0x1eac22b831b0f7a)) (q (w 0x1e242a7802701ba 0x135c006800b0012 0x293a22bc159102a 0x1c6c37689b1130a) (w 0x1f1c3e687910e0a 0x1ef43da8641038a 0x37422b83210632 0x243c4854f004e)))))))) (q (q (q (q (q (q (q (w 0x2b5222bc00d0016 0x1f1c4d889850e0a 0x1ef43da8641038a 0x9c06e83210632) (w 0x2c00487890a9e 0x148425b45b7801a 0x8440868bd30d9f 0x43606280cb042a)) (q (w 0x1b3a3bac12702ed 0x37c68146cf81c6 0x1fdc3f8801d1732 0x153c3e689711346) (w 0x3400580090f12 0x19043e2876d0d9e 0x255a4bac159102a 0x2ed425489390a02))) (q (q (w 0x25d42c08c5f021a 0x25c43b689a30d9e 0x1f1c3e687c51382 0x1fdc3f8801d0c82) (w 0x16dc3d58159102a 0x26c41e183cb0a9e 0x3400580090f12 0x4342668828821b)) (q (w 0x2c2a789850f72 0x255a086c00d0012 0x2e4c0658bc509fa 0x78410589390d4e) (w 0x70c3fb87f1003a 0x4441ce49758376 0x3146408293042e 0x28463fb87f1003a)))) (q (q (q (w 0x9dc4e382bb0669 0x338c49c8953101a 0x13f43df89571506 0x28442548caf0a02) (w 0x25d4518858107ca 0x282434789a30d9e 0x270438e89710eda 0x1f343e287cf0fa2)) (q (w 0xc6c3de86410f8e 0x7140e181bb100a 0x742db87ab021a 0x9c06e87f70fe2) (w 0x2c00487890a9e 0x4360ac8815001a 0x1ed43d580cd0e35 0x192c414831b0642))) (q (q (w 0x2437486ed0f9a 0x9c06e800d0016 0x1eac0e28b6682b3 0x20a418d83210f6a) (w 0x272c38687cd0c96 0x4343cb879912d6 0x1e2401380dd02b2 0x1df4006800b0012)) (q (w 0x34005800908ae 0x56666987bc821b 0xb8a22bc51f14f5 0x120a2dbc361038e) (w 0x255c4a9869501be 0x1fdc3f8801d1506 0x11c0c7811a8907 0xf0c01686931506))))) (q (q (q (q (w 0x7425583cb0792 0x2d44016c0cd0fee 0x282438280cd0b6e 0x19043e389c10f9e) (w 0x1ef418e87ab040e 0x43418b87b5063e 0x3400580dd004e 0x16dc01682e10012)) (q (w 0x27043828a09019a 0x1ed432087c70f9e 0xc7418b87bd0f56 0x240868207063e) (w 0x9c06e800d0016 0x1ee42418cf4821b 0x276c1e583c90786 0xb41708441037e))) (q (q (w 0x2c00489c10e0a 0x67a016c0cd001a 0x2406e8027063e 0xb20cfc00d0016) (w 0x67c3e387cf1412 0x2dac255402d9002 0x1c1417082e306c6 0x120e3fb801d1382)) (q (w 0x2c00483c91939 0x4241038331001a 0x1c6e016802705a6 0x1e661e489c904a1) (w 0x1c6e066871b0955 0x18cc1b18b6b0ae9 0x25ac38682e105c6 0x71438d87670ed6)))) (q (q (q (w 0x3343fb801d005a 0xcc43cc8c9c805b 0x1c143e3819f0f12 0x2c004802d0b6e) (w 0xb4c0848027001a 0x166c50d402d819a 0x1c6e0be8104833f 0x338c40689c7072d)) (q (w 0x1ef432587d10d1e 0xc5c3c482970636 0x374013802d100a 0x2006006800b0012) (w 0x2440085e30f7d 0x299a400c00d0016 0x213410887b903b2 0x2056006800b0012))) (q (q (w 0x1664414c4950c55 0x12f2426c10d103a 0xe0c31e85c5067a 0x10410a81d905ea) (w 0x2054148884d1022 0xac2eb88250c02 0x2ac030805f0052 0x1f143b687cd0dda)) (q (w 0x192c2e787bb0ac2 0xc6c3de83170f12 0x9c06e802d100a 0x3400580090f7e) (w 0x122210ac10d103a 0x7432c8509184e 0x192c3e389e70fee 0xb4402831b0f7a)))))) (q (q (q (q (q (w 0x2c004802701ba 0x116c2f08801001a 0x1d3c2b98ba7081e 0xa6c10a820f0f9a) (w 0x1ef418b87890c96 0x37401688050636 0x2c00487bf004e 0x21343dc420f801a)) (q (w 0xa6c4128601041e 0x1eec086881d0522 0x201418b87890b9e 0x1efc01380dd005a) (w 0x83e006800b0012 0x18042cc8cab1099 0xc5c03085d7104a 0x374013802d100a))) (q (q (w 0x186086881d0ac2 0xcf60208ced174d 0x255c40884bd8eba 0x175c2f0857300c2) (w 0x1eec10a820f18e2 0x1d3c3fb801d0b9e 0x192c3e8868f0f9a 0xc6c3de83170f12)) (q (w 0x9c06e802d100a 0x2c00687bf1002 0xa40158cdb0012 0xa601688050156) (w 0x2c004831b02b1 0x338c40689c7001a 0x37401688050052 0x17444ab402b804e)))) (q (q (q (w 0xa6c49c87af0bfe 0x199c1cb82750d0a 0x1fdc3f8801d13fe 0x1a3c3e289b9021a) (w 0xc5c3c4864b0fa2 0x2c004831b0f7a 0x20344e38801001a 0x63c0c6802919c6)) (q (w 0x37401688050056 0x202431e401d804e 0xa62b080ab068e 0xc54015c1d918bd) (w 0x15d40cd80cf171e 0xd3c17182dd0c66 0x43440e80ab0052 0x1db43e686ed0f22))) (q (q (w 0x1c14543877f0f8a 0x1e240e2864b0f8e 0x1ef418c87b5063a 0x9c00e87fd0642) (w 0x34005800901ba 0xc8465640298a36 0x374013801d0ffa 0xb6006800b0012)) (q (w 0x9cc067802b171d 0x15d4016851f0f86 0xd3c17182dd0c66 0x1e4418c87b5038a) (w 0x1f3437687c70e0a 0x1ef418e87890c96 0x9c00e87fd0642 0x34005877d01ba))))) (q (q (q (q (w 0x18042e1402d8012 0x764108829b104a 0x22c07b8435062a 0x18c0168347028a) (w 0x1f3437680ab00be 0x1dfc086881d0ac2 0x192c3e38705150e 0x1e240e283210f7a)) (q (w 0x1ff418c87b5063a 0x2c06e8027003a 0x622016c009001a 0x1dfc07b813f0326) (w 0xc643da81c5150e 0x1e2432587c70e0a 0x9c19087bd063a 0x1ff400680090016))) (q (q (w 0xb4202fc0dd003a 0x23a030c5610c1a 0xb45bc806100be 0x1dfc086881d0052) (w 0x192c3e38705150e 0x1e240e283210f7a 0x1ff418c87b5063a 0x2c06e8027003a)) (q (w 0x170a014c009001a 0xb6c305859508ea 0x20742b08029060e 0x1c14543877f021a) (w 0xc843de864b0f8e 0x1ed418e8789038a 0x9c00e87fd0632 0x24006800b01ba)))) (q (q (q (w 0x33c5c7873e8053 0x174c3c885750906 0x1f1c01488210aa2 0x1ed43c481c50c96) (w 0xc8418c831d0f7a 0x24013801d0ffa 0x2606e800d0016 0xb82005c0cd0f31)) (q (w 0x2532006c1bf055e 0x160200ec1c30376 0x255a013c1e1176a 0x2e6449c821104b6) (w 0x12e423384b68053 0x12542cc841c805b 0x74013802880bf 0x18042c740298a9e))) (q (q (w 0xf0c4a540638ac2 0x14a4335408f8796 0x17ac3ed878c8157 0x147c58e40dd8bce) (w 0x37600480dc821b 0xa9a0acc15f0285 0x147c332419b84d6 0x1ae004806a841f)) (q (w 0x2d2a10ac0090a29 0x245a942738012 0x120e00487da85b7 0xf201fc009007d) (w 0x24043403d8012 0xee004803a810f 0x212041c0090105 0x245d540858012))))))) (q (q (q (q (q (w 0x163e0048bba8a2b 0x30e23c4c00918b5 0x2463f47b58012 0xa6614c89588013) (w 0x1f6e17980b504e5 0x1fc64858c1f11d9 0xbfc0f180e51149 0x4123fbc7f105fa)) (q (w 0x18ec18683110306 0x4c00787aa8ffb 0x20c2400c8650022 0x179c52e40b98172) (w 0x31ba402c66705fa 0xad434048098ade 0x7fc01f480d99e6 0x20462c6858b07de))) (q (q (w 0x27fc67282751271 0x4c3e048158cce 0x20764388011001e 0x166c410c1f70b19) (w 0x21366378574904b 0x19724a5c7930e0e 0x25d632d82db06ea 0x11fa4e3c2b90e7d)) (q (w 0x25324e4c6070a66 0xb7c12f819d0562 0xef61de84a505c6 0xb64252c56f0e7d) (w 0x28463b684b493b7 0x293e1b7837100d5 0x172252ec2c105de 0x2fec19a4a678492)))) (q (q (q (w 0x35a56ac2b3072e 0x2f0c1874b1d802e 0xc7c3294b4b8622 0x1b940f44b518b4a) (w 0x2d9e160863c96a7 0x25a25b5caf91929 0x2f625bcc73f0e22 0xeb41e74b8f8566)) (q (w 0x2e4e0a084f6879f 0xf4a5d5cb2d0cc9 0x19c459343d3875a 0x2e0e5c183989777) (w 0x2c9c3b18bbb0cb5 0x2f0e2b0868a9777 0x100e20183b30839 0x28404f86750c61))) (q (q (w 0x2c225e2cbbb111a 0x130c2a5887d0a36 0x179c3b180a1013a 0x19345e188850a9a) (w 0x28404f862d178a 0x2eec4468bc50c9a 0x131c2d184028c9b 0x1741e9864d10f2)) (q (w 0x2eec44680a10136 0x2b8c44844039786 0x14fc316464d8806 0x13cc657888095c7) (w 0x1f404080c10166 0x2eee326863700fe 0x169c20e8acb0c55 0x175c4c2888d10f2))))) (q (q (q (q (w 0x1534050809f0136 0x1f344b887c70f22 0x2b2e20188910c82 0x22025e1c63712d9) (w 0xd3c1c18bc31982 0x2b2c0db8bc385ea 0x1f402d80590102 0x193432a863900fe)) (q (w 0x1f1c4e08bbb13ce 0x2f1620188910c82 0xf4c5e281d31785 0x16c02c808100ba) (w 0x195431c807f00fa 0x27045dd89e70c9a 0x158444286410f8e 0x15a43bd84031122))) (q (q (w 0x18aa326cb050ace 0x71444688691512 0xf3c2ba841b0bae 0x27c04d805d0776) (w 0x1f1c3c8854d0142 0x221432087cd12e2 0x100c4488b050ac2 0x14242838c8c8137)) (q (w 0x1fd400684a90956 0x15d21e7c82f0122 0x276e3c8854d13b6 0x23c5658bbf10d1) (w 0x1fd44ed83c90786 0x1f34376882f0122 0x1c142f183cf019e 0x224432087c71382)))) (q (w 0x27041e780cd0806 0x19043e385e30e0a 0x26c2f084031122 0x28c3268beb03aa) (w 0x15a42b388850ef6 0x16c0408b050ac2 0x4dc07f00fa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(4,1139522868595826832),(5,40135731519513),(6,169328347734036),(7,927837191354343568),(8,927837191689978000),(9,927848737300267152),(13,1080970574069645424),(14,1541626550355567458638367574507524),(19,108209781791925588034134052),(20,32704399785777632013044495650311539124366253015044),(21,162738928459817),(22,188022327468054),(23,106663500726279),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,195717969240100),(34,145140366901257),(35,145140367032329),(37,92369178460297),(38,109961364504713),(39,13423149193),(43,15089778950057228369924),(47,8892371085556134215816),(48,129208119943343),(49,8892389116999288537254),(53,112161730035856),(61,14942214005766452543494),(65,106663500832914),(66,106664373272722),(67,113812473921682),(71,170851745053677543913395634180),(77,124809334890621),(85,210014103592991),(92,1004420378809008279),(94,128658296758419),(97,1387141674135920659),(100,8539203950212026318532644777803780),(104,10182836931263069331474),(107,85772108734610),(108,98966516727957),(110,8338802108714667876463),(117,10256632915856673923090),(118,10256777031044749778962),(119,10256777044239291965458),(129,819740354534367378),(130,963857191877664914),(131,963870386017198226),(134,207265324556375),(167,21475229725),(172,851282594758877330),(184,1085498367650955313),(187,15975303723791711158294),(192,990912328639266975),(197,770076078898024136238843502614),(200,1297054836638056472),(202,88521290514584),(205,131954080358574),(207,8892402627248079167657),(220,175925887361063),(222,175930249486384),(228,10773132750418941878306),(233,94569275629730),(234,98967590576290),(235,98967590600869),(242,2089281327771555914135819929124868),(244,10846928735012546469922),(245,10847144907794660253730),(246,10847144912193109418018),(254,8781690634857772081315),(257,819750800968704162),(258,1035923583082487970),(260,1724947380451057705),(263,210014103625815),(266,1139532216457855120),(296,1603321603075416084),(297,1342130966160039973),(299,12101528030948740112409),(313,6789217068525211025554),(332,18776927656592718544963001768453652484),(334,11216124826914795126824),(338,97318457409704),(339,131953275027628),(350,120894722026998438381764626),(360,1071985919098577071),(365,139103053381776),(374,8671005666813874069666),(386,1720545485649231919),(406,210014304919631),(414,831994842449396930543895257113),(428,27985150002),(430,1414199006430904365),(447,138551150198964),(448,1663173),(453,12819316918),(454,1040435979809480854),(461,9187518980837935972488),(467,15680173856103229587523),(474,70730351792736862132076698),(478,419243329863691076613346877200513462484996),(480,1720559783125852236),(483,1477231810236194886),(488,13423386818),(489,15235383493),(490,13691846853),(494,409875398537920550),(500,12027664488512367419458),(501,12027736546106405347397),(502,12027736550504854511682),(505,8892389116449197318345),(509,963883583378350274),(510,1035941177416278210),(511,1035945575462789314),(512,1035945575865450695),(513,16711966865),(515,26296830071498064200409110),(517,22818824212),(523,74962256325246109491724454),(541,1558297154224234522),(544,169328347856925),(550,128656686538949),(555,1540287703517159497),(558,68725584355381),(569,1153054011328946352),(577,8781690634857503539346),(579,1513254010252525640),(580,1513271052884099148),(587,1080978823360118984),(594,27984805925),(606,970644126849359521332597170201),(612,569509848800016688719550759062),(650,7600842276523591581840),(686,231454378844210),(711,571993285255278369058466283664),(726,210013633830991),(731,169328347815956),(736,71032767724088456044175514),(794,28991832114),(807,229254751494163),(828,15704662053),(829,16980517084),(830,14499438098204019703812),(831,1769969080590188548),(832,14647012050793696116740),(833,14794631044877875544068),(834,15089787958356128956422),(835,8120926281),(836,24092983390),(837,16712024209),(838,1477228511432826888),(839,3547457),(840,27716763698),(843,131404458803358),(844,3318025),(845,139102986051691),(846,188180185373013794954013704196),(847,14610163604140780027908),(848,14794640053176776130566),(849,14942204997467551956996),(850,122103647846613067556470802),(851,14351918195407746891782),(852,11363613222107137589284),(853,14610172612439680614406),(854,119988027662287466500734994),(855,117570176023058208151322642),(856,235235811468354868127023104006),(858,3252501),(860,3252503),(864,3449113),(865,22817767497),(866,3547417),(867,3186971),(868,3219739),(870,15237451998334200348739),(871,1540281106178498585),(874,3440879),(876,3350817),(877,3252517),(879,3186983),(881,3252519),(883,31133455732189664775536648),(885,3449129),(886,3481897),(887,3219755),(888,3285291),(893,15532599903513553174595),(894,15385025950923876761667),(895,28454961202),(896,28253634610),(898,3416373),(899,3449141),(902,3547445),(903,2547833),(905,3449143),(908,3547447),(909,963855542610223250),(910,3416379),(913,3137851),(914,11695578040494670872580),(915,106663500726277),(920,2695489),(921,544968543817728020),(922,3383643),(923,28723396658),(924,3514711),(925,3514715),(926,3416411),(927,27985199154),(928,3187015),(930,3252551),(934,3449161),(935,3481929),(936,3514697),(938,3187019),(939,3219787),(945,16711917713),(946,3449173),(948,306277763567206420),(950,3383639),(952,3449175),(954,130869688371029469389119510),(956,106663500726289),(957,106663500726417),(958,981891382267494490),(959,873800593164091450),(961,3187039),(964,7600842271575050961040),(966,1035934577795940454),(968,3416421),(969,3449189),(970,328795761704058905),(972,40135731519508),(973,208922041360443),(975,1896075923175522342),(976,463924643997802569),(981,873787398353469464),(982,2271904730338006148787891343589382),(985,3481969),(986,8228216226463064801424),(987,423386197420032025),(988,900826588974825544),(989,1053948976305422442),(990,1116999371088609400),(991,1135013769598091388),(992,873798394140835894),(993,963876983758012502),(996,53882244333604),(997,71032730817084561135534275),(1001,169328750534697),(1002,6789217068525479542932),(1004,3121273),(1005,7785354760954615988376),(1009,1387141674538803236),(1010,169328347856941),(1015,923340188796805266),(1016,93700237486280248043954217),(1017,1071985919098495149),(1019,767592345487607828259956736041),(1020,7932955736791659724947),(1022,64685316704144714168991890),(1024,927837191354384408),(1026,115463853794978558130970674),(1028,169331434946613),(1030,1032561982267463007473930125316),(1032,71939646596776409353871506),(1034,14463967755786193600518),(1036,8043600154838470156311),(1038,927841590474686518),(1040,8781695141208057569449),(1042,8892402627248079102121),(1044,1085498367650898096),(1046,1071984270166769859),(1048,1004420374849577106),(1049,129206710722738),(1051,129206710608035),(1053,96724395930520638672019478),(1055,16108044413),(1056,196819762864166),(1058,8892402627248079315142),(1060,1071985919098577059),(1062,13135468926553853173796),(1063,25636331551),(1065,128655075287094),(1067,1071985917487866029),(1069,51681006362665),(1071,126458199302230),(1072,1878127502812692530),(1088,981897980142665818),(1177,8560329690579088072873),(1178,8120975410),(1179,4612100382582012002340),(1180,14462598659850004201478),(1181,1582191371073917402547305542893572),(1182,12433456811741953523718),(1183,3375225),(1184,2941049),(1185,66526762426390),(1186,3383607),(1187,207261633257494),(1188,544992183452057641),(1189,1896052830545289252),(1190,1541626551262151142884897198227460),(1191,12629004730225485405573400152579817476),(1192,129207314702506),(1193,14351864145614343290884),(1194,12629004730225485405604926999238852612),(1195,14499483139698522718212),(1196,1582216129875072045039775274549252),(1197,27716886635),(1198,53880633573396),(1199,27985149972),(1200,129208120131762),(1201,1400652473018236948),(1202,463922444840394825),(1203,1396172513025081385),(1204,1396163716932059161),(1205,3481957),(1206,8191345281055680061587),(1207,22818234460),(1208,3481959),(1209,2941239),(1210,140754468429968),(1211,66527030747172),(1212,8191345281054270775475),(1213,1076469725167599760),(1214,1085496718316355754),(1215,1121523314097201315),(1216,1071985917487964323),(1217,140754468577483),(1218,195719647010852),(1219,3383655),(1220,1387177408666705956),(1221,1121496924677259414),(1222,544968544220520489),(1223,124258908332215),(1224,3383406),(1225,8121049138),(1226,991342),(1227,1558366973414039626),(1228,3383390),(1229,3088478),(1230,991326),(1231,62129319952434),(1232,3137879),(1233,13209409044480025878607),(1234,2433145),(1235,169328347856901),(1236,1121499673590669476),(1237,927846539149631493),(1238,25635971111),(1239,3088713),(1240,195719982514212),(1241,13208364209366475857993),(1242,66527030706212),(1243,544996034964373574),(1244,3383679),(1245,3137913),(1246,8121098343),(1247,2924853),(1248,3416405),(1249,1535767609805930504),(1250,3129583),(1251,229254751543331),(1252,72846303995931744576028870),(1253,3514709),(1254,28790259732),(1255,824258248953872534),(1256,100063678734341),(1257,3137657),(1258,170427993727014),(1259,8120926276),(1260,1044962122310926447),(1262,8120729620),(1263,991237),(1264,544958097450631176),(1265,170978017976361),(1266,2785285),(1267,3416445),(1268,3121529),(1269,68727597662268),(1270,8523395679382683541654),(1271,20737441842),(1272,208915598639163),(1273,1121500773102297238),(1274,1153054011731599536),(1275,18790686725),(1276,210029672849487),(1277,22817767501),(1278,855787295844245658),(1279,3129423),(1280,3088705),(1281,3449209),(1282,25636511847),(1283,2941038),(1284,3514649),(1285,3088665),(1286,1607825203843858440),(1287,8121073758),(1288,227055460081734),(1289,2629941),(1290,927846537807249552),(1291,1040432131384615062),(1292,3088623),(1293,8781695141208057634985),(1294,196820165517350),(1295,196819494158374),(1296,196819964190790),(1297,196820165517382),(1298,208915598630941),(1299,3121493),(1300,23891599365),(1301,441392900220420116),(1302,210563053944868),(1303,210013633888335),(1304,66527366266918),(1305,8080529691030267969683),(1306,1558357077675171866),(1307,229254751658020),(1308,13208364209366475923529),(1309,23892639749),(1310,8781708629464401273002),(1311,13208364211565834723401),(1312,1603418372716699653),(1313,2941285),(1314,1333127614860394504),(1315,684613117615161349),(1316,210562785665094),(1317,175929444237353),(1318,210564866080828),(1319,918838240383246480),(1320,1071985919501590726),(1321,187473309761572),(1322,1153058409375244441),(1323,1071984270165958695),(1324,175929309913120),(1325,15704498181),(1326,7527113856371033145488),(1327,16040009822),(1328,6789226075724801400982),(1329,1153054011328954543),(1330,8781695141208057520291),(1331,1058470170803527843),(1332,8781695141208057831625),(1333,77380144830941916288123055),(1334,16710811720),(1335,9445872496305608679618),(1336,1085495069048692899),(1337,70126220762173494508462216),(1338,1387141674136125465),(1339,208915598639157),(1340,8120926228),(1341,1540287703718486089),(1342,186923151171609),(1343,25234964625),(1344,170435509936150),(1345,14315015698961427202052),(1346,8523251546600273944726),(1347,169328750534692),(1349,186921540558873),(1350,14429593720),(1351,53880029618217),(1352,170427993726998),(1353,25636462695),(1354,8121049191),(1355,1396163716932083743),(1356,1121528814340014256),(1357,1540278906014588953),(1358,1441321209106415661),(1359,21475205157),(1360,175925417476125),(1361,1085495067505197167),(1362,2547822),(1363,60476830924838),(1364,963886328935800977),(1365,43826365163391278379114517),(1366,1582161660512826952449269436645382),(1367,1612347497383739462),(1368,70730351788226115544768659),(1369,22818824260),(1370,22817611796),(1371,13208332681418425950249),(1372,16980082781),(1373,140754468692156),(1374,1044962120432017571),(1375,8781690634857772146851),(1376,1153058409375244457),(1377,9187302805307043135638),(1378,8080624266071344644251),(1379,1540282755446136857),(1380,1121523313090568337),(1381,68613772147995159816888356),(1382,17181941853),(1383,9187334332152090640407),(1384,66526292525078),(1385,1333127614860410888),(1386,270248416926629930),(1387,1333090231465050120),(1388,1387141674136051732),(1389,208919893876828),(1390,463922444504735794),(1391,128658297348243),(1392,1414162722144534554),(1393,1085498367046975664),(1394,66526627930137),(1395,3615890634208776175657),(1396,3449191),(1397,3137895),(1398,3137847),(1399,51680737902630),(1400,13208364209366475661353),(1401,1387137825643986969),(1402,196819964190758),(1403,1387141674270367780),(1404,25703497778),(1405,3121246),(1406,68725785722940),(1407,14647174186978827886626),(1408,16107315325),(1409,68727597662261),(1410,15704662141),(1411,5192893576766296567811674495852552),(1412,4058747620860099223625),(1413,3440734),(1414,8120918103),(1415,1085494517279367293),(1416,2793783),(1417,119861130453155),(1418,62128246087753),(1419,508963389050642505),(1420,1612349146651091017),(1421,3023169),(1422,107212853936277),(1423,3800470679781103681558),(1424,16980353169),(1425,180325276262470),(1426,129207784259695),(1427,16912621681),(1428,15503958161),(1429,837767947586076827),(1430,124804301463663),(1431,71032767638504118662086810),(1432,103912238424156),(1433,66524144779286),(1434,1720515811318825136),(1435,175929444081696),(1436,1071985919098839235),(1437,8818439988574923710608),(1438,15705358435),(1439,8191322758108935610527),(1440,102266795630643),(1441,53882244374564),(1442,1153058409979224233),(1443,170428262178854),(1444,1053944575775555645),(1445,69520023853916902279889046),(1446,122608365813934),(1447,112712626946228),(1448,1153058409979240617),(1449,14905212431228647825442),(1450,72846340884911893784314032),(1451,3407966),(1452,60480052314150),(1453,60480052314163),(1454,25636298783),(1455,1414163272303042586),(1456,8523251547150365376681),(1457,124259512541362),(1458,8670825501939333480611),(1459,124258908332213),(1460,8670825501939333480623),(1461,53882177380402),(1462,950363987597811866),(1463,188022595969094),(1464,1071985919434211494),(1465,1396176911071592495),(1466,8228103644170304241823),(1467,1896048432028991524),(1468,441400595929514009),(1469,8781690634858913194150),(1470,1135019818724262044),(1471,229254751543349),(1472,226503355179049),(1473,25568968736),(1474,123875410563966681466545386598760192196612),(1475,210563053871159),(1476,1153058409979633848),(1477,1076477972109123778),(1478,3137857),(1479,197368914337847),(1480,1612347497383387177),(1481,8117553796212875288723),(1482,7932955736791659724953),(1483,131952670105653),(1484,17115392637100354808231985657279463428),(1485,4665206772184756009858194104090628),(1486,307042983576775559181114671108),(1487,25636511851),(1488,1085496718383702214),(1489,22817759309),(1490,25636462639),(1491,12101424440460393652249),(1492,10920801280799883444249),(1493,1720499861956993118),(1494,13208364209366475989071),(1495,130857655705763),(1496,128657222557782),(1497,186921540558867),(1498,1333126515751460900),(1499,999920078253867035),(1500,162730472669201),(1502,414364154624098324),(1504,837765199746654375),(1507,195719982555172),(1508,180324806475784),(1509,1261025489796145160),(1510,1080992565509873716),(1511,1080990366486618164),(1512,128654940856372),(1514,56630687948870),(1515,1540292101764997199),(1516,24092885042),(1517,186923151171603),(1518,14499703833672449916932),(1519,1891570671394709554),(1520,1342127117869350955),(1521,1540282755445858323),(1522,614080526323379183558149144696),(1523,510089935508051612032952303656),(1524,14499546182396724600850),(1525,927840490963058740),(1526,8670825501388973662362),(1527,170428262178838),(1528,130857656139819),(1529,12101964941685715771400),(1530,117661368910023),(1531,14499559700892188016644),(1534,855785096552505507),(1535,8781690634857772146863),(1536,193132549993065123368197554182),(1537,12101392913613734617113),(1538,129206710583459),(1539,129206710624419),(1540,124259512279187),(1541,1053954476615459010),(1542,1441214007125385257),(1543,6653437517734143567478510691098649),(1544,188026622558295),(1545,2810185),(1546,1896048432028991508),(1547,1544778657552711748),(1548,9777116656828877504516),(1549,8560118005452407636007),(1550,1612349146650714147),(1551,1396172513293557801),(1552,1333126515751460872),(1553,1711436584052023325),(1554,3791256005340419054067268658749729551830532100),(1555,12433447803443052937220),(1556,22951944199),(1557,27716837426),(1558,1477224663410614342),(1559,162731278016529),(1560,25636511791),(1561,202317723713553),(1562,23958667314),(1563,22818234436),(1565,186921876103193),(1566,1477220814649892889),(1567,1080956273505509417),(1568,2629742),(1569,17181941979),(1570,15786164666075751062768738668069830660),(1571,175929444237359),(1572,22884925490),(1573,1117010363385897039),(1574,1544748417559986184),(1575,3121262),(1576,777516413555760094553181634597),(1577,210014103625807),(1578,180333329285137),(1579,8892389116999288766630),(1580,210013633863759),(1582,12629146746706792224430061777502388228),(1583,162730741145638),(1584,1540278906216013846),(1585,1053969321632612458),(1586,1396146124410314777),(1587,9187334333254019203238),(1588,27984830499),(1590,28253265955),(1591,1387163115082653732),(1593,855786745484386458),(1594,2213857015965065330708),(1595,20871659570),(1596,306277763567206425),(1597,53879761158166),(1598,8781695141206178521257),(1600,17115575191167699038926681480905146372),(1601,3800421132487614603289),(1602,10404224882845128286229),(1603,3615953690101251719193),(1604,25569280050),(1605,1080970574069645437),(1607,170849024859902946555495235588),(1608,1399617497595567998504921670402052),(1609,245135098992517561557031370756),(1610,25636331607),(1611,27716706391),(1612,50583642497092),(1613,9187528009481090367648),(1615,409875398537920537),(1616,1333127614860410916),(1618,1751954682080706564),(1619,508963386433093670),(1620,596757225156504625426975752354),(1623,186925366075412),(1624,25635840023),(1625,1958009),(1626,1720545485649231903),(1627,22817513501),(1628,22819635229),(1629,22817677389),(1630,21476286524),(1631,117572131616617501670113286),(1632,208915598630972),(1634,4612100382582012002324),(1636,115455736574465212638429190),(1639,14647025561592578228228),(1640,188022327468105),(1642,2785357),(1644,22817767491),(1646,1396163716931960857),(1647,131954214576300),(1648,9334894773945100435604),(1650,25635856415),(1652,71032730821593109370626250),(1655,101561870416186148748034056),(1657,229254751510547),(1659,991261),(1660,16980582620),(1662,136905372795064),(1663,1085496717980950735),(1665,188022595969046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2462924,get4 s2462924 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2462924 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd2a1e7c5691609 0x2b2c0e9464d8282 0x19641a7857305ea 0x3041e7863900b6) (w 0x2b9443689c10952 0x1f1c4f384cf10ca 0xf2443c83d30c82 0x13ec442805d13ae)) (q (w 0x100c448809b1652 0x7940c6839880b7 0x3d407f886510e2 0x17605180910fea) (w 0xe5a04dcbab1119 0x186407ac663069e 0x3342678864879f 0x1f1c4e085730956))) (q (q (w 0x276e20188910c82 0x1a7c544c25b072d 0x31a406780c70d02 0x26d417183cb0786) (w 0x20bc04887f513b6 0x1a3c3e387050a9a 0x100c44886410fa2 0x22545908663069e)) (q (w 0x271c34049db80b6 0x20bc04887f50d3e 0x224432087c70a9a 0x198c1b988750806) (w 0xf2c02d88951642 0xaec39f49c78786 0x270465c854d138e 0x21d41cb825b0f8e)))) (q (q (q (w 0x19043e8868f06e6 0x198c1a784031122 0x271e02d88951642 0xa6c2c081990391) (w 0x1b6c3d485e5079e 0x19e434f80570b6a 0x271c25389b50892 0x21b465c839704b6)) (q (w 0x1fd4331834f13b6 0x2254590854d0122 0x25c43e389c100b6 0x19043e8868f0f9a) (w 0x31123d4c4031122 0x12e41e3815504f2 0x129c255857f0b06 0xf241f08a7b04be))) (q (q (w 0x268c3d48879130a 0x27043a789710eda 0x1f1c3e687c50f22 0x2443fa887d0c82) (w 0x100c448854d105e 0x19cc596888c878f 0x16c44a8b210cb6 0x268e1d983fc90db)) (q (w 0x16041ed83df00b9 0x159c436877b0afe 0x268c25f86790ad2 0x21e44c28663069e) (w 0x1e444b8868f0f52 0x19043e387cd0fa2 0x2c8431b854d0102 0x22442bb805b112a))))) (q (q (q (q (w 0x17628d83c70806 0xf1e17980b104e5 0x2c8432d86730135 0x26e402e805b112a) (w 0x100c44886410f8a 0x2254590869a80bb 0x22142b0888900b6 0x1a3c1e7405b80ba)) (q (w 0x2c8402ec6410fa2 0x100e590865a8137 0x199a33cc43309e1 0x19043e289b90136) (w 0x19c44488673111a 0xd9c1cb409b8806 0x127406b82f48807 0x14241de469b8c76))) (q (q (w 0xd945458a77078a 0x270441780910fea 0x19143e3870513ce 0x155455584aa877b) (w 0x67439f47a98aa6 0x1b741e08ba70392 0x32c02b86a30ebe 0x175c25580910fea)) (q (w 0x27042f085e30f52 0x21f426088790792 0x1ea44bb809b112a 0x26e42f085e3077a) (w 0x1f343e289c10e9e 0x21e41e4864b0f8e 0x21f404d88950982 0xef643e8a8d10ca)))) (q (q (q (w 0x1ea644886751601 0x147c04d8895133a 0x26c593486d877a 0x271e0208a449113) (w 0x38c2948ce502ed 0x276e2fe866682ef 0x20bc04885ad1272 0x16b458788848b5b)) (q (w 0x255c365812f02ee 0x27c422382610d06 0x279c4dc84a70cb2 0x1f4406280cb1382) (w 0x135453c87c70f8a 0x223433a88910c8e 0x225404887f51112 0xef443284b10136))) (q (q (w 0x12844b6412f90da 0x1db44dc89f882ef 0x22262358bd690db 0x27e60718529096d) (w 0x2f72522c0cd05c5 0x141c28480910fea 0x2a3604d8895025e 0xd5c250896d10e9)) (q (w 0x179c2cc83971022 0x24e4333888504ea 0x14fc26a8a8d0b5a 0x20bc048867713f2) (w 0x220427d84b100b6 0x1fc040812f09fe 0x1db44dc863f00fa 0x19143e8868f0f8a)))))) (q (q (q (q (q (w 0xef404d889510ca 0xef432287c510da 0x24440a83989023 0xe5c12d8957105e) (w 0x1f144dc80910fea 0x21d632287d10d1e 0xc040c6883b03d5 0x1a8c37289571272)) (q (w 0x20bc3fa82ff056a 0x26b4180483b8122 0x18cc40683e51076 0x21d41b3869f05fe) (w 0x21c407284b9005a 0x1db4504868f1022 0x1f3c3e889b9128a 0x1fd432287c70f8a))) (q (q (w 0xef4432882f0122 0x225409785070a12 0x26c44a87a90136 0x4be4b18968805b) (w 0x1ea606683650556 0xe42406c49f0c79 0x6ac0d4834d1316 0x2046160807f00fa)) (q (w 0x20ee1c881af0699 0xbcc328831b0b22 0x35c3bd83fb1022 0x128424f8aa909d6) (w 0x1fc02c82c10c7a 0x20403e853b00b6 0x2b1c56784b680b3 0xe3c33487e90ee2)))) (q (q (q (w 0x219403f807d00b2 0x21a202cc51b0962 0x1ea44388ac90f32 0x1fc02c8beb019a) (w 0x2c5c442808100fa 0x152c43288790a36 0x28404e8763099a 0x26c44a83bd005a)) (q (w 0xda44ab85ac80b3 0x2ca432c88850bba 0x19a428d854b09f6 0x26e43b689f90bbe) (w 0x19043e387c513ce 0x2443fa80591122 0xb443280a1013a 0x16604d8895077a))) (q (q (w 0x2234050809f1669 0x22444e9802d00b2 0x2e84345405b8ec6 0x21e453d88850b2e) (w 0x12d41eb8a7f099a 0x22343f487711406 0x16c2a5851b00b2 0xef4050809d005a)) (q (w 0x16c2a5851b0cd2 0xb601680a1013a 0x16626d841f0b85 0x3440c8816f17c5) (w 0x1f614a829880b7 0x21f203fc1910739 0x2060168529098a 0x267204ec4d10059))))) (q (q (q (q (w 0x20604e88910102 0x27e28383c5094d 0x1f4412d868f073d 0x2a0c0c883670c8a) (w 0x42404887f50da2 0x2244040809b112a 0x29fa050c02d013a 0x2964333409d813a)) (q (w 0x1a9c36b82998322 0x1fd405085e30d06 0x204084882f0122 0x22543e2886d1372) (w 0xb4262887d0136 0x20604e87d10d1e 0xda4048c5090cb1 0x270404f80808143))) (q (q (w 0x2743e389e70142 0x225401684cf10f2 0x540a1402d8136 0x26e0a883988103) (w 0x1e7a04ec3af07f9 0x281c2c043bd83c6 0x2a0a1fec54f03c6 0x6a40e9453b8bb6)) (q (w 0x177615f8c668b5b 0x275a345c2590539 0x293433346d18796 0x1dee15589688ec7) (w 0xbda3cfc1f10619 0x1c941b647f58182 0x1c961b9866286db 0x2762408c1ab03a5)))) (q (q (q (w 0x6c4101482f83b2 0x97412c82108363 0x96619182f28423 0x9cc1e380151695) (w 0xc64188425d857e 0x1642432c2bf01f2 0x1b143b548698352 0x145600885148d8b)) (q (w 0x120a438c02d1429 0xb400780130022 0x1c6e05b871a90eb 0x1e3243cca6910e9) (w 0xb4008800f0026 0x22162b08c6290fb 0x272081c0b70205 0xa0c5e0409d88ea))) (q (q (w 0x95612a8be0911b 0x7f2448c56914cd 0x182441241fd8aca 0x155e2ab8aae904b) (w 0x2e6244ac81b1735 0xdc6404963806a 0x23e011808e92db 0x1fe200ec0230039)) (q (w 0x81c61f47f98596 0x20161598804935b 0xa2c28ac02d0a29 0x28560c1897a93b3) (w 0x44009800f0f7d 0x6bc1024a59805a 0xc32533c31f069a 0x3c3c44a6983ea))))))) (q (q (q (q (q (q (w 0x175c4694789805a 0x2a3605b814294ff 0x22ca554c5d711e9 0x113c21b4aab838a) (w 0x231c15988c4955f 0x10c421983fa9593 0x2b3e2fa83fc9597 0x8e2572cbf10671)) (q (w 0x7cc1164b01834a 0x2c3e3b284a6960b 0x4aa4e1c0411385 0x98c1524b17815e) (w 0x20a593c6291643 0xacc18140f181e2 0x2ca624086268607 0x20a596c183017d))) (q (q (w 0x5cc64240fd81fa 0x234259ac4df09b6 0x9fc3154b998bea 0x2eae09c834a9737) (w 0x27261fc848d1391 0x13ca546c17d1519 0x10ac03585110266 0x10bc1264bbb805a)) (q (w 0xebc21a4bbf8032 0x4c3bf4bc188ea 0x2f0e0168011001e 0x17242e182870495) (w 0x2f165758af48497 0x80a5e9cc170971 0x251417e4bd78516 0x153c0e285750f1e)))) (q (q (q (w 0x61c5ba4bdd83c6 0x164450a858c96eb 0x2f9a50ac02d0622 0x293a5f0c02d0026) (w 0x4c5f24a4f805a 0x9b40ea4be5805a 0x4401f859297cf 0xb428a800f0026)) (q (w 0x2fee64a891c97f3 0x166430383f10b25 0x1ae016806a982f 0x1324bdc02d12f5) (w 0xb4025404d805a 0x85601682148097 0x2cea16dc02d05b5 0xb40094b3b805a))) (q (q (w 0x3e016800e8027 0x163a008c02d0021 0xb43da458f805a 0x2601680088f6b) (w 0x29724bac02d12e9 0x1814007402d805a 0x76c17e4a5d8c06 0x9845444c39856a)) (q (w 0x199c4ff87ac9513 0x30fe28f8b088f5b 0x31161f0851f11f9 0x171262dc67312e9) (w 0xdd40354c638c6e 0x9140084c6b86ee 0x2a244ab8814848b 0xe641cb85030a0a))))) (q (q (q (q (w 0x1642281c35713e2 0x24325c5c58d1716 0x17ac4854c718b9a 0x7c401e4c7f921e) (w 0x284c16e4c818ffa 0x5445fb4a13872e 0xe6453b825b102a 0x1cb43ee87e9037a)) (q (w 0x10ac035415186ca 0x2fde27984f10272 0xc42642c4ff09bd 0x32ec6164c8d83f2) (w 0x32762fc8cbe985b 0xbda5ddc5311775 0x27a44f84ca383a6 0x11be23783fa9957))) (q (q (w 0x45a4f0c04113c1 0x282e020864b1416 0x35c656c06503a5 0x158c01d4cbb84e6) (w 0xc5c5344cbf8aca 0x9a41534cc3857e 0x12fa153c22f045a 0x2fe443a85870c6e)) (q (w 0x3c00887c28b0f 0x3c01f4cc78026 0x2d82665c3f707f2 0x92a666c2bf062e) (w 0x1b6c34f4cd38866 0x181c30487888db7 0x3fc24e84be99af 0x2f2e0c78bca99b7)))) (q (q (q (w 0x18b256bca9f15ad 0xfdc2ca4ce384fe 0xe1c1c4858699cf 0xe6259dc3f91676) (w 0xfdc01f4ceb86ca 0x16841f7893299db 0x2e160928b849267 0xbca678c1d105ed)) (q (w 0x7345824cf58c72 0x33861608ce0960b 0x19e267dc3790cb9 0x250457a4679893e) (w 0x10343a887369283 0xa241c84d0187c2 0x2eae5278baa9a0b 0x341e035842b0b85))) (q (q (w 0x1e320f2c1e505f9 0x3742f585e9110a 0x3426635866281bb 0x13c2685c5511369) (w 0x17344954d0d8a5e 0x344620d83d09a1f 0x240a689c5650c79 0x2f7268ac92107c2)) (q (w 0x230c47488d70556 0x173c4984bdd924a 0x34663208d179252 0x173c46881c51179) (w 0x1e4c68dcb3d0aea 0x24ba68fcb0b1a3b 0x348e41f8d219a1e 0xe3a692c15d0285)))))) (q (q (q (q (q (w 0x2352693c08b011a 0xa142e24d29935a 0x17344974d2b851a 0x34be1668d129a5b) (w 0xe0a68fcd1f17b9 0xf52698c06700d2 0x1fba20cc41908a2 0x11461e883d5002e)) (q (w 0x2123f7c5d71259 0x3492699c49f0942 0x5643314d258166 0x127c25080869a6b) (w 0x1fa45018d189a6f 0x3c00d4d198cd2 0x24ac2fa89249a73 0x34f605b81049a77))) (q (q (w 0x233a571c53d15c5 0x2aac4634b999732 0x34fe15f82f29557 0x103a570c2ad15c1) (w 0x27dc3fd47318e62 0xf84575855693ef 0x244449185579526 0xc42575c929120a)) (q (w 0x300a6a0c2bf078e 0xab419b4d4387c2 0x22da6a2c8f711aa 0x235a3f8c8dd0fe2) (w 0x351e47c88c3135a 0x34a647b8d291181 0x352625f84cb0205 0x247c4868d43114d)))) (q (q (q (w 0x2e4a6a1c901117a 0x1fbc4984b938942 0x20c25084f28fdf 0xd0c2e44d4b82fe) (w 0xd0e27884f50c6e 0x239445f820911a5 0x293c17a42098bae 0x353e4eb89309a9b)) (q (w 0x2fa671c28d19c5 0x60c0bf80830596 0x23b4072889c9aa3 0x355618b8d3e9aa7) (w 0x18426abc51100d5 0x35662e285c90862 0x17226a6c2c11a99 0x17344964d5b8482))) (q (q (w 0x357e4eb8d5d9252 0x3586142827f04dd 0x249a23fc52f08fd 0x247a6b1c9210bea) (w 0x358e6b185eb0bd2 0x2d2632c85cf1691 0x235a0a1c00f0285 0x2d045644d65838a)) (q (w 0x359e1fe881c9593 0x35a62b482450b89 0x20a6b5c5d711c9 0x2a2c4564d6d827a) (w 0x446454d6f91ae 0x35c60078a591917 0x35ce2e182870b91 0x1eda6bac0b10075))))) (q (q (q (q (w 0x7f42414d778566 0xacc39f41fd90ea 0x35e615988e690eb 0x35ee4ee815513ad) (w 0x277236dc6db0391 0x7ec18a4d7d819a 0x29ec4704d7f8c76 0xf8455b4d8191b6)) (q (w 0x269e4d388029b07 0x8fc27a813300d5 0x35fc01e45bf8b7e 0x35fe31d83150a2a) (w 0x36164858ac71149 0x2caa686c4311a19 0xc5c1774b2b82be 0x10c46744d87857e))) (q (q (w 0x187c310854a99d3 0x6140be84f49b13 0x2de05b803a830b 0x362e47a8b9711a5) (w 0x2e9a6c6c4a11afd 0x1e2418949af935e 0x14b42784d8f8a2a 0x3dc3c44d918932)) (q (w 0xd5c1b288c69b27 0xd5c53b88c69b2b 0x32ac3204d978cb2 0x366662789f09957) (w 0x35a57dcafb13e1 0x366e17a82ef064e 0x34fc31e81ad0fa9 0x233a6cec2bf0636)))) (q (q (q (w 0xc326cfc8bb0fa6 0x17ac1fe4da18402 0x249449788c311d2 0x21c0418d709b47) (w 0x6140824da5810a 0x170c6b986109b4f 0x13d26d4c891010e 0x23726d5c13f0a62)) (q (w 0x242c45b890d159e 0x36b64ed8958959f 0x230a6d7c2490699 0x11f42ca4d659aca) (w 0xb3c31e4db188f2 0xdd61ba86629b67 0x2d926d7c2cd1b5d 0x13b45974b65859a))) (q (q (w 0x35cc00944ed8c72 0x2cbe24f818119d2 0x34441d583ad1a32 0x11f43164ce98a36) (w 0x9f42ca447188e2 0x11c268cc6090c5a 0x11c668c8013054a 0x4e4674837500d5)) (q (w 0x34441d5849f09ee 0x14b44ce8aea86eb 0x2cbc1ba83cd0a36 0x2bae68883ab075a) (w 0x2bac2cd867308e1 0x10641d681810752 0x1a41d5849f19d2 0x1652238cd1106ea)))))))) (q (q (q (q (q (q (q (w 0x4c0fb8d5d14be 0x146c2d981810a5e 0x127c1e684710b56 0xeb41d58b2f06ea) (w 0x34d21bacd110752 0xdd467484f70302 0x34441d5849f002e 0xea63838a7486eb)) (q (w 0x13c21e6c5511255 0x34441d5849f06ea 0x263c1608d1e86eb 0x146c1d683bb0c7a) (w 0x35cc24f85970b4a 0x4c1ba83ab075a 0x11c668885310a5e 0x14c42d1845109ed))) (q (q (w 0x28fa228c3ab093e 0x249448985f50d12 0x1142344c92b120e 0x196c688837508e2) (w 0x229a1bac3750cea 0x240445e88d10016 0x2cbc1ba8d2288a3 0xdd668883ab075a)) (q (w 0x562238c0d70fa9 0x13dc0c0863d0682 0xdd427841598cc6 0x127c1d583ad02b2) (w 0x236a0accd11002e 0x23ac45a88ff183e 0xdd62d183d48303 0x23421d5c48d08fd)))) (q (q (q (w 0xb046cd43ad94ee 0x139c639447f949e 0xd9446a4a3f8c76 0x114c20d83d494bf) (w 0x4fc27c415982b2 0xe1220dc49f0026 0x544495445384da 0x2bae4438855103e)) (q (w 0x214440d81511249 0x2e645758a931106 0x1f1450189b90cce 0x14346ab4aeb8c86) (w 0x2da66958b6899d3 0xd32688c60505a1 0x179c5d74d198c76 0x34d60078be49a3f))) (q (q (w 0x5040bb8c7319d1 0x4e4213806a9aaf 0x36d624f84f309e2 0x36de69581871a69) (w 0x42326c2cf0c99 0x22ba6dcc389070e 0x360e15588c91b06 0x25626ddcd630ccd)) (q (w 0x10fc2444dbd831e 0x4626dfc40f0822 0xab419a4dc182de 0x6bc1764dc386b6) (w 0x37060ba8dc09b8b 0xcd433382331649 0x36fa592c71f0fd2 0x13ca6dfc6850ebe))))) (q (q (q (q (w 0xd6c5924137826e 0x7ec6ac4dc79406 0x15fa176c2ed1b8a 0x3cc01d4d598ab2) (w 0x22c29883b49b8b 0x23c42fa88f2876b 0x372e06d81189b93 0x5e40adc15b0329)) (q (w 0x367c62d88f082f3 0x2a5432187c70e0a 0x33945504dcd95d6 0x1e943d386a70d46) (w 0x26542fd8a890bca 0x1f4434787c51372 0x1f344b886ed004e 0x1f1c3c88575088e))) (q (q (w 0x22f4013c1c50c86 0x215440f891f11a2 0x2bac32a8dcd110e 0x19ea550cb3d0c2a) (w 0x173c4928aeb8a1e 0x5d43584dcd952a 0x78c2c183010966 0x229c05481149b9f)) (q (w 0xe641ab84c5057a 0x24e467281750e7e 0x2154443868312ae 0x27fc4f380a1103e) (w 0x7741f48582857b 0x243415e8dd1800a 0x1d1c49c8dcf0a52 0x28402b895713fe)))) (q (q (q (w 0x207c42a888709ae 0x1f144a285e313ce 0x1f4434787cf1412 0x17843e6897113b6) (w 0x142465b8658857b 0x14a449c89570e8f 0xb4c20282bc9ba7 0x1f144dc892b117a)) (q (w 0x16c457586410f8e 0x373448f8aa1167a 0x9961328810857b 0x24215ec2bd1339) (w 0xa5c201409186d6 0x204621584548807 0x21aa550cdd30d61 0x193c3404dcd985e))) (q (q (w 0x1a7c1e187431ba2 0x714048857512ae 0x28a43e6897113ce 0x1f1c3c885e10bc6) (w 0x13044654dd58a9e 0x27042028dd31baa 0x17844ed8a2913ce 0x1f1c3c885e313fe)) (q (w 0x160a6eac7c51372 0x37546ebc037006a 0x37562a787cd12e2 0x37346ea802711ad) (w 0x28a437685b50c2a 0x25c46eb87c70f22 0x1962013c54f0f9a 0x1f1c4f383690136)))))) (q (q (q (q (q (w 0x11526e6c7d10d1e 0x12a222ac42b0a1a 0x1cfc35780a90cae 0x2a0c1ab87431ba2) (w 0x1014050839912ae 0x153c51489e71382 0x1aa357c7910bc6 0x373c3574dd18482)) (q (w 0x1a3c3e2894509ae 0x1f344b88dd70fa2 0x2a8467287c70a9e 0x270426b89ff1ba6) (w 0x153c6eb8a2913ce 0x25c44ed87910bc6 0x17843e289b90f9a 0x2541ce46af8f8e))) (q (q (w 0x11246a74dcf812e 0x1a3c5444d4f8796 0x32e44ac4dd58fa2 0x149c4898d4f0a52) (w 0x27046ea84c11226 0x1e4451487d10d1e 0x1f344b88dd70f8e 0x17f457a4d4f8a9e)) (q (w 0x1abc6a78dd983c2 0x1a3c01382d31b9e 0xaf43e687d112e2 0x1f2a013c6410b62) (w 0x5bc1ce42bd8ace 0x27fc37c8939053a 0x2842f186a312ae 0x1a3c3e385e113ce)))) (q (q (q (w 0x1f144dc89db0fa2 0x1ffc30a86af8c86 0x9c46188671072 0xf2c28389d6804f) (w 0x27741f58ad08797 0x9e410b8111021e 0xa4c1ce86670322 0x255c6e986d30e86)) (q (w 0x242c29385290796 0x270440d88511106 0x1f144dc87cd0dda 0x178c05087d10d1e) (w 0x101426087c713ce 0x1d0e0ac845487d7 0x19023e5cbb50ccd 0x9c45d892507d6))) (q (q (w 0x3742013caeb0b62 0xb041a383450272 0x9c4ce43eb949e 0x1ffe13d85c6804f) (w 0x198a41cc5091845 0x3c5f04c238012 0x1246248874297c3 0xd2c3de84e91121)) (q (w 0x33a412089510c9a 0xd2c09f8be49a9f 0x10c42b482491a22 0x5dc33c83430f7a) (w 0x293c1f582c11a9e 0x25b41e186fa8687 0xaec15c84230cfa 0x14a449c86910eae))))) (q (q (q (q (w 0x17f42f084c11222 0x36643ee87d708d6 0x217441384d70cb2 0xd5c2da854f111e) (w 0x2c0419b4be591ee 0x1bcc49c81730672 0x1c742f186a312ae 0x14a426089109a9f)) (q (w 0x27fc33385fd1272 0x312a6e8c88f10ba 0x2ba46ec8d4f0982 0x255c6e887e90fce) (w 0xd5c5f285090a0e 0x2174413834311ee 0x146c2f185b5111e 0x1ef2248c4911262))) (q (q (w 0x91c2b485670c9a 0x14c42978d351b6e 0x1d0c52783eb0686 0xe1c69a4343892a) (w 0xf9437d47438712 0xaec15c86810786 0x15fa37dc54f0e7e 0x1bec21184610bf6)) (q (w 0x1a7c3ac84c11222 0x1f9c2848ae900ae 0x19a457d85e10fd2 0x178c248834311ee) (w 0x223c42e882709ae 0x16d4498854f1182 0xd0e01389230b62 0x12462fd83e70afd)))) (q (q (q (w 0x355a2d8c70702a1 0xac44a746fb859e 0x31b438082e30786 0x153c0a887071296) (w 0x223c42e88270bc2 0x248c52f85e31262 0x230446a81c51262 0x15a4424494f804e)) (q (w 0xd0e1a1894e9093 0x24a24a7c0cb0229 0x9c49883430b9e 0x744137402795d6) (w 0x273c1c843438482 0xa146a5803b007a 0x19e40bb834b0492 0xd0c0358ce90272))) (q (q (w 0x297e16083eb149e 0x1c9c3bc86af0f7d 0xa8c1a14be5805e 0x89c016434386de) (w 0x1152016ca5f0446 0x56401682238926 0x72c4bb87b8805b 0x2cc4137864d036e)) (q (w 0x11563438906844f 0x297e31b84e51ab5 0x254427d822708a9 0x7644a042278482) (w 0xb345d781b50bce 0x5dc5f285690396 0x9041518951044e 0x153c28d82070c2a))))))) (q (q (q (q (q (q (w 0x92450c85c4844f 0x276c4368dd29283 0x1efc3e185e30bc2 0x28a46eb89410ef2) (w 0x27044f389711372 0x1f1c3e687c50f22 0x2fdc31b84990c82 0x89c674867902ee)) (q (w 0x146c01385a70a9e 0x1f1c4e08ab2844f 0x27145d74ab38c82 0x2acc0bb878d1663) (w 0x26e41e4824112a2 0x254647f86410f8a 0x2fdc3c686371281 0x2544674867902ee))) (q (q (w 0x9c2d382270c82 0x2eac03542278a36 0x344420d49418582 0x25462b3843319fe) (w 0x2ace4a0842b0b91 0xb3c6ab8b2d001d 0x2eae2158890965b 0xbd2625c9f10efd)) (q (w 0x23aa6abc2c50166 0x27fc5504d5b93e2 0x27042f083c918aa 0x1f1c3c88a290e9e) (w 0x375c3e289b913b6 0x356c3e689710a9e 0x356e4f888f09543 0x5a46ad8aa10c81)))) (q (q (q (w 0x13e4218800f1543 0x8f462584a11aae 0x135c56d826f047e 0x744151824f0a36) (w 0x33fc55080129897 0x312c1378567047a 0x11540e882a315b6 0x9c2d38227049e)) (q (w 0x365a550c7d909ae 0x2a8422a87d909f6 0x89c01385a709f6 0x1de439386ae8fb3) (w 0x2a86103878d005e 0x355410f838b051d 0x297411e85c519ea 0x3434059813d001e))) (q (q (w 0x74415184a109e6 0x87c5988aa0843f 0x26e428d86790c2a 0x9ba550c6410f8a) (w 0x1e320e5c1cb047e 0xdfc0e5823f97ca 0x19e41518615040e 0xc441c54b318a36)) (q (w 0x9bc10d8225051e 0x50c52e823d06fe 0x3434546813d0176 0x146c59884a109e6) (w 0x9c55082a300ca 0x1efa05dc7d9044e 0x19e410f86671a3e 0x50e1568690827b))))) (q (q (q (q (w 0x1f144dc813d11ae 0x249447c854f0c82 0x146c01387d90176 0x4dc3bf40bb844e) (w 0x72447681970932 0x1a8c4ff86dd1ba6 0x17844ed89b504be 0x21cc47883c90a9e)) (q (w 0x146c475880b1086 0x26e43e389e71382 0x35a209ec1470f8a 0x1c9c351421b8c0a) (w 0x8e46b486f30ef2 0xcdc2f38277034a 0x178c33385e10672 0x13cc5dd812306ae))) (q (q (w 0x16d424c8d911a1a 0x1f144dc87c70e3a 0x6960a38ce90cf2 0x149c4da825f1ba5) (w 0xf242a785e113b6 0x1de439387c3044b 0x27043c6802f0f72 0x1f144dc87c713ce)) (q (w 0x135406a82588473 0xb0c0e685a701ab 0x1ac2d381a50472 0x33a433c81590446) (w 0x128409b41a58a36 0x19e409e81a5026f 0x81c1118ce900d6 0xb4c0ac851b0b4e)))) (q (q (q (w 0x642b38cd2827b 0x8e60db87f4834b 0x33fc10dc21b0021 0x4f4013423d8ad2) (w 0x1a9a09ec0bb044e 0x8f4541816913fe 0x1dfc2f185e113b6 0x202c421887311e2)) (q (w 0x8fa12cc7c51372 0x894465423f8c2a 0x23244358803107a 0x8964f389c1119e) (w 0x126411282ad1b8d 0x15a411e813309e6 0x1f1c28d8259047e 0x4dc0a387c51372))) (q (q (w 0x146c1118ce900d6 0x81c09e81a502b2 0x89c05d80270b4e 0x51c5ce413d8c82) (w 0x88c22a806b0892 0x224c41585b50c2a 0x24942a7897704be 0x9c2d3813d120e)) (q (w 0x35205dc0bb02b2 0x8f409984f30932 0x3562d381cd0586 0x215440f86af123d) (w 0x4f610385cf110e 0x4f44928a951255 0x2ee05d80270c2a 0xf6c36684630845)))))) (q (q (q (q (q (w 0x1d5434882b112a6 0x153c04881bf1506 0x4dc3de413d8792 0x356111806b01aa) (w 0x90432681cb0f79 0x9c28d802c826f 0x152c0bd8c72805b 0x8f430f8621027e)) (q (w 0x5dc4bc87bd175e 0x1f720e5c95109f6 0x4dc0e58a77161e 0x169c48283c90546) (w 0x4de4a888d5004e 0x8f40bd8d890b89 0x18dc3de8daf0492 0x1ac5fb81770272))) (q (q (w 0x25440ac822319d2 0x146c01681370397 0x199a016c0bb1262 0x1b742f381c9145a) (w 0x17843518197175e 0x19e410f80a10f7a 0x223c41382070f36 0x23dc2d389050792)) (q (w 0x1b6a09bc24f05a6 0x129c38085090572 0x1e4c3b285e1130a 0x146c10381370fba) (w 0x248c2a7888f104e 0x9c2d389050792 0x24c412782d311ee 0x3520e4c0bb005a)))) (q (q (q (w 0x3560d2815919d2 0x9c016851b0392 0x2ecc09641a58176 0x1c0438f833702e6) (w 0x217426b813d0ec2 0xd6c1e485b50a9e 0x209c54186c7055a 0x15d209ec88f0122)) (q (w 0x1964283813d186a 0xab41ad83c90a9e 0xab42a78c8911ee 0x69446a85e311ee) (w 0x9c2d38905005a 0xb605d89311246 0x345a09ec7e70ccd 0x88a016c0bb005a))) (q (q (w 0xb44ce40bb82b2 0x72616c84aa834b 0x87e234845f1645 0x29ec488852d0395) (w 0x241433487e90ee2 0x3520e5c3430b4e 0x29ec488852d026e 0x279c33487e90ee2)) (q (w 0x2d5c2a785a7120a 0x1bf206ac9310396 0x1cfc158868107b6 0x2a0c34f87550846) (w 0x17842f18091037e 0x153c3c889e7130a 0x35446a8b570792 0x2414498854f0f42))))) (q (q (q (q (w 0x209c42e888f1246 0x9c2d384d7034a 0x1042013c5b5005a 0x264049887b07c2) (w 0x356164879e805b 0x345a09bc5cf1201 0xe5a013c027034a 0x2bac01341a586a2)) (q (w 0x72e16c89dc804f 0x89604a8097073d 0x35a113cadf1b65 0x2b1427a423f802a) (w 0xa141a3425989e2 0x1156166834a851f 0x74c0d681ab1565 0x243c2eb89128357))) (q (q (w 0x1abe502892e8c3f 0x17ec6e984c10c3d 0x222c33485e30cce 0x1abc2eb85e113b6) (w 0x25c44dc8a291bae 0x1f143c889c113ce 0x19042a787c70f9a 0x1b7601387ef0b56)) (q (w 0x1e6e49085d71249 0x6d236ec0270dba 0x1284640479f8492 0x1e0428547a1893e) (w 0xb642ba450b80ae 0x1ef64e98dba8f03 0x24247c48f1021 0x143c0ac86630a1e)))) (q (q (q (w 0x1f6601385ab0dba 0x1b723fac0270f7a 0x133c2d548118a1e 0x17344944979804e) (w 0x9c3fa892d0fb2 0xd441568b248fb3 0x18dc28d8bb68feb 0x1fd41568669066e)) (q (w 0xd3c2478c6b11ea 0x9b413582288feb 0xab457c8666945b 0x153c46a88f714bb) (w 0x31ac32e4aa18bd6 0x90432645138a26 0x28143fa88d29567 0x280c38e89b90cc6))) (q (q (w 0x204432087c70f8a 0x16ac36e87d902b2 0x15c457947f5804e 0x342447882ad16fe) (w 0x1c144e0848f1516 0x229432187c70a1e 0x9c2d587f5119e 0x5644bc87d90dba)) (q (w 0x2a823dec0270f7a 0x564247866318d6 0x9c49687d90b56 0x1b7428787bd1246) (w 0x9e3de80271aba 0xaf20b6c16d0321 0x18e41a642bd893e 0x1704326448f8b8a))))))))) (q (q (q (q (q (q (q (q (w 0x2cba2d5c6370282 0x23222e0c5670866 0x1f4c45e46dd8286 0x160c17d86908f7b) (w 0x1f66074896c85f7 0x220c3fac02d10ed 0x1c745f883349023 0x307c473497986ae)) (q (w 0x2c3e22784f8958b 0x2ada1c1c15f0705 0xf844b9cc1f12e6 0x2b1656289229647) (w 0x2392597ca7d11ad 0x3c6454b3190ea 0x19641ab8aa896af 0x2ece21885c2975f))) (q (q (w 0x2ede6748bbb09e1 0x21a5ddcce909e5 0x2f9623d84770772 0x233a625c35111a5) (w 0xf5c15e4c818a9e 0x9b40af806a9917 0x33fe23b843699a7 0x139631b84e50b85)) (q (w 0x31d2686c71f066d 0x142a63ac0e7018e 0x2c8c4744d1f82aa 0x2c8e47c89071186) (w 0x28e26abc5f51201 0x356e59e8a39940e 0xf8445e897311c5 0x17d66ab8dc90bea)))) (q (q (q (w 0x23ac46d8b8f1721 0x17d451c88b51202 0x347c25545f5967a 0xc34154873e9473) (w 0x2c7c25c81d90ede 0x2e3e2e7890c963f 0xf2468d4b919226 0x130c2fa8b909a37)) (q (w 0x17d601385a50b46 0x2e6668e81511731 0x350c0db8a370e95 0x2e6418d84d104ba) (w 0x2154443890d1ab6 0x2cf41e485cf103e 0x28e42534a37826e 0x174c3ce8a399382))) (q (q (w 0x34ec1e4857f0ba2 0x20ac449890707c2 0x2cf451b89131256 0x2e661a88ae6946f) (w 0x135c2fa84c3146d 0x17d601385a50b46 0x17d448f85cf1249 0x2c1e0208b068beb)) (q (w 0x35d268fc7e71525 0x367431e8b4b0ace 0x25626a1c837057e 0x2adc2bf886f0bf6) (w 0xc6c6a14d5b9bae 0xf7c43d89589a87 0x375c6ec8d5b07c2 0x17f46a74d5b8a9e))))) (q (q (q (q (w 0x17840508b5b14f6 0x1e8c4f3873f0e72 0x2f541ab854f0f3a 0x6a401e4d5d87c2) (w 0x28aa6c8c7fd1b13 0xbc417780c1036e 0x8e42554a2b8792 0x1a443c78761130a)) (q (w 0x8e61e48a2b0552 0x26126dbc3c9160d 0x371e3488dbb8f1e 0x226444b82ad038a) (w 0x142432b8d4e9ba3 0x20f44358dd914f6 0x1db452085e1094e 0x1e444e08b7f130e))) (q (q (w 0x153c12b874b0e92 0x364412e4dd38792 0x350c26884a1093e 0x25cc44d4d918636) (w 0x32e45ae8d5a9bb7 0x261c34785e30bc2 0x1d4c40389c11372 0x95c583874b0e92)) (q (w 0xf241f0854f1bb6 0x225c1598c86900f 0xf8426888071162 0x72583c54f0cea) (w 0x279c67989850142 0xf6c38885e10f22 0x212c46e8973183e 0x153c58388b710f6)))) (q (q (q (w 0x236c43a871092e7 0x36442a789730302 0x16942fa85a30986 0x270461b4181804e) (w 0x320c268889c92e7 0x236447688b311d6 0x130c2d28d910302 0x6062fa80270b46)) (q (w 0x374c45782ad18f1 0xf845ea84d11ba2 0xd5c2a785b50b4a 0xab45734b078792) (w 0x2c1c573c8b71196 0x2c1e2d283570a9e 0x22d436e8b811191 0x153c2d285a3160e))) (q (q (w 0xd944a58150960f 0x23ac4638aab0792 0x2c1c40588731086 0x17d426185a50302) (w 0xc020c0c0270b46 0xab46e34aed95da 0x2c8a583c8d71aca 0x130c4898b071b22)) (q (w 0x241c47c85f50b4a 0x604013854f0b46 0x3940c587f68303 0x23c4159890b114a) (w 0x130c6c888e109a2 0x17d42d288bb0cea 0x6042d188ff0792 0x16c46cf45f5804e)))))) (q (q (q (q (q (w 0x220c428881b11e2 0x9c2d285b1919e 0x6060c089250bea 0x17d60db80c11a7d) (w 0x23945988711183d 0x34ac1c747f7917e 0xbb44c58c670306 0xbb66a18637057e)) (q (w 0x153c17685d70fed 0x1fde01381811552 0x10ac2868bb704b1 0x2c7a12cc06700d2) (w 0x2eea583c9f301b6 0x7d44c58a2d1a7a 0x28b619287a1071e 0x13ec2548a27175d))) (q (q (w 0x28b46a88d4b0182 0x1e8441b863d0ace 0x134415f8325009a 0x240c68a8239160e) (w 0xc942d4854f121e 0x1e860c080270fee 0x178424485fd1279 0x1f9c6808b1916ba)) (q (w 0x239459882b30f3a 0x34543d083c917aa 0x243c42c888b1206 0x153c0c08aa90bae) (w 0x1e8601387f70b52 0x239454d8b310edd 0x23d44878d151152 0x1e840c0883e8fef)))) (q (q (q (w 0x9c1768da28f43 0x176451c42ed8302 0xf2458c879d0bb6 0x16a41768d22927b) (w 0x135c2f5893d120e 0x24bc449882b004e 0x130c3d089130302 0x35d43ea42ed804e)) (q (w 0x28b601d898a8f43 0x112e236844b092d 0x9a236c0111a71 0x125e0c085af099a) (w 0x36922d7cb2f1159 0x1c0251cc2c90596 0x365c3ee8a7f055a 0x17ac49e4b079552))) (q (q (w 0x224c49789071226 0x24f44894b1f9056 0x20ac449892f120e 0x2c8c6278d969647) (w 0x153c2eb87f69647 0x2cbe2f5892e8fef 0x130c591854f160e 0x9c26b84970b52)) (q (w 0x125e27d82ed0302 0x2c8e6c585d71a8d 0x15a425f8cdb0075 0x1264278863d013a) (w 0x309c1e04b818cf2 0x1f9c2f184430a12 0xab45bf8b071a02 0x240c469854f0792))))) (q (q (q (q (w 0x2aa448788231116 0x2eee58f8b078bae 0x60426b8a391702 0x19e401385a905da) (w 0x13c404e8d489473 0x135c5dd849909e6 0x2e061768181004e 0xbb617681811645)) (q (w 0x28e617684971471 0x28e4261883f163d 0xbb42d4818109ae 0x125c5c04a39804e) (w 0x28e401382ed0b52 0x125e2eb892085db 0x6060c082ed0f35 0x310a176c29b1425))) (q (q (w 0x60401385a98ce2 0x1e6e2a78a8e8303 0x13e251ccc49094d 0x2f400b84a119fe) (w 0x2a3e2e688d0817b 0x2e062a783c91471 0x25be154896f05e1 0x2eee059815d01ad)) (q (w 0x3404594c5e71651 0x30de2a783c91632 0x127c3fe8d8904e5 0xe0a139c2bf0942) (w 0x33d41788d9d03a2 0xafc279863d1776 0x34c4669438384e6 0x1ff65dd82f105e6)))) (q (q (q (w 0x31263348b7f0fcd 0x129c15c82bb199d 0x14a43b287010d56 0x2bec3ee85fb0bfa) (w 0x313e2a789f11b32 0x542633c2b316f1 0x321e0668c15982a 0x307a667c70102a1)) (q (w 0x30da669c2b318ee 0x227c450815115d2 0x54241ac83510c6 0x1b7461b887b1096) (w 0x1c24381870712e2 0x291c41a80cd05be 0x33f236ec3570a9e 0x6dc60d47098302))) (q (q (w 0x1b7615686dc906b 0x2284523cbd9186d 0xacc5ecc54f113e 0x36dc45b4c1b9136) (w 0x236a66dca6d11ba 0x1c443ce8969186e 0x22c261bc54f0e7e 0xacc19288db100e)) (q (w 0x134460d8c371592 0x232a403c675099a 0xacc66d8c87064a 0x21ec42588dd06ae) (w 0x134460d88071026 0x1c2433a8181099a 0x15345928b3c900f 0xd5c38887130e7e))))))) (q (q (q (q (q (q (w 0xc9c19485b09163 0xacc4588969114a 0x1c2440388e11216 0x270454588c68b63) (w 0x2a6c459876f064a 0x201e1e483e11906 0x201c458c4cd11d5 0x134447688f1113a)) (q (w 0x16c638485b111b2 0x14242838d4f1421 0x313c3a587491bb2 0xf845ea82571aba) (w 0x226446488af0b6a 0x28dc401883d10d6 0x18fc0c084d70dba 0xc6c1ab83210cea))) (q (q (w 0x1c242d8831f099a 0x95c5738a6c84af 0x16c418d8357063e 0x23fa12bc54f0e12) (w 0x22ec452800b099a 0xc7c18d8257119e 0x95e38485b10642 0x22cc44e800b1161)) (q (w 0xc7c1908257118e 0x130c38485b10636 0x16c600588ea84af 0x2c8a36ec8b3113a) (w 0x25a2384c31f0636 0xab464348078566 0x13443fb48b186ae 0x194a3fbc4cd04ae)))) (q (q (q (w 0x6045838a118636 0x13441c14a3784ae 0x28dc3848b070a86 0x125c26682570fee) (w 0x291a12bc4c304ae 0x284446b43838a9e 0xe0c15982ad11d2 0x249433a84cd120e)) (q (w 0x133458f47099226 0x23e40c084d70e12 0x95e2618257124a 0x13d2384c3290ca5) (w 0x4ba0adc54b02b6 0x1114285412f819a 0x28de3378c428fef 0x2382523cc4304ad))) (q (q (w 0x2cc43f34ae79b0a 0x199c3918ae0960f 0x95c3388a468e47 0x17bc0dc858084af) (w 0x2e625d80b88373 0x2efa1a0c3411655 0x8042c744bb811a 0x17be2b28abe8b1f)) (q (w 0x352a523c49f1b19 0x4c5ab4abf830e 0x2c961248c629647 0x35c22c3c7890b0d) (w 0xf9c5ea4b2b8026 0x2cc63198d8287cf 0x2cb240ac0971029 0x39c0f24b2d8282))))) (q (q (q (q (w 0x196a0f2c2ff01d2 0x19cc5abccfb05b6 0x9ce24c8272977f 0x321a097c2ab025d) (w 0x33c2544bd586ca 0x14a41f389389837 0x255c33386690bfa 0x217444788270bc6)) (q (w 0x28438087e91246 0x1a443eb89f10892 0x95c47b8911055a 0x248c2a782571262) (w 0x133c4554c4f84ae 0x1a44482870314ea 0xd4415686730706 0x24b41698aa0990f))) (q (q (w 0x24444918181190e 0x153c627825711ee 0x18a20c0c2571246 0x16943844aa18b4a) (w 0x321e135862c989f 0x3c00980110f71 0x33d655488f899b7 0x298a550c2a11541)) (q (w 0x298e33a85a3092a 0x33ee0c0851b1891 0x345647c8a631551 0x29ec585c7711615) (w 0x345469cc8eb1a63 0x33ec4768bc30b52 0x60429785310a36 0x2f0c62488f09787)))) (q (q (q (w 0x29ea5e1c1810a36 0x1bcc12a4c499342 0x1c741ae8dc30d46 0x19a428385090fce) (w 0x21f4492827115f6 0x146c2a7881b1106 0x956319852f0a62 0x1c1c53a84d11149)) (q (w 0xd3c2a786690fd2 0x146c12a86711576 0x153c47842558c66 0x6060c08bc304aa) (w 0x279c39f8adb12dd 0x2c1c33442559382 0x1bce5c3866886bb 0x20ca4b7c8f111c2))) (q (q (w 0xc3c5fe87a11a66 0x29ea3d0ccc3057e 0x298c3f488c90ee2 0x20ce2eb88d30cd2) (w 0x146c41985a911ad 0x14c42978beb119e 0x236a419c8cb04ae 0x20743b88a7b14c6)) (q (w 0x298e33486f30fd2 0x1a244cc8dbb026d 0x168c6c8825d036e 0xc6c50884d116a2) (w 0x14c428d867514c6 0x23a2344c2570a5e 0xd761ae86f30bae 0x1e841448c111315)))))) (q (q (q (q (q (w 0x1dc418d8b2b107e 0x241a3d0c6690fd2 0x1dc453d87a1099a 0x1a241ae86690fd2) (w 0x95c29785310a36 0x307c46e435d8a9e 0x18145508d91116e 0x1fa433a890d0e26)) (q (w 0x331c334861f0b9e 0x14c428d835d1226 0x20cc2d482570a5e 0x28c652896e86bb) (w 0x170455080851b22 0x247c33a8605047a 0x173c2f18a831242 0x13ec28385090bae))) (q (q (w 0x206c428851b15f6 0x14c4297887d1106 0x16a4492423d84ae 0x8f6419835d047a) (w 0x23c447684cd1a71 0x8f611e82570a36 0x23a212bc54f0de5 0x924041435d9ad6)) (q (w 0x159c40645c18866 0x1bce1558cce8d13 0xb1c1878a670629 0x2036219841a8f43) (w 0x792289c5130cb5 0xb1c56148338556 0x1140e0821892df 0x35620e0c6931506)))) (q (q (q (w 0xb1c186469387ca 0x298e14a839c9333 0x28b2126cc730499 0x28b66048689007a) (w 0x16ac27c842b149d 0x293a533c1410c6e 0x4fc1a58ac39756 0x34442e286030022)) (q (w 0x2b6e16085690492 0x28aa583c76514f9 0x9941a24a2b8a9e 0xec01e8310970f) (w 0x298607c8a609757 0x2f0e1c383891655 0x29a2547ca8f11a5 0x12fa534c2c7070e))) (q (q (w 0x2abc2794bfd9b96 0x21c44f94aaf89f2 0xaac5ea49f39316 0x307e066811a9823) (w 0x24ac4c28a431081 0xb346024841920e 0x333e150822e980b 0x234267dc1010f11)) (q (w 0xf245ee4d158b9e 0xff446d4bdd920e 0x34ce47f8d57116a 0x18c431382810549) (w 0xa3e147834a9a73 0x249269ec6390629 0x7d41174bc7978e 0xe3c6c74d438542))))) (q (q (q (q (w 0x235c57988ac9a8f 0x352646b88e90556 0x352e01f803b097d 0x207c42a888712b1) (w 0x355e53f88d69a9f 0x1f5431e8adf1975 0x144e338851295bf 0xed42ee80670709)) (q (w 0x369c04185c1035e 0xd1c07b8ce91b6a 0x1e841a68c730df6 0x4fc04482c70712) (w 0x224045880c8f43 0x1bec6d78082901b 0x24926acc80d027e 0xaac6624b1f963e))) (q (q (w 0x2c9455f4cc594fe 0x356e406813f09e6 0x19345968a4f01b1 0x33a460282411b4a) (w 0x356c272850d0a22 0x144c4068d5909a2 0x20fc04580890c22 0x139628984d7163e)) (q (w 0x18466d7803b1afd 0x5445ad83a90f55 0x2fac1f0832106ca 0x1efc3bc8bab01ba) (w 0x6c017878d0f86 0xe1c4d58a2d0f72 0x184631d86111b72 0x1c6a3c6cce50731)))) (q (q (q (w 0xf845ad47ab8642 0x13e42188bc28f73 0x30146d281410df6 0x36a23e1c2c70d12) (w 0x13be31b8daf09de 0x36a24d5c4a11b4a 0x12844d58bc30862 0x144c34487c30c6e)) (q (w 0x1eac4cc47c3858e 0x348a3d5c34d062a 0x10023e1c5130f86 0xf542e182bd17ca) (w 0x159c21986790a1a 0x2a4453f49ab9b4a 0x36c32c87dd0e26 0xd3c66280c1017e))) (q (q (w 0x18f427d85ab14ce 0x26ac167814102ee 0x16ae26b8b1f180a 0x13be250849f09dd) (w 0x369427786971649 0xd742d5849f0942 0x139428987c31a46 0x13be6748bf689cb)) (q (w 0x29d22d5c5d71151 0x13ac30847c38556 0xb1c4c78c090d12 0x184627285310a5e) (w 0x26ae48f8a7b1201 0x13b42b48b931b49 0x1a242898bc30c22 0x13b616384e50a5e)))))))) (q (q (q (q (q (q (q (w 0xc7c4b78871061d 0x33e46914611858e 0x153c24b44ed89da 0x1fa453f82ab0e02) (w 0x16aa344c35d0cd2 0x1fa43b88ac709a2 0x2c7c30f835d0cd2 0x146c276851309ae)) (q (w 0x2f0c639435d89ca 0xb0414744ed858e 0x13b457e8689069e 0x143c6748b2b163e) (w 0x135c1ae84fb09c6 0x1394298852f0a36 0x138e3b889aa86bb 0xd740c0c1810479))) (q (q (w 0x2e4523423d8c7e 0x20043d48bea8173 0xd7652c8cc7103a 0x20744008c8317c1) (w 0x13966638cdb10fa 0x90c11d8db50109 0x5845b6423b82ee 0x152c0bc819509e6)) (q (w 0x90e13f862e82c3 0x184c0c485490c4d 0x2d4437d8d59020e 0x22c33a85a50e12) (w 0x1ee461b44ed827e 0x237447088db1136 0x235c09788ac8d13 0x30dc5ec47b99226)))) (q (q (q (w 0x2f54452496f8cea 0x206c4288883119e 0xf245e9485192de 0x232446780e507c2) (w 0x220e42882ab1132 0x212c4658c111141 0x1ee4441881310f6 0xd2c1a786750d12)) (q (w 0x13cc55f85bf0c76 0x18c42f384810a82 0x88c09f86750c52 0x6d22dfc80d07a2) (w 0x2afc31b863b0b82 0x33a45db81771b56 0x16fc1518221043a 0x1c245a88c5b0ca6))) (q (q (w 0x203411e86750b4a 0xed2110c23d09da 0x189c276c4930a82 0x22c09f82210c26) (w 0x88611e85a50cea 0x58467482a308e5 0x8841c8835d091a 0x16943848b5118b6)) (q (w 0x19d45a2823d0cea 0x4e42294221847a 0x27641a683450456 0xd76044808d050e) (w 0x8ee11d8d1909e5 0x1a4438188511a91 0xaa40db8b3d1722 0x18144ec835d0456))))) (q (q (q (q (w 0x1694384804d1542 0xa84044808d0cea 0x88433a8b5118b6 0x1a5c550435d847a) (w 0x22433a8b5106ba 0x36d21aec23d0442 0x1bec042845399d2 0x8c468281ef03a2)) (q (w 0xa841ae8325045e 0x1345a882210112 0x8f433a85a50e12 0x336c698887c83df) (w 0x14f43184221998e 0x8c615085a50cea 0x8821aec53d0c5d 0x146c29785310462))) (q (q (w 0x184a0f7c23d03de 0x21f2118c08b1ab2 0xd122dfcbe11ace 0x1a26152826304d6) (w 0x2f8466d800b17d5 0x2c45648519002 0x220e48388d71186 0x180c4b7c5cf08a1)) (q (w 0x1e84428848d0c4e 0x7bc26888830cea 0x194a4d5c23d18b6 0x19d426889ab0656) (w 0x13924d5c1ef047a 0x1a24314823108e6 0x295450882c103de 0x11ce11e86751356)))) (q (q (q (w 0x124c5278b270695 0x2aca272c2c10c4e 0x20c1118ce9149e 0x203456d83d1157e) (w 0x22c09f84e50c26 0x26ac50884730722 0x88e0f7823d0cea 0x146c29785310441)) (q (w 0x1a244fa88508443 0x19d416384d10f42 0x152431643d198b6 0x4fc26881070312) (w 0x8841e886fb0cea 0x1d8a239c1ef047a 0x13440b044e586ca 0xf241558d0082c3))) (q (q (w 0x21f440e8beb0a9e 0x12042468cc719b6 0x98c1a444819532 0x4fc23982a504d6) (w 0x1f741d6434983de 0xeb61e485cf1a3a 0x28f4699816109f6 0xa94312826b04c6)) (q (w 0xf445ee83490902 0x7bc11082230cea 0x8121a4c23d18b6 0x263c08283150366) (w 0x34ca1e8c2c709a2 0x2f742df8603075a 0x13ec6748a3f07a2 0x179c310823102c2)))))) (q (q (q (q (q (w 0x88c33a86fb0692 0x8f462d81ef0442 0x263c1d983fe8693 0x326c27484e70756) (w 0x19413181950696 0x123431682a504d6 0xb1c26887a110a2 0x318a032cc5b0cea)) (q (w 0x36ac1da84f30b82 0x15040cac13f02ee 0x1941a483910926 0x7bc11e82210446) (w 0x18e42e2896e8757 0x134413582630696 0xeac64d8a9919d2 0x2f741c8813f02f6))) (q (q (w 0x7bc110822300ca 0x1961a4823d18b6 0x6bc137834f0ec5 0x19441888b4b0352) (w 0x143467480bd020a 0x11dc301815b09f6 0x13443d0888310a2 0x18842f38675058e)) (q (w 0x88411180650c46 0x2f611e8c5b03de 0x297c6028b2d0105 0x144467484d101b2) (w 0x5ec3098c9b101a 0x188405e83910116 0x884111834900ca 0x6b456f4065847a)))) (q (q (q (w 0xc6c139825d131e 0x2f616084d11b22 0xe441528ab30105 0x293c1f5862d12a2) (w 0x18b20adcadb0176 0x9be16081ad8d12 0x2ac423f81cf08e1 0x144467484d10ca2)) (q (w 0x9bc0bd8c9b0a1a 0x9be16086750116 0x56c13783910359 0x366a0adc2c10cea) (w 0x33a413282411562 0x4fc0ca834b0a22 0x1eea0caca4f0582 0x336c43e83eb0aae))) (q (q (w 0x3c0098011198e 0x124c24681950722 0x2f4110822302b6 0x56e11e81ef00ca) (w 0x293c0418ab319d1 0x2b6c05d82bd1936 0x8c4200861302f6 0x6560ac86210116)) (q (w 0x14445278b8708fd 0xe4437d81610a1a 0x2f40ad8621032a 0x88411180650582) (w 0x1960f7823d0cea 0x5820adc27d0c51 0x18bc13f829f19d2 0x2120cac0890cea))))) (q (q (q (q (w 0x18a20d6c849057a 0x8ec09c806b053e 0x65424986750a82 0x65413f8628832b) (w 0x656032823d0cea 0x584674829f0c59 0x346a110c0890cea 0x19643ee82238f26)) (q (w 0x13c41a784fb026e 0x7ec2b583b7068a 0x291c18a898f0506 0xb1c2688883020a) (w 0x194044808d03de 0x7ee11e8c5b0df6 0x173c4298b31123d 0x2b3c4c38b3d0d22))) (q (q (w 0x2f746998d1b0f1e 0x88420c81ad03f6 0x7bc11e8c5b0df6 0x654032808d0802) (w 0x2142a0817683f7 0x10040448d69057a 0x5444684231811a 0x173c6e7881f10aa)) (q (w 0x8c469982230e5a 0xe1c5ee8ce30832 0x316c33a819503f6 0x65603281ef047a) (w 0x6b20fdc2c70f55 0x2ec1ba848f0282 0x9f431641ad848e 0x2e41138831062a)))) (q (q (q (w 0x23433a82c709a2 0x88c3f440b98112 0x2e45ee8d330cd2 0x316c33a8627035a) (w 0x23420081ef047a 0x14f40ca851b00ca 0x19d41ae40b9832a 0x2e413f8ae2844f)) (q (w 0x2e6032823d032a 0x34cc11187e90ccd 0xa3414581fb17ba 0x2e42f38605050e) (w 0x1940f7823d18b6 0x65633a86268173 0x4e40a082651b35 0x7ee16089fd068a))) (q (q (w 0x7ec52784930329 0x88e69d8b08832b 0x8c64898925120e 0x19a42e784e30fd1) (w 0x2cf4118c231159e 0x88428d8195035a 0x10040fd8a4f0926 0x19340424195811a)) (q (w 0x2b6c05d8567149e 0x338c0ca40bb9a22 0x2e40f78675017a 0x6b611e8c5b00ca) (w 0x23a446181e31081 0x25620fdcb3d124a 0x30a44f28811013e 0x2b3c4ff85290142))))))) (q (q (w 0x272c3a887df0cd2 0x1e5c4b589b90eda 0x2cf469989850f1e 0x93c6b081b703f6) (w 0x6b42498a4f1282 0x9fc14286290176 0x1941388c5b032a 0x19d40f780b9017a)) (w 0xbb847a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14942159955973048942596),(4,139101912670389),(5,40135731519513),(6,169328347734036),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,188186834760201105790816354310),(19,136355080093915),(20,32704399785777632013044495650311539124366253015044),(21,162738928459817),(22,1477298332434505745),(23,106663500726279),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,195717969240100),(34,145140366901257),(35,145140367032329),(37,11275534473),(38,13423018121),(39,13423149193),(43,15089778950057228369924),(44,104580865105314672913645659),(45,6937297221330591185111864796446741),(46,1139531660124889199),(47,8892371085556134215816),(48,129208119943343),(49,8892389116999288537254),(50,75264118759690552080818350),(53,13691617436),(61,14942214005766452543494),(62,2292105426830165765949484571869188),(63,11807213270257088299032),(64,837759151493054619),(65,106663500832914),(66,106664373272722),(67,113812473921682),(71,20855925909872747059740678),(72,208915598319645),(77,175928102060061),(78,126457461932231),(79,186925365960777),(80,25502392349),(85,210014103592991),(91,106663500800151),(92,75264118759690552080818356),(93,75264413957138077053419707),(94,616563660879384995498969964712),(97,1387141674135920659),(100,8539203950212026318532644777803780),(104,10182836931263069331474),(106,855785096552456355),(107,85772108734610),(108,98966516727957),(110,873787397950546031),(117,10256632915856673923090),(118,10256777031044749778962),(119,10256777044239291965458),(120,873787398823288983),(122,175938840789040),(126,968380583385489559),(129,100065961246871),(130,963857191877664914),(131,963870386017198226),(134,207265324556375),(151,391846156621488153),(155,128656283246664),(158,3407982),(161,227055728287797),(167,21475229725),(168,15495828001007576596484),(172,15638159557),(173,9445818464106941112487),(176,5192913419777892290314427847631006),(182,1297054836503805975),(184,1085498367650955313),(187,999920078253678739),(188,10805797016),(192,9187514497032537981048),(194,990912328102043799),(197,770076078898024136238843502614),(200,1297054836638056472),(205,131954080358574),(207,8892402627248079167657),(210,175925820301360),(213,71032472418536396462293157),(216,819753550150434983),(220,108210667280679874568093743),(222,175930249486384),(224,528167416438781946445677060562803386089476),(228,1531261260258500645),(229,544972941864362021),(233,94569275629730),(234,98967590576290),(235,98967590600869),(242,6287802019077125185721775689957380),(244,10846928735012546469922),(245,10847144907794660253730),(246,10847144912193109418018),(247,75264118759690552080818345),(254,589329282504779927391449628818),(257,819750800968704162),(258,1035923583082487970),(260,14131286924439724556413),(263,210014103625815),(264,1333099027826548774),(266,139103053766828),(269,1085496716638314654),(271,180327356686409),(273,5111746645576416389099461626486857),(274,21475328017),(275,9187564047075007783088),(280,5111746645579737239928077655228510),(284,846777897162915913),(286,9187559539076461412552),(287,89620667891861),(289,77380144857964063808282799),(290,1058459173606678686),(293,8670987639222433054882),(294,579413369261873683508621492378),(296,1603321603075416084),(297,1342130966160039973),(298,15385413319319393943644),(299,56631157547063),(300,8670969634171383292090),(302,69520023853918551547347096),(306,11476992165),(327,846779546229661850),(332,115464222986466793516924952),(334,11216124826914795126824),(338,97318457409704),(339,72544109294885952004866184),(360,1071985919098577071),(365,16980353196),(374,4169234405776414810148),(381,124834799207891880714362903),(385,1396148323769171990),(386,1720545485649231919),(406,210014304919631),(414,831994842449396930543895257113),(416,103915862605979),(417,8892389092256921264297),(428,27985150002),(438,2515206976177037316018260806860804),(447,138551150198964),(448,1663173),(449,77380144830871539422928946),(453,12819316918),(454,1040435979809480854),(461,9187518980837935972488),(467,15680173856103229587523),(468,1896048432028991513),(478,15532653962653879164969),(480,1720559783125852236),(483,6789217068525211025559),(485,8389599309),(486,138554169589859),(487,1441290983744348271),(489,15235383493),(490,13691846853),(494,409875398537920550),(499,6912925775),(500,12027664488512367419458),(501,8670956115124821647541),(502,12027736550504854511682),(505,8892389116449197318345),(509,963883583378350274),(510,60480052191273),(513,175930249420841),(515,26296830071498064200409110),(517,22818824212),(523,74962256325246109491724454),(525,67103463590368790980288686),(541,1558297154224234522),(544,169328347856925),(549,131955422748872),(550,128656686538949),(552,8633977045388866289770),(553,999919526887252140),(554,846779545692692634),(555,1540287703517159497),(558,68725584355381),(566,8855365003568129228912),(567,963885232645791938),(577,8781690634857503539346),(579,1513254010252525640),(580,1513271052884099148),(584,1612345298024849487),(587,131956831395942),(594,27984805925),(605,932356736383549611),(606,970644126849359521332597170201),(612,569509848800016688719550759062),(626,68726859464757),(630,8892384606251358871706),(631,8670969634171383144620),(641,7748821399743472656005537447591940),(645,307037240588836579333829165060),(649,139104932815035),(650,113261375971486),(669,14315182349739825954820),(686,231454378844210),(707,71939609662749818309951646),(711,8523364145387386757278),(724,16980582619),(725,131951596904472),(726,94569275646117),(727,12544920976194840526940),(728,7379535330903905869849),(731,169328347815956),(750,1121500773102297254),(759,1071983718196240547),(762,828762948897120277),(776,75263233171842781435642006),(783,138554572980310),(794,28991832114),(807,229254751494163),(828,1058467972988494019),(829,16980517084),(830,14499438098204019703812),(831,1769969080590188548),(832,14647012050793696116740),(833,14794631044877875544068),(834,15089787958356128956422),(835,8120926281),(836,7010605019008362463400),(837,11216124833512066236456),(838,1477228511432826888),(839,3547457),(840,27716763698),(841,1612349146651091011),(843,131404458803358),(844,3318025),(845,64987548177061670326337688),(846,188180185373013794954013704196),(847,14610163604140780027908),(848,14794640053176776130566),(849,14942204997467551956996),(850,122103647846613067556470802),(851,14351918195407746891782),(852,11363613222107137589284),(853,14610172612439680614406),(854,119988027662287466500734994),(855,1720513612227772519),(856,235235811468354868127023104006),(858,3252501),(860,3252503),(864,3449113),(865,22817767497),(866,2793753),(867,3186971),(868,3219739),(870,15237451998334200348739),(871,1540281106178498585),(872,8120926285),(874,3440879),(876,3350817),(877,1541591888941272553707278082113540),(878,7379535391383689314357),(879,3186983),(881,3252519),(883,31133455732189664775536648),(885,3449129),(886,3481897),(887,3219755),(888,3285291),(889,37782547672522726418989060),(894,15385025950923876761667),(895,28454961202),(896,28253634610),(898,3416373),(899,3449141),(900,1153058409375146137),(902,3547445),(903,2547833),(905,3449143),(908,3547447),(909,117658147291287),(910,3416379),(913,60477099384858),(914,139102986395829),(915,106663500726277),(920,1445695617258520584),(921,544968543817728020),(922,3383643),(923,28723396658),(924,3514711),(925,3514715),(926,3416411),(927,27985199154),(928,3187015),(929,9150512907099087233144),(930,3252551),(931,208930027315229),(934,3449161),(935,3481929),(938,3187019),(939,3219787),(946,3449173),(948,306277763567206420),(950,3383639),(952,3449175),(954,130869688371029469389119510),(956,106663500726289),(957,1396163716932083737),(958,981891382267494490),(959,873800593164091450),(960,13134523170631635591189),(961,3187039),(964,113261375897751),(966,210028196233247),(968,3416421),(969,3449189),(970,328795761704058905),(972,40135731519508),(973,56628808687657),(975,71032730672951778725888163),(980,562997785868541977),(982,945820043848148875719020249094),(985,3481969),(986,1004420926081917090),(987,423386197420032025),(988,76170222652916689826971703),(989,1053948976305422442),(990,11364248284083979247669),(991,1135013769598091388),(992,873798394140835894),(993,1387141674270367769),(996,53882244333604),(997,1720537788530892836),(1001,169328750534697),(1002,6789217068525479542932),(1004,17115575191170419564760689313000325124),(1005,7785354760954615988376),(1009,1387141674538803236),(1010,169328347856941),(1015,138555110064248),(1016,93700237486280254487330902),(1017,1071985919098495149),(1018,1477298338944311313),(1019,307037240588805054136437571588),(1020,968378385838825619),(1022,76169189653278907144822936),(1023,1071985917487882415),(1024,927837191354384408),(1026,115463853794978558131003447),(1027,1396163717200535577),(1028,169331434946613),(1030,8670969634170376511647),(1034,1765621063938744326),(1036,8043600154838470156311),(1038,927841590474686518),(1040,8781695141208057569449),(1042,1085494518957334697),(1044,1085498367650898096),(1046,1071984270166769859),(1047,1044962122310475815),(1049,6287802019077125185721775891283972),(1050,8560118005450527793189),(1051,129206710608035),(1052,208915598368797),(1053,463044587385349296835645391002),(1055,16108044413),(1058,8892402627248079315142),(1060,130857655820451),(1062,13135468926553853173796),(1063,25636331551),(1064,62267059218526488031903896),(1065,128655075287094),(1067,1071985917487866029),(1069,51681006362665),(1071,126458199302230),(1072,1878127502812692530),(1074,968374537346662553),(1076,8560329705973257380003),(1078,27716673615),(1080,113262516822174),(1082,229254751543351),(1084,71939646596776409353797790),(1086,1035941175671111782),(1088,981897980142665818),(1089,9298059832042410147964),(1090,127008827916394),(1092,188023938146383),(1094,102266125508775),(1096,129206173786275),(1098,569483248557709473859642834972),(1112,37781108817462384656433156),(1177,8523301092793580413097),(1178,8120975410),(1179,4612100382582012002340),(1180,14462598659850004201478),(1181,1582191371073917402547305542893572),(1182,2515298598550946102564872951824388),(1183,3375225),(1185,66526762426390),(1186,3383607),(1187,207261633257494),(1188,544992183452057641),(1189,1896052830545289252),(1190,1541626551262151142884897198227460),(1191,1261025489796145174),(1193,14351864145614343290884),(1194,12629004730225485405604926999238852612),(1195,14499483139698522718212),(1197,27716886635),(1198,53880633573396),(1199,27985149972),(1200,129208120131762),(1201,2089281327771039405301756061679620),(1202,463922444840394825),(1203,1396172513025081385),(1204,1396163716932059161),(1205,3481957),(1206,2089303612203088261587729672962052),(1208,3481959),(1209,27985616964),(1210,17181941947),(1211,66527030747172),(1212,126039298403474342844784690),(1213,131404995747998),(1214,1085496718316355754),(1215,1121523314097201315),(1216,1071985917487964323),(1217,140754468577483),(1218,195719647010852),(1219,3383655),(1220,1387177408666705956),(1221,1121496924677259414),(1222,544968544220520489),(1223,124258908332215),(1224,3383406),(1225,8121049138),(1226,991342),(1227,1558366973414039626),(1228,855786745887121574),(1229,3088478),(1230,991326),(1231,62129319952434),(1232,3137879),(1233,1035952722691031239),(1234,2433145),(1235,169336870682629),(1236,1121499673590669476),(1238,131945355190313),(1239,13909205359683929710617),(1240,195719982514212),(1241,13208364209366475857993),(1242,66527030706212),(1243,544996034964373574),(1244,3383679),(1245,3137913),(1246,8121098343),(1247,2924853),(1248,3416405),(1249,12581008259530182959129),(1250,3129583),(1251,10920981438528873594905),(1252,1085494518219399370),(1253,3514709),(1254,28790259732),(1255,824258248953872534),(1256,100063678734341),(1257,3137657),(1258,170427993727014),(1259,8120926276),(1260,131405465313438),(1261,25636429871),(1262,8120729620),(1263,991237),(1264,4464440851153048338457),(1265,170978017976361),(1266,2785285),(1267,3416445),(1268,3121529),(1269,68727597662268),(1270,8523395679382683541654),(1271,20737441842),(1272,208915598639163),(1273,9187406390848056967318),(1274,1153054011731599536),(1275,18791727109),(1276,188022327074841),(1277,22817767501),(1278,855787295844245658),(1279,3129423),(1280,3088705),(1281,3449209),(1282,25636511847),(1283,2941038),(1284,3514649),(1285,4464440851152175808532),(1286,1607825203843858440),(1287,8121073758),(1288,1153058409375260853),(1289,270245118056202276),(1290,574474002033287802400930152614),(1291,1040432131384615062),(1292,3088623),(1293,8781695141208057634985),(1294,196820165517350),(1295,196819494158374),(1296,196819964190790),(1297,196820165517382),(1298,208915598630941),(1299,3121493),(1300,23891599365),(1301,6936804533563976114249),(1303,210013633888335),(1304,66527366266918),(1305,8080529691030267969683),(1306,1558357077675171866),(1307,139104932995291),(1308,53882244333618),(1309,23892639749),(1312,1603418372716699653),(1313,2941285),(1314,1387141674136010777),(1316,210562785665094),(1317,175929444237353),(1318,210564866080828),(1319,112162871140533),(1320,1071985919501590726),(1321,187473309761572),(1322,1153058409375244441),(1323,1071984270165958695),(1324,1135020367473262716),(1325,15704498181),(1326,60479716679733),(1328,64986552030362042941857945),(1329,175929444130848),(1330,8781695141208057520291),(1332,842274297670394025),(1333,77380144830941916288123055),(1334,16710811720),(1335,9445872496305608679618),(1336,1085495069048692899),(1337,70126220762173494508462216),(1338,1387141674136125465),(1339,208915598639157),(1340,8120926228),(1341,1540287703718486089),(1342,186923151171609),(1343,131953475952692),(1344,170435509936150),(1345,14315015698961427202052),(1346,8523251546600273944726),(1347,169328750534692),(1348,2621485),(1349,186921540558873),(1350,102265051635863),(1351,131957100281908),(1352,170427993726998),(1353,25636462695),(1354,8121049191),(1355,1396163716932083743),(1357,1540278906014588953),(1358,1441321209106415661),(1359,21475205157),(1361,1085495067505197167),(1362,2547822),(1363,60476830924838),(1364,131953878605882),(1365,837768498012176421),(1366,1582161660512826952449269436645382),(1367,70730351788228314702299290),(1368,70730351788226115544768659),(1370,22817611796),(1371,13208332681418425950249),(1372,16980082781),(1373,140754468692156),(1374,1044962120432017571),(1376,1153058409375244457),(1377,8670956106878283063459),(1378,93700901641122298884218921),(1380,102266796671027),(1381,8670956120623252308167),(1382,17181941853),(1384,66526292525078),(1385,1333127614860410888),(1386,270248416926629930),(1387,1441314611499704328),(1388,1387141674136051732),(1390,463922444504735794),(1392,172627285418010),(1393,132507124883632),(1394,94909458548397637234024474),(1395,103371644043195086847918174),(1396,3449191),(1397,16980517083),(1398,210560168017942),(1399,51680737902630),(1400,13208364209366475661353),(1401,1387137825643986969),(1402,196819964190758),(1403,1387141674270367780),(1404,25703497778),(1405,68725785722939),(1407,14647174186978827886626),(1408,10994736877532027912235),(1409,68727597662261),(1410,70126220762172394527023240),(1411,231453372096537),(1412,4058747620860099223625),(1413,2809950),(1414,8120918103),(1415,8191349784655307579546),(1416,2793783),(1417,119861130453155),(1418,62128246087753),(1419,10404224894390134603803),(1420,1612349146651091017),(1421,3023169),(1422,107212853936277),(1424,97318457401512),(1425,1080977171944816765),(1426,1071985918091944099),(1428,1153054011328159825),(1429,1135039061318549662),(1431,1135039055815106663),(1433,66524144779286),(1434,856739739850376759401481732117),(1435,175929444081696),(1436,1071985919098839235),(1437,571995401465830571959456817302),(1438,15705358435),(1439,8191322758108935610527),(1440,102266795630643),(1441,53882244374564),(1442,1153058409979224233),(1443,170428262178854),(1444,1711496513744511068),(1445,69520023853916902279889046),(1446,122608365813934),(1447,112712626946228),(1448,1153058409979240617),(1449,14905212431228647825442),(1450,72846340884911893784314032),(1451,17181941941),(1452,60480052314150),(1454,25636298783),(1455,1414163272303042586),(1456,8523251547150365376681),(1457,124259512541362),(1458,1058450378654703779),(1459,124258908332213),(1460,8670987631525918818479),(1461,53882177380402),(1463,188022595969094),(1464,1071985919434211494),(1465,1396176911071592495),(1466,1004406083547447455),(1467,1896048432028991524),(1468,441400595929514009),(1469,8781690634858913194150),(1470,1135019818724262044),(1471,229254751543349),(1472,56631023444018),(1473,25568968736),(1474,15121510078609214046209153087049875460),(1476,1153058409979633848),(1477,70126220951341722899071142),(1478,3137857),(1479,128657222770774),(1481,990912328102273171),(1482,7932955736791659724953),(1483,131952670105653),(1484,3615890633659020361769),(1485,8892402627796627087535),(1486,307042983576775559181114671108),(1487,25636511851),(1488,1085496718383702214),(1489,22817759309),(1490,25636462639),(1491,12101424440460393652249),(1492,10920801280799883444249),(1493,7158165463548002844818),(1494,13208364209366475989071),(1495,1711499812279394396),(1496,128657222557782),(1497,1071985919098839247),(1498,1333126515751460900),(1500,162730472669201),(1501,10403119253),(1502,414364154624098324),(1503,16980517045),(1504,119860459299015),(1506,210563859537958),(1507,13135216814039457407012),(1508,180324806475784),(1509,153933574250504),(1510,1080992565509873716),(1511,1080990366486618164),(1512,128654940856372),(1515,1076460377775333538),(1517,186923151171603),(1519,1891570671394709554),(1520,927837192025522216),(1521,1540282755445858323),(1523,103915929772194),(1524,14499546182396724600850),(1525,927840490963058740),(1526,8670825501388973662362),(1527,170428262178838),(1528,130857656139819),(1529,12101964941685715771400),(1530,117661368910023),(1532,8781695141206715383966),(1533,1720513610751377495),(1534,693313525315847382333359595528),(1535,8781690634857772146863),(1536,193132549993065123368197554182),(1537,12101392913613734617113),(1538,129206710657187),(1539,129206710624419),(1541,1053954476615459010),(1542,1441214007125385257),(1543,6653437517734143567478510691098649),(1544,37780961243509794980020228),(1545,2810185),(1546,309503145664219350953172713476),(1547,1085494517682479270),(1548,9777116656828877504516),(1549,186923151171613),(1550,1612349146650714147),(1551,1261037034869563400),(1552,1333126515751460872),(1553,139102986535093),(1554,3791256005340419054067268658749729551830532100),(1555,12433447803443052937220),(1556,22951944199),(1557,27716837426),(1558,1531404198380904518),(1559,162731278016529),(1560,25636511791),(1561,202317723713553),(1562,23958667314),(1564,170427993628707),(1565,186921876103193),(1566,1477220814649892889),(1567,4058747620859897897033),(1568,2629742),(1569,17181941979),(1570,8043681192694063489095),(1571,175929444237359),(1572,1724935288440676425),(1573,1080962874132111419),(1574,1544748417559986184),(1575,1153058409979125913),(1576,777516413555760094553181634597),(1577,210014103625807),(1578,180333329285137),(1579,8892389116999288766630),(1580,210013633863759),(1581,16980517051),(1582,12629146746706792224430061777502388228),(1583,162730741145638),(1584,1540278906216013846),(1585,130857656017066),(1586,1396146124410314777),(1587,441400596197990425),(1588,27984830499),(1589,139101912670395),(1590,28253265955),(1591,1387163115082653732),(1592,128657222672470),(1593,855786745484386458),(1594,3210003715043231154195),(1595,20871659570),(1596,306277763567206425),(1597,53879761158166),(1598,8781695141206178521257),(1599,1080990368768319574),(1600,126455917600820),(1601,3800421132487614603289),(1602,1558314196654440474),(1603,9445818464105330614445),(1604,25569280050),(1605,1058466322110242887),(1606,8523224525002509721750),(1607,170849024859902946555495235588),(1608,1399617497595567998504921670402052),(1609,245135098992517561557031370756),(1610,25636331607),(1611,27716706391),(1612,50583642497092),(1614,14352066847730554765318),(1615,409875398537920537),(1616,1333127614860410916),(1617,56826302738952798155849876),(1618,1751954682080706564),(1619,508963386433093670),(1620,596757225156504625426975752354),(1621,68727597662267),(1622,92370051023005),(1623,186925366075412),(1624,25635840023),(1625,1958009),(1626,1720545485649231903),(1627,22817513501),(1628,22819635229),(1629,455616644918155087181675405458),(1630,21476286524),(1631,127008827957394),(1632,208915598630972),(1633,855784546662473897),(1635,963883581633183830),(1636,115455736574465212638429190),(1637,8523364145386782736542),(1638,1040435979809628329),(1639,72846340749790159054356616),(1640,188022327468105),(1641,463924641648795689),(1642,2785357),(1643,1085498917339250839),(1644,22817767491),(1645,927851486079336520),(1646,1396163716931960857),(1647,131954214576300),(1648,1139513522209980564),(1649,1153054009718202543),(1650,25635856415),(1651,8781690634858913095846),(1652,14832853164),(1653,175930249486368),(1654,1040449724778561682),(1655,101561870416186148748034056),(1656,6936804533563641110676),(1657,229254751510547),(1658,138554572750906),(1659,991261),(1661,968387181864665239),(1662,136905372795064),(1663,1076488967493869762),(1665,188022595969046),(1667,8781708649257690824860),(1668,139102986535099),(1669,66527634685988),(1670,1891544832804274202),(1671,138554169589873),(1673,127007687327907),(1674,128654941069364),(1675,138555110015096),(1679,27918164071),(1680,138554573144188),(1681,16913400042),(1682,102265185853589),(1683,13893099706),(1684,9150666026737168875640),(1685,129207784431791),(1686,138554572243051),(1687,127007687401635),(1688,56631157776457),(1690,1117005968963780728),(1691,120410684907682),(1692,9445818460806795591848),(1693,1135035764393869423),(1694,1022421581300023446),(1695,828762948898160788),(1696,6789226077373867524248),(1697,72846340749794557503545480),(1698,94909827262577444943003674),(1699,7600896329066378281118),(1701,8191322758108666937490),(1702,918837140468826260),(1703,579387977797812130688010534940),(1704,63475763726756775992746132),(1705,7896044216645155479575),(1706,824258248953856148),(1707,138554572701748),(1708,8670969634170040967327),(1711,1117024664687444036),(1713,131957100691567),(1714,1135006073419169829),(1717,131953610170422),(1718,986394981894971547),(1719,12544920976194840526916),(1721,129207784521903),(1723,423386197688508441),(1724,1116992771199557683),(1725,8120729629),(1726,66525017317401),(1728,103371643980144688172294198),(1731,846777347407683748),(1737,927842140230459543),(1738,102266662002749),(1740,68726859464763),(1741,75262569062031781012930706),(1744,8523251547150365376687),(1746,1135039060513144978),(1750,63472726080060526395751056403349946372),(1751,1058450378587398298),(1752,1040455773703495846),(1753,124258908332179),(1755,633898141695104556552377671705),(1756,927846539149631651),(1758,12961514535936590303655315639092953092),(1759,54500619650197871383622213826284421126),(1760,1261060124546637832),(1761,1414199006430928938),(1762,873798943896707223),(1764,1053968769125048378),(1766,25301065757),(1767,2621457),(1770,3088429),(1771,196819494387719),(1772,196819493969961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2462924 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14340b0851b0461 0x2cf41a28a4f0926 0x2ec3028287051a 0x22405c82c1017a) (w 0x316c33a81ef00ca 0x14c44284065847a 0x1940c040b98a5e 0xb3c51940658c7e)) (q (w 0x2f658889688177 0x35ba0b0c2ab15f1 0x1c444e085af0fee 0x1ee43bd836306c2) (w 0x224c47488d7115a 0xe420c0c9131056 0x1920cac6970486 0x29a2032c4c3099a))) (q (q (w 0x19d462741ad863e 0x6b43c4861083df 0xfec01e859083f7 0x163423d85908443) (w 0x11dc23a858a8463 0xfec4bf82208477 0x27642c542218b3e 0x1834008423d8b22)) (q (w 0x446a542439092 0xebc01f426f8026 0x13c4279813f047a 0xf401f859084e7) (w 0x21c44bd858c807b 0x128401e428b847a 0x2c3c55842bd893e 0xd760338b7c8693)))) (q (q (q (w 0x5de0a0834902ed 0xd264068db30105 0x2caa1bacb390905 0x3a1bac3750c1a) (w 0x144c1a4837500c2 0x12846d2434980ca 0xd262898349093e 0xd241668d1300c9)) (q (w 0x90e6ac824286eb 0x220c104c2090ccd 0xeae032822109a2 0x29fc16e82ab1ad5) (w 0x6dc33387e90e0e 0x7cc26981b50302 0x359415582ec85bb 0x24bc47488c311ae))) (q (q (w 0x135c1d582dd0412 0x2b0c0328019002a 0xd2c1a78b250bce 0x12641458389027e) (w 0x90c12482cd06ea 0x82603285130692 0xeac0da836f0355 0xd2c59285e70b12)) (q (w 0xb3400c8015027e 0x144c1218db90492 0x34bc24c859d0b3e 0x6ae03283490412) (w 0x6ac008860d03f9 0x1674697849907f6 0xd2400a80190412 0x17a448041ab80ca))))) (q (q (q (q (w 0x144c69141b59206 0xfea0d5c1ab0413 0x9042e24243899a 0x114c24c824285bb) (w 0x18045d082dd09de 0x2a9c46242438b2e 0x6c40f7818109ca 0x76431e82a9058e)) (q (w 0x162c2c885e70c12 0x130c2898b6709ae 0x90c0bb827309f6 0x1940d58597057a) (w 0xa7c2a08a6a8303 0x60214fc6750b2e 0x9cc14f841b075e 0xaf40bb803d08a6))) (q (q (w 0x1940d585970486 0x152c2868a4e8303 0xd2c1a6817b0656 0xfec2c88abd035e) (w 0x133426884ed0442 0x4fc55784990ca6 0x641668a710022 0x19d41218181002a)) (q (w 0x5ee03281ab0b2e 0x240a0c0c60b1765 0x6ae45488bf0016 0x1940bd81810411) (w 0x8860d588d28303 0x19d4303848d0c4d 0x5ec0c082438b2e 0x1584104417b80ca)))) (q (q (q (w 0x1efa0c0c06502f6 0x5dc104c8850b9e 0x15942b186370486 0x5ec0c085130ac2) (w 0x7fc41d417780ca 0x22c31d8d3709d6 0x263c0d8417b811a 0x162c2cf817b0c7a)) (q (w 0x2346d8847908fa 0x16320bdc17700ca 0x16320c0c283050e 0xd320d8c28104fa) (w 0x14c45954243849a 0x5ec0bb8d2300c2 0x162a0bdc51300ca 0x89a126c47908fa))) (q (q (w 0x93400986090362 0x60405d42278b2e 0xa2c113803d001e 0x5dc2988597049a) (w 0x42113c06502f6 0x9341138a710a62 0x5dc032817b0b2e 0x89e526866482f7)) (q (w 0x90a126ca710021 0x9ce0448083059e 0x158c44285cd0035 0x260c5c9427d8aca) (w 0x348c338850f18d6 0xa3c032817b0ac2 0x18e413e8141001e 0x5dc297806502f6)))))) (q (q (q (q (q (w 0xa061c8824284fb 0x822143c7131521 0x5ec51b85650ac6 0x29aa104c27d00ca) (w 0x82400780bb04f6 0x14f433a852f032a 0x1940bb827d0b2e 0x65610085928177)) (q (w 0x133405c83fb0c12 0x19d426881fb1422 0x158c0bb852d0a5e 0x19413e859702f6) (w 0x61c13940b98176 0x15942b080b9027e 0x1940bb817b0ac6 0x2ee30685ca8173))) (q (q (w 0x8f20bdccbb0fa9 0x22720fdc23b075e 0x82646388d90f52 0x7e418f8a1516c1) (w 0xa2e306882084fb 0x23ca14fc3af1059 0x159404142bd8b9e 0x40c25f42ed8ac6)) (q (w 0xd36151862a8693 0x2ff21bac657072d 0x2121d5c3d70812 0x2aba1d6c5630aca) (w 0x219a1d9c475075e 0x9a1dac86b185e 0xecc27c43d18b32 0xffe13d85c48767)))) (q (q (q (w 0x25da200c5a118f9 0x23cc4758aab0aa2 0x15842cf828a8813 0x114e0198aac8833) (w 0x11c65f589cf17c1 0xe5a239c35312ad 0x373c03e895706a6 0x11d61e4890486a7)) (q (w 0x277223dc2ab1269 0x304670447f8792 0xf244bb89dd036e 0x212a240c9030aa2) (w 0xce01b803315a2 0xbfa241c5650fa9 0x123e34f868101ce 0x9ba0d7c1af0405))) (q (q (w 0x1ce425c426f801e 0x13961d783fa89c7 0xbf2273c59f1581 0xe72275c73f14ae) (w 0x77e14d81df1802 0x4c00780110f75 0x22743e188c689db 0x5ac0a48c008a27)) (q (w 0x5ae28389568293 0x11c63c4851508e1 0x18a2236c01308d9 0x1c4c0a845498fe6) (w 0x23c255455792d2 0x15ae3388b56811f 0xa9413d827f0689 0x2a40a9894c84f7))))) (q (q (q (q (w 0x7340f8822c8b13 0x18e431d83b88b5f 0xe641498dbc8773 0x8ec21b45bf872e) (w 0x17062fa84aa886f 0x15842fac59f04f9 0x184e2cf86528c23 0x25d2310c3651829)) (q (w 0xf7c49d46238ce2 0x176429d462587b6 0x234c54888e48a77 0x19a414387e88c9b) (w 0x1bee3038626850f 0x1982251c4a31a25 0x35e17480d702ca 0x24174c4931a71))) (q (q (w 0x35e06b82f506f2 0xbd46a6836f05d1 0x1d8e1e489068ea3 0x245a3cbccaf0956) (w 0x128a3d0c91d0b9e 0x128e00a82c30986 0x1eae5a38d530601 0x6223dcc85311d1)) (q (w 0x1eee29884f50a8a 0x1fce3dc8aa50f55 0x2d7c15ec2bd11f1 0x5dc3f947f78e3a) (w 0x76406b84a30a62 0x16442f3860713b2 0x5416185650b16 0x2b0450884c314aa)))) (q (q (q (w 0x165c5d086750ca6 0x5de3fb813c81af 0x764251c9c50b25 0x1c0438c87e90f56) (w 0x32a42a682b30c6a 0x2e8450887b914aa 0x165c26186751582 0x1eae2cb8ba1057a)) (q (w 0x80a3f9cbbf01ae 0x1fde2c9815b82b6 0x199a3a8cbbb0ea1 0x1d82406cd031342) (w 0x1e843cb88119322 0x60c04180bf0182 0x18243a882430502 0x1fcc05c87f70bce))) (q (q (w 0x32a431b8639177e 0x284452a8ba101ae 0x165c33a84cd1582 0xfec23786fa81af) (w 0x164c2b2815a8487 0x5fc34b415b8b16 0x1eac140c34b068a 0xb941738265177e)) (q (w 0x90c06b815b0ca6 0x284456084c3099a 0x21a20adc5970cea 0x90c06b815b0aca) (w 0x165c33a84cd0986 0x194c172863c81af 0x642b18ca90762 0x165c33a8a111582))))))) (q (q (q (q (q (q (w 0x304c207415b81ae 0x244c3b180411536 0x241c45688c311d2 0x129c27f87a08487) (w 0x4dc09e83c91382 0x6c4314413d8486 0x179c0d8c58d0406 0x158c65483d7027a)) (q (w 0x2b0426680d70032 0x165c52a84c31422 0xf240c5413d8cea 0x354c45982a912d2) (w 0x366c44e88eb11da 0x4cc0bb834f06ae 0x182400987bb0246 0x5c08381b10bce))) (q (q (w 0xe2c0ad83f5075e 0x295426184cd0486 0x32a41eb813d0172 0x2b0406b80190ac6) (w 0x1ee42cb86751422 0x41e2cb86751422 0x163410181810b95 0x32a41d781070c02)) (q (w 0x2b0406b80190ac6 0x2efc2cb86751422 0xf40f98b8a81af 0xf631b849f0942) (w 0x2c63ea80b102f5 0xbb41d6808717f1 0xd5423941078aca 0x4f623184208267)))) (q (q (q (w 0xc0538c8509ba 0x56e05483588007 0x34416b8ca50e7d 0x2a0c34186b702b6) (w 0x129c1308153088e 0x54e4f389c11982 0x25520adcbd70b21 0xd8c2ec82e10aa6)) (q (w 0x76c383870106c2 0xaac57787e91426 0x5de14d81c50cd2 0x1dfa0bdca2714ed) (w 0x29bc2e1418b98b6 0x76e15586208363 0x3c5d582c71a8d 0xc84101c0130022))) (q (q (w 0xb962668cda85af 0x14544c584cd10a1 0x80c18f82d70f12 0xb9e2618cc685af) (w 0x78c57a8b29174d 0x35c52a887d1002 0x2f841e482d7103a 0x1d9c3a78761130e)) (q (w 0x7141b2884c85db 0x25ac38682ed17d6 0x13fc25387670ed6 0x2002176cbe10792) (w 0xec6005836189a2 0x1efc1d88bbf17d5 0x4c0078be105da 0x15345cc42ed8022))))) (q (q (q (q (w 0x32a43bf8beb1592 0x1df403280b901ae 0xb5c01f8be105da 0xbb60098011001e) (w 0x1a4440087611515 0x2fac32982ab0652 0x14542c88b450a9a 0x44009800f007e)) (q (w 0xb9a1d8c2d7103a 0xb5c40e82ab0706 0xbb41e483b110fa 0xb9c5a28bea85cf) (w 0xa2173c67505da 0x2adc050852507b6 0x261c37687dd0cd2 0x1d9c3b282b71372))) (q (q (w 0x2e042fd85e10ec2 0xbc27f83fd094e 0x4400787790e4e 0xa62a783c90026) (w 0x3c5c082b30315 0x19bc56680130022 0x16945f080290f7e 0x220443e82d7103a)) (q (w 0x3c173859700ca 0xa617280110026 0x1dea0c5c31f0405 0xd842618cc7154a) (w 0x4c014801b01ba 0x207416bc011001e 0x13ec53e42e58316 0xe5c3df834f0cbe)))) (q (q (q (w 0x1fb43b2868f037a 0x199c00d829b0fd2 0x80c06e83211002 0xb945f082d70f82) (w 0x3c00980290036 0x2e340de42038022 0x2f8414d80dd0cce 0x3c00980290036)) (q (w 0x80c3388a590022 0xaac2ab836085af 0x296416b818b103a 0x1c9c01782030ce2) (w 0x4c008800f0ef2 0x2c8a0c5c4c3198e 0x18cc1de40298052 0x15ac3df42038fd2))) (q (q (w 0x4c0c58beb0052 0x34d2014c011001e 0x7f20c5c0290c82 0x166c03142d7910a) (w 0x37606e801a80c7 0xb9601489951a69 0xfc28a859b0945 0x26e40088013001e)) (q (w 0x7f2173c18b0f8a 0x44007803f0ac2 0xd3c65e41fd8026 0x143c01386610c52) (w 0x18dc0d842ed8ce6 0x19a4663851b04de 0x13b41768881192a 0xa4173887d1526)))))) (q (q (q (q (q (w 0x1f4434787c51372 0x271433980130316 0x6c60c587c51372 0x21f2176ca190315) (w 0x2e7c2768b71140a 0x26e401f851505da 0x6c400d818b0f8a 0x6e008800f0026)) (q (w 0x2a4c23682e710f9 0x62c3e289b9173e 0xc5c0a88bea8363 0xbc3c485150626) (w 0x4400787790e4e 0x29640c58a030026 0x98461242ed8036 0x12644408cc10a4a))) (q (q (w 0x331c2608d4b19b6 0x3c3bc8727005e 0x279c4e080110026 0x19a428d89ff0f8e) (w 0x29640c587c51372 0x25b425c43618036 0x25a407282b7056a 0x341a1c1c76d128a)) (q (w 0x13bc1f5863700ce 0xd0c1b08c950efa 0x146c2f381b109da 0x17f43e289b90cd2) (w 0x373417282e710fa 0x6c52c815117d6 0x3c3bc8727005e 0x62c50180130022)))) (q (q (q (w 0x1ac41c1814880cf 0x140c65a8399066e 0x19c3bf82b306ae 0x1c9c01782ed103a) (w 0x4c008800f0ef2 0x25143e3871d13ce 0x27fc33487d10d1e 0x17f40c587c51372)) (q (w 0x296417282e710fa 0x11c41c840678036 0x29640a8820700ce 0x1de40c58a030036) (w 0x44007802f0e4e 0x3c17280dd0026 0x160200dc0110026 0x1a044b186ab0bfa))) (q (q (w 0x19e31982af0562 0x28bc2fd84670b09 0xf6c2608cda81bb 0x17f466389390cfa) (w 0x199c2c184b302ea 0x18cc15b866901ba 0x78c61c830105fa 0x3c3bc8727005e)) (q (w 0x1f344b880110026 0x192c3e289451372 0xa469a801b17c2 0x67404f85888293) (w 0x29646578cc115ae 0x22041ed804113c2 0xe3c66d880118b6 0xc5426084c50932))))) (q (q (q (q (w 0xbc3c4851504de 0x279c4e087790e4e 0x1f4434786ed0f8e 0x19a428d89bd08da) (w 0x5243e087c51372 0xaa4009800f0022 0x192c3e689710b06 0x34d4319801b17c2)) (q (w 0x100c0b541b18052 0x2efc1dd8a5913ae 0x9c24a8beb083a 0x1df466d80671272) (w 0x32541f083e50a52 0xbc0d88cc71972 0xfc3bc80390e4e 0x1a3c3e389c10aee))) (q (q (w 0x11b44ff86690fa2 0x26e433385fd137a 0x4c00780110f8a 0x192c3e689710b06) (w 0x34d4319801b17c2 0x1046df40678052 0x2964283842282d7 0xeec33989d70d9a)) (q (w 0x336c24a841d0c4e 0x1aec4b180eb02d6 0x1a8405680270eae 0x14a4568877d1272) (w 0xe4393802f192a 0x1d3c2bb803f0ef2 0x27fc3348a930f9a 0x17f42f389bd08da)))) (q (q (q (w 0x19c2be86330292 0x192c3e289b90cce 0xa469a801b17c2 0xe60088013001e) (w 0x2004440852502d5 0x1304262849919b6 0x15f401c8cc704de 0x1d3c3bc802f00ce)) (q (w 0x146c4ff89bd0f9a 0x26e433385fd0cd2 0x6c5f0864b0f8a 0x34d4009800f0022) (w 0x14946df40398052 0x1cfc44080410af2 0x131424c8cdb1002 0x1de4017826f0982))) (q (q (w 0x192c3e6874f0f8e 0xa469a801b17c2 0x146c009800f0022 0xa5c1ce40678bfa) (w 0x32e461681911506 0x1f343a787c71382 0x5ac32587d10d1e 0x1a9c3e6874f0e4e)) (q (w 0x331c29486a10dae 0x19a44de803900ce 0x44007802f0ef2 0x199c2fe89ff0026) (w 0x2f8432587c51372 0x2b60148d350036 0x156c2ac80df0cf9 0x133c49a8ad11002)))))))) (q (q (q (q (q (q (q (w 0x24e439380ad19b6 0x17f43bc802f0a52 0x27fc01c8067198e 0x26e44de86690cce) (w 0x4c69a864b0f8a 0x19e014800f0022 0xe403385791269 0x192c3e289b90cce)) (q (w 0x1df201cc0291a6a 0x161c6638c9515d6 0x17a423686690a36 0x26e427686670bce) (w 0xe443e818b0f8a 0x19e00780110026 0x19c01c81fd10f9 0x62c3e289b9138a))) (q (q (w 0x32742f08a8280cf 0x100c3bc8727005e 0x2f846e687d10d1e 0x161c66385290036) (w 0x19a428d86670bce 0x44009803910fa 0x19043e289b9001e 0xa469a806714b2)) (q (w 0x26e433385e705ae 0x3c01f86410f8a 0xa469a80110026 0x2402007c03910fa) (w 0xdcc32e40118b9a 0xf2444f401b8ce2 0xbe26389a28053 0x18b41db848d0869)))) (q (q (q (w 0x22e201cc5c70b8a 0x153c348403f8fa6 0x236c4038a6c80cf 0x25140668ab511d6) (w 0x29d438589cb0e06 0x19741a789751682 0x21da056c4cd0ce2 0x526431888f09a6)) (q (w 0x5ae45e831f11c5 0x62e2cb859f172d 0x6c628f8a491929 0x7f664a89a11a05) (w 0x2372137c3191729 0x13214bc8ed0566 0x158462b411d823a 0x24e42f0895685af))) (q (q (w 0xb9e1f8884485cb 0x12fa176c51f1239 0x181c00743438f6a 0x26fc12843618c12) (w 0x3340e282ab15e6 0x7e42cd82d68707 0xede24986268763 0x3a1decbfb1225)) (q (w 0x20e0418087010a 0x20a042c187167d 0x1f6a043c4a1093e 0x17a445343eb8c76) (w 0x24c46cc88f687fb 0x11b62ac873e88c7 0x317222ac24908a9 0x129c04f80cb018a))))) (q (q (q (q (w 0x313425b4471995e 0x113e2278bc088e7 0xe4224fc5eb041d 0x12ce1a5834502fe) (w 0x131e48185d7120d 0x1b6c15581b903d1 0x15d436d82d50342 0x176c34f8c8f0dc6)) (q (w 0x6842a784fd0a02 0x13be1c38bec89db 0x20a281c3651489 0x19a224dc49d0936) (w 0x22c1c8416182c2 0x3c01780848723 0x20c05983470722 0xbd424d863d0ace))) (q (q (w 0xc6c25982650492 0x2eec1a5402f8582 0xbc17782f104ca 0x2eec147402f8582) (w 0x2e421a40b38582 0x74c2b3806910ae 0xbd46318c050c7a 0x91c1a2828d0166)) (q (w 0x12ca059c2c1011a 0x9245dd82f10636 0x158431e849b08aa 0xbe16080b3005e) (w 0x2d1a059c60b16f5 0xd2a0e9c2b318ee 0x3940fe43918582 0x22a4472890f093b)))) (q (q (q (w 0x153c2aa81ea8a2b 0xac41b18c8e8aaf 0x16dc170800d05c6 0x180c302800e801b) (w 0x156633a8b5086c7 0x156e00c85651715 0x350c20ac4150c55 0x164c60b800f0542)) (q (w 0x8b22bcc1f90b36 0x11bc026834d03aa 0x164c07f80f30af2 0x285466b8cbf0aca) (w 0x166c5b08c8d0306 0x138c39b40f383f2 0xb3e1678082869b 0x20a271c73b0e41))) (q (q (w 0x1c222bcc2c3058a 0x138c26f45858ce2 0x56c2c544e38676 0x161e64a890e82b7) (w 0x35da2c4c5cf1179 0x231c46588c50a3e 0x18c22e3c899119a 0x145c035826b0a82)) (q (w 0x19bc32d865d02ce 0xee07d803a82cf 0x20a07dc51311b1 0x325446540bf817e) (w 0x22cc15688ae8a27 0x23cc6bb88a68a83 0x16c4459460391c6 0x36dc48a45b1918e)))))) (q (q (q (q (q (w 0x22e445188ef11be 0x1e6c47f463191fa 0x197e46488eb116a 0x232c45b879b1215) (w 0x316c463466f91da 0x1bee42d88f08d2f 0x103c4c2820b0a81 0xf242a78add143e)) (q (w 0x1d3c3b7879107c2 0x82e53d877312e2 0x82c46786fb1175 0x165c2d2866f0a3e) (w 0x228a105cc5b02ce 0x22e4466800b09a2 0x28dc0b385a50416 0x197a105cbbf0986))) (q (q (w 0x165c2d28c5b177e 0x59e0b385a30416 0x1cda105cc3b112d 0x139405d4541855a) (w 0xa162b0828517fe 0xafc1628ced02b5 0x14044af86be82b7 0x18dc2fa45a39796)) (q (w 0x39414345f58c76 0x9b4175837c850f 0xeb40fd437d82c6 0x11dc3078cff0112) (w 0xeb61fb882c83f7 0x7ec14f8107086d 0x22a463388e4820f 0x56a0fdc8f5121e)))) (q (q (q (w 0x1ff4279415b8586 0x1284162853f0a86 0x167c56080b90b52 0x41a14fc32500ca) (w 0x2c1404184f1084e 0x150c261804d007a 0x2b0406b853f099a 0xa7c19280650b3e)) (q (w 0x244c63388e8820f 0x18ba14fc3cd11f2 0x22b210ec58d043a 0x2f7c476429f853e) (w 0x29d43d48707121a 0x173c45342c386ca 0xb141618852858b 0x231214fc29f1592))) (q (q (w 0x22645e888cb18ce 0x75214fc29f118e 0x29cc2ad81d584d2 0xa7c18f81f90736) (w 0x2e42d484cd009a 0x41e08380650b3e 0x7561cd81d514e5 0x41e26884c3020d)) (q (w 0x7562cf831f03a9 0x2dda14fc1b70735 0x714161c15106ca 0xb8e64882e28737) (w 0x287a1cdc2ab0735 0x1c4c57483010fb2 0x2dac3f482b5056e 0x3252213c54f192a))))) (q (q (q (q (w 0x2d2a21bc51f1892 0x6ce31c83110366 0x10ee270843b0841 0x1286007860b10f1) (w 0x20a167c2cd059d 0x2652270c7f901aa 0x145448c460f965e 0x29ec072889e8a2b)) (q (w 0x18be5738d81096e 0x234c4548c1111c9 0x2164445892f09a2 0x1344454465f9046) (w 0x13f41e289d68cdf 0x228c66088ac878b 0x230c4e389068d7f 0x5408246fb925e))) (q (q (w 0x5600a8144820b 0x20a00bc0170289 0xb2c04140a38146 0x2d605a8082828b) (w 0x20a0a0c1410105 0x3fc04140d381a6 0x4ee09d808281ff 0x512041c1350105)) (q (w 0x51649981358592 0x13ba137c2bf04dd 0x4ec13942cb858e 0x13be1648a6084e7) (w 0x31d201ec4990079 0x126c1a147098556 0x18be258862e8687 0x7aa2d1c0cb0b45)))) (q (q (q (w 0x59c47a47218dca 0xac406382e08e4f 0x27040a98cae8e77 0x1d462f08dac82a7) (w 0x327433347798136 0x175605085d51506 0x14243bdc0cb14f1 0x4ac03b84208efb)) (q (w 0xe26e84db0006 0x1de23582750d4d 0x23e2368c4490da1 0x2c2427f85eb0e4e) (w 0x1c9e28f854f12ca 0x1c9c3bfc4c311d9 0x23c447784cd11d6 0x18cc578472780ca))) (q (q (w 0x2aac281478992ce 0x140a3d5c8c70e0e 0x1c9c38387ab053e 0x210c1048151118e) (w 0x231c026880b10e6 0x327c4774209913a 0x394203834f1576 0x16c418f88d91592)) (q (w 0x82447c86710ca6 0x227426688eb118e 0x1b72104c77f09a2 0x167c2ce840789a2) (w 0x82639388c70412 0x45e25586c5022d 0x722d8c0df018a 0x271c3468ba7090a))))))) (q (q (q (q (q (q (w 0x121602086ed0e9e 0x13f447c85a911dd 0x318400e468d8a0e 0x1b1647688731086) (w 0x1e442ed8c930ae9 0x1dcc36289c70dd2 0x210c08b8155090a 0x35c47a880b10e6)) (q (w 0x134444e80410b62 0x1a3447683c90e4e 0x25cc37444858412 0x7640ff82170faa) (w 0x236418d82bf1316 0x10424280db01ca 0xa6c47684d1113a 0x82406b88f51166))) (q (q (w 0x121647583c90e4e 0x19e4346c5790c79 0x23bc08380870ac2 0x13447c8b0509fe) (w 0x139c268853f0ce2 0x13ec24283250b3e 0x133426187270412 0x12160a286108413)) (q (w 0x262c29fc1830209 0xc6c15f81ff061a 0x140c14f80fa8d8b 0x1dac38686dd1b2a) (w 0x13406b88c714fa 0x23e41048727113a 0x3ee26684d102ce 0xbe4056856b118d)))) (q (q (q (w 0x3ec67a84d1113a 0xafc02681d4853f 0x9f424284d10592 0x101c463427d8b3e) (w 0x2aa42b588f8880f 0x23cc13e80fb080e 0xa7c46c854d0aa2 0xfaa242c4cd0e4e)) (q (w 0x9f431e84070636 0x23cc15481b70ac2 0xf242e68a390f92 0x23d4104872709a2) (w 0xa7c24288d901f6 0x324207dc4cd11d6 0x82625484a717b6 0x330214fc5710d51))) (q (q (w 0x17ec4d9440786ca 0x19044f48090890b 0x1c9e50a830c8d53 0x26e43e8868f0ef1) (w 0x17ec5d647798f8a 0x5f400b477f945e 0x5f400a47ab816e 0x1d4448f47ab8f56)) (q (w 0x1ed62e785e3110e 0x1eee2e785e31a9d 0xfe4080824d01fd 0x13fc0a9424d87ee) (w 0x1efe2e7891e82a7 0x10023e0c4ff0d0d 0xd8413f8d43082a 0x2d846468183001e))))) (q (q (q (q (w 0x7e460b81450b32 0xd8415088288803 0x7e460b8599001e 0xe245bf82bc8543) (w 0xec32583150f8e 0x67c2a685650ac6 0xc7c68b814503f2 0xa8420083171a2a)) (q (w 0x345a150c655107e 0x100418f82bd932a 0x20fc15086550bce 0xa9403483d28543) (w 0x12c245841d0c56 0x20b41008dc5001e 0xa841b088450b26 0xf4e41f8599157a))) (q (q (w 0x203427d81850f41 0x345c1c083bb13ae 0x2e3c41f84cd00be 0x20b42f3865501b6) (w 0xf4c07b803b0096 0xa8441f8599157a 0x36c568403b8982 0x6142668d16830b)) (q (w 0x2e3c32a803b07ae 0x195c53c403b8982 0x2b441ce83970216 0xa4432587d10d1e) (w 0x133468b8cb30c56 0x13045c786550b32 0x20fc24a82c507ae 0x2e6c007410b826e)))) (q (q (q (w 0x2634479418586c2 0x42a1c0c3650b9e 0x2aba085c137099e 0x5fc58687a1010e) (w 0x13045c7830f030e 0x166455e81350076 0x195441f80d71a2e 0xc1e18384a28077)) (q (w 0xeee1cb82930f75 0x26e433485271b9a 0x195c3e8868f0f8a 0x1f1c4f38b490892) (w 0x2e3c150858907a7 0x9cc200c1690982 0x192c3e289b9060e 0x195406b8d170076))) (q (q (w 0xee41f8599157a 0x9ca086c10d0c95 0x20fc2cc8abd0712 0xa841c0858884e7) (w 0x345413984cd1a2e 0x3a01dc6550076 0x42c01d8361032a 0xee41f81370b32)) (q (w 0x17c226841b0801 0x1f144dc86650a36 0x434325804b0f42 0x158c11e82a10212) (w 0x13045c786090bce 0xfbc2cc882d1a2e 0xb12025c655107e 0xec266804b099e)))))) (q (q (q (q (q (w 0x133409b403b826e 0x50464a87a08097 0xa9413582630696 0x17c1e9864a80bf) (w 0x195431c858916ba 0x18ac0258d1713a6 0xfc424585ef105a 0xec046860705ce)) (q (w 0x166415084c1171e 0xee41f8655026e 0x42e50b81bd1a29 0x2dc68183b30f41) (w 0x164c23c810b01b6 0x20fc303865503f2 0x2de2b185650c6e 0x2dc2c4805f07a5))) (q (q (w 0x23431c85650ac6 0x1f143b689b90522 0x345c32287d10d1e 0x4d402f40b78caa) (w 0x16240ff83f507a6 0x2dc0cf82310b16 0x19143e289b916ba 0x345c41f8607011a)) (q (w 0x13fc53c405f8caa 0x162400582c4816f 0x19542f382bc8217 0x42e268810a821b) (w 0x19d4085831f0c25 0x43406b8d150076 0x130c5c7410d907e 0x80469e8bfe832b)))) (q (q (q (w 0x166c0fc8592837b 0x10b466087a08463 0x3c10b89c90726 0x158c2ca8bff03b2) (w 0x36c08080ff0232 0x17bc26282c50082 0x1f3437687c713ce 0x345c32187cf1412)) (q (w 0x162401d86550986 0x8f641f810d0462 0x98e2998535001d 0x126c11e84bf037a) (w 0x3a0dec10d0bde 0x12fc2998ae304fe 0x158c2ca4085810a 0x8f62f780ff0616))) (q (q (w 0x17bc24d81bd010a 0x18a2042c83f021a 0x6161fc81850a8e 0x195c224878d0f75) (w 0x26e43478b4913fe 0x1f143e88dcd13ce 0x345a0dec6430f8e 0x20fc32a81bd0b2e)) (q (w 0xe1c13f8185037b 0x43441f808904e2 0x2dc68b4185810a 0x35443d080c10986) (w 0x163431b85650766 0x5fc0c383f7021a 0x19541fc8185001e 0x1e1429540b7810a))))) (q (q (q (q (w 0x1ae465789ff0cd2 0x1f1407789c11372 0x345c3228a0b0f8e 0x195426284c3058a) (w 0x3040b484b105f2 0x126c05180ef817e 0x2dc0fc81ff0b12 0x4041fb81350076)) (q (w 0xfe40c2800f02fe 0xdd45a440b7810a 0x1f1c3e889e70d1e 0x16240de86430526) (w 0x2dc2cb859b1a2e 0x19540c2800f0712 0x2de04283f9107e 0x373432b84490775))) (q (q (w 0x1a3c3e389e71692 0x26e44ff81690fa2 0x7e42c486430f8a 0x4d405b8101062a) (w 0x195468b808507ee 0x61409d80ee830b 0xe34051849b0076 0x40418a81f90b12)) (q (w 0x2141fb8135016e 0x5343dd40a38986 0x19a408c84431b82 0x26e4504841113fe) (w 0x1f343e287cf0e9e 0x162402086431416 0x165c2cd82c51a2e 0x9c406d824d01f2)))) (q (q (q (w 0x28c2c7800f062a 0xf5c01d883f0caa 0x2141fb813507f2 0xc7c0794085816e) (w 0x2d541fd805f01ae 0x67c11886390ac6 0xec202883f0b36 0x17e0428b8f021a)) (q (w 0x20fc06b810b1a29 0x1eea051c05f0076 0x279c224886d0142 0x1f144dc8b5d0f8e) (w 0xda44f540b78c86 0x2d742f080b70f76 0x190c3e2886d1372 0x207c020869c816f))) (q (q (w 0x100c13c85f9042e 0xa4c1ce8dcd0cce 0x1a3c5ae80b700de 0x1f143e886ed1372) (w 0x28c68b86430f9a 0xec2f0805f0b12 0xee0428b8f0caa 0x83420883a30825)) (q (w 0x254c3ae81eb0782 0xd454189570dbe 0xd42608136806b 0xe7418082b7056a) (w 0x33940ba8cb5171e 0x20fc30a87bb16ba 0x27fc2bb8a5b0bc2 0x25143e6874f0cd2))))))))) (q (q (q (q (q (q (q (q (w 0x19243e8868f0f8a 0xd632a803b0f72 0x137c09b83a50825 0x3945c7852b0982) (w 0x4ac32b8191021e 0xc041cb839d12a6 0x9d415982b7056a 0x1d4039830504f2)) (q (w 0x1d3c4a2868f006a 0x1f343e287d10e7a 0x27fc33386490f8e 0x195401d87b90cd2) (w 0x1b4c54187830d8e 0x296c4ab875d0782 0x37542f0883f0c2a 0x1bc3dd40358c92))) (q (q (w 0x17844ff803500da 0x17e14e839c806b 0x192201ac9d30069 0xd601a80739b9a) (w 0xec3dc812f0329 0x20fc06b8d1506b6 0x21632a80351a2e 0x214051c4d10589)) (q (w 0x21632a80351a2e 0x195401a84d11a2d 0x1c342b78af2816f 0x32bc3b0876b0d22) (w 0xaac05b82c5019a 0x35c05c8d150f42 0x3ec41f803b0f72 0x195401a8d17010a)))) (q (q (q (w 0xaac4f787c2806b 0x21601a87be8077 0x2146eb8a5b0f69 0x20fa05bc035167a) (w 0x212077c10b0ab2 0x1b9a079c4ff12ca 0x147429087bb03c2 0x1e840db85a301e6)) (q (w 0x1624020806504ba 0x19d42688b51058a 0x2cf42f0883f0caa 0xc6c04283e1006a) (w 0x3252077c0ef1a2a 0xb1454d87710fd2 0x2141f0883f03de 0x3ce32a80ef0f72))) (q (q (w 0x3cc2c48c830145 0x195407787b9010a 0x1e8401a80648147 0x28e0ca86550146) (w 0x63c077cb830cb1 0x1de432c40f386d2 0x2d742f1875106d2 0x26e40168dd7090a)) (q (w 0x1f144f3874f12e2 0x2e3c32087c70f9a 0x345c0428b3d14b6 0xb601a86550146) (w 0x42e2c182790afd 0x196428286b10cd1 0x17843dd805106d2 0x1f1c4f3802d0962))))) (q (q (q (q (w 0x1f344b884851bae 0x26e44ed8035167a 0x129a016c0850f8a 0x33941cc83c90cae) (w 0x27044dc868f005a 0x19043e387c50fa2 0xb632a80a31a2e 0x5c202fcce500bd)) (q (w 0x3394333839d0bce 0x2cf4039877f016e 0x1f344b88085006a 0x1f4434787c51372) (w 0x4dc41f84950c82 0x289405b4073805a 0x9c3bf87a1109e 0x279c4b889b900e6))) (q (q (w 0x19043e387cd0f8a 0x21401a8b3d0caa 0x14144f540278c7e 0x345c016804a806b) (w 0x11c2013c655004e 0x27342a0402d89fe 0x12e066854f0792 0xfac05a8cad1639)) (q (w 0x126a039c63d0faa 0x232a042cb671092 0x232464180a38986 0x23144678899099a) (w 0x2b4c46940b5915e 0x16542c581d90b2e 0x12e433383d70bce 0x153437687390fd2)))) (q (q (q (w 0x319c38a87170e26 0x233405c80fb17de 0x2324072804103fa 0x28c44c88c5099a) (w 0x3ea051c0b5115e 0x370435840b58172 0x1f3c4dc8a090cd2 0x2324020864b0f8a)) (q (w 0x23442fc85f70982 0x2354457886b107a 0x4cc2df40b79196 0x117c21f88c71272) (w 0xfdc208840f059e 0x2b5c0ec859507ae 0x1a3c17e8b7318ca 0x1f44376874f128a))) (q (q (w 0x10432587cd0f8a 0x179c4358803107a 0x1304464410d8552 0x2dc2b08b63021a) (w 0x231446689951132 0x232c05188d5115e 0xa6c0a7853a816f 0x318446483d111a6)) (q (w 0x1a9c1eb867d0b26 0x1a3c5ae84b91272 0x1f444dc876d10da 0x76413c86430f8a) (w 0x25a461c8301056e 0x179c4358803107a 0x226407288d5132a 0x233405b870f118a)))))) (q (q (q (q (q (w 0x2de05188d5115e 0x436051870f11a9 0x2b22087cb470d2d 0x1eb44c9813798b6) (w 0x26e4427810f04f2 0x21ac41e86430f8a 0x265446286150aee 0x43405b80a311aa)) (q (w 0x7642d9858c821f 0x1304464804115a6 0x158432187cd0dda 0x22644ca85e7179a) (w 0x235408788d3115e 0x1274465410f8146 0x2dc44c88c5021e 0x1db40728d02821f))) (q (q (w 0xb446441718f8a 0x21ac401883d0982 0x5c44658c390806 0x1f1c3e889c10d1e) (w 0x43408788d70c86 0x226446288af016e 0xb9205bc0a311aa 0x3734201830101c2)) (q (w 0x251434780dd13b6 0x1f143e889711372 0x200c41e86430f9a 0x23140f1889910d6) (w 0x28c46a80b7119e 0x4dc4a440dd915e 0x37446b8995179e 0x28c46a80b7119e)))) (q (q (q (w 0x18aa051c8c5115e 0x283a05bc1811642 0x286a06ec5f10a46 0x3274629410d8b42) (w 0x29ca087c84f0d4e 0xf0c2ba41378b42 0x60630085c482e3 0x10cc1fb81590771)) (q (w 0x15845b1857902b6 0x38e071877482b3 0x167c2f484d108a1 0x56e1698d630b3a) (w 0x167c0ad84d10441 0x56e1698d630b3a 0x28e46778501184d 0xf243a585d30ba2))) (q (q (w 0x22fc481873f0082 0x208c445866f1232 0x348c2d485e90aa2 0x6166b1859d0b3e) (w 0x1d2c0cac6170825 0x229c02083c9124e 0x22f42ce890109a2 0x1a7a0decd630b3e)) (q (w 0x1a0425380cb09fa 0x12ac2a98555018a 0x6f44e0873f0bb6 0x245c48088a70792) (w 0x249c42a881f110e 0x348c2d484d1030a 0x6520c2cd630b3a 0xa6c1cb872d0e9a))))) (q (q (q (q (w 0x238c18d8239069e 0x2f3400d80fb0566 0x18cc691800b0082 0xf242cf88bd124e) (w 0x6566b1859d1202 0x1e444e085c10ae9 0x1b7c0f68c5e837b 0x33bc3ad875f00ae)) (q (w 0x168c0de86e90e96 0xc6c11c80090872 0x246445f88e50082 0x17e4411888b0cde) (w 0x167c2bb85a90bd2 0x358c2ce81b50792 0x3ec15c82b30c66 0x348c0ad8bcd0036))) (q (q (w 0x654453415b830a 0x56e0c284d102b6 0x61648c85e9122d 0x114400d831b0c05) (w 0xa1c5e64195921a 0x65410384e702d6 0x130c486851f099a 0x17a46b1815b0ca6)) (q (w 0x19c41fe85a9030a 0x7861eb8b6e832b 0x33aa0cac4d10329 0x26844fc4221831a) (w 0x175c495424d96ba 0x6aa0cac5e9032a 0x13343388653063e 0x20fc497815b09a2)))) (q (q (q (w 0x2842139cbcd032a 0x20fc49782730ce2 0x1932139c15b032a 0x3345e642879582) (w 0x10447a84730036 0x6d414388bf17de 0x1c640ad84cd0ce2 0x239407284b70eee)) (q (w 0x61428f866f04e6 0x243c41f892f0b52 0x3a00dc1950986 0x56e1a28389070e) (w 0xa0425982890b19 0x147c1134185868a 0x11dc21a419589fe 0x1ca0dac5c50b92))) (q (q (w 0x1ce18d82bf0d8a 0x1712113ca0d1361 0xb3c31e40b7816e 0x1c1c171894a84e7) (w 0x1f742f182b1055e 0x7141b28a77126e 0xa86043863c850f 0x2bea15ecb37116d)) (q (w 0x281a162c4ff0a3e 0x2d2171cdd90bfa 0x2034389891d100e 0x244c33380e50fd2) (w 0x25e205ac8ad11d2 0x15a40da42e58daa 0x364c18740198032 0xae434841b59b42))))))) (q (q (q (q (q (q (w 0x119c26d42e78aaa 0x184007430788c2 0x9f62b0827c8617 0xd6c2eb8a750cdd) (w 0x1afa1b0c2ad0e0a 0xd6c32a803f03de 0x60201fc70513ce 0x330401f80650ac2)) (q (w 0x279c1ad82ad14ea 0x8cc1b080270e0a 0x24ea01fc71d1b86 0x26221adc85d104e) (w 0x3fc05f43618e0a 0x484267804e86eb 0xab42528360809f 0xd864d7864a8243))) (q (q (w 0xfca1c0c6710ca5 0x11a41f443938ac2 0x77660e81dd143e 0x175c4498ab9095d) (w 0x1d3c62a85991116 0x191c3e387cd1382 0x12aa1d1c0c10ae6 0x1f1c4e083b38ae6)) (q (w 0xee60608bb90c8e 0xeee3218a010449 0x18042cc8bf30b29 0x2662b080930132) (w 0x15e443983ef1009 0xeea1e0c5610582 0xf0417a83d1869e 0x26e44a280990b66)))) (q (q (q (w 0x191c3e687c50e9e 0x2ee40ec81b70772 0x25c04983b5042e 0xbd204cc63f040e) (w 0x21bc15f83d10746 0xed45dc8099036e 0x81c32187cd0dda 0x1d4c34782248133)) (q (w 0xf2462a43a3869e 0xe8e2ce88770746 0x224c1dcc6710cb9 0xe8c2cb888b0bae) (w 0xb6a04cc099111e 0x2694617426784ce 0x21aa1e0c88f0747 0x76416b43a38746))) (q (q (w 0x190c3e686ed042e 0x26404b809307a3 0x85a1e9c167111e 0x1bb41f4cc33105e) (w 0x24c32187cd0f66 0x222c04c8561012e 0x85422743f187a6 0xb74331858b0b86)) (q (w 0x30cc439834f0bce 0x1cbc3d887d3044a 0x1ba437686eb0e0a 0x1584103886b076a) (w 0x85604c83d31116 0x1cbc37587b307d1 0x158404b80930e5a 0x15ac10a43d38132))))) (q (q (q (q (w 0x84a10ac3f1111e 0x84e0e280970126 0xd94376872f0449 0x26416b81d90426) (w 0x84e43582151126 0x84c1f4c5d71115 0x373a109c2151126 0x84c06b888b07a6)) (q (w 0x24c04c83d08427 0xfa404b8213111e 0x218a04cc2151126 0x1a3c6e742138236) (w 0x21fa10ac6410fa2 0x173c44943d18172 0x30cc58d839c87a7 0x6c1f4c097012a))) (q (q (w 0x85444780d71116 0x17346a743f18132 0x1bc028806d0132 0x222c029807100aa) (w 0xe8e1f883a287e7 0x223c1f9816707a5 0x14c04c8d4f0746 0x1bc036805500a2)) (q (w 0x1bac1da409980e2 0xb4c1b282250e5a 0x21943fa4225840e 0x304089886309a6) (w 0xc6c4c582f301b6 0x7640f1886f057e 0x2545dc8217036e 0x26444a80970126)))) (q (q (q (w 0x14c038805100aa 0x1b04435806d00de 0x894396874d0dd6 0x78c43741139b9e) (w 0x222c2f583e8844b 0x2254089889302ce 0x1c402880550132 0x44e036806f00a6)) (q (w 0xc6410942f38782 0x282417a82ef0182 0x190c1dd87cf069e 0x44c4478093012a) (w 0x21ac5dc81b7057e 0x44c4d2888e8427 0x85c10982248227 0x25c04982f30226))) (q (q (w 0x14402a8099112a 0x1b4037805300e2 0x44e4dc849e8133 0x307a041c08300d5) (w 0x218c1ce872d0d82 0x254192832910d6 0x85444780970126 0x167c1c0809910ce)) (q (w 0x2644338215111e 0x854261888e812f 0x21cc64a83d08133 0x1cac394803f1372) (w 0x854447809519d6 0x26443d80971126 0x25c2eb8892807f 0xfc43580d71116)))))) (q (q (q (q (q (w 0x1af201fc215111e 0x24c04a811b0226 0x1c40288055112a 0x21ec036806f00a6) (w 0xfc032887f0132 0x522049c215111e 0x14402a8895086e 0x1b4037805300e2)) (q (w 0x19443f809910f6 0x25610a888f007e 0x223c0b3888b0126 0x33404a4093842a) (w 0x15ac43540938126 0x24e10a888f0126 0x133443b84ff12c9 0x21ec10a888f0a3e))) (q (q (w 0x15401f88950132 0x1bc029807100a2 0x146049889300da 0xfc028806510fd) (w 0x11a01fc215111e 0x11e01f801f1832 0x244a028c50713f5 0x59c48d405385da)) (q (w 0x56c25940559232 0x1aa036c0890116 0x90409d81310852 0xa34142406f8492) (w 0x1082038cd27071e 0xc74277408b8b9e 0x25606682508127 0x103c3a4876d1851)))) (q (q (q (w 0x212c01880370792 0x133442340978986 0x2f244234097812e 0x1f343a780370982) (w 0x25c42e86430062 0xc604b885d0066 0x2462019c2971969 0x95c473403789fe)) (q (w 0x23da04bc8f71246 0x334c47340999af2 0x14fa089c8f71182 0x46e4c585dd09a2) (w 0x248c2a781131245 0x18b467182a48227 0xf343b185748263 0xfc54141498b9e))) (q (q (w 0x85601f89568427 0x15a10bc03f0d3d 0xfc3514057807e 0x94601f8682844b) (w 0x1ee018803f00f5 0x95e018803f0d41 0xa16018803f0d09 0xa5e01f80310d4d)) (q (w 0xbb6018803f0d55 0xbce018803f1271 0x1a02194c03112a5 0xc433e43a38062) (w 0x1e0188006876b 0x25b21ddc0310cfd 0xfc06443c1807e 0xfc00e40c98062))))) (q (q (q (q (w 0xc440a401d8062 0xdb601f836c87a3 0xf4e018803f1939 0x5421f4c0311949) (w 0x2e120a8c03f0062 0x1eb21f8c031007e 0x1ac21f9c03f0062 0x142a1fac03f0062)) (q (w 0xfc49e43fd807e 0xc401f88b08803 0xc401f807c881f 0xfc01886f280fb) (w 0x104e01f88328823 0x2e720e0c03f0381 0xfc2294415807e 0x79601f81e48837))) (q (q (w 0x77e01f803103bd 0x123a1a9c03106a5 0x1b6a20ec031007e 0xc40bb4421807e) (w 0xfc2df4177807e 0xfc310442d8062 0xfc0ed44398062 0xc404741db8062)) (q (w 0xfc647408f807e 0xfc016443f8062 0xc4006402d8062 0xfc312400d807e) (w 0xfc29d444d8062 0xc401f84ec889f 0x4ce01f813288a3 0x114e018803f0ba9)))) (q (q (q (w 0xb0a213c03f084d 0xe6a161c03f0062 0x1d421cdc03f0062 0x1da22fc03f0062) (w 0x82203bc03f0062 0xa1a104c03f0062 0x43a143c03f0062 0x3322087c031007e)) (q (w 0x54a230c031007e 0xd6a018c031007e 0xb8c213403f807e 0x1ce45148a9b1146) (w 0x2adc3ce87a30f22 0x54e2a781e307c2 0xd6e45c84371169 0x1fa43898ae90f11))) (q (q (w 0x78c5ac8c450cd6 0x199a1adc35b0bd6 0x22dc0f18ca70406 0x84a101c5eb06b6) (w 0x205c200435b852e 0x228c21b889e8803 0x2332097c5c7025e 0x109e07287a903fa)) (q (w 0x119e4c2825f0841 0xbb2234c3290425 0x28410944718746 0x26434844738bc6) (w 0x122e527828e88f3 0x5fc0af833f0101 0x4d418480be8103 0xcfe0f9855a8613)))))))) (q (q (q (q (q (q (w 0x33c2247c35305e5 0x7346aa43238646 0x128e37d88ac893f 0x84a25bc71312d1) (w 0x1b8c0f444d380ee 0x2f1433344e785da 0x13be26688fc89db 0x1182285c3690429)) (q (w 0x1d940a8451d9862 0x205c1e48a8b0a67 0x19d42d28ac1119a 0x175c48c81ef1146) (w 0x24620f7c4ef123a 0x17ac20044ef8bae 0x133426188fd1212 0x7bc02a8655122a))) (q (q (w 0xaac05e44018c7e 0x233446f83c91516 0xc7c45188fd1212 0x161426684c31582) (w 0x167c0f786710702 0x17c417940bd8802 0x205c1cd88de83df 0x1e821c0c0bd1172)) (q (w 0x5c069439b8c46 0x1b45dd815d002a 0xbc417782650722 0x320c48440158582) (w 0x237c26688fd0986 0x9cc2b0891504ba 0x13444518b1d07d6 0x541b888b905d6)))) (q (q (q (w 0x2c4a00ac0bd0736 0x543ea88370986 0x5605e839b0582 0x133448a815311f9) (w 0x237c05e88b901ae 0x246400bc4c31212 0xc9c311891d0bae 0x247200ac0150636)) (q (w 0x18a2036c62309de 0x3a0a9c5970c02 0xc540be836313ea 0x91c13d8153040a) (w 0x2d941a283470482 0x228a0aec2c70cea 0xe5c39684d10192 0x3c246862d0522))) (q (q (w 0x5741c4838706c6 0x205c266836511fa 0x7141cd8623123a 0x2f445c8015119a) (w 0x24741c0806d0cea 0x1b600a88cd0c46 0x1a241c2815f0595 0x89a0aec2c704d6)) (q (w 0x88417983df0792 0x228c02080c90e5a 0xb2c10289990642 0x51c0af82151b5e) (w 0x133447e81c5102e 0x245417185e10bc6 0x1b41c0815d02a6 0x23342eb89190cea))))) (q (q (q (q (w 0xe6c05e88b9002a 0x1322064c623123a 0xe400c87ab0c0a 0x324035824118e6) (w 0xd741cd815d02a6 0x19d41c082c700da 0x233405e85d71232 0x66311891d002a)) (q (w 0x3c2468c870261 0x641c4838706c6 0xe042eb89190cea 0xe6c00a88cd00da) (w 0x5605e8623123a 0xc6c06b84d104b9 0x247405e84ef0033 0x16b4261811a8073))) (q (q (w 0xe41be826d0faa 0x2f41bf82bf0636 0x15ac4664039802a 0xe5c39687070fa6) (w 0x18fc036c0550536 0x5407d80bd1172 0x5a01cc34f0072 0xdfc2eb891909a2)) (q (w 0x1b401c8015123a 0x3ec05e88b90c7e 0x247200bc34f002a 0xe600b83b90bae) (w 0x18c415f831b1455 0x133447e8017002a 0x245433a84d1017a 0x5e01c891901ae)))) (q (q (q (w 0x23340e282ad0585 0xe402a891d002e 0x2f445c863f102e 0x246a00ac01501f6) (w 0x54200bc0150c82 0x15632280399406 0x1b600a899d1235 0x130447e8443181d)) (q (w 0x100c1ce80570322 0xa4c4ed86d90e8a 0x14ac1fa878b0f0a 0x1d3c484881700da) (w 0x1a3c3e289b90f9a 0x1f1c4f380a10fa2 0x32600a891b0c8a 0x4c600a83cb1235))) (q (q (w 0xadc53c811901a1 0x251418082ff041a 0xe743e78a090f8a 0x46632287d10d1e) (w 0x6744f084c111f9 0x2a435280d10342 0xd6448480151236 0x246c32287c714f2)) (q (w 0x94435b8225002a 0x94435b8119102e 0x33941cc83570262 0x1f144dc866902ea) (w 0x279c0508a0302a2 0x1a3c20188170f8e 0x5448d86450fa2 0x46432b83988233)))))) (q (q (q (q (w 0x1f144dc8b5d19ca 0x246c32287d10d1e 0x3260648119802a 0x54e1168269045d) (w 0x7920aec2250df1 0x1f1c3e2846d128a 0x5f6003872082bf 0x79606380cf08d1)) (q (w 0x6ba0d4c1a90409 0x270c25541af8506 0x121c02b875e840b 0x1b5a110c14f041b) (w 0x153c4ae422784ae 0xeec179422d924a 0x2c5412685b10be6 0x3ec48980b518ce))) (q (q (w 0x1d8c41580b902b2 0x23a406b8d21125e 0x22b448388c30082 0x8be2f38c40816b) (w 0x22b212ec49d1225 0x642134c015093a 0x30d40a44191844e 0x244a0a4c92b079a)) (q (w 0x23a403284c304d2 0x974474422789a2 0x322c2bc425d915a 0x9646b78a9b07aa) (w 0x1c5c28d89c10e72 0x1d8c5f787b70e22 0xacc456891301ca 0xf42b080fb0c7a)))) (q (q (w 0x97448e81070172 0x167c26888e90986 0x2d446b403d844e 0x244c64189250706) (w 0xf446184c3120e 0x128a05ac8ad11d2 0x1bb425384fd003a 0x340c3b787731382)) (q (w 0x32c06b80b5002a 0x16c41ec8117124a 0x244c12180e51906 0x1041c188d70986) (w 0x230c4748763115a 0xf62688907007a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,31608652914097814383393942521319503745894735642645),(3,1823994135250616324),(4,139101912670389),(5,40135731519513),(6,11363505126918846578692),(7,13825851550),(8,128656283148360),(9,113262785314974),(10,16711893082),(11,25234718810),(12,9187564016835015016612),(13,136905305702511),(14,2804202359321729925138),(19,1917053),(20,109961363890200),(21,162738928459817),(22,841837009003557752472588197892),(23,616565171888968467605315977368),(24,1878069770197336068),(25,945879889661094896923679580191),(26,563016479982190621),(27,1080983765725872221),(28,207266330877956),(29,441385752522563609),(30,1135044008718286972),(31,614054530138126393590352691218),(33,195717969240100),(34,145140366901257),(35,2804229382568962916361),(37,463910897753432089),(38,13423018121),(39,6789158511833712345236),(40,22818037837),(41,1135026967227105375),(42,68727597342724),(43,1842014031989407748),(44,104580865105314672913645659),(45,6937297221330591185111864796446741),(46,1139531660124889199),(47,945882915295724525622300835871),(48,129208119943343),(49,8892389116447317893286),(50,16711991515),(51,27716804658),(53,13691617436),(54,14630502490),(55,8670884048183659585691),(56,581901641826318762526434058398),(57,616563963369094313989039784088),(59,1751961284318208030),(61,222656339492894),(62,34155032438489284604035076),(63,11807213270257088299032),(64,105016045363355),(65,7527145383217088184475),(66,8781708649257422512309),(67,14698569890),(69,12175414081487779749954),(71,12544024681245590061074),(72,208915598319645),(73,968374536541331609),(74,1603321603075416089),(75,9150620990741028995166),(76,1116994974384062515),(77,175928102060061),(78,126457461932231),(79,186925365960777),(80,25502392349),(81,819754099503464500),(85,210014103592991),(86,1139547607136641049),(88,55617266225360728415731863),(89,8671010170416655884454),(91,596759038692835039703073423528),(92,16711901371),(93,8671010170415783207082),(94,136903828775002),(95,63475763668198435427893396),(97,1387141674135920659),(100,8043343415574581067817),(104,10182836931263069331474),(105,873797844385079445),(106,855785096552456355),(107,136905372786869),(108,98966516727957),(110,66528037527631),(113,1072084487135599528868707557401),(117,10256632915856673923090),(118,10256777031044749778962),(119,68725651243040),(120,873787398823288983),(121,68725650989081),(122,175938840789040),(125,16711630906),(126,968380583385489559),(127,968380584794800279),(129,100065961246871),(130,963859941059395735),(131,136904902926505),(133,1612345298024710191),(134,8781690634857973473449),(135,1752110268949422126),(137,9150620990741029388408),(140,981853444283637791),(141,9187442419645075996835),(142,13423009929),(144,229256563482677),(151,296761784860888076077377385707014046842935),(152,119855156772941),(153,1769956439092584452),(154,13020618931),(155,69822882502625414641688712),(157,873801142920011931),(158,12175328522440708546626),(160,986394983572717723),(161,227055728287797),(162,1040442027123564713),(164,9298212965421903396900),(167,21475229725),(168,230905830875140),(169,8560118007651766681736),(172,8671010166568364974248),(173,7600905337914900496554),(174,1373639670742876164),(175,113945058919814036109803524),(176,53882378444853),(179,16980582641),(181,9187532492732100952104),(182,1297054836503805975),(184,195719646961700),(187,4169387529263458361348),(188,10805797016),(189,187475121897525),(190,252559716987521837669936152580),(192,1085496718316552362),(194,574474002033274293251248373930),(197,1121524415822520373),(200,2877899259225504448536),(202,563010432668459068),(205,131954080358574),(207,8892402627248079167657),(210,175925820301360),(212,1035923583082487973),(213,8855337967675237072949),(214,1121499123834806441),(215,100067035119783),(216,6107619398),(217,8486524692189158899862),(218,69823066997088299727077529),(220,108210667280679874568093743),(222,15385413320422663667780),(224,64473561576999749321982063056982835204),(228,1531261260258500645),(229,544972941864362021),(233,53880029634598),(234,75264155491030419136331912),(235,98967590600869),(237,562980193548009476),(238,886463599383047497444481114147),(239,6490650871193495840607651783475224),(240,188029843759191),(242,22972025781610655768551428),(244,10846928735012546469922),(245,10847144907794660253730),(246,10847144912193109418018),(247,1765473183785664542),(253,72543445221110894620967010),(254,6107619350),(257,65894353276273129744556087),(258,2693539924121657483284),(260,12544200330428224389124),(261,12544542658427676434472),(262,24483625881584896529629188),(263,210014103625815),(264,1333099027826548774),(265,1747438439814627332),(266,1769956437951479812),(267,1783467236833591300),(269,1085496716638314654),(270,5192893617573409778599407530746025),(271,180327356686409),(272,792306108768524960832237699076),(273,5111746645576416389099461626486857),(274,1823999633479925764),(278,9298194909238193963028),(279,2629871),(280,8892402627246200119465),(284,846777897162915913),(285,1044962122311262411),(286,71939609631215274062962839),(287,89620667891861),(290,1058459173606678686),(293,8670987639222433054882),(294,5838725145),(296,1805985234970443780),(297,1342130966160039973),(298,15385413319319393943644),(299,220457316237342),(305,14967038126),(306,11476992165),(307,139103053521067),(311,968378385771700377),(313,124258908389563),(318,1121525515335164073),(320,8818390446779663794346),(322,224855362748446),(323,563000534513295364),(325,8671014676765800259753),(327,846779546229661850),(331,213860246470686),(332,115464222986466793516924952),(334,11216124826914795126824),(335,11363640256900115111986),(336,124259512238242),(338,97318457409704),(339,72544109294885952004866184),(350,11806880069860931059744),(353,562979093835186180),(354,68725584355387),(359,13020651699),(360,1071985919098577071),(363,1085496718383702182),(365,16980353196),(366,1071985919098577069),(369,6912598057),(370,126952596702563702745292850),(371,27716444195),(372,9445818460806594265256),(374,217708537167902),(377,215509513912350),(381,124834799207891880714362903),(385,1396148323769171990),(386,1720545485649231919),(387,1558296054712623175),(388,519993456228230582797042139284),(389,1058472919851032734),(401,6936791018366443921556),(404,1751936541212688388),(406,210014304919631),(414,831994842449396930543895257113),(415,8560329699376321863843),(416,103915862605979),(417,7932991760090046677142),(420,67103316034428399917424792),(422,441400596936146966),(425,7971779290015281558481987357081604),(428,27985150002),(429,23576857594774246886965252),(432,4464472393944639283225),(433,132507192090782),(438,307032101584111000490510352388),(442,532377692656404243436818088084),(449,328793012924915737),(453,12819316918),(454,1040435979809480854),(456,846779546430947482),(457,1085496718316462281),(465,1787965338231652356),(467,15680173856103229587523),(468,1896048432028991513),(469,5679624399387421229176268479791129),(470,1071984270166909123),(472,1085496718316200105),(473,22817316884),(474,1769950939722170372),(475,1153054011731804365),(477,216060678782980),(478,1720513610752114812),(480,255041944849009797557095907332),(482,66526561017929),(483,6789217068525211025559),(485,8389599309),(486,138554169589859),(487,1441290983744348271),(488,215529915031585),(489,213862461562910),(494,409875398537920550),(499,6912925775),(500,213861655527428),(501,950360688592978072),(502,12027736550504854511682),(504,225328059175747842285173432324),(505,14093816933753324683294),(506,3505286745255513014302),(509,963883583378350274),(510,37480131907816965250711556),(511,1071985919098495151),(515,208915598630965),(516,70729539982853788553650234),(517,22818824212),(519,562982392571305988),(520,563003833182494724),(521,767553957406875633022677721092),(522,37480832956149360251600900),(523,74962256325246109491724454),(524,1121525515335098537),(525,23576045938027306682605586),(526,51509349594487843047117902443731714052),(528,188182603630526434778720468996),(531,8043591132795606851609),(534,6490564214786467435133729746657284),(539,56630956449865),(540,562979093835055108),(541,856754247476734489161519087642),(543,2545848859249099292676),(544,169328347856925),(549,131955422748872),(550,255037713608641146354984435716),(551,213312839319556),(552,3992318005798888957432471946786731744628457476),(553,115466435861701885690101764),(554,1058449279075770522),(555,1540287703517159497),(558,68725584355381),(559,945823972746274071331012313092),(560,1720424541450518558),(561,9298276008119837245532),(563,7220780478119978636980990737874948),(567,963885232645791938),(568,23576488659887275137712132),(569,1747605571018260484),(570,136352864600133),(572,15238127599858473697378),(573,66527030599733),(575,8120770580),(576,626470202807119198977501560939),(577,69823841733316148160954516),(578,1612345298024783945),(580,1513271052884099148),(581,7527113854721564467354),(583,6490650871194270684927389168009220),(584,1612345298024849487),(587,131956831395942),(589,14430134434),(591,824258248953847956),(592,71032952232065437472768158),(593,732936674438918812053525200932),(594,27984805925),(601,6936818044912614621354),(603,1896063275570184217),(605,932356736383549611),(606,970644126849359521332597170201),(611,138554572865608),(617,274851403513696068247367155716),(624,7932973754488771240105),(625,27808651491856697530859546),(626,963883583579685063),(627,23576045938032805247467550),(629,126041954748135061550719026),(630,7382818854),(641,1387177408263913497),(645,14499703833674664738820),(649,1720492717480042548),(650,8855419057759310774384),(654,1720437186103001118),(665,187475121577988),(672,235302065496117),(676,77380144857965714686623917),(683,1324112719359836199),(685,8560329699376321839267),(686,231454378844210),(693,16980582581),(700,13020602547),(707,1720507013413077083),(711,8523364145387386757278),(721,50029725425672),(724,16980582619),(725,131951596904472),(727,70124486763725866201800840),(728,391850552654454792),(731,169328347815956),(759,1071983718196240547),(762,1121523314969731241),(775,1135039055815188583),(776,9187537021625664159913),(777,1153058409308160169),(783,138554572980310),(785,16980582587),(791,103371643980144692064665687),(794,28991832114),(807,229254751494163),(815,9298280541410439889008),(823,136905304703000),(828,1058467972988494019),(829,16980517084),(835,8120926281),(837,11216124833512066236456),(838,124258908389557),(839,3547457),(840,27716763698),(841,1612349146651091011),(844,3318025),(845,64987548177061670326337688),(850,122103647846613067556470802),(852,68727597342749),(854,119988027662287466500734994),(855,1720513612227772519),(858,3252501),(865,22817767497),(866,75264155630643657657573528),(867,3186971),(868,3219739),(870,15237451998334200348739),(871,1540281106178498585),(872,991309),(878,7379535391383689314357),(879,3186983),(881,3252519),(885,3449129),(886,3481897),(887,3219755),(888,3285291),(894,15385025950923876761667),(895,28454961202),(896,28253634610),(898,3416373),(899,3449141),(900,391846156621488147),(902,3547445),(905,3449143),(909,117658147291287),(910,3416379),(913,60477099384858),(914,139102986395829),(915,70126220951325229083672742),(920,1445695617258520584),(921,544968543817728020),(922,3383643),(923,28723396658),(924,3514711),(925,169328347742227),(926,3416411),(927,27985199154),(928,3187015),(929,9150512907099087233144),(930,3252551),(931,208930027315229),(934,3449161),(935,3481929),(938,3187019),(939,3219787),(945,138551887888453),(946,3449173),(948,306277763567206420),(950,3383639),(952,3449175),(957,66526627733529),(958,68727597146137),(959,1720571877149917263),(960,13134523170631635591189),(961,3187039),(966,210028196233247),(968,3416421),(969,3449189),(970,328795761704058905),(971,1531362425193586708),(972,40135731519508),(973,56628808687657),(975,71032730672951778725888163),(976,138554170359898),(980,562997785868541977),(985,3481969),(990,11364248284083979247669),(992,68727597654089),(997,1720537788530892836),(1009,1387141674538803236),(1010,169328347856941),(1015,138555110064248),(1016,93700237486280254487330902),(1023,1071985917487882415),(1027,1396163717200535577),(1028,169331434946613),(1032,2793582),(1036,8043600154838470156311),(1042,1085494518957334697),(1050,8560118005450527793189),(1052,208915598368797),(1055,16108044413),(1058,8892402627248079315142),(1060,130857655820451),(1063,25636331551),(1071,126458199302230),(1072,1878127502812692530),(1074,968374537346662553),(1078,27716673615),(1080,113262516822174),(1082,229254751543351),(1089,9298059832042410147964),(1092,188023938146383),(1094,102266125508775),(1096,129206173786275),(1178,8120975410),(1183,3375225),(1185,66526762426390),(1186,3383607),(1187,207261633257494),(1189,1896052830545289252),(1191,1261025489796145174),(1197,27716886635),(1198,53880633573396),(1200,129208120131762),(1202,463922444840394825),(1204,1396163716932059161),(1205,3481957),(1208,3481959),(1210,17181941947),(1211,66527030747172),(1214,1085496718316355754),(1216,1071985917487964323),(1218,195719647010852),(1219,3383655),(1221,1121496924677259414),(1223,124258908332215),(1225,8121049138),(1226,991342),(1227,1558366973414039626),(1229,3088478),(1230,991326),(1231,62129319952434),(1235,169336870682629),(1236,1121499673590669476),(1238,131945355190313),(1241,13208364209366475857993),(1242,66527030706212),(1243,544996034964373574),(1244,3383679),(1245,3137913),(1246,8121098343),(1248,3416405),(1253,3514709),(1256,100063678734341),(1257,3137657),(1258,170427993727014),(1259,8120926276),(1261,25636429871),(1262,8120729620),(1263,991237),(1264,4464440851153048338457),(1265,170978017976361),(1266,2785285),(1267,3416445),(1269,68727597662268),(1270,8523395679382683541654),(1272,208915598639163),(1273,9187406390848056967318),(1275,18791727109),(1276,188022327074841),(1278,855787295844245658),(1279,3129423),(1284,3514649),(1291,1040432131384615062),(1294,196820165517350),(1295,196819494158374),(1296,196819964190790),(1297,196820165517382),(1304,66527366266918),(1306,1558357077675171866),(1308,53882244333618),(1309,23892639749),(1312,1603418372716699653),(1313,2941285),(1317,175929444237353),(1319,112162871140533),(1320,1071985919501590726),(1321,187473309761572),(1326,60479716679733),(1329,175929444130848),(1330,8781695141208057520291),(1338,1387141674136125465),(1340,8120926228),(1343,131953475952692),(1344,170435509936150),(1346,8523251546600273944726),(1347,169328750534692),(1348,2621485),(1349,186921540558873),(1350,102265051635863),(1351,131957100281908),(1352,170427993726998),(1353,25636462695),(1354,8121049191),(1355,1396163716932083743),(1358,1441321209106415661),(1359,21475205157),(1361,1085495067505197167),(1363,60476830924838),(1364,131953878605882),(1372,16980082781),(1374,1044962120432017571),(1378,93700901641122298884218921),(1380,102266796671027),(1381,8670956120623252308167),(1384,66526292525078),(1386,270248416926629930),(1388,1387141674136051732),(1392,172627285418010),(1394,94909458548397637234024474),(1396,3449191),(1398,210560168017942),(1401,1387137825643986969),(1402,196819964190758),(1403,1387141674270367780),(1405,68725785722939),(1407,14647174186978827886626),(1408,10994736877532027912235),(1409,68727597662261),(1411,231453372096537),(1413,2809950),(1414,8120918103),(1418,62128246087753),(1419,10404224894390134603803),(1420,1612349146651091017),(1424,97318457401512),(1433,66524144779286),(1434,856739739850376759401481732117),(1437,571995401465830571959456817302),(1438,15705358435),(1441,53882244374564),(1442,1153058409979224233),(1443,170428262178854),(1446,122608365813934),(1447,112712626946228),(1448,1153058409979240617),(1449,14905212431228647825442),(1451,17181941941),(1454,25636298783),(1455,1414163272303042586),(1456,8523251547150365376681),(1459,124258908332213),(1460,8670987631525918818479),(1461,53882177380402),(1463,188022595969094),(1464,1071985919434211494),(1465,1396176911071592495),(1466,1004406083547447455),(1468,441400595929514009),(1471,229254751543349),(1472,56631023444018),(1476,1153058409979633848),(1482,7932955736791659724953),(1483,131952670105653),(1487,25636511851),(1488,1085496718383702214),(1489,22817759309),(1490,25636462639),(1491,12101424440460393652249),(1492,10920801280799883444249),(1495,1711499812279394396),(1496,128657222557782),(1498,1333126515751460900),(1502,414364154624098324),(1503,16980517045),(1507,13135216814039457407012),(1510,1080992565509873716),(1511,1080990366486618164),(1512,128654940856372),(1521,1540282755445858323),(1523,103915929772194),(1524,14499546182396724600850),(1527,170428262178838),(1528,130857656139819),(1530,117661368910023),(1535,8781690634857772146863),(1537,12101392913613734617113),(1539,129206710624419),(1541,1053954476615459010),(1542,1441214007125385257),(1549,186923151171613),(1552,1333126515751460872),(1553,139102986535093),(1557,27716837426),(1560,25636511791),(1566,1477220814649892889),(1567,4058747620859897897033),(1569,17181941979),(1571,175929444237359),(1573,1080962874132111419),(1576,777516413555760094553181634597),(1580,210013633863759),(1581,16980517051),(1587,441400596197990425),(1588,27984830499),(1589,139101912670395),(1590,28253265955),(1591,1387163115082653732),(1592,128657222672470),(1596,306277763567206425),(1597,53879761158166),(1599,1080990368768319574),(1600,126455917600820),(1604,25569280050),(1606,8523224525002509721750),(1610,25636331607),(1611,27716706391),(1612,50583642497092),(1616,1333127614860410916),(1617,56826302738952798155849876),(1621,68727597662267),(1623,186925366075412),(1624,25635840023),(1626,1720545485649231903),(1627,22817513501),(1628,22819635229),(1630,21476286524),(1632,208915598630972),(1633,855784546662473897),(1637,8523364145386782736542),(1638,1040435979809628329),(1639,72846340749790159054356616),(1640,188022327468105),(1642,2785357),(1644,22817767491),(1646,1396163716931960857),(1647,131954214576300),(1650,25635856415),(1651,8781690634858913095846),(1652,14832853164),(1655,101561870416186148748034056),(1657,229254751510547),(1658,138554572750906),(1659,991261),(1661,968387181864665239),(1662,136905372795064),(1665,188022595969046),(1668,139102986535099),(1669,66527634685988),(1670,1891544832804274202),(1671,138554169589873),(1673,127007687327907),(1675,138555110015096),(1679,27918164071),(1680,138554573144188),(1681,16913400042),(1682,102265185853589),(1683,13893099706),(1684,9150666026737168875640),(1685,129207784431791),(1686,138554572243051),(1688,56631157776457),(1693,1135035764393869423),(1695,828762948898160788),(1696,6789226077373867524248),(1698,94909827262577444943003674),(1702,918837140468826260),(1703,579387977797812130688010534940),(1704,63475763726756775992746132),(1707,138554572701748),(1711,1117024664687444036),(1714,1135006073419169829),(1718,986394981894971547),(1719,12544920976194840526916),(1721,129207784521903),(1725,8120729629),(1726,66525017317401),(1731,846777347407683748),(1738,102266662002749),(1744,8523251547150365376687),(1751,1058450378587398298),(1760,1261060124546637832),(1762,873798943896707223),(1764,1053968769125048378),(1766,25301065757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2462924 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x173449585610541 0x24bc15f84d10d8a 0x2d6032803d01ae 0x24bc05a81591a1d) (w 0x41a05ac06501ae 0xf405a811784fa 0x45c03240b580ca 0x8cc0c0892e822f)) (q (w 0x1c7c3968335181a 0x1d8c2b083511296 0x3ec46b82ad00ca 0x230c05a8d650172) (w 0x35940a4803d022e 0x2d446b82ad022e 0x2d601e80b901f6 0x35ba0a4c4c31225))) (q (q (w 0x235c0a1876109a2 0x24920acc3cd0ec6 0x35c69641818446 0x14c0ac81810447) (w 0x2d448384c31226 0xa9a029c3cd1256 0x7e42cf84d1009a 0x56601e831f01ae)) (q (w 0x24940c0c1bd1a3d 0xf34495876302b2 0x14c47c81ad063e 0x20d45e34159807a) (w 0x16944c3896b15ea 0x12ac69187610ece 0x1d8c456804d019a 0x56446b803d063e)))) (q (q (q (w 0x132c48389251a76 0x249469d8c3f1226 0xf3405a8015120e 0x344c08e81d4835b) (w 0x5640d685f5191a 0x14c47c82c7063e 0x88c4954053807a 0x5662658912823b)) (q (w 0x14c08e84d11105 0x34ec61f8158823b 0x54483811d124a 0x6020acc3cd016a) (w 0x24940ac88830636 0x24ac1e68053023a 0x522029c03d0ec6 0x153c0de876f08ae))) (q (q (w 0x249401e831b0ec6 0x47605a8015120e 0xf5c4dc83430779 0x80425582050ec2) (w 0xf1c0608163047e 0x1d8c4d48d3f1a82 0x241c05a831b115a 0x14c08e86111186)) (q (w 0xca20a4c03d057e 0x12ac2aa844f018a 0x1e444e081bd0086 0x6dc25185a30dd2) (w 0x24bc46180410292 0xc6c08e80d70c22 0xf43b1882b057e 0x22b402980b5002a))))) (q (q (q (q (w 0xb240ea4043920e 0x32f411440b58c22 0xa741ca411d863e 0xed422686f7031a) (w 0x287c2c083db0bfa 0xb5408e81d9143a 0xabc15881b7038e 0x24941168bc70a9e)) (q (w 0x261c4b5868f016a 0x12ac3b087670ed6 0x235c441800b019a 0x20ac456804d0086) (w 0x14c01e8763120e 0x52c26e403d89a2 0x1fa43b285010952 0xd1a021c7e70e7a))) (q (q (w 0x133401e40538276 0x240a05ac623007b 0x13340b3866f0f2a 0x3ec1a882ad007a) (w 0x82c45a411d816a 0xf7462180bc8293 0x66c5f3822b03b2 0x1340c58419067e)) (q (w 0x197415682d309a2 0x2f60b38b970ce2 0x2f4032812f1149 0x1344056889b1142) (w 0x2b607d835105a6 0x153c3f483a91149 0x242a05ecb6b192a 0x2f447d88a10096)))) (q (q (q (w 0xab42688065002a 0x9f45cb404b86a2 0x59c26180ad0096 0x130c638404b81f6) (w 0x229c25b816a815b 0x26b42a887e90c26 0x2b45b58c95172e 0xab4268867102ce)) (q (w 0x2972056c5a9002a 0x12c00d80ad167a 0x133408e80fb02ce 0x234a00dc0b5007a) (w 0x6c01e81670ad6 0xd3c03e83968097 0x1d94347865d1746 0x325402187e90fda))) (q (q (w 0x2c542d480150a3e 0x226426188cb049a 0x1344338856b1006 0x2b42b588c8815b) (w 0xf4266801b0096 0x4b436482f28037 0x29c0a5812a807b 0x2b639a84dc8097)) (q (w 0x13fc2038b070fb9 0x2d422e88a0816b 0x226421388c4816b 0x2d626b80b51196) (w 0xcac5cb818b19f9 0x2e408380fb0146 0x130c05a801500ca 0x175c32f40bd89a2)))))) (q (q (q (q (q (w 0x19e423741078caa 0x152410e8ce90a7a 0x2e243008ba10656 0x5403285610b2e) (w 0x19d426884c3016a 0x2d626680bd020e 0x15244468acb12f9 0x158430082d71742)) (q (w 0x3340bd8796817b 0x542d58d5709fe 0x134405a8655022e 0x175c0d54107899a) (w 0x41c26884cd14fe 0x130c05e8026820f 0x133403280b90b2e 0x1d7205ec1070cea))) (q (q (w 0x110c2f18cef0a16 0x1d3c3ee8ba71982 0x10425387670eca 0x232444c88af0792) (w 0x185426884cd1006 0x41c05a867516a2 0x47605e801509fe 0x227a096c4070029)) (q (w 0x5240e286c30a06 0x4b43ee87650e0e 0x19d45a884d1099a 0x5427f8107016a) (w 0x18b205ac11d017a 0x18a205ec5c51642 0x41e33a802707fe 0x1c0446d82b5087d)))) (q (q (q (w 0xf242f180c50196 0x12a425380290ada 0x13343c987651482 0x23ea014c01509fe) (w 0x325442f40cb992a 0x33041a780cb0472 0x194401487dd0fd2 0x1334032801509a2)) (q (w 0x2c2014c0b501ae 0xafc18d89f3020a 0x13445a281070052 0x22404680b50cea) (w 0xd8c01340cb8986 0x2042044c0890196 0x30431487970bce 0x9941208d4d054a))) (q (q (w 0xb045a28a4f0966 0x1a603482e88197 0x1f7428f87130fe1 0x32c07d89f115f6) (w 0x1954013802900d2 0x13fc33a8b45099a 0x35c2618065002a 0x46c05840cb816a)) (q (w 0xafc18d81a91316 0x35c26180cb0032 0x2d433a84d1168a 0x15a401340198112) (w 0x18a421a87fe8113 0xa4046860500d2 0x6401385670196 0x35c33a8b4500ca))))) (q (q (q (q (w 0x2c40d94029816a 0x35c04480290636 0x2d433a84d1168a 0x6626180190c72) (w 0xa628f8b0b0c5d 0xa4485820311b9 0xb9449340298a2a 0xacc2a887110e26)) (q (w 0x39407d81fb17de 0x239428a890f0172 0x175c00c84d11152 0x2263f38c9480d3) (w 0x1ca046c0a505fd 0x19403480b509a2 0x3262034c069022e 0xf240348015006e))) (q (q (w 0x6426685d71206 0xdc2eb890e806f 0x1b0c26340378032 0x130c01b40698caa) (w 0x3254261861e806f 0xdc2a682550fce 0x5405a807389fe 0x2c600c865500ca)) (q (w 0x13343ee876500d1 0x64032801509fe 0x2ebc017802880d3 0x9c058834f064a) (w 0x2d426680691982 0x19400a84ff0032 0x6432a80728053 0x19400a80b50636)))) (q (q (q (w 0x158401340198052 0x120a00cc0370032 0xa62b2856301a6 0x139200cc4d10031) (w 0x316414b402f8476 0x1dc1cb4037909e 0x129c32b86690cce 0x26e43e389c116ba)) (q (w 0x191c3e8868f0f8a 0x7c011821880cb 0x1a60f18b32803f 0x199c03b86d300fd) (w 0x1f144dc8213042a 0x852039c7d10d1e 0x1de27f88170a0e 0x16203fc9e31589))) (q (q (w 0x15845b340598e7a 0x2d615f89608163 0x139a05cc1d913c1 0x32e2a78a1f0216) (w 0x1e7a06bc6010c55 0xf2c1ad4105859a 0x41e32287c510da 0x45e2558d7b01a1)) (q (w 0x19208dc0e905fd 0x97c40b82130ae6 0x108a032c0151236 0x1f143668a2108ca) (w 0x32208ec7cd12e2 0xe4c48a811d07c6 0xca4484833d11fa 0x1cfc0548065022e))))))) (q (q (q (q (q (q (w 0x1f1c4e084210956 0x246432287cd0e9e 0x19543d0856f0b9e 0x1d5400a891b0ae6) (w 0x1adc10a875d0426 0x47640b825f04a2 0x5341e880a717d1 0x14a41cb839915c2)) (q (w 0x1a3c3e289b90e3a 0x1f1c38282df0fa2 0x266c47782ad06a2 0x29c0a5803c825b) (w 0xcd4570827702e6 0x1cac383871d05be 0xf61a882ad0e5a 0x1e1c00b812d0a55))) (q (q (w 0xe5c672827504ae 0x19a44ff803d0732 0x5448d89d30cce 0xbb200bc3510666) (w 0x1dfc22f403d95fe 0x8f41a140a78a9e 0x178410a412d8bde 0x109425d8082825f)) (q (w 0x91c120806f001e 0x61c23e800e80df 0x146c0364083851a 0x5c62d88ee80db) (w 0x52e5df88cc8293 0x1520acc561131d 0x58e00a891b102e 0x242440b80a1020d)))) (q (q (q (w 0x246a0b3c0151236 0x52a0b5c015137a 0x5e62d88ef002e 0x1f1c38284a515ed) (w 0xaac00a891b0c8a 0x52448e414b86ca 0xf420a4c9190296 0xe5c32c8a8900ee)) (q (w 0x1d402f40778732 0x8543c186f70a56 0x205c06481310426 0x1dc1b389ff0cd2) (w 0x26e43e8868f0142 0x19143e389e70f8a 0x337202fc0151236 0xf2c0b3807304f2))) (q (q (w 0xd9c02f84b116ba 0x284333866900ee 0x26e43e389e7102e 0x1f4434787c5128a) (w 0x17e00a891b0c8a 0x233402f8bbf1239 0x246202fc9190292 0xac42204017802e)) (q (w 0x11141e182130746 0x1ce25485b70956 0x277200bc0171239 0x58c00b40758f02) (w 0x25dc0cc811c80ef 0x37020a4c0151236 0xa5c0648669008e 0x178c239877f008f))))) (q (q (q (q (w 0x205c518810b0292 0x26e43e6897100ee 0x2843e78a090f8a 0x4c432287c713ce) (w 0x242426288a3002e 0x3262a780151236 0x11cc3bf89db008d 0x25c440b84050bc6)) (q (w 0x28243e289b90f9a 0x1f1c4f380a10f9e 0x228c00b81310c8a 0x5448d8909098a) (w 0x34ac66140478a9e 0x159c2e1842f0026 0x22e425f810101fe 0x65c0dd85e70936))) (q (q (w 0x25dc0a4811d15ea 0xf5c02388fd004e 0x2334036854f0192 0x2843e6897100ee) (w 0x246c32287c713ce 0x4c402f88df002a 0x22e2009c909002e 0x9c08e83b10376)) (q (w 0x279c050807712ee 0x5c09886450f8e 0x4c48a84c111fa 0x17c46f89191212) (w 0x22e2023c0151236 0x3141d883bb097a 0x11c2a889dd122e 0x245426088fd0792)))) (q (q (q (w 0x4c426288a30026 0x1f343a788171212 0x17c46f80170c8a 0x4e00a891b1232) (w 0x178c0b380650f95 0x26e43e686ed0232 0x12c44f380a10f8a 0x1f1c4e0801300a2)) (q (w 0x246c45c80170c8a 0x2d7422f4047802a 0x245c1d8804680cb 0x2d740328453122a) (w 0x28400985e310da 0x1f1c3e289e71372 0x237c48d88170c8a 0x246400b801500be))) (q (q (w 0x33c2b9800c8027 0x175c00940179af6 0x17e2ec8012808f 0x176c1fe8c690411) (w 0x1a3c65c8047102e 0x19143e389c10fa2 0x17c00a891b0026 0xde4060832280cb)) (q (w 0x1b627d82db0952 0xcb46188b5d091d 0x233440b872511de 0x26e4023891d00ca) (w 0x1f1c4e08cb90f8a 0x4c32087d10d1e 0x1de00a891b1212 0x237c40c8bef11dd)))))) (q (q (q (q (q (w 0x1b40e88d871a9a 0xde428b87c5128a 0x247403288cd05b6 0x13ec25480c1008e) (w 0x1b63e389c11212 0x314088801d0431 0x22e414d839d00b6 0x85c36986b500da)) (q (w 0x12a412783c3042a 0x1dc27d82db13ae 0x11c48e88171972 0x1bb43e389c100ca) (w 0x1a3c3e2876d0f9a 0x242400986410fa2 0x16e02f80151236 0x14740b985e715c9))) (q (q (w 0x23bc1a786690cce 0x16c25887250cc6 0x245c3e289b90e3a 0x246c32087c70b9a) (w 0x2d5a02fc013002a 0x245c2b0805f0a86 0x247202fc0130b9a 0xb6a02fc05f008e)) (q (w 0x5ac00940658482 0x56a02fc05f122a 0x126c0ff82490166 0x1b615f85610162) (w 0xf244eb844907f9 0x4c40b80778bb6 0x4e00a891b11fa 0x4c058c0cf08fd)))) (q (q (q (w 0x233400a891b11fa 0x16a009c04700be 0xe8a009c0130982 0x15c44ee40158562) (w 0x16e054808c808f 0x47c184813b0b1d 0x2cec5ca8315071a 0x3e416384bf07ee)) (q (w 0xe3459d85ee80bf 0x17e07c805f0936 0xf02046c0cd01d5 0x11dc0ad40c58c9e) (w 0x2da42e485c50966 0x3ae07d88f68193 0xab409387011a19 0x4162b4810481f7))) (q (q (w 0x64200cc0190035 0x53c1ce89ff109e 0xbb200dc72d0fd2 0x69c1d183f1046a) (w 0x4461598b5f066a 0x240a014c6390051 0x1ef446840118022 0x4761598c7a8233)) (q (w 0x170a08fc2850f5d 0x14a037c5c500de 0x57c4304053859e 0x4c63e385770556) (w 0x4ee2a985550839 0x44a017c02f0b15 0x5cc58b41138032 0x16ca0a4c4db09be))))) (q (q (q (q (w 0x64491414b8032 0x58e00c88aa82bf 0x13520b3c01911a9 0x64488416b8032) (w 0x60600c890482f7 0x24b20c3c0191261 0x64473418b8032 0x65e00c89288323)) (q (w 0x23020cdc019104d 0x6433b41a78032 0x6ae00c83308353 0x105a0d6c019065d) (w 0x6469441b38032 0x75600c8d44837b 0x357a0fdc0190fdd 0x643a142018032))) (q (q (w 0x81600c8d168407 0x118a105c01908e9 0x6404b421d8032 0xfe00c803e812f) (w 0x11e204cc0190131 0x6403f42238032 0x54c66f8b608033 0x1fe0fc8145026e)) (q (w 0x4a09bc1f10625 0x20c25f415389f2 0x18e409a83f719ce 0x20e0fc8c8d0626) (w 0x4a113c4f50025 0x168403f422b89e2 0x126c04140498092 0x2d4a03fc0f90126)))) (q (q (q (w 0x277c0cd4007800e 0x24e4e8819a8107 0x2ea03fc31d00fd 0x158414540bb8ac2) (w 0x2ce2b080b2845b 0x56a11ac3170b5d 0x158c673415b858e 0x8e01184208473)) (q (w 0x128211dc025087d 0x840f2423d8ac2 0x38e29080e28043 0xbea006c0250019) (w 0x183c0c341e5930e 0x77600281dc8487 0xa00fc01f0381 0x18cc09d400389fe))) (q (q (w 0x70624c80128277 0x4a043c0870025 0x10cc00942558856 0x97629b801284b3) (w 0x4a134c4310025 0x143c009426b8a1a 0x9ee288801284db 0x4a13ec52d0025)) (q (w 0x14c400942838a5e 0xa3629c80128517 0x4a09fc13f0025 0x13a400941398272) (w 0x5060a080128523 0x4a14ecd6d0025 0x13dc00942a189e6 0x1be424806e8027)))))))) (q (q (q (q (q (q (q (w 0xa7a071c18d01c5 0x420d429f8c66 0x62c1810b09ce 0x42e432828904dd) (w 0x3302144c4430c39 0x18cc19d42a59912 0x16627f8058854f 0xc646e28c8d0051)) (q (w 0xa62b28563057e 0xade0cb85cd0315 0x976146825d001d 0xa3606683b315e5) (w 0x1d82164c3d30ccd 0x21c11540ad815a 0xb3609182a08597 0x84c3368523052d))) (q (q (w 0x49c09285b9046e 0x1c7c3f48337066a 0x16ec1f884e2824f 0x1574380855f0b7a) (w 0xb561d78c0a846f 0x1aa16fc26d0e49 0x49a135c26b04f6 0x59c1a782ad046e)) (q (w 0x316c5df865d01d6 0x19cc13685d10ba6 0x13ec0cb819b040a 0x5560aa83fc824f) (w 0x49e10281270cf5 0xc3a102c1410541 0xb2a11bcda119f6 0x2b4253427b84da)))) (q (q (q (w 0xd02056c501024a 0x4c31e86630516 0xca2165c26d04f6 0x49c15b42e587ca) (w 0xba612a822a824f 0xbae13482830455 0xa82017c02f0b85 0x170a178c06b0272)) (q (w 0x39c01f426984d2 0x91405d42fb81d2 0xb345af40bb801e 0xb3612a806a848b) (w 0x182c13443018b86 0x7ba187c5610613 0xa2c11541ef8be6 0x35cc448800f010e))) (q (q (w 0x159c0a0834a8627 0x159453243158c72 0x17f40f384ec8637 0x9642b385c2863f) (w 0xc8442481408643 0xc8e12a85c88283 0x26ca192c18f00f9 0xe3a193c54f0bda)) (q (w 0xc44114818304fe 0xafc0e681f101aa 0x24345cf890e81ab 0x63419241f1992a) (w 0x1c213fc3970732 0xc74024432581ee 0x23b45d881428093 0x4fc1b1432b8a3e))))) (q (q (q (q (w 0x10a42e141418282 0x31a4062432f8ace 0xcde2a9817c8663 0x81200ac2af0029) (w 0x5c1fe4205810e 0x25dc16c847e867f 0x58a008c9350022 0x1544008434193f2)) (q (w 0x249a008c8d3124e 0x1f12008c0110902 0x441a2c64312b6 0x1a1c27d87248697) (w 0xbca1adc34b1202 0x213c06e82151862 0x2c42ed8077078a 0x207c32a835b11a2))) (q (q (w 0x240432087c51372 0x46093834b0022 0x9b4058c1c10455 0x35ec1fe434b84fa) (w 0x208c0c581f10402 0xd3c15482f483e3 0x2b8419c833b179a 0xa840b481731a4a)) (q (w 0x146c13681c108c2 0x84a100c4b10cce 0x7c4100810f1af6 0x199c2e985b90bf2) (w 0x1c744dc81b70ba2 0xf243e387c51a16 0x240c47a8641133a 0x4432a818b1046)))) (q (q (q (w 0x8041a281268403 0xbd6280877a8403 0x113a19dc26d0cc5 0x2d746bd8345852e) (w 0xd6e1e489ff1862 0xd4a1aec3bb1269 0x118417983c51af6 0xe721b1c9ff1862)) (q (w 0xd8c1b8cce50c32 0xf240cb8667103e 0x1f44347881f06b6 0x65c32087c51372) (w 0x804480892711e6 0x47c2ff40118022 0xad42248466823f 0x47a0cbc6330556))) (q (q (w 0x105208dc11b16e6 0x208c4bb8449153e 0x46c33342019206 0x275c10086330a9e) (w 0x27044878cd11972 0x1db44a289b90f8e 0x19143e8868f0f8a 0x118208dc9030792)) (q (w 0x1e9c54485e5078a 0x1a3c3e289b900f6 0x1a1a15ac6450fa2 0x2dcc0a786330402) (w 0x34221bec90304ea 0x9b41a5837f84aa 0xad21c2c84f0703 0x19541be8385043e)))))) (q (q (q (q (q (w 0x26e43e6874f0b6a 0x1f4434787c5128a 0x199c25889030c8a 0x26e42da86550236) (w 0xe5647286450f8a 0x81213dc98104f5 0x9ec12c8bf50bde 0x153c33489210a36)) (q (w 0x32e44eb826d0402 0xf242da86550b0e 0x924029439b9206 0x8e4007815b0712) (w 0x2ea445f81f90166 0xe5c02f834f1152 0x9d413c82631242 0x1f3437682710bfa))) (q (q (w 0xad42f387d10d1e 0x19541cd84b1070a 0x26e43e389c10b6a 0x179c3e8868f0f8a) (w 0x240c3e6874f043e 0x19043e289b90cce 0xad210fc011072a 0x46c1be81750962)) (q (w 0x25144ce88e517de 0x27fc33387d10d1e 0x240c32087c51372 0x47c13a80f48237) (w 0x14a413682010a9e 0x243c2c38cb913ae 0xf244ce85b50caa 0x1f4434787c71382)))) (q (q (q (w 0x1f144dc89ff0cce 0x80207ac9030c82 0x70434384d9054e 0x53c46982bf12c2) (w 0x9d413b8921034a 0x26742da865513b6 0x312a100c6671206 0xd2c1cc82551846)) (q (w 0xad4427816f04da 0x267407a84b10402 0x1f4434787c70e3a 0x19043e289b913fe) (w 0x87c47a811b1206 0x3d632a80110b6a 0x1ac102813908a9 0x9ec12a825918d6))) (q (q (w 0x81c0a5406b84da 0xbf439f84eb0aae 0xa0c168800e8237 0x80616e806b0516) (w 0x20c10fccb9089d 0xa9e6bd844e84f7 0xad61e482971026 0x17cc2f8829704f5)) (q (w 0x1f4434787c71382 0x3a44a1427b8c82 0x51c03b42d18a52 0x242c2b082dd0602) (w 0x213c5ae86551026 0x23ec16888da80ef 0x17ac2f3827b00ee 0x51e32087c51372))))) (q (q (q (q (w 0xad615a808306b5 0x24d465c81df0aad 0x236c1598807168e 0x1b8c15a88eb11f6) (w 0x27042f985f105da 0x1f144a289b90f8e 0x77e32087d10d1e 0x2372019c2d10065)) (q (w 0x77c019c03316ba 0x1f144a289b9028e 0x60c03841478c82 0x23fa0efcccd142e) (w 0x213c03b82010ac2 0x1de32087c51372 0x21c0a581ff0ab5 0x2b8446580b5199a))) (q (q (w 0x242c334807102e6 0x213c03b8b5d11da 0x17ac2f3827b02d2 0x1f144dc87c70e3a) (w 0x4407a81470c82 0xf244f282a680ef 0x51e32187c71382 0x158416e82db079d)) (q (w 0x1f44347814711fe 0xa5c2f585e70c86 0x46a0b9c5f10be6 0x23fc46d89450566) (w 0x51c3e387c511d6 0x17ac2f381730c86 0x17cc17686e3052e 0x55c3bd41738be2)))) (q (q (q (w 0x227c5d1827f089e 0x804334851b00be 0x23fc4e0868f0ac2 0x51c3e387d1101e) (w 0x29e20abc2970c86 0xd4c1cc8501029a 0x1f1c4e08ba30266 0x118432187d10d1e)) (q (w 0x51c40788eb029b 0x5cc0ab82970962 0x17c40f785eb0bce 0x1a3c1b841478be6) (w 0x51c3e289b90fa2 0x51e32087c51372 0x1da029c38900a5 0x1de07a8011028e))) (q (q (w 0x3c09f837f044d 0x1aa07ac60d0c16 0x9b42b080f505ba 0x51e106861c80d7) (w 0x26520abc07d0bb6 0xa2c007407780ee 0x3d6306860b01ea 0x13140d581011509)) (q (w 0x18343058237001e 0x1b61b9806c82e7 0x308a0d5c27d00d5 0x806136834b04aa) (w 0x1fa43b28ab9094d 0x8361b982df192a 0xa3c2e58259059d 0x3c1bb8139048e))))))) (q (q (q (q (q (q (w 0xa2c14182dd0602 0x1584136806b01ea 0x3d6194844e80d7 0x1dc463684ab17c6) (w 0x1fa402183d90eca 0x1ac64a851f0362 0x4e60cd820d02ce 0xbec37185570605)) (q (w 0x25145ae8c3105da 0x154c2aa80eb1372 0x1c740918338841b 0x199c14587e7044e) (w 0x35cc11985e7001e 0xc3c12a83230602 0xd3c004837b06f2 0x4e407585610676))) (q (q (w 0x6040c5820b02f6 0x1c2407a400984da 0x59c1a8819b0322 0x8de2a9855501d6) (w 0xc7464683250619 0x58c067823703f2 0xab40bd8c790ed2 0x91e075816706a2)) (q (w 0x4d460382590595 0x33c11b82470c76 0xd4415685610ed2 0x5ec09c80eb02ce) (w 0xff451c42378302 0x19543b48237019e 0x59c1a882ad0336 0x6040bd813901d6)))) (q (q (q (w 0x240de85d90bb6 0x62c105817b0272 0x2603b80110302 0x6445b580e90221) (w 0x1c74075819b0132 0x69a074cc950fce 0xd3c0748a171496 0x6c41ec80db0cc6)) (q (w 0x13ec5d187ed0d1e 0x1d9425580a5094e 0x5ec0fe8c950fd2 0x59c63680f481b7) (w 0x1d9425580a501b6 0x6c43f480ad07b2 0x2464a81fd0a3e 0x4409c80eb162a))) (q (q (w 0x5ec105818b0336 0x12aa004c0770302 0x17644e084a702aa 0x10dc58c879d0bb6) (w 0x1954004815f0bd6 0x5ec105818b0336 0x2612004c0770302 0x1e444e0873f0392)) (q (w 0x126c1248280815b 0xdcc0368b67010a 0x2752036c5610582 0x27fc618884f007a) (w 0x8201ec9b9128a 0x1c0c2558ba3153a 0x154c2aa87610e52 0x1e64052803e810b))))) (q (q (q (q (w 0x27fc618884f1522 0x2144dc8945007a 0xf615585550aa6 0xa3403e8c310035) (w 0x1c344e587e90a02 0x28e42ec85250a46 0x58431a87370e02 0x66c0c882ab007a)) (q (w 0x4b4059401b82ce 0xe1c101860b07f2 0x3641978374807b 0xd1c02f8c6b06ee) (w 0x212403782630936 0xb1c01e817300c2 0x6ac036801b0ac2 0x1dc105818b0302))) (q (q (w 0x6e00885770012 0xfc2e181291469 0x27fc618884f0bce 0x154c4dc87350cce) (w 0x129c51c87610aaa 0x186c333405f89f6 0x1cac3f3840d072e 0x1c7c38e83d70e9a)) (q (w 0x8cc44683350b2a 0x5f2036c5610b8a 0x15542a98c4700b6 0x1c4c380868f0956) (w 0x199c3f487ed0eca 0x15dc03685e7154e 0x8bc036405b840e 0x16c0d3829b072e)))) (q (q (q (w 0x17c331834f06f2 0x15840cd80990322 0x1a6a02dc20101d6 0x198c16d8519039e) (w 0x1cc41cb405f8936 0x2af414d804107ae 0x8fc24f814b034e 0x58c02f834f06f6)) (q (w 0x2d424d81ff10ca 0x62c0c0801100b6 0x6c00480770416 0x131463c816280b7) (w 0x13140b1405f82ce 0xd4402f406d94ea 0x3ac02d8167055a 0x2403b820b0036))) (q (q (w 0x25d42a187248037 0x85c1aa827e80b7 0xaec43283a302c6 0x7641ed87010132) (w 0x288c19385db0332 0x1a3c4c285d915ea 0x1fa43f6879315d2 0x66c02d80eb0cce)) (q (w 0x62c2f580090302 0x1dc00d815f0a9e 0x71422884ac80b7 0x261457a82b105b2) (w 0x1d9457487010d1e 0x199c3f487ed0f26 0x3aa02fc54f0bd6 0xa8409187230702)))))) (q (q (q (q (q (w 0x17c13681c104fa 0x57c2f5805b02ce 0x6040cd80110036 0x2403b820b0316) (w 0x2a34040838c8013 0xa2c56a82270322 0xc8c12580bb0466 0xd3c1bd837904aa)) (q (w 0x9b4187833b1846 0x194064401181d6 0x6e16083730e4a 0x16e04381ff0365) (w 0x31c202fcb0d121d 0xb7c15b805f161a 0xac465c823a80bf 0x1de64a83fc80cb))) (q (q (w 0x17446348209002e 0x26e438289270ba6 0x1f1c4e089e50f8a 0x353a03ec1270c8a) (w 0x26e44368c3116ba 0x17342ed85d9002e 0x27044f287050f8a 0x1f409386450f8e)) (q (w 0x17e02f8655151e 0x17c03ecc71121d 0x17c260800880bf 0xf0c2fc847080bf) (w 0x2161e184708103 0x26e4333808103e1 0x14a429382b90576 0x19044ce89350f8a)))) (q (q (q (w 0x249c2a888f51046 0x195449385d30ba2 0x87a02fc07d00be 0x30c45ae8081852e) (w 0x27044dc886d0d1e 0x19043e387c50fa2 0xadc02f807d0106 0xae415d800680bf)) (q (w 0x24260805e800f 0x1f62c3806a80bf 0x1f144dc858705bd 0xac404640a58c82) (w 0x1cfc56886bb00e6 0xa5c12b82ed08f6 0x24842fe854f018a 0x208c6348b5d00fa))) (q (q (w 0x26e43e387051382 0x19143e2876d1112 0x276c1984073921e 0x1ac490854f136e) (w 0x26e4039820f0156 0x234c32287c70f8a 0x17c411890f014a 0x1584586890a80e7)) (q (w 0x17ac02f82df0036 0x275446e407d80e6 0x236103810d03d6 0x1cec1dd81710769) (w 0x251404688b7038a 0x1f143c8870518d2 0x204c46586430f8e 0x7bc03d86e5192a))))) (q (q (q (q (w 0x179c2b0806b109e 0x2362f985f10bd6 0xa5c2278705002d 0x2f3c3208b5d0f8e) (w 0x17ac046890b1036 0x1f144dc85f30be2 0x17c004807d0c82 0xa24110401780e6)) (q (w 0x5c4ca40738c3a 0x17cc2f88344802f 0x6e2b0801a80fb 0x5c0c585eb02be) (w 0x10c03e408d80be 0x5ec28f818b0336 0x7c36f81ec80fb 0x7142ec814f1942))) (q (q (w 0x64408681a70536 0x101403e8a970d9e 0x17ac0af85f30bce 0x1dc438986eb0316) (w 0x59c63687ed0d1e 0x3254046817b0fd2 0x17ac0af856100d6 0x5ec0c5805f0012)) (q (w 0x1d5c21d401f802e 0x1f61e082f3015e 0x6e40a7828906d9 0x133c0b1408d852a) (w 0x1954046807d0d9e 0x2884169819b0b6a 0x6842a784910d26 0x28740bd851f133e)))) (q (q (q (w 0x1a3c00d815f0bb6 0x1dc4574873d0f66 0x1fa43f387eb0fda 0x17c00482df0cce) (w 0x7c00b818b0666 0x1bf421e84228037 0x31400a807d8786 0xbb42a78c690e7e)) (q (w 0x113a046c2f30eae 0x5434887030882 0xbb4046879d0d26 0x83c618832d052e) (w 0x51a046c54f0156 0x16d404640a58512 0x83c035815f0336 0x2360b3818b00be))) (q (q (w 0x1d945d1804302ad 0x2ae3f587b30fd2 0x2ce0a785db0149 0x147c05540bb852a) (w 0x10140cd818b02f6 0x69c14d80b28157 0x1b3c0c881630092 0x66c20280ab152e)) (q (w 0x1dc4389817b0316 0x1a3c3f587b30fd2 0x39c19b40ab8fda 0x2a444ea817702c2) (w 0x8ea059c19b0322 0x33454580df0b6e 0x1d940b18d030086 0x147c3f487710e0e))))))))) (q (q (q (q (q (q (q (q (w 0x1a64372404382f6 0x328410c81ed008a 0x1240d3829b038a 0x2ac03c80b305f2) (w 0x1c4c375818b080a 0x42428f85770fd2 0x5ec3f38c690086 0x59c02f800900d6)) (q (w 0x5ec00f801b011a 0xa6c0394043802e 0xac41da86e103d2 0x28742ed8c690e02) (w 0x2ec34987130826 0x5ec0af854f0922 0x5ea035c19b15d2 0x101403540738682))) (q (q (w 0x1a3c02181670316 0x1f9c3f587ed0f66 0x7c00d808d0fd2 0x5e004801702f6) (w 0xafc086805b12c1 0x2d1c0d288e511a6 0x9d413c89450d1e 0x19041f987c50fa2)) (q (w 0x15dc2f385b511ea 0x2d200dcb5d0ac2 0x9b402e401f80b6 0x3254004805f0036) (w 0x43415e401b93a6 0x7ba021c03319ca 0x25143478043029a 0x179c32187c50fa2)))) (q (q (q (w 0x23b42f985f11026 0x6c48786431376 0x5c02f80090ac2 0xf0403e83b48037) (w 0xbcc39f87570576 0x248417385fd0a9e 0x270410f404391ea 0x19043e8868f0f8e)) (q (w 0x10c29385f3052e 0x2d74334851f0a4e 0x1f1c3e280830b6a 0x19043e289b90c82) (w 0x5c02f801b18fe 0x834348401b932a 0x87a021c1910132 0x66c02187610e52))) (q (q (w 0x16e2a982fa8087 0x81c14d80110379 0x17ac0af85610086 0x17c45ae8297192a) (w 0x6f2008c18b0be6 0x1584004810d003e 0x17c008805f02be 0x62c64a85eb0bce)) (q (w 0xbfc2aa805a8023 0x1c4c04c81910e02 0xbbc13285c4803f 0xd3c1a280730632) (w 0xafc14d8397029e 0x7c08681bd034e 0x15840bd818b0336 0x1fa43f6868f0ee2))))) (q (q (q (q (w 0x17c42f9815f0022 0x17c00485e70bd6 0x6c0bd818b002e 0x298c0a7816c8023) (w 0x15bc10c4043852a 0x114021817d0536 0x39c1dd86950da6 0x25a40d1854f0aa6)) (q (w 0x644553870105fe 0x1c4c375819b0132 0x199c3f6868f0fd2 0x12d429380808087) (w 0x1242c8807307ae 0x66c2b085a103f2 0x1dc43b2817b0316 0x1a4c003873e808b))) (q (q (w 0x1140af854f143a 0x1f9c0bd819b040e 0x1fb434787e915d2 0x1e17c818b0cce) (w 0x198c2938459132d 0x176c1a780a50676 0xa6c30e8397029e 0x1f9c39e819b034e)) (q (w 0x1fb434787eb0f66 0x2ea022c18b0cce 0x10c022800700f2 0x66c02f8009080a) (w 0x1a3c3f587b302f6 0x3ac00886670fda 0x1e00d818b002e 0x16840fc81450e4d)))) (q (q (q (w 0x1a2c1cc40118ac2 0x13040034017873a 0x2e8c2f240078012 0x6e5df80068013) (w 0x196a021cc5b000d 0xcac289404584da 0x19cc02240499372 0x1c3348049008b)) (q (w 0x19143e280431372 0xa2c15040498036 0x4c4485405b827e 0x166c05e405d91ba) (w 0x19846358493076e 0x19cc03082dd05b6 0x236202fc5610c02 0xc141cb88c506a2))) (q (q (w 0x2b24019811f04ea 0x2514347866713fe 0x190c3e287d11372 0x16d430a857700be) (w 0xce0038049177e 0x1142898c9500b9 0x269c3e289b913fe 0x2efc3e387051592)) (q (w 0xcc3218043000e 0xc142a883f28067 0x12fc262810280bb 0xa84260809d00bf) (w 0x1982035c27d0696 0xb5402f4079969e 0x9f41a582a100f2 0x19cc5df826d0382)))))) (q (q (q (q (q (w 0x35ec54f821480bf 0xf241e2897705e6 0x23cc475880b0bf2 0x17203cc73f0566) (w 0x27fc42780790c66 0x26e44a2868f0cce 0x15dc3e387c50fa2 0x17632186150982)) (q (w 0x2b2402e899311c5 0xcc003805f177e 0x21d46e4405d8086 0x1f1c3e289b90cce) (w 0x704035405f8c86 0x2cf402f406b84da 0x238202fc05d0086 0x17402f88e3152a))) (q (q (w 0x17e18283f280bb 0x1e64dc8945109e 0x19cc32d82670cb9 0x1f630085610b8a) (w 0x792040c00700ba 0xbfc17e857d0af6 0x26e44a280790cce 0x1e403388e080f3)) (q (w 0x185462d8ac9127e 0x1ac02e8bbf0b6a 0xce00380330102 0x169c313405d824e) (w 0x19b40c085e7092a 0x1aea033c51f08ae 0x4a407682530de2 0x75419a80670fc6)))) (q (q (q (w 0x1c7c3f4870d03ce 0x47401d80fb0e72 0x1504380863503a6 0xd4400c81a7008a) (w 0x57c2a78c5b01d6 0xaac2da867300fa 0x1740c88bbf02ce 0x34200cc0070066)) (q (w 0x1d6c6bd80a9067a 0x1cfc1e4847f0d66 0x22bc46485d1021e 0x84a019c8d117a2) (w 0xf0c1cb8d7b04b6 0xbcc15d83a30266 0x17e41e9893505da 0x199c3e8868f0aa2))) (q (q (w 0x1f1417389b913fe 0x27045d1803b8c8e 0x1f144dc884f0f8e 0x33423f405d8c8e) (w 0x1ae46388eb113a 0x15345bf803b11a1 0x1f1c33385e7033e 0x1ac32287c51372)) (q (w 0x1f1c4e089e51746 0x19143e289b9109e 0x50c019406b80fe 0x199c08c85510bf2) (w 0x1d3c4dc87050812 0x190c3e387cd0f8a 0x6c260861500d6 0x1c62d80450092))))) (q (q (q (q (w 0x11400340198032 0x93c1e180208067 0x13ec16d840b094e 0x1ae2808c1a8093) (w 0x1e4451d805d11e1 0x1e648f86410f8e 0x2a5446882ad11e5 0x6c59e893500f2)) (q (w 0x6602180330032 0xac411d81c90ae9 0x1c03e80188037 0x30c04787328067) (w 0x9d40d24079819a 0x23c446783f30cce 0x31a45d180488103 0x2efc33988c70cb6))) (q (q (w 0x49419c40499382 0x24d40998b010426 0x27946408ba31512 0x3144543408d8dde) (w 0x12404682ad06a2 0x316401b82f30dde 0x114427808113b6 0x1c1438e89b90d1e)) (q (w 0x1f1c3e287d11382 0x2efc2da86150c82 0x1c00c803318b6 0x112019c1270033) (w 0x1e6c3b781a700ce 0x5ec38087e916fe 0xab40af854f0ce6 0x1165df816701d6)))) (q (q (q (w 0x11431a870d00d9 0x10c07582ad06a2 0x59c03e815f0a9e 0x1c00c8033177e) (w 0x660498802800f 0x1cf4254804b09b9 0x10e1b683988067 0x25da019c9c10065)) (q (w 0xb82022c1dd0376 0x154c024c021008e 0x27045d187e518d2 0x18cc32287c70e0a) (w 0xac411d80748097 0x1e440258c69126a 0x19143e389c100d6 0x7bc073835c8097))) (q (q (w 0x32d43338bef08c2 0x1f144dc8c31128a 0x2b43e340678c8a 0x22bc61e88c880d7) (w 0x13ec150406d9132 0xabc158823a80eb 0x2e203ec9350efa 0xf642d88b71003a)) (q (w 0x1043a383c907ae 0x2324457806d013e 0x270444188991196 0x1f343a787c713ce) (w 0x114a00ec0070c82 0x226446585e3049a 0x1f1c4f388d711a2 0x28244fb87c51372))))))) (q (q (q (q (q (q (w 0x20600386450f9e 0x35946b780cd0019 0x192006c007115a 0x1cfc0668c690b6e) (w 0x27041e688ad1ade 0x1f1c3e8868f0e0a 0x20401380070c8a 0xd3c0298d9480cb)) (q (w 0xfbc216823d03fe 0x1664422827105ae 0x93443683cb020e 0x22bc00e85e30142) (w 0x1f1446b88991196 0x1f4434787c713ce 0x19143e78a0913ee 0x1c30085610762))) (q (q (w 0x28244fb8038803b 0x1c141d8800d0f9e 0x3632287c71382 0x7201cc36500f1) (w 0x32ba006c065001a 0x2b64043870b1396 0x18040ac81a71092 0x33407581270762)) (q (w 0x59c0b18365081e 0x1c006819b030e 0x23a41e6847a801b 0xa7c03e401d800e) (w 0x1c144e080cd0956 0x72029c6450f8e 0x196040801d804e 0x25140518a8100c5)))) (q (q (q (w 0x2b4432283d70f8a 0x226446588c501ca 0x190a031c00d00ca 0x23a445680e5128e) (w 0x11ea032c0071226 0x228444d83cb0276 0x1c144e0803880f3 0x19143e389e70122)) (q (w 0x11e02389348073 0x2442f1803900f1 0x1f1c3e289e7128a 0x3403280190c8a) (w 0x1ea40c8403980c6 0x61c0b3816302f6 0x36003800d0072 0xe6003802711ad))) (q (q (w 0xd0c1f683a101fd 0x2dc45ff85ef0e82 0xcf41eb845b0eb6 0x1804457806d06c2) (w 0x27c01c83b10ac2 0x1f1c3e689c10e9e 0x226446483c90c82 0x12c42bb861511ae)) (q (w 0x18e003800d0982 0x1c45687631af9 0x230a032c4c1004e 0x1c4568907012a) (w 0x75c0ff810480f3 0xec40ac82dd0936 0x1b7203ec6010ac2 0x1f43c880790242))))) (q (q (q (q (w 0x1941d886470f8e 0x18e00680630982 0x27840e18d7b0429 0xf5c3ae859503b2) (w 0x200c457806d067a 0x19646483c91132 0x7641398b47118d 0xc6c1d682d70936)) (q (w 0x232404f80650b36 0xe42b086010726 0x1f144e0874f128a 0x231432287c70f9a) (w 0x18c006861511ae 0x18c00e4065800e 0xa7403a401d80ca 0x126c3cb84af1996))) (q (q (w 0x27045d083ad04c6 0x1f1c2cd822d0636 0x3341c186451186 0x23a44568763120e) (w 0x1d600383930c02 0x18f4154804715e5 0x27043828caf0382 0x158406686450f8e)) (q (w 0x11c3fd8054808f 0x74032806300ea 0x964102401d801a 0x7409340478456) (w 0xec400581a680c7 0x2e1c9818102ce 0x18c00581db0321 0x61c0b38163019a)))) (q (q (q (w 0x1c006801d0336 0x3603586448017 0x1c2678763120e 0x1c01c800b079a) (w 0xc43e3401d804e 0x18e04389608073 0xb5c1f781ff026a 0x18042b08599108a)) (q (w 0x4d42f7806280cb 0x18e187832107f6 0x45a035c60100ca 0x85c09d86b519e6) (w 0x23241e485e31382 0xc403588c5099e 0x1d1c4a288030212 0x270402888cb13ce))) (q (q (w 0x1f14262800711ae 0x7400586410f8e 0x1940f0884480eb 0x105203cc6010ac2) (w 0x33c4048cd504c2 0x1e44838799130a 0x1e444e087050eda 0x359432387c70f8a)) (q (w 0x16d430a83b11186 0x2a03cc0071056 0x984637407d899e 0x154c2248021038e) (w 0x1c14634873f0956 0x19144eb87c71382 0x23a4155807d0ec6 0x1d400e891300f2)))))) (q (q (q (q (q (w 0x13fc5814079800e 0x6402a408180ca 0x1d400e80810033 0xc4031405580f2) (w 0x27044f286010212 0x7400586470f8e 0x41a00ec07900aa 0x1f144dc805596ba)) (q (w 0x6403a40818c8a 0x2c262801d00f2 0x18a00ec1270033 0x61c0cd828709fe) (w 0x18041d881a7000e 0x71c028802080eb 0xb0c3b28c6d0aa6 0xaac21c81510822))) (q (q (w 0x7403e80750322 0x640b381870336 0x2e00584c5000e 0x2d7400cc5e308bd) (w 0x27044f389b90e8e 0x19041f387c70f8a 0x1c46b88031196 0xe601c8640803b)) (q (w 0x2c46784c10039 0xa5c67283aa80eb 0xb43ad827d0382 0x1b40dd8361067a) (w 0x27041e48803115e 0x26e43e6874f0f8e 0x19043e78a090f8a 0x1c44c88d71192)))) (q (q (q (w 0x1bdc6728016805b 0x81c050821508be 0x97c4018615005a 0x1a3c3e389e70bc2) (w 0x1f144dc89db0fa2 0x25dc00388d70c82 0x19043e68971090a 0x131446788c91902)) (q (w 0x2c467801d00ea 0x544ed82ec803b 0x35bc24889f90786 0x27044b889b90eda) (w 0x24d43e387cd0f8a 0x2494489854f0c96 0x56003882b115a 0xac411d81cb1369))) (q (q (w 0xb62f186a9126a 0x153c1ac80531149 0x178c634802d0c66 0x130400a86410f8e) (w 0x56267801d0016 0xb63e38c690059 0x153c00640538c96 0x1c4838763124a)) (q (w 0x27c2f1802080db 0x15542a989c108fe 0xf24320800d0f8e 0x153c016400d91fe) (w 0x54036800d0c82 0x1032006c00b003a 0xca424483bf07b6 0x5602b82130ebe))))) (q (q (q (q (w 0x1cfc2f180910035 0x1e444e089e718d2 0x7145298a8a8037 0x12e406583c30836) (w 0xabc15883c1007e 0x762a7819b0556 0x178c04885e10425 0xa5c00e87010fba)) (q (w 0x1e743f38b5d13b6 0x66c1f3801b0ede 0x5ec0af854f030e 0x33c5de401b800e) (w 0x6a00ec36b0a12 0x3400581670982 0x141c2f180148037 0x66c06782d91686))) (q (q (w 0xac4157854f030e 0x14cc2554021800e 0x61c0cd86150042 0x2b43ce84850e96) (w 0x52010c0070a9e 0x31c2428985037e 0x1e74283878f0bc6 0x74348895d0e96)) (q (w 0x18542a780ad1702 0x1c0af81870336 0x6c0c0820b0042 0x34005815f02ce) (w 0x154c02880488017 0x178c02986330aaa 0x19143e389c10e0a 0x235c0058a7e801b)))) (q (q (q (w 0xcfc1044015800e 0x1c144e0882b0096 0x1c32187c718d2 0x2c49785db0bb2) (w 0x540068015000e 0x2c2eb818a801b 0x2e003800d030e 0x158424a8599016d)) (q (w 0x32d402f400d8c02 0x10541648212802b 0x6e003884f1056 0xc2a00ec561005d) (w 0x2e7c4954021861e 0x108c1d3402d800e 0xbcc5b78759076a 0xaec5ae83c1050a))) (q (q (w 0x84c1b480348093 0x190c3e289b9006e 0x1dfc427845e8097 0xd2028c5e30a9e) (w 0x1f344b8805106be 0xd632187c51372 0x29c1b4809b13d5 0x37340ae801680a3)) (q (w 0x1f44347805119ca 0x25c44ed85e10bc6 0x190c3e289b90f9a 0x17e2f1812e80a7) (w 0x230a036c00711f1 0x1c4894075800e 0x1f6003890680f3 0x24ba046c0071249)))))))) (q (q (q (q (q (w 0x1c456408f800e 0x24e00381868123 0x24aa04ac00711d1 0x1c0d4409b800e) (w 0x296003882a8147 0x3482055c0071a45 0x1c0fd40ad800e 0x2de0038d3a8167)) (q (w 0x187a05cc0070d5d 0x1c3b140bb800e 0x30e003821c817b 0x33d2062c0070485) (w 0x86c07f4007800e 0x27412c84bf0202 0x70413e82eb0456 0xfd2066c4fb018f))) (q (q (w 0x7dc66740cf8f1a 0x36664a807881a3 0xba206dcb0d00f1 0xbac00740df8382) (w 0x904135405b80b6 0xe09e800281cf 0x9f413580df05e1 0x30c404040df8382)) (q (w 0xb4c00540818142 0x202c30a805281d3 0x1a92003c00711e2 0x1cfc08a80450152) (w 0x22740c681750e8a 0x19a42308217044a 0x1c02580a1098a 0x28242f082f90962)))) (q (q (q (w 0x279c2f18a3b0f9e 0x26e44ed87c70f22 0x190c3e689710f8a 0x33a022c0e90a9e) (w 0x11401a866906ae 0x1a3c51d89db0efe 0x1f443c889711372 0x190c3e387cd0f8a)) (q (w 0xe5a022c4b10a9e 0x19a4333878d09a6 0x141c4dc868f0bc6 0x32ac3e287d11b9a) (w 0x23c4025c3570c86 0x11602280539036 0x31c03e84fb0d0d 0x1e9400440a98982))) (q (q (w 0x270454480a9006e 0x276c3e8868f0f8e 0x199c05b8a93137a 0x23432187c51372) (w 0x190c3e289b90172 0x24d2004c045011a 0x1b404a854f0566 0x29a022c009011a)) (q (w 0x37344b889b91962 0x178c03487cd0f8a 0x202c46c80070c86 0x28ec025400791e2) (w 0x1c32187c70f22 0x122003c009008a 0x1b444ed8a93010a 0x25c424882bb16ba))))) (q (q (q (q (w 0x1182004c2e70a9e 0x29a022c3570f1a 0xd40228b5d1b9a 0x23b40508054806b) (w 0x28ec2f189db006a 0x279c4b889b90d1e 0x1f343e287d10f22 0x14c00386430f8e)) (q (w 0x1db40048934806b 0x190c3e687c51372 0x23403680790a9e 0x1e0038035014a) (w 0x15842e2888d05ad 0x2606b82a30c02 0x9c24a80070b32 0x360068026806b))) (q (q (w 0xfaa01ac007006a 0x1160058087039a 0x42024c0b50015 0x12a008c00b062e) (w 0x19143e389c113ca 0xd601a8aa90097 0x165200ac2b30029 0x15141504053835e)) (q (w 0x97407e829d0312 0xeb4412831b1996 0x18042b081c114a2 0x166c00e40558b36) (w 0x154017401d8c02 0xd41d8859b0716 0xbe00386010ac2 0x7fc43880d31aa1)))) (q (q (w 0x1a6005826f10ca 0x1c2b083210d19 0x1c30081c10016 0x21401a8062810b) (w 0x2fd402980070c02 0x18042b085c30b8a 0x214003802f006a 0x14e1598066805f)) (q (w 0x112c2a584c502f1 0x70413e82a10456 0x2a031c4fb0146 0x178c040406783be) (w 0x279402588f511da 0x1f144dc89c100c6 0x190c3e389e7175e 0x17c02f006a)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,59485042142223985770703438355024248855),(1,3858478138927955857346986089451925311886426133),(3,15436562553),(4,72846451646458172368437417),(5,180),(6,1085494517279555709),(7,13825851550),(8,1058472919515455657),(9,990907380299677786),(10,115463853258984225333796919),(11,11807285363036572155936),(12,115457027923129158158483460),(13,115456991070180557298434076),(14,8892389116448391889065),(15,127246305522956249309233198),(16,1058472918575726682),(17,22971509232241996432949276),(19,1917053),(20,1040456320774742169),(21,162738928459817),(22,210022425395313),(23,1058448175403049050),(24,1878069770197336068),(25,126040921081871612265316382),(26,110513401864313),(27,1752110268680986670),(28,563016479981895684),(29,4464593992783241658372),(30,71032915266500453622800504),(31,36270652577777240387076114),(33,6490678105270007939173172048527364),(34,950360687787573338),(35,71032583247635570348015706),(36,129208120131767),(38,13423018121),(39,6789158511833712345236),(40,7748766930381744234405621842296836),(41,4464621022077587480580),(42,72846451641945775439945818),(43,1842014031989407748),(44,126039298403474342845071451),(45,8670960622022782468186),(46,544994384891305988),(47,216062423695364),(48,129208119943343),(50,8892389116447519334490),(51,71032915262001801730646185),(52,69823399128565714412560537),(53,8892389116448391749722),(54,12483264570),(55,1071985919098577051),(56,581901641826318762526434058398),(57,1540348730506412063),(58,11275305000),(59,945823670145924836189299507204),(60,14362312790),(61,222656339492894),(62,13422788680),(63,1040449723704877209),(65,5),(67,14161297498),(68,27918032983),(69,12175414081487779749954),(70,15436054630),(71,16107143280),(72,10201563160),(73,1015928),(74,12214829110),(75,1035930181091393630),(76,102266796179507),(77,15704490090),(78,126457461932231),(79,186925365960777),(80,25502392349),(82,1015813),(85,1966314),(86,16108044412),(88,999920077985366106),(89,1966200),(93,16107880534),(94,13422788677),(95,63475763668198435427893396),(97,102262635348060),(98,16107143271),(99,596758131813948836000730374234),(100,8670987631525918818474),(101,886396200846194710691126198302),(102,596758131813926309755114725466),(104,72846340961464289745772680),(105,873797844385079445),(106,56221839838157630692679816),(108,210021083218011),(109,117656066662491),(110,66528037527631),(111,1058464122482819162),(113,15975290243231277899801),(115,1058467421017694298),(116,53),(117,12483231802),(119,68725651243040),(120,873787398823288983),(121,68725650989081),(127,968380584794800279),(131,309521583037329069856906248196),(133,968374537346736281),(137,1035930181091786872),(141,69292297555247159323613466610702368814),(143,33854018603831621241389086),(147,1917048),(155,7010591510957722460310),(159,102815008776282),(160,1085496715363180634),(164,856739739850376759401481920540),(165,131957033337000),(167,21475229725),(169,999914579554418778),(173,927844889882189994),(175,15436021862),(177,10201530392),(181,14362935448),(189,14362280022),(192,13422755912),(194,574474002033274293251248373930),(200,12214796342),(202,563010432668459068),(203,881441418189969156637819371524),(207,8892402627248079167657),(211,11275272232),(214,101717040758936),(215,100067035119783),(218,69823066997088299727077529),(224,14430134362),(254,6107619350),(261,13422755909),(263,210014103625815),(264,1333099027826548774),(265,1747438439814627332),(266,1769956437951479812),(267,1783467236833591300),(273,1860088912900194402),(277,999920077649821786),(280,8892402627246200119465),(282,8560113508450185797768),(284,1071983719337189542),(290,777493448171720622391846985783),(294,5838725145),(296,1805985234970443780),(298,129206375243866),(299,220457316237342),(300,129206240960602),(308,1071985919098740826),(309,14832468058),(311,968378385771700377),(318,14967038042),(322,224855362748446),(328,121509659238490),(331,213860246470686),(332,115464222986466793516924952),(334,873787398823305306),(336,999920077649428570),(338,563003835598471218),(354,68725584355387),(356,213880648065054),(358,1058457524406288474),(369,6912598057),(370,117571836378654073933676548),(371,27716444195),(373,1058466872805679194),(377,215509513912350),(378,66526560624665),(386,1720545485649231919),(387,1558296054712623175),(388,1058472921193373786),(391,129208120107098),(393,71032730821585962008010842),(394,71032767570948473843105882),(399,6912663599),(400,130857655885914),(401,1058470171004715098),(414,831994842449396930543895257113),(418,4169315466720074498052),(420,67103316034428399917424792),(422,441400596936146966),(429,14093857469997255303172),(433,63477127469418546300327370886767427588),(453,12819316918),(456,846779546430947482),(457,1085496718316462281),(467,15680173856103229587523),(472,1085496718316200105),(480,255041944849009797557095907332),(482,66526561017929),(499,6912925775),(500,213861655527428),(505,14093816933753324683294),(506,3505286745255513014302),(534,6490564214786467435133729746657284),(551,213312839319556),(554,1058449279075770522),(560,1720424541450518558),(563,7220780478119978636980990737874948),(575,8120770580),(581,7527113854721564467354),(584,1612345298024849487),(587,131956831395942),(589,14430134434),(601,6936818044912614621354),(606,970644126849359521332597170201),(624,7932973754488771240105),(700,13020602547),(721,50029725425672),(728,391850552654454792),(835,8120926281),(839,3547457),(854,119988027662287466500734994),(867,3186971),(872,991309),(886,3481897),(895,28454961202),(896,28253634610),(909,117658147291287),(910,3416379),(922,3383643),(926,3416411),(935,3481929),(938,3187019),(946,3449173),(952,3449175),(968,3416421),(975,71032730672951778725888163),(992,68727597654089),(1027,1396163717200535577),(1052,208915598368797),(1055,16108044413),(1060,130857655820451),(1063,25636331551),(1074,968374537346662553),(1078,27716673615),(1186,3383607),(1191,1261025489796145174),(1202,463922444840394825),(1208,3481959),(1225,8121049138),(1244,3383679),(1246,8121098343),(1248,3416405),(1259,8120926276),(1261,25636429871),(1267,3416445),(1269,68727597662268),(1270,8523395679382683541654),(1272,208915598639163),(1278,855787295844245658),(1279,3129423),(1284,3514649),(1291,1040432131384615062),(1309,23892639749),(1313,2941285),(1319,112162871140533),(1348,2621485),(1361,1085495067505197167),(1386,270248416926629930),(1396,3449191),(1398,210560168017942),(1405,68725785722939),(1414,8120918103),(1434,856739739850376759401481732117),(1441,53882244374564),(1446,122608365813934),(1454,25636298783),(1465,1396176911071592495),(1466,1004406083547447455),(1468,441400595929514009),(1472,56631023444018),(1482,7932955736791659724953),(1489,22817759309),(1490,25636462639),(1495,1711499812279394396),(1498,1333126515751460900),(1528,130857656139819),(1537,12101392913613734617113),(1552,1333126515751460872),(1557,27716837426),(1560,25636511791),(1580,210013633863759),(1587,441400596197990425),(1610,25636331607),(1611,27716706391),(1612,50583642497092),(1617,56826302738952798155849876),(1623,186925366075412),(1626,1720545485649231903),(1627,22817513501),(1632,208915598630972),(1637,8523364145386782736542),(1638,1040435979809628329),(1644,22817767491),(1659,991261),(1683,13893099706),(1688,56631157776457),(1725,8120729629),(1751,1058450378587398298),(1760,1261060124546637832),(1766,25301065757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2462924 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x47a025c7c111d5 0x19a41cb846b04ea 0x27c442786570cce 0x18542da80070aee) (w 0x1f4434787c51372 0x190c3e389e70096 0x2eba01ac02f006a 0x190c3e389e709fe)) (q (w 0xbe0138035005e 0xea01ac9e71071 0x19401dc09b0da2 0x1f144dc8b5d014a) (w 0x12e26080790c8a 0x2541598c2b0029 0x1f144dc89450096 0x1b400385770c8a))) (q (q (w 0x1e2025c02f0c2a 0x12c031cb0d0982 0x3084230404b805e 0x332a032c0411b82) (w 0x285c06882350306 0x166c18b8231199a 0x244026806500ea 0x179c03e84b1098a)) (q (w 0xc6417b40818016 0x6dc020834f0122 0xa4c5da8c21072e 0x16d403383f300ea) (w 0x199c03e80070aee 0x2c017807916ba 0x2d7423f80c10076 0x1854052808100f2)))) (q (q (q (w 0x1f3c50487cd0dda 0x19a433387d10d1e 0x1f432187c51372 0x1c017806d0096) (w 0xacc4c980148077 0x18542bb803b012a 0x190c3e289451372 0xee003802f00da)) (q (w 0xe5c03a82110035 0x25413c8275033e 0x26c00a83f30ac2 0xf14427805d1af6) (w 0x199c2f380bd0076 0x1bb44dc89450d1e 0x190c3e687c50fa2 0x1c2bb804b00fa))) (q (q (w 0x1854017806d014a 0x53c0b78344802b 0x19a414d89ff073a 0x294003801100ea) (w 0xb461887d10d1e 0x23c32187c51372 0x25200dc02f002a 0x1b4052801b00a6)) (q (w 0x6e0178015011e 0x6e00d802f00c5 0x8e402680d501fd 0xc5c0fc8a1700fe) (w 0x5bc1b1403b8016 0xec03a829b073a 0x19a41ad85e700f2 0x1b405280bd0cce))))) (q (q (q (q (w 0x1f4434787c51372 0x23c00d807d0c86 0xee003802f002a 0x179c03d86e50235) (w 0xacc3338cb513fe 0x2514618803b012a 0x190c3e387c51372 0x23c00d806d000e)) (q (w 0x2003c02f002a 0x27b4034400192e2 0x2d340ff849b01f2 0x2e5408588651a4e) (w 0xe200ac00b057e 0x293a00dc9d7004a 0x92422a85690646 0x2c2017c00b0282))) (q (q (w 0x954245403984fa 0x4e043801300b6 0x6a01dc5e300a1 0x12e084801b89fe) (w 0x4a028c0e70721 0x2c1608141005e 0x1c27d80270027 0x5040288012805f)) (q (w 0xbc4f58027069e 0x42400d800b000e 0x17442e980768037 0x1c27d80130136) (w 0x1e43438d7b014a 0x131406c402f898a 0x1f405e89b9005e 0x6c32187c5099e)))) (q (q (q (w 0xbe18c800a8037 0x2a028c3170015 0x7440054053839a 0x18e1b7800a80bb) (w 0x2a033c2c10015 0x27f40054069857e 0x1de07486ac80db 0x8a03dca4f0015)) (q (w 0xe44005402381d2 0x206137800a80ff 0x2a042c5790015 0x328c00540a381a6) (w 0x2a60748466814f 0x10a005c0290015 0x15a418a402981d2 0x8601080aa8087))) (q (q (w 0x90403180430191 0x10e03380ab01be 0x41a00cc0191241 0x2d7400c85df1862) (w 0x279c4dc886d0142 0x20c32087c70f8a 0x66262801b0176 0x1b4c4dc868f0531)) (q (w 0x17c3e287d1020e 0x243c3208dcd0bc6 0x5a426281091046 0x1c00d80190042) (w 0x23200cc04b0bae 0x131406d404b818a 0x28c05f40ab8032 0x212403780f1010e)))))) (q (q (q (q (q (w 0x158403380210642 0x26f4333808d0bce 0x26e40478007005a 0x6c00c86430f8a) (w 0x10c00340198156 0x2cd41d280028037 0x15c12887590d96 0x270439e8caf088e)) (q (w 0x1f1c1b48367004a 0xccc32089eb13ae 0x1fa001c4ff000e 0x4c13580630482) (w 0xc00380138282 0xb600d80258b6a 0x26e43e689710075 0x28ec3e8868f0f8a))) (q (q (w 0x26e45ae87c70f22 0xb405d86410f8a 0xc0128497004a 0x9a016c0270b6a) (w 0xc00d4025804a 0x6e01380250b6a 0x20fc00c801102d5 0x14c0f9879e8023)) (q (w 0x16a01dc56100ce 0x9ac023404389f6 0xd3c2598b750482 0x84030804313d6) (w 0x9400d801100ce 0x1c016803b010e 0x4601385b50006 0xd3c043804313d5)))) (q (q (q (w 0x4fc1c4806d1b5e 0x1c016802100c2 0x95403d84548037 0x13ec0218313010e) (w 0x54c0b282cc8087 0x9040438047014e 0xd3c2598b7508aa 0xc3c09f804313d6)) (q (w 0x1c033802100c2 0x6c0d6802d0ac2 0xc0088019004a 0x1792001c0270b6a) (w 0x276c01b87a51512 0x18542da87d10d1e 0x4c5d187c51372 0x191c3e389c1000e))) (q (q (w 0x65c18240118006 0x81c1d883f3012a 0x25143e38791014a 0x1f434389b9109e) (w 0x1e41c980bd1af6 0x191c3e28615192e 0x4c008808d0b6a 0x85200dc003000e)) (q (w 0xf5c3ae85950056 0x6c03a8c03067a 0xe4c03e80bd1af6 0x23403c85610c02) (w 0x4c5d18011192e 0x1f1405280070c2a 0x1d3c37687c71382 0x6404886470f9a))))) (q (q (q (q (w 0xa4403f40118006 0x9ac03182410b86 0x21c2f3851b008e 0x1c01d86670cd2) (w 0x56c0c2401b8ac2 0x52c03182410612 0x158403384c101be 0x63c65b839e8043)) (q (w 0x21b45ae8297089e 0x1d414d802100f2 0x1a3c4e080a50036 0x12c0478c310fa2) (w 0x1f1c3e289b90022 0xc00c80910c8e 0xbd4227401b800e 0x6c42780dd052e))) (q (q (w 0x294008808f1862 0x24432387c51372 0xa2008c0030032 0x2940c68175129e) (w 0x84c0c780168037 0x174c00d82970dea 0xccc10389ff0cd2 0x1f3c50480a5000e)) (q (w 0x2e942e887d10d1e 0x1f144dc80110136 0xc00c80910c8e 0x194260807c800f) (w 0x2d74333866900f2 0x26e43e686ed109e 0x191c3e78a090f8a 0x1c03a80190122)))) (q (q (q (w 0xb2404d40078006 0x191c3e289b90022 0x1e30a80070006 0x174c0038cf70425) (w 0x4404d85d1014a 0xc00880ad0006 0x602003c0930007 0x49a008c0031702)) (q (w 0x1c7412240178006 0x19a457d87e709f6 0x1c0c880eb06ae 0x290c06540198006) (w 0x6e041854f0152 0x153c37f80010699 0x6c01a879c8003 0x14a400082b90196))) (q (q (w 0xf842f083e71a62 0x81c17c84cf0302 0x600180070212 0x199c02f827705e5) (w 0x1c7c3f480a1066a 0x1c043eb85290a4e 0x404c8223012e 0x57c2a784c502f6)) (q (w 0x1c04180eb06ae 0x336401f40018006 0x17ec2fe85250eca 0xae40618afb0fba) (w 0xa9427f8cc10576 0xc07583570a9e 0x33457d401b800e 0x6c07580170982))))))) (q (q (q (q (q (q (w 0x86001800702be 0xe3a012c4c1018d 0xfd40fa84e102d2 0x17ec2fe82290642) (w 0x30c02e82a30bce 0x8401284fb04d6 0x5c25884c1009a 0x144000815f0036)) (q (w 0xae417240218006 0x1c0410984b50576 0x178c2f085090ee2 0x153c3348afb0fd2) (w 0xc041817b02be 0x4dc14e4025800e 0xc42013c05102fe 0x1c6c013800f03ea))) (q (q (w 0xbac11582a104b2 0x3e028804500d2 0x9ac06182a31545 0x12542d3800f09f6) (w 0x9428d816b0006 0x6c07580170042 0x3e001815f0002 0xe4150809d0691)) (q (w 0xfd2010c1c104fa 0x9e07785fb031a 0xc7c01084fb0186 0x9f40e080190982) (w 0x58c00d83570962 0x3c0c880eb02be 0x6600180070002 0x64400c8c6702f5)))) (q (q (q (w 0x153c0008163001e 0x600180eb02be 0x94294852705e5 0xb8c2f18509042a) (w 0x20c0af85e102f6 0xe9a007c003000e 0xf0401f84230786 0x1c0417387590576)) (q (w 0x1f743ef87d7050a 0x2bec4f885fb0a52 0x5c2da800f0186 0x153c2f082e301d6) (w 0x20c001817b02be 0x5ec162800f800e 0x40d380eb098a 0x2bea00cc003000e))) (q (q (w 0x31c27d80c3004e 0x58c17183570982 0x40d380190962 0x1c0af80eb002e) (w 0x1a3c216401b8006 0x2bec3f085fb0a4a 0x6c27f8cc10186 0x178c07583570bc2)) (q (w 0x58c0af8001034e 0xc00380830032 0x6e00180010226 0x6c000800f034d) (w 0x1244179400f8006 0x141457480e3042a 0x2bec3f487ed0bc2 0x5ec007851f192a))))) (q (q (q (q (w 0xb8c00c81630036 0x3ac00081a70bc6 0x1c041815f0a9e 0x4c09340018006) (w 0x8a007c0010006 0x1d940ce87dd0142 0x129c5a185e30bc2 0x153c0c0820b0022)) (q (w 0x46001800709fe 0x4200cc0f3000d 0x3c0af82070982 0xc1c2bf40118006) (w 0x1fa43f38ae90e7a 0x22a00dcc590bf6 0x5240578077000a 0x1f9c380873d09ba))) (q (q (w 0x1d5401b85250fd2 0x84c10b82f30d8e 0xb8c2f18019042a 0x153c27f801b0bc2) (w 0x2bb2002c083000e 0x84c179803701c2 0x140f18019042a 0xb8c27f85e10036)) (q (w 0x3c00881a70bc6 0x57c2a784c502c6 0x1c04180010666 0x133c0c040058006) (w 0x147c0af84ff12ca 0xc002817b001e 0xcc0444011800e 0x58c12682570d96)))) (q (q (q (w 0x57c2fd85fd0022 0x147c27f80010666 0x1c002817b001e 0x133c03940118006) (w 0x1b2c26e80af0256 0x9443b887010e7a 0xda43f487e70bc2 0x440ca820f06ce)) (q (w 0x60400083330a9e 0x147c27f815f12ca 0xc002817b001e 0x1712000c0070106) (w 0x18042b08595035e 0x27c19e40058002 0xfa44e0874f0eb6 0x201c5bc87110e2a))) (q (q (w 0x16c430a80eb0132 0x20c00381910082 0xc84051400f8006 0x64c027831103fe) (w 0x9a40da807101ee 0x1a430083b10026 0x49c000800b005e 0x2e00184c5099e)) (q (w 0x27fa008c01d0001 0x1c7c38e801f0fce 0x64456a83350526 0xc07583570132) (w 0x440d38bf1000e 0x5c2b086010026 0x13140bd84cf0016 0x2005c0030002)))))) (q (q (q (q (w 0xc0e081270092 0x4c1c58054802f 0xc00b81270002 0xfdc042863c8033) (w 0x40e08561000a 0xc00b8019024e 0x140358000800b 0x2200bc003024e)) (q (w 0x1664093800d0026 0xc00384950002 0x4400781a68013 0xc0c0817b0026) (w 0x5c004820b024e 0xc0058163000a 0x2664c817a800b 0xbc040803d0029))) (q (q (w 0x1d3c25e400b8006 0x129c2d1876700be 0x13fc30a81630082 0x1c04185e1000a) (w 0x2c004400f8006 0x340c0820b001e 0x409383b1034e 0x1c001800509fe)) (q (w 0x19a402c87e68013 0x5245b9400b800e 0x84c36385c3083e 0x199c4f880a1023e) (w 0x26e44a287350fba 0x149425387610eca 0xe4c005820b0a46 0x178c2f085610c02)))) (q (q (w 0x15dc30a81270b9e 0x240c8800509fe 0x1c00180830002 0x1f9c07280308003) (w 0x40bd8c9503fa 0x20c0048191000a 0x2ca000c003000e 0x10006)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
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
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  intro h28 h31 h32 h41 h42 h44 h48 h50 h52 h54 h58 h59 h61 h63 h64 h108 h112 h114 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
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
  have u106 := (R u42 Z2117 42)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462924 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3906,(R u1 Z15 1),(R u1 Z15 1)⟩,Z942,Z1797,Z2833⟩,⟨⟨(R u71 Z303 71),Z3998,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1146 71),Z2011,Z3321⟩,⟨⟨Z519,Z4108,Z519,Z519⟩,(R (R (R Z1347 u28 28) u31 31) u59 59),(R u42 Z2336 42),Z3560⟩,⟨(R u71 Z727 71),(R Z1530 u96 96),(R (R Z2616 u52 52) u59 59),Z3749⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3930,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z988,(R Z1875 u5 5),Z2891⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4022,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1196,(R u121 Z2109 121),Z3376⟩,⟨⟨Z574,Z4154,Z574,Z574⟩,Z1411,Z2395,Z3595⟩,⟨(R u1 Z806 1),Z1640,Z2683,Z3789⟩⟩,⟨⟨⟨Z161,Z3950,Z161,Z161⟩,Z1039,(R u6 Z1920 6),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z421,Z4045,Z421,Z421⟩,(R u121 Z1249 121),(R u112 (R u108 Z2254 108) 112),Z3434⟩,⟨Z625,Z1460,(R u112 (R u108 Z2472 108) 112),Z3642⟩,⟨Z856,(R u42 Z1698 42),Z2745,Z3841⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3976,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u54 (R u6 Z1077 6) 54),(R u7 Z1971 7),(R (R Z3208 u118 118) u125 125)⟩,⟨⟨Z480,Z4071,Z480,Z480⟩,(R (R Z1293 u28 28) u58 58),(R (R Z2302 u41 41) u61 61),Z3500⟩,⟨(R u70 Z673 70),(R u32 Z1492 32),(R u121 Z2525 121),Z3707⟩,⟨Z905,Z1754,(R u54 (R u50 Z2770 50) 54),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3910,(R u65 Z21 65),(R u65 Z21 65)⟩,Z952,Z1806,Z2839⟩,⟨⟨(R u71 Z311 71),Z4006,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1153 71),(R Z2035 u48 48),Z3333⟩,⟨⟨Z527,Z4123,Z527,Z527⟩,Z1356,(R u42 Z2348 42),Z3568⟩,⟨Z735,Z1572,Z2627,Z3756⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3934,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z998,Z1884,(R Z2907 u118 118)⟩,⟨⟨(R u1 Z376 1),Z4028,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1216,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3384⟩,⟨⟨Z599,Z4159,Z599,Z599⟩,Z1421,(R u63 Z2401 63),Z3614⟩,⟨(R u65 Z821 65),(R u65 Z1670 65),Z2693,Z3817⟩⟩,⟨⟨⟨Z187,Z3956,Z187,Z187⟩,Z1048,(R u54 (R u6 Z1925 6) 54),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z433,Z4051,Z433,Z433⟩,(R u121 Z1257 121),(R u108 Z2258 108),Z3443⟩,⟨(R u6 Z635 6),(R Z1478 u125 125),(R u112 (R u108 Z2479 108) 112),Z3652⟩,⟨Z866,(R u50 (R u42 Z1707 42) 50),(R (R Z2751 u118 118) u125 125),Z3860⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3982,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1095 70),(R u7 Z1977 7),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z493,Z4075,Z493,Z493⟩,Z1307,Z2311,Z3509⟩,⟨Z686,(R u32 Z1497 32),(R u121 Z2532 121),Z3713⟩,⟨Z919,Z1768,(R u63 Z2808 63),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3916,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z973 u28 28) u52 52),(R (R Z1824 u44 44) u52 52),(R Z2857 u127 127)⟩,⟨⟨Z315,Z4010,Z315,Z315⟩,Z1163,Z2049,Z3341⟩,⟨⟨Z538,Z4129,Z538,Z538⟩,(R Z1372 u123 123),(R u112 Z2359 112),Z3574⟩,⟨(R Z761 u48 48),(R (R Z1585 u96 96) u127 127),(R Z2644 u123 123),Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3941,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1003,Z1892,(R Z2911 u118 118)⟩,⟨⟨(R u65 Z396 65),Z4033,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1226 57),Z2170,Z3390⟩,⟨⟨Z609,Z4165,Z609,Z609⟩,(R Z1427 u96 96),(R u112 Z2412 112),Z3618⟩,⟨(R u65 Z832 65),(R u65 Z1681 65),(R Z2697 u114 114),Z3828⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3967,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1060 6),(R u70 Z1944 70),(R u108 Z3098 108)⟩,⟨⟨Z442,Z4058,Z442,Z442⟩,Z1263,(R u112 (R u108 Z2268 108) 112),Z3469⟩,⟨(R u6 Z648 6),(R u32 Z1482 32),(R u57 (R u50 Z2493 50) 57),Z3658⟩,⟨Z882,(R (R Z1743 u106 106) u114 114),(R u54 (R u50 Z2759 50) 54),Z3864⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3986,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1110,(R u71 Z1993 71),(R u112 Z3302 112)⟩,⟨⟨Z501,Z4084,Z501,Z501⟩,(R Z1318 u122 122),(R Z2323 u125 125),Z3522⟩,⟨(R u7 Z697 7),Z1513,(R u50 Z2551 50),Z3719⟩,⟨Z926,Z1778,(R u63 Z2814 63),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3922,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z977 u28 28) u52 52),Z1837,(R u54 Z2863 54)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4016,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u32 Z1178 32),(R u121 Z2102 121),Z3357⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4136,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1404,(R u112 Z2371 112),Z3579⟩,⟨(R u1 Z795 1),(R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64),Z2679,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3945,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1027 u5 5),Z1905,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z409 65),Z4039,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1234 57),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3425⟩,⟨Z616,(R (R Z1452 u31 31) u61 61),Z2421,Z3623⟩,⟨Z847,Z1687,(R u54 Z2704 54),Z3835⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3971,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1071 6),(R u7 Z1962 7),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z473 u106 106),Z4063,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1277,Z2280,Z3475⟩,⟨Z656,Z1487,(R u57 Z2502 57),Z3670⟩,⟨Z898,Z1748,(R u54 (R u50 Z2765 50) 54),Z3874⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3992,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1129 7),(R u71 Z2002 71),Z3317⟩,⟨⟨Z510,Z4088,Z510,Z510⟩,Z1322,(R Z2328 u125 125),Z3550⟩,⟨(R u71 Z714 71),Z1525,Z2606,Z3733⟩,⟨Z933,Z1789,(R u63 Z2821 63),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3907,(R u1 Z16 1),(R u1 Z16 1)⟩,Z945,Z1798,Z2835⟩,⟨⟨(R u71 Z308 71),Z4003,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1148 71),Z2017,Z3325⟩,⟨⟨Z521,Z4109,Z521,Z521⟩,(R (R Z1348 u31 31) u59 59),Z2337,Z3563⟩,⟨(R u71 Z729 71),(R Z1531 u96 96),(R (R Z2618 u52 52) u59 59),Z3750⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3931,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z990,(R Z1876 u5 5),Z2892⟩,⟨⟨Z368,Z4023,Z368,Z368⟩,Z1202,(R Z2112 u106 106),Z3378⟩,⟨⟨Z580,Z4155,Z580,Z580⟩,Z1415,(R u63 Z2396 63),Z3596⟩,⟨(R u1 Z808 1),(R u1 Z1644 1),Z2690,Z3791⟩⟩,⟨⟨⟨Z162,Z3951,Z162,Z162⟩,Z1041,(R u54 (R u6 Z1921 6) 54),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z424,Z4046,Z424,Z424⟩,(R u121 Z1251 121),(R u112 (R u108 Z2255 108) 112),Z3437⟩,⟨(R Z627 u69 69),Z1468,(R u112 (R u108 Z2473 108) 112),Z3644⟩,⟨(R u50 Z858 50),(R u50 (R u42 Z1701 42) 50),(R (R Z2747 u118 118) u125 125),Z3854⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3979,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1086 70),(R u7 Z1973 7),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨Z481,Z4072,Z481,Z481⟩,(R (R Z1295 u28 28) u58 58),Z2306,Z3501⟩,⟨(R u70 Z676 70),(R u32 Z1493 32),(R u121 Z2528 121),Z3708⟩,⟨Z907,Z1758,(R u54 (R u50 Z2771 50) 54),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3911,(R u65 Z22 65),(R u65 Z22 65)⟩,Z954,Z1812,Z2844⟩,⟨⟨(R u71 Z312 71),Z4007,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1155 71),Z2043,Z3335⟩,⟨⟨Z528,Z4126,Z528,Z528⟩,Z1365,(R Z2353 u48 48),Z3569⟩,⟨Z739,(R (R Z1582 u96 96) u127 127),(R Z2641 u123 123),Z3757⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3935,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1000,Z1886,(R Z2908 u118 118)⟩,⟨⟨(R u1 Z379 1),Z4029,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1220 57),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3385⟩,⟨⟨(R Z601 u5 5),Z4160,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1422 u96 96),(R Z2404 u48 48),Z3615⟩,⟨(R u65 Z824 65),(R u65 Z1673 65),(R Z2694 u114 114),Z3823⟩⟩,⟨⟨⟨Z188,Z3959,Z188,Z188⟩,(R Z1051 u69 69),(R u70 Z1935 70),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u42 Z434 42),Z4053,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u121 Z1258 121),(R u108 Z2259 108),Z3446⟩,⟨(R u6 Z638 6),(R Z1479 u125 125),(R u112 Z2485 112),Z3653⟩,⟨Z872,(R u50 (R u42 Z1710 42) 50),(R Z2752 u125 125),Z3861⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3983,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1097 70),(R u7 Z1978 7),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z495,Z4078,Z495,Z495⟩,Z1312,Z2315,Z3510⟩,⟨(R u7 Z688 7),Z1500,(R Z2537 u114 114),Z3715⟩,⟨Z921,Z1769,(R u63 Z2811 63),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3919,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z974 u52 52),(R (R Z1825 u44 44) u52 52),(R Z2858 u127 127)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4011,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1168 32),(R u112 Z2051 112),Z3351⟩,⟨⟨(R Z548 u28 28),Z4130,(R Z548 u28 28),(R Z548 u28 28)⟩,(R Z1373 u123 123),Z2363,Z3575⟩,⟨(R u112 Z772 112),(R u32 Z1601 32),(R Z2645 u123 123),Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3942,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1004,Z1895,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z399 65),Z4034,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1229 57),Z2188,Z3412⟩,⟨Z610,Z1428,(R u112 Z2413 112),Z3619⟩,⟨(R u65 Z834 65),(R u65 Z1682 65),(R Z2699 u114 114),Z3829⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3968,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1063 6),(R u70 Z1949 70),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z450,Z4059,Z450,Z450⟩,Z1269,(R u108 Z2269 108),Z3470⟩,⟨(R u6 Z650 6),(R u32 Z1483 32),(R u57 (R u50 Z2496 50) 57),Z3660⟩,⟨(R Z894 u114 114),(R (R Z1744 u106 106) u114 114),(R u54 (R u50 Z2760 50) 54),Z3866⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3987,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u7 Z1116 7),(R u71 Z1994 71),(R u112 Z3304 112)⟩,⟨⟨Z503,Z4085,Z503,Z503⟩,(R Z1319 u122 122),(R Z2325 u125 125),Z3524⟩,⟨(R u7 Z701 7),Z1514,(R u54 (R u50 Z2560 50) 54),Z3721⟩,⟨Z928,Z1780,(R u63 Z2815 63),Z3898⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3927,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z981,(R u108 Z1839 108),Z2869⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4017,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 Z1181 32),(R u121 Z2104 121),Z3372⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4137,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1405,Z2382,Z3589⟩,⟨(R u1 Z798 1),(R (R u32 (R Z1611 u31 31) 32) u64 64),Z2680,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3946,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1032,(R u6 Z1914 6),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z411 65),Z4042,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1235 57),Z2209,Z3427⟩,⟨Z618,(R (R Z1454 u31 31) u61 61),(R Z2434 u127 127),Z3625⟩,⟨(R u50 Z849 50),Z1693,(R u54 Z2706 54),Z3837⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3972,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u54 (R u6 Z1073 6) 54),(R u7 Z1965 7),(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨Z474,Z4065,Z474,Z474⟩,Z1286,(R (R Z2297 u41 41) u61 61),Z3491⟩,⟨(R u70 Z661 70),Z1488,(R u57 Z2503 57),Z3689⟩,⟨Z900,Z1749,(R u54 (R u50 Z2766 50) 54),Z3875⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3995,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1139 71),(R u71 Z2003 71),Z3318⟩,⟨⟨Z512,Z4103,Z512,Z512⟩,Z1336,Z2329,Z3553⟩,⟨(R u71 Z720 71),Z1526,Z2607,Z3735⟩,⟨Z935,Z1794,(R u63 Z2823 63),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3908,(R u1 Z17 1),(R u1 Z17 1)⟩,Z947,Z1799,Z2836⟩,⟨⟨(R u71 Z309 71),Z4004,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1150 71),Z2023,Z3328⟩,⟨⟨Z522,Z4110,Z522,Z522⟩,Z1350,Z2339,Z3564⟩,⟨(R u71 Z730 71),(R Z1533 u96 96),(R (R Z2619 u52 52) u59 59),Z3753⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3932,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z992,Z1881,Z2904⟩,⟨⟨(R u1 Z370 1),Z4026,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1210 u96 96),(R u42 Z2135 42),Z3380⟩,⟨⟨Z590,Z4156,Z590,Z590⟩,Z1416,(R u63 Z2398 63),Z3602⟩,⟨(R u1 Z809 1),(R u1 Z1647 1),Z2691,Z3810⟩⟩,⟨⟨⟨Z163,Z3952,Z163,Z163⟩,Z1043,(R u6 Z1923 6),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u42 Z425 42),Z4048,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u121 Z1252 121),(R u112 (R u108 Z2256 108) 112),Z3439⟩,⟨(R Z628 u69 69),(R Z1476 u125 125),(R u112 (R u108 Z2474 108) 112),Z3645⟩,⟨(R u50 Z860 50),(R u42 Z1704 42),(R (R Z2748 u118 118) u125 125),Z3858⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3980,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1089 70),(R u7 Z1974 7),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z484,Z4073,Z484,Z484⟩,Z1297,Z2307,Z3505⟩,⟨(R u70 Z677 70),(R u32 Z1494 32),(R u121 Z2529 121),Z3710⟩,⟨Z913,Z1760,(R u54 Z2777 54),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3912,(R u65 Z23 65),(R u65 Z23 65)⟩,Z957,(R (R Z1820 u44 44) u52 52),Z2845⟩,⟨⟨(R u71 Z313 71),Z4008,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1156 71),(R u112 Z2045 112),Z3337⟩,⟨⟨Z529,Z4127,Z529,Z529⟩,(R Z1370 u123 123),(R u112 Z2357 112),Z3570⟩,⟨(R u32 Z745 32),(R (R Z1583 u96 96) u127 127),(R Z2642 u123 123),Z3763⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3936,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1001,Z1889,(R Z2909 u118 118)⟩,⟨⟨(R u1 Z382 1),Z4030,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1223 57),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3386⟩,⟨⟨(R Z602 u5 5),Z4162,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1423 u96 96),(R u112 Z2409 112),Z3616⟩,⟨(R u65 Z828 65),(R u65 Z1676 65),(R Z2695 u114 114),Z3824⟩⟩,⟨⟨⟨Z189,Z3960,Z189,Z189⟩,(R Z1053 u69 69),(R u70 Z1938 70),(R u108 Z3095 108)⟩,⟨⟨(R u42 Z437 42),Z4054,(R u42 Z437 42),(R u42 Z437 42)⟩,(R u121 Z1260 121),(R u112 (R u108 Z2266 108) 112),Z3458⟩,⟨(R u6 Z644 6),(R Z1480 u125 125),Z2488,Z3654⟩,⟨Z873,Z1720,(R u54 (R u50 Z2754 50) 54),Z3862⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3984,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1100 70),(R u71 Z1988 71),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩,⟨⟨Z496,Z4080,Z496,Z496⟩,Z1316,Z2317,Z3512⟩,⟨(R u7 Z691 7),Z1506,(R u54 (R u50 Z2547 50) 54),Z3716⟩,⟨Z924,Z1772,Z2812,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3920,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z975 u28 28) u52 52),Z1832,Z2859⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4012,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1172 32),(R u112 Z2054 112),Z3352⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4134,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1374 u123 123),Z2365,Z3577⟩,⟨(R Z786 u96 96),(R u32 (R (R Z1608 u28 28) u31 31) 32),(R Z2646 u123 123),Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3943,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1006,(R Z1900 u69 69),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z403 65),Z4036,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 Z1231 57),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3415⟩,⟨Z612,(R (R Z1450 u31 31) u61 61),(R u112 Z2415 112),Z3620⟩,⟨Z840,(R u65 Z1684 65),Z2700,Z3830⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3969,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u54 (R u6 Z1067 6) 54),(R Z1952 u118 118),Z3158⟩,⟨⟨Z459,Z4060,Z459,Z459⟩,Z1274,(R u108 (R Z2273 u106 106) 108),Z3471⟩,⟨(R u6 Z651 6),(R u32 Z1484 32),(R u57 (R u50 Z2497 50) 57),Z3661⟩,⟨(R Z896 u114 114),(R (R Z1745 u106 106) u114 114),(R u54 Z2761 54),Z3868⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3988,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1120 7),(R u71 Z1997 71),(R u112 Z3307 112)⟩,⟨⟨Z504,Z4086,Z504,Z504⟩,(R Z1320 u122 122),(R Z2326 u125 125),Z3545⟩,⟨(R u7 Z704 7),Z1516,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3722⟩,⟨Z929,Z1784,(R u63 Z2817 63),Z3900⟩⟩⟩,⟨⟨⟨⟨Z35,Z3928,Z35,Z35⟩,Z982,Z1848,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4018,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1186,(R u121 Z2106 121),Z3373⟩,⟨⟨(R u108 Z562 108),Z4138,(R u108 Z562 108),(R u108 Z562 108)⟩,Z1409,Z2393,Z3591⟩,⟨(R u1 Z800 1),(R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64),Z2681,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3947,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1034,(R u54 (R u6 Z1915 6) 54),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z412 65),Z4043,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1237,Z2211,Z3432⟩,⟨Z619,Z1456,(R u112 (R u108 Z2466 108) 112),Z3627⟩,⟨Z850,(R u42 Z1695 42),(R u54 Z2707 54),Z3839⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3973,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1074 6),(R u7 Z1967 7),(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨Z477,Z4067,Z477,Z477⟩,(R (R Z1291 u28 28) u58 58),(R (R Z2299 u41 41) u61 61),Z3495⟩,⟨(R u70 Z664 70),Z1490,(R u57 Z2505 57),Z3690⟩,⟨Z902,Z1751,(R u54 Z2767 54),Z3876⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3996,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1142 71),(R u71 Z2004 71),Z3319⟩,⟨⟨Z513,Z4104,Z513,Z513⟩,(R (R (R Z1344 u28 28) u31 31) u59 59),(R u42 Z2334 42),Z3557⟩,⟨(R u71 Z723 71),(R Z1528 u96 96),Z2613,Z3739⟩,⟨Z937,Z1795,(R u63 Z2824 63),Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3909,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z951,Z1803,Z2838⟩,⟨⟨(R u71 Z310 71),Z4005,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1152 71),(R Z2033 u48 48),Z3331⟩,⟨⟨Z524,Z4111,Z524,Z524⟩,Z1353,(R u42 Z2346 42),Z3566⟩,⟨(R u71 Z732 71),Z1571,Z2623,Z3754⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3933,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z995,Z1883,(R Z2906 u118 118)⟩,⟨⟨(R u1 Z373 1),Z4027,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1213 u96 96),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3382⟩,⟨⟨Z596,Z4158,Z596,Z596⟩,Z1417,(R u63 Z2399 63),Z3613⟩,⟨(R u1 Z811 1),(R Z1661 u41 41),Z2692,Z3816⟩⟩,⟨⟨⟨Z164,Z3955,Z164,Z164⟩,Z1045,(R u54 (R u6 Z1924 6) 54),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u42 Z431 42),Z4049,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u121 Z1255 121),(R u108 Z2257 108),Z3441⟩,⟨Z633,(R Z1477 u125 125),(R u112 (R u108 Z2478 108) 112),Z3651⟩,⟨(R u50 Z863 50),(R u50 Z1705 50),(R (R Z2750 u118 118) u125 125),Z3859⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3981,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1091 70),(R u7 Z1976 7),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z490,Z4074,Z490,Z490⟩,Z1306,Z2309,Z3508⟩,⟨(R u70 Z679 70),(R u32 Z1496 32),(R u121 Z2531 121),Z3712⟩,⟨Z916,Z1763,Z2806,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3915,(R u65 Z25 65),(R u65 Z25 65)⟩,Z963,(R (R Z1823 u44 44) u52 52),(R Z2856 u127 127)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4009,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1158,(R u112 Z2048 112),Z3339⟩,⟨⟨Z532,Z4128,Z532,Z532⟩,(R Z1371 u123 123),(R u112 Z2358 112),Z3572⟩,⟨(R u32 Z751 32),(R (R Z1584 u96 96) u127 127),Z2643,Z3775⟩⟩,⟨⟨⟨Z88,Z3940,Z88,Z88⟩,Z1002,Z1890,Z2910⟩,⟨⟨(R u1 Z385 1),Z4032,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1225 57),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3388⟩,⟨⟨(R Z605 u5 5),Z4163,(R Z605 u5 5),(R Z605 u5 5)⟩,(R Z1426 u96 96),(R u112 Z2410 112),Z3617⟩,⟨(R u65 Z830 65),(R u65 Z1679 65),(R Z2696 u114 114),Z3825⟩⟩,⟨⟨⟨Z190,Z3962,Z190,Z190⟩,Z1057,(R u70 Z1940 70),(R u108 Z3097 108)⟩,⟨⟨(R u42 Z440 42),Z4057,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u121 Z1261 121),(R u112 (R u108 Z2267 108) 112),Z3467⟩,⟨(R u6 Z647 6),Z1481,(R u57 (R u50 Z2490 50) 57),Z3656⟩,⟨Z876,(R Z1742 u114 114),(R u54 (R u50 Z2758 50) 54),Z3863⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3985,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1105 u118 118),(R u71 Z1991 71),Z3301⟩,⟨⟨Z500,Z4081,Z500,Z500⟩,(R Z1317 u122 122),Z2320,Z3519⟩,⟨(R u7 Z695 7),Z1512,(R u54 (R u50 Z2548 50) 54),Z3718⟩,⟨Z925,Z1775,Z2813,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3921,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z976 u28 28) u52 52),(R u108 Z1833 108),(R u54 Z2862 54)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4015,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1174 32),Z2060,Z3353⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4135,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1403,(R u112 Z2369 112),Z3578⟩,⟨Z792,(R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64),Z2678,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3944,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1019,(R Z1901 u69 69),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z405 65),Z4038,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1232 57),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3417⟩,⟨Z613,(R (R Z1451 u31 31) u61 61),Z2419,Z3621⟩,⟨Z845,(R u65 Z1685 65),(R u54 Z2703 54),Z3833⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3970,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1069 6),Z1958,(R u54 Z3178 54)⟩,⟨⟨(R Z469 u106 106),Z4061,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1275,Z2276,Z3472⟩,⟨(R u6 Z653 6),(R u32 Z1485 32),(R u57 Z2499 57),Z3663⟩,⟨(R Z897 u114 114),Z1746,(R u54 (R u50 Z2764 50) 54),Z3873⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3991,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1126 7),(R u71 Z2000 71),(R (R Z3312 u96 96) u127 127)⟩,⟨⟨Z506,Z4087,Z506,Z506⟩,(R Z1321 u122 122),(R Z2327 u125 125),Z3546⟩,⟨(R Z709 u31 31),Z1517,Z2594,Z3724⟩,⟨Z931,Z1786,(R u63 Z2820 63),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3929,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z986,Z1852,Z2890⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4020,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1193,(R u121 Z2107 121),Z3375⟩,⟨⟨(R u108 Z569 108),Z4153,(R u108 Z569 108),(R u108 Z569 108)⟩,Z1410,(R u63 Z2394 63),Z3593⟩,⟨(R u1 Z804 1),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2682,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3948,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1037,(R u6 Z1918 6),Z3052⟩,⟨⟨Z417,Z4044,Z417,Z417⟩,(R u121 Z1246 121),(R Z2222 u123 123),Z3433⟩,⟨Z622,Z1457,(R u112 (R u108 Z2467 108) 112),Z3629⟩,⟨(R u50 Z854 50),(R u50 Z1696 50),Z2742,Z3840⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3974,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u54 (R u6 Z1076 6) 54),(R u7 Z1968 7),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z478,Z4068,Z478,Z478⟩,(R (R Z1292 u28 28) u58 58),(R (R Z2301 u41 41) u61 61),Z3498⟩,⟨(R u70 Z667 70),Z1491,(R u57 Z2506 57),Z3696⟩,⟨Z903,Z1752,(R u54 Z2768 54),Z3877⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3997,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1144 71),Z2005,Z3320⟩,⟨⟨Z516,Z4107,Z516,Z516⟩,(R (R (R Z1345 u28 28) u31 31) u59 59),(R u42 Z2335 42),Z3559⟩,⟨(R u71 Z726 71),(R Z1529 u96 96),(R (R Z2615 u52 52) u59 59),Z3743⟩,⟨Z939,Z1796,Z2829,Z3905⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
