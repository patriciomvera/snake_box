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
private def s2454614 : Store4 := (node (node (node (node (node (lf 286739) (lf 11879686313) (lf 23622975520) (lf 3375461)) (node (lf 1450129) (lf 12819218590) (lf 69826438324303) (lf 1089590)) (node (lf 14832378013) (lf 1053962173398221003) (lf 140754468700348) (lf 16643981329)) (node (lf 10920724719606218129416) (lf 1540282755446259734) (lf 3457315) (lf 138553901154406))) (node (node (lf 188423) (lf 3825655833) (lf 1612349146651181126) (lf 3195245)) (node (lf 30238247673875) (lf 13356277955) (lf 140203773485287) (lf 16912523388)) (node (lf 10805829783) (lf 5436465223) (lf 17249067261) (lf 139648178307096)) (node (lf 129204361732267) (lf 50033349713947) (lf 3244337) (lf 129204361732267))) (node (node (lf 1286289) (lf 1414164371881811994) (lf 61030211084331) (lf 3408249)) (node (lf 10330428900450345598996) (lf 1630279) (lf 1071986469257216176) (lf 14362001415)) (node (lf 270361) (lf 5436465229) (lf 3383707) (lf 15704342582)) (node (lf 12684992683) (lf 139103053717709) (lf 3440961) (lf 12684992683))) (node (node (lf 1433745) (lf 4228341815) (lf 7315742765) (lf 3383707)) (node (lf 50031738707987) (lf 180324605132808) (lf 136904835801273) (lf 11274616849)) (node (lf 30239724216359) (lf 186922681647124) (lf 3195157) (lf 136353669906516)) (node (lf 11879702695) (lf 122610245099727) (lf 3359063) (lf 11879702695)))) (node (node (node (lf 13020217476) (lf 1548437) (lf 811043) (lf 3539301)) (node (lf 5570207763) (lf 4228358177) (lf 13503516619794991923246) (lf 14228168788)) (node (lf 8117414157133615939732) (lf 7315529805) (lf 210015244632158) (lf 17046683665)) (node (lf 6789194545579406164104) (lf 122060287959190) (lf 3309861) (lf 139653681234026))) (node (node (lf 1237127) (lf 66524279136281) (lf 130857454854342) (lf 3285391)) (node (lf 47832446984211) (lf 1613893) (lf 140203773452495) (lf 1105937)) (node (lf 12819095707) (lf 6375989319) (lf 3162371) (lf 117659019165736)) (node (lf 3288703019) (lf 122610379350219) (lf 3424567) (lf 3288703019))) (node (node (lf 1417349) (lf 1548349) (lf 13355938164705535475754) (lf 3506553)) (node (lf 119307280507017) (lf 6912925767) (lf 811091) (lf 15435874311)) (node (lf 2617548835) (lf 5839167571) (lf 3195149) (lf 14227767354)) (node (lf 15906349229) (lf 1135028616360984732) (lf 3408201) (lf 15906349229))) (node (node (lf 1695879) (lf 4228309039) (lf 16980484331) (lf 3506559)) (node (lf 1286173) (lf 58829979623499) (lf 136904768684216) (lf 475153)) (node (lf 56628540137507) (lf 121510599237781) (lf 3211543) (lf 126458199326806)) (node (lf 12819226795) (lf 140202699612319) (lf 3490135) (lf 12819226795)))) (node (node (node (lf 303109) (lf 103366442385556) (lf 7315677253) (lf 3457383)) (node (lf 46730922074131) (lf 1441185969646010416) (lf 17114718443) (lf 14630821978)) (node (lf 4228128799) (lf 15906480331) (lf 1720444884026638398) (lf 10201022488)) (node (lf 8560118009301034123400) (lf 119311441764505) (lf 3424553) (lf 8560118009301034123400))) (node (node (lf 79790579942186610048679940) (lf 66524279021593) (lf 130857387475110) (lf 3359091)) (node (lf 84023517546408279781031942) (lf 630853) (lf 17248936173) (lf 11274616839)) (node (lf 14966841503) (lf 14966989007) (lf 3227907) (lf 136350717116456)) (node (lf 3288703013) (lf 999920078253801626) (lf 3359035) (lf 3288703013))) (node (node (lf 1679533) (lf 68723570860077) (lf 130857723322570) (lf 3375485)) (node (lf 7969822190145161576596) (lf 127008023109831) (lf 25233924152) (lf 16643981319)) (node (lf 1351717) (lf 6107619411) (lf 3326221) (lf 15704342586)) (node (lf 3288719399) (lf 8523604059) (lf 3162443) (lf 3288719399))) (node (node (lf 927837191354318982) (lf 8523341855) (lf 139104127639725) (lf 1106053)) (node (lf 2214830101) (lf 120410282221763) (lf 25502392380) (lf 14362001425)) (node (lf 95668787273862) (lf 118761551593620) (lf 3408153) (lf 139652339056726)) (node (lf 16040583343) (lf 1004422578034032798) (lf 3211615) (lf 16040583343)))) (node (node (node (lf 1351813) (lf 1396146674501730326) (lf 195719646969892) (lf 3391851)) (node (lf 14295441557) (lf 1441184869865881632) (lf 16040911055) (lf 15704563818)) (node (lf 4228112407) (lf 14832738501) (lf 140754603065534) (lf 126454038577176)) (node (lf 58827831894059) (lf 119311374647448) (lf 3260715) (lf 58827831894059))) (node (node (lf 368657) (lf 136901614182553) (lf 16712016041) (lf 3506547)) (node (lf 117658348609670) (lf 112163408068740) (lf 17248886993) (lf 475143)) (node (lf 270367) (lf 14966972615) (lf 3449251) (lf 14227767350)) (node (lf 7315234853) (lf 139103053766869) (lf 3522875) (lf 7315234853))) (node (node (lf 647185) (lf 16980091053) (lf 130857655943338) (lf 3473789)) (node (lf 1269787) (lf 5436399685) (lf 25233924152) (lf 17046683655)) (node (lf 11611218085) (lf 6107586579) (lf 3260687) (lf 117661971955796)) (node (lf 4228243495) (lf 8523604047) (lf 3424597) (lf 4228243495))) (node (node (lf 401425) (lf 69823216705583) (lf 1957999) (lf 10200743941)) (node (lf 10537361557) (lf 129207314800843) (lf 141304224522429) (lf 15435874321)) (node (lf 22542605918217) (lf 47834326425623) (lf 3162395) (lf 138553095848026)) (node (lf 3288703017) (lf 6376005665) (lf 3408225) (lf 3288703017))))) (node (node (node (node (lf 9518817198302440767492) (lf 797232803100295312) (lf 843875) (lf 3391845)) (node (lf 1712273) (lf 17047216302) (lf 69826438324271) (lf 475141)) (node (lf 12684861589) (lf 1679437) (lf 139104060407996) (lf 16644186232)) (node (lf 128104447402149) (lf 122610110881991) (lf 3178789) (lf 139653412798566))) (node (node (lf 319495) (lf 8120639543) (lf 1612349146651181094) (lf 3309933)) (node (lf 30238650343447) (lf 13624713411) (lf 131407411994799) (lf 17046683653)) (node (lf 12819112095) (lf 6376005711) (lf 17249067257) (lf 11274731560)) (node (lf 11678351531) (lf 1558297154224275530) (lf 3309873) (lf 11678351531))) (node (node (lf 1417361) (lf 11584834534455803985946) (lf 59930564976683) (lf 3424633)) (node (lf 10330428896601853558792) (lf 5839052867) (lf 1153052362329948336) (lf 14362402902)) (node (lf 88521290514576) (lf 663631) (lf 3178761) (lf 16643981366)) (node (lf 15906218155) (lf 139103053717661) (lf 3522881) (lf 15906218155))) (node (node (lf 1695889) (lf 4228341807) (lf 8389501005) (lf 3408255)) (node (lf 10404368998033204142098) (lf 180325276237832) (lf 140754200363224) (lf 11275477032)) (node (lf 56628003282983) (lf 1531270608053633044) (lf 3227925) (lf 138552693194836)) (node (lf 12819243183) (lf 140202699612375) (lf 3408215) (lf 12819243183)))) (node (node (node (lf 1089541) (lf 1351829) (lf 7181492323) (lf 3359079)) (node (lf 1812127763) (lf 4228325409) (lf 13503584176538449985582) (lf 14362001413)) (node (lf 1302559) (lf 14027432139) (lf 210015244632126) (lf 17046839422)) (node (lf 8560118009301034123428) (lf 118761685827734) (lf 3211559) (lf 138555109113976))) (node (node (lf 1368199) (lf 3825541145) (lf 130857454854310) (lf 3309935)) (node (lf 47832447049751) (lf 565315) (lf 140203773452463) (lf 1187975)) (node (lf 14966579355) (lf 7449731143) (lf 3187075) (lf 119858042454056)) (node (lf 3020251173) (lf 122610245001371) (lf 3473719) (lf 3020251173))) (node (node (lf 1679493) (lf 4094124077) (lf 13355929156955920744490) (lf 3539321)) (node (lf 119309428007063) (lf 56630687883331) (lf 24831082578) (lf 15436144742)) (node (lf 2885984291) (lf 6107603027) (lf 3244301) (lf 14362001466)) (node (lf 8707709976289488486564) (lf 1826911) (lf 3424585) (lf 8707709976289488486564))) (node (node (lf 1433759) (lf 4228309023) (lf 15906726093) (lf 3539327)) (node (lf 2214830107) (lf 58829979639883) (lf 2072701) (lf 1187898)) (node (lf 56628540203047) (lf 121510330671253) (lf 3227927) (lf 128657222615126)) (node (lf 16040452267) (lf 140202699579599) (lf 3539287) (lf 16040452267)))) (node (node (node (lf 565253) (lf 31339772698647) (lf 7315431461) (lf 3506535)) (node (lf 46731190542357) (lf 1441185969646010400) (lf 16040943823) (lf 15435874309)) (node (lf 6375612447) (lf 14027432133) (lf 141304358756543) (lf 116558433779736)) (node (lf 8560118009301034107016) (lf 136903762043033) (lf 3457321) (lf 8560118009301034107016))) (node (node (lf 684626317392527492) (lf 12416524441) (lf 16712016103) (lf 3391859)) (node (lf 118208171548823) (lf 696389) (lf 17248936169) (lf 11275395112)) (node (lf 8191210140627843104918) (lf 13893198023) (lf 3260675) (lf 138549740404776)) (node (lf 4094042157) (lf 120960977551514) (lf 3391803) (lf 4094042157))) (node (node (lf 918828892453732484) (lf 68723570860061) (lf 130857723322538) (lf 3391869)) (node (lf 7969822186296669536392) (lf 963883583311200390) (lf 25233924152) (lf 16644104312)) (node (lf 2751766563) (lf 5839151171) (lf 3162383) (lf 16643981370)) (node (lf 7449485359) (lf 6376087583) (lf 3195211) (lf 7449485359))) (node (node (lf 1187857) (lf 34638576148527) (lf 16980484301) (lf 1187845)) (node (lf 4093911069) (lf 129207314784459) (lf 208915598770236) (lf 14362484822)) (node (lf 126455515504774) (lf 120960574849172) (lf 3424537) (lf 126458467762266)) (node (lf 8781505959783715651750) (lf 1144036915530088606) (lf 3277151) (lf 8781505959783715651750)))) (node (node (node (lf 1613957) (lf 11437260579666835849238) (lf 1603340847549022244) (lf 3457387)) (node (lf 14295474325) (lf 1597507) (lf 16040911023) (lf 16643981317)) (node (lf 6375596055) (lf 15906480325) (lf 140754602934462) (lf 128653061865496)) (node (lf 58827831861283) (lf 136354006220952) (lf 3309867) (lf 58827831861283))) (node (node (lf 630801) (lf 136351858360472) (lf 136355080093864) (lf 3539315)) (node (lf 1253401) (lf 116561454579844) (lf 17248886961) (lf 1105978)) (node (lf 2214830105) (lf 16040714439) (lf 3482023) (lf 14362001462)) (node (lf 7315365933) (lf 121510733455517) (lf 3350935) (lf 7315365933))) (node (node (lf 385055) (lf 16980091037) (lf 1941613) (lf 3506557)) (node (lf 32437673631771) (lf 4765294601) (lf 141303956185305) (lf 17046757502)) (node (lf 1368103) (lf 1744981) (lf 3293455) (lf 119860995244116)) (node (lf 7449468967) (lf 8523603999) (lf 3473749) (lf 7449468967))) (node (node (lf 663569) (lf 69823216705567) (lf 69826438324327) (lf 10201636888)) (node (lf 12684861595) (lf 129207314768067) (lf 139104127525053) (lf 15436226662)) (node (lf 26940786647049) (lf 1540282755446358086) (lf 3195163) (lf 139652607492186)) (node (lf 11215841098488869093392) (lf 23623090256) (lf 3440993) (lf 11215841098488869093392))))) (node (node (node (node (lf 1597573) (lf 1548473) (lf 876643) (lf 3424613)) (node (lf 1543675923) (lf 17047216286) (lf 69826438291535) (lf 1089594)) (node (lf 14832345237) (lf 7315497035) (lf 2089087) (lf 16912449553)) (node (lf 128105521160359) (lf 122610110881943) (lf 3195173) (lf 136355146301546))) (node (node (lf 581639) (lf 31339772715033) (lf 1612345298024710182) (lf 3342701)) (node (lf 47830836387863) (lf 13624729795) (lf 140203773485263) (lf 17046741118)) (node (lf 14966595743) (lf 7449747535) (lf 17249050873) (lf 11274764328)) (node (lf 15704883371) (lf 1558297154224275482) (lf 3359031) (lf 15704883371))) (node (node (lf 1679505) (lf 1414163272302936090) (lf 61030076801067) (lf 3449251)) (node (lf 10330428900450345598984) (lf 6912794691) (lf 1153052362061512880) (lf 14630469639)) (node (lf 88521290481808) (lf 663629) (lf 3227913) (lf 16912449590)) (node (lf 15906250925) (lf 995415378645057692) (lf 3547567) (lf 15906250925))) (node (node (lf 1302663) (lf 4228341791) (lf 8389500973) (lf 3441023)) (node (lf 10604478619) (lf 180325276221448) (lf 140754200363192) (lf 442385)) (node (lf 56628540153895) (lf 186922681532436) (lf 3277077) (lf 139652204838996)) (node (lf 16040468655) (lf 122610245099679) (lf 3424599) (lf 16040468655)))) (node (node (node (lf 73733) (lf 12685090965) (lf 6913024067) (lf 3408231)) (node (lf 5570224147) (lf 4228259873) (lf 13503584176538181550126) (lf 14362386518)) (node (lf 2214846491) (lf 13758980293) (lf 210015244501054) (lf 92369177608216)) (node (lf 8560081976655523119240) (lf 122060220711062) (lf 3227943) (lf 139654620758136))) (node (node (lf 1630343) (lf 8120639529) (lf 127558852591782) (lf 3342703)) (node (lf 84022336846697872777953286) (lf 46734412128323) (lf 9372022478413690945710) (lf 10200743943)) (node (lf 12819095703) (lf 7449862223) (lf 3195139) (lf 126455112319016)) (node (lf 4094009387) (lf 122060556427466) (lf 3506487) (lf 4094009387))) (node (node (lf 1417373) (lf 4094124061) (lf 13355938164155175485482) (lf 3187075)) (node (lf 6789122479188201341064) (lf 56630687948871) (lf 2039929) (lf 15704342535)) (node (lf 2886000675) (lf 5704933443) (lf 3260685) (lf 14630469690)) (node (lf 1433647) (lf 6376087639) (lf 3457353) (lf 1433647))) (node (node (lf 1695903) (lf 8523341879) (lf 15906726061) (lf 1105925)) (node (lf 1946378261) (lf 58829979607107) (lf 25502392428) (lf 14227767313)) (node (lf 88858040197222780681601030) (lf 120960776315076) (lf 3277079) (lf 136353804124246)) (node (lf 12819226791) (lf 140202699579551) (lf 3359067) (lf 12819226791)))) (node (node (node (lf 1122437) (lf 1396149973103861798) (lf 195720318304324) (lf 3539303)) (node (lf 10182728842672787832836) (lf 1441185969645944864) (lf 16040943791) (lf 15436128358)) (node (lf 2080595991) (lf 14832771277) (lf 140203773386943) (lf 117657945423896)) (node (lf 1400875) (lf 136903762026649) (lf 3195179) (lf 1400875))) (node (node (lf 756683911430455428) (lf 16711622825) (lf 15638257833) (lf 3424627)) (node (lf 86871620378758) (lf 5704884293) (lf 17248919785) (lf 442375)) (node (lf 1318945) (lf 14966972619) (lf 3350935) (lf 139649252048936)) (node (lf 7315267629) (lf 122060489179290) (lf 3440955) (lf 7315267629))) (node (node (lf 253969) (lf 8389107757) (lf 1071986469458493610) (lf 3416479)) (node (lf 7969822190145161576584) (lf 1035941177349128326) (lf 25233924152) (lf 16912449543)) (node (lf 3020234789) (lf 5839151123) (lf 3211535) (lf 16912449594)) (node (lf 3154468903) (lf 8523604055) (lf 3375445) (lf 3154468903))) (node (node (lf 139273) (lf 34638576148511) (lf 16980484269) (lf 1089553)) (node (lf 4093878293) (lf 120410416439491) (lf 208915598770236) (lf 14630469649)) (node (lf 1384489) (lf 1761367) (lf 3490073) (lf 128657491050586)) (node (lf 1450033) (lf 1144036915530023070) (lf 3318163) (lf 1450033)))) (node (node (node (lf 1105927) (lf 1515577) (lf 195720318058532) (lf 3539307)) (node (lf 954848893111279748) (lf 5570601027) (lf 17114718415) (lf 16644087928)) (node (lf 6375858207) (lf 15906611405) (lf 140203706269886) (lf 136349643374616)) (node (lf 10994520702001000833058) (lf 136354006204568) (lf 3178801) (lf 10994520702001000833058))) (node (node (lf 630813) (lf 11584834534455803985946) (lf 1925227) (lf 3252619)) (node (lf 18143619751945) (lf 954875284410613892) (lf 1153052362330144976) (lf 14227767303)) (node (lf 2214830105) (lf 16040845519) (lf 3514795) (lf 14630469686)) (node (lf 11879686315) (lf 139103053766861) (lf 3375425) (lf 11879686315))) (node (node (lf 9961593105864873607174) (lf 138551150084252) (lf 8389501035) (lf 3539325)) (node (lf 50031738724379) (lf 5436399625) (lf 141303956185273) (lf 10200743953)) (node (lf 30239321546787) (lf 46734814781461) (lf 3326223) (lf 126458065109076)) (node (lf 7449600047) (lf 69825364451415) (lf 3490133) (lf 7449600047))) (node (node (lf 1187977) (lf 69823216672815) (lf 61030076833871) (lf 11275378728)) (node (lf 14832345243) (lf 981897982156300482) (lf 140754468831452) (lf 15704342545)) (node (lf 10920724715757726105608) (lf 1540282755446358038) (lf 3244315) (lf 128658296356966)) (node (lf 11879702701) (lf 23623090208) (lf 3490145) (lf 11879702701))))) (node (node (node (node (lf 1597575) (lf 1515669) (lf 811075) (lf 3457381)) (node (lf 1812111379) (lf 139650795946142) (lf 69826438291503) (lf 14227767301)) (node (lf 14832607389) (lf 5436448837) (lf 69826438225983) (lf 16912621692)) (node (lf 128104447385737) (lf 122060287959238) (lf 3227941) (lf 138554169589866))) (node (node (lf 1122439) (lf 66524279136297) (lf 131407277777095) (lf 3244399)) (node (lf 47832447000599) (lf 111063963566275) (lf 140203773485231) (lf 1187847)) (node (lf 10671579287) (lf 5302214727) (lf 141304291885304) (lf 116559507521576)) (node (lf 1417261) (lf 1558297154224209946) (lf 3408183) (lf 1417261))) (node (node (lf 1286277) (lf 1414164371814563866) (lf 13355938164705535475786) (lf 3473785)) (node (lf 10330428900450345582600) (lf 6912860231) (lf 1153051262549885104) (lf 14630838362)) (node (lf 88521156264080) (lf 114912791199888) (lf 3178765) (lf 17046683702)) (node (lf 15906218149) (lf 1135028616763637916) (lf 3375433) (lf 15906218149))) (node (node (lf 1433735) (lf 8523341883) (lf 13429788191944845393964) (lf 3473791)) (node (lf 14631010459) (lf 1663051) (lf 140754200232120) (lf 1187894)) (node (lf 56628003266595) (lf 121510599237829) (lf 3162391) (lf 119861129461846)) (node (lf 11745452199) (lf 140202699612367) (lf 3473751) (lf 11745452199)))) (node (node (node (lf 172037) (lf 12684927125) (lf 7181459523) (lf 3424615)) (node (lf 1220629) (lf 11806195463340117327904) (lf 16040943847) (lf 14630469637)) (node (lf 2214846487) (lf 14832738507) (lf 1720444884026638398) (lf 10200989720)) (node (lf 8560118005452542083208) (lf 136903762043093) (lf 3408169) (lf 139654889193596))) (node (node (lf 2751668233) (lf 8120639513) (lf 1071984270166769830) (lf 3482023)) (node (lf 84023517438318590189256710) (lf 5704818755) (lf 16040960233) (lf 10201653272)) (node (lf 14966579351) (lf 14027448523) (lf 3219847) (lf 128654135607336)) (node (lf 7315234859) (lf 122060556427418) (lf 3522871) (lf 7315234859))) (node (node (lf 1679517) (lf 8389107771) (lf 131407546245323) (lf 3219847)) (node (lf 7969714099905612644488) (lf 127008023044291) (lf 3080313) (lf 15704580202)) (node (lf 10699552938607316860963) (lf 5704933395) (lf 3293453) (lf 15435874362)) (node (lf 3288719403) (lf 6376087631) (lf 3490121) (lf 3288719403))) (node (node (lf 1695919) (lf 8523341871) (lf 139104127639757) (lf 1089543)) (node (lf 4093878299) (lf 12175256455500821782594) (lf 208915598770236) (lf 14228267092)) (node (lf 127005338443943) (lf 120960776315028) (lf 3375385) (lf 138552827412566)) (node (lf 16040452263) (lf 1144036915530088654) (lf 3391835) (lf 16040452263)))) (node (node (node (lf 1220741) (lf 1396149973103861782) (lf 195720318304292) (lf 3359083)) (node (lf 10182981046450943836164) (lf 1441185969377509408) (lf 17114718439) (lf 15704342533)) (node (lf 6375596059) (lf 15906513101) (lf 140754603065566) (lf 119856968712216)) (node (lf 58827831877675) (lf 136354006221012) (lf 3244331) (lf 58827831877675))) (node (node (lf 237585) (lf 16711622809) (lf 136904835915945) (lf 3473779)) (node (lf 117657945956486) (lf 117111747289283) (lf 15906709713) (lf 1105974)) (node (lf 2214846489) (lf 16040714443) (lf 3416479) (lf 475190)) (node (lf 4094009381) (lf 121510733455565) (lf 3506491) (lf 4094009381))) (node (node (lf 385041) (lf 8389107741) (lf 129758144315562) (lf 3441021)) (node (lf 7969822190145161560200) (lf 1035945575865442438) (lf 25233924152) (lf 16912539772)) (node (lf 10773096719422698307588) (lf 6107586627) (lf 3244303) (lf 17046683706)) (node (lf 7449468971) (lf 6376054815) (lf 3391829) (lf 7449468971))) (node (node (lf 270353) (lf 69823216705591) (lf 1135037413930401964) (lf 1187973)) (node (lf 10805813403) (lf 129206509461699) (lf 141304224653533) (lf 14630920282)) (node (lf 26940786663461) (lf 52232641470487) (lf 3522841) (lf 136354072559706)) (node (lf 3288719401) (lf 1144036915261587614) (lf 3375457) (lf 3288719401)))) (node (node (node (lf 73735) (lf 3825655849) (lf 1892455) (lf 3178861)) (node (lf 1237015) (lf 6644342851) (lf 17114718383) (lf 16912449541)) (node (lf 10805829787) (lf 8707854109071898132676) (lf 141304359002361) (lf 138548666662936)) (node (lf 10994736874783114616866) (lf 1794139) (lf 3211569) (lf 10994736874783114616866))) (node (node (lf 9887797121271134814212) (lf 1414164371881812010) (lf 61030211084363) (lf 3375481)) (node (lf 10330320810210796666888) (lf 116561924366468) (lf 1153052362330144944) (lf 14228185172)) (node (lf 270365) (lf 1712209) (lf 3547567) (lf 15435874358)) (node (lf 11611234469) (lf 139103053766813) (lf 3408193) (lf 11611234469))) (node (node (lf 1302673) (lf 1564735) (lf 7315742797) (lf 3359103)) (node (lf 50031738740763) (lf 180325276237892) (lf 141303956054201) (lf 10201735192)) (node (lf 56627600613411) (lf 186922681647172) (lf 3178773) (lf 128657088397396)) (node (lf 11879702699) (lf 105785658223678075989245982) (lf 3539285) (lf 11879702699))) (node (node (lf 1319057) (lf 69823216672799) (lf 61030076833839) (lf 442373)) (node (lf 10805813397) (lf 1053955576194228418) (lf 140754468831420) (lf 15704662122)) (node (lf 10920724719606218145800) (lf 1540278906820018198) (lf 3277083) (lf 136354877866086)) (node (lf 11879702697) (lf 193520355377184) (lf 3514795) (lf 11879702697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135a3c8c22d0e45 0x2641b847938446 0x1e5e15184508f2b 0x134431886610c7d) (w 0x14e432b47998996 0x1723cec4ed0f37 0x193c2aa479f8aaa 0x1e86001805d0a5a)) (q (w 0x142a3d1c16902d6 0xf9c1d647a584ee 0x14a3d4c2f90f4f 0x133a238c47108de) (w 0x17843d5c5410c7e 0x1ebe33085a48f5b 0x135410a87b18c7e 0x14a432685468f67))) (q (q (w 0x115a3dac003007e 0x14a400147b785f6 0xfc29785488f73 0x14a2aac5550a93) (w 0x15042ea47bb877a 0x17823dfc35f0f7b 0x59410a47bd8f7a 0x1f0e05382168f83)) (q (w 0x10543e2c53b0c0d 0x1f2631786108f8f 0x2a43d147cb8b56 0x195432047cd8156) (w 0x148428b47cf8c06 0xa9a3e9c49d0fa3 0x1f561af82c10552 0x145a3ebc31109f9)))) (q (q (q (w 0x7c403847d98a46 0x194433086168fb7 0x101422e84468c2f 0x1f7e24784588fbb) (w 0xe223edc33b0fb5 0xc3c3eb47e1871e 0x1f8e1a584ca8faf 0x10623f2c403082d)) (q (w 0x198430547e78566 0x15fc31485988fd3 0x1fae1a586868b33 0x19923f6c4970989) (w 0x1fc62f287ef8c8a 0x13623f9c53d0b9d 0x1fde2a087f58c7e 0x16322d8c5410b61))) (q (q (w 0x100c20c458d8c7a 0x1fee16384208ff3 0x18fa3fec3e30719 0x200621087ff8fd2) (w 0x18fc401c6610cbd 0x201e26c850b100b 0x175a404c23509d1 0x20362e4880b8caa)) (q (w 0x203e303862f0bb5 0xb041c5481186c6 0x177629e85dc9027 0x1c240ac80509a5) (w 0x134a40bc3ed093e 0x20662eb85370c82 0x142a40dc2fb0769 0xf941c6481d8cbe))))) (q (q (q (q (w 0x20861e58388903f 0x1832411c3d10a19 0xe3c27348258a6e 0x20a61c784e8904f) (w 0x20ae29b865309e1 0x1904416c6550ca5 0x20c626c84f1105f 0xed2419c4970a31)) (q (w 0x164a41ac3e105f2 0x93c27845938a76 0x3c1a48362906f 0x201428648398026) (w 0xf2c1fe483b89a6 0x15ee327857a907b 0x142a41fc3650d0d 0x1342420c50d065a))) (q (q (w 0x15e2421c5390c86 0x14e432145798c9a 0x169433085bc908b 0x1fbe3f7850a908f) (w 0x1924424c5ff0ae9 0x14a425c4d3018e 0x1954301484d88ea 0x1422428c5c9109f)) (q (w 0x19242694853902a 0x215e2ba853d10ab 0x138a42cc3250a11 0x14e42fd485b8866) (w 0x217e2ec840110bb 0x146a430c1ed00e1 0x17da40bc519102e 0x3442548639006)))) (q (q (q (w 0x1eac32f484b801e 0x212a433c50b10cb 0x145a425c141045e 0x21ae1f588698952) (w 0x1092436c3d50a19 0x100c210486f8806 0x21ce3cd85d890e3 0x213243ac0a70cfd)) (q (w 0x443fc484d88e6 0x20443f347f98026 0x21de40186009023 0x14222c8c6450b21) (w 0x182c4374879890a 0xffa3fac7f50a82 0x1f8441f487b8796 0x14e42eb85fb107a))) (q (q (w 0x31c2b885730a6e 0x4c007800d0282 0xb5241ec68b013e 0x88433f483f8542) (w 0x217e42f836490fb 0x20f243fc7f90d25 0x157241ec87510fa 0xd9229ac05d0a6a)) (q (w 0x14a2aec013001e 0xc8c42c487588e6 0x20f4425869a90b3 0x212e2208242907b) (w 0x102c43ec2c90841 0x96c12c88749103 0x142c29d866690eb 0x10cc43f46078c0e)))))) (q (q (q (q (q (w 0x22163f486009107 0x1792443c6610bc1 0x1fc41bd45e58c8a 0x222616483d510da) (w 0xf54445c26d0a19 0x223e24887d8911b 0x1942448c39309d1 0x225627688939006)) (q (w 0x225e2a085e106f5 0x139a44cc23709c9 0x9b4285489b846e 0x227e4058640913b) (w 0x21b2450c45d0d2d 0x126421448a384ee 0x229e31785cc914b 0x1432454c845099d))) (q (q (w 0x190426748ab90ca 0x1f3c26748ad8a6e 0x1eee1df87ba915f 0x22c63b8838f0ec9) (w 0xa4016838d0d85 0x10b424d81709167 0x229245ac2cf0852 0x197c3d248a585a2)) (q (w 0x22de27886510a82 0x10143bf848f0f09 0xf0c42648b98806 0xaf245dc50109fe) (w 0x174245ec2a3061a 0x17d431545d18c9a 0x22fe02e84890ab6 0xacc20a880f06bd)))) (q (q (q (w 0x230e45686529183 0x1e7430248c589da 0xacc464c415118f 0x19242ee83609197) (w 0x233e22e84ec919b 0x234e29b88d18ca6 0xdea46ac4cf0c82 0x14ac3dc48d78592)) (q (w 0x236615984148f73 0x1c0a46dc79d0c85 0x108437d48dd899e 0x2386202849711bf) (w 0xd7a471c547007d 0x1bcc1f186f70696 0x1fb2472c2b30592 0x1fb604180810a42))) (q (q (w 0x1462473c1410181 0x23ae23c88e98a42 0x10e4476c2350325 0xe32477c08100fa) (w 0xffc06283cb013e 0x1bcc1c886df0282 0xb0416482d905b6 0x17c14042db8842)) (q (w 0x23ac38548f180c2 0x130c23b88f108f6 0x11402182db08f2 0x150430580830102) (w 0x190c29c85fb0c7e 0x1354324853d0aea 0xacc37788ef0e06 0xb6e37f840502a2))))) (q (q (q (q (w 0x182a475c2230dcd 0xb6a3d5c4230f56 0x1054477870311d6 0x180c0a886ff080a) (w 0x23ce065839c85b7 0xb0437788e5071a 0x55a472c2c90de6 0xc294852b0b06)) (q (w 0x132c353867306b2 0xb1447283b90dee 0x182c21184210292 0x87426a863f0a82) (w 0x175c0ba8633080a 0x56c3d548e58e06 0x1c0c27e88e50312 0x1c1c23c84ad0872))) (q (q (w 0x117423084c3098e 0x18c03082db08b6 0x1014041808100fa 0xb6e20f81510dfe) (w 0x14843d5c8cf0e0d 0x182c211847b0e16 0x1c0c267863f0a82 0x6240c9815b09b6)) (q (w 0x194c202808100fa 0x23d623d889c91cb 0x1c2c29088d10e0d 0x150432f86e711ea) (w 0x137c38184cf0c7e 0xbba468c6ff11ca 0xc162268449060a 0xb6e0a888d105b5)))) (q (q (q (w 0x25a468c3b907e1 0x314295813b0abe 0x6dc0d8829891cb 0x1fb423b84c091ef) (w 0x2040228043092e 0x9b410a47ed8106 0x1c2c47dc15b11f3 0x29c1bf48fd8fda)) (q (w 0x15042d288fc91ff 0x87437384d90c7e 0x1f421a818d0326 0x54416d86fb0102) (w 0x6dc0d8829091fb 0x15562aa805c9203 0x193c2964903827e 0x162e001858b120b))) (q (q (w 0x241e1c782b30ddd 0x23f4381843711d9 0x20403e82db0df6 0x149427e42db82a2) (w 0x13b438383b911db 0x132a47ec3510dee 0xdca484c6ff080a 0xee429285010412)) (q (w 0xd4447e86f708ee 0x1bcc02280431212 0x194c31982b30dde 0x23f648384130552) (w 0x1cc04880930f69 0x13ba484c6a70ce6 0x116c263490b88ba 0x132a486c0830102))))))) (q (q (q (q (q (q (w 0x2446202890f8692 0xee437b83510995 0x116c22e870711da 0x244e37f8405082a) (w 0x15be2d286610add 0x2456219852509c9 0x1bfc48889130ddd 0xd7c1a689089223)) (q (w 0x1bbc20a845f06ca 0x1bcc1c9838f0dbe 0x1bfc20288fd1222 0x55431986030bae) (w 0x23f616d86e302a6 0x10433b809d0421 0xa640bd80c69223 0x14e429e85c10aea))) (q (q (w 0x50426c86430c92 0xad420a417b8462 0x22489c40508be 0x1aac33b89090536) (w 0x2444124891302f6 0x54c0aa81510dde 0x9b440e417b8176 0x1c2c2a086fb08f6)) (q (w 0x12d4290863f0856 0x5c428184d90962 0x8441b485010dce 0x207637f80610d56) (w 0x14e413085c10525 0x50426c86430dce 0x207412486eb1213 0x54437f823102f6)))) (q (q (q (w 0x1b8c47e87030c06 0x1ec410b417b85b6 0x207613087b189aa 0x27c37386eb044e) (w 0x244603f807d019a 0xacc488808f06c9 0x5ec36f83910dde 0x1b8c47e87030bae)) (q (w 0x2364377417b85b6 0x5ec3d549118722 0x10920bdc6530dfe 0x87426c47ab82ca) (w 0x24661548372922f 0xb6c379823b02f5 0x9ac1ef423b91fa 0xff4149834304da))) (q (q (w 0xfc09f80f50802 0x14ac29785470be2 0xd2c00185290a5a 0xd941af8089069a) (w 0x17ec353867300e6 0x245c32185390b82 0x1bbc373845f0826 0x87411d83911222)) (q (w 0x1bfc20286f302f6 0x54c0aa86030bae 0xb6c37188fd0e06 0x101448786ee82f7) (w 0x8ee0bd86330dfe 0x1aac04c80b90199 0x104e03f807d00be 0x2422296c2610dcd))))) (q (q (q (q (w 0x23f438186eb045a 0xdd411d84130dbe 0x92416d86e302f6 0x17c613082168a5f) (w 0x243e3738909814e 0x29c10c81790185 0x14bc108808f0dce 0x150429e85a50aea)) (q (w 0x8c426a863f0c92 0x1b8c0a884130dbe 0x1c0c0bd837505b6 0x239a209c23b11fa) (w 0x148428d452f843a 0x2446158841491cf 0x2394294491788be 0x864001852f02f2))) (q (q (w 0x1b9c1a98355014e 0x101435386730996 0xd6c0a986330dfe 0x18fc2a085a50476) (w 0x1354324853d0aea 0xb6c3718413043a 0x14a647e870302f6 0x5e41dc891905c1)) (q (w 0x85c10a870706f2 0xd4413088cf0dee 0x26437384cb0dd6 0x1bfc20285290dbe) (w 0x169411d86530c66 0x14ec2e6863f0a82 0x104c10e84d50c8e 0x1c0c0bd82db0dc6)))) (q (q (q (w 0x8c426c423b91fa 0xde623d842285b7 0x1812209c8ad0475 0x10e40c945298f36) (w 0x242a297c08100fa 0x15d620a853d8a52 0x241c17082c10859 0x5e40b286f30df6)) (q (w 0x85c10a80a702b6 0x1b9c36f86eb04c2 0x138411a82370dc6 0x14dc2e485a7043a) (w 0x172620987030476 0x33414781410dbd 0x85c10a809f02ee 0x924373821f04c2))) (q (q (w 0x54403f807d0422 0xbc11580c682ef 0xe4c36f828f8282 0x1bcc115890e8f37) (w 0x1bac0bb808f0f36 0x18c426548ad8dc6 0x23962ea86318a82 0x1bbc1a482b306c6)) (q (w 0x1bcc45686df072a 0x1bac0bb808f0f36 0x10140a8852f0dc6 0x16fc20987030b92) (w 0x8ec29b85710b4e 0xf5428441778dfe 0x14e430284168477 0x1c1c22e890b0cae)))))) (q (q (q (q (q (w 0x104e0bb86ff080a 0xb24297c47b0841 0x1e6e10684e48b93 0x10e437181650dcd) (w 0x1bea456c2c9084a 0x150430588ad0866 0x10143cd84170c02 0x104c29281770dfe)) (q (w 0x14fc2e1479b8492 0x19ac2e1c2930a7f 0x23f61b4809c915b 0x104c3cd845b11da) (w 0x92405d80410cee 0x1bcc1c7809c8827 0x2ec02086770826 0x104e11784d4813b))) (q (q (w 0x105c30185370c82 0x1c0c0bb86ff080a 0x148427e479b813a 0x246e0a082929233) (w 0x247e117891d84ce 0x247c38588fd1231 0x104c32185390b82 0x116c22e87070dd6)) (q (w 0x92404e87030f36 0x2ec37f80410cee 0x1e6e29084fe813b 0xed248fc2671045) (w 0x23f4281492185fe 0x19dc22d845d0e0e 0x27405d86ff0082 0x1bfc20284169247)))) (q (q (q (w 0x2496457892302ee 0x249649285250e05 0x105a493c3690789 0x23f428046078c0e) (w 0x27449280410cee 0x104493409d8176 0x172437d48fd808a 0x22bc20b45c98866)) (q (w 0x249e37f8405124b 0x105a494c87d0df5 0x10140bb8707118e 0xd241b0492b8dfe) (w 0x24be11a84e4925b 0x276491809d1255 0x1014491c8af0fcd 0x27436f80990dde))) (q (q (w 0x24ae38186ff02ee 0x1bcc1a482b31021 0x264377892b0726 0x1014047809d0dbe) (w 0x1c1a04ec1770dfe 0x204622e890d0a4a 0x8ec38587ed1251 0x18042a0860b0cbe)) (q (w 0x2434262841708f2 0x20c04084df09c2 0x24360bb86ff080a 0x10841e584790a2d) (w 0x10142f0860b06f6 0x24a616485230dfe 0x14ec1e685e706f5 0x23841dc86110dee))))) (q (q (q (q (w 0x130c38384791232 0x18043f2845b08ba 0x1bec16489290a82 0x20429184e50866) (w 0x24340bb86ff0106 0x10cc25684c28a77 0x18422d881109b6 0x1bfc041808100c6)) (q (w 0x2436318860091c3 0x101429d88e1082e 0x1c1a29dc1770dfe 0xaa422e83730772) (w 0x171c30082e1082e 0xb24210860b0a82 0x11e437186fb005e 0x131c26184390866))) (q (q (w 0x24ae20280830102 0xae415180e50765 0x24ac23b83b906e6 0x10c02086770a46) (w 0x5dc37f805f008a 0x24ae1ca86df013a 0x1082498c3b90759 0xacc1af493388f2)) (q (w 0xd7a49bc349126b 0x24ac37b49398692 0x24a41a483510dde 0x18042a084330df6) (w 0x24ac1a886f69277 0x24ec3f386ef0a76 0x14ee0bb86ff080a 0x238420b88850b91)))) (q (q (q (w 0x1bfc202853b0e16 0x11e4260453b82ee 0x10c292850908ee 0x17260418081008a) (w 0x172426284790475 0x105c30085410cbe 0x20c04083d51022 0x1bfc29d8177080a)) (q (w 0x11a426148e18e16 0x24ae04180810922 0x24b249dc0a706f9 0x221c31f492d9032) (w 0x15042ea8934927b 0x1bcc1a4837d0bc2 0x8dc06b493f813e 0x1bbc1e5893e9283))) (q (q (w 0x250e0a083fc927f 0x17842a085f707f9 0x29c0a0837d128b 0x1b9c4a4c6df128f) (w 0x1bcc1a483cb046e 0xf224a5c4e70dde 0x1044a583f70a3e 0x252e031805f008a)) (q (w 0xff442ec85d0c85 0x2536117814109a6 0x33c10e808f1259 0x1f44a686df01aa) (w 0x1c0c49f83cb00fe 0x35637786f31296 0xd7a496c461007d 0x1ef6159837b0f7a)))))))) (q (q (q (q (q (q (q (w 0x1b8a49fc3490592 0x1954319494b82ca 0x17fc2d6494f8bc6 0x24ec48789518bd2) (w 0xd2436f86e70dd6 0x243e10e86ef0de6 0x225a4a9c93f0df5 0xd7c21685d50582)) (q (w 0xd2449f82b30df6 0x1384487823902e2 0x1bbc37980610d56 0x10c0d18458912f) (w 0x12844a9490f80c2 0x1394379853b121e 0x225e37788970a3e 0x243e20181690845))) (q (q (w 0x17842eb87d506f5 0x18fc32085410a6e 0x23ac26947d58692 0x225c38180090faa) (w 0x3541e586ab0cee 0xfc41d486ef0de6 0x1041e4805f00c6 0x18c02f83f7008a)) (q (w 0x11402083c881ab 0x150432f888a8fab 0x233646684d4912f 0xd7a4a9c4690959) (w 0x183a2eec6690bba 0x255e33289558c8a 0x19942d4c6450b51 0x2096412863292b3)))) (q (q (q (w 0x100c4adc1650845 0x257e4a186de92bb 0x133a4b0c8970bed 0x225c31f485d90ba) (w 0x116c20a4897899e 0x14dc2eb893492c7 0x14e4332850892cb 0x241c20d49678c1e)) (q (w 0xdd440884e302f6 0x130a0bdc405087a 0x10cc25682b312c6 0x18c030840502f6) (w 0x149421e80830102 0x180431f84cf0e06 0x197c33185410a6e 0x12b621984c482f7))) (q (q (w 0x204604180810a4a 0x20426284f70981 0x3c401f49698106 0x1f9c46c83650372) (w 0x151c20289130566 0x44402e85530a56 0x175c30185fb07fa 0x190432185370a72)) (q (w 0x1bec4088703099e 0x11e40ee848108f6 0x1cc0bd85090a1a 0x1bfc38586a70ce6) (w 0x175e432850882f7 0x11e426385250e06 0x11a4041808112d2 0x11a4259845092d7))))) (q (q (q (q (w 0xe4c44d496b92d6 0xff40a086df12db 0x17dc31f84cf0e06 0x25c613386ea92df) (w 0x25bc2a0865f0a1e 0x20c23484c308f2 0xea40bd896b0102 0x114020870b078a)) (q (w 0x1f5406a86ef0796 0x5ec1f183c482f7 0x356022804101aa 0x18402f82810a31) (w 0xe3c27184af02f7 0xf8c1e3852101aa 0x1b7a4b5c041008a 0x25be1b8894d0132))) (q (q (w 0x14dc30184150552 0x1c0c22d84d10c82 0x101406a83cb043a 0x25ac290892b0dfe) (w 0x10402283e3078e 0x249e0bb892692e7 0x1b7c4bac09901ad 0x1fc03e8973129a)) (q (w 0x25ac38189270796 0xf1c290892b08b6 0x354020804507c6 0x151c4968414924f) (w 0x154c29582d9068a 0x4e4373816b00ba 0xfec1fe8321027e 0x180c2fd84230842)))) (q (q (q (w 0x150429b85390c16 0x133c31f86410c86 0x102c353867300e6 0xe3c10284e68643) (w 0x1bec37f83210e06 0x1e6c2618479092e 0x204290892b124e 0xf1c06a83cb0106)) (q (w 0xc86020804507c6 0x108c12f84790a31 0x14ae2d2860b042a 0x204a29cc2c11265) (w 0x2640674547813e 0x17c1dc83f49027 0x17e21fac0d500c6 0x249e1fe84f1105a))) (q (q (w 0x130a496c8db09a1 0x224c27849338a4e 0x1b7c1c8897492d7 0x1fc03e821d0452) (w 0x25de12786ea92e7 0x1504328897989e2 0x1b9c385888b0cbe 0xfd61fa83cb0e0e)) (q (w 0x100c3d543218642 0x18c02f88d092f7 0x13b2468c32101aa 0x1bfa4bec5370ca6) (w 0x125c24886fb0816 0x1bfc24884c292ff 0x150432884ec9303 0x10944c1c60b0a83)))))) (q (q (q (q (q (w 0x1b8c0b284030592 0x10cc21c845b0df6 0x20c04084c50986 0x11742a049858e0e) (w 0x59421185418c16 0xe0444385f6930f 0x29c0a082c907fa 0x10e427183950dbe)) (q (w 0x1bec37f89870dc6 0x11e424b849112fe 0x1bfa4c2c707130a 0x2626383849111aa) (w 0x130c267845b11b5 0x2044c287031312 0x234438383cb0106 0x35419086f307ea))) (q (q (w 0x194c4bc40d58dce 0x88c26986410a6e 0x148c38183218dce 0x234438383f501aa) (w 0x11402083c681ab 0x14de1ca894887eb 0x1f411b839512e9 0x20bc27a48d180fe)) (q (w 0x2526248851c91b7 0x17f24bac8cf0dfd 0xe5446e45fd8bfe 0x19842fb895f0c7e) (w 0x1bcc04f837d0bc2 0x23763798351079a 0xe4402f86ab0169 0x218c1fe48dd91ba)))) (q (q (q (w 0x261623c84c290c7 0x178433085f71285 0x21b414584d89313 0x17dc31f866907fa) (w 0x17842f486610bfe 0x1bcc381835106fa 0xa2e1e88391072a 0x133a4c5c3d11285)) (q (w 0x17ec4c5498d8c86 0x262e36f898d0c8a 0x250a4c6c5fb1285 0x190c32285fb079a) (w 0x125c4bf88de931f 0xe3428b82c108f2 0x18bc308898f0de6 0x35429084cf0c8e))) (q (q (w 0x237e4c5870b0dbe 0x10824c5c1410801 0x179c4c7c62f0c22 0x25fc37d82c906f6) (w 0x1b9a4c8c479092e 0x14de1c786f30a6e 0x264e317861110e1 0x2656164837b0bce)) (q (w 0x1bcc1a883cd0a6d 0x237446f8703071e 0x15b444580ac8a6f 0x22c02e85590c52) (w 0xe8c1d2837b064e 0x195433085ef0bc2 0x1cc26b86410c7e 0x46428481dd0d4e))))) (q (q (q (q (w 0xd441e6881510da 0xe4437980bb0516 0x145a08cc3950e06 0x46438585211322) (w 0x8743798351079a 0x237429b80cd0722 0x1141e283c711fa 0x35403f807d0082)) (q (w 0x200426741198dee 0xc9e2ab805c8517 0x135e10b87cd0429 0x14de26789650c81) (w 0x24ec1368951042d 0x21c22abc0a70442 0x20641af48018592 0x99c28548198566))) (q (q (w 0x133c44f835e91bb 0x237e4a58422913f 0x173631785cd05c1 0x5f60b2802f02f9) (w 0x1bfa47ec52507e9 0x204423486fb08f6 0x20c04084790986 0x237e21c88de9297)) (q (w 0x18c4b48953098d 0x254e041808100c2 0x183c4a988df0dcd 0x100c28486650c8a) (w 0x4644a5885b0df6 0x1bdc1e8850511fa 0x23c428d48df87ea 0x35447e88df0e16)))) (q (q (q (w 0x130c23486fe91bf 0x20c040847908f6 0x175e1e885d711e3 0xb041c382c90de5) (w 0x191c31786110842 0x100c08c80d5099e 0x145c23c88df0e06 0x1bdc06a85d70e16)) (q (w 0x237c38186fb07ea 0x25c4475883a8baf 0x1bdc290870b07a2 0x175c46f870307ea) (w 0x182e3fb860a8baf 0x145a3fbc7c90bcd 0x23f629088eb892e 0x1b7c1be809f1025))) (q (q (w 0x1914330898d0bc2 0xf3426786430c7e 0x46403f807d06a2 0x178646f87030dee) (w 0xe1c16782b912dd 0x1c2c2f083d10de6 0x19dc02285d711fa 0xfd408c86f701aa)) (q (w 0x1141e288df0e06 0xacc16f41198082 0x175e4c9864687eb 0x145a2f0c2b306c9) (w 0x2d41c648138942 0x10407248df859e 0xc84383494b80be 0x254e24889748643))))))) (q (q (q (q (q (q (w 0x27c3738223042d 0x169421082c1071a 0x18fc31786610c22 0x11e44bf84cf0c8e) (w 0x146c28b86fb04be 0x354190852111fa 0x25960d184528b4b 0xed417f8469091e)) (q (w 0x18c02282cf1296 0x46406a80610086 0x23d44b286fe92d3 0x25be37d80610086) (w 0x25bc27b88f110e1 0x18bc32286110cca 0xb0426786470c86 0x88c40344f78df6))) (q (q (w 0x13dc23c880784da 0x13de2d289690e16 0x1ec22d7c5c50b5d 0xe3404f89710446) (w 0x1c2c37380d509ee 0x149a27bc6f30b4a 0xff2438c5a5099a 0x25cc1e4496f81e6)) (q (w 0x25c63738041008a 0x116c26184791139 0x1914329866509da 0x20432086430caa) (w 0x21c44b884d10106 0x169438587070dce 0x172a27bc6f309ee 0x211c10b45a58c8a)))) (q (q (q (w 0x234405a45cb8526 0x1bcc1c4805f0d56 0x1f5427b870301aa 0x1141c783c88c87) (w 0x13dc38186f30082 0x8dc05a46438c86 0xe24273805f0d56 0x35437984f70e06)) (q (w 0x21c64c786668fab 0x1c0c32185250fa9 0x19142b947d589ee 0xa944b482d48ae7) (w 0x1bcc32186ab00c6 0x25a64a583b48c87 0x190e08c80d50c86 0x190c1c6805f0169))) (q (q (w 0x1f541c986ab01aa 0x13de37984f70e06 0x13dc29d87ed11c1 0x181632286048a77) (w 0x1722321c52509c5 0x1726291870b07aa 0x19842fb88d112bd 0x1c2c1ea85c90cbe)) (q (w 0x190c27185230792 0x14ec27b8041008a 0x1e742ec453b8866 0x176632285d88b93) (w 0x10a2321c2fb12d1 0x18c169879d891e 0x35432183750d56 0x10cc29d811909ee))))) (q (q (q (q (w 0x19dc35580088a77 0x1aae0ad84248c87 0x198432f888d0dcd 0x259422d84ed0ca2) (w 0x11ec37f80610086 0x1bec23c87d90e16 0x1f5622d84ec8cbf 0x8ec38589530fb1)) (q (w 0x195432286530cca 0x197c210860d0c1e 0x1c1c37d84030592 0x194e29d84f701aa) (w 0x1bec15987bf1251 0x1bbc27b83490a76 0x197e08c86530772 0x1c2c3dfc3d5127d))) (q (q (w 0x1bbc27b853b0df6 0x14ee08c86530772 0x149429d892b0cbd 0x147c28b453b8ca6) (w 0x197e3e582148ca7 0x1bbc3f6c3490a6d 0x4641dc853b0e06 0x2314381411989ee)) (q (w 0x21d6344887491c3 0x24a600b801b06e5 0x140443a825b109a 0x253c1bd48759232) (w 0x40c42649538996 0x221420a4969802e 0xa8c17f48858842 0x1f1e3e3863692e3)))) (q (q (q (w 0x24ea2a9c64d0aa5 0xeca4a7c4cb129e 0x10143be497381f6 0x4b41c649758806) (w 0x2636369807092ff 0x8d4371817d0dcd 0x106c30186550b1e 0xe4c48381770dbe)) (q (w 0x1bec27284e3043a 0x10142918497095e 0x24640bd845b0dfe 0x148c1ba84f71256) (w 0xd1c18a84fc82f7 0x1f1c3f1417d896e 0xe3c1b744b78566 0x1cac25b872689ef))) (q (q (w 0x11cc1a3458f92ea 0xbfa301c4bf098a 0xd2c49a47c7854a 0x5c00d8370920f) (w 0x1f4a4c7c8bb126b 0xac43047d387d6 0xfb41c1842f10c3 0x23f442d84330a32)) (q (w 0x1f4c0bd8523092e 0xe341de87c691fb 0x4a409683af076a 0x223c459849f00e2) (w 0xdd41f1851b0a2e 0x1f1e3e9817b0a46 0x197e0b2865f0841 0xbc20a885105c1)))))) (q (q (q (q (q (w 0x1ce438788518566 0x1d7442887189167 0x25d42c788b30cbe 0x12bc272821d046a) (w 0xb82428c47908b6 0xacc017835f101a 0x1dcc38c872d0696 0x184c210480d8eba)) (q (w 0x197a2e7c5cf0bfe 0xb82459c70f043e 0x173e159802f0b9e 0x173c39c822b0cbd) (w 0x20943f145cf9166 0x173c39587270842 0x139421c8975101a 0xb04428879b040a))) (q (q (w 0x23f41c4838d0726 0x1f84447825f0f8e 0xfb428b8479025a 0x1f4c0bd80710a46) (w 0x197e21c892e8b9f 0xe2a16cc2d907f5 0x8442708237016a 0x41416c841d02a2)) (q (w 0x213408382c10a02 0xe3c4c747e388b6 0x203434487e2901b 0x109446c887509f6) (w 0x18bc30085f70c22 0x85429585ab0cc2 0x116c1e5806b04be 0x5f4261846912ea)))) (q (q (q (w 0x5ec28b87d30c06 0x173c0f1849f0a46 0x13ee10f816511fa 0x163c426825b1175) (w 0x14ae234845b0cfa 0x14aa2c7c6330995 0x180c0be84c309f6 0x1f1c2e7849f03c6)) (q (w 0x148c0bd87d311fa 0x22ec25b873889f7 0x1a0439e884d04b6 0x11a44ba845b09f6) (w 0x78c301817d0986 0x23f43e385cf093e 0x13ee291817b0fa6 0x96c45d84b70eb9))) (q (q (w 0x13ec34a8773109a 0x116c3e388fd12ea 0x180c0be84c308d2 0x127c291817b0fa6) (w 0x180c21c85cf03c6 0x5ec2e7849f03c6 0x148c40b87d30a46 0x8520bdc7d302f6)) (q (w 0x13ee10f817d84c2 0x184431785ab0d76 0x1244367840b0846 0x1acc0b2851908f2) (w 0x1b2c35b85230cbe 0x19c14088fd02f6 0x23020bdc17b00ca 0xc5c1a3452b8806))))) (q (q (q (q (w 0x173e1278750862f 0x14a301c52309c5 0x183a308c3c30782 0x25bc27846338fde) (w 0xe023e3c6570bf6 0x1f4e16484cf127a 0xa0e142806b0505 0x72407d87d700a5)) (q (w 0x1404142c3af075a 0x9dc12047e38772 0x191430784228fdf 0x203620184228c1f) (w 0x147240bc3510eb5 0x56c0c8482587c6 0x11ec284485183ea 0x22ce250851c90eb))) (q (q (w 0xa47ec89309dd 0x132420a4905920a 0xfc2fa854e925f 0x25be1ed850c8a9f) (w 0x76c10a498f84fe 0x154c02e499183ba 0x11ac23680528aa7 0x186632a861888d7)) (q (w 0x186a46dc8db09a5 0xf4441d461b8c5e 0x22f600d88bc9327 0xafa4b8c30d12e1) (w 0x6c15c42bf8036 0xaf600d82bc8573 0x50a0b9c02b02e5 0xa405c414380fe)))) (q (q (q (w 0x5c601581708173 0x2d205bc029016d 0xb43ed40b58052 0xce01380328fb7) (w 0x5120a3c07f028d 0x204101414580fe 0xd1e04183468407 0xaea01ac0270069)) (q (w 0xb416a42bb8036 0xb5e01682d685ab 0x24aa169c02d05a5 0xb441f492b8a42) (w 0xc5e0418316907f 0xc204ac00f0129 0x8c0b64031801a 0x2b601080ac82db))) (q (q (w 0x55a058c0210161 0x3c04b41578022 0x7ee03c81fa812f 0x237a057c021015d) (w 0x8c3d148df800e 0x1f3601087cc8f47 0x221245ac0071169 0x14c400148858806)) (q (w 0xe29980028a63 0xfa299c54d007d 0x154401f454b8a96 0x15362ac805c807f) (w 0x53a02ec55b00b9 0x18dc265414f8b02 0x156631a84ca8aa3 0x132a2adc6390995))))))))) (q (q (q (q (q (q (q (q (w 0x18bc0a744cb8c76 0x16062ff85e8829f 0x16e22bbc5c50aed 0x19842f645b98b8a) (w 0x16ce32a85b28b8b 0x163a2f4c6550bdd 0x19142ac458f8caa 0x159e32685668ab3)) (q (w 0x16122b0c64f0ac1 0x193c2ca45858c9e 0x174e32785d28b2b 0x15122f6c64f0c41) (w 0x18f42b145458c7a 0x15ae31e856a8ac7 0x14c22c3c63d0b0d 0x18a400145318c7a))) (q (q (w 0x14ce31485328007 0x1722a6c6290a99 0x16ec01f405d8bea 0xa60148008807f) (w 0x22034c0690011 0x7400445bb8cda 0x9e0138008803b 0x22015c02b0011)) (q (w 0x194004402d805a 0x19e033800880cb 0x222f7c6a90011 0x1aec00445f58d8e) (w 0x188635980088bff 0x22314c6cb0011 0x1b3c004462f8d5e 0x18de36d80088c6b)))) (q (q (q (w 0x2231cc6d30011 0x1adc004463b8dae 0x191635f80088c7b 0x1c2004c6c30011) (w 0x19c40384007800e 0x1d400f803080e3 0xce00a80328063 0x16ea01ac0150069)) (q (w 0x19bc00e45bb8016 0x9e00a8026803b 0x1c22f7c6750bdd 0x1a442fa40718cee) (w 0x17fe34285fe8beb 0x18a2310c67d0c41 0x19ec31746298d2a 0x18d634c86348c5f))) (q (q (w 0x18e231bc6a50c6d 0x1a8431d46398d3a 0x18f6340863c8c77 0x22322c6890c89) (w 0x5543f240098d1a 0x85442382908c9b 0x193e130821f02ca 0x195622881c308b1)) (q (w 0xdb2330c2fb054d 0xbec17983a90572 0xeec32a80528cdb 0xac21846718752) (w 0x5c1084691805a 0x13c072469d8032 0x1aa60de84528d43 0x35606a83b70ce1))))) (q (q (q (q (w 0x4161b8810506d9 0x19c608283c706d9 0x1abe115821f0e1d 0x1abc39182210e19) (w 0x8640a785aa8d67 0x10140ae81530336 0xd603e8034829f 0x114235bc12f0171)) (q (w 0xfba35dc4b3096a 0x1d1a1f7c3f300da 0xfce39a878312f6 0x105235fc2770a19) (w 0x222c39b46c3880a 0x1b2e22e84148d8f 0x1b0c3c446cf92ea 0x1b5e09580e48da7))) (q (q (w 0x1b4c36dc45d0f11 0x25ee133850c8da7 0x102c1bc46c78d8e 0xb4014838a86f3) (w 0x116432a81a2932f 0x266e03783351333 0x1d024cec46b08a1 0x89c386499f88ba)) (q (w 0x8c438749a18452 0xe024d0c9a10e46 0x93c14849a3814e 0xe2a4d3c261134b) (w 0x11524d4c3710542 0xf343bd49ab8342 0xf543b349ad8ee2 0x2524d6c9ad07a2)))) (q (q (q (w 0x163a4d7c79f0ac2 0x1d724d8c6410806 0xad41af49b38806 0x26de2c78662936b) (w 0x15ac19349b98d7e 0x1bdc00385f49377 0x1ec03b83fe8def 0x26fe1308746937b)) (q (w 0x13924e0c0e10f69 0x9e42aa49c38866 0x9dc10b49c584f6 0x27262b1857c938f) (w 0x15524e5c21f0429 0x16a410a49cd8686 0x274629f866a939f 0xd641ab80df0f41))) (q (q (w 0x27560b2837893a7 0x238c4ebc34507f5 0x276e19f83fa93b3 0x57e0b1815f0f41) (w 0x103c4eec3570b1d 0x1be4364855493bf 0x278e1c784e293c3 0x279626888050d7d)) (q (w 0xfe233803f0c49 0x20ee133822d1075 0x1f824f3c3590a61 0x1ee24f4c3cb013e) (w 0xd7a4f5c34d069e 0x10624f6c2b30bb2 0x19aa4f7c4c906ba 0xa8c4b949f18b72)))))) (q (q (q (q (q (w 0xdcc18d82b900a6 0x25ce0e483b91252 0x1f5c4f9c6d70765 0x1f8c4b9810300a6) (w 0x140427e81c91252 0xcd44b847d78772 0x25ce23884fe8fc7 0xa16280828509f9)) (q (w 0xaa4fac02f05c9 0x4fc1fe49f7800e 0x27ee053870c93f3 0x15624fec34906f9) (w 0x1daa207c34d081e 0x16640cf49ff880a 0x176449b459981c6 0x216642c83fa9403))) (q (q (w 0x85c4c889bb015d 0x26ec04582409377 0xd34156835e9407 0x238c15a8364855b) (w 0xa7c2c74a058aa6 0x281e06c83ae853f 0x1dc2504c4050f09 0x27c4104a0b8692)) (q (w 0x198c10b850d1043 0xab44714a0d8b4e 0x283e2a983270a62 0x28461a6834f1209) (w 0x24447182ad1209 0x284446642ad8126 0xab62a9879f055a 0xb82509c4030fcd)))) (q (q (q (w 0x24c0634a158566 0x21661ec8858942f 0x38a222c445033d 0x22c1be4a198afe) (w 0x20f40614a1b86aa 0x1c52007c00f001a 0x1e7a061c38f072a 0xd0c1ff483d8686)) (q (w 0x287e23d877e943b 0xe041bd808d0159 0x28861ca84e6815b 0x45608a808b01c5) (w 0xd1a48dc24f1235 0x20b441b4a238616 0x1ece0b287b2944b 0x289e128846509dd))) (q (q (w 0x1932514c2671235 0x9e43cf4a2b88ca 0x6bc11f4a2d84f6 0x114a0d7c25109de) (w 0xb9c2284251832a 0x28c609583b2945f 0xe92519c02f05c1 0x28c41d64a3581ba)) (q (w 0x28de15082b89463 0x163a51cc34906f5 0x221c2e34a3b86a2 0x28fe1a9837a947b) (w 0x1214163887110f1 0x197429f891a858f 0x290641685a690e3 0x2ba521c39106dd))))) (q (q (q (q (w 0xb0c51f4a45810a 0x15162a2854a947f 0x152409c81f70f3d 0x292618682b8948f) (w 0x2144664a4b8546 0x293610b89bb069e 0x293e1158141052d 0x27662fd87c713b1)) (q (w 0x28a2129c25309e1 0x10cc2744a518456 0x1084264837a94a7 0x163a52bc2c914ab) (w 0x841bf4a598816 0x10143184a5b804a 0x25542f28a5694bb 0x29861a4872694bf))) (q (q (w 0xe8a531c5b90cb9 0x67a532c6510b8a 0x163a533c14b0356 0x1d41724a6986a6) (w 0xce441f4a6b80f6 0x123c215483f8716 0x29be003802894db 0xb0e1a982c306fd)) (q (w 0x29c610b81d90431 0x29ce194811d0f3d 0x1e8a53ac1270169 0x85420680a10146) (w 0x29de3d78631042e 0x55a53cc38f070d 0x10522c4c54f0b12 0x5340ce490d921a)))) (q (q (q (w 0x163c2d3419d83aa 0x96412d805283ab 0xb2c16687a094f7 0x314146821a94fb) (w 0x164c2bb85af02fe 0xbc47f85e70bd6 0xa360b280a70592 0x11da3fbc7f70849)) (q (w 0x13d253fc04f009a 0x1eea27ac46504aa 0x2a0634e85010a76 0x332541c3d50d8d) (w 0x7c4140812d0246 0x332542c6530a36 0x2a1435b83e90286 0x17544018a830d4a))) (q (q (w 0x1a34159834906be 0x5c34484e70726 0xef429d8053002a 0x8dc540825b0772) (w 0x2a260928142950f 0xe4c35b8a8b819a 0x139c00b8015150a 0x29c2e54a858a3e)) (q (w 0xb522e5c1410442 0x172c004838d084e 0x7c4140806d025a 0x139400286530a36) (w 0x1a1413082490a3e 0x17d2213c6810d3a 0x27f41a886450fae 0x85c2d685811276))))))) (q (q (q (q (q (q (w 0x172e33b8005014e 0xf2c2e5817b0011 0x141308221084e 0x109e28f86850d02) (w 0x17fa33bc38f1269 0x142d7821704c2 0x109c3174a8d8442 0x11c0028205150a)) (q (w 0x2a1628f8501084f 0xff2547c3350765 0x27f404f80cd026a 0x199433485e50bfa) (w 0x5c00a82370d8e 0xd241ea85570cf6 0x1a3449486890d02 0x1942494ca850d4a))) (q (q (w 0x20dc2ff4a858c62 0x2a42549c0051523 0x140538a8d0cba 0x2a5612e869c951b) (w 0x19ec0248047046e 0x18ec3468681151a 0xed2494c0051252 0x127417f80710252)) (q (w 0x1f64447851b093e 0x2a52546c0050096 0x57a54ac049008e 0x2a520afc425014a) (w 0xed254ac4e109d6 0x2a661998a9781ca 0x10a4169806d07ce 0x2a6e0238005092e)))) (q (q (q (w 0xb4c03683391531 0x2a6602380050852 0x13b422e848f0c69 0x11e411d8663105a) (w 0x1454d86a51532 0x8d40c74a998d1a 0x10940ad81650cfa 0x1a044d185e70f92)) (q (w 0x2a6e20180150032 0x196c54ec5fd1285 0x18a41648a9a953f 0xe543178a951532) (w 0xf1c1e48935000a 0x24a4023804b09d6 0x148c5464a958d1a 0xf2c1ea86a5151b))) (q (q (w 0x12c27583c7152a 0x2a56494868d008e 0xf343528a8d0be9 0x2a6600283cb07aa) (w 0xe54317898911ad 0x17d41e28351126a 0x140258629151a 0x194c24b8a99008e)) (q (w 0x262603782808ca7 0x8742e54a8d8262 0x109c5438a810c5e 0x4c454683f10d02) (w 0x147c54c804904be 0x1454a863b0ca6 0x254a213c68d1252 0x2a061a485cb8592))))) (q (q (q (q (w 0xee434c86890816 0x2a6403883f1094e 0x147c2138519067a 0x24a454a863b0ca6) (w 0x2a3634680050c52 0xfa42fa83511329 0x194c54c8629151a 0x146423c868d1252)) (q (w 0x2a5431d851f084e 0x109c28c8497000a 0x1454a863b0a3e 0x194e2508518884f) (w 0x1a024cac049150d 0x265431785578aae 0x11c1e28a99000a 0x149434483490096))) (q (q (w 0x18bc1a88556932b 0xee449a83950bea 0x18ec54c8929132a 0x109c3528005152a) (w 0x2cc0a144278d1a 0x542abc0d701a6 0x2a4a494c047002e 0x18ec3528a0d105a)) (q (w 0x1410e85250a46 0x138c340868504c2 0xcfc4c24995884e 0xb94211845b03ea) (w 0x229c3e4841502fe 0x169c2d5884f0b26 0x26162018165042a 0x18a4543c02f0566)))) (q (q (q (w 0x1a244ca84dd0866 0x18bc10e84270cee 0x1411a8621046e 0x1376340868504c2) (w 0x10a4216849b02e1 0x125c3d286a4932b 0x7841014a8d88f2 0x200c54684c50856)) (q (w 0x265416082e10b8e 0x261434a88a5068e 0x98410e80490096 0xbc26f86810d0a) (w 0x8d431082370c5e 0x1a2427082b3000a 0x137621384dd0cee 0x27ac26fc58302ad))) (q (q (w 0x18bc1128a8689c3 0x10cc1c986210c52 0x1427284e70cbe 0x1a0421386770d12) (w 0x149412e458389ba 0x1c233bc049008e 0x146c24f849d07da 0x97c13b86a50a32)) (q (w 0x137434e86770b06 0x109e21386850d02 0x3341a8894f0c5d 0x4bc205868d0bea) (w 0x1a641f683e9024a 0x12441e5862900e2 0x146c24b849f093a 0x97c13b86a50a32)))))) (q (q (q (q (q (w 0x1a140028017002a 0x8a43d844dd8d02 0x142138639014e 0x8a4545867a8453) (w 0x11c00b80150d6e 0x8a634684dd0d02 0x66c0cc80e114f9 0x160411f824106fe)) (q (w 0x85c2d385ad0b66 0x88c3178351014e 0x4a41da80cd0bea 0xbfc0858123025a) (w 0x124431480710d32 0x145c24b849f093a 0x12c34682290a36 0x19bc00b80150016))) (q (q (w 0x1a7412486850cea 0x1421386390d02 0xb541c640e189ba 0x1274038812d0247) (w 0x146c28b8497093e 0x104a114c0e1000a 0x50414985c1108a 0x1421386390b07)) (q (w 0x3341c289288cef 0x2a2411186770cf6 0x5c00a80e10452 0x1a0434e8249008e) (w 0x137400284270c72 0x18e444b868081c3 0x17d2114c005084e 0x141b983b907a2)))) (q (q (q (w 0x283a1c2c01b002e 0x53404580eb0352 0xa4c148811703ae 0x142c4208215042e) (w 0x1ebc29f87ef047e 0x192c40585b31006 0x2c26986410c7e 0x18e411186750cde)) (q (w 0x1a24075c005084e 0x1a9412e8229070a 0x1a0412484dd01c2 0x124023869d0d0a) (w 0x109c26786388093 0x4442aa40e1800a 0x109c26986388453 0x10441af44dd800a))) (q (q (w 0x13b4208c80b0b1e 0xd443cc4677905a 0x1a3451d85f48d2b 0x1ec600283ed07d2) (w 0x85c34680a914f9 0x1a041c6890f02d6 0x1ec428d825f025a 0x1ebc21184210582)) (q (w 0x1904323863f0f92 0x1a64205810b09a2 0x1274248862900e2 0x19bc0058497093e) (w 0x1421386390cea 0x1c623c8049043a 0x18fc40188dd0bfd 0x1403886a508f2))))) (q (q (q (q (w 0x14213863909a2 0x1372038c049043a 0x1a0226ec049043a 0x1a6610e815b11f2) (w 0x8cc00281410c5d 0x19f40c681f5052e 0x64136821502ca 0x192c29f821d002a)) (q (w 0x1ebc34c842b0c52 0x1c402484dd0c7e 0x56002863d000a 0x18bc0b48a1114ed) (w 0x2c21a82330c52 0x87433a866f000a 0x12245088a5c8033 0x64310816502ba))) (q (q (w 0x85433780050016 0x6610e87af1322 0x19141c288370c75 0x1e7c29a862d0032) (w 0x1e94420811b1322 0x9b410b86850d8e 0x19d433780150d02 0x1ebc4018641105a)) (q (w 0x87400284dd0c7e 0xee41b940158092 0xd441a485f50c8a 0x5e00d8017000a) (w 0x18a40b5816914f9 0x5c1bd82c10862 0x2c34680a90156 0xf2c00286750cde)))) (q (q (q (w 0x56c10b88870a2e 0x87412f87af042a 0x5435285190d02 0x19ea00bc04900e2) (w 0xf144a689350722 0x5c1f182050a02 0x109c31c80470096 0x1a9428b83cb000a)) (q (w 0x560248071002a 0x18fc00a8a930c75 0x1374320882d000a 0x5e548863a802b) (w 0x20b400a80050a42 0xff200ac0e10c82 0x141c0ee87c70452 0x143433a866f0016))) (q (q (w 0x142a00cc8590a12 0x264200dc27d1322 0x1a742858681043a 0x94c2a489c50f3e) (w 0x216400c83db0d0a 0x13b412481bb08c6 0x200c3d785fd09e2 0x18fc3248845105a)) (q (w 0x19d4337800b0c82 0x18e426780150d4a 0x18f200cc005084e 0x109c31c80478446) (w 0xe143634049800a 0x18fc40180150d4a 0x6431d804909a6 0x6600284270c72)))))))) (q (q (q (q (q (q (q (w 0x10240a489ef0c61 0x92c12682ad140a 0x8540758a4d1322 0x213c33a866f0016) (w 0x6434486411016 0x99c28683db10da 0x54352880311ba 0x18e4269863f0f5e)) (q (w 0x18f40028049084e 0x200c00a86a510b2 0x134c32485fd0c7e 0x1421386390092) (w 0x13ba002c0050bfe 0x4e41fe400b849e 0x6613d896e802b 0x1e62024c6310c7d))) (q (q (w 0x16bc10c404b880a 0x38646184f080e3 0x13b2075c45d11b5 0x28c10b422988c6) (w 0x46c286427b84fe 0x154a13fc27f042e 0x5c421842ad8902 0xf16508879e870b)) (q (w 0x1e4a213c3cd1275 0x48405c44dd905e 0x19be1e585168243 0xc233ac3290841) (w 0x2a241c445458a8a 0x20ac2df467b819e 0x1a06292885a8cfb 0xa42342c34f0b1d)))) (q (q (q (w 0x16fa344c1d903a2 0x12cc28d468d905a 0x44c28646998a3a 0xcf4228469d8222) (w 0x11423ccc3ad0d4b 0x14323d8c2f90926 0x9c42aa43dd87ba 0x20ae23d850a8f8f)) (q (w 0x208a417c25709e1 0x225e267863f1006 0x22961a883cd11ad 0x24a61a883cd06f5) (w 0x1ed249ac0a70181 0x1ed60aa815382a6 0x54e3f2864d02a5 0xdfe1bf832906f9))) (q (q (w 0x210a326c4a10861 0x392421c6650446 0x8bc2c1494f81f6 0x141c789968b07) (w 0x264602484ce92df 0xc6c15c4995880a 0x11c600284708637 0x1eea029c00500a5)) (q (w 0x1442647bb800a 0x22ee00288ba909b 0x1842235c00508d5 0x143484611800a) (w 0xb6002802c8d23 0xaa4cbc005132d 0x14034402b800a 0xa6002802880d3))))) (q (q (q (q (w 0x352032c00500c9 0x144ce40d5800a 0x19e0028066933b 0xa124f7c00513ed) (w 0x144b94285800a 0x27de0028a6e92e7 0x1da2002c00514f5 0x29c38c4a4d8f82)) (q (w 0x293410a821702ca 0x1b7c003862e94bb 0x29be54783ae8c5f 0x4e00980110839) (w 0x10c420ec43502e1 0x1a444cc82a50852 0x1d540be874494ef 0x90c2dc861c94f7))) (q (q (w 0x101423081970896 0x1b9c003863c8897 0xd0c07985548b73 0x18764eb83fb07fa) (w 0x10aa488c4631221 0x2a1e21a8a7d82de 0x14a4f3c35713cd 0xdb2545c31d020e)) (q (w 0x221c52a4a8d871e 0xd540af4a558fd2 0xe0424284c906a6 0x1fa44438a5506f6) (w 0x2a3e21b880882bf 0x1cda524c7971491 0xa942284a93849e 0x2a6604c836e952b)))) (q (q (q (w 0x130254dc34911ad 0x26dc1ee4aa188b6 0x11744c043dd86a2 0x2606041808108b6) (w 0x259a551c68d0525 0x2641cd4aa587aa 0x2aa622e8416954f 0x2aae26787cf0831)) (q (w 0xff2556c1b50521 0x116c48c4aaf826e 0x2ace17d83ac9563 0xa4255ac26d0f85) (w 0x252c1d74ab784aa 0x2ae617d86429297 0x171a55dc4870a15 0x195a2e3c2c902be))) (q (q (w 0x125c2564abd93da 0x227a256c0830102 0x88c10d4abf8692 0x1f0c4a889a29583) (w 0x2274373495187aa 0x20241c9895e9587 0x274066495f8872 0x27c40482350f3a)) (q (w 0xdec1be86df0582 0x1fc03e83491276 0x1f0a1bec5e50872 0x2b1646886df0442) (w 0xf4437b853b1295 0x18402f80630796 0x2b141be86ee958f 0x6440b9895f0de6)))))) (q (q (q (q (q (w 0x16a42fe8ac7046a 0x1f403086650cd2 0x10e4373826d0102 0x257e23484fc86fb) (w 0x1b9c136837d0a15 0x205640a8ac286fb 0x1b9c1be87030446 0x10d447d842a86fb)) (q (w 0x2b0e15282d491f7 0x1142562c3d11115 0x1bdc2348ab99572 0x18403186e7158a) (w 0x95c4714ac780be 0x263c2a9883104aa 0x1bfc56387071222 0x100c242848708f6))) (q (q (w 0x1cc33988fb0df6 0x1ebc320884f0d4e 0x88c268863f1006 0x1ce373837d08f2) (w 0x5ca339c8951589 0x11dc11a819114ee 0x10e426284c10a4a 0xdf423c80730e06)) (q (w 0x1f40308043008a 0xeb2039c0830102 0x14ec02082fb13e6 0x59430740418c86) (w 0x142c37d86650806 0x252a1bec479091e 0x1bda307c88b0796 0x18403186730082)))) (q (q (q (w 0x106373845b00be 0x11dc020892d0e05 0x87c021804508b6 0x1c1c37380730dc6) (w 0x9b41be8ab88083 0x1bdc03986e30082 0x18c37387070ce6 0x149a022c05f00c2)) (q (w 0x130426186fb0866 0x20c040847908f6 0x25dc27744778a0a 0x11dc2858663105a) (w 0x1b9c13680450dfe 0x23e2022c0410e0e 0x2b0c1c344778b52 0x1bdc37983cb075a))) (q (q (w 0x1994562888d1116 0x10cc37d816508ee 0x130c29384db0a76 0x117437f837d0982) (w 0x18c3838041008a 0x20c040806100be 0x1b8c10f826d0a0a 0x1bda020c6e700e6)) (q (w 0x1840318ac50c1e 0x1b9c020811900be 0x1c0c23c8810808b 0x114332884509a2) (w 0x1b9c03986e3043e 0x1494478437d8082 0x11dc1be86fa88ef 0x199442284d10e06))))) (q (q (q (q (w 0x1cc371821f008a 0x181a022c0410dce 0x5dc37f845b080a 0x1494340848f098e) (w 0x20c04088110866 0x11402086e704da 0x59431984228083 0x1c0a0bbc26d0806)) (q (w 0x5dc37d8041102a 0x1cc371821f008a 0x8b426840418dce 0x1ce1e88508808b) (w 0xdf61ed82710a19 0x7ea23bc3d91439 0xc2420041b38366 0x183e1ca8a528c0f))) (q (q (w 0x143a319c92f06bd 0x2554355450f92ae 0x100c42784148ce7 0x2741b946a78c82) (w 0x142c0ec880c8d57 0x162c0b64811890e 0x10240a484168b17 0x268c1fc80c4902b)) (q (w 0x148c2564895814e 0x1bcc1678642895b 0x221c42482e3112a 0x191c31f8649114e) (w 0xb04017823109aa 0x10d437183850dce 0x20c0408061098a 0x1c2c2568703092e)))) (q (q (q (w 0x25e438340818082 0x1364320882d0a42 0x1c2c2568703045e 0xdb2040c0810082) (w 0x88437340838d56 0x24e41c386f28463 0xf2c1598ac3073a 0x231422d8451129a)) (q (w 0x20b446786ff0922 0x1c0c26786411016 0x2ec020870b00c6 0x2362031c6ef0102) (w 0x1c1c03185231302 0x1bec20180410e16 0x2362031c6ef0102 0x20437d84031562))) (q (q (w 0x1bbc020870b00c6 0x20a031c0630232 0x116c256c4150552 0x464495852109fa) (w 0x1bec20180410e16 0x12b2355c0630102 0x18c04086fb0806 0x1aac38386ff08ba)) (q (w 0x117429d88e080c7 0x1aac38386ff00c6 0x10c22d896480c7 0x1c2c031849100c2) (w 0x2a8c27740438082 0x1b9c127822104c2 0x10c031c1410dd6 0x1c0a021c6ab0e0e))))))) (q (q (q (q (q (q (w 0x10438584cf0a46 0x20602187c50c8e 0x504149852d0dd5 0x14fc28082490462) (w 0x46404080430c12 0x1044c0870a8087 0x10c38380630463 0x20c37740438102)) (q (w 0x116c20a88d90552 0x1bfc202811909fa 0x24ac2678641109e 0x18e38180410e16) (w 0x206405884f0c65 0x18c38382311189 0x23c10840638e06 0x148419087028107))) (q (q (w 0x18e020870b00c6 0xe4c05c411991de 0x1f402f80cd01ae 0x1b7c031823700fe) (w 0xa944cc405f8086 0x100c37d84a10c9a 0xd8c2ed87c5082a 0x27437983490566)) (q (w 0x190c020870b0726 0x1b7c03188d10dde 0x4640b8808f0086 0x186030805f0416) (w 0x1b7c03085231135 0x10438580630086 0x1c1c29182308087 0x824021845b0a06)))) (q (q (q (w 0x14ec020870b00be 0x100c465404180c6 0x17e03886148087 0x240a030c3d910f1) (w 0x9dc10a40638272 0x1f6020886080e3 0x1fe02080070d21 0x27602080070c51)) (q (w 0x68a08cc3331585 0x94539420b83ce 0xc8624d8a868463 0x266a256c40b0a5d) (w 0x1a4c4f0452d867a 0xa3610f828c8a5f 0x14a29dc0110f69 0x1b3a304c04101f2))) (q (q (w 0x88455a4629887a 0x1174248876a8c67 0x1a4602089ee8c87 0x78c0c841ef83de) (w 0x104003863a8323 0xfac25285168d57 0x3f418c83c8894b 0x1b3e45e83b5075a)) (q (w 0x27da36fc4030829 0x98448d46e38082 0x1341e446e78442 0xeb407e80e48793) (w 0x2a1427646eb876a 0x1bce18782fe8ddf 0x1b2a37dc2fb05a5 0x11ec0bb46cb880a))))) (q (q (q (q (w 0x1c0e416800a8dff 0x2c383c89312f5 0xb2423d88848e17 0x163c33185108f6b) (w 0x225620288c890c3 0x232646e88930015 0x288a465c1bd0405 0xcfc25e432f865e)) (q (w 0xd2402448d188b6 0x127428b404989aa 0x23865128640893b 0x23be0b2816902ad) (w 0x133a478c24f01d5 0x4a41d748fb9362 0x100c46c49038262 0x24be09380e49257))) (q (q (w 0xbf24a5c34b0a6d 0x25ca17ec333054a 0x1041de83bf000a 0x25de0f481a292cb) (w 0x25e6130822309ad 0x260602080070bfd 0x115c22881eb0345 0x26661db83b28347)) (q (w 0x1d0a4cdc9571019 0x3f449749b1899e 0xed43fe83ad13c3 0x1c3104337866e) (w 0xbc41d649ef8082 0x27ce02080530f76 0x11c6020847108a5 0x27de514868d0015)))) (q (q (q (w 0x71e0e481c70421 0x88c50ec8e109a1 0x29de22e804294e7 0x1041f383e91319) (w 0x2636020898c950f 0xc9a551c4051551 0xdba06dc54b01b6 0x2aa604c81018202)) (q (w 0x14a558c39106e1 0x2ad602083bb076e 0x21143c9897b0e8d 0x2ae632888030cae) (w 0x10ba561c46908a9 0x1043488007005a 0xd341a787a2958f 0x14e02080529593))) (q (q (w 0xca3edc0410fb5 0x1043dd40338082 0x2136020884c8f77 0x25a245dc0411175) (w 0x10423549698082 0x1846020861088d7 0x2672003c041000d 0x1043eb499d8082)) (q (w 0xa1602082848faf 0x124b9c04112e5 0x10454540058082 0x2a2e40288dc8083) (w 0x198c565c5b30fdd 0x87c0ae88f8959b 0x2ab60dd8aac959f 0x22fe2858841117d)))))) (q (q (q (q (w 0x13f4568c4730009 0x259c1bc4ad38a02 0xf04002496788f6 0x2b4456ac4ff09fa) (w 0x88c3874ad79176 0x12d40e54ad9845e 0x120c1564adb8976 0x254e1a48952855b)) (q (w 0x2b7624a81ff0981 0x19f6127867d1235 0x22058c0850161 0xb3c0164009800e) (w 0x2b8617d81a295bf 0x131425e81c50405 0x4ee09d8a16838b 0x60648081f90301))) (q (q (w 0x130a50bc0070c6d 0xb3c2184ae383c6 0x23a624f88e895cb 0x2b5a531ca630481) (w 0x2b7c2144ae78a42 0x2bae0f6817095d3 0x2ac24e0c0dd1381 0x5042a24ab18132)) (q (w 0x5641084545827e 0xc64308800515db 0xe44558809906de 0x2bc61c88a9895df) (w 0x1d9a579c08f01ad 0x2bd649c835f0696 0x29be53789710765 0x2bde12c847509fd)))) (q (w 0x4dc1fe811b0189 0x9cc13a879e826f 0x9d6305880c84e7 0xd2416f87f30ab5) (w 0x55b8592 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(2,16980213949),(3,113262785314974),(4,963883581633183830),(5,208915598770235),(7,153935386189829),(9,23891640325),(10,23623090207),(11,25503432898),(12,210015244214303),(13,14094708658021329199151),(14,1589255),(19,1589385),(20,1589399),(21,1589415),(22,1630402),(24,145138219417609),(25,1245321),(26,1376393),(31,307042076882410848209233641476),(32,130306960498860),(33,68726725337173),(34,25233924137),(35,13020110905),(36,544989436820758584),(37,66527634800696),(41,13691617436),(46,14942214005766452543494),(47,1616823056242884630),(48,210015244574799),(49,193141617416390632146481496068),(50,1589407),(51,1589423),(52,1695938),(56,11437553315291949621286),(57,210015244632155),(62,113262516822174),(63,1071983718733037726),(64,229255422844996),(65,103366442385429),(74,1243008891927830546),(75,1243039678521843730),(78,1035941175671111782),(86,846835010684043062270151082008),(87,10256777031044749778962),(88,10256777044239291965461),(90,10604445847),(91,14362542231),(92,14362591383),(97,1121515618521759768),(106,8781708647608557986005),(109,65798368007487139863547262943834980356),(112,8389599292),(117,563016481055932472),(128,972894628306198676),(130,118761551593629),(138,1270064574820999191),(140,15436701895),(144,14362615959),(145,8486502191234995994774),(155,12987768866575594233864),(157,10330559518033947336712),(161,10805821596),(162,10805821592),(163,10805805208),(167,32340942642723846604742678),(169,484580037162635844347011856612615077806084),(171,1315075283132653602),(175,562167573737144375381204210022444532023300),(182,10846928735012546469922),(184,11678318759),(185,15436464295),(187,572017632728244265),(189,140204713124055),(190,1396148323836420134),(192,96724986320915936273833992),(200,70124745022643199228035208),(206,1342104577746755623),(209,129758144315564),(215,14020939695025891532845),(217,1369127825113989160),(226,9445804950007913496744),(227,130304477339796),(234,20871659602),(247,131405465313438),(253,1369121227842879528),(257,97318457409704),(261,11544125607),(276,25502392397),(280,14462675234789779685392),(285,210015244632151),(296,130857723322411),(297,208915598368797),(313,118477608298068373619736582),(314,544996034964029478),(317,11437553313642614874137),(319,14094708658021329199135),(321,2080959),(322,1153060607727730907),(325,544996034964373574),(326,3800421137435416928281),(327,153934379556884),(335,229253677883459),(342,117572721930475793989894150),(348,13691822274),(349,14228693186),(350,116561924366530),(351,14228750533),(353,188022327369750),(355,572013784102322255),(361,117661570228418),(362,126457663250626),(363,126458200178887),(364,193520355303493),(365,206716306530329),(382,119860459299015),(386,7343049350197241128486661276581930),(395,15906513102),(397,15906414786),(400,15503581353),(403,14610172612439680614406),(407,1712331),(411,77077839544019371282784454),(419,14027440332),(444,1612358492768493606),(446,25636626463),(447,1540278906820091926),(450,1071983718196166824),(482,1724210337932664095240080878256132),(484,1135028616360984749),(494,572011034853433406),(503,139652943790294),(505,13209012797536503578694),(506,180325611864134),(519,231454378991683),(520,229255489953874),(521,25233924121),(526,128108608209063),(531,12617982821817683206169),(546,90069069184355891866329122),(549,32341496072070405642625050),(565,15906726044),(568,1139541563380416668),(571,193522569961504),(590,140754602934479),(594,1153061708111732943),(598,1612358492768493638),(603,59380205314133),(613,28991832146),(619,421967250557172199599835668075926960259076),(622,25569468471),(623,1747420847360221218),(624,210474893512765293103008497668),(634,25502392365),(635,1121517267924459668),(637,1396148323769196582),(647,1616862092597116990),(660,3121509),(661,59380540809298),(662,15772410063),(663,569483248557709473859642834972),(664,14647012050793696116740),(665,14794631044877875544068),(666,15089787958356128956422),(667,8120868946),(668,1612420071593664610),(669,188186834760201105790816354310),(670,196271215042620),(671,3547457),(672,24093106283),(674,22971214066318568870453252),(675,118761684787223),(676,14499483139698522718212),(677,14610163604140780027908),(678,14794640053176776130566),(679,14942204997467551956996),(680,28454961234),(681,14351918195407746891782),(682,1582216129875072045039775274549252),(683,65289927187889774153334920),(684,28253634642),(685,3800470679782110658628),(686,22817710085),(688,3219733),(689,3252501),(691,3186967),(693,3252503),(695,2547993),(697,3449113),(698,4612172466017593229372),(699,3547417),(700,3186971),(701,3219739),(704,3514711),(705,66524614721561),(706,3219749),(707,3252517),(708,188180185631299740482142339076),(709,1338772745269375909803418336673796),(710,3252519),(711,27985199186),(712,3449129),(713,3481897),(714,3219755),(716,17614096474918247351157474233877225490),(722,3449161),(724,3449143),(727,3547447),(728,3383611),(729,3416379),(732,113261375897654),(733,1589253),(737,1950092727538876448),(738,3383643),(739,54667077447718390094780317224920989700),(740,22885146732),(741,463924643997868114),(742,233650919079944),(743,128651249926205),(744,3187019),(745,3219787),(747,207265324654662),(748,3449173),(750,210562181644356),(752,22817710100),(754,3449175),(756,3416411),(758,3219821),(759,1589265),(760,1396148323836420118),(762,14631321690),(766,3514721),(767,1589306),(769,140204444549336),(770,3449189),(771,193521361985568),(772,112161730027669),(775,1121523315103957145),(776,139103053717676),(779,3121515),(780,3416427),(781,3481963),(782,7139640931650589688473867033559044),(784,13020495912),(788,1603407919570575428),(791,927837191354384408),(792,27716763730),(793,1396185709312139289),(794,15705063530),(795,17047240830),(796,16644587640),(797,16913023100),(798,1589302),(801,9408915955558946545750),(802,14228668500),(806,1148547113099509926),(807,3800299527601094262825),(809,1153061708111863998),(810,130857655943341),(815,17181909161),(816,1058466322244468931),(822,8670974137771413381323),(823,140754603065439),(824,9298140916629932441796),(825,1896107259256913990),(826,13208364209366475989071),(827,229256563695698),(829,65289927061787335118192776),(830,562984042241654809),(832,139104932913368),(834,229254751756307),(836,1441184869865873447),(838,3121473),(840,113261375971486),(842,544989437089210424),(844,140203370725566),(846,210015244001311),(848,13758611611),(850,1062978719642673354),(851,207265190436932),(852,1071986469458288813),(853,1135020367473262716),(855,10201014313),(857,11275534393),(859,14967029911),(861,141303016661194),(863,1720444882952609847),(865,195720318378052),(867,25636626526),(869,195721459228740),(871,1135029166586626245),(873,13135225823437870047300),(875,14966554779),(877,1144042956669296749),(879,195720318345284),(881,113261375897751),(883,1441220604195168281),(885,122060489179294),(887,68726725296210),(889,1053963822665654466),(891,981897980142665818),(893,8670956120623453659335),(895,572015983460802601),(897,229256563884091),(899,209465488687163),(901,572025879401316411),(968,92367097372726),(969,25233924151),(970,118761551593625),(971,1071986469458452675),(972,8707921669664318021834),(973,140204713017532),(974,129208187412678),(975,14462598659850004201478),(976,1582191371073917402547305542893572),(977,2089281327771555914135819929124868),(978,1720444884026351671),(979,1148538865957069002),(980,1148547112361484495),(981,13208332681418425950249),(982,2809977),(983,3383607),(984,129758144454863),(985,4464575970687949660201),(986,4685959442312767135812),(987,1062978719374139562),(988,14351864145614343290884),(989,139103053766828),(990,423386199433560134),(991,69825901289557),(992,11437445230550160171049),(993,11437373172956122243097),(994,3481957),(995,21103076649220552562976365720838914052),(996,3481959),(997,2941239),(998,2089303614319446410256819423412228),(999,3088741),(1000,140204713033950),(1001,544992186069606422),(1002,25503309949),(1003,140754468692181),(1004,140204444598494),(1005,131404995747998),(1006,1630371791967707210),(1007,129208120066218),(1008,1121518367436087446),(1009,128657827389637),(1010,195720318345252),(1011,195719647109156),(1012,3383655),(1013,116554340130821),(1014,8120885333),(1015,11585127268431583174682),(1016,3137879),(1018,544992184458739750),(1019,1544791303614152742),(1020,23891599365),(1021,1612349146651181135),(1022,1148538315932745878),(1023,3088743),(1024,196819964190807),(1025,3383679),(1026,3137913),(1027,69827109437495),(1028,136904768684201),(1029,3416405),(1030,196819964190758),(1031,2924885),(1032,1720571878760570927),(1033,1153061708111864030),(1034,195720317820963),(1035,981901272838471763),(1036,66526158405688),(1037,1058467972921188506),(1038,544967994263396374),(1039,986406529182982294),(1040,118761684983831),(1041,210015244476478),(1042,1148548761561784510),(1043,1153058408234655928),(1044,1121523864994226360),(1045,1720444883825385534),(1046,3416445),(1047,25502392349),(1048,68727597400120),(1049,140754603008190),(1050,1058466323385409690),(1051,25502392379),(1052,186922815889413),(1053,572023679438250025),(1054,14462612170648886312966),(1055,8486506695384983183510),(1056,210015244378174),(1057,25703686199),(1058,3449209),(1059,2629943),(1060,3514649),(1061,777459896384585245913946480666),(1062,16980484252),(1063,3416421),(1064,8560118005450527875111),(1065,572023680512278584),(1066,28723585080),(1067,18858582072),(1068,210030344265807),(1069,140754200355032),(1070,2891897),(1071,382849953355268116),(1072,4685968444563615531070),(1073,25703464992),(1074,3137657),(1075,69827109437502),(1076,1153061707843354831),(1077,1153061707843297487),(1078,210015244443710),(1079,196819494158374),(1080,14056981968208919986201),(1081,3121493),(1082,1720444883825385566),(1083,3137893),(1084,1720444883556876367),(1085,193529012420640),(1086,1612349146651181143),(1087,23892639749),(1088,1612349146919657559),(1089,195729781760005),(1090,495455339551440964),(1091,3383639),(1092,572013783364026430),(1093,210015244501047),(1094,210015244443703),(1095,140204444573918),(1096,1121523864993988761),(1097,3137917),(1098,68726725369924),(1099,69827109281854),(1100,140754200363161),(1101,140754200232089),(1102,210015244632119),(1103,66526158405700),(1104,128651249950725),(1105,1720444882482847799),(1106,188023401308247),(1107,3481929),(1108,3448953),(1109,69827109306430),(1110,1724912746170351648),(1111,2924665),(1112,9372067505057135509588),(1113,1148547113099706558),(1114,1044962121572966568),(1115,4686036005152813965367),(1116,136355481845859),(1117,140754468643004),(1118,14228742341),(1119,7748194937405214223364851924860934),(1120,59380205264978),(1121,3121273),(1122,8389599340),(1123,23958888556),(1124,572025879535648827),(1125,97318457401512),(1126,544982289659396116),(1127,25502392427),(1128,1153052362060701777),(1129,27985420395),(1130,8389599339),(1131,1540287703718486098),(1132,195720318304341),(1133,563016481123041336),(1134,210015244632123),(1135,8523395679381676605592),(1136,25301065787),(1137,14315015698961427202052),(1138,22884925522),(1139,140204712902846),(1140,140204712640687),(1141,140754603008222),(1142,139104932954332),(1143,10773362440047520178213),(1144,563016481055924280),(1145,1117012018828091543),(1146,1720444883825385527),(1147,1441182670104338464),(1148,1396185707231764518),(1149,8121016402),(1150,210564866211900),(1151,12617964804669589348377),(1152,1441185969377484837),(1153,120960977461407),(1154,14499438098204019703812),(1155,22817759317),(1156,11437373171306854801433),(1157,208915598762044),(1158,59380205240388),(1159,1612349146650828835),(1160,195721459155021),(1161,195720251088973),(1162,139104932913336),(1163,195720251195469),(1164,140204713017564),(1165,11806479191216354689049),(1166,11806488197316097802265),(1167,210015244476475),(1168,70730351788226115544826010),(1169,66527030845476),(1170,66527702040612),(1171,68725785460768),(1172,188022595969094),(1173,195720318345301),(1174,68727597793336),(1175,10470252695),(1176,1139532766214004938),(1177,76776087821565667518841008),(1178,84628017358724685541613588),(1179,22817726549),(1180,186922815889476),(1181,12617996332616565317657),(1182,3088727),(1183,56631157776469),(1184,9187451414198067822728),(1185,23623090201),(1186,23019110432),(1187,423386199232012313),(1188,140203504943294),(1189,8120918101),(1190,8120942617),(1191,12684869787),(1192,38386604821519364293845017),(1193,441404446367981638),(1194,3449191),(1195,3137895),(1196,3137847),(1197,13208364209366475661353),(1198,1612349146650828841),(1199,140754468823260),(1200,194072325898295),(1201,195728975347780),(1202,1153060608600154331),(1203,572015983461122086),(1204,139104127262869),(1205,25703718972),(1206,140754200223897),(1207,136903627808962),(1208,128656686538949),(1209,1153060608599883932),(1210,15705358435),(1211,12819202219),(1212,421970241644703555866608611577192878489604),(1213,210015244501051),(1214,27985420396),(1215,999917328065355935),(1216,113261375897658),(1217,24093106284),(1218,633856432463006225441013178376),(1219,37782990628595169365516329),(1220,13893099678),(1221,23622975513),(1222,1117005968963780728),(1223,210015244181535),(1224,8120975442),(1225,572023679236948024),(1226,8121049170),(1227,14497276098),(1228,986405430141468826),(1229,210563859537958),(1230,130857655943324),(1231,128651249950774),(1232,92369178271801),(1233,12617996332615760011289),(1234,11806479191216354689072),(1235,11806479189566885912624),(1236,7969961830873486770324),(1237,8781713157803979694253),(1238,139652608213087),(1239,1582141848636421320928960001998854),(1240,25234964534),(1241,126458065084500),(1242,186922681647181),(1243,25703497810),(1244,4685914399168258334775),(1245,3456766605433942619774236396733917710283571206),(1246,23623090193),(1247,139646432960571),(1248,15121510078609214046209153087049875460),(1249,140754200355000),(1250,21103076649220553042591711637287256068),(1251,11437553315291949621270),(1252,2318613),(1253,1396149973036638246),(1254,1643063358686027056311617028407300),(1255,1896049531741986854),(1256,3137857),(1257,15121652085187000624538223610226065412),(1258,13208440772759499759657),(1259,23623090253),(1260,126951526295938895376941060),(1261,23624032350),(1262,229254751805507),(1263,229255355785283),(1264,14832328855),(1265,1153058409375523029),(1266,4686017981958144327735),(1267,14647124667723489001476),(1268,1121514519010205719),(1269,14351949740946371952644),(1270,28253528146),(1271,927837192025522216),(1272,3137851),(1273,9335052420823920246940),(1274,1477224662806372377),(1275,4686036004053235204121),(1276,23623090205),(1277,6198790603742216781847),(1278,1540282755446382614),(1279,128657222557782),(1280,28253544533),(1281,1925046379007560214214338180181390395235487362286643970054),(1282,462798143642073377909074563627525817286660),(1283,122060556427291),(1284,136355146301539),(1285,1144031961552691283),(1286,125736255201705019729969207),(1287,3791242392715865111832347824879312316426928132),(1288,14499523693536048365572),(1289,195719982653476),(1290,180325611782152),(1291,1144027566728003710),(1292,14757800599428658323474),(1293,1540282755445907475),(1294,68727597391928),(1295,9150620958301275152491),(1296,1153058408100200601),(1297,14027440331),(1298,27985420347),(1299,208915598368813),(1300,11806488233050225704985),(1301,1603350193733214249),(1302,118479416146543790858043398),(1303,130857723322443),(1304,120960977551519),(1305,1477219165248233497),(1306,12765570287405265018909),(1307,13691838661),(1308,1540282755446382662),(1309,229254751805527),(1310,2810185),(1311,188022797295683),(1312,3121463),(1313,990910129816936596),(1314,10256777031044749778965),(1315,12961514543364230834529014915990077444),(1316,1071986469458501829),(1317,1663173),(1318,767592345487157418819263586345),(1319,1441185968840581145),(1320,11806488233050225582105),(1321,136904701575352),(1322,15237506057474258165830),(1323,13209409048328652177495),(1324,229255355883602),(1325,188022327492615),(1326,767592345487454656394670039081),(1327,1896075923175489623),(1328,954855485818429480),(1329,1715905546915635226),(1330,1715923141182242890),(1331,1342130966160039973),(1332,229254751772739),(1333,22012264465),(1334,129208187412646),(1335,1053963273782206618),(1336,1396146674501804054),(1337,68727597391927),(1338,10403119255),(1339,68726658228309),(1340,1121518367436087494),(1341,1396254431271911462),(1342,1071984270166581417),(1343,138554371817629),(1344,463924643997868117),(1345,25636626519),(1346,25569280082),(1347,9408956492909703970936),(1348,14966595740),(1349,207266465562683),(1350,1121517267924459716),(1351,136904701575337),(1352,25502957693),(1353,8389107766),(1354,1071986469458469059),(1355,999919527356776604),(1356,120960776315033),(1357,1540287703718486101),(1358,28790472729),(1359,25569247257),(1360,1071984268623085677),(1361,195721459228708),(1362,197370860912727),(1363,1117012018962538645),(1364,972894628306198681),(1365,66527030706212),(1366,1441211808303480877),(1367,193520354975769),(1368,118211795779737),(1369,1058467972988494019),(1370,121510733455532),(1371,11806479191216153296941),(1372,1716011104125829179),(1373,1720444883556614191),(1374,25569173586),(1375,66526292648004),(1376,11437526295343385591830),(1377,1139541563380678826),(1378,210015244476471),(1379,8781695141206715383966),(1380,2089298664070889265111775794298884),(1381,15385156547615750807578),(1382,14130777950603501297690),(1383,1396185707164540963),(1384,16980484285),(1385,17181941980),(1386,140754468831445),(1387,17181941973),(1388,10201538617),(1389,9482675895965591093412),(1390,8707921676260649328809),(1391,15503909063),(1392,1062978719374139564),(1393,9445804952206936891567),(1394,1071983719337189542),(1395,17114833109),(1396,130857454854359),(1397,12819169447),(1398,846777896626626708),(1399,9335020892327255548057),(1400,120960709206169),(1401,7969822190145161461781),(1402,1531343734435389508),(1403,17181941933)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2454614,get4 s2454614 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2454614 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e2305c4051219 0xbcc4ce40b9824e 0x1014555412780a6 0x2be61ea876c8fe7) (w 0x2bee3b889390ec9 0x1dba57ec3d50ed1 0x1d9257fc78f07aa 0x1e12580c78d113e)) (q (w 0x1f3c3694a1f943e 0x1f3e3c6878f099e 0x1e2c41588770c51 0x1d22581c7850efe) (w 0x108a582c74b0692 0x3e40724b078816 0x4c409483b09613 0x2c0e581878c8763))) (q (q (w 0x2c2e0f881e908a5 0x1342586c95713a9 0x13c15c4b0f95b2 0x27445284b1181ca) (w 0x13c028825c9627 0x2c5635082be84bb 0x10a369c6d30f1d 0x1d943c787830db6)) (q (w 0x2c6632c800a962f 0x1ac45e8b150765 0x2c6e4a78502962b 0x133c3c288cf0f15) (w 0x19943318845105a 0xaf258ec7cf0a1a 0x1e9c1d980070d42 0x22f41d88287117a)))) (q (q (q (w 0x292c1d642bd962a 0x1a8618983468763 0x1a8457180071621 0xec41f385150a26) (w 0x1e023d3ca6f0252 0xeb245ec78708f6 0x25ea588c06f12e2 0x2c245374b139626)) (q (w 0xfdc261852709ee 0x78c0f8806f0d42 0x240c3d382871622 0x11743da42bd857a) (w 0x1e143c5876d0efe 0x140c4a78a6e89ef 0x2c7215ec903057a 0x19e23d3c3cb0552))) (q (q (w 0x255c256400f801e 0x1db43bf882b0592 0x28ca33cc78d0f0a 0x293439447b58592) (w 0xe4c53a4a338e76 0x1cca526c38d070e 0x1e1c3a2878113aa 0x1dac3da871a93ab)) (q (w 0x11423dac72f0efa 0x7c45248b1183e2 0x29242284b15857a 0xa1c15e83b10a2a) (w 0x392143cb151206 0x1e2a15ec0fd0252 0x240e3b1876f157e 0x1db215ec2bd0769))))) (q (q (q (q (w 0x292626787611272 0x18a255fc319057d 0x2c5622e8b190f8a 0x2c763a987850f16) (w 0xa1c58fc3190571 0x2c8415182bc9643 0x22bc3614b21850e 0x1c31a845d115f)) (q (w 0x2c963558a871647 0x1a8457180070571 0x4c4289851507ce 0xa1e14383191642) (w 0xa0a28ac1f115c5 0x1ecc3994287850e 0x2b8e3a287810f16 0x200c267850b0f19))) (q (q (w 0x2c8632b8651108a 0x2c9e3b183490edd 0x1eca15ec2fb0579 0x8ec3a547b3844e) (w 0x14b409880068477 0xf8c1c34b29857a 0x13c446785ce9657 0x2c642678752965b)) (q (w 0x2b8a597c7c50c8e 0x1ccc3a2822704c2 0x2c92571c7550f16 0x1d42592c3e707d2) (w 0x99c5814b3184ce 0x11ec46e4b038ea6 0x2cd613387549667 0x292c15c83190759)))) (q (q (q (w 0x1d044cf86c2966f 0x2cee36587509673 0x1e1c3a2847b0f49 0x233a59ec7550f02) (w 0x1e243c786d30a52 0x2cfe1bb858e8da7 0x48606b812101a5 0x2cd459c82771675)) (q (w 0x11ec31487809677 0x200c28685091662 0x133c320863f109e 0x1b5c4cc4b039606) (w 0x292c15c82bb009e 0x21dc36142bb966e 0x1e2c3a1845d0d7e 0x21f243bc7530f0a))) (q (q (w 0x1e043b78b350a1e 0xecc02786d68a1f 0x2d060958b089333 0x21b24e8c9d11239) (w 0x1d125a1c76b1662 0x235c3c04b4584c2 0xa1c34c4b478ede 0x10ec24784509693)) (q (w 0x2d041d94b4b9496 0x9b439b4b4d875a 0x25ec4f88242969f 0x2d041b7424384ce) (w 0x24324f8c3b114de 0x5bc218490d8692 0x684229416f8956 0x23743c74b51894e)))))) (q (q (q (q (q (w 0x1afc39f4b538eaa 0x7ac22b4b558e9e 0x1428141eb88a2 0x1ce25acc2f316af) (w 0x235c39f4b5b84c2 0x1cec1308a3296bb 0x24ec38d4a338e96 0x24ec38c4b5f8ed6)) (q (w 0xf9c4b8493b8ed2 0x285a5b0c3af0766 0x1d2a5b1c98112f6 0xbe43524b6587aa) (w 0x1e6617c87988d4b 0x1d9211dc8dd0475 0x2be43c64a0b9416 0x2da6133874e96cf))) (q (q (w 0x19e2580ca0b1601 0x1d5a33cc75304ce 0x11ec5b449bf937e 0x21f25b5c50d1662) (w 0x1c6a5b6c47b0ffe 0x1d443c3872f14a2 0x27544ab8b3c96df 0x13ee0b284fa93ab)) (q (w 0x20dc449c89311b9 0x1ccc1ea883a967b 0x20ee3aa878f0ede 0x20da383c707106d) (w 0x2dce27d8b719482 0x1b1a5bac06d1611 0x18a45b74b778cca 0x199433586050a7e)))) (q (q (q (w 0x2d341b74b6f93aa 0x1b1c23d8afc96f3 0x2dbe5b7823b1686 0x1d0a093c491024d) (w 0x1bfc39c4b7b84da 0x1bfe3ae87270ebe 0x18a25bec8110aa9 0x102c5b6453d8a7a)) (q (w 0x1e043b78787099e 0x1ed25b6c78b0f1e 0x1a5c38d872f0b8e 0x171e37e86cd0efa) (w 0x1cea3dac1410e31 0x10d45a54b5d96ba 0x1e1429e878a9697 0x1e2429e878e96ff))) (q (q (w 0x1e640f580069703 0x222c3a047999462 0xcc419e84c29707 0x130c0f08430970b) (w 0x1c1018b84970f 0x1e461118790970b 0x1d7c3be8a9b0ed5 0x2dae5b585089713)) (q (w 0x1d5c3c7824f1701 0x2e2e4328b6a9703 0xf2c1548b031701 0x126c3508b869607) (w 0x10d42938b8500de 0x1b5c02682a11606 0xa8c51887990766 0x2cb453d46a18576))))) (q (q (q (q (w 0x27c41cd80cd043a 0x190431f882d0f5e 0x1b0a066c035099e 0x1e1422e8b190f8a) (w 0x2e406687530f16 0xaa421d843102b6 0x60c0c282108173 0x2e40ff81f3019b)) (q (w 0xa84143849f057e 0x3dc027894f169a 0xecc36b804d034a 0x28c400383e30f32) (w 0x1a841f382bb0546 0x200c59d850c8173 0x133c320863f109e 0x2cbc20a40f790ee))) (q (q (w 0x2cd4598840508ba 0x60e15487cf0f4e 0x2e41d98a311635 0x15d205cc2bb0546) (w 0x1b2c5a14185880a 0x190431f884f1006 0x1c2a0d2c4cf1076 0x1e1457c81ff88ba)) (q (w 0x6960d287530f16 0xeb22bac4050f0d 0x2e615d82a30172 0x1a86284847b1705) (w 0x27c2365c999057d 0x1e9e15d82a30f32 0x1a41dcb6f1701 0xf9c1f48519093e)))) (q (q (q (w 0xe3c26d883b10ef 0x10e415487a7072a 0xa8c05c87990866 0xa8c36582870576) (w 0x2e605c88ed0576 0x1b2e1f083e5000d 0x254a3d3c3951531 0x1dbc3b182c907aa)) (q (w 0x2e41d648ed8f02 0x1db205cc2bb0546 0x214c332877f14be 0x2ae441b49538d8e) (w 0x254e4a9878d0eae 0x254c3c588530f1d 0x123c108821d10a7 0xdac3cb84790796))) (q (q (w 0x2ad40df81c10d96 0x1c1f483b90f6e 0x2e41d481eb0d4a 0x211452449538576) (w 0x2c0428486650bb2 0x1c4a983e90796 0x1a940f584790d96 0x2e41d482a90f2e)) (q (w 0x253438f46cb8576 0x133c320882d165a 0x8441198b1d12a7 0x2a8a4ccc43b02b2) (w 0x1e2c3c28b2d0a52 0x33c0e5895302a2 0x10d4218803503ce 0x195a294c1fd1332))))))) (q (q (q (q (q (q (w 0x10d43598261139e 0x1d4c5bf8743165a 0x3440ad89530f16 0x9240e0820503e6) (w 0x7f454486b70a52 0xaa40c18b25093e 0xd9c15083cb050e 0xaec55a836b0776)) (q (w 0x34636580b90772 0x34459580f70f9d 0x1b2c15083cb0552 0x2e41dc83670576) (w 0x34605c8319057e 0x28cc52b87b507f9 0x16a42f289550bfa 0x3de11d86650cd2))) (q (q (w 0x1c840c1c02f1309 0x1e0c39a89bf0e8e 0x33c108821d01ee 0x6fc1fb812f024a) (w 0x1a9435d84790382 0xf2c15487970f6e 0xd415c84330752 0x2ad41b583670872)) (q (w 0x2e40688319057e 0x816067883a824b 0xaa409286b71512 0xd9c21c80350866) (w 0xafc1dc836b0776 0x49605c80d10632 0x2502294c52310ed 0xf944d480b51512)))) (q (q (q (w 0xeec1b58529024a 0xae415f803506ce 0x2e418c82870872 0x1f2c27d40d181a2) (w 0xafe55f80b8824b 0x1d5a22bc1c108ad 0x1a962788529849e 0x20b44018b530476)) (q (w 0x2d9c58786410c7e 0x84410e823310a6 0x1edc23c81c1037e 0x20b459646b78f2e) (w 0x1ed626786410d97 0x1adc3698b6d09ee 0xdac15482bb0876 0x13de05c83b9156a))) (q (q (w 0xc6427b8a37070d 0x13de05c836701a2 0x1d5235bc4910f2d 0x3445a446d3968a) (w 0x9143ab44f789ee 0x194440185b10476 0x8ec294483b89e2 0x1e0c5b48a5c8a53)) (q (w 0x255451988010e5a 0x2a4c29486650b52 0xf5407b45299076 0x874294876f0f1e) (w 0x24bc08f80cf0422 0x6540e081bf000e 0x1edc0f584790926 0xdac1dd83670f2e))))) (q (q (q (q (w 0xd415c83b9156a 0xc6451b8a790872 0x3441da80d90172 0x81207bc4f71496) (w 0x3dc49780e5023e 0xeec1b382a9076a 0xd452583b906d6 0xc6451b8a790872)) (q (w 0x1a6427b80d10172 0x1ce207bc0d1050e 0x2c1a08fc72702ca 0x1da43b5873b02ca) (w 0x23d439b41bf8e52 0x7ae3a887570e9e 0x1d62102c267137d 0x3dc15f436b87aa))) (q (q (w 0x1f3c21a81a481ef 0x24bc072881f0552 0x28dc15183b501fa 0x2e415d8b4b0632) (w 0x2afa0d2c0f701a2 0x1a6405c81a50772 0x3dc219828701a2 0x1dfc25687848173)) (q (w 0x69602883c881a3 0xdca143c4870aa5 0x48a15dc36d154e 0xe32091c0070dc6) (w 0x2ad41b942bf8232 0x13de164876e8793 0xeba294c3e70939 0x2dec3c646e3956a)))) (q (q (q (w 0x46c08980c48f2f 0xf2604d83c88227 0x7aa3e7c0fd0769 0x27c06241eb91ba) (w 0x214e42280449077 0x21de15a84630829 0x3da47ac82f0f8d 0x2ada4a0c2a912c6)) (q (w 0xbcc18f41f983f2 0x94011842492c7 0x26a641682289333 0x273e320882d105d) (w 0x58e0b184871019 0xf6c3cf882f0a91 0x1dc20049f187b2 0x11944f84a3180f6))) (q (q (w 0x1f2440184ed1022 0x191c31f882d1352 0xc1c36f4a378c82 0x213c0a086070802) (w 0x292632485fd0c82 0x271252fc2670e91 0x1945844a8984a6 0xebc5598aa786e6)) (q (w 0x2ae61e48052956f 0x21da55fc46916ad 0x1d4a580c463118e 0x250c38e4b038e0e) (w 0x23d613788f49637 0x24ae3c0892b0ec5 0x2a4258ec8370e9d 0x190441681a51566)))))) (q (q (q (q (q (w 0x24bc15f4b25899e 0x2c9457f83af075a 0x2c9602683cb034a 0x2ac458e85d7161d) (w 0x267416082d708f2 0x2a4417d82a70f62 0x1904416804d0172 0x267216bcb25099e)) (q (w 0x14e617d82a70a72 0x133c32387c90c76 0x2e416b87810806 0x28dc3a742d7809a) (w 0x175e34186b90dd2 0x175a041c1510105 0xdca2ebc4cf11c2 0x1b8c1d682f30c12))) (q (q (w 0x3bc50c4609956a 0x121c123823f0a9a 0x5240a5880d0a0e 0x227c50cc34f09c2) (w 0x1a7c1cf83d907b6 0xacc3aa87050daa 0x6e432387c90b66 0x133c320884f1256)) (q (w 0x1d8c3c084031246 0x5d430485d7146f 0xb5c05c83cb0876 0x20b42768a3685af) (w 0xdca2ebc4cf0c82 0x1b8c1d680f91496 0x10ec0ba85d7156a 0x11ac236845b0796)))) (q (q (q (w 0x94c2aa42d785ae 0x26a440883d907b6 0x1b3434b877d0ea2 0x1f24320882d0dfa) (w 0x289c31f88030c8e 0x234c320882d0ea2 0x175e16b84cf0c82 0x67423081ab082d)) (q (w 0xc140a6816d04ee 0xc9c2ca85d30b1a 0xca411882c5023a 0xde4256882b03b2) (w 0x213c30c87c91006 0x5b632086470c7e 0x1e043c388bd099e 0xe7c2eb86d50e0a))) (q (q (w 0xb5c4ba843b02ea 0x238c143850a833b 0xf641ed82531512 0x8c622d80428357) (w 0xcb412381171431 0x5240a5880d0a0e 0x1f9c1af811789c2 0x17644aa85b3050f)) (q (w 0x100c33286630c0a 0x16c414342c58566 0x194430285d912aa 0x119416281ab0cae) (w 0xacc2018b010086 0x1b4434d8175073e 0x1e2c21d877f0e02 0xa1e0ce87530ec2))))) (q (q (q (q (w 0x121c406816b0e85 0x238c332855312aa 0x1c04368869b0356 0x8a412983db07b2) (w 0x154c2438b208357 0x24ca114c8e3138a 0x224c2008479067e 0x17f44888229027a)) (q (w 0x6ac32b865b0c0a 0xf641ed8ab10e3a 0x11b410080b916ce 0x1c04368869b034e) (w 0x1d4c3c5877f0806 0x6ae0ce843b050e 0xeb459b82f31571 0xf2c0d58ab51566))) (q (q (w 0x29dc3c541ab850e 0x117446487528453 0x1e143bf847b0f16 0xff20cec19d0356) (w 0x289c54441ab8d3a 0x18fc4018b54850f 0x2cd428642c5899e 0x2c0c3c542d79006)) (q (w 0x1bc416482e28b1b 0x1b1a171c07b00ea 0xa1a2ebc865033a 0x1826427882d1222) (w 0x6762eb819d0b19 0xff4056813d1389 0x178c2fc856d13ae 0x6424386090a9a)))) (q (q (q (w 0xb1c284850d0d7e 0x1872056c2c90806 0x13c41fe8487021e 0x20b42fe8a570702) (w 0x198c33485e512aa 0x2ad40d380ad0cca 0x2d641d640ad8592 0xb9405e8094827b)) (q (w 0xd3c01e83450c0e 0x236444f836508ce 0x17f4453880b0566 0x191c320884f0c92) (w 0x191405ec403099e 0x153429a85650c4a 0x191c3e4899909d6 0x1eec0d38403099e))) (q (q (w 0xcb424383db1462 0x133c32485fd087a 0x227c0a483c48adb 0x297c159892314d6) (w 0x203408e81d90652 0x14e42b6850b0842 0x18fc40188a7077e 0x2664320884f0ff2)) (q (w 0x133c20186470f92 0xeb41798abe823b 0xca608e81d98796 0x2741e2c2fb00c9) (w 0x91c06c8835076a 0x141c45f81cd03ae 0x1b2437c83cb087a 0x14e45b4850a8a73)))))))) (q (q (q (q (q (q (q (w 0x18fc40186410b66 0xca41ed874f099e 0xca41dc813c8653 0x47209ec3cb08d2) (w 0x2bf40ec84690172 0x47623480b9027a 0x11a405c83b9156d 0x6741e5811d027b)) (q (w 0xed41e2898c823b 0x68412380d9106a 0x2bdc0ac8adb032a 0x2520ecc753000a) (w 0xf4194c6070282 0xd941af84670112 0x18142ec85fd082a 0x18940ec85b50b6e))) (q (q (w 0x121c2a685350aca 0x1b4421e84eb0a0e 0xef420182b30e02 0x1d841ed83d9034e) (w 0xf61e587bb027a 0x16cc20c8a1906bd 0x198c30285d912aa 0x99c201850b0cca)) (q (w 0xf641ed8753007a 0x5d41cf87bb034e 0xacc38086d10d36 0xf61e5813d0ec2) (w 0x18e2044c92f0719 0xf2c21d803d1566 0x2be408e877f033a 0x27e43e3403d823a)))) (q (q (q (w 0x2f208ec9bd13ae 0x47205ec5610bda 0x1fe446c89230372 0x1f244cc8641109e) (w 0x19242fe84030c8e 0x1434284848710f2 0x297c267863f1006 0x133c31f88030a1a)) (q (w 0x674162813d023b 0x11e432a413d807a 0x133c31f88030a12 0x13f20ecc7bb0752) (w 0xc7e179831f0972 0x258c02981c108a5 0xdcc25c84b30206 0x2e408e850309fa))) (q (q (w 0x4f416281d908d2 0xfa08ec03d033a 0xd944eb83fd01e2 0x19a42ec80810bfa) (w 0x69c4bd86650cc6 0x1a6c21e84eb0f76 0xee43b082b30e02 0x2e418f8b5681e3)) (q (w 0x4743a980f108d2 0x5b201ec19d007a 0x1d7c37680f188f6 0x16cc08b8750823b) (w 0x3c44cc884f0ff2 0xacc4918a6b113e 0x1f244cc88a70c82 0x1f244cc811d0c8e))))) (q (q (q (q (w 0x23e439f40f18c8e 0x141088149043a 0x227c0a884e1011e 0x1d74159892306ca) (w 0x202c0ba86c90d26 0x1d4405e8a2c822f 0x21d428688790ebe 0x45c4cc80f1137a)) (q (w 0x19042758175073e 0x1ebc40186470f92 0x133c32485fd0c7e 0xef43dd83b9034e) (w 0xe7c07840bd92ea 0x200c46c81b916d6 0x133c320863f109e 0x25d40ba875f1246))) (q (q (w 0x200c40f8b4281e3 0x3e4584863f125e 0xeb41b984cf0232 0x2f407883af0762) (w 0x3c601e843b033a 0x133c31f880303d5 0x3c601e80f108f6 0x140c28582491095)) (q (w 0x2364503845b16d2 0x18fc42785b31006 0x25d43ae84cf0c82 0x2bf208bc74f0efa) (w 0x24bc4018b6b071a 0x133c08c80f90c7e 0xebc1d883ad06e6 0xf405e80f1022e)))) (q (q (q (w 0x2e2a05ec43b033a 0x2f601e80bd0796 0x163a078cb330ea5 0xde40a4846109c2) (w 0x18144aa87e70d86 0x5d407886650cc6 0x1dfc368869b12ea 0x2f43b082b30f0a)) (q (w 0x19e2078c43b007a 0x4641b980f90112 0x2f41d783ad1496 0x67407883b9007a) (w 0x2fc10987428113 0x5041ff82dd018e 0xdcc1c8808f0e3a 0x22ea05fc3cb06da))) (q (q (w 0x3dc53784b5129e 0x21f43b683e5017e 0x15cc4aa85fd01a2 0x21d44b386650cd2) (w 0x3c41dc80890796 0x2f43bf878508f6 0xf60ce803d12ea 0x22623584951355)) (q (w 0xdca05ec3490e71 0x21344b480fb14de 0x130a05fc95f09fa 0x22a43c640d183be) (w 0x99407140f1807a 0x40a5823f048a 0x3c432b86a481ef 0x140a078c03d0f1e)))))) (q (q (q (q (q (w 0x52410a40f9896a 0x1d1c4df84e10446 0x5d41598923113e 0x100c36c86a30876) (w 0x18fc3d781a70f06 0x1eec3c68765099e 0x140207dc03d0772 0x3c407d80f981f2)) (q (w 0x96c4f98636822f 0xf4078811704b2 0x476160886e822f 0x4f647189eb0c61) (w 0x2520b6c47d0f99 0x288c22a419d869e 0x20b435241c18986 0x3ee07d80f083b3))) (q (q (w 0x3e20f5c9430e41 0x1d5c07d80f70492 0x16cc0ba839f02ae 0x152c2c388e30af2) (w 0x6e4351870913f2 0x19242fe89d71246 0x190442788d90796 0x1d9408b80f1099e)) (q (w 0x1e0c201843b0f1a 0xee405f403d807a 0x624178802a817f 0x2641068b4d0066) (w 0x12ec21d820f16ae 0x2fc25a80b906e6 0x3c401e83b901f2 0x1c4441b871e8057)))) (q (q (q (w 0x2fe0e38ab4807b 0x1cda078c96512bd 0x249207bc8dd113a 0x79c0b940fb8806) (w 0x55e456882a822f 0x190441688370e91 0x3c20c4c763099e 0xbec00b40f18a42)) (q (w 0x3c42488451041b 0xac2678641105a 0x1dbc41b874a841f 0xb161f18516848b) (w 0x842178c9770a31 0x25dc22c431f830e 0x124428c85170752 0x2d321bcc46d096a))) (q (q (w 0x27f43ae420d841a 0xc7c06943c58fa6 0xeac22c40d38466 0x27c06981450212) (w 0x25dc1e583e9078a 0xb1412285190a2e 0x24ac2778249041a 0x116c21d839706f2)) (q (w 0x20b4427846d08d6 0x133c31f88870c82 0x124410784b5058a 0xf22069c02b01e2) (w 0xbc422c4109809a 0x11ac23681091496 0x1244069820f096a 0xbec3cc40d38056))))) (q (q (q (q (w 0x8362488516828b 0x5a107cb0906e5 0x4a434c4017800e 0xbc61d783731612) (w 0x44e089802f03f5 0x17cc2cf83df00b6 0x93419185330a92 0x8bc14982970802)) (q (w 0x1c7c4a681411492 0x17f442483751562 0x1a7c325853f0c92 0x29a426b405b8e0a) (w 0x21f423e87450446 0x1e0438286d50d3e 0x97c02d831f8ede 0x25d4282839f0d32))) (q (q (w 0x2ad40d384b50172 0x18fc3d786470f92 0x2cb43c387550f02 0x14842678641105a) (w 0x84202dc0d30056 0x9241c6838711e6 0x66c212823f0582 0x54404784e10292)) (q (w 0x1f9c230836506be 0x10ec49581750566 0x1d543c086d50d3e 0x25d434c825f0ec6) (w 0x191c3e485b31016 0x20b45968787109e 0x148402d84cf0c82 0x240a1bcc0d30056)))) (q (q (q (w 0x2cb43b183790566 0x16c2678641105a 0x16e069802b0a42 0xbc21bcc1411269) (w 0x16c01584b50172 0xe74119821085e3 0x4643f3838702a2 0x2c244a787630876)) (q (w 0xebc1d686990252 0x2cb4427805b12ea 0xbc42678641105a 0x16e069802b0a42) (w 0xe5e12287ed0ec5 0x19044168b2d00b6 0xac29082f1099e 0x34c596405b81a6))) (q (q (w 0x1d14130831e85e3 0x1ebc17887870eaa 0x191c31f882d0f92 0x14844ba84cf0c82) (w 0xac02d83e301a6 0x20b4596839680b7 0xed2178c4cf0c82 0xafe0968129057e)) (q (w 0x127c091831f87c6 0xb1429486990757 0x34c3da43c587c6 0x2640e384c28793) (w 0xf9c4a983470466 0xedc10085170796 0x21f423c82bb156a 0x191c3e487810876))))))) (q (q (q (q (q (q (w 0x133c320884f1282 0xac02d83c50ede 0x71e06989750792 0x14a424f831f0d55) (w 0xe5c1f182c50d32 0x133c320882d165a 0x34c02d802b038e 0x145c257891881a7)) (q (w 0x3940038920838f 0xe5e57b87ba863f 0x2c1446b41c7838e 0x3e21e4c74f0e96) (w 0x34c1cb891915a2 0x109202dc02b00b6 0xec415d40d38f46 0xe5e467876e81f3))) (q (q (w 0x1f4a171c2e30df1 0xd543e687a307ae 0xaea1a9c58f06a6 0x1e2a1d8c4b50172) (w 0x10663a983ff944a 0x51425ccaa7075d 0x1e1415e863889af 0x1e1425a80b909ae)) (q (w 0x16c3c2894900b6 0x2ad41d844d78056 0x21bc0ad81f30342 0x2a1c3b684bb0592) (w 0x183426b83e30a26 0x1e14248877f0832 0xffa1d8c02b00b6 0x6c447143ff80b6)))) (q (q (q (w 0x1f143dc89a70fca 0x2c6407481690426 0x275c437838106aa 0x235c51f845b08d6) (w 0x17e430681c10592 0x1d0c1ff85bf0bc6 0x1b4434d81e303d2 0x12443c5877f0e02)) (q (w 0xf9c1e583c50eda 0x84e02d802b150e 0x2c11f845b04a1 0x946127882d0b66) (w 0xec410682130a31 0x1d4c01587850922 0x8843a1421380b6 0x1d4c558871d1236))) (q (q (w 0x36a1d8c25f0f16 0x1d0c12088ef0b0e 0x1b4434d8ab5034e 0x1d4c3c5824f0e02) (w 0x11fc23e82bb04be 0xb2444082b110de 0x1db43c58aa30552 0xaa43bf83b107ff)) (q (w 0x19442d889550a7a 0x195c302865d0a7e 0x1e2c3a9824f1216 0x162a1d8c21300b6) (w 0x11f41aa88150f9a 0xaac46b886f0702 0x1a6c0ba82c91102 0x10ec3b687010da2))))) (q (q (q (q (w 0x1a641e58a87039a 0xac25983b1104a 0x179429e845d0efe 0x242c32b860512aa) (w 0x16c3c58753049e 0x18141ff43b18426 0x13ec3a143ff92aa 0x12ee24f85188833)) (q (w 0xf141ff8699150e 0x195c32885b10762 0xac109853d1216 0x1d4c3c5824f0efe) (w 0x52c09e421380b6 0x1194120823f01da 0xacc3f3804306ca 0x21dc32885b10bb2))) (q (q (w 0x100c27886570c0a 0x1b4434d825f027b 0x1d843a9824f0e02 0x24dc3b6414b8f16) (w 0x12cc0a588250763 0x93c27886570bb2 0x52e3c587610ea6 0x17640a583c50761)) (q (w 0x84c3b084f10cae 0x1e2c127877f0056 0x1ec20a5c05b0ea6 0x1484106421388d6) (w 0xac29081c6841b 0x2b0c1d4895e838f 0xf2c2e543b183d2 0xd243bf8403038e)))) (q (q (q (w 0xf143b687d70ec2 0x16c015814b0a42 0x84c3e787a88057 0x24fc3b0405b85f2) (w 0x71e10783ae8297 0xebc1b981291611 0x47c10a8738841f 0x13ec3e587aa8427)) (q (w 0x1dfa259c2c907ff 0xd2431844198832 0x14263b1876f09af 0xcda29cc2f90ca9) (w 0x9842dc43378676 0x73c08685988677 0x2a5a086c2910526 0x26220e7c06d05ea))) (q (q (w 0x5a427042f580da 0x1d2c1bc87108ac3 0x88c3a043798e6e 0x161e0a0871a8adb) (w 0x1df43a084fb0e5d 0x2c1308a628b17 0x89410c458d849e 0x27841da4599814e)) (q (w 0x1f3443745d7875a 0x1174159890c8bdb 0x18963ae86098ed2 0x1c9a142c3b90509) (w 0x21f231bc7390966 0x2c1231cc5510f92 0x18e631c83490c6e 0x190c15980810c19)))))) (q (q (q (q (q (w 0x11e43b78759037e 0x1df431287808c87 0x25d431c462592ea 0x10e423c86430c4a) (w 0xac2918517078a 0x16bc3ee858a8c4b 0x18e630686150c32 0x1d5439984b30e89)) (q (w 0x19564aa887c8c87 0x190c32a86571659 0x185c005467992ea 0x1df43c0845d0fba) (w 0x18e40df46178e9e 0x185c33c874b0ede 0xc7c09483b505ce 0x189410783b70776))) (q (q (w 0x11e424f84af0172 0x146c1e285290a2e 0xc7e01584390a46 0x12be3af847b0ec9) (w 0x185e3b8847b0ed5 0xe1c312c1190bad 0x11ec3f483f28c73 0x117431488850c02)) (q (w 0x1cbc1ff87408cf3 0x117446446e38ea2 0x1d243af8765095e 0x231c31446f98ec6) (w 0x2612314c2b308ba 0x1e660178277044a 0x1bf42e78b310279 0x220c4cc86290ea2)))) (q (q (q (w 0x2cb432b860512aa 0xc7c58b86f912ea 0x10e458b89d50056 0x22522e7c02b063e) (w 0x1e04314c45d0566 0x173e2e7877d0eba 0x1b8c22e89830959 0x21f23d4ca790582)) (q (w 0x23243a587b1954a 0x25d43d4845d08f6 0x1f1e01584390b9e 0xe040b180a50aa5) (w 0x238c33285e512aa 0x28ac143825310da 0x57c15886010ca2 0x1b3434b871b0b8e))) (q (q (w 0xf54164872f0dfa 0xb1c05687a70ed6 0x1b3437e876b07aa 0x1ea43e387510d2e) (w 0xac21c85cf12ea 0x1f843128a78814b 0x57e2a0887c815b 0x20b41aa825302a5)) (q (w 0xac41558551109e 0xfcc33c860d0f92 0x1c2436c86a30e6a 0x2b43b887570592) (w 0x10e405287890db6 0x173c18f802b12ea 0x16bc4e38744814b 0xb0410e84ad0c2a))))) (q (q (q (q (w 0x1f8453c84e7013e 0x143a0a9c78f071e 0x1e1c45e815315fe 0x25d405287550f1e) (w 0x54e2e7831f0056 0x87444d89f70e31 0x7fa0b1c38f09ce 0x1e0422e816315fa)) (q (w 0x54c3a787830efa 0x54e18f802b0b9e 0x21f416083870edd 0x23743328955095a) (w 0x1d543c78787117a 0x136c18f8975014a 0x1c62052c02b02a6 0x14fc3ae8a510f2a))) (q (q (w 0x2c29e865d0566 0x1df43c0845d049e 0x2943a7872d0f06 0x54c26d84b50172) (w 0x2960158439063e 0x1b3c1c686610051 0x58e31c838882a7 0x3f40d2846b0345)) (q (w 0x54c08c83b5075a 0x1ca20d1c0a502a7 0x255c3d541ff94c2 0x1d22158c8a3050f) (w 0x1d6218fc74b0f7e 0x1a2c37886c1027a 0x93c133888909b7 0x136c1a486368a1f)))) (q (q (q (w 0x10e4133824f0a1e 0xac0d1831f0806 0x1f9c04183628347 0xacc31886010baa) (w 0xd8e15987988107 0x86a26dc3ff0e1d 0xe54090450f92b2 0x2c4a090c099046e)) (q (w 0xb2420184db07aa 0x1c34359895089b7 0x99c16484db0e46 0x14f642384fa89b7) (w 0x1ca439d871514a2 0x136e01a812109b6 0xf5439b82870d8d 0x136c3a587250592))) (q (q (w 0x68c05684390806 0x54c47641a38056 0xa1e0d18403014a 0x100c39982b10e89) (w 0xa1c056876f0592 0xac21c81a30eaa 0x16a427d87468347 0x195c41b42878e6a)) (q (w 0x1e3c3ab8439050e 0xac052888f0346 0xa1e57e87068347 0xac44787830e9e) (w 0x68c3c080a502a6 0x24e44398b1c8563 0x8942d48a5c89b7 0x2d5413b87190cca))))))))) (q (q (q (q (q (q (q (q (w 0x2b457e873f0242 0x1d3c39687830562 0xd4052888f0346 0x256a052c02b0872) (w 0xacc3b240ad824a 0x255432a81be824b 0xeb408c8a4c8347 0x36456541bf875e)) (q (w 0x150656885008563 0x149457b87bb15a5 0x173e01580a50b8f 0xacc300c8e506bd) (w 0x18e6127813c8c4b 0x1a8c36c8709137e 0x198618f87568cab 0x2a1233cc3d50e0d))) (q (q (w 0x1b3e50588370806 0x1d3c3c082870f05 0x19e633c8758850f 0x4f23ccc7630eca) (w 0xd2434586f10d82 0x100c1598601049e 0x1e9c20188ec8f4f 0x1ea6143879904ce)) (q (w 0x282c3dfc4030c49 0x1e6414387a90f8f 0x1f2e110891a8f53 0x1982367c6cf0f1d) (w 0x19543c746618f52 0x116c57085fe8cab 0x1d5453b80430ea2 0x21c458e47a98e92)))) (q (q (q (w 0x1e0c5b487cd8e32 0x1e9a3e7c74f0f02 0x2bfc49f47a784ce 0x1f1c3cc87a70ede) (w 0x1e643a447a78f32 0x19840a986f88f33 0x1b3437e813c8df3 0xa6014838c8f8f)) (q (w 0x1f1c1da811905f6 0x16c42ae824101b2 0x195c328847b0bb2 0x1be41278837167a) (w 0x27522aec66104ce 0xd142aa415382a6 0x2374125824d03a6 0xa5c42c84010032))) (q (q (w 0x17042fd8665123a 0x15822aac14104ce 0x10543f388f90372 0x5d42aa86050b52) (w 0xacc110860102a6 0x1b54382871f0e8a 0x1be4201855d0d3e 0x1be432a86610726)) (q (w 0x19840b181a50f52 0x1c64110873e82a7 0x1f3a0dcc3930f9e 0x6e4274821d046e) (w 0x157611c84e88373 0x6e414345618726 0x23420a9c1530b9e 0x20042ad841508f2))))) (q (q (q (q (w 0x100c2a887c50566 0x1e9c18f41b98692 0xa1c3678756850f 0x1da2143c153037e) (w 0x1944401886d037e 0x1e043c18b69163a 0x48a0a9c153050e 0x135c1094123857e)) (q (w 0x195c32885a91466 0x1df20dfc975165a 0x25d40df875d0c12 0x87412f888f046a) (w 0x127c2e7812309ca 0x148c28d85290fb2 0x1f240dc41bf82a6 0x1d8c3b783490aa2))) (q (q (w 0x223c4ba81bf0f02 0x1f6424f85cf0246 0x54c291851b0a52 0x2d6c3e587388247) (w 0x197429f86e682a7 0x6fe11089088373 0xafe48d8287908e 0x8843ac87390e26)) (q (w 0xc7e5ad87390e26 0x147226bc2610e1d 0x102c259455185ea 0x12ce38d870f0e1a) (w 0x145c28d85290755 0x1cd429e891a8757 0x156e39089bf0e8e 0x182641b868d1451)))) (q (q (q (w 0x48a2bcc57901c5 0x24ec39f41238b8e 0x198611b88908cab 0x2c1a346c3d510e9) (w 0x52367c47f02d6 0x1e414c401587ae 0x724020429980ee 0x72615e8ab28083)) (q (w 0x16a026c04d0111 0x342a2405b87ce 0x22600884e0801b 0xbf215ec9bd0c39) (w 0x7a422c8b0b0622 0xfb403e843100fe 0xb14329886b0a2e 0x8cc57743d78942))) (q (q (w 0x3603b800c89c3 0x12ea2a2c7070ee1 0x1c32244bb8a46 0x131418b84be8c3b) (w 0xec61d888e8862f 0x1d64291865f0c6d 0x18dc2e387988c6f 0x16a453b858a8c6f)) (q (w 0x7022c5cb2d0cae 0xa040f181e90462 0x8c62c584910a32 0x8c42c5c6430edd) (w 0xfa41f3865f0a46 0x8c62e385230246 0x22222a2ca810a89 0x15143b7878f0692)))))) (q (q (q (q (q (w 0x8c42e383cb040a 0x2a1441b42318246 0x8c431b45458692 0x48c1e5893e8463) (w 0x8c6118874b0e92 0x1d742e385450f01 0x8c6118874f0ed2 0xb641bd45458806)) (q (w 0x195c32d85e50bfa 0x171c3c0883709b6 0x1d743a781230796 0x8c426485450ed2) (w 0x20dc50086568463 0x8c43b087530eda 0x1eec2a0891889b7 0x1e2c2a0c52115ee))) (q (q (w 0x24d226dc23109b6 0x50411081bf0ade 0x63c0f081728a8b 0xd242c741738326) (w 0x2d9c4bd86630ec2 0x136c201876d0f1a 0x63e11887530efe 0x170a26dc5230cbd)) (q (w 0x152432e813f04ae 0x263c445879f13e2 0x4641d6456f84da 0x20ec1c645c3870e) (w 0xed437983ae8c6f 0x1c4c11087388c87 0x55e13681568de7 0xcfc0a08add0c5d)))) (q (q (q (w 0x13b41fd83fd08b6 0x198c334882d0bfa 0x50411081568df3 0x1e0438f87450f0e) (w 0x12f40f2820282af 0x10e42b044c7898e 0x1e6650987808ac3 0x5443cc86f90d8d)) (q (w 0x1b1c332860502e6 0x54c3a441738066 0x14fc0b987130ec6 0x1e3a0a9c6c70cd6) (w 0x1a8c36c87090c72 0x1d5c4df87830eca 0x92c487808882e7 0x1d140ab87991372))) (q (q (w 0x1e043aa86d5117a 0x25544168b2d0ec6 0x199433189750c0a 0x8d40b986c702a6) (w 0xf2c0ba84390ac2 0x8c409183e507c2 0x13ec3a241538b8e 0xf20abc7550e66)) (q (w 0x17f4331882d1286 0x1d5a31cc6c70cd2 0x2bcc1b2455b8ab6 0x4d61fe82b3026a) (w 0x1c9c39c821f0425 0x176409a821394be 0x19a42fe86650b52 0x2c743c041358d8e))))) (q (q (q (q (w 0xe4c11b81348df3 0x198c41686f90c72 0x4d601a81730d8e 0x55c0b9c9590d8d) (w 0x54c09a46398f1e 0x48c1e582310b8e 0xa601680288247 0xeaa09ac4af0eb9)) (q (w 0x8c409183e30a46 0x1ccc14687448247 0x54e3b787810e3e 0x2cc205ec0bd0e75) (w 0x23f4286423188ba 0xeae2058448851b 0x7be21681ef0851 0x1ce2216c0070051))) (q (q (w 0x10aa224c759111a 0x12be0f7807d0fb6 0x7960f281e10855 0xce619c833d0851) (w 0x73a3ccc497158d 0x3f61da83ad01fa 0x7ba0e7c4a308b1 0x10cc3cc44a385a6)) (q (w 0x29c02f87aa8f33 0x17e1648165044a 0xdca3d3c3e710d1 0xe5444d47a996c2) (w 0x162e2c587808f8f 0x1c643a786e70e7d 0x19740d1853f0f97 0x43c19341a38cae)))) (q (q (q (w 0xb8c1c083fd0a62 0x235c23e881506aa 0xb244cc86e310de 0x1f2c20a82ab0026) (w 0x17f429f8a330346 0x16a42d285e512aa 0x195c32d865d0c0a 0x1452009c975165a)) (q (w 0xedc009834708b6 0x1f5c4ba858b039a 0xdcc1858b4c8027 0xc5c26180b9068e) (w 0x14fc48d83788557 0x1acc32b865d0ae6 0x2a4c02f872486f3 0x10561bc84ef0016))) (q (q (w 0x105620a84b30e21 0x1d2c38a83790015 0x151439f4379882a 0xde438c87690e9e) (w 0x29fc07287a9011e 0x1acc00982ab08b6 0x1f641e5825f00d6 0xc5c21c89750b16)) (q (w 0x127c16284bb03c6 0xa02009c7c70fae 0xaae3ec851907d2 0x25d42c581a31659) (w 0x4c15584790fae 0xf144f1401389b6 0x68c3e380128347 0x292c22c40138a52))))))) (q (q (q (q (q (q (w 0x70423581090347 0x14a415581e903c6 0x4e00984910a32 0x426090805f0c5d) (w 0x13a2143c2870dcd 0xe5411b87950172 0x2a6404c8237017e 0x1f40c840bf872a)) (q (w 0x26020c8c2f50502 0x3fc08042ab8676 0x148c00940ff8286 0xf9c1f480068027) (w 0x50e24b87d88203 0x1542162c5231385 0xa94214433b8952 0x14740948643076a))) (q (q (w 0xf1609f829286f3 0x145c28c83e9095d 0x148c21984970f4e 0xfa425140138026) (w 0x13c497441587ce 0x13e2eb82ff0c86 0x1e2a17fc4d70e21 0x1302251c78508ba)) (q (w 0x235431a44a9868e 0xfa403f44b38d56 0x12ac53e44d787ce 0x151629087d68a53) (w 0x2e45378a7f01c9 0x4c2a283e90576 0x162e1a289cc8aa3 0xff41fd8015027e)))) (q (q (q (w 0x26f434f86d50ede 0x192441685fd165a 0x4fc4e645d78c82 0x24441fe83fb002a) (w 0x195c32d86050bfa 0x1e143c58405165a 0x1a6c36887010eda 0x1b8e0e685d7099e)) (q (w 0x1b8c54381010965 0xf2c2a88ab5034e 0x151400983e707d2 0x10a415082ba8967) (w 0xc6c18984c08aa3 0x10bc0f082bb0572 0x2b1c009855105a6 0xfa41f384970966))) (q (q (w 0x2ad40d386e28f2b 0xf2c2598ac70f2a 0x125c00983e907ce 0x2cfc10b44b38a8a) (w 0x1ccc3a28405045a 0x1ebc596876f0f0e 0x133c320863f105a 0x16a41bb82168f2b)) (q (w 0x233c10f86570dde 0x1cc42518743080a 0x1e543b687850f16 0x1a6412f84350dc6) (w 0xed4152838486ef 0xe1603681290c86 0x2ad40d383770502 0x145c25a80b9041e))))) (q (q (q (q (w 0x125c2a28699086a 0xde21bbc4b30026 0xcec257437980da 0xddc25983790a3a) (w 0x7a43294377892e 0x114a0e7c1cf0d76 0x1f40f38653096a 0x73c17d82d30c9a)) (q (w 0x154420a41cf8942 0xfa426b80d5039e 0xddc250801307ce 0x10a40f6841c81ab) (w 0x72402d82d30c9a 0xddc25080d51166 0xeb4525820e80b7 0x16c24b882507c6))) (q (q (w 0xb3c072864281ab 0x1f41dd83e30862 0xf8c19d40e5904a 0x16c24b80d501ca) (w 0xde421a838481ab 0x125c41280d500d6 0xa206ac05b07c6 0x3541f188b30392)) (q (w 0xf8c15d405b80b6 0x396539878081ab 0x21f451f816d10dd 0x1e1c3a282c90fa6) (w 0x25d43c0869f0ede 0x191c31f87c9110e 0x1d3a0b6c705099e 0x1a9c267433b962a)))) (q (q (q (w 0xcee22e833b06ef 0x28fc19289791671 0x1ebc4438a5505be 0x191c31f884f114e) (w 0x1d4426782c90c82 0x1a5c36686fd0ed6 0xaa40b6833b0efa 0xf8c1e5805b0576)) (q (w 0x2dfa0b6c5450026 0x1d4c12782bb0552 0x16c009816d0f16 0x154a0b6c54507c6) (w 0x276423e847f002a 0x19244228a550bfa 0x742f784cf0c7e 0x1aac16486350b76))) (q (q (w 0xf2c080809d0012 0x761f483e707c6 0x740e685d7099d 0x69c2a283e30796) (w 0x7602d816d156a 0x13cc0f986730cad 0x93c289845b0386 0x102c18b84c10ea6)) (q (w 0x1dfc24f81fd0592 0x26343b687850f16 0xf8c1f4802b003a 0x2ad42a2801300b6) (w 0xf9c0b683b7068e 0x5b60fe84a8803b 0x3e6009801d01f1 0x170c1c6839114e9)))))) (q (q (q (q (q (w 0xeb41d7811901f2 0x1d120e1c01d00b6 0x21f4212847d06a6 0x133c32086470f92) (w 0x1dbc16487050d3e 0xee43c087870816 0x64a0f9c05b0386 0x7ca0fec20102b2)) (q (w 0xb7431b41f38f6a 0x44c3cf433b8582 0xa5c12685490b3e 0x11fc412825f0526) (w 0xd1419d842108f2 0x17f429f84010646 0x192432587c91092 0x13640a0894d0c8e))) (q (q (w 0x1d5438f840b045e 0x1a7c38286d50f0e 0x69c1dc87b50f02 0x58c1c881c3156a) (w 0x44e0f9805b003a 0x70e00e85210509 0x11f447785850f3d 0x2004437801508fe)) (q (w 0x18144aa85fd1546 0xb2446786570cb6 0x1e1438086d10e86 0x69c3c5877f0eda) (w 0x44c0e180f9156a 0xe3207cc05b0026 0xeb41d7811914ea 0x46602d81630722)))) (q (q (q (w 0x56c0ac82010319 0x16a420c82150e62 0x98411086e70b82 0x1c7408c8ab50e86) (w 0x173c3a983910066 0x1e2c00e805b02c6 0x3e400981130386 0x3e613587a2803b)) (q (w 0x2ac264832501a5 0x235c16f8a55011a 0x229c16487d3147e 0x18fc44386470f92) (w 0x77c26040ab899e 0x11540de84c081a7 0xedc1d4846b068e 0x354089c3bb156a))) (q (q (w 0x124402d80130056 0x1cfa06ac01d07ce 0xddc3c0874f0b1a 0x5141d9845b01b2) (w 0x44c06a82a905f6 0x15141f384910056 0x46602d801d0026 0xfa404e816380ce)) (q (w 0x16e20c6c05b07ce 0x2417185bb0156 0x133c3238163114e 0xfa41e58119031a) (w 0xf8c1f380d50552 0x1f1436f40ab80b6 0x34a06ac45b1632 0x292c15c84550626))))) (q (q (q (q (w 0xaec15480d5028a 0x15143c5811307c6 0x2ac543877f0ea6 0xf9c248805b0056) (w 0x1cfa055c013003a 0x12a2069c74f01ca 0x83c1dd83b708d6 0x3560e481e3166e)) (q (w 0x3965598b37038d 0x124405580d50a39 0x2ac1068017003a 0x16c009802b003a) (w 0x5e2678641105a 0x1a206acab300c9 0x5c07ec2f901fa 0x19200bc01d0156))) (q (q (w 0xd1c26081bd0f6e 0xeec55a83b708d6 0x5c089c06d01aa 0x16c00984910056) (w 0x39200bc0ab003a 0x2632015c01d0156 0xedc23580fd02da 0x173c01583bb156a)) (q (w 0x74055849100b6 0x173c0898013002e 0x74055849100b6 0x5e18383fa8027) (w 0x7619982a50c85 0x12bc459402b876a 0x14a202dc06b00de 0x3ac3b140ab886a)))) (q (q (q (w 0x1e12072c7610ebe 0x1e2c25182b3112a 0x1d8c11688f081d7 0x1d843af87490e4e) (w 0x2cb42ba85088227 0x466320863f105a 0x2ac08982f101d5 0x2ae2a0801307c6)) (q (w 0x20b44438a390489 0x1d8a075c6410c7e 0x1d8a089c749063e 0x1d840a2c75f11aa) (w 0x2d1a0b1c0130a82 0x20b44438b89119e 0xd2426786410c7e 0x15041f180ab0796))) (q (q (w 0xaf20b6c1630026 0x13c41fe82550272 0x1904324882d0bfa 0x1a2c360876f099e) (w 0xf8c0e683cb02da 0x95415e416d8a82 0x20b42fd84f1002a 0x1e2c54d85e30bca)) (q (w 0x1a6c368876d0efe 0x7341e5816302da 0x2ae2a080ab07c6 0xc5a0b1c8c30489) (w 0x12ec291843303c6 0x4c24f80ab0246 0x14ec55140ab87ce 0x88c10a416d855e)))))))) (q (q (q (q (q (q (w 0x19340ad873916b6 0x56c4e58730831b 0x984160864d02de 0x1ebc3b6874306f6) (w 0x14841d8416f910e 0x2b8416941bd894e 0x116c3d78b51031a 0x8b426988db0c7e)) (q (w 0x1d8c3a48727049e 0xc841f383e30026 0x73c3ce418d837a 0x70e1f483e707c6) (w 0x6340e3c0eb099d 0xb040de83e30796 0x19420c6c0ab0386 0x1e2c1a4883702de))) (q (q (w 0x6343b687610ea6 0xf8c05583cb037a 0x6f4055416f8026 0x25e441b8744831b) (w 0x53450d810c837b 0x6bc11f8241042a 0x16cc3d788870a7e 0x190431f864b105a)) (q (w 0x2d6c1118793139e 0x1d8c3a48739049e 0xb2407541af8eb2 0x3ae3a787370f26) (w 0x17f441c89bd0379 0x1924405882d0f5e 0xb2c26786410c7e 0x34c0e38025059a)))) (q (q (q (w 0x10f40d7816301d6 0x5bc0c7818d073e 0x4c1e583e30156 0x193437d845881d7) (w 0xf9c1f181ed03d2 0x12ec0098123094e 0x2c8a055c0eb0156 0x19342a086ab0566)) (q (w 0x1874080802d0d22 0x2a1c00983e707d2 0x24fc30e40eb8156 0xf2c075809d0026) (w 0xf9c05583e30012 0x1e6409140eb87d2 0xf9c1f480ab01d6 0xa9437540ab8026))) (q (q (w 0x1522080c43101d7 0x6a411e416f8496 0x1f420c6c24b0522 0x19020d7c0ab093e) (w 0x88c3c980e504a2 0x1d8c3a48739049e 0x1bc0e7805a81cb 0x101437741bd80d6)) (q (w 0x1e143c584a30692 0x46426781c38ec2 0x6bc1ba80ab037a 0x127c28e41198026) (w 0x4c0d78188837b 0xdd408c818f0fda 0x3ac16a41198026 0x3ae10b809f0ffa))))) (q (q (q (q (w 0x85c04f82d50ff9 0x1d543148750838f 0x5240bc8088839f 0x248c2c782e114f6) (w 0x15d41598223031a 0x14fc59686d50e8a 0x20b42d988a70f5e 0x1904323863f0c96)) (q (w 0xb0407281cf099e 0x13c32187fd01b2 0x97c037806b0202 0x58c24f882503da) (w 0x4c0558119035e 0x39626e8b2c809f 0x2cb43a2822301d5 0x190431f882d0f5e))) (q (q (w 0x133c055806f00d6 0x127c412825f009e 0x13e0d7811902c6 0x16e02d84b51615) (w 0x1bc5888a230981 0x173c3aa87d503c6 0x129c412851700b6 0x3ae320882d0156)) (q (w 0x1bc3a28223038d 0x145c02d81c904be 0x18fc3d784a7104a 0x4640b180eb106e) (w 0x20b405581af009e 0x1cc2027c4cf0c82 0x106406480cb0322 0x4043fe83870b9e)))) (q (q (q (w 0x1ac0378643003a 0xed43a981ed03e2 0x16c09e877e803b 0x1b9c06c871d003a) (w 0x1b4434d87430482 0x1db428b825f0e02 0x195c2d4824f03e2 0x197429f86510b62)) (q (w 0x4640de8753106e 0x6bc3b0878b0156 0x1f6200ec04f0026 0x4c00e81230956) (w 0x2a41bf401d8156 0x512027c5530f72 0x16e3f685410026 0x150402d87b50edd))) (q (q (w 0x32624b851c80b7 0x4c02d81c30ed9 0x2a4538405b8a82 0x152c4718531009e) (w 0x32e078805a809f 0x622075c1c900c9 0x4c06581630fda 0x1aec105842a8197)) (q (w 0x40617c87df0a72 0x7445980eb1319 0x2ac00980cb031e 0x128428b810100b6) (w 0x4c02d80cb031e 0x2ac473405b8156 0x4a401587fc8197 0x10b4064802b825a)))))) (q (q (q (q (w 0x326055805b003a 0xb0406989750515 0x32c41280c908f2 0x16c00e842d0056) (w 0x2cc1ce40cb8156 0x4c065881f070e 0x16c055801d085a 0x32c07589488197)) (q (w 0x16c055801d085a 0xcdc17a88248197 0x2ac02d80cb01a7 0x263401588e68197) (w 0x32c055805b003a 0x3c402d80ab01a6 0x3ae0dc88368057 0xac06582290ec1))) (q (q (w 0x1e14064877f0026 0x16c05580d30196 0x38c4e480948193 0x3a41598365010e) (w 0x16c409380bb0482 0x19440d2839d0bb2 0x93c06a83890cae 0x1fc085812d106e)) (q (w 0x22cc25082d104be 0x16c00e80ab073e 0x1d84015878b0ea6 0xae06480cb0026) (w 0x3544a48b2905a9 0x263401580c90156 0x2522015c01d0196 0x263401587fd025a)))) (q (q (q (w 0x32400e80cb01fa 0x148c00ec05b0156 0xac47581228057 0x4e009801d0156) (w 0x18d200ec19b047d 0x1aa425f402b800e 0x88438e405b88da 0x444087821680ff)) (q (w 0x3261a884268157 0x251a065c0130e99 0x1002069c375135a 0x229c2fc82e5001a) (w 0x1dea006c5db1016 0x2aa406b40d58696 0x35e04d8237072a 0x3a60fb8263149d))) (q (q (w 0x3c61a583490ecd 0x3f61f8801307ed 0x40626787ff10dd 0x2b52087c43709c9) (w 0x20fc3f041118082 0x4bc05a4119871e 0x49e1c58387016b 0x2022094c3d10e79)) (q (w 0x182439b412d8872 0x4be3a387450e1e 0x1c5209ec2050429 0x3c440b41459286) (w 0x5e6136873c82c7 0x6263bc845d0ee9 0xc7c6db0f1d 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372529668),(2,16980213949),(3,113262785314974),(4,963883581633183830),(5,208915598770235),(6,12581039788026109460520),(7,153941828894725),(9,2089179),(10,23623032863),(11,193520355352645),(12,210015244214303),(13,14094708658021329199151),(14,11585037197538614534179),(19,1589385),(20,14899929282),(21,1053955574180593770),(22,1630402),(24,145138219417609),(25,1245321),(26,1376393),(30,208924121956376),(31,307042076882410848209233641476),(32,15906611389),(33,68726725337173),(34,25233924137),(35,13020110905),(36,544989436820758584),(37,66527634800696),(38,129206173687981),(39,2096685877392242706142127206161253891046084531067321106436),(41,13691617436),(45,1153052362263036077),(46,14942214005766452543494),(47,3800470679780097073177),(48,210015244574799),(49,193141617416390632146481496068),(50,1589407),(51,1589423),(52,1695938),(56,11437553315291949621286),(57,210015244632155),(62,113262516822174),(63,1116976278525124663),(64,229255422844996),(65,846777891592773714),(68,25692736024507482068238342),(74,1243008891927830546),(75,1243039678521843730),(78,1035941175671111782),(82,1135035214638858459),(85,1396146674501689375),(86,4058747620857750151209),(87,10256777031044749778962),(88,10256777044239291965461),(90,14966522007),(91,14362542231),(92,129758010237125),(94,117661971931190),(95,136903896244377),(97,1121515618521759768),(100,1540281106178695193),(101,17113497658),(102,1049442078613102740),(104,9445804952206936760491),(105,9371927821997478174745),(106,1144034160575946835),(107,1121513415740956808),(109,65798368007487139863547262943834980356),(112,8389599292),(114,128651250049079),(116,1441184319506030617),(117,68723436609561),(120,119861129420883),(123,25636626542),(124,2089281327771851134103541122203652),(125,66527702081572),(126,122609909481630),(127,118761551306910),(128,66527366266918),(130,118761551593629),(132,2776734094318020899448550192945304924634669097),(134,3568263526443546791099684667418792828747341842),(135,1153058409308160169),(136,1153060607660564669),(137,1135024768069861460),(138,1270064574820999191),(139,15436439719),(140,9187514494833447706774),(142,196825936879654),(143,954855486892179495),(144,1121513969254867080),(145,136904634491092),(146,139652204838981),(147,118761685827736),(148,119855291031606),(150,16711876777),(151,1144052854018211894),(154,9371999958215322099796),(155,12987768866575594233864),(157,10330559518033947336712),(158,11438125272444625674278),(161,140204444541150),(162,1585384726779904086),(163,10805805208),(165,9150539889658550796375),(167,32340942642723846604742678),(169,76170813101858233835814994),(171,1396254434225258599),(175,4612181473217183760471),(177,981902380738732115),(182,484582861853278811651903221000348882829318),(183,118779765956988535008526340),(184,11678318759),(185,20871897182),(187,572017632728244265),(188,119855290990655),(189,140204713124055),(190,1396148323836420134),(192,96724986320915936273833992),(193,633856432463006225441013178393),(194,563009334230417468),(196,1135035763588440154),(198,96725650403704239823364122),(199,1144052859521712237),(206,10182985580287610781717),(209,130857655902378),(213,1720568580225613855),(217,1369127825113989160),(223,1396163717200535577),(224,77380034168494071429333162),(226,9445804950007913496744),(234,20871659602),(236,229265221075069),(242,127558852419759),(245,1585406717012721758),(247,1044962120969011358),(252,11806479191216153272361),(253,1369121227842879528),(254,1044936280230928520),(255,963886879764799528),(257,97318457409704),(258,17046167611),(261,11544125607),(265,11437936181188424949844),(280,1053912140182560831),(285,210021083242606),(289,4685896366076507537434),(290,208924122464342),(297,208915598368797),(302,16913113277),(313,118477608298068373619736582),(314,544996034964029478),(317,11437553313642614874137),(319,14094708658021329199135),(321,2080959),(323,562997786136993817),(326,4686036004055584063548),(327,153934379556884),(332,175925887434769),(335,229253677883459),(341,113261375897663),(342,117572721930475793989894150),(344,15385282685239023853623),(348,13691822274),(349,1117013668229980356),(351,37782141875681603420086297),(353,188022327369750),(354,140204444541112),(355,572013784102322255),(363,1860125193092956254),(364,193520355303493),(365,206716306530329),(369,180335343747089),(378,1695935),(382,119860459299015),(383,10201063448),(386,7343049350197241128486661276581930),(395,1153052362061496496),(397,15906414786),(403,14610172612439680614406),(404,106395655219750747506909202),(407,1712331),(412,127558852796623),(419,14027440332),(433,633863687309299582816426991641),(437,963886877013434452),(443,66527702081604),(446,25636626463),(459,1711506411228061782),(469,13355938164705535516714),(482,1441185969646010397),(484,12618608891993600540730),(491,1153061708111864023),(494,572011034853433406),(503,139652943790294),(505,13209012797536503578694),(506,180325611864134),(511,3800470670434516787241),(519,231454378991683),(520,229255489953874),(521,25233924121),(524,11438098344859400626217),(526,128108608209063),(546,90069069184355891866329122),(548,1720492719627821140),(549,32341496072070405642625050),(555,1062978718233239725),(565,15906726044),(568,1139541563380416668),(571,193522569961504),(590,140754602934479),(593,1135043461243666541),(594,1153061708111732943),(598,1612358492768493638),(603,59380205314133),(604,8191345281055881461954),(611,9445795942808658739368),(613,28991832146),(621,17114800297),(623,1747420847360221218),(624,1139528917520294041),(634,25502392365),(635,1135024762163880007),(637,1396172513293557801),(647,14130485214428430385174),(650,1153051260939133103),(661,59380540809298),(662,15772410063),(663,569483248557709473859642834972),(664,14647012050793696116740),(665,14794631044877875544068),(666,15089787958356128956422),(667,8120868946),(670,1445712109194633257),(671,3547457),(675,118761684787223),(676,14499483139698522718212),(677,14610163604140780027908),(678,14794640053176776130566),(679,14942204997467551956996),(681,14351918195407746891782),(682,1039908018571460211413390245892),(683,65289927187889774153334920),(684,28253634642),(685,76772988336154139985502264),(686,1121523865060974745),(688,136903627448473),(689,3252501),(691,3186967),(693,3252503),(694,128650981490745),(695,4259615217132514507044969890992910062726463492),(697,3449113),(698,138554169589859),(699,3547417),(700,14351972229807048187922),(701,3219739),(704,3514711),(705,66524614721561),(707,128653061865505),(708,188180185631299740482142339076),(709,200560190634605774638665482244),(710,563009331009085466),(711,27985199186),(712,3449129),(713,3481897),(714,3219755),(716,11437373169106824773657),(722,3449161),(724,3449143),(727,3547447),(728,3383611),(729,3416379),(732,113261375897654),(733,1589253),(738,3383643),(739,16980582619),(740,22885146732),(741,463924643997868114),(742,233650919079944),(743,128108541493467),(744,3187019),(745,3219787),(748,3449173),(750,210562181644356),(752,22817710100),(754,3449175),(756,3416411),(758,59485042114989304906479123748639342596),(759,1589265),(760,1396148323836420118),(762,14631321690),(766,3514721),(767,1589306),(768,53881774686276),(769,140204444549336),(770,3449189),(771,193521361985568),(772,572025876112670745),(773,59380809220164),(775,1121523315103957145),(776,139103053717676),(779,9371999949412451016790),(780,3416427),(781,3481963),(784,13020495912),(786,6577365074),(788,8389484629),(791,927837191354384408),(792,27716763730),(793,1396185709312139289),(796,9372080988917848662110),(797,16913023100),(798,1589302),(802,14228668500),(806,1148547113099509926),(807,3800299527601094262825),(809,1153061708111863998),(810,103371644043178590817992786),(815,17181909161),(816,136904768675993),(822,8670974137771413381323),(823,140754603065439),(824,9298140916629932441796),(826,13208364209366475989071),(827,229256563695698),(828,7896161296496068296763),(829,65289927061787335118192776),(830,562984042241654809),(832,139104932913368),(834,229254751756307),(836,1441184869865873447),(838,1720444883825385559),(840,113261375971486),(842,544989437089210424),(846,210015244001311),(848,1720503709039648862),(850,208924255961213),(853,1135020367473262716),(855,10201014313),(857,11275534393),(859,1148547663123751107),(861,141303016661194),(863,1720444882952609847),(865,195720318378052),(867,25636626526),(869,27986313341),(871,1612347497383387183),(873,16912449599),(875,14966554779),(883,1441220604195168281),(887,68726725296210),(889,116558433779769),(891,981897980142665818),(892,208924122595430),(895,8634112170969873244244),(897,229256563884091),(899,69827377741883),(901,572025879401316411),(968,11275280441),(969,25233924151),(971,139654620708927),(972,9408961000906505437342),(973,140204713017532),(974,129208187412678),(975,14462598659850004201478),(976,1582191371073917402547305542893572),(977,2089281327771555914135819929124868),(978,1720444884026351671),(981,13208332681418425950249),(982,2809977),(983,3383607),(984,572017632728596567),(985,544992183921860649),(988,14351864145614343290884),(989,139103053766828),(990,423386199433560134),(991,6912909394),(992,11437445230550160171049),(993,11437373172956122243097),(994,3481957),(995,140754200207513),(996,3481959),(998,69518843001045617924857912),(1004,140204444598494),(1007,129208120066218),(1008,1121518367436087446),(1009,128657827389637),(1010,195720318345252),(1012,3383655),(1013,116554340130821),(1015,11585127268431583174682),(1016,3137879),(1017,66527634685988),(1018,544992184458739750),(1019,1544791303614152742),(1021,1612349146651181135),(1024,196819964190807),(1025,3383679),(1026,3137913),(1027,69827109437495),(1029,3416405),(1031,2924885),(1032,1720571878760570927),(1033,1153061708111864030),(1034,195720317820963),(1036,66526158405688),(1037,1058467972921188506),(1038,544967994263396374),(1040,118761684983831),(1041,210015244476478),(1043,1153058408234655928),(1044,1121523864994226360),(1045,1720444883825385534),(1046,3416445),(1047,25502392349),(1048,68727597400120),(1049,140754603008190),(1051,25502392379),(1054,14462612170648886312966),(1056,210015244378174),(1057,25703686199),(1060,3514649),(1062,16980484252),(1063,3416421),(1064,8560118005450527875111),(1065,28253823017),(1066,28723585080),(1067,18858582072),(1068,210030344265807),(1069,140754200355032),(1070,2891897),(1071,382849953355268116),(1072,4685968444563615531070),(1073,25703464992),(1074,3137657),(1075,69827109437502),(1078,210015244443710),(1079,196819494158374),(1081,3121493),(1082,1720444883825385566),(1084,1720444883556876367),(1085,193529012420640),(1087,23892639749),(1091,3383639),(1092,572013783364026430),(1093,210015244501047),(1094,210015244443703),(1095,140204444573918),(1099,69827109281854),(1100,140754200363161),(1101,140754200232089),(1103,66526158405700),(1104,128651249950725),(1105,1720444882482847799),(1106,188023401308247),(1107,3481929),(1109,69827109306430),(1111,66527702114372),(1112,9372067505057135509588),(1114,1044962121572966568),(1115,4686036005152813965367),(1116,136355481845859),(1118,9298212981914779746415),(1120,59380205264978),(1122,8389599340),(1124,572025879535648827),(1125,97318457401512),(1126,544982289659396116),(1127,25502392427),(1131,1540287703718486098),(1132,195720318304341),(1134,210015244632123),(1135,8523395679381676605592),(1136,25301065787),(1137,14315015698961427202052),(1146,63140905975311754404091080828623306756),(1147,1441182670104338464),(1148,1396185707231764518),(1149,8121016402),(1151,12617964804669589348377),(1152,1441185969377484837),(1154,14499438098204019703812),(1155,22817759317),(1157,208915598762044),(1159,1612349146650828835),(1161,195720251088973),(1162,139104932913336),(1163,195720251195469),(1166,11806488197316097802265),(1167,210015244476475),(1170,66527702040612),(1171,68725785460768),(1172,188022595969094),(1174,68727597793336),(1175,10470252695),(1176,1139532766214004938),(1180,186922815889476),(1182,3088727),(1183,56631157776469),(1185,23623090201),(1186,23019110432),(1187,423386199232012313),(1189,8120918101),(1190,8120942617),(1191,12684869787),(1194,3449191),(1196,3137847),(1197,13208364209366475661353),(1198,1612349146650828841),(1199,140754468823260),(1200,194072325898295),(1203,572015983461122086),(1205,25703718972),(1206,140754200223897),(1207,136903627808962),(1208,128656686538949),(1209,1153060608599883932),(1210,15705358435),(1213,210015244501051),(1214,27985420396),(1215,999917328065355935),(1216,113261375897658),(1218,633856432463006225441013178376),(1219,37782990628595169365516329),(1221,23622975513),(1222,1117005968963780728),(1223,210015244181535),(1224,8120975442),(1225,572023679236948024),(1226,8121049170),(1227,14497276098),(1229,210563859537958),(1230,130857655943324),(1231,128651249950774),(1232,92369178271801),(1233,12617996332615760011289),(1234,11806479191216354689072),(1236,27985420365),(1238,139652608213087),(1239,1582141848636421320928960001998854),(1240,25234964534),(1241,126458065084500),(1242,186922681647181),(1243,25703497810),(1244,4685914399168258334775),(1245,3456766605433942619774236396733917710283571206),(1246,23623090193),(1247,17046683711),(1248,15121510078609214046209153087049875460),(1250,21103076649220553042591711637287256068),(1251,11437553315291949621270),(1255,25301065757),(1256,14130777950603501305881),(1257,15121652085187000624538223610226065412),(1259,23623090253),(1261,23624032350),(1262,229254751805507),(1263,229255355785283),(1265,1153058409375523029),(1266,4686017981958144327735),(1267,14647124667723489001476),(1268,1121514519010205719),(1269,14351949740946371952644),(1270,28253528146),(1271,927837192025522216),(1272,63140905975316892338747881808950509572),(1274,1477224662806372377),(1275,4686036004053235204121),(1276,23623090205),(1277,6198790603742216781847),(1279,128657222557782),(1281,1925046379007560214214338180181390395235487362286643970054),(1282,462798143642073377909074563627525817286660),(1284,136355146301539),(1285,1144031967324389459),(1286,125736255201705019729969207),(1287,3791242392715865111832347824879312316426928132),(1288,14499523693536048365572),(1290,180325611782152),(1291,1144027566728003710),(1294,68727597391928),(1295,9150639029325103300719),(1296,1153058408100200601),(1298,27985420347),(1299,208915598368813),(1300,11806488233050225704985),(1301,1603350193733214249),(1303,130857723322443),(1304,2883601),(1305,11438017271273236381752),(1306,12765570287405265018909),(1308,1540282755446382662),(1309,229254751805527),(1310,2810185),(1311,188022797295683),(1312,3121463),(1313,990910129816936596),(1314,10256777031044749778965),(1315,12961514543364230834529014915990077444),(1316,207264854679577),(1317,1663173),(1319,1441185968840581145),(1321,136904701575352),(1324,229255355883602),(1325,188022327492615),(1326,767592345487454656394670039081),(1327,116556756058175),(1330,1715923141182242890),(1331,1342130966160039973),(1334,129208187412646),(1338,10403119255),(1340,1121518367436087494),(1341,1396254431271911462),(1345,25636626519),(1349,207266465562683),(1350,1121517267924459716),(1351,136904701575337),(1353,8389107766),(1354,1071986469458469059),(1356,120960776315033),(1358,28790472729),(1359,25569247257),(1360,1071984268623085677),(1365,66527030706212),(1366,1441211808303480877),(1367,193520354975769),(1368,118211795779737),(1369,1058467972988494019),(1370,121510733455532),(1373,1720444883556614191),(1374,25569173586),(1376,11437526295343385591830),(1378,210015244476471),(1380,2089298664070889265111775794298884),(1382,14130777950603501297690),(1383,1396185707164540963),(1385,17181941980),(1387,17181941973),(1388,10201538617),(1391,15503909063),(1393,1135043460975624316),(1394,1071983719337189542),(1395,17114833109),(1396,130857454854359),(1397,12819169447),(1398,846777896626626708),(1400,120960709206169),(1402,1531343734435389508),(1405,12544930002089819488324),(1406,1035945570563047519),(1407,1144052858179518559),(1408,68726054101069),(1410,117661971931194),(1413,129758144225455),(1414,14130777976444977340457),(1415,25234178169),(1416,1062978718233256111),(1421,1585403418477789278),(1423,14832672962),(1427,1135024768069632083),(1430,25503285373),(1434,138546988941375),(1435,122060489138370),(1438,69827377872955),(1440,14966546581),(1447,8523341882),(1450,1720501510016385118),(1451,139104060408012),(1453,116553870204987),(1454,12618608891985681596470),(1455,846821716927538632809194864695),(1457,14094456499880825438302),(1458,117656267776058),(1459,1144050659156230239),(1461,1720503715952058462),(1464,20871880763),(1465,563006582230016041),(1466,13892804757),(1467,28186763358),(1468,990912329042010314),(1470,4259929638372363518329334689455885696635027460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2454614 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d3a0c8c99f0e89 0x6120d2c9bf040a 0x1d043a281910566 0x63c30541858e72) (w 0x6be0928a0b0f12 0x10bc0dcc47901ed 0x16bc332821502b6 0x6f60d284cb0ab2)) (q (w 0x3c60b180f10eb1 0xb820b1ca930e89 0xacc01788ff147a 0x1ccc3a287630ede) (w 0x58c0c241c38e3e 0x71e520890a830b 0x726505801301e1 0x20da0e7c9ff1181))) (q (q (w 0x4943ab8afb10e6 0x21b43f88a3883bf 0x6940e181df07aa 0x10140de41138226) (w 0x21b433285e516be 0x1e740c281af07aa 0x44e0d281130582 0x1dc40d7c6090e95)) (q (w 0x874089876f0e2a 0x10cc1cc868114a6 0x1d6455e82448227 0x15d44dc8754837b) (w 0xb043ce8185165a 0x198c2f2882d06f6 0x6941ea886d0cca 0x77c3c74185837a)))) (q (q (q (w 0x44c11b8915030a 0x16a44dd41138866 0x87c32b83d907b6 0x1b041228b3d0e0e) (w 0x7241a4834f0de2 0x72433c8b27160a 0x6165938b05017a 0x2c9c0c282250c11)) (q (w 0x7fc0788b050b8e 0x44c0d281c9017a 0x44e467875e817b 0x1d220c2c9ed0cc9) (w 0x1c4c3b286f30c12 0x46c4208a028387 0x1b7440185b10e0e 0x22dc32889c70d5a))) (q (q (w 0x93c41b812f0c12 0x16a41ba81a50d66 0x1d1c0758720825f 0xd3c4da412f825e) (w 0x7dc12b856f141e 0x2104527829303f2 0x1974401853f131e 0x1e720f6c1410ca2)) (q (w 0x7b20f8c433005a 0x1c9438886b3159e 0x1cdc3ab86b90dd2 0x70c0978b2d0d06) (w 0x4be2d485d9034a 0x1e7c159834313e9 0x4f413d8a1102c2 0x15d41108acf0ab2))))) (q (q (q (q (w 0x1d143b1878f0eaa 0x1a7c36a871f0e66 0x16a42d2812f0e0a 0x1d543578554825f) (w 0x1a7c36a87330f1e 0x195c01e8b2d0e0a 0x198445a81f1025e 0x2b12097c433017a)) (q (w 0x5040f6c3d110c6 0x1c7c3a2878f0ef2 0x7de0f6875a83e7 0x195c2ec812506bd) (w 0x1dec1a586a50eca 0x60409b858a83ff 0x17e44fa813b01d2 0x164c45385770a7e))) (q (q (w 0xd7c2ed85df1016 0x1cd43ab8125005e 0x4ee35186d90e12 0xf441fe89ed0bf5) (w 0xd2c0a081a50276 0x28440b0883c8277 0x854567827b13ea 0x17642d485a506be)) (q (w 0x1d3439585550566 0x1b14347873d0dea 0x4ee0d2813b0ef6 0x4ec39c81f70ec9) (w 0xd2c0c241818282 0x1c5c0fbcac5030b 0x60438787210e26 0x8742e384330cc2)))) (q (q (q (w 0x2f605e812f122a 0x223433285a90c65 0x81614387568303 0xa5a106c1810f1d) (w 0x16a429f8a7b10a2 0x7c2107c6650cd6 0x1cca114c79d059e 0xafa11ec71f051e)) (q (w 0x1dc439087570d66 0x9460d287470f1e 0x34a106c20d0e89 0x1432069c77b06a2) (w 0x512131c4f10512 0xa163b8873b12c2 0x17dc143c8030d8d 0x20dc0a087108513))) (q (q (w 0xff43638663105a 0x1c7a144c60f0512 0x6fc3ab420d841a 0x5041fe85fb0b52) (w 0x83414487470e42 0x183c48a82c5050a 0x1c82142ca53071e 0xf54102c747040a)) (q (w 0x30c11081ae8513 0x2bfc14487710e76 0xe3c48a82c5050a 0x1ef20d7c60f14a6) (w 0x1c1c1ba8749160a 0x6bc596879d0582 0xb6449c42858866 0x200c2fe84491472)))))) (q (q (q (q (q (w 0x194432d85d90bca 0x6bc1ba82850cae 0xdd40d782c503be 0x24e416b85d4850b) (w 0xa143b1878f0566 0xa1648a81af058a 0x5041fe82d70bed 0x1e3c3b786610e3e)) (q (w 0xa2e56f879c8513 0x1b1c331882d165a 0xb1448a82850512 0x1c1c3a5428f8866) (w 0x24541428289051e 0x17e2147c433058a 0xabe0a083fd03b2 0xa3c3b886610e42))) (q (q (w 0xb1448a82850512 0xf443bc42858866 0x6bc1cc42898f1e 0x75c4d7428f94a6) (w 0x90411f836501da 0x176440185b111ba 0x1944133824f069e 0x1d2c0de82b30cae)) (q (w 0xf5437886c1048a 0x2ec0ef83db07b2 0xa1457f81af051e 0x1d92076c2c5122a) (w 0x6bc14280ed06d6 0x70c3b140ed858a 0x11e4550841a837b 0x5441af88dd0992)))) (q (q (q (w 0x7d405e81930566 0x5042008295067e 0xb143308033037a 0x1764302824f04ce) (w 0x17f432888030cae 0x20dc32e853f0cb6 0x54648a81af0866 0x8a20c9c47915d1)) (q (w 0x64c07b41c38866 0x70c59686511006 0x112a0c9c43301da 0xd142a482ef0496) (w 0x91c2db85fd0802 0x174c1a68a110336 0x24404980e30c02 0x1b5434f8705073e))) (q (q (w 0x1c7c0a08755166a 0x6c420d41d78af6 0x5ba0d8c1fb036a 0x6c414a816f849a) (w 0x15dc29f823d02ea 0xd142ed85df0f8a 0x16740eb885f06ca 0xf6c24182ad0f3e)) (q (w 0x1b5434f870507b2 0x1c7c0a08755166a 0x1e94110820e8363 0x1d5459a80bd0e8a) (w 0xb1448a81af0282 0x15d43c381b10866 0x6f40c9871f0566 0x6bc14286610066))))) (q (q (q (q (w 0x70c21982c5122a 0x1b9c3a3419381da 0x1d5c005865d0a7e 0x64c0c7878f0e42) (w 0x245407686610386 0x1d32076c433058a 0x7fc1e8871702a2 0x26b41448661037a)) (q (w 0x24540d7828501da 0x1c3a076c433058a 0x28a438a80c3141a 0x20b4401853f10da) (w 0x14140d286510cba 0x123c54a81f08187 0x13b4596845b0f3a 0xd142b741518866))) (q (q (w 0x100423b850b03a6 0x1c940a08a4f03f2 0x1ba435c86830e6e 0x200c2fe853f0e22) (w 0x194432d865d0186 0x8dc10e81a502a2 0x8d42758505025e 0x4c0c440c381da)) (q (w 0x13b43ce8151831e 0x13ac4d180c90582 0x17e441685fb0bca 0x17e441688370e6e) (w 0x30c219814107fa 0x8dc275803c8327 0x784262403d81da 0xb0419f842f038a)))) (q (q (q (w 0x17942fe837b07f6 0xd4401e86570cb6 0x4c29184970e2e 0x8d421981930e42) (w 0x64e06180ed046e 0x278c2ec89070e25 0x4c29186570e2e 0x10cc3908715007a)) (q (w 0xf606180ed046e 0xe8c17384511659 0x278c1cb876a835f 0x22089c4eb0226) (w 0x194c19c81e50262 0xd2c089888f07ae 0xfec2fc85e9035e 0x116c25f84bd067e))) (q (q (w 0x2a7c24b852309da 0x44e2198193007a 0x1d9c1eb88cf0ee9 0x4c2918a9f0226) (w 0xf41578193007a 0x15c2089c0c30326 0x27c01780c503b2 0x1cd43b881410fc2)) (q (w 0x3b411a821d025e 0x44c1e580c309d6 0x144101403d807a 0xdd41284193868e) (w 0x44c1e58143007a 0x13ac0768237046a 0xc641e3403d8186 0x35c05f8ab11532))))))) (q (q (q (q (q (q (w 0x4c39e4113872a 0x6be1ea83cd0e8e 0x1c220d8c34b0ced 0x14a0dac6f50026) (w 0x41c18c82a308ae 0x11f422340418082 0x2642ab410785d6 0x35e1c7823701ae)) (q (w 0x64e18b81930389 0xdc20dec20d0edd 0x8d410388b5163e 0x70e0de838f09d2) (w 0x16ac53c87c90239 0x59431c81570796 0x6f43c087330e8a 0x70c103836e823b))) (q (q (w 0x4b408e843314a6 0x7cc0978122823b 0x7cc0918a8f023a 0x8d4076411d823a) (w 0xa60148008825f 0x285c3cc895d0139 0x175440187e9158a 0xd2c0c9847906be)) (q (w 0x27bc32282b30b72 0x2f409141c3800e 0x1c0e185f50026 0x177456241c38cbe) (w 0x30c09141d78696 0x1aac50b81d70bea 0x16e40e185250a46 0x30e00386450566)))) (q (q (q (w 0x48c37b834b0f7d 0x19140618433013a 0x9c08440c3800e 0x30c4b780090b72) (w 0x4263cc809d000e 0x100c08484db0c41 0x4263cc809d000e 0xe544cb80270241)) (q (w 0x16e2013c0070186 0x4260848a170302 0x18ba0e1c6651589 0x25bc00480270212) (w 0x251a004c0070186 0x133c4c64027879a 0xf5401440c38012 0x14145b140298796))) (q (q (w 0x1c014863f1006 0xd2c40c40298186 0xa450b80130dee 0x18f4004898d0446) (w 0x2b9c50b40c3800e 0x1c06186450052 0x1a240e984228187 0x17fa084c29103f6)) (q (w 0x2742018109049e 0x1524015859f0c9a 0x1a442318aad08ba 0x5d401685ef0b76) (w 0x192c29f86470f92 0xa450b89cf000e 0x263406186ab099e 0x20b427682ab0012))))) (q (q (q (q (w 0x244c684cf0c82 0x1c02380c30d56 0x17fa023c009131a 0x27bc00385b909f6) (w 0x11431f87af008e 0x11c4f78009131a 0x24116898c8187 0x1eca023c04713de)) (q (w 0x426264895b0a0e 0x20b432688cf0055 0x27402384d50c82 0x285c003802d0186) (w 0x244c686910052 0x2b5c48386448057 0x202c015863b0a42 0x244c684d50c82))) (q (q (w 0x4c37b8007008e 0x251a003c029142e 0x1c6c3ba874106a2 0xa63fb837a8013) (w 0xbd428c833d0a35 0xb62e286508057 0x1a023c821138d 0x10a204ec49b0932)) (q (w 0x19c00340c3889e 0x25fa032c06500d2 0xe741c440678262 0xc4417e80c280d3) (w 0x76619c81ee8187 0x13b20efc40d13b9 0x9e428541e194ca 0x13ec3ab41e5890e)))) (q (q (q (w 0x7be3c187470e6a 0xfb400341f18d8e 0x1dbc4f1876283e7 0x8520fcc3510696) (w 0x26b449f41d583aa 0x48c3c1877103ff 0x1254003420786b6 0x21404b420d8926)) (q (w 0x70a04bc0c5018e 0x80c26041c38b52 0x83e3e0872a8407 0x131a114c45d0e5d) (w 0x149402883150cbe 0x149427e84ff000a 0x19942d781f0847b 0x7c64ba85590996))) (q (q (w 0xf44094820f0ee5 0x132c2d781ef03e2 0x1d920f7c975034a 0x4ec38b40d581aa) (w 0x7bc06a86ff0696 0x5ec1cc41ef817a 0x11a432f889903de 0x8f423a86110f76)) (q (w 0x149427184e5043a 0x7c6098851883df 0x1c07e849f0fb1 0x14640988516841f) (w 0x14940f78ad2847b 0x1cf41b1877283df 0x1cac38b874d0eb6 0x4ec38742458ef6)))))) (q (q (q (q (q (w 0x94652f87648277 0x9e63b883510ef5 0xa1639d83510e79 0x1c5c39e805f0ee5) (w 0xa2626483510e56 0x2b5a05ac0b50715 0x14944b6428f8a4a 0x1dcc1a5875c852b)) (q (w 0xaae1e8875a8547 0x84a157c46908a5 0x1d6c06a87390386 0xa8c078817b0872) (w 0x7bc21985c7051e 0x84e29282448387 0x3c40bd84330872 0xd2c0f785c7051e))) (q (q (w 0xa3c078896d0386 0xf22078c5c70a4a 0x17544018887123e 0x26b4103835b120e) (w 0x10cc292896d0b8e 0x75c09d41c383de 0x7bc15984390d66 0x4ee2e3835b0386)) (q (w 0x1c843a386b30305 0x149409d87350f06 0xacc0f784330872 0x84a09dc1a50386) (w 0x7bc219843906b6 0x22243b341838b8e 0x1dec0bc818312da 0x10cc292813b0ee6)))) (q (q (q (w 0x4ee07885c703de 0x18920c1c26103a9 0x83c11e849112ea 0x7bc21985250056) (w 0x4ee09d817b01e2 0x7543ac817b04a1 0x47c201822500be 0x10e439387390e26)) (q (w 0x2b5c09d80f103de 0x2b5c3ae40f18a4a 0x7bc219852501e2 0x48414a80f18276) (w 0x3c421c8035023f 0x4ec0f784330eba 0x184c2c088a482f7 0x1d620e1c2c90f56))) (q (q (w 0x1ce420181c312da 0x10e4292875b0e4e 0x3c409d85c703de 0xd4078811f02f6) (w 0xa2078c1ef0872 0x15cc06240298592 0x4c401580fc823f 0x127209dc6531026)) (q (w 0x8e4087417b87d6 0x70e1678428821f 0x1cea0f7c12f0245 0xe3c09641af835e) (w 0xf2c1608a78840f 0x1d02109c875095a 0x7bc05f871b0302 0xe542ae423988f6))))) (q (q (q (q (w 0x1174385874e848b 0x11ec07883d5117a 0x81c3b44251825e 0x4bc23d81ef04a2) (w 0xb0c1aa80f883df 0x17942ac87c30432 0x11f435186570b52 0x233c11080a70f12)) (q (w 0xe7c0da841f12ea 0x4c3c480f10f1e 0x185c11c87210e8e 0x48c096838f072a) (w 0x156c07cc41f0026 0x8843c180f10f1e 0x48c05f87210e8e 0x1cd44c382398026))) (q (q (w 0x102c3a380f10f1e 0x94600987830f12 0x4b4458823902bd 0xd6c078878f04a2) (w 0x1e243c1840b0246 0xf0c4b9415f8026 0x4fc52342398a02 0x21bc14982910656)) (q (w 0x255429f8a2b12b6 0x13c432b865d0c0a 0x9462018165043e 0x482147c39509d1) (w 0xa5601a812181ae 0x19f2151c3511329 0x235c32a42bd84c2 0xb0e0a0871e857f)))) (q (q (q (w 0x1dba013c351004d 0x1142162c779079a 0x4bc05e42cb8942 0x41e2058106817b) (w 0xafa069c18101a5 0x100c01442bf86ea 0xb361ed8aae8053 0x2df20d5c3db0355)) (q (w 0xfb44c042d19352 0x74c2a942d387d6 0x32c3ab42d5865a 0x48a065c3d9079e) (w 0x2c4416942d7817e 0x14641d183c905ce 0x171444784910796 0x11742ea8751110e))) (q (q (w 0x1d3c295835f08b6 0x1d5429182b30696 0x48c3a6874901e2 0x1d340fb873685a7) (w 0x48c16987570e92 0xb661e587e085a7 0x199c10d89e90d8d 0xb7e30a87c90b5e)) (q (w 0xf2c04f850f0d8d 0x21bc1608a790716 0x13a410e81a505be 0x13455a42df871e) (w 0x259c3a8866d16f2 0xf2c1f083e51302 0x1c940b282df014a 0x1d5c3a78737040e)))))))) (q (q (q (q (q (q (q (w 0x136169838f01e2 0x694363821f0a1d 0x1d3c39b81650eae 0x1f2433386c6814b) (w 0x27c1c582c110de 0xb4c1c78757014a 0xf443a7873702ca 0x1c94026874d0eae)) (q (w 0x2dda026c2d3040e 0x1d5c026874b07aa 0xe0451f85ec814b 0xb1c05285e512aa) (w 0x100c34186e90592 0x1d5c1ea87370e9e 0x257a026c04d0e96 0x2292052c2390222))) (q (q (w 0x195a088c3cd128a 0x1f84596809f023e 0x4641b8411f911e 0x314063809f011e) (w 0xf2c1fe85fb0ae6 0x4443a5838f023e 0x1c441158141005e 0x1d5416987250e9e)) (q (w 0x134009874d01e2 0x13416985230f8e 0x46426d804c8233 0x3c401e8754809b) (w 0xf5c09d404d809a 0x21e424286748233 0x4ee1678b1e823f 0xfec1fe830900c5)))) (q (q (q (w 0x12e113804a80c7 0x642113c45d0e35 0xb1e1148239843e 0x8e616382390e65) (w 0x1daa163c45d0ebd 0x2cc0ec42d388ba 0x48a0ecc38b070e 0x256445142df817a)) (q (w 0xb9622e877c85c3 0x1f604e807d085d 0xbae27580e50321 0xa3a0fdc1fb052d) (w 0xf425142ef846e 0xb94175c4eb05d6 0x7ce1f581f285cb 0xbc62678a3b0c81))) (q (q (w 0x5461ea83cd02a1 0x222c11484db031d 0x17943e486650f56 0x25d40a889290bce) (w 0x64417282c905d6 0x22340c7415189d6 0x200217ac4eb0026 0x25543d5822901f2)) (q (w 0x5440c482f50cca 0x25d427582c90322 0x86a07cc2e505d6 0x8e40b287ab0a8e) (w 0x48c1c789750452 0xb9407c82d305d6 0x8c40c889550b52 0x81c2758013031e))))) (q (q (q (q (w 0xbac09180f905a6 0x15ba114c66502a3 0x1b3437e8487155a 0x544415850b0b82) (w 0x13a410e81910462 0xe3c45084630172 0x63c172822900c2 0xbac09184eb0026)) (q (w 0x18622d80f905a6 0x1b3437e848713e1 0x1a84415850b0cae 0x2284231823102a2) (w 0x13ac009818f05ca 0x2a3455a81a70452 0x48c07c82d300c2 0x7dc0c7406185d6))) (q (q (w 0x226c14a8523058e 0x3e41698393025a 0x13ac0c880610312 0x88415e804c80c3) (w 0x18411384eb0322 0x18407284a280c3 0x186275819109d6 0x2e621281db0841)) (q (w 0x1ec2072c2571061 0x158414a40f988f6 0x1d1c23d87b10e76 0x183c39f87c70a46) (w 0x54611b8741080a 0x44439e80f902bd 0x3e639f87410282 0x1320afc741080a)))) (q (q (q (w 0x139c291874713ee 0x3b40af873b071e 0x1cea0afc70f0d66 0x3b4274838f01f2) (w 0x1c3c030815f0872 0x3e63a0840502a2 0x1a3439d415f846a 0x626331860d0426)) (q (w 0x4441fe82d90e75 0x6243a380130e7a 0x15c42fc80c5013e 0xf439f802f12fa) (w 0x8740af87230282 0x544387806101f2 0x5940c140f98e82 0x2bd440786c28223))) (q (q (w 0x7520a8c2b308ba 0x100c056415f8806 0x2b63a287810e66 0x1162d7864b0089) (w 0x60e1e7834107f5 0x1b0a0c4c48f08a5 0x16643a3418f8566 0x23fc2f585af0ee2)) (q (w 0x1dc43a382c902ca 0x644264805e8323 0x1e0a02fc7470ee2 0x1d1c112803d0ab6) (w 0x3c43c787350e42 0xe3c05a8a788323 0x50411580c4816b 0x494201860083ef)))))) (q (q (q (q (q (w 0x1e0c09180d50eca 0xd6c05e4213817a 0x13c412480828443 0x241c2ec82370cae) (w 0x48c201877b01aa 0x1e3c0c882210f06 0x1d92041c35b01e2 0xd40c8808301ae)) (q (w 0x22940d885e28107 0x1dc43c181230ef6 0x2f4078878f0eca 0x1e0a06bc2950106) (w 0x1cd406b872100be 0x3c43c7803d0106 0x3cc07a80c680bf 0xdc402082b88107))) (q (q (w 0xa84214404186de 0x2fc01981fc81af 0xa7414f40338872 0x3ce35b82b8817f) (w 0x646368869b0f41 0xe541ad82051161 0x4b4078878f0426 0x118c2a7405f80be)) (q (w 0x4b627884ed04ae 0x24b20d8c03d0e09 0x8dc07641fd80c2 0x3c40d840ed8e02) (w 0x81607887048363 0xe32109c21f0dc9 0x29c37882cf10f6 0x1dc03d80c5013e)))) (q (q (q (w 0x21542fe884900ea 0x1b7437280650426 0x1702053c1b10e02 0x1dc130829710a6) (w 0x1b94374821300f2 0x29e05380ed00ef 0x1d40bf81650dc9 0xec053852f00f2)) (q (w 0x15c01c8059006e 0xde2e0859100aa 0xdc14c824f0dd1 0x1c0201bc2050426) (w 0x28c201bc03700ee 0x215c062405590ba 0xf341ea81b480af 0x154097870080b3))) (q (q (w 0x241a03ac0370dc2 0xec01b807b001a 0x48c37a82b30072 0x1d402a87010dda) (w 0x3421c8828801b 0x15438080370dc2 0x1c0401b86e1046a 0x1694171400d80aa)) (q (w 0x1bc402c89bd0bf6 0x1dda006c075001a 0x24f452d403781e2 0x94080403989aa) (w 0x1ae201dc6d10046 0x1b54306882d106e 0x8c012886f01e2 0x16626786d080ab))))) (q (q (q (q (w 0x15a01dc0550075 0x15600f80210282 0x146428b8b0b03e5 0xec01e86c880af) (w 0x1b2203ac0f10daa 0x285203bc03b086a 0x16200fc01f004a 0x229c00f402580ea)) (q (w 0x7e01286bd0c8e 0x1b42012c0550d59 0xe61a880750072 0x2b042d7864b0f25) (w 0x1ad4011802104da 0x2bc202ac0750da2 0xe440ec8ab10276 0x1b2403b80390d82))) (q (q (w 0x4c362801f0076 0x1ad411180550db2 0x88c01280750da2 0x1ac403a86d10d6a) (w 0x1d402286d0803f 0x8410c401f803e 0x1ad4111801f0046 0x45200fc0750da2)) (q (w 0x8611f824701de 0x1fbc12381ad0889 0x234045859b0b1e 0x9fc19689bb00ba) (w 0x1afc13b89c70036 0x3400f85b30f4a 0x965aa87828047 0x10c40e180cd02e1)))) (q (q (q (w 0x1244157403980ca 0x1163c88a1c8077 0x15633289551001 0x238a02cc00d0f45) (w 0x342a44075801a 0x1e6006854a80ef 0x14ca03dc00d0a9d 0x3402e408d801a)) (q (w 0x342a6405d803e 0x3429a40a7803e 0x7c2a940c5803e 0x3419340cd801a) (w 0x343cf40ed803e 0x7c3dc40ef803e 0x4ee00f85308203 0x5fe00f800d13a5))) (q (q (w 0xa0d6c01f1209 0x344dd4003803e 0x7c4e241b1803e 0x7c50241b5801a) (w 0x7c4f541d9801a 0x84e00f89e6840b 0x36a10cc00d1591 0xab206dc00d003e)) (q (w 0x2702110c01f001a 0x9ca112c01f001a 0x27c2113c00d003e 0x23d2114c00d003e) (w 0x222118c01f001a 0x3401f4089803e 0x3400f816c807f 0x7c006804e82db))))))) (q (q (q (q (q (q (w 0x8e60068588809f 0x9420b7c00d02dd 0xb42128c00d003e 0xb52139c00d003e) (w 0x18a13fc00d003e 0x64200fc01f001a 0x340964063801a 0x4b60668074801b)) (q (w 0x1d20c8c10100e9 0x1d214cc4f5105e 0xa7609f81390af2 0x2d9c1e680130eed) (w 0x11ec34b429f8eda 0x1cfa156c6a30d26 0x9e38c8773004e 0xf2c1e889310eed))) (q (q (w 0x8ce1198aec855f 0xb1e04c861109f2 0x712168c5d100e9 0x148c3ec81930662) (w 0x7dc05880c68327 0x3f2058c1410456 0x2aea037c06f00d6 0x200c32b82290462)) (q (w 0x142a0e2c5d50bb2 0x121c0b381f79336 0x1d408080cd04de 0xd7c0488093069a) (w 0x250c23b81c506ca 0x2c040a082b3059a 0x24602184650806 0xdf428584870199)))) (q (q (q (w 0x200c08f82990462 0x17e42fb8955105a 0x2c0423280910bf6 0x17c3b984030086) (w 0x24634784db025e 0x2443bc84cd006d 0x19840ff87668123 0x148c21c80910e2e)) (q (w 0x24409787728123 0x34c39e40918cbe 0x10e4291828f0e2e 0x2443ad82350ece) (w 0x2443ad82070cbe 0x944127804c8123 0x2f43b984031602 0x244395868f02f2))) (q (q (w 0x17c3bc835b0e7a 0x1c5a049c4cd006e 0x8ac30440d3852a 0x1de402680910e56) (w 0x34c02f84cd006e 0xde049875b0122 0x34e078803d0ef1 0x1d9a0b3c53d0dcd)) (q (w 0xffc38b82c912da 0x148c048872b02ce 0x100c0788779006e 0x1cf402680d30ee6) (w 0x34e2b580ec8123 0x2c203dc07b0b45 0x34e01780e901a6 0x14fc09084fb0e2a))))) (q (q (q (q (w 0x19743ac85730b52 0x2cb416980430cae 0x223c3b48729006a 0xf3c02684330872) (w 0x4c04883cd07a6 0x10cc2e740438796 0x10e02189ad0796 0xf3402f80130121)) (q (w 0x59e3b580e987aa 0x1da20bcc0e90e51 0x2c3441540e981d2 0x17c136803d15fa) (w 0x6bc32f81790026 0x3a40e384fa838b 0x93c32f81790286 0x7144d6804d035e))) (q (q (w 0x116c38140e98796 0x1c40c485a7038b 0x29b402d815b0416 0x169c0e284be80b7) (w 0x2bf432784fb03ea 0x17c021821f00b6 0x59c44781af049e 0x5e2021c3cb01d2)) (q (w 0x198a021c0430cbe 0x11e411d805b944a 0xf2c447805f0086 0x10e02680e902ce) (w 0x5e401e8b7315f9 0x1340d7801300be 0x1840f788c881d3 0x59e009805f02ce)))) (q (q (q (w 0x59c5598b370971 0xf2c11a8033156a 0xf40748123009a 0x10c29189ac8067) (w 0x1bc28e40338066 0x3a629188328087 0x5ec1f6838300f9 0x125c42d80e90fb2)) (q (w 0x261203ec5230866 0x31c088876306ba 0x1c7c16180b5005e 0x21241ff896d0582) (w 0x55c10f85ad0806 0x1d1418b84390e66 0x7cc12f804d03c6 0x148c3ec817b0a32))) (q (q (w 0x1d8a05ac07d0f02 0x2444f181f90c4a 0x1e1c20585230026 0x1f43c080b50922) (w 0x3a421c80ac81d3 0x1f405a8479009a 0xa40b28744815b 0x10e421987330f02)) (q (w 0x4c0488351058a 0x64a014c0ad0ede 0x2d624b814300de 0x2d40a985231131) (w 0x1dbc009809106a2 0xa626d8029015a 0x912056c1e702e1 0x271a074c2950872)))))) (q (q (q (q (q (w 0xa40de411185c2 0xa408e414381d2 0x4760a180e9071e 0x1d8c15981d70f1d) (w 0xa408e8123006e 0xa405e40378e8a 0x1d8a014c037023a 0xd6c16f4037920e)) (q (w 0x2f40c28090817b 0x195c13183fc823b 0x241c40585d90bf2 0x47608e805f07a2) (w 0x24e08e80bd0125 0x2d205ec8370099 0x24c21986030726 0x2d60498523021e))) (q (q (w 0x10e02181710855 0x10aa03ec07d0125 0x10e250804315d6 0x5c004816d0e19) (w 0x5144a189f9010e 0x17f41b0835f074a 0x196c30285d90b8a 0x10c59686570ca2)) (q (w 0x24c00980910696 0x4bc05a807d0066 0xaf438640098866 0x15cc29f80d2802f) (w 0x195c32e8265079e 0x2c0a0867d124e 0x13ac391870f02c6 0x13404980130122)))) (q (q (q (w 0x18437740438d66 0x4c048834b12ea 0x57a03ec0930012 0x5c3e6834b02ca) (w 0x7a40e0845b0086 0x7cc28c825f03c6 0x223c24884a50d66 0xdd44b6804d00fa)) (q (w 0x148c00480130122 0x241a021c09309b6 0x116c228407d8b92 0x12441d182e700fa) (w 0x5442ea877d0b8a 0x4c048834b120e 0x2404980430066 0x4c4296820e80fb))) (q (q (w 0x148c44784910a32 0x73a043c0430126 0x25d4030834b0b96 0x4c048807d010e) (w 0x10c00480330126 0xac0f8820e8013 0x232c261402b8a46 0x21410b404388a6)) (q (w 0x2ab448080fa80fb 0x1c40ae8022810b 0x18fc3d788030c82 0x18fc40181aa810f) (w 0xa4a049c6490bfa 0x2d61a283f902de 0x1ebc13580ab0525 0x2ae325853f0c7e))))) (q (q (q (q (w 0x34e0b582690429 0x15a087c7eb0425 0x1d1202bc4690922 0x1ce4004811d81e2) (w 0xa5421c82ef025f 0x58c4934131825e 0x50407887450287 0xca0a2c1310e1e)) (q (w 0x1d140978145040e 0x1824026414581e2 0x514098870f0d66 0xf2c0a1411d823a) (w 0x1c3c0a080f9111e 0x3c43a2812f0262 0x26c407cc11d0e8e 0xb9c22d81e0823b))) (q (q (w 0xec22c84530e8a 0x2d74160864d015a 0x47431f88871252 0x12440ba873d035e) (w 0xee00982850e76 0x2c202bc52100ad 0x118c04180770ad2 0x13b4278813708ca)) (q (w 0x21242fe80570e8a 0xb6c3208649105a 0xe4438789a1005e 0x5d433f803b06ea) (w 0x38201dc0f90e86 0x1d0c02b874502c6 0x15e07c839b01f2 0xb0425084350851)))) (q (q (q (w 0xa1439d892916ba 0x6bc3d680130e7a 0xec39180570722 0x85201dc0f90e86) (w 0x47c1394057902a 0x88c39e40838806 0x47604887770163 0x47404884d10eed)) (q (w 0x9ec0508058823f 0x101448b412f938e 0x88c051881c8263 0xf7c05385f2826f) (w 0x516573877a8287 0x190441688370e99 0x1de40488777099e 0x238408f4145828a))) (q (q (w 0x5460ce8364823f 0x1e42b182b306be 0x202c41684ed08c6 0x134c12a82570c82) (w 0x1ddc3ad868f023a 0x106a0a9c0bb0122 0x159404681b70376 0xd94264834f012a)) (q (w 0xacc405884f06be 0x134c32080bb0d1e 0x5143ad80910eee 0x57e07a85e082af) (w 0x59e320880b0eb6 0x132446c845b0f35 0x1dec0b38157136a 0x213c0a987790492))))))))) (q (q (q (q (q (q (q (q (w 0x1ddc26986411016 0x2c40a2875b0122 0x1dda0a9c0910eee 0x1d320abc0911322) (w 0x1d320b3c73d04c2 0xa4c556829d0482 0xd3c2d9868f02ce 0x192c29f811d02ae)) (q (w 0x2443bb84cf0c82 0x4760a2875b02a6 0x118c3bc80050f35 0x10420abc45b0606) (w 0x133c320811d0992 0x2443bb81450eb6 0xa7208ec77b02ae 0x22c0d4810d1226))) (q (q (w 0x90411f8057027e 0x9842f882930522 0x213c347873d0446 0x18fc3d786410b66) (w 0x474267864b0a7e 0x5143ad80910eee 0x50a08ec74d02a6 0x28c4a184010646)) (q (w 0x17c40df829703a2 0x1cf43a6826102fa 0x18fc3d78141045e 0x192c29f86490bfa) (w 0x1ddc08e87170826 0x22c14e40a38122 0x90414982910352 0x1ebc29f85f1047e)))) (q (q (q (w 0x190431f864b0b66 0x2d4077408b84c2 0xa5c20081d3023b 0x17f4133868f0282) (w 0x2374325853f0c92 0x50e31f880312f6 0x4a427080870e55 0x21044d681430e2e)) (q (w 0x24c401897b10da 0x99c28284d30c7e 0x1de404887770146 0x40d84087823e) (w 0x1cf4011c8410046 0x23743d780930c82 0x18fc401826710da 0x28c048877709a6))) (q (q (w 0xad43038080823f 0x92c126827f00ea 0x47c0a0891d052e 0x19043ad82670d1e) (w 0x14fc32485fd0126 0x200c4bd88dd0c96 0x28c04384d30c7e 0x1ddc05880910eee)) (q (w 0xd3c0d840818122 0x76c10d4087919a 0x2462b380cd148a 0x1f404a80f50789) (w 0x1d3203ec0910abe 0x8040e540818102 0x33c08580fe8123 0x1c8405780990722))))) (q (q (q (q (w 0x93404b4093813e 0x24c01781410b06 0xc2b48565006a 0xd6413c80d5035a) (w 0x277c2c7834b06a2 0x190439a839f0be2 0x1924424863f0f5e 0xba424684468007)) (q (w 0x189c03c818308be 0x19242fe86410c32 0xba40c8402f880a 0x17c3c6409385da) (w 0x28e0268752812b 0xc74058c30f08a1 0xa2067c36d0ce2 0x9c3b4403d807a))) (q (q (w 0x13ec36585a6804f 0x3c401440d5809a 0x11aa06ac0d501eb 0x78c0d181c1020a) (w 0x14641c781f303d2 0x148c248802b094a 0x35606a802b911e 0x3fe06a84db0e51)) (q (w 0x10e410e8295002d 0x148c3018029104e 0x3fc1c7804d01e2 0x2f4014401781aa) (w 0x9dc506882d01e2 0x2f602f804d071e 0x2f605e82950d65 0x29744e389fb1465)))) (q (q (q (w 0x2f206ac04d01f2 0x2f61ba80f9002e 0x1c6411582bd01f1 0x13408980bd0e5a) (w 0x2f60788029006a 0x195c2d484fb01f1 0x1c9c3ae80ff906e 0xa4004804d017a)) (q (w 0x3fc39340bd81e2 0xf207fc009009a 0x1c1c014403d81e2 0x2041e8804d01e2) (w 0x41602f803d05ae 0x1d64330843901fd 0x20dc32b85e5114a 0xf401480090eba))) (q (q (w 0x3c402680130102 0x9740204113820a 0x147c01a81870422 0xa3c1ca80991442) (w 0x8dc08281130242 0x1acc0b980d48083 0x10406ac05f034a 0x4160148033007a)) (q (w 0xcc02d897b0099 0x134014852300be 0x16c10380bc80b7 0x8d405e405b807a) (w 0x44e02d803d104e 0x44c02d865f0209 0x352015c0f10056 0xcc1fe405b8066)))))) (q (q (q (q (q (w 0x196c2fe87130282 0x356004804d106e 0x136c49383d100bd 0x1c4c07f824f0282) (w 0x3c401480090eba 0xac09180810082 0x16a015c04d007a 0xf40788029017a)) (q (w 0xafc51285e28083 0x35401980170512 0x13407c80410026 0xf40788029017a) (w 0x2f40208013004e 0x4c0404017807a 0x10626d8016804f 0x1c2a019c03301e9))) (q (q (w 0xcc078802900c2 0xac026804100be 0x2415587068057 0x81c014805f0246) (w 0xf402680f109b6 0x3a400bc02b002e 0x1d642b080bc8057 0x20432b85e5114a)) (q (w 0x24091875d106e 0x5c07880290056 0xe9a004c04d007a 0x3143164017844a) (w 0xd4414f83a28053 0x2400980810eda 0x2b6403f87428057 0x102402740338012)))) (q (q (q (w 0x23ec3c0403d880e 0x257c05880048083 0x11a4290849109fe 0x1dbc3d68928809b) (w 0xd6408084de809f 0x16e2c781df0f82 0x1e2c3a9867d0e39 0x16c07d405f8012)) (q (w 0x29ec042840302d2 0x13b400787810e8a 0x20b43d788490a7e 0x190431f86490c96) (w 0x17e019805f161e 0x16fc3a986e70e85 0xbfc369897d129a 0x17c12f851d0796))) (q (q (w 0x17e00480130102 0x17a03fc0091635 0x2c6026845b0922 0x2f63b1834b0081) (w 0x2f41bb82a91561 0x4c04088c50f02 0x2ac40ca81a2817b 0xd2c11f8761018b)) (q (w 0x16c43a1863104c2 0x13b412784030ca2 0x2f43c587530efe 0x124400980810162) (w 0x2c6004845b009a 0x100c05ec3510ddd 0x243c5877f0eda 0x1dbc1a8804081ab))))) (q (q (q (q (w 0x116c05880d5118a 0x1060098081009a 0x30c536820b0fbd 0x11b40208119096a) (w 0xa9403240418026 0x2c602082cb0c9a 0x1d4c015802d106d 0x1e72015c0090f16)) (q (w 0x79c02882fd083a 0x114c00980b10416 0xb602082cb0922 0xd4432085e90745) (w 0x1dbc16280b1899e 0x147403382808187 0x1142033c49103e6 0x80a06ac4910082))) (q (q (w 0x35417e80510616 0x124403380410026 0x146004802d0876 0x19e02880411615) (w 0x1d4c3988b710831 0xcac00f40d58012 0x5942fe87f504ea 0x1c9439b864908ca)) (q (w 0x134449686830e9e 0x2b8c06a80450f22 0x14741e58009039a 0x1244026802d00a2) (w 0x31438e401f80ce 0x1d0c13086e7047e 0x16c429f89070ec2 0x195c328865d0bb2)))) (q (q (q (w 0x2043a98837049e 0x4c026878b0922 0xc6407940458012 0x1460208af11562) (w 0x100416e80b901dd 0x50404b80cb07a6 0xd6c0288711129a 0x17f442486470f92)) (q (w 0x88c41b84030c92 0x2342b2807702c6 0x118c278825708ca 0x20b437c887f09da) (w 0x2042678641109e 0x13401680450026 0x19c4a5874880cf 0x133c320882d106e))) (q (q (w 0x19e02280130102 0x17c1618aad03f5 0x84c3b185a100a2 0x163c06981690696) (w 0x1d143698223042a 0x18fc3d781750922 0x21fc201864b0a7e 0x1904427882d0df2)) (q (w 0x1140098081099e 0x19c026802d003e 0x1fd4195848a803f 0x34c1098169121e) (w 0x1ebc32387c90b1e 0x13a022c4d10c7e 0xb9c015404f89ee 0x88c022402b88a2))))))) (q (q (q (q (q (q (w 0x18ac03c80cf0076 0x21fc276800d08c6 0x95c12a884f105a 0x100c26780e10c82) (w 0x4c0408505087a 0x1da41e680b0801b 0x30c0098081001a 0xb9c01580130102)) (q (w 0x124403286b708a2 0xb400f8041009a 0x1db414f814a801b 0xbc2015c0090efe) (w 0x20429b87591366 0xac28281c90026 0x36016801f001a 0x3404a87070145))) (q (q (w 0x1e2c41b80a28027 0x206c032401f8012 0x2412087528057 0xb406c802a805b) (w 0x16c43a98267049e 0x2041e5801f0ca2 0x1e2c009809507a2 0x2792009c009001a)) (q (w 0x243bf401f8446 0xb6004871c8057 0x1db201dc0090ec1 0x241cd40418012) (w 0x136004878a808b 0x1d0a028c0090a4d 0x243c2405f8012 0x25e004869a80cf)))) (q (q (q (w 0x22e2058c0090e61 0x2457140b98012 0x31600482ba8187 0x1062065c0090f2d) (w 0x2425140cf8012 0x3a60048a0881ab 0x1a2031c00900c5 0x2415740698012)) (q (w 0x3ce004829e81e3 0x202004c009143d 0x15b403340f5875a 0x46008823881f3) (w 0x202027c04f0099 0xbec04040ff85e6 0x4161f280808203 0x202089c3bd0101))) (q (q (w 0xefc04041198772 0x4861d78080823f 0xfba040c3b30101 0xe7c1804123873e) (w 0x39e1cf80e68253 0x2cb201ec4c90079 0x87c0584143801a 0x1fea0a2c79100be)) (q (w 0x50a0a5c40b08fa 0x50e2688641105a 0x8540b4890100b5 0x14542fc89da80b7) (w 0x146411e82810b1e 0xd2c290840508b6 0x54e290866f004e 0x54c24b87bf0055))))) (q (q (q (q (w 0x9c1a5806701aa 0x54c56b803a82a7 0x247a0a9c0d50a42 0x37412041578cc6) (w 0x37409641658b66 0x120c21f83a701be 0xd5c00b40df8902 0x5e22683a30336)) (q (w 0x37a0b3c3a1048d 0x5a06fc5e907a2 0x37c30c85e9080a 0x25c033845f08c2) (w 0x5e0a9809507a2 0x5c221816710c1 0x101404b85b301be 0xf44033846108be))) (q (q (w 0x55c0a9809504ce 0x5e0518153012a 0x37e09f81390259 0xac00480550d19) (w 0x2b34286405580ce 0x46404080f101b2 0x4e61868b5681e3 0x28c13380f100bd)) (q (w 0x140c12483730272 0x482078c0950232 0x55e3f1897116ea 0x59e07a8b410101) (w 0x5b601680331239 0x19ac29f80990492 0x4140b7c04110da 0x41604a80a304ce)))) (q (q (q (w 0xb4363803313a1 0xcd408280fd0722 0x28c12480950796 0x41656f838c81fb) (w 0x3f4090892f02de 0x40c0b3815706da 0x99c08c850301e2 0x10207ec0950146)) (q (w 0x5b2081c09500aa 0x55c1b681030722 0x19ac29f824902ce 0x99c033802b1056) (w 0x253a081c0950146 0x4e407a80810256 0x140c07e810306e6 0x54c22d80170232))) (q (q (w 0x27e200bc0d50076 0x81433480750bfa 0x35604b88610a22 0x1d406d824d0485) (w 0xd3c1a682050276 0x120c22089b9012e 0x17c13b80d50902 0x91c14e83fc81ab)) (q (w 0x198c33485b30bfa 0x9dc04b834b0d7e 0x3540cd89b90002 0x17c230845f080a) (w 0x19c0a98017012a 0x53c1a780628003 0x2c40a281d5039a 0x2b9421a815b02e2)))))) (q (q (q (q (q (w 0xa6c02f84050852 0x16a42f840d5859e 0x142c05986650066 0x27c06a8479013a) (w 0x17c03282cf071a 0x3cc1ec83db0796 0xb4204ec09504ce 0x35611f8305049a)) (q (w 0x3540cc819b00c5 0x103c2d98619069e 0x20ac33286630ab2 0x99c04e802b0012) (w 0xf440338405012e 0x404a83d907b6 0x19c0a9846108be 0x8842854001802e))) (q (q (w 0x600080a2802f 0x10451f89d70449 0xb3c1534063812e 0x36e07f80f481ab) (w 0x3d205ec0bd0081 0xac404041038796 0x121c0b581f6829f 0x404228415384fa)) (q (w 0x20436b80f482af 0x59e1e980ee82b7 0xf041b982b700c9 0x10a402a416b800a) (w 0x12d425882a108d2 0x184428083730a06 0x1040b5823300ca 0x5142708099099e)))) (q (q (q (w 0x88c0d7416b8066 0x694455816d81e6 0x20140b5416f8a0a 0x51427080411506) (w 0x514270816f0066 0x2b9c3a340338066 0x8ca0b5c0330446 0x2b9c04a416f84b2)) (q (w 0xce019816b02e3 0xdba0b5c09b1099 0x225c3904045808a 0x5e615486c282e7) (w 0x140c426809b06e6 0xb40a082930492 0x1814000806715e2 0x5ee335853f0cca))) (q (q (w 0x1c07884b50671 0x292c02a80810256 0x604016809906e6 0x5ec020812300de) (w 0x1434282803315a6 0x1be02f826d0796 0x4840158a750209 0x19c0bd8ac51056)) (q (w 0xcc578805f04da 0x89407e406f80de 0x15451f814d032e 0x92447c87ef047e) (w 0x2d5c28180a30606 0x9b428280970066 0x19942f285a901e6 0x10444686630b66))))) (q (q (q (q (w 0x3c6033805f00de 0x2641b980d70635 0x12c4020805501af 0xb456980f1096a) (w 0x17c03780410302 0x17f41e8807e80ab 0x15408c8ac50cd2 0x5e4558406f80be)) (q (w 0x4033806f00ff 0x17c56286650c0a 0x102037c0550232 0x15408c806f07ba) (w 0x5c402f826d01d2 0x36407f808080ab 0x16cc4018241158a 0x92448e85bf0b7a))) (q (q (w 0x17c5ab85030146 0x1bc0f6811880df 0x17c019802d0282 0x32c04a805508d2) (w 0x18c086406f95ce 0xa440a6813f0352 0x8543f7823f0526 0x17942d985fd0a7e)) (q (w 0x19a433580a90b52 0x2a0c08886650cc6 0x28c124804101e6 0x26402f85031486) (w 0x292c55880628153 0x11c42288195048e 0x2b3c05180cf091e 0x16a42f285b30bfa)))) (q (q (q (w 0x2c433286630cd2 0xb1c56283d1034e 0x2a408c86110786 0x11a404a80cb00de) (w 0x10f402f803315ce 0xdca02ac055014a 0xddc3c1406382d6 0x2dac411810280df)) (q (w 0x694269863f1006 0xae40e1806f014b 0x12d425882a91496 0x140c22d806308e6) (w 0x1be02a80330a02 0x3b2054c1a51045 0x52c0b48a590426 0x1e0c0be81370d9e))) (q (q (w 0x1d1c39087570f12 0x1ebc424800f0152 0x18fc32487c91006 0x2a626986410c8e) (w 0x292058c2a1024d 0xcc06280d71496 0x11425884b500aa 0x140c280884d0136)) (q (w 0xaa4031404580de 0x116c0228789115e 0x11657380550a06 0x11602284690a05) (w 0x5cc3a380c90ee1 0x200c44381a51046 0x1dc2031c4d30c7e 0x462037c3cd07a2)))))))) (q (q (q (q (q (q (w 0xcc02a804500c6 0xb7402c87f480c7 0x262c06080c70142 0x1c843a387830282) (w 0x17f41e883d3079e 0x134c3248849001e 0x26e56f812680b3 0x4a4036833511bd)) (q (w 0xcc03280a901aa 0x1141e0811900aa 0x2c415c406d80c6 0xf04031806d06ce) (w 0xd440254063808a 0x1e243a387710e6a 0x18fc40181a51046 0x5243f9404b89b2))) (q (q (w 0x1d5c202813d0006 0x208c35187890e8e 0x69431f88030f5e 0x12c55882a909a2) (w 0xcc031809902de 0x114308811900aa 0x684003400395ce 0x8344ce847105ee)) (q (w 0xa0c0738132800f 0xf0c0038147016e 0x19408c81230c22 0x16441181ea8097) (w 0x18fc32488030bfa 0xcc04d81a509a6 0xda4047811900aa 0xc02580650536)))) (q (q (q (w 0xb3c01c4059808a 0x47201cc065091e 0x25344c580d3079e 0x1c843a387830eae) (w 0x17f429f8823001e 0x192c40187af1092 0xe4269863f0c92 0x194003806b0216)) (q (w 0x46402a8033034a 0x16402583c30c22 0x1a52007c0450006 0x544eb8a35007a) (w 0x1d1c3ab806f06a2 0x17f441186a30ee2 0x17a440187af110e 0x1364320863f0c92))) (q (q (w 0x2cc33d4015834a 0x2ac41c882b9000e 0x2640b78035002a 0x46402a8033001e) (w 0xc0d383c10786 0xe57380450c22 0x8241b9813902b5 0x141e0847304b6)) (q (w 0x160c0b940078006 0x6941248055000e 0x1d5a003cae70006 0x1b1c35187470116) (w 0xf2c269863f1006 0xdcc239813901ea 0x26418182490066 0x141e0800700aa))))) (q (q (q (q (w 0xa8c3c4400f8006 0xcc00789930ee2 0xf04003805515e2 0x3e00181a5000a) (w 0x204095820d08a1 0x11bc1e080ff01ea 0x26440d4803c802b 0x2ac11f835102ca)) (q (w 0x1a8c3a387570ee2 0x221c29f88230522 0x192c2d988030f5e 0x5426986410c7e) (w 0x92401981a5001e 0x1c02a8af10606 0x2b9c00180050782 0x1e01484888007))) (q (q (w 0x133a007c22302f9 0x6cc14940159516 0x32c2854029852e 0x44c00289728067) (w 0x36a01ac95f023e 0x240420b40398226 0x57c149403d88c2 0x244c01e807501be)) (q (w 0x213c405853f008b 0x134c025c6410c96 0x120c13383d50d16 0x5b41ed822107b2) (w 0xf543ac8b65002a 0xf543b589ff0006 0x27c05d8068802b 0x200c3d789c70046)))) (q (q (q (w 0x134402ac6410c7e 0x1d2439c822300b3 0x1014341804480c7 0x14fc320880b109e) (w 0x112035c4d30c96 0x14fc03580550cfe 0x1904325884f1016 0x1014001806309a6)) (q (w 0x1732022c4830442 0x133c16086470566 0x51401884350852 0x150c022822f045a) (w 0xc03184790442 0x1d0407c80588063 0x141c00180310ea2 0xf6c1ec83d50796))) (q (q (w 0x219407b4015802a 0x201c39c4015802a 0x12c3c94031826a 0x120c110873f0446) (w 0x141c1ed83d908f6 0x119c084852a808b 0x1c6c2c38a490052 0x188c2d186470f92)) (q (w 0x2141ec83db00ba 0x12e269864b0a7e 0x12c05d807d010d 0x18fc32587af0a7e) (w 0x1d043be84d3090e 0xf641ea804501f2 0x25d4156850707b6 0x1140d28866808b)))))) (q (q (q (w 0x54001803109d6 0x133c143863e802b 0x1160aa84168063 0x1d7a00ac0150061) (w 0x1243b840319296 0x1e2420287470446 0x12600180150eca 0xfd405780b50ad1)) (q (w 0xe3403482c10176 0x6942f8809f0236 0xc3b286a30eae 0x18fc3d78647114e) (w 0x88c1e5864b0a7e 0x1a1402483750e8e 0x543b28789080a 0x112024c6410006))) (q (q (w 0x1f92022c40508c2 0x1904427846111ee 0x1922025c64b0a7e 0x54444f4055953a) (w 0x2364230808d0aca 0x1a8c4898055024a 0x202c4278789080a 0x19242fe89f90c82)) (w 0x12400180150eca 0x15899e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15704457325),(1,2072789),(2,16980213949),(3,4095654622004349616158),(4,1053968765165699183),(5,208915598770235),(6,2089195),(7,1396182408898207782),(8,2804103279580172009500),(9,16913358968),(10,139654957187193),(11,14353287334229856206878),(12,210015244214303),(13,14094708658021329199151),(14,11585037197538614534179),(15,572023679438250039),(16,94911081208764017685118999),(17,4650225376860451096516206047551847865478529048),(18,1720514711068131422),(19,2089050),(20,96725281468821115693760544),(21,15436021862),(22,10201530392),(23,65804432571767144817624442097174282244),(24,1053958869158281307),(25,1720514704156065902),(26,140754468823130),(27,1531362425999163483),(28,1139539913240846426),(29,14228062292),(30,107606204343848211021496365),(31,37480722275684917994291204),(32,14362280022),(33,77380034168494071563534504),(34,195720250761257),(35,767588114283866921491436601399),(37,13909326973365737857056),(38,16912449656),(39,1135024762163880027),(40,17249059068),(41,13691617436),(43,107605835413450544845873187),(45,567644163431758776093975784472674541281284),(46,222656339492894),(47,983094),(48,15704498285),(50,194),(51,15704457322),(56,11437553315291949621286),(57,210015244632155),(58,1747438439814627332),(59,1769956437951479812),(60,1783467236833591300),(61,1373639670742876164),(63,13135050171509342306411),(65,69293758047160790948467845551450456068),(66,11806461199358034903085),(68,3136320315491635994658),(72,8707709974640019710116),(73,264946674236677399775751061508),(74,17046683768),(75,983045),(78,76775312481781791939272763),(81,983098),(83,220457316237342),(86,11476992167),(92,16040001635),(94,7895769479479055630427),(95,27984961603),(97,138553901514876),(101,17046634559),(102,213860246470686),(104,9445804952206936760491),(105,1396172513092231215),(112,8389599292),(114,68727597367325),(116,15704457315),(117,68723436609561),(119,215509513912350),(121,14362280031),(123,25636626542),(125,66527702081572),(127,129206375243866),(128,129206240960602),(131,13355929156956256428111),(135,1788045606406217762),(137,139103053652058),(138,1270064574820999191),(139,15436439719),(143,139103053258842),(150,23576857594774246886965252),(151,421971238565678108005770425815823108218884),(152,23891632205),(157,1787965338231652356),(158,11438125272444625674278),(161,140196122140728),(162,1376313),(167,1032508491137142566283863613495),(169,69825901027375),(171,1071986469458436186),(177,16911933494),(179,1765463286839099438),(187,572017632728244265),(191,225330175238654026754770034692),(198,96725650403704239823364122),(199,195720318378069),(210,2080831),(214,1769950939722170372),(218,314460346836157933512206548996),(220,25637544063),(225,1071984270166909123),(236,6896229738623997239903726631813124),(242,1720444883556589615),(254,128651250049080),(258,1751946989861617668),(265,1787979085415464964),(268,255041340828965974745089818628),(275,1765453939111059511),(297,208915598368797),(325,129208187412695),(326,4686036004055584063548),(353,138548666662945),(404,106395655219750747506909202),(407,1712331),(446,25636626463),(469,13355938164705535516714),(505,13209012797536503578694),(603,59380205314133),(637,1396172513293557801),(671,3547457),(684,28253634642),(698,138554169589859),(701,3219739),(710,563009331009085466),(711,27985199186),(714,3219755),(724,3449143),(728,3383611),(729,3416379),(738,3383643),(756,3416411),(766,3514721),(768,53881774686276),(770,3449189),(780,3416427),(781,3481963),(788,8389484629),(792,27716763730),(842,544989437089210424),(846,210015244001311),(861,141303016661194),(867,25636626526),(871,1612347497383387183),(873,16912449599),(969,25233924151),(983,3383607),(992,11437445230550160171049),(996,3481959),(1007,129208120066218),(1010,195720318345252),(1017,66527634685988),(1025,3383679),(1029,3416405),(1032,1720571878760570927),(1041,210015244476478),(1045,1720444883825385534),(1046,3416445),(1056,210015244378174),(1057,25703686199),(1063,3416421),(1068,210030344265807),(1078,210015244443710),(1087,23892639749),(1093,210015244501047),(1124,572025879535648827),(1167,210015244476475),(1170,66527702040612),(1174,68727597793336),(1189,8120918101),(1197,13208364209366475661353),(1205,25703718972),(1213,210015244501051),(1223,210015244181535),(1234,11806479191216354689072),(1236,27985420365),(1242,186922681647181),(1243,25703497810),(1244,4685914399168258334775),(1251,11437553315291949621270),(1255,25301065757),(1276,23623090205),(1294,68727597391928),(1299,208915598368813),(1301,1603350193733214249),(1303,130857723322443),(1316,207264854679577),(1331,1342130966160039973),(1341,1396254431271911462),(1365,66527030706212),(1368,118211795779737),(1394,1071983719337189542),(1396,130857454854359),(1407,1144052858179518559),(1430,25503285373),(1434,138546988941375),(1451,139104060408012),(1453,116553870204987),(1458,117656267776058)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2454614 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x28a024c88b00bd 0x19c001803b013a 0x63c01d4055802a 0x12433286050006) (w 0x40338055012a 0x10d45744049802a 0x2544db803280ab 0x25407480490012)) (q (w 0x2243f24059802a 0xeac05181970336 0x199433186050c32 0x25402f803302ee) (w 0x2402c80030076 0x19c024802b012a 0x7a00ac0150002 0x7e39c874907a2))) (q (q (w 0x123c019c15700c9 0xca024c01508d2 0x5407b846908f2 0xce267863f1006) (w 0x3ec55582b508cd 0x100c10280890c3e 0x4401f80fa80b3 0x4fc12682928023)) (q (w 0x1644da8010807f 0x4f427d8169007e 0x1e0c0d28757010a 0x202c3d7853f0092) (w 0x1e4c320863f0c96 0x1a8c3b287470446 0x10f400184eb0066 0x86409e4011802a)))) (q (q (q (w 0x762019c5a90ab2 0x213c405841b0652 0x1c412385a714ce 0x18041a7821901c6) (w 0x15ec2ca8075056a 0x100c06680ef0abe 0x17ec332803f03ca 0x69c01985b50b82)) (q (w 0xe45ab811f00a6 0x10f41e583d907b6 0xc01d809708d2 0xac201805f0196) (w 0x25400a80a30092 0x6340cf40338022 0x15f42cb8021022a 0x34c4fc81690276))) (q (q (w 0x17f429f813d138e 0xd341a785a90b66 0x199433186690cd6 0x10f4019850d1372) (w 0x32c001803b012e 0x124015840300be 0x4404a80150146 0x40435d818a8067)) (q (w 0x5640488065022e 0x2d5c08f80530402 0x1601a8469000a 0x198a01ac3cb0071) (w 0x92401a850d029e 0x1408980ff0a06 0x28c019821d028a 0x25400a84690092))))) (q (q (q (q (w 0x16008805f0196 0x208a008c94b0ec9 0x6943ab87371086 0xe8a019c0a3000a) (w 0xd62f480b9145e 0x46008894b003d 0xd2c4dc80350cc5 0xec02f83d1123e)) (q (w 0xc0198011012a 0x16002801508d2 0x43c22381db005d 0x249402b809300b6) (w 0x1ebc30c884f007a 0xd64325853f0c7e 0x134c32084050b1e 0x7410940118446))) (q (q (w 0x117c27f80790492 0x163c01e801108b6 0x1d245ad800f007e 0x213c2d987af0a7e) (w 0x134c320863f0c96 0xc34387390446 0x9c20285210a0a 0x252c013400f800a)) (q (w 0xc018800f000a 0x140068005004e 0x461e78166801f 0x9c00080e9096d) (w 0x3c001803b000a 0xe9a001c005001a 0x6b40bf80930022 0x10a002c35706b2)))) (q (q (q (w 0x114c228832f01a2 0x3e22d8061091e 0x200c13b80470a19 0x6dc20b40118f5e) (w 0x20a00ac46509de 0x1ec014401d81ca 0x1a7413889cf003f 0x54325853f003a)) (q (w 0x26a4201884f105a 0x191c3e488110c82 0x56268863f1006 0x1d52014c4631259) (w 0xc39940318006 0xd6001876e8067 0x1e0201cc0030f1d 0xc38f40438006))) (q (q (w 0x126001804c808f 0x142026c0030e89 0xc3c340518006 0x15e001869e80a7) (w 0x2cd202cc00314f5 0xc06140618006 0x1a60018afe80c7 0x58a035c0030ae9)) (q (w 0xc161406d8006 0xde001803680df 0x13a03cc0030da5 0xc009404f8006) (w 0x94c00c80828007 0x543ab4013905a 0x5d450e874f0d06 0x845338aaa802b)))))) (q (q (q (q (q (w 0x4bc2cd857f017e 0x271c02e80a70046 0x2104415801900e2 0x200c3d788230a16) (w 0x1344320863f0b66 0x134030840302a6 0x15c02180310072 0x28ac4c7801c8043)) (q (w 0x1d3c39b87570e4a 0x18fc40186470f92 0x1344320884f10fe 0x20b45138012803b) (w 0x6c1ec812c8027 0x9401482530032 0x20b451380130e7e 0x1ebc40186470f92))) (q (q (w 0x1904427887f0c7e 0xcac113401389a2 0x28ac4ad87c100ee 0xfcc201802904a6) (w 0x4c3c187470e6a 0x191c3e4882d003a 0x213c43f863f0f5e 0x4e00a84d10c82)) (q (w 0x1d5a00ac3750042 0x1a44bd4019943a 0xe4268863f1006 0x4e00a80130062) (w 0x1e402d40158286 0x2ac415487f3009a 0x1ebc29f804f006e 0x190431f864b1016)))) (q (q (q (w 0x102c02b802709a2 0x10c009800d00a6 0xfc00f401b802a 0x15c02680790d9e) (w 0x12c3e4853f0062 0x134c323864b1492 0x4c00680530086 0x6c037804702ea)) (q (w 0x540314013802a 0x2d9436340138026 0x3c00540158eae 0x190441680510026) (w 0x134c31f8803002a 0x12fc0fa89a48037 0x1440098b2d091e 0x54325853f034a))) (q (q (w 0x13b422d863f1006 0x562698641105a 0x40421a80ad0fbd 0x123c0328ae50386) (w 0x5421a828a803b 0x560098027086a 0x4c013801d0035 0x21640034015802a)) (q (w 0x208c03981dd06fa 0x19242fe863f1006 0x134421e8013083e 0x7f40068019002a) (w 0x1d40da8016800f 0x14c035803d0262 0xf441be803f003a 0x21044bd805700d2))))) (q (q (q (q (w 0x213c03080130072 0x200c325853f0c82 0xc401c84d10c7e 0x125c02a4015800e) (w 0xfc0174017806a 0x1e40b0815d0426 0x5c019804500b2 0x213c2c787af0a7e)) (q (w 0x1344320863f0c96 0x34029806b0d2a 0x9c2828057083e 0xc40098015009a) (w 0x1b40704007800e 0x132009c0070446 0x1e00380130446 0x1c04b40138092))) (q (q (w 0x400488c8802b 0xc0038013012a 0x19a004c0070146 0xe01d80030c52) (w 0x65c0cd81990009 0x9842c6823f01ba 0x102c0518631049e 0x41c32885c50b62)) (q (w 0xac27686590c36 0x1c009801500be 0x9c00680670002 0x152002c0070012) (w 0x1443680410372 0x1c04a80a304ce 0x4c051824f12d6 0xe440084009800e)))) (q (q (w 0x2c146865101e6 0x93c0288005001e 0x17c04a80a304ce 0x4c0038009028a) (w 0x181403f80bc800b 0x19c01384ed0cae 0x1400680e90002 0x17a000c013000e)) (w 0x28c000802d01d6 0x1c0018013000e 0x26 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  intro h32 h36 h44 h46 h48 h50 h52 h58 h59 h61 h64 h89 h90 h100 h105 h114 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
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
  have u25 := (R u89 Z1216 89)
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u121 (R u90 (R u89 Z1246 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1249 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1251 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1252 89) 90) 121)
  have good : Claims4 f s2454614 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z1202 120),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3775⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z1581 u91 91) u93 93) u96 96),Z2820,(R Z3910 u91 91)⟩,⟨(R u70 Z674 70),(R Z1902 u69 69),(R (R Z3207 u122 122) u125 125),Z4009⟩,⟨(R Z977 u52 52),(R (R Z2195 u44 44) u59 59),Z3483,Z4156⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u32 Z1381 32),(R (R Z2615 u52 52) u59 59),Z3811⟩,⟨Z477,(R u65 Z1670 65),Z2843,Z3936⟩,⟨(R u71 Z717 71),(R u7 Z1965 7),(R u120 Z3292 120),Z4031⟩,⟨Z1034,Z2294,Z3547,Z1034⟩⟩,⟨⟨(R u70 Z271 70),(R (R Z1451 u25 25) u61 61),Z2704,Z3859⟩,⟨(R Z550 u44 44),Z1746,(R u120 Z2908 120),Z3959⟩,⟨(R u48 (R u32 Z758 32) 48),(R u48 Z2013 48),Z3341,(R Z4072 u91 91)⟩,⟨(R u70 Z1091 70),Z2372,Z3616,(R u70 Z1091 70)⟩⟩,⟨⟨(R u71 Z302 71),(R u32 Z1535 32),(R u50 Z2760 50),Z3881⟩,⟨Z599,(R (R (R u36 Z1823 36) u44 44) u52 52),Z3098,Z3981⟩,⟨Z903,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3413,Z4120⟩,⟨(R u71 Z1142 71),Z2419,Z3716,(R u71 Z1142 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R u90 (R u89 Z1301 89) 90),(R u57 (R u50 Z2497 50) 57),Z3783⟩,⟨(R u1 Z377 1),(R u32 Z1590 32),(R Z2829 u56 56),Z3918⟩,⟨Z682,(R u6 Z1921 6),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4013⟩,⟨Z998,(R (R Z2219 u105 105) u123 123),Z3495,Z4161⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1385,(R (R Z2641 u113 113) u123 123),Z3823⟩,⟨Z490,Z1693,Z2849,Z3941⟩,⟨(R u71 Z726 71),(R u7 Z1976 7),Z3317,Z4038⟩,⟨(R u6 Z1060 6),Z2304,Z3575,(R u6 Z1060 6)⟩⟩,⟨⟨(R u70 Z275 70),Z1481,(R Z2722 u61 61),Z3863⟩,⟨Z562,(R u36 Z1754 36),(R u57 Z2926 57),Z3967⟩,⟨(R u1 Z795 1),(R u57 Z2067 57),Z3373,(R Z4079 u93 93)⟩,⟨(R u70 Z1103 70),(R Z2381 u112 112),Z3653,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 Z310 71),(R u32 Z1539 32),(R u120 Z2781 120),Z3885⟩,⟨Z633,Z1860,(R (R Z3102 u122 122) u123 123),(R Z3987 u93 93)⟩,⟨Z913,Z2156,Z3424,Z4126⟩,⟨(R u71 Z1150 71),Z2424,Z3722,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R u90 Z1321 90) u122 122),(R u50 Z2547 50),Z3789⟩,⟨Z425,(R (R u32 Z1609 32) u64 64),(R u120 Z2834 120),Z3922⟩,⟨(R u7 Z694 7),(R u70 Z1941 70),(R (R Z3237 u59 59) u61 61),(R Z4018 u93 93)⟩,⟨Z1002,Z2253,Z3510,Z1002⟩⟩,⟨⟨Z162,Z1395,(R (R Z2646 u113 113) u123 123),Z3833⟩,⟨Z500,(R u50 (R u36 Z1705 36) 50),(R u120 Z2887 120),Z3945⟩,⟨(R u71 Z732 71),(R u71 Z1993 71),Z3321,Z4045⟩,⟨(R u6 Z1069 6),(R Z2326 u125 125),Z3589,(R u6 Z1069 6)⟩⟩,⟨⟨(R u70 Z279 70),Z1490,(R (R Z2747 u113 113) u125 125),Z3873⟩,⟨Z576,Z1789,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3973⟩,⟨Z845,(R u57 Z2076 57),Z3380,(R Z4085 u93 93)⟩,⟨(R u7 Z1116 7),(R u48 Z2385 48),Z3661,(R u7 Z1116 7)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u32 Z1544 32),Z2788,Z3898⟩,⟨(R u6 Z644 6),Z1883,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z3995⟩,⟨(R (R Z945 u81 81) u91 91),(R (R Z2167 u105 105) u122 122),Z3433,Z4131⟩,⟨(R u71 Z1156 71),(R Z2430 u112 112),Z3752,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z1346 u25 25) u59 59),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3803⟩,⟨(R u90 Z463 90),(R (R u32 Z1613 32) u64 64),(R u120 Z2838 120),Z3930⟩,⟨(R u7 Z703 7),(R u70 Z1949 70),(R (R Z3259 u123 123) u125 125),Z4026⟩,⟨Z1019,(R (R Z2271 u100 100) u112 112),Z3522,Z1019⟩⟩,⟨⟨(R u6 Z256 6),Z1421,(R u120 Z2691 120),Z3840⟩,⟨(R (R Z526 u73 73) u91 91),(R (R Z1742 u100 100) u114 114),(R u120 Z2902 120),(R Z3951 u93 93)⟩,⟨(R u48 (R u32 Z749 32) 48),(R u71 Z2002 71),Z3333,(R Z4066 u91 91)⟩,⟨(R u6 Z1076 6),Z2361,Z3596,(R u6 Z1076 6)⟩⟩,⟨⟨(R u7 Z287 7),(R u90 Z1525 90),(R (R Z2752 u113 113) u125 125),Z3877⟩,⟨Z580,(R u36 Z1800 36),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3977⟩,⟨(R u90 Z882 90),(R u57 Z2083 57),Z3386,Z4113⟩,⟨(R u7 Z1127 7),(R u48 Z2390 48),Z3710,(R u7 Z1127 7)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1549,Z2806,Z3903⟩,⟨(R u70 Z664 70),Z1892,Z3200,Z4003⟩,⟨Z954,Z2185,Z3441,Z4138⟩,⟨(R u32 Z1174 32),(R u48 Z2444 48),Z3759,(R u32 Z1174 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1210 u96 96),(R u57 (R u50 Z2490 50) 57),Z3776⟩,⟨(R u71 (R u70 Z345 70) 71),(R (R (R Z1582 u91 91) u93 93) u96 96),Z2821,(R Z3911 u93 93)⟩,⟨(R u70 Z676 70),Z1905,(R (R Z3209 u122 122) u125 125),Z4010⟩,⟨Z981,Z2201,Z3488,Z4157⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u32 Z1382 32),(R (R Z2616 u52 52) u59 59),Z3816⟩,⟨Z480,(R u65 Z1673 65),Z2845,Z3937⟩,⟨(R u71 Z720 71),(R u7 Z1967 7),(R u120 Z3295 120),(R Z4033 u91 91)⟩,⟨(R (R (R Z1051 u69 69) u81 81) u93 93),(R (R Z2297 u46 46) u61 61),Z3550,(R (R (R Z1051 u69 69) u81 81) u93 93)⟩⟩,⟨⟨(R u70 Z272 70),(R Z1452 u61 61),Z2710,Z3860⟩,⟨(R Z551 u44 44),(R u36 Z1748 36),(R u120 Z2909 120),Z3960⟩,⟨(R (R Z789 u96 96) u112 112),(R u48 (R u36 Z2016 36) 48),Z3351,(R Z4074 u91 91)⟩,⟨(R u70 Z1093 70),Z2374,Z3619,(R u70 Z1093 70)⟩⟩,⟨⟨(R u71 Z303 71),(R u32 Z1536 32),(R u50 Z2770 50),Z3882⟩,⟨(R Z602 u5 5),(R (R (R u36 Z1824 36) u44 44) u52 52),(R (R Z3099 u122 122) u123 123),Z3982⟩,⟨Z905,(R (R Z2141 u44 44) u58 58),Z3415,Z4121⟩,⟨(R u71 Z1144 71),Z2420,Z3718,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨Z35,(R u90 (R u89 Z1303 89) 90),(R u57 Z2499 57),Z3784⟩,⟨(R u1 Z379 1),(R u32 Z1593 32),(R Z2830 u56 56),Z3919⟩,⟨Z686,(R u70 Z1935 70),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4014⟩,⟨Z999,(R (R Z2220 u105 105) u123 123),Z3500,Z4165⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u32 Z1392 32),(R (R Z2642 u113 113) u123 123),Z3824⟩,⟨Z493,(R u50 (R u36 Z1696 36) 50),Z2850,Z3942⟩,⟨(R u71 Z727 71),(R u7 Z1977 7),Z3318,Z4039⟩,⟨(R u6 Z1063 6),Z2317,Z3577,(R u6 Z1063 6)⟩⟩,⟨⟨(R u70 Z276 70),(R u32 Z1483 32),(R Z2725 u61 61),Z3864⟩,⟨Z563,Z1760,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),Z3968⟩,⟨(R u1 Z798 1),(R u57 Z2070 57),Z3375,(R Z4080 u93 93)⟩,⟨Z1105,Z2382,Z3654,Z1105⟩⟩,⟨⟨(R u71 Z311 71),(R u32 Z1540 32),(R u120 Z2782 120),Z3886⟩,⟨(R u6 Z635 6),Z1866,Z3158,(R Z3988 u93 93)⟩,⟨Z916,Z2161,Z3425,Z4127⟩,⟨(R u71 Z1152 71),Z2425,Z3724,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1330,(R u50 Z2560 50),Z3791⟩,⟨Z434,(R (R u32 Z1610 32) u64 64),(R u120 Z2835 120),Z3927⟩,⟨(R u7 Z695 7),(R u70 Z1944 70),Z3247,Z4021⟩,⟨Z1003,Z2259,Z3512,Z1003⟩⟩,⟨⟨(R Z189 u100 100),(R u90 Z1415 90),(R u120 Z2678 120),Z3835⟩,⟨Z507,(R u50 (R u36 Z1707 36) 50),(R u120 Z2890 120),Z3946⟩,⟨Z735,(R u71 Z1997 71),Z3323,Z4046⟩,⟨(R u6 Z1071 6),(R (R Z2327 u105 105) u125 125),Z3591,(R u6 Z1071 6)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1491,(R (R Z2748 u113 113) u125 125),Z3874⟩,⟨Z577,(R Z1794 u100 100),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3974⟩,⟨(R u50 Z849 50),(R u57 Z2078 57),Z3382,(R Z4087 u93 93)⟩,⟨(R u7 Z1120 7),(R u48 Z2386 48),Z3663,(R u7 Z1120 7)⟩⟩,⟨⟨Z315,Z1545,(R u120 Z2793 120),Z3900⟩,⟨(R u6 Z647 6),Z1886,(R (R (R Z3182 u46 46) u61 61) u64 64),Z3996⟩,⟨(R (R Z950 u81 81) u91 91),(R (R Z2168 u105 105) u122 122),Z3434,Z4134⟩,⟨Z1158,(R Z2431 u112 112),Z3754,Z1158⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z1347 u59 59),(R (R u50 Z2566 50) u58 58),Z3806⟩,⟨(R u90 Z466 90),Z1640,(R u120 Z2839 120),Z3933⟩,⟨(R u7 Z704 7),(R u70 Z1950 70),(R (R Z3260 u123 123) u125 125),Z4027⟩,⟨Z1022,(R (R Z2274 u100 100) u112 112),Z3524,Z1022⟩⟩,⟨⟨(R u6 Z257 6),(R (R Z1426 u91 91) u96 96),(R (R Z2697 u100 100) u114 114),Z3841⟩,⟨Z527,(R (R Z1743 u100 100) u114 114),(R u120 Z2903 120),(R Z3952 u93 93)⟩,⟨(R u32 Z751 32),(R u71 Z2003 71),Z3335,(R Z4067 u91 91)⟩,⟨(R u6 Z1077 6),Z2362,Z3613,(R u6 Z1077 6)⟩⟩,⟨⟨(R u7 Z295 7),(R u90 Z1526 90),Z2753,Z3878⟩,⟨Z583,(R u36 Z1803 36),Z3095,Z3978⟩,⟨Z898,Z2117,Z3388,Z4114⟩,⟨(R u7 Z1129 7),(R u48 Z2392 48),Z3712,(R u7 Z1129 7)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1550,Z2817,Z3904⟩,⟨(R u70 Z667 70),Z1895,Z3204,Z4004⟩,⟨Z963,(R (R Z2191 u44 44) u59 59),Z3443,Z4139⟩,⟨(R Z1186 u56 56),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3760,(R Z1186 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u90 (R u89 Z1296 89) 90),(R u57 (R u50 Z2493 50) 57),Z3778⟩,⟨(R u1 Z370 1),(R (R (R Z1583 u91 91) u93 93) u96 96),Z2823,(R Z3912 u93 93)⟩,⟨(R u70 Z677 70),(R u6 Z1915 6),Z3211,Z4011⟩,⟨Z986,Z2203,Z3489,Z4159⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1383,(R (R Z2618 u52 52) u59 59),Z3817⟩,⟨Z481,(R u65 Z1679 65),Z2846,Z3938⟩,⟨(R u71 Z721 71),(R u7 Z1968 7),(R u120 Z3301 120),(R Z4034 u93 93)⟩,⟨(R (R (R Z1055 u69 69) u81 81) u93 93),(R (R Z2299 u46 46) u61 61),Z3572,(R (R (R Z1055 u69 69) u81 81) u93 93)⟩⟩,⟨⟨(R u70 Z273 70),(R (R Z1453 u25 25) u61 61),Z2713,Z3861⟩,⟨(R Z552 u44 44),(R u36 Z1749 36),(R u120 Z2910 120),Z3961⟩,⟨(R (R Z790 u96 96) u112 112),(R u48 (R u36 Z2022 36) 48),Z3353,(R Z4075 u91 91)⟩,⟨(R u70 Z1099 70),(R Z2377 u112 112),Z3620,(R u70 Z1099 70)⟩⟩,⟨⟨(R u71 Z308 71),(R u32 Z1537 32),(R u50 Z2771 50),Z3883⟩,⟨(R (R (R Z627 u69 69) u73 73) u93 93),(R (R (R u36 Z1825 36) u44 44) u52 52),(R (R Z3100 u122 122) u123 123),(R Z3985 u91 91)⟩,⟨Z907,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3417,Z4122⟩,⟨(R u71 Z1146 71),Z2421,Z3719,(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u90 Z1307 90),(R u57 Z2502 57),Z3786⟩,⟨(R u1 Z383 1),(R u32 Z1595 32),(R Z2831 u56 56),Z3920⟩,⟨(R u7 Z688 7),(R u70 Z1938 70),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4015⟩,⟨Z1000,(R (R Z2222 u105 105) u123 123),Z3501,Z4166⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u32 Z1393 32),(R (R Z2644 u113 113) u123 123),Z3825⟩,⟨Z495,Z1698,Z2858,Z3943⟩,⟨(R u71 Z729 71),(R u7 Z1978 7),Z3319,Z4042⟩,⟨(R u6 Z1065 6),(R (R Z2323 u105 105) u125 125),Z3578,(R u6 Z1065 6)⟩⟩,⟨⟨(R u70 Z277 70),(R u32 Z1484 32),(R Z2726 u61 61),Z3866⟩,⟨Z574,Z1763,Z3052,Z3969⟩,⟨(R u1 Z804 1),(R u57 Z2072 57),Z3376,(R Z4081 u93 93)⟩,⟨Z1110,(R u48 Z2383 48),Z3656,Z1110⟩⟩,⟨⟨(R u71 Z312 71),(R u32 Z1541 32),(R u120 Z2783 120),Z3896⟩,⟨(R u6 Z638 6),Z1869,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z3993⟩,⟨Z919,(R (R Z2164 u105 105) u122 122),Z3427,Z4129⟩,⟨(R u71 Z1153 71),Z2427,Z3733,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z1344 u25 25) u59 59),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3792⟩,⟨(R Z442 u26 26),(R (R u32 Z1611 32) u64 64),(R u120 Z2836 120),Z3928⟩,⟨(R u7 Z697 7),(R u70 Z1946 70),Z3257,Z4022⟩,⟨Z1004,Z2265,Z3519,Z1004⟩⟩,⟨⟨(R Z190 u100 100),(R u90 Z1416 90),(R u120 Z2680 120),Z3837⟩,⟨(R (R Z521 u73 73) u91 91),(R u50 Z1710 50),(R u120 Z2896 120),(R Z3949 u91 91)⟩,⟨Z739,(R u71 Z1999 71),Z3328,Z4047⟩,⟨(R u6 Z1073 6),(R (R Z2328 u105 105) u125 125),Z3593,(R u6 Z1073 6)⟩⟩,⟨⟨(R u7 Z285 7),(R u32 Z1496 32),(R Z2750 u125 125),Z3875⟩,⟨Z578,(R Z1795 u100 100),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3975⟩,⟨(R u50 Z858 50),(R u57 Z2080 57),Z3384,(R Z4088 u93 93)⟩,⟨(R u7 Z1122 7),(R u48 Z2388 48),Z3707,(R u7 Z1122 7)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1546,(R u120 Z2794 120),Z3901⟩,⟨(R u6 Z650 6),Z1889,(R (R (R Z3184 u46 46) u58 58) u64 64),Z3997⟩,⟨Z951,Z2170,Z3437,Z4135⟩,⟨Z1163,(R Z2432 u112 112),Z3756,Z1163⟩⟩⟩,⟨⟨⟨Z88,Z1375,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3809⟩,⟨(R Z469 u73 73),(R u1 Z1649 1),(R u120 Z2840 120),Z3934⟩,⟨(R u7 Z706 7),(R u70 Z1951 70),(R (R Z3263 u123 123) u125 125),Z4029⟩,⟨(R Z1025 u5 5),(R (R Z2275 u100 100) u112 112),Z3545,(R Z1025 u5 5)⟩⟩,⟨⟨(R u6 Z262 6),(R Z1449 u25 25),Z2700,Z3854⟩,⟨Z538,(R Z1744 u114 114),(R u120 Z2906 120),Z3957⟩,⟨(R u48 Z752 48),(R u71 Z2004 71),Z3337,(R Z4068 u91 91)⟩,⟨(R u70 Z1086 70),Z2363,Z3614,(R u70 Z1086 70)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z1531 u93 93) u96 96),(R u50 Z2758 50),Z3879⟩,⟨Z590,(R u36 Z1806 36),Z3096,Z3979⟩,⟨Z900,Z2126,Z3390,Z4117⟩,⟨(R u7 Z1130 7),Z2394,Z3713,(R u7 Z1130 7)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1552,Z2818,Z3906⟩,⟨(R u70 Z668 70),(R Z1900 u69 69),(R (R Z3205 u122 122) u125 125),Z4005⟩,⟨(R Z975 u52 52),(R (R Z2193 u44 44) u59 59),Z3445,Z4153⟩,⟨(R u120 Z1193 120),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3762,(R u120 Z1193 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u90 (R u89 Z1298 89) 90),(R u57 (R u50 Z2496 50) 57),Z3780⟩,⟨(R u1 Z373 1),(R (R Z1584 u93 93) u96 96),Z2824,Z3917⟩,⟨(R u70 Z679 70),(R u6 Z1918 6),Z3231,Z4012⟩,⟨Z993,(R (R Z2217 u105 105) u123 123),Z3491,Z4160⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1384,Z2626,Z3821⟩,⟨Z484,(R (R Z1687 u105 105) u113 113),Z2847,Z3940⟩,⟨(R u71 Z723 71),(R u7 Z1971 7),(R (R Z3313 u96 96) u112 112),Z4037⟩,⟨Z1057,(R (R Z2300 u46 46) u61 61),Z3574,Z1057⟩⟩,⟨⟨(R u70 Z274 70),(R (R Z1454 u25 25) u61 61),(R Z2721 u61 61),Z3862⟩,⟨(R Z553 u44 44),(R u36 Z1752 36),(R u120 Z2911 120),Z3962⟩,⟨(R (R Z791 u96 96) u112 112),(R (R Z2059 u100 100) u112 112),Z3372,(R Z4076 u91 91)⟩,⟨(R u70 Z1102 70),(R Z2379 u112 112),Z3652,(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 Z309 71),(R u32 Z1538 32),(R Z2777 u56 56),Z3884⟩,⟨(R (R (R Z631 u69 69) u73 73) u93 93),Z1852,(R (R Z3101 u122 122) u123 123),(R Z3986 u91 91)⟩,⟨Z911,Z2154,Z3422,Z4123⟩,⟨(R u71 Z1148 71),Z2422,Z3721,(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u90 Z1312 90),(R u57 Z2505 57),Z3787⟩,⟨Z421,(R u32 Z1608 32),(R u120 Z2833 120),Z3921⟩,⟨(R u7 Z691 7),(R u70 Z1940 70),(R (R Z3236 u59 59) u64 64),(R Z4017 u91 91)⟩,⟨Z1001,Z2252,Z3509,Z4167⟩⟩,⟨⟨(R u36 Z161 36),(R u32 Z1394 32),(R Z2645 u123 123),Z3830⟩,⟨Z496,(R u50 Z1701 50),(R u120 Z2886 120),Z3944⟩,⟨(R u71 Z730 71),(R u71 Z1988 71),Z3320,Z4043⟩,⟨(R u6 Z1067 6),(R (R Z2325 u105 105) u125 125),Z3579,(R u6 Z1067 6)⟩⟩,⟨⟨(R u70 Z278 70),(R u32 Z1485 32),Z2729,Z3868⟩,⟨Z575,Z1786,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3970⟩,⟨(R Z814 u25 25),(R u57 Z2074 57),Z3378,(R Z4084 u93 93)⟩,⟨(R u7 Z1113 7),(R u48 Z2384 48),Z3658,(R u7 Z1113 7)⟩⟩,⟨⟨(R u71 Z313 71),(R u32 Z1543 32),Z2787,Z3897⟩,⟨(R u6 Z641 6),(R Z1874 u5 5),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3994⟩,⟨Z931,(R (R Z2166 u105 105) u122 122),Z3432,Z4130⟩,⟨(R u71 Z1155 71),(R Z2429 u112 112),Z3735,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z1345 u25 25) u59 59),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3801⟩,⟨(R Z446 u26 26),(R (R u32 Z1612 32) u64 64),(R u120 Z2837 120),Z3929⟩,⟨(R u7 Z701 7),(R u70 Z1947 70),(R (R Z3258 u123 123) u125 125),Z4023⟩,⟨Z1013,(R (R Z2270 u100 100) u112 112),Z3521,Z1013⟩⟩,⟨⟨(R u6 Z255 6),(R u90 Z1417 90),Z2682,Z3839⟩,⟨(R (R Z524 u73 73) u91 91),Z1724,(R u120 Z2897 120),(R Z3950 u91 91)⟩,⟨(R u48 Z746 48),(R u71 Z2000 71),Z3331,(R (R Z4063 u91 91) u93 93)⟩,⟨(R u6 Z1074 6),Z2360,Z3595,(R u6 Z1074 6)⟩⟩,⟨⟨(R u7 Z286 7),(R u32 Z1497 32),(R (R Z2751 u113 113) u125 125),Z3876⟩,⟨Z579,(R Z1797 u100 100),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z3976⟩,⟨(R Z866 u26 26),(R u57 Z2081 57),Z3385,(R Z4089 u93 93)⟩,⟨(R u7 Z1126 7),(R u48 Z2389 48),Z3708,(R u7 Z1126 7)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1547,(R Z2804 u114 114),Z3902⟩,⟨(R u70 Z661 70),Z1890,Z3198,Z3998⟩,⟨Z952,Z2183,Z3439,Z4137⟩,⟨(R u32 Z1168 32),(R Z2433 u112 112),Z3758,(R u32 Z1168 32)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u32 Z1380 32),Z2594,Z3810⟩,⟨Z474,(R u1 Z1650 1),(R u120 Z2841 120),Z3935⟩,⟨(R u71 Z714 71),Z1952,Z3291,Z4030⟩,⟨(R Z1027 u5 5),Z2276,Z3546,(R Z1027 u5 5)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z1450 u25 25) u61 61),Z2703,Z3858⟩,⟨(R Z549 u44 44),(R (R Z1745 u100 100) u114 114),(R u120 Z2907 120),Z3958⟩,⟨(R u48 (R u32 Z755 32) 48),Z2011,Z3339,(R Z4071 u91 91)⟩,⟨(R u70 Z1089 70),Z2365,Z3615,(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 Z301 71),Z1534,(R u50 Z2759 50),Z3880⟩,⟨Z596,(R (R (R u36 Z1820 36) u44 44) u52 52),Z3097,Z3980⟩,⟨Z902,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3412,Z4118⟩,⟨(R u71 Z1139 71),Z2408,Z3715,(R u71 Z1139 71)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1553,Z2819,(R Z3909 u91 91)⟩,⟨(R u70 Z670 70),(R Z1901 u69 69),(R (R Z3206 u122 122) u125 125),Z4006⟩,⟨(R Z976 u52 52),(R (R Z2194 u44 44) u59 59),Z3446,Z4155⟩,⟨(R u120 Z1196 120),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3763,(R u120 Z1196 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
