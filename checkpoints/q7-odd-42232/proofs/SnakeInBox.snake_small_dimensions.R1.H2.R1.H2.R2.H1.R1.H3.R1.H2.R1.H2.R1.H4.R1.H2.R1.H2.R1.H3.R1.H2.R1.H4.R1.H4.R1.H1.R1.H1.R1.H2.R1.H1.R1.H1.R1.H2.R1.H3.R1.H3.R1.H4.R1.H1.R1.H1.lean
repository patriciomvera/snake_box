import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s2454559 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 11274977320) (lf 548869) (lf 548869)) (lf 15906218155) (lf 122609976533143) (lf 3383707)) (node (lf 1187857) (lf 101717107875993) (lf 193520355377184) (lf 3506497)) (node (lf 120407060603027) (lf 1441185969646010416) (lf 139104396091627) (lf 3424627)) (node (lf 56628003266595) (lf 1053955576194228418) (lf 9445818464107210014896) (lf 11274616839))) (node (node (node (lf 73733) (lf 16644489336) (lf 73733) (lf 73733)) (lf 11879702699) (lf 14899962058) (lf 3424531)) (node (lf 10403111059) (lf 11584834534455803985946) (lf 196819494158374) (lf 3293515)) (node (lf 10805813397) (lf 1613893) (lf 69826572574823) (lf 3441021)) (node (lf 26940786663461) (lf 1695823) (lf 136904835801273) (lf 16107044871))) (node (node (node (lf 1630343) (lf 16107044948) (lf 1630343) (lf 1630343)) (lf 91882494582086001678942224) (lf 1024077) (lf 3178789)) (node (lf 10256777031044682629126) (lf 12685107357) (lf 16175145129) (lf 3211615)) (node (lf 14966579351) (lf 15503909063) (lf 140203907735783) (lf 10200743941)) (node (lf 8560118009301034123428) (lf 14966972615) (lf 210015244501054) (lf 688145))) (node (node (node (lf 918828892453732484) (lf 139652607492186) (lf 918828892453732484) (lf 918828892453732484)) (lf 105015777091751) (lf 69825364451359) (lf 3457325)) (node (lf 10330428900450345598984) (lf 105015911309487) (lf 1071986469458493610) (lf 3391851)) (node (lf 11476967587) (lf 1044953874766020744) (lf 1974385) (lf 15704342533)) (node (lf 129205167022243) (lf 6107619411) (lf 141304291885296) (lf 17046683665)))) (node (node (node (node (lf 9518817198302440767492) (lf 128654135607336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218149) (lf 999917878962077846) (lf 3178765)) (node (lf 663569) (lf 16711622825) (lf 1925315) (lf 3178821)) (node (lf 120409073901723) (lf 1441184869865881632) (lf 139104127639725) (lf 3375481)) (node (lf 100616656707747) (lf 7315497035) (lf 9445818463007429755056) (lf 12482723847))) (node (node (node (lf 1122437) (lf 117660227125306) (lf 1122437) (lf 1122437)) (lf 12819226795) (lf 122060489179290) (lf 3162391)) (node (lf 46731190542357) (lf 104466222637226) (lf 16040911047) (lf 3342673)) (node (lf 2214846487) (lf 13758931139) (lf 69826572574767) (lf 3383707)) (node (lf 26940786647049) (lf 7449747535) (lf 136904768684216) (lf 16912449543))) (node (node (node (lf 6198790635083801870468) (lf 119861129461846) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1080961229026295952) (lf 1826911) (lf 3326245)) (node (lf 118208171548823) (lf 16980091053) (lf 61030211084363) (lf 3440993)) (node (lf 270365) (lf 15637995717) (lf 140203907735727) (lf 1490949)) (node (lf 8560118009301034107016) (lf 1712209) (lf 141304358887615) (lf 14630469649))) (node (node (node (lf 647215) (lf 138553901154406) (lf 647215) (lf 647215)) (lf 104465954168982) (lf 122610245099727) (lf 3227955)) (node (lf 101715094462601) (lf 140200551866527) (lf 62129722712109) (lf 3342701)) (node (lf 1400995) (lf 58829979639883) (lf 1657386792662171728) (lf 16643981317)) (node (lf 1417261) (lf 6107586579) (lf 3187075) (lf 102264782405656)))) (node (node (node (node (lf 1204359) (lf 139649252048936) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 136903762043033) (lf 3293453)) (node (lf 1712273) (lf 1531963) (lf 23891640388) (lf 3162439)) (node (lf 981886983952629915) (lf 5033746499) (lf 1135039063399415980) (lf 3473785)) (node (lf 100617059360931) (lf 893005) (lf 3080313) (lf 14362001415))) (node (node (node (lf 1105927) (lf 131953878499386) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 745501) (lf 3375385)) (node (lf 10537312403) (lf 1548349) (lf 136905372803303) (lf 3473749)) (node (lf 4228112407) (lf 56630151012419) (lf 69826438324303) (lf 3506559)) (node (lf 10920724719606218145800) (lf 6375989319) (lf 17181941996) (lf 10200743953))) (node (node (node (lf 630829) (lf 136353804124246) (lf 630829) (lf 630829)) (lf 1378133375235407890) (lf 6376087583) (lf 3309863)) (node (lf 118209782145171) (lf 4228341807) (lf 1630362445917274154) (lf 3391845)) (node (lf 1335331) (lf 14564253833) (lf 140203773452495) (lf 688133)) (node (lf 58827831894059) (lf 14027448525) (lf 140754603065534) (lf 15704342545))) (node (node (node (lf 1695889) (lf 138554169589866) (lf 1695889) (lf 1695889)) (lf 1515577) (lf 140202699612319) (lf 3277117)) (node (lf 7969714099905612644488) (lf 1144019321196298414) (lf 68726792478797) (lf 3375473)) (node (lf 3020234789) (lf 12175328519692063703115) (lf 1657386792527724592) (lf 17046683653)) (node (lf 3288703013) (lf 1761367) (lf 3260675) (lf 126454038577176)))) (node (node (node (node (lf 1597587) (lf 14631223386) (lf 1597587) (lf 1597587)) (lf 4228243499) (lf 6376087627) (lf 3244303)) (node (lf 3422740499) (lf 33539064487963) (lf 195720318058532) (lf 3342663)) (node (lf 237589) (lf 1614019) (lf 62129856929895) (lf 3219847)) (node (lf 8486285992611741450374) (lf 14027432133) (lf 25233924152) (lf 15435874311))) (node (node (node (lf 581639) (lf 14362001492) (lf 581639) (lf 581639)) (lf 7583703087) (lf 8389353549) (lf 3490073)) (node (lf 47830433718291) (lf 8389107757) (lf 136904835915945) (lf 3473751)) (node (lf 10671579287) (lf 12027736546106338197510) (lf 110620845065368920025317422) (lf 1106053)) (node (lf 101716168335497) (lf 14966989007) (lf 2089087) (lf 1490961))) (node (node (node (lf 1679505) (lf 128657491050586) (lf 1679505) (lf 1679505)) (lf 12617973908) (lf 8523604047) (lf 3162411)) (node (lf 1253401) (lf 8523341855) (lf 15906726059) (lf 3408231)) (node (lf 2886000675) (lf 1044953874766020804) (lf 8855513644349823500462) (lf 14630469637)) (node (lf 129204361732267) (lf 5839167571) (lf 141304359002353) (lf 16643981329))) (node (node (node (lf 1433759) (lf 139654083887216) (lf 1433759) (lf 1433759)) (lf 66524279021593) (lf 1144036915261587614) (lf 3375425)) (node (lf 50031738724379) (lf 4228358193) (lf 7584194605) (lf 3482023)) (node (lf 774711505958748292) (lf 120410416439491) (lf 141303419347177) (lf 1105937)) (node (lf 7315365933) (lf 1540278906820018198) (lf 3449251) (lf 138548666662936))))) (node (node (node (node (node (lf 286739) (lf 117659019165736) (lf 286739) (lf 286739)) (lf 11879686309) (lf 122060287959238) (lf 3211529)) (node (lf 139273) (lf 136901614297257) (lf 1925351) (lf 3522881)) (node (lf 120409073885339) (lf 1441185969646010400) (lf 132507057873101) (lf 3473779)) (node (lf 10846892702916925472774) (lf 1679437) (lf 8892402629997261095088) (lf 11275395112))) (node (node (node (lf 172037) (lf 16912924796) (lf 172037) (lf 172037)) (lf 11879702695) (lf 14899962010) (lf 3178773)) (node (lf 84672462880915) (lf 11584825526706189451290) (lf 1612349146650951718) (lf 3342667)) (node (lf 12684894365) (lf 5704818755) (lf 62129856897103) (lf 3473789)) (node (lf 31338833174565) (lf 5436465227) (lf 140754200363224) (lf 16107233392))) (node (node (node (lf 9739988966106397196292) (lf 16643981396) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 132503030849705) (lf 1024029) (lf 3195173)) (node (lf 100615582834835) (lf 16980091067) (lf 16712016041) (lf 3277151)) (node (lf 14966841503) (lf 127008023044291) (lf 132507192058063) (lf 10201636888)) (node (lf 8560081976655523119240) (lf 16040714439) (lf 1720444884026638398) (lf 1187924))) (node (node (node (lf 253969) (lf 128658296356966) (lf 253969) (lf 253969)) (lf 105015777091735) (lf 69825364418639) (lf 3178801)) (node (lf 10330428900450345582600) (lf 105015911309471) (lf 1941613) (lf 3441003)) (node (lf 1351843) (lf 1044953874766004360) (lf 62129856946225) (lf 15704563818)) (node (lf 837765199746654370) (lf 5839151171) (lf 141304291852528) (lf 17046839422)))) (node (node (node (node (lf 1204357) (lf 131952670539816) (lf 1204357) (lf 1204357)) (lf 15906349229) (lf 122060220711062) (lf 3195149)) (node (lf 1187977) (lf 16711622809) (lf 1925283) (lf 3195205)) (node (lf 120409073868947) (lf 1597507) (lf 139104396091597) (lf 3408249)) (node (lf 100617059377319) (lf 5436448837) (lf 679987) (lf 12483354682))) (node (node (node (lf 1220741) (lf 119859250413626) (lf 1220741) (lf 1220741)) (lf 16040452267) (lf 745557) (lf 3211543)) (node (lf 10182728842672787832836) (lf 104466222637210) (lf 15503777959) (lf 3375445)) (node (lf 4228128799) (lf 112163408068740) (lf 69826438324327) (lf 3408255)) (node (lf 10920724719606218145828) (lf 5302214727) (lf 2072701) (lf 16912539772))) (node (node (node (lf 237585) (lf 126458199326806) (lf 237585) (lf 237585)) (lf 1080961228892078224) (lf 6376087639) (lf 3162407)) (node (lf 118209782161559) (lf 16980091037) (lf 1630363545496281162) (lf 3490145)) (node (lf 270361) (lf 14564335815) (lf 140203773485287) (lf 1491077)) (node (lf 1400875) (lf 7583965263) (lf 141304358756543) (lf 14630920282))) (node (node (node (lf 9961593105864873607174) (lf 139653412798566) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 101167352037526) (lf 140202699612375) (lf 3277107)) (node (lf 101715094446217) (lf 140200551833775) (lf 8389501035) (lf 3285391)) (node (lf 1351717) (lf 58829979607107) (lf 1657386792662171696) (lf 16644087928)) (node (lf 3288703019) (lf 5704933445) (lf 3195139) (lf 10201235480)))) (node (node (node (node (lf 1335431) (lf 12483739706) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 16711884953) (lf 3326221)) (node (lf 1204243) (lf 34638710399027) (lf 23891640356) (lf 3211591)) (node (lf 1286173) (lf 5570617411) (lf 1080994218401956012) (lf 3506553)) (node (lf 127005875298467) (lf 14027432139) (lf 25233924152) (lf 14362402902))) (node (node (node (lf 73735) (lf 136351925076026) (lf 73735) (lf 73735)) (lf 8781505959783715651750) (lf 6107603021) (lf 3408153)) (node (lf 10537345173) (lf 4094124077) (lf 16175145191) (lf 3359063)) (node (lf 6375596055) (lf 56630687883331) (lf 69826438324271) (lf 3539327)) (node (lf 10920724719606218129416) (lf 7449731143) (lf 140754468831420) (lf 10201735192))) (node (node (node (lf 9887797121271134814212) (lf 138552827412566) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12685090965) (lf 6376054863) (lf 3408169)) (node (lf 118209782210711) (lf 4228341791) (lf 1630363545428901930) (lf 3424613)) (node (lf 2617548835) (lf 15638077637) (lf 140203773452463) (lf 1089620)) (node (lf 58827831861283) (lf 16174948559) (lf 140754602934462) (lf 15704662122))) (node (node (node (lf 1302663) (lf 139653681234026) (lf 1302663) (lf 1302663)) (lf 3825541145) (lf 140202699579599) (lf 3309885)) (node (lf 7969822186296669536392) (lf 1144019321196298398) (lf 68726792478765) (lf 3408241)) (node (lf 10773096719422698307588) (lf 120410416455883) (lf 141303419363561) (lf 17046741118)) (node (lf 4094042157) (lf 52232641470535) (lf 3326211) (lf 128653061865496)))) (node (node (node (node (lf 1597603) (lf 15436529766) (lf 1597603) (lf 1597603)) (lf 4228243495) (lf 6107586635) (lf 3260687)) (node (lf 82814444134824463330082835) (lf 34638576115755) (lf 1892455) (lf 3162443)) (node (lf 499741) (lf 13624729795) (lf 69826572574827) (lf 3375485)) (node (lf 8486322021408760414342) (lf 15906513101) (lf 141303956185305) (lf 15436144742))) (node (node (node (lf 1122439) (lf 14630469716) (lf 1122439) (lf 1122439)) (lf 3288703017) (lf 696397) (lf 3162395)) (node (lf 47830836387863) (lf 8389107741) (lf 15638257833) (lf 3490135)) (node (lf 12819095707) (lf 14430036163) (lf 140203907735787) (lf 1187845)) (node (lf 128105521160359) (lf 13893198023) (lf 69826438225983) (lf 1491089))) (node (node (node (lf 1417373) (lf 131956025983066) (lf 1417373) (lf 1417373)) (lf 12349374612) (lf 8523603999) (lf 3195179)) (node (lf 10330320810210796666888) (lf 69823216705583) (lf 130307900137643) (lf 3424615)) (node (lf 3422871587) (lf 972891882010476680) (lf 9372026984762365821102) (lf 14630821978)) (node (lf 129205167038635) (lf 6107603027) (lf 141304358969585) (lf 16644186232))) (node (node (node (lf 1695903) (lf 138555109113976) (lf 1695903) (lf 1695903)) (lf 12416639145) (lf 778321) (lf 3408193)) (node (lf 32437673615379) (lf 4228325425) (lf 8389501005) (lf 3539313)) (node (lf 1368103) (lf 129207314800843) (lf 132507057856721) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 1540282755446259734) (lf 3482023) (lf 139648178307096))))) (node (node (node (node (node (lf 548883) (lf 119858042454056) (lf 548883) (lf 548883)) (lf 12685025453) (lf 122060287959190) (lf 3227913)) (node (lf 270353) (lf 136901614297241) (lf 1892547) (lf 3391811)) (node (lf 102815008776339) (lf 1441185969645944864) (lf 132507057873069) (lf 3506547)) (node (lf 10847144907794593103878) (lf 5167996997) (lf 9445818464107209818288) (lf 1490951))) (node (node (node (lf 303109) (lf 17047142526) (lf 303109) (lf 303109)) (lf 12819243183) (lf 122060489179290) (lf 3227925)) (node (lf 1220629) (lf 105016045559963) (lf 15638257863) (lf 3178833)) (node (lf 12684861589) (lf 5704884293) (lf 62129856897071) (lf 3539325)) (node (lf 31339370061863) (lf 5436465223) (lf 140754200363192) (lf 16643981319))) (node (node (node (lf 9740061023700435124228) (lf 16912449620) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 797232803100295312) (lf 8389304397) (lf 3227941)) (node (lf 118207768879251) (lf 139100906021037) (lf 1117024664621465768) (lf 3318163)) (node (lf 2214846489) (lf 127008023109831) (lf 132507192058031) (lf 11274616837)) (node (lf 8560118005452542083208) (lf 16040845519) (lf 1720444884026638398) (lf 14362001425))) (node (node (node (lf 385041) (lf 131956831289446) (lf 385041) (lf 385041)) (lf 105015642742935) (lf 69825364418591) (lf 3309873)) (node (lf 84122774184073) (lf 140200551866551) (lf 7584194667) (lf 3457387)) (node (lf 11476983971) (lf 1663051) (lf 62129856716849) (lf 16107044869)) (node (lf 1053937981860438178) (lf 5839151123) (lf 141304157634800) (lf 92369177608216)))) (node (node (node (node (lf 1335429) (lf 136350717116456) (lf 1335429) (lf 1335429)) (lf 8707709976289488486564) (lf 16711885015) (lf 3244301)) (node (lf 1319057) (lf 136901614182553) (lf 128658297077922) (lf 3260741)) (node (lf 837756402579759250) (lf 4765294659) (lf 139104396091565) (lf 3424633)) (node (lf 127005338443943) (lf 663629) (lf 24830951474) (lf 688135))) (node (node (node (lf 1351813) (lf 126456320278586) (lf 1351813) (lf 1351813)) (lf 12819226791) (lf 745549) (lf 3227927)) (node (lf 10182981046450943836164) (lf 103366643761306) (lf 131407143297191) (lf 3391829)) (node (lf 6375612447) (lf 1630279) (lf 61030076833871) (lf 3441023)) (node (lf 10920688686960707141640) (lf 6375989323) (lf 208915598770236) (lf 17046683655))) (node (node (node (lf 368657) (lf 128657222615126) (lf 368657) (lf 368657)) (lf 3959840803) (lf 6376087631) (lf 3211559)) (node (lf 100615985488019) (lf 1135011022429847708) (lf 1630363545496281130) (lf 3514795)) (node (lf 88521290514576) (lf 14027382921) (lf 140203773485263) (lf 12482723845)) (node (lf 32438747504683) (lf 7583965261) (lf 140203773386943) (lf 15435874321))) (node (node (node (lf 1302673) (lf 131957099724906) (lf 1302673) (lf 1302673)) (lf 855785096552431766) (lf 122610245099679) (lf 3391803)) (node (lf 119309428007061) (lf 140200551833759) (lf 7315742797) (lf 3309935)) (node (lf 2751766563) (lf 12175256455500821782594) (lf 13577312605488510795824) (lf 16912449541)) (node (lf 3020251173) (lf 5704818709) (lf 3219847) (lf 117657945423896)))) (node (node (node (node (lf 1597575) (lf 1491028) (lf 1597575) (lf 1597575)) (lf 7449485359) (lf 136354006220952) (lf 3162383)) (node (lf 1543675923) (lf 34638710399019) (lf 23891312676) (lf 3227975)) (node (lf 4093911069) (lf 11880072519325024026691) (lf 1135037413930401964) (lf 3539321)) (node (lf 127005875364007) (lf 13758980293) (lf 25233924152) (lf 14630469639))) (node (node (node (lf 188423) (lf 138550948364346) (lf 188423) (lf 188423)) (lf 1450033) (lf 8389353557) (lf 3424537)) (node (lf 702645114753925252) (lf 4094124061) (lf 132506789404841) (lf 3408215)) (node (lf 6375858207) (lf 56630687948871) (lf 69826438291535) (lf 1105925)) (node (lf 97318121824421) (lf 7449862223) (lf 17181941948) (lf 11274616849))) (node (node (node (lf 1286289) (lf 139652339056726) (lf 1286289) (lf 1286289)) (lf 12684927125) (lf 8523604055) (lf 3424553)) (node (lf 6715326495144419672198) (lf 8523341883) (lf 16040960235) (lf 3457381)) (node (lf 2885984291) (lf 15638143173) (lf 9372026984762366017742) (lf 14362001413)) (node (lf 10994520702001000833058) (lf 16174948557) (lf 140203706269886) (lf 16107044881))) (node (node (node (lf 1433735) (lf 136355548954736) (lf 1433735) (lf 1433735)) (lf 8120639529) (lf 140202699579551) (lf 3309887)) (node (lf 7969822190145161576584) (lf 1144019321196232862) (lf 8389533805) (lf 3441009)) (node (lf 11342749859) (lf 120410282221763) (lf 132507192074449) (lf 139271)) (node (lf 7315267629) (lf 1540282755446358086) (lf 3350935) (lf 131951596797976)))) (node (node (node (node (lf 873787397950718084) (lf 15704965226) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468967) (lf 12765570287405265141786) (lf 3293455)) (node (lf 10134659219) (lf 11584834534455804051498) (lf 196819964190790) (lf 3195211)) (node (lf 10537361557) (lf 1630403) (lf 62129856929871) (lf 3391869)) (node (lf 8486322024707295297670) (lf 15906480325) (lf 141303956185273) (lf 15704342535))) (node (node (node (lf 1237127) (lf 15435874388) (lf 1237127) (lf 1237127)) (lf 7583703085) (lf 1024085) (lf 3195163)) (node (lf 47830836371475) (lf 11658900734477227884572) (lf 16712081641) (lf 3539287)) (node (lf 14966579355) (lf 14430101703) (lf 132507192090831) (lf 1089553)) (node (lf 97318121808009) (lf 14966972619) (lf 210015244632158) (lf 12482723857))) (node (node (node (lf 1679517) (lf 136354072559706) (lf 1679517) (lf 1679517)) (lf 12617810068) (lf 69825364451415) (lf 3309867)) (node (lf 10330428900450345598996) (lf 69823216705567) (lf 16040943819) (lf 3457383)) (node (lf 3422904355) (lf 1044949476048404616) (lf 9372026984762097385646) (lf 15435874309)) (node (lf 102816082649251) (lf 5704933443) (lf 141304224751857) (lf 16912449553))) (node (node (node (lf 1695919) (lf 139654620758136) (lf 1695919) (lf 1695919)) (lf 12416639129) (lf 778273) (lf 3440961)) (node (lf 50031738707987) (lf 4094042145) (lf 8389500973) (lf 3359091)) (node (lf 56627600613411) (lf 129207314768067) (lf 141303419314385) (lf 10200743943)) (node (lf 11611234469) (lf 122610110881991) (lf 3514795) (lf 12215189544))))) (node (node (node (node (node (lf 548899) (lf 126455112319016) (lf 548899) (lf 548899)) (lf 12684992677) (lf 118761685827734) (lf 3326217)) (node (lf 401425) (lf 12416524441) (lf 1892515) (lf 3490115)) (node (lf 120407194820755) (lf 1441185969377509408) (lf 139104127639757) (lf 3252619)) (node (lf 96218610196643) (lf 630859) (lf 9445818464106941382832) (lf 1491079))) (node (node (node (lf 565253) (lf 12482936890) (lf 565253) (lf 565253)) (lf 11745452199) (lf 14698496154) (lf 3277077)) (node (lf 46730922074131) (lf 105015911211163) (lf 15638257831) (lf 3211601)) (node (lf 1302559) (lf 11953868503918561476612) (lf 69826572574799) (lf 3359103)) (node (lf 26940786663433) (lf 6376005711) (lf 140754200232120) (lf 16644104312))) (node (node (node (lf 11342651529) (lf 17046683732) (lf 11342651529) (lf 11342651529)) (lf 1080961229026328720) (lf 8389304349) (lf 3309861)) (node (lf 100615985504407) (lf 139100906021021) (lf 1925227) (lf 3375457)) (node (lf 270367) (lf 8486466157489704943750) (lf 140203907735759) (lf 11275378728)) (node (lf 8560118009301034123400) (lf 8781650092566125297862) (lf 1720444884026638398) (lf 14362484822))) (node (node (node (lf 647185) (lf 136354877866086) (lf 647185) (lf 647185)) (lf 104465954168998) (lf 105785658223678075989245982) (lf 3195187)) (node (lf 119307280507029) (lf 140200551866543) (lf 68727060930667) (lf 3195245)) (node (lf 1368227) (lf 58829979623499) (lf 62129722499121) (lf 16107217008)) (node (lf 1053944578930204834) (lf 6107586627) (lf 3162371) (lf 12215058456)))) (node (node (node (node (lf 1597573) (lf 138549740404776) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 14564384921) (lf 3260685)) (node (lf 1450129) (lf 1116994424628641944) (lf 7315431461) (lf 3342661)) (node (lf 981871590655615122) (lf 5033730115) (lf 1135039063399416012) (lf 3449251)) (node (lf 127005875314855) (lf 630853) (lf 2039929) (lf 1106004))) (node (node (node (lf 1613957) (lf 128655343566906) (lf 1613957) (lf 1613957)) (lf 16040452263) (lf 1024091) (lf 3277079)) (node (lf 10268876947) (lf 104466155389082) (lf 1071984270166769830) (lf 3424597)) (node (lf 2080595991) (lf 47834057990211) (lf 61030076833839) (lf 3473791)) (node (lf 10920724715757726105608) (lf 7449731147) (lf 141304224653501) (lf 17046757502))) (node (node (node (lf 630801) (lf 131955757547606) (lf 630801) (lf 630801)) (lf 3959840787) (lf 8523604059) (lf 3227943)) (node (lf 118208171532435) (lf 1564735) (lf 13355938164705535279146) (lf 3375461)) (node (lf 88521290481808) (lf 15638143175) (lf 140203773485231) (lf 12483338298)) (node (lf 58827831877675) (lf 12396716465226540220432) (lf 140754603065566) (lf 15436226662))) (node (node (node (lf 1433745) (lf 136355146301546) (lf 1433745) (lf 1433745)) (lf 104465886920854) (lf 140202699612367) (lf 3178813)) (node (lf 6789122479188201341064) (lf 860289795624386718) (lf 7315742765) (lf 3342703)) (node (lf 3020202019) (lf 12175328513094859710530) (lf 1657386792661942320) (lf 16912523388)) (node (lf 4094009387) (lf 1531270608053633044) (lf 3227907) (lf 119856968712216)))) (node (node (node (node (lf 1335443) (lf 14362787926) (lf 1335443) (lf 1335443)) (lf 3154468903) (lf 1794139) (lf 3211535)) (node (lf 1812127763) (lf 33539064487979) (lf 195720318058532) (lf 3260743)) (node (lf 270365) (lf 13624713411) (lf 1957999) (lf 3187075)) (node (lf 6715398561535624495238) (lf 15906480331) (lf 25233924152) (lf 14630838362))) (node (node (node (lf 319495) (lf 139650460008506) (lf 319495) (lf 319495)) (lf 3288719401) (lf 6107602973) (lf 3473689)) (node (lf 1237015) (lf 8389107771) (lf 16712016103) (lf 3424599)) (node (lf 14966595743) (lf 12027664488512300269574) (lf 69826438291503) (lf 1089543)) (node (lf 128104447402149) (lf 14027448523) (lf 16980476092) (lf 11275477032))) (node (node (node (lf 1417361) (lf 126458467762266) (lf 1417361) (lf 1417361)) (lf 12617973924) (lf 6376054815) (lf 3457321)) (node (lf 7895918115861830975622) (lf 8523341871) (lf 15906726091) (lf 3359079)) (node (lf 3422855203) (lf 15637979273) (lf 9372026984762366017710) (lf 14362386518)) (node (lf 102816082665643) (lf 1080978823360118928) (lf 141304359002361) (lf 16107315312))) (node (node (node (lf 1695879) (lf 138554572243056) (lf 1695879) (lf 1695879)) (lf 8120639513) (lf 1004422578034032798) (lf 3350935)) (node (lf 1269787) (lf 1144019320927797406) (lf 7584194637) (lf 3457393)) (node (lf 11611218085) (lf 129207314784459) (lf 141303419363537) (lf 1187847)) (node (lf 4094009381) (lf 1540282755446358038) (lf 3416479) (lf 136349643374616)))) (node (node (node (node (lf 1089541) (lf 16107618416) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 122610245001371) (lf 3326223)) (node (lf 10403094675) (lf 11584834534455804051482) (lf 196819964190758) (lf 3244363)) (node (lf 12684861595) (lf 1663171) (lf 62129856929839) (lf 3416479)) (node (lf 1384489) (lf 1062963875027697860) (lf 141303956054201) (lf 15704580202))) (node (node (node (lf 1368199) (lf 15704342612) (lf 1368199) (lf 1368199)) (lf 7583703081) (lf 696349) (lf 3244315)) (node (lf 10256524826167014998022) (lf 12685107373) (lf 136905372803241) (lf 3391835)) (node (lf 12819095703) (lf 15503843527) (lf 132507192090799) (lf 1187973)) (node (lf 6789194545579406164104) (lf 16040714443) (lf 210015244632126) (lf 12483436602))) (node (node (node (lf 1679533) (lf 138553095848026) (lf 1679533) (lf 1679533)) (lf 103366442385556) (lf 69825364451407) (lf 3391789)) (node (lf 10330428896601853558792) (lf 11732696719070832476190) (lf 15772246187) (lf 3359083)) (node (lf 11208532131) (lf 1044953874094915720) (lf 9372022478413690945710) (lf 15436128358)) (node (lf 129205167055019) (lf 5704933395) (lf 141304291885304) (lf 16912621692))) (node (node (node (lf 927837191354318982) (lf 139654889193596) (lf 927837191354318982) (lf 927837191354318982)) (lf 16711622839) (lf 663585) (lf 3473729)) (node (lf 10404368998033204142098) (lf 11806195463340117327904) (lf 110016824881924623630434348) (lf 3391859)) (node (lf 56628003282983) (lf 981897982156300482) (lf 141303419314353) (lf 10201653272)) (node (lf 12684992683) (lf 122610110881943) (lf 3547567) (lf 102265856147496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ff2440c27104ad 0xcb4250488384ea 0x1bf43948708910b 0x1c82443c58d0b26) (w 0x185c03548898bf2 0x17ac38c86169117 0x1082446c00900d6 0x22461bd888f88de)) (q (w 0x224e284850700c1 0x225630087090b21 0x14c2f387170c11 0x179c00448978012) (w 0x226e28c849e9133 0x17b602985ed0c15 0x17ec36a460b8c2e 0x227608584228c2f))) (q (q (w 0x227e17484750ba9 0x1c2a450c6f90db9 0x173a451c6d10e3e 0x229e2a388a58bb2) (w 0x72454c3970b61 0x176c2e748ab890e 0x22be118807e915b 0x1c6c36fc7290dbd)) (q (w 0x22ce27584ca9163 0x133245ac16b04b9 0xf0c03f48b789ca 0xf0c45748b98aa6) (w 0x22ee39486d6915f 0x161a45ec27f04d5 0xcd41fa48bf8a82 0x1a5638386949183)))) (q (q (q (w 0x1adc461c70f0e59 0xfd41da849c918b 0x150425748c7866a 0x1c242cc48c98966) (w 0x193a466c6011197 0x1be4388464f8e0e 0x2346235840a919f 0x234e386870f0de9)) (q (w 0x127445dc8bb0e11 0x235e394872691ab 0xa242d448d98e12 0x237638f86ac91b7) (w 0xfbc36a86f90d61 0x1b5613d826a8d63 0x165246fc8d90b29 0x11b420548e18e16))) (q (q (w 0x233e467865691c7 0x1702472c44f0b81 0x1c7c38e48e78892 0x102a475c70b11d3) (w 0x15042e848ed8686 0x6be0d7874491df 0x9a2478c5fb0cad 0xf641f748f384fe)) (q (w 0x15aa47ac0270046 0x23de39386010de2 0x16f247cc2c30555 0x170247dc3f50766) (w 0x124a47ec59511b2 0x1c6431e48ff89ea 0x17041da85be8c7b 0x240e0a182f69203))))) (q (q (q (q (w 0x164a482c4c311b5 0x241e33e85f90e1a 0x2426386870f0cf9 0x1c3231dc7170c75) (w 0x14ac251490b8bf2 0x243e3668638921b 0x24462ca80e30e26 0x1b42286c50d00c1)) (q (w 0x237c2de49138e3e 0x17f43898594922b 0x6ba48cc639122f 0x6be01280210986) (w 0x12041d4c3a90b79 0x9fc2d3491b88b2 0x247e196849c923b 0x1b22490c4b10b45))) (q (q (w 0x8b403f49238bf2 0x1b1e46b86c6924b 0x2442493c18f0da9 0x1c9a488c0230042) (w 0x24a62df8895912a 0x24460a582771221 0x194a495c5510b9d 0x11542e0492d9226)) (q (w 0x24c617282aa925f 0x9fc0bd81af0b49 0x148424f4933917a 0x24de21e8750926b) (w 0x1d1449cc4c30b49 0x127249dc27104e6 0x142c286493d8a42 0x9c01284948a1b)))) (q (q (q (w 0x1c2c2fb86d1127f 0x8b417a49418b22 0x1b3a4a2c1431287 0x1c3c32a494791ae) (w 0x252629a85bc8cab 0x232c30086d70941 0x253608582ae9297 0x1012496c92d127d)) (q (w 0x18c4300872711ce 0x8c010814b01c6 0x254613f85a8929f 0x253e3aa80b7129d) (w 0xc1c11f89050e89 0x38c31a85f90cfa 0x1dc42ed87650296 0x10340118021129e))) (q (q (w 0x23cc3a4494f8eaa 0x253c16780b712a7 0xac42da876c929f 0x17e433e8303087a) (w 0x840a580e30c6a 0x254a4aac7510046 0x253c4aa8953859e 0x50c03f494f816e)) (q (w 0x62c20384050782 0x1d243a288f3117a 0x103439d873504e6 0x255e13885a692ab) (w 0x1d5405b8955129d 0x25560858428929f 0xb943b682b70e99 0xc0c49787710bae)))))) (q (q (q (q (q (w 0x180439388f3059e 0x18d42fc867d0c62 0x52c010802301c6 0x195c49949598e92) (w 0x8407186370bf6 0x2dc4ac814b0046 0x1d422fdc94f0e92 0x1c9c30086ab11ea)) (q (w 0x175c3b88637925e 0x23cc16789370eda 0x1d2405b85fb1276 0x17d430f45fb929e) (w 0xe9c1d445f580d6 0x17ec48887688753 0xadc27a85ac8bf7 0x6be49681ae8c3f))) (q (q (w 0x6ba32bc47d060d 0x2dc3a488bd02f6 0x1d0414584110b52 0x18da0d7c7550bf6) (w 0x1db231bc0b712a6 0x18dc3b885d7126e 0x169a0d7c1af0c6f 0xa2c0d786ab8826)) (q (w 0x1aca0d7c5fb0e82 0x1c3c35b49118e52 0x24ce46283f48d6f 0x15b20d7c1af0ed1) (w 0x14ec456493789c6 0x104431b8754915b 0x18de2fd87410b52 0x6b611f892d0359)))) (q (q (q (w 0x1d12496c59b1209 0x12f43b2892d035a 0x843a488bd02f6 0x9c431b80b7004a) (w 0x1c6a0d6c1af0ed2 0x104c4ab463791ae 0x9aa38dc5fb0e82 0x23d43aa492d82f6)) (q (w 0x6bc0d6871a9277 0xa2c2d341ad8ed2 0x1c6e3888590835f 0x17024a7c90b0b21) (w 0x1c2c2c84953912a 0x1ab44acc5f712af 0x25040d6495b87de 0x25760c4826a9283))) (q (q (w 0x16420c3c1870389 0xd04203495f9146 0x10141a5840a92c3 0x25962a2858692c7) (w 0xcaa4b3c18f038d 0x1a6a4b4c317072a 0xb542e1469b8e2e 0x187436286ec8b87)) (q (w 0x1c72376c06b0a72 0x16243eb496b92b2 0x22662f488988b13 0x1f2a358c6b10921) (w 0x257c248496d8842 0x1124227896c92df 0x25c6304805292db 0x24404785d9117d))))) (q (q (q (q (w 0x25ce0a580dc917f 0x145c4bac17b093d 0x67400d834692ef 0x25ee16185b492f3) (w 0x7224bec27b0f75 0x25f4047808b0982 0x13341c4836c92ff 0x5ac4bf498189a6)) (q (w 0xd74141897892ff 0x103426181c30392 0x22c038806f0ef6 0xc8424d8091011e) (w 0x5ec4be81be92f3 0x1c2430086d7093e 0x12444bc87db0b22 0x1b440b5808f0116))) (q (q (w 0x25fc3eb84e50a32 0x7c418449798fa6 0x14542c1497d83ee 0x15c2a088bf12ff) (w 0x22fe048808f00b2 0x260e0fb81f10601 0xd72305c60b00d5 0x24404584bb0682)) (q (w 0x17ae38c85ea930b 0x6fa4c3c2cf04dd 0x22c3dd818f04f6 0x25e43e7816b011e) (w 0x2626272849092f3 0x95a4c5c5d70b61 0x17742d8498d8562 0x264613f87ba931f)))) (q (q (q (w 0x2404980b504b6 0x14c30485e90bce 0x1f0c1928323087e 0x20402a873f0826) (w 0x5c40b587770e76 0x264e4bc87b702da 0x16224cac4eb0b59 0x24404784e309ca)) (q (w 0x265e052825a8b13 0x1f5a4ccc3d907de 0x13943ef898f931e 0x266e24884e309d6) (w 0x267625885dd0b49 0x1b443e989931335 0xc240d480e29327 0x17e42fe867d0c72))) (q (q (w 0x52c2cc870d0e26 0xc94248499b84f2 0xac44cd499f89da 0x5ac12b89971337) (w 0x25e43db89930fb6 0x268420787b29343 0x268e21e87c29343 0x3024d2c2710b31)) (q (w 0x6a42f480e10c52 0xc0c184860905a6 0x2a43df814b00a6 0xac44cd82c3014e) (w 0x17f433e863904ba 0x269438687130bf2 0x9c43bb873b0102 0x26843e1899f0f66))))))) (q (q (q (q (q (q (w 0x1edc0b581710f8e 0x1b444c987db12f2 0x138c2db45fd8fa6 0x14a4cdc4910c73) (w 0x179c2f48609087e 0x266c19189a58012 0x267c3bb873b0102 0x17f412980b50126)) (q (w 0x1f0c3e980550e7e 0x5c40b687c71342 0x17f636889790f6e 0x17f44cdc43d0fbd) (w 0x17f63e3840f0f86 0x16324d0c27d0f75 0xb0c00487bf049e 0x26844cc82570646))) (q (q (w 0x14c30485e90bce 0x20421e843f0fbe 0x10541ec87770e76 0x267c3e183f102d6) (w 0x1b4435687d30f86 0x1edc0b681710dfe 0x179e4c985fd12f2 0x22622fec11b0579)) (q (w 0x14ac24f497987c6 0x25664ac85e69327 0x1b4a4ccc27f04ad 0x226c3e748899112) (w 0x5ec25f84b90fae 0x23c04581bf0392 0x26860d0856a897f 0x1f1a4d3c8891329)))) (q (q (q (w 0x26443ed49a9881a 0x5ac12d49ab92b2 0x26be13980e2935b 0x9cc07181a905fd) (w 0xac413482cf0296 0x25cc05b82570f76 0x26b4052816b04e6 0x104c3d942ff8f6e)) (q (w 0x26ac0b584bf05fe 0x19ec36c89590fb6 0x1f4c2f385f70c66 0x12fe22a85bc85ff) (w 0x1c842fc86d30925 0x1f4c3ef84eb132a 0x146c25f45e785fe 0x175c3eb87e30c67))) (q (q (w 0x14ac24e49738bba 0x26b612985a49357 0x6644d8c26b0f75 0x12dc05a8017013a) (w 0x1dec02a873f0986 0x16c202ac5a100de 0x1544d649b38a26 0x1804367849280ab)) (q (w 0x1544b989ad8e4e 0x179c06c82ff0fa6 0x17fc34140558562 0x5c00c848c8bff) (w 0x138c272898e8d07 0xac43e985e700aa 0x9dc2cb40559352 0x1b442fb870b0bcf))))) (q (q (q (q (w 0x1543ed82ff0926 0x263e2ec85b092e7 0xb544d4c14b0605 0x1f8a4dbc277136b) (w 0x17e433e89b7131e 0xb0c3df85e70e1a 0x13ac27287df0fae 0x1543ed897309c6)) (q (w 0x16ca02ac7d30562 0xb5447249738bb2 0x13ac2db87de936f 0x26e602a87d309c6) (w 0x26e44ddc2ff0925 0x144c2db49b992be 0x15c4dc87db0bba 0x124a4dcc05500b2))) (q (q (w 0x165438585f70da2 0x146c4d685bc937b 0x1544dc85b4937f 0x26e62eb85b480ab) (w 0x124a443c3d9110d 0x1a6c30449c192be 0x12024e1c05306da 0x268c3ef4145828a)) (q (w 0x271e22a87e2938b 0x27124e4c2890b49 0xac42db405580aa 0x14c429583389397) (w 0x1a4422a85bd07ea 0x18244c785e90fc6 0x13bc27280530fae 0x267c21f832309c6)))) (q (q (q (w 0x1ab436883ef0926 0x18042fb86b30e4e 0x2042c887090e16 0x1f0c1ec87770e76) (w 0xbfc05289a30fbe 0x1f1a2f4c7db0fa6 0x1543d985e9081e 0x15602a87b30826)) (q (w 0x13ac2c485dd0fbd 0x17a627289be8b13 0x16f22fbc32d06b9 0x1644d946098a36) (w 0x271425e859b00ae 0x145428b85828d5b 0x16402b85dd0b7a 0x12fa359c091011e))) (q (q (w 0x1c9c35985870a2e 0x162424986cf0c02 0x23c22a85e90fae 0x1f4c35682ff0122) (w 0x8fc2b544bf8fc6 0x13942c487d68bd3 0x1ab648b86ba8b13 0x244438446b387ee)) (q (w 0x245e11f81b08da3 0x22aa386c9230e19 0x22ae3bd873f090a 0x1cfc1a3832b06b9) (w 0x22c038877b00b2 0x1bf42c649238122 0x32c07a46018c02 0x26ce38786da8dfb)))))) (q (q (q (q (q (w 0x1c342c849bf8e5a 0x17e439685bc8e1b 0x12c42c345f98db6 0x161e048808f0bba) (w 0x127236dc8950b79 0x177c2c249cd8a32 0x1ca639486f0939f 0x13d424847278e4e)) (q (w 0x22c645884cc93a3 0x1b2a4e9c4e50925 0x14ac36d46cb8d9a 0x1be436e849c93ab) (w 0x164236ec3f50d72 0x186403548d591aa 0x13944ac84928c33 0xb542df49598fa6))) (q (q (w 0x1bde37c86f693af 0x276649e89bf0b81 0x16342de88c30e01 0x276e37b867e9187) (w 0x1ae2466c8cd0dad 0x15042e749dd9142 0xb3c2df49df8bb2 0x278e49e87ce93c3)) (q (w 0x1f4a2b2c565060d 0x148428d87cf0906 0x279e26f82ae93cb 0x18d24f4c4df0851) (w 0x1cc42de46358e1e 0x1b4a4f5c6bb0d9a 0x1c3c35746d38e1e 0x27b611f85708d5f)))) (q (q (q (w 0x9ba4f7c5d70b9d 0xb3c2ea49f185ca 0x186c375862e93e7 0x1f5a4fac06b017e) (w 0x173a4fbc7e313be 0xc5c1c049f98bca 0x185638b8614862f 0x1fa4fdc13f0815)) (q (w 0x11d42e949fd8f4e 0xb9c2e849ff85da 0xfc4924a018a92 0x280e09d8422924b) (w 0x1632502c2cb0b69 0x49405a46ff8dfe 0x168a503c25b04ae 0x50c17a4a098bb6))) (q (q (w 0x12041d283f49417 0x1e41784a0d88a6 0x22a403042f185e6 0x108c210820b023e) (w 0x17402d851285e7 0x28460c9826e941f 0x1a42509c18f04cd 0x17c28846918e2e)) (q (w 0x23a4379450f8a1e 0x20ea288c56b0b5a 0x1ca436b4a1587c2 0x1ca627a85108daf) (w 0x285e19683c906b5 0x20fa50cc46b0ba9 0x7841544a1b89ce 0x287e22786da943b))))) (q (q (q (q (w 0x1752510c52b0b79 0x152c2ea4a238a2e 0x1c7c38e85ac944b 0x11c20980f48e3b) (w 0x28a602380ee944f 0x1a2a515c4e5107d 0x17ac004468b8e32 0x28b6217883a8bd7)) (q (w 0x1842517c4e70b59 0x1702308c0530d8a 0xf242404a3188b6 0x28d610081e49467) (w 0xaa230ac61500d5 0x14140304a3783b6 0x1c743854a398a06 0x1b8638f86e08e3b))) (q (q (w 0x165226dc4db084d 0x1be4372471d8e3a 0x1b1e36384808dcb 0x16fa51dc37b078d) (w 0xdec2104a3d8e4e 0x25a60178968947f 0x5e218bc395062d 0xbc1954179805a)) (q (w 0x66601f81988657 0x66a0cec03f0339 0x2340a6419b807e 0x91e0478246829b) (w 0x35a0cbc03f032d 0xf406a40d7807a 0xe5602088ae81ab 0x53a024c03b0091)))) (q (q (q (w 0x23c125414f811a 0x92604782488497 0x2d2122c08f0489 0x2441eb40b58056) (w 0xd1e020834687af 0x112055c0230155 0x2241e740458042 0x10e0108042879f)) (q (w 0xce2193c027064d 0xe419b43398072 0x61601b8184866f 0x2fa0c1c0370305) (w 0xd406040bf806a 0x5ce01281728183 0x902056c0230159 0x10445c4241810e))) (q (q (w 0xa361468a26915f 0x222f7c5ef0011 0x17cc00445f18be2 0x17ce30780528013) (w 0x14a306c60d00a5 0x186c03540538c26 0x1ae30e806a8c1f 0x7ea04dc6210135)) (q (w 0x19840fd46138cbe 0x186e334825083f7 0x94230ec66704a1 0x1a1c18a42518cd6) (w 0xc5634283148c43 0x163232fc7030b19 0x1c142c646618e02 0x7ee37c81fa8b1b)))))))) (q (q (q (q (q (q (q (w 0x1882333c6cd0d75 0x1c7c33646218d9a 0x19ae38f86be8cd3 0xc52309c71f0c25) (w 0x1c7c37f43158e3e 0x26e387809a8cdb 0x18a2330c70f0cc1 0x1c5c32546298e2e)) (q (w 0x196638b86588c97 0x196a321c7190c85 0x1c6434e465b8e32 0x1a1e38c86e68d0b) (w 0x181230ec7190c39 0x1c1c31246058e0e 0x18b6383862c8c4b 0x17ba322c7070c89))) (q (q (w 0x1c1c30d45ef8e0e 0x1a36375868c8c37 0x17c234bc6eb0d2d 0x1bac2f945f18dd6) (w 0x183e375860e8be7 0x1aa34ec6c50d41 0x19dc303406b8d8a 0x192633b86488c0f)) (q (w 0x14a004c6770011 0xf400e40538cee 0x1de03b801c807b 0x7233bc7350039) (w 0xec00e40318062 0xfe01f801c8077 0x72020c0410039 0x1d400e407380e6)))) (q (q (q (w 0x1a863bc801c80eb 0x7235dc77b0039 0x1e2c00e46bf8f2e 0x1b363c1801c8d8b) (w 0x72373c79b0039 0x1e7c00e46eb8efe 0x1bfe3d7801c8df3 0x72380c7a70039)) (q (w 0x1e1c00e47038f56 0x1c1e3c7801c8e0b 0x72387c7930039 0x4403f401d8f46) (w 0x4e009807e8023 0x1fa00ac01500fd 0xcc022407f8e72 0x10e0198042808b))) (q (q (w 0x10a022c0830089 0xa402440438106 0x19de00f86768093 0xea018c7370061) (w 0x1cf4350403b8052 0x1aee39f86ba8d43 0x1afa03fc73f00fd 0x1d3c36246bf8eb6)) (q (w 0x1b363a386cc8d8b 0x1baa373c75f0dcd 0x1d8c37c46eb8e86 0x1bfe3b986fe8df3) (w 0x1c0a380c76b0e01 0x1d2c38247038ede 0x1c1e3a987068e0b 0x72387c7570e1d))))) (q (q (q (q (w 0x5c4249401d8ece 0x52c13983088e2f 0x1c7e25b85a88e33 0x96c12c820702f1) (w 0x1ce602e810c8e6b 0x95a39fc10d084d 0x50406b474782c6 0x1dc03984788ea7)) (q (w 0xb4015825a8eb7 0x1dae03c84788ec7 0x21b23b7c3c50aba 0x26523bcc4f509d6) (w 0x13ac248477b856e 0x1e0e09e810c8eff 0x21ac3c3c5190995 0x20723c5c87310f2))) (q (q (w 0x21ca3c7c81f0c12 0x17023c9c49109d6 0x1e6e409879785aa 0xd1a3cfc42f10b1) (w 0xf420347a38782 0x13ac40e47a78082 0xf341e5860a8f57 0x1e9c18e84068f5f)) (q (w 0xee41e083609173 0x7660ec84e0944f 0x290642a844b10c1 0x290422784551091) (w 0x246c21d860a9483 0xce400486989487 0x16c2522c0390756 0x1cac3cb4a47873a)))) (q (q (q (w 0x292e27787169493 0x1afa0fdc4ef03f5 0x1f2c00a80110026 0x1aae14286aa8f97) (w 0x293604480850901 0x2922527c4b70b45 0x3f444b4a498cda 0x8ec0e781fa81fb)) (q (w 0x16920fdc1710566 0x13b42f64a518962 0x230a529c4931116 0x8dc30548c38a56) (w 0x295e2ff873294ab 0x1c6252cc23f0add 0x1a443444a5b847e 0x6c40a9818494bb))) (q (q (w 0x32c13441858366 0x297e11f83008363 0x2232530c6150d11 0x1012531c17f02fa) (w 0x14642f44a658196 0x1f343cc860a94cf 0x13fc02986e894d3 0x29b613a88fc94d7)) (q (w 0xfa42f74a6f85aa 0xf741ef889887d3 0x10fc21d85ec94e3 0x29d629985be94e7) (w 0xbce2da82f30b61 0x1332529c53314a5 0xf342b44a7789da 0x4401f43cd89ee)))))) (q (q (q (q (q (w 0xf643304a79802a 0x29f60a3830294f7 0x198253fc3d907ed 0x10341b14a8187ba) (w 0x293e2068a4e9507 0x6aa542ca731115 0x6ca543c215043a 0x29e2544c083010e)) (q (w 0x2582545c193068a 0x11a453c4961881e 0x2a3654581930816 0x2152547c0cb12c1) (w 0xf7c2f54a9187b2 0x115453f4a9387ba 0x2a5e342888a952b 0x252254cc1711509))) (q (q (w 0xfd2499c4631266 0x118c47d4a9b8766 0x23ee2088a6488c7 0x8c01085fb01bd) (w 0x8e29588668043 0x1c0206fc669053d 0x4c36645fb8026 0x4bc04b80fe953b)) (q (w 0x14c3ba8008812f 0x28b2097c36f0d46 0xadc4d4436f887a 0xa8412780fe8eeb) (w 0xb543ba4a2d853a 0x2a8627e8716953f 0x1202551c19104cd 0x4f4213438d871a)))) (q (q (q (w 0x2a9e1a18700954b 0x15aa552caa50841 0x104c38f4aa989f2 0x2aae1ec83f48e3f) (w 0xfd23d7c0890f5d 0xb4c4464aad87c6 0x5f424f4aaf85a2 0x2ace2078a649563)) (q (w 0x2ad6139814b060d 0x24d427a89a10925 0x2a7e1398a9e9343 0xfe255bc51b0b7d) (w 0x16fa55cc039006a 0x21c2b74abb8a52 0x1bdc2b44abd8112 0x26244a38608957f))) (q (q (w 0x1ace1ec86b29583 0xf222fc45f0b79 0x222a561c013002a 0x352562c3b1026a) (w 0x1b5c2b54ac78272 0x13d410d8213126a 0x17b456246d78a42 0x184432381729593)) (q (w 0x54c1c7811b1597 0x26842d68abd03ee 0x124c248893f126a 0x1b4c4d988e90dee) (w 0x13d4396872b0e5e 0x11ec2b449a18a42 0x14844d085bd09ea 0x2b2601c8ac8959b))))) (q (q (q (q (w 0x1ee4567c27f04cd 0x7dc56485910fb2 0x16b40bd838f0236 0x124c248893f126a) (w 0x1b4c4d9890b11d2 0x13d456686f50de6 0x16fc36b82cf0b7a 0x15aa36bc5211342)) (q (w 0x23a437a85ad05f2 0x1b5c24e86d91366 0x13d429089a10b7e 0x170c39385e885f3) (w 0x1c9e48986f28daf 0xaac15682291469 0x85c0ac81d49343 0xaac0ff82ae959b))) (q (q (w 0xb24165806083ff 0xccc19a888c95a3 0xfe44ee84a095a7 0x2b56158825c93bb) (w 0x2b5e02e805b0a29 0x225a56cc3bd084d 0x1c0a56dc3250646 0x130c2d44add887a)) (q (w 0x29c4320817295bf 0x15242a3807e95c3 0x19f448585e680ff 0x1c1a571c14b0606) (w 0x340058ae5887a 0x1012573c703001e 0x25ac2d64ae9881e 0x2bb615b85ac95d7)))) (q (q (q (w 0x34005842b0e0d 0x5bc2f74aef801e 0x149c22c85bc82df 0x2bc608b83028a4f) (w 0x4541804af38236 0xb745184115860e 0x28c6300870885bb 0xdb257ac4710ba5)) (q (w 0xebe1d78af7861e 0x19c257cc4eb0e39 0x1b441fc46718be6 0x2bee29886148da3) (w 0x1a0257ec51b116d 0x24241814681921e 0xb9c1574aff8b2a 0xec424e4b0183be))) (q (q (w 0x77e0ef82ae9607 0x12ba582c53b0bc9 0x9c43b14b07831a 0x2c2e161825c9613) (w 0x2b9c586c02b005a 0x2c4615889a8961f 0x2b522b3c5670611 0x99a56ac02b005a)) (q (w 0x8441804b1384f6 0x6641374b158436 0xac416789a8962f 0x2c6e11681989633) (w 0x174a58ec2e50ba9 0x91a58fc5d50ae6 0x4b42e04b21844a 0x11bc2ea4b238256))))))) (q (q (q (q (q (q (w 0xf641fc4b258a9a 0x2ca622583f6964f 0x17642e94b2b87c2 0x2cbe16c860a965b) (w 0xd72598c2390f5d 0x11741fb4b33896e 0x24b605b892c966b 0x2cd259bc52b0b7d)) (q (w 0x1adc54a4b3587c2 0x2cee11785d09673 0x2c5a59ec0d304dd 0x1d2c006807901a6) (w 0x2c57786be962f 0x175235fc00f001a 0xb3c3b38b1700fe 0x52c38c8303047e))) (q (q (w 0x3c006800b0d9a 0x1c542ff849b08d6 0x1c0413e86eb0b22 0x1d8c3a586bf04fe) (w 0x2b54007800d0016 0x2b544da407f9612 0x1afc03f87728d7f 0x1bac2c887150bfe)) (q (w 0x1d3c13f827d0e02 0x3400587631612 0x2c3a03fc74b001e 0x1fc007800d0016) (w 0xe24264837080ff 0xc8c31086850922 0x2e40bf8a631116 0xfe44a5849d0176)))) (q (q (q (w 0x2c2439e8737003e 0x231c38589130e26 0x1c4445087091222 0x3400586cd0b22) (w 0x1fc3ab83d9001e 0x8ec0b881aa803f 0x1d8c13e874a8477 0x3c006870686e3)) (q (w 0x9fc3a543898016 0x15d42e743f98ec6 0xd6c1af84c50afa 0x112c3b9801f065a) (w 0xbc014844908aa 0xdc437584150936 0x1d5c1c483f90e02 0x3c005800d00fe))) (q (q (w 0xfd450b8480803f 0x1bac20a814b003e 0x1c4c48886cb06e2 0xfe438085910e12) (w 0xbc014838907b2 0x1d5c007800d0016 0x2dc137401f80fe 0x112c1fa402982f6)) (q (w 0x9ec00f402f87c2 0x35a00fc7630e96 0xae42d6407f8272 0x2c573437189fa) (w 0x17421c4c00f001a 0x150458c83f98bb2 0x1c542ff801f0ebe 0x1d2c13f87010b32))))) (q (q (q (q (w 0x3c006800b0ec6 0xac016825d1612 0x8fc3b987670712 0x17fc181830905aa) (w 0x9ec36685990e2a 0x34005827f0e02 0x1d3c56a8b09001e 0x1d8c3a58389161a)) (q (w 0x9f43a1400b8296 0x2e3a587630016 0x225a006c0d304d1 0x7e0b8800f82da) (w 0x2ec1fb812d01b9 0x5fc543849e8057 0x6ac0fa85ec805b 0x3a1c4ca631116))) (q (q (w 0xe22007c4930e2e 0xb600f800f005a 0xe2623282d90b89 0xf401f88bd0e09) (w 0xa240bc45758016 0x1baa310c25904ba 0x9c413b82590166 0x8fc55a86ea8d7f)) (q (w 0x9ac36682cf04fa 0xfc01e86d504de 0x140400e87050016 0x1afc2cc87150bfe) (w 0x1c0435d88930596 0x4322bac00b0aea 0x9dc57146bf823e 0x1cf610282468e6f)))) (q (q (q (w 0x16f23a1ca310b21 0x2afc388474b88ba 0x1ab635683f48e9f 0x1823abc00b1125) (w 0x2c28640618016 0x1d7e0058a068a1b 0x22e23b1c00b1471 0x2c02047678016)) (q (w 0x1dce00587a68083 0x1da01fc00b007d 0x2c01e40778016 0x1ce0058072807b) (w 0x1d23adc00b0eb5 0x2c54640758016 0x224e0058a788f4f 0xbca45cc00b1515))) (q (q (w 0x2c56142f38016 0x2e0058ad09297 0x281e2db82b10611 0x182a50bc30d1559) (w 0x272c1814a31847a 0x52c2cc87150bfe 0x443754a3984ee 0x1bae3d98013002a)) (q (w 0x2622531cad90845 0x184253cc5931146 0x1262543c7410f62 0x222a24cc027004a) (w 0x16fc4808b23042a 0x2a3623e8afe9517 0x4c00880150e09 0x28143ab4aad8f76)))))) (q (q (q (q (q (w 0x16c4163850c940b 0x9343364abf8b6a 0xf9e1f383e89587 0x8fc2c988d30ad5) (w 0x234e1098aba87d3 0x18255dc20b00c1 0x2aea568c2bf0582 0x2aee12d8257024a)) (q (w 0x2b561358b1b04d1 0xaa256cc4e50995 0xa0c2d24ae38586 0x10ac21087ca95cf) (w 0x2c261e7848095df 0x17b4354888b1646 0x138c2c14b0d80a6 0x9462f88250961f))) (q (q (w 0x109a2d3c9910b4d 0x28435d49918216 0x1f2c1c084230916 0x1014227896d063a) (w 0x112422a87c70806 0x1bc036807100b2 0x2c664f285bc962f 0xd6c252832d13c5)) (q (w 0x278e048808b06c6 0x2c6259fc3190655 0x2c5c4f188a10e5e 0x2d060b5898c93c7) (w 0x278c3f185d71335 0x278e02c8b3f0b4e 0x278c3eb85dd1335 0x274a2d3c7c30b4e)))) (q (q (q (w 0x1f7a4cdc7d305fe 0x10342d349d39316 0x1c8c4ca89d293c7 0xac425f899b0c2e) (w 0x1f4c28980550c42 0x15c02c8483090e 0x278c3e385610b4e 0xcb459f835c897f)) (q (w 0x2c6439689b3127a 0x166c2eb87e308aa 0x169c048808b00b2 0x278c3e384bf0f9e) (w 0x130c14481c69337 0x24d42f4817b0f6e 0x1cb439789b30dee 0x23c04589e513ae))) (q (q (w 0x16c427184bf0f9e 0x266c2da82c30f7e 0x2842618ad493a7 0x9fc23b85a5084e) (w 0x1f8c4f785d105de 0x122c244857513a6 0x144c26b84d50586 0x1644cd85b10b6a)) (q (w 0x1bc036805700e2 0x12fe25f89e30ac2 0x1356491831d06b9 0x25fa25fc4bf1389) (w 0x23c02b80590b0e 0x25b42de40578122 0x145c24986cf11ae 0x15c1c085890fc6))))) (q (q (q (q (w 0x12c43e982ff117e 0x1c402c8483090a 0x15e25f87d70b4e 0x2cfc20684bd09a9) (w 0x169c048808b00b2 0x15e02b84bf0fae 0xf3a25fc42f0f95 0x13ac24944d58d4e)) (q (w 0x162608582ac8b0f 0x169e2c888a30929 0x158c2db82b10601 0x28c418048bf89c6) (w 0x95c3d982b10056 0x2941f7838f015e 0xf643bb80810e76 0x1aec12d87c315e6))) (q (q (w 0x256429282cf0912 0x6dc0dd87d704d2 0x127c0cc819d0982 0x126c037817b02ce) (w 0x243c38588dd1226 0x231c38a85ff0e26 0x22841ec87091222 0x1f6c3e185910e22)) (q (w 0xa1c20a402b80ae 0x23c04581bf00ae 0x1edc579801e836f 0x20439d82cf036e) (w 0x1f0c19183250eee 0x122435d809302d6 0x1eea0dbc2ff0916 0x124c0db81bb84de)))) (q (q (q (w 0x17fc38589130922 0x15c3ed85910e2a 0x248e0fa8300836f 0x17ba4bfc0af01dd) (w 0x20439d860d1586 0x164438583d90eee 0x1efc02b87db0f8e 0x1f7c27185b70586)) (q (w 0x1f0c19183251346 0x6ee16781ba9337 0xf644cd824f0cd9 0xc040fa870b15e6) (w 0x17fc16187bf0376 0x1f0c3e385910e2a 0x16dc15880570fb6 0x6dc4d187df09c6))) (q (q (w 0x127c0a981728f7f 0x1ba427f88bf047e 0x183402984c70c8a 0x1efc2d3839105fe) (w 0x6ec579830103ea 0x6dc27185b70562 0x1f7c040873b0056 0x17fc38888a11346)) (q (w 0x1f6c3e385910e2a 0x25fc3d9402b80ae 0x256424486bb04ee 0x59c58d84c10fae) (w 0x9c43dd826b04d2 0x126c046808b0056 0x1f6c2c8870b1226 0xc741a3402b80ae))))))))) (q (q (q (q (q (q (q (q (w 0x175449a87e2836f 0x145c26082650fae 0x59c24f8199033a 0x1ba624d806f02f6) (w 0x26ea3dfc5d9138d 0x1efc2d884e30a02 0x1c2c48989a30fbe 0x1efe02b87db0b22)) (q (w 0x22fe3e183d91651 0x1f2c4bfc0a10845 0x122c45f84890d76 0x11243df87d712b2) (w 0xd6c01580b707ee 0x22c037806d06ba 0xf6402c8b3f0122 0x1c24488870b1226))) (q (q (w 0x1f6c3e187c70b22 0x1c424d81b700ae 0x70c54c87b68057 0x22c040873b02d6) (w 0x5ec3e18777011e 0x256424586ba8387 0x160c06087d70126 0x18b40e189c109c6)) (q (w 0x145c1da821d0c32 0xc741a7849d0942 0x4cc202840b065a 0x2440478081016e) (w 0x112401583f10eee 0x1c44450870b1226 0x4ce02b87db0b22 0x20439d84f914e5)))) (q (q (q (w 0x9dc4d441c38f86 0x1f5c4c787e30b76 0x1f6c20787b30386 0x138c2db82b100ae) (w 0x119a0e1c9a30fbe 0x70c58b84678856 0x204445860f0d86 0xed41f887c30eee)) (q (w 0x1f5c2b183048c1f 0x138c2db82b1131e 0x1f8a2b1c9a30fbe 0x4d4096856308b6) (w 0xc0a2b1c21d0c1e 0x1f6c09a812d04ee 0x1f7c2db82b100ae 0x52c06d412d9346))) (q (q (w 0x5fc0048045014e 0x1ecc09686190302 0x1a6434a840f0c0e 0xcb41d883370806) (w 0x20439d8563093a 0x112401583f10eee 0x1c4c48787111142 0x4cc2c887150bfe)) (q (w 0x138c3e185a70646 0x36e02b87db1382 0xcdc20181c30d25 0x128424f832d0762) (w 0x169c4e0832301b6 0x2284224802b07e2 0x164438a85ff0e22 0x36e02b87db0f86))))) (q (q (q (q (w 0x4b4445853708cd 0x103c0e187b30d82 0x158c250832d0806 0xac1f887770102) (w 0x17fc38888a10892 0x1f6c3e185910e2a 0x4ce1da84e300ae 0x1aec0e1c0d10f75)) (q (w 0x100c17f848b0912 0x4cc24e832d0816 0x1c4445084490056 0x36c02b87db0b22) (w 0x122404986ba8267 0x1a4c17f85eb0916 0xec419b81530806 0x1cec24e849f065a))) (q (q (w 0x112401583f10eee 0x158e26b842088cf 0x1864228812d0f96 0x1a4c19b84a1043a) (w 0x1aec04985eb0bde 0xbfc3d9848b0912 0x1b439d8071081e 0xfc43bb808100de)) (q (w 0x1c542ff84490056 0x1c444508467076a 0x6fc13187ba825b 0x173c2ea85d9098a) (w 0x2c5c20287e30dd2 0x244047808b06c6 0x16459f89a30fbe 0x112401580570936)))) (q (q (q (w 0x70c205408f8a2e 0x54c35d84a1065a 0xbfc096848b0912 0x12441918467011e) (w 0xac06d816b0266 0x228438589130892 0x1f6c3e185910e22 0x10ac3e5408f80ae)) (q (w 0x1c4050842301b7 0x4b63e1806f00da 0x1aec245838115dd 0x1bc036807100b2) (w 0x101418e812d0f86 0x60a096c02b0806 0x13142f5819f0c9a 0x123435d85010126))) (q (q (w 0x268c3ef87770e76 0x1244191821d0936 0x244c271849302a6 0x1f6c3e185910e16) (w 0x11ac06d413380ae 0x122c3e9852b0fc6 0x1bc03680710266 0xc741b187c30056)) (q (w 0xcb4250849d025a 0x2cfc048808b06b6 0x164438888a100b2 0x3c2036c0570fb6) (w 0x23404580f504a6 0x52c0dd830280df 0x26c43d982b104e2 0x5ec03685b700de)))))) (q (q (q (q (q (w 0xd6c19684010942 0x268c3ef80910116 0x4b40158059167e 0x1c542ff87111142) (w 0x1b602b87db0b22 0x1be12d809d0ebd 0xb5c16c81f51485 0x16dc15883030612)) (q (w 0x1ddc040873b09c6 0x9dc0a587150bfe 0x1b2c21f840f0f66 0x164438488d70e26) (w 0xac4d187df0f86 0x36e02b87db00da 0x1814049800f0089 0x122c244860d0d76))) (q (q (w 0xfb417f897d01c6 0x36c24884930646 0x1ecc0a582770876 0x20439d843f081e) (w 0x1c2c489802b0eee 0x1c542ff8713121e 0x1f6c3e1806d0b22 0x181402240db80ae)) (q (w 0x25f41f6860d01c6 0x10fc0a58277001e 0x12243d986bb0126 0xc8c17f840f0916) (w 0x1cec2488493064a 0x244c01587770102 0x17fc389890f0e16 0x1f0c03685910e2a)))) (q (q (q (w 0x1202022c0570fb6 0x103c01540818ace 0x9dc040402b80da 0x1f5c01587b30296) (w 0x138c2db898f0562 0x17fc06d87e3008a 0x164438987150d96 0x1f7c02b87db011e)) (q (w 0x228c4ac402b9346 0x12cc13c87d70b32 0xd044c2835d0f6e 0x24404580d9082a) (w 0x16459f80570fb6 0x11601587cf0906 0x1f6c036c4e51381 0x120c17f87d300ae))) (q (q (w 0x1eea047c02b0f9e 0x22c13880ef0186 0xac3e788ab011a 0x31435987c6811b) (w 0x1f0c02b87db016e 0x36e01587cf1156 0xf6425985f707e9 0x1f0c048808b0f8e)) (q (w 0x1c244888059167e 0x23c3eb808d0b2a 0x120c02a80450f66 0x15c3ed802b0f9e) (w 0x15404680db12c2 0x1ecc01587cf0906 0x23c4fb4045808a 0x1f7c022844912da))))) (q (q (q (q (w 0x120c24283811346 0x164038802b0f9e 0xd8c252835a808b 0x16459f80910116) (w 0xae022802b0f9e 0x25c416b82d915f5 0x18e2022c5c10b7a 0x8fc18440558586)) (q (w 0x1661be842080af 0x15a2038c51b13ad 0x16fa045c3a7076a 0x118a046c2d70a6e) (w 0x2a6a047c91111ae 0x11941fb4091876a 0x22f417b40db8176 0x3d611c8a3081df))) (q (q (w 0x432096c13107ed 0x103446d4133802e 0x104448241bb8986 0x9e628085b08387) (w 0xbfe28d8a3d0bd1 0xd8e39686b714fd 0x164a1d3c4f912e1 0x57c0bc446384ea)) (q (w 0x119e0b5825688cb 0x13ac4ca8b410925 0x159e16c85c0894b 0x116c30c45f788b6) (w 0x9f413446078bde 0x18b60f982408c1f 0x1aee0fa81f90611 0x1712360c2d9125d)))) (q (q (q (w 0x5ac4e046c3937e 0x127a39dc4e50dd3 0x1dde29b85bf0436 0x5ca3d9c1530925) (w 0xa2449c47b78c86 0x1efe2ff8ab48f77 0xc0c18482130481 0x1f1e0c482668f87)) (q (w 0x16da338c6710579 0x5840bc47cb8586 0x1f4e22c89488f9f 0x1d7c037801715a9) (w 0x32c13e826a8faf 0x1f7e462892e8fb7 0x214a3f1c2e504cd 0x22ae422887f152a))) (q (q (w 0x2492449c0131125 0x28403f48bf8056 0x4400a86e680ff 0x2b1a373c02b0026) (w 0xe456249258142 0x25661888a449273 0x2b4a4b0c75d14d1 0x9400f496d8072)) (q (w 0x155403e8556803f 0xac08e80608aab 0x224e01588928aaf 0x4fc1ca4985845e) (w 0x266e11281c6872b 0xd7c1b083990655 0x5400887029347 0x15624d4c02b0026))))))) (q (q (q (q (q (q (w 0x153c2e849b18462 0x11cc2a685ce9377 0x26ee17589ba938b 0x53c090804701e5) (w 0x62c13340f3829a 0x271e4b48420829f 0xe4e1db839307ad 0x8d40e049d38842)) (q (w 0x444a549e382f6 0xe542e749e58056 0x4321cac02b0ba6 0x18dc3cb49f78142) (w 0xd94459463795da 0x19b439585c69463 0x28f60a387ae8b8f 0x290e0838a1100e5))) (q (q (w 0x1052522c5470b9d 0xd641ae8a69808e 0x187e474861e9533 0x5cc0c1864b0c81) (w 0x2b0e08182ac9537 0x27da562c1431405 0x154c2ea49f78272 0x2b4e068826e958f)) (q (w 0x28160158a050b61 0x1384245822903c5 0x4400a86c495df 0x2aa2362c02b0026) (w 0x542ba4aa9847a 0x24d22bac02b0022 0x127a361c5210d86 0x35258bc5c5137e)))) (q (q (q (w 0xefc2104b19813a 0xac00a8a9c9637 0x1841bb8424953b 0xac16382c5054a) (w 0x102c20780d49653 0x104c0244b418806 0xac25b835d06b2 0x82c104825e9687)) (q (w 0x2b460158ad0968b 0x2d1e2e8898504dd 0xac237847113f9 0xac00a85fa93fb) (w 0x2d26104825c8bf7 0x2d2e24384850e01 0x1bf25a6c50109c1 0x10425746fd8502))) (q (q (w 0x224c00880150026 0xcfc2574b4f8056 0x2d4e259854316a3 0x1823abc02b0ead) (w 0xac02440618056 0x22be01588ae8093 0x1d8a286c02b0a19 0xac00a47638056)) (q (w 0x460158010802b 0x1e9a009c02b0025 0xac45c47a78056 0xbce01582f29173) (w 0x2a4a5c02b1295 0xac55f400b8056 0xae0158aba957f 0x275a55dc27104b5))))) (q (q (q (q (w 0x7e44914b5591b2 0x16fc48086ec9247 0x2d5e13a88028ddb 0x2d6655f85790f95) (w 0x182a5adc5d9157d 0xb140304b5d86ce 0x4ec0874b5f858e 0x154c2e84b61855a)) (q (w 0x2d96285800a96c7 0x2ad25b3c5b50b62 0x13944264b69847e 0x14ac2fc899296d7) (w 0x2db613b87f28bf3 0x28da5b7c2770fcd 0x104c0d74a37858a 0x40c1bb8060835f))) (q (q (w 0x8325b8c4230842 0x8325b9c57f0af2 0xdec5b982490a1e 0x1f403d8061021e) (w 0x9260c7826a841b 0x1f2c12c80b30a19 0x151c4f2450f8586 0x16425b9ca010ba2)) (q (w 0x2bea368c3d90da2 0x5a40f14afb8a66 0xbac1334b7589c2 0x12ba5bcc19516ef) (w 0x16c0bc4b7b8976 0x2dfe3af8b7d816a 0x2e0624384850079 0x91a5c1c27b029d)))) (q (q (q (w 0x91e0e381c50406 0x174a483c90716d1 0xad43d74b858bca 0x2e2604a80c0970f) (w 0x22e60ca88b90815 0x5400880130e1d 0xd1400880408e1f 0x8fc2884b8b8686)) (q (w 0x2e3613d8a128a23 0x11d406984ad0815 0x2e3e068840a895b 0x2e4600880150dfd) (w 0x18325c9c0d11701 0xbb459e4b958d2a 0x9bc5698b80967b 0x2e3c2398010972f))) (q (q (w 0x2d462a88b509733 0x33617680cd04dd 0x2e665c784751731 0x2d4251ac1691469) (w 0xbb400a4b9b8976 0x62c1374b9d85d6 0x1f0e33287c2973f 0x2b4a5d0c54907f1)) (q (w 0x2e5a5d1c011032a 0x11cc4494b97832a 0x2e9e2ec8b66974b 0x2e925d4cb8111a1) (w 0x25a41ae4ba588ea 0x2dee1a08b7a9757 0x3f252fc27514bd 0x28f418340f981f2)))))) (q (q (q (q (q (w 0xb7e33a82de81fb 0x108a33ac24f0c01 0x4c5c84bad8212 0x2ebe297849e9723) (w 0x233424f4bb182fe 0x4fc09c82ae919b 0x2b0e5688ac29767 0x173a163c2c700c1)) (q (w 0x17942378421077e 0x109415285b6976b 0xdcc5af85b6976f 0x130c1064bb7976e) (w 0xdcc1df81630b9e 0xa9c15281030842 0x2edc5da801714c6 0x2624426420d88de))) (q (q (w 0xa1c05a4bb5909e 0x58c00b825704ba 0x109c1528487098a 0x2ee62f185b0976f) (w 0xcac4b4805d176d 0x251c2484bb78036 0x11544284bbb8b82 0x122c2aa83c6977b)) (q (w 0x2f0621e8842977f 0x18ca5e1c43d108d 0x2f0a5e2c59111b2 0x11243bc82cf1776) (w 0x12444a386329777 0x21fc429887109ca 0x11a45dd87cb10ee 0x122c1a484b7177e)))) (q (q (q (w 0xc8419589690732 0x8365db820d0036 0x21e443285f910d9 0x2eee52b8b68976f) (w 0x2efe43c8455109d 0x214a5e3c4551095 0x95a5e4c87f08aa 0x9144e74bcb8512)) (q (w 0xf1403e87cb139f 0xe64260888f138e 0x6c195896900be 0x83610684bd041a) (w 0x1e4a011c02310dd 0x21fc2c887939146 0x251c3bf48a390fa 0x21bc433887b166e))) (q (q (w 0xbd42378424928f 0xcac4b4805d021a 0x1f403d801b002e 0xf64413420d841a) (w 0xf644274bcd9052 0x26244384bcf9082 0x2f4e3bc849097a3 0x2f4c5e8cbd110ed)) (q (w 0x169a5eac91317a7 0x4740864bd782d6 0x2f6e17c883097b3 0x2f7603d807d05e9) (w 0x2f7e17682eb0025 0x109239fc0170e7d 0x1cfc5f0c1430276 0x2044231887c8e7f))))) (q (q (q (q (w 0x185c46b87110b82 0x2f8e22484950d9e 0x1cfa4a3c94710f9 0x6c195896900ba) (w 0x2efc2908bc68037 0x204239fc5c10b7e 0x1e4e43f879308c6 0x1cb448588810b25)) (q (w 0x109c15287930b82 0x251c2248be302d6 0x6fa5f1c2cf0916 0x242c2c9827117ae) (w 0x2f8c41285c10e5a 0x122c22482cf128e 0x16dc1528426928f 0x2f8e5b7859297af))) (q (q (w 0xb9c45f87cb128d 0x50c00982e1044a 0x21c42728876928f 0x1b4c5e94be58ef2) (w 0x112441285c10e5a 0x121c4a384bd0f96 0x50c00982e705c2 0x25a424583570842)) (q (w 0x6c10682cf0642 0xb9c17480128037 0x251e52b8a9e841b 0xb3254fc59d0e8d) (w 0x21d25e9c05d00be 0x10f443f4be785f2 0x11e25f5c84717d3 0x1de42d64bed880e)))) (q (q (q (w 0x12f42e585de8ef3 0x89411883530b0a 0x2fc65e0887a97df 0x2fc42c88bd50e15) (w 0x1d25f9c32117ab 0x12dc3418bf58632 0x27c5ec4bf397e6 0x10845f78bf297b3)) (q (w 0x16c25f7c9690036 0x47c2db4bf38b96 0x2fde23c840713ee 0x2fe6439898910f1) (w 0xd5403e834917ed 0x109c5f7842117e6 0x21ea5f7c07912d2 0x16445f84bf3887a))) (q (q (w 0x1704396890b17ef 0xcaa451c4491146 0x1ce600a80110e72 0x25a44478bfb884e) (w 0x2fbc4b48be105ea 0x109c0858bf497df 0x2ff65f789690036 0x2f84172888f1559)) (q (w 0x228c2104bff92d2 0x2ffc4b482cf0642 0xc6425b848c9147 0x4400e48a39146) (w 0x2fbc00d88a297ff 0x2fbc4b48bd717fa 0x2f5e14382589147 0x20bc4198a791061)))))))) (q (q (q (q (q (q (q (w 0x21c4295886897df 0x300605080d697fb 0x1dca4a3c9470f2d 0x300e23480150022) (w 0x1d02602c07d05dd 0x148441840218042 0xef44c84741905a 0x254c37f4c078022)) (q (w 0x26fc59b46ff8e02 0x8c40ec8aee9813 0x2fee4b48bfa83b3 0xf1459f805f15dd) (w 0x2f840ec8bfb0842 0x2f9c4334aef92d2 0x228a5f3c87d10f6 0xa9c2134aef95de))) (q (q (w 0x12dc2ae42a789c2 0x112403b86ff097a 0xa9c2e683c5002a 0x2f844c8842117ea) (w 0x228c00d82cf12d2 0x2b4412e401b95de 0x1736341810c8abb 0x97237fc5e11239)) (q (w 0x1ca101c203040a 0x9f412d48a38916 0x241e13b890695df 0x2d25f0c27b04b5) (w 0x2fd612e825704fa 0x302e42283d910a5 0x100a606c13f13c9 0x153451d4c0f88d6)))) (q (q (q (w 0x4c6014a3b88de 0xb9c23780149807 0x25564aa80769823 0x304e432852b10d9) (w 0x304c290851b10c5 0x79c25382329827 0x305621e883e83cf 0x1736213805d0b99)) (q (w 0x15242e8857f0465 0x12340b4801302ce 0x305e16a882e8aff 0x124260cc2d51069) (w 0xf144e747ab8f56 0x9ba60dc47900fa 0x252e008894b1126 0x1eaa60ec19504dd))) (q (q (w 0x164c411870b1226 0x1e4e3c9887c8f57 0x1e0a253c4a704dd 0x30862138c1f8d06) (w 0x1a0a611c13d17b1 0x109c02e87830966 0x30964e3832b12d2 0x1ec03c855f139d)) (q (w 0x213460b892e8abf 0x30a64fb826e984f 0x2fec2708427044e 0x2f6412e4c2b92d2) (w 0x17c5e9842702f2 0x30b6245832b12d2 0x309458f84710982 0x6c58f4c2f8036))))) (q (q (q (q (w 0x108461184269863 0x30b66168c249847 0x1e4195805f139d 0x30be6168353185e) (w 0x30b461784dd1549 0xfe2616c4c1184a 0x1f45f643f98a76 0x2a945ba87830142)) (q (w 0x17402f8421084e 0x9e42b9832b12d2 0xd5400d8c2d07f2 0x174213ccc250692) (w 0x2aec3d543f98bca 0x5c25381791042 0x109c611878313ee 0x25a402e805f0842))) (q (q (w 0x6c26283210656 0x308421044a784f2 0xcac4b4805d0976 0x2aee0bb82568f57) (w 0x3002253c7ab094d 0x62c133826f0502 0x120c26247ab9296 0x1ca4a5c4a704f2)) (q (w 0x274400e4bed820e 0x257c00889a90026 0xfe62a783f892bf 0x11c41fc895f13f9) (w 0xd2400d83211476 0x271c13c84a706a6 0x138403e81e287f3 0x5c203876f08f2)))) (q (q (q (w 0x109c55289f70f06 0xcac4b4805d00be 0x206c290881e83c7 0x271c1fc81e28edf) (w 0x252c25d83550692 0x79a1fcc4a704f2 0x12ec2a9824b090e 0x109c195873900be)) (q (w 0x9e400d846f062e 0x9e45dc41e7938e 0x17320f3c1e707f2 0x79e0f3832b12d2) (w 0x79a253c28f0e69 0x52c04045cd8906 0x2dbc40f87e70922 0x17fc365870b1226))) (q (q (w 0x20842c887130e2a 0x16dc158814d01e2 0x11bc5fd854f1856 0x308c4fb844903c6) (w 0x25a402e8421084e 0xf2078c3210656 0xd240784739813a 0x6c2e6835506ae)) (q (w 0x3c60f383f904f2 0xddc0f3c00b0b6d 0x2a9403d831704f3 0x256a078c3f901e2) (w 0x10f441c43578232 0x17362388c3087f3 0x95a3c1c057100d 0x1154414494b84f6)))))) (q (q (q (q (q (w 0x1dbe3b785bc93a3 0x109251dca91108d 0x2ef443e44258272 0x10960a084249523) (w 0x209a5dcc2d51059 0xf25dec835087a 0x27dc2114bfb8142 0x3096273856a9803)) (q (w 0x9b2615c52b1771 0x305a136c89313ca 0x21c2615c5c11856 0x4c44454c2d982a) (w 0x30c629089d6985f 0x97412b828b0169 0x30d621e88689867 0x214a61bc43d10ed))) (q (q (w 0x30d441e4c3987f2 0x9740b186209877 0x25a45e9805f1846 0x1cd261ec0f10656) (w 0x30fe13f825b02c6 0x30f661e898b01e1 0x108421381e3183d 0x1741a48969187a)) (q (w 0x12dc25e83550656 0x1f43b540f181e2 0xd2654a884a83c7 0x182a1aac2751229) (w 0x118c404476b8eee 0x1cc4af4c1f90de 0x1c06380807500ee 0xc84380848b17a9)))) (q (q (q (w 0x3c43e589691322 0x257e56e87068e03 0x122c44785cd0afd 0x1f2c4c8870112be) (w 0x15fe00d80f112d2 0x1f2c2af8c1b0841 0xcac4af805f0916 0xd522afc7cb1322)) (q (w 0x21ec40788690a56 0x17364d3877e86ab 0xac43c98c2d06aa 0x11a400981dd0552) (w 0x157c2108aa50892 0x13044af848b0afe 0x25a44c883210e02 0x3c43e583530036))) (q (q (w 0xd56243895e86a7 0x25a44c887cb06a6 0x23a43bc435381e2 0xaa40b08c328abf) (w 0x21dc53388708aff 0x1bcc3bc880f10d2 0x124430b89130e46 0x122c2bf82b117ca)) (q (w 0x12f426184b712be 0xc84195805d06a6 0x6c4b489910f96 0x784157401b81e2) (w 0x21b402b880881e3 0xd4e37084cc80af 0x28ba2bfcc371081 0x23da380c4e71162))))) (q (q (q (q (w 0x21ea3c9c6090a36 0x16f22e6c86f0b9a 0xf6446148b19826 0x201c295880891ef) (w 0x107e20f89e6934f 0x1e4a4f3c5db1401 0xf142c24a0189ca 0x30ac2de4a2f8772)) (q (w 0x16f4295881c95bb 0x306e21e881497ab 0x203a615c3c50ab5 0xc6400d4c3d8bd2) (w 0x10401e84088037 0x31065688c328813 0x10a2621c2d51049 0x311e00a8c458212))) (q (q (w 0x312643389ab10dd 0x792625c8d9166d 0x313615582ad0452 0x1da627c3790029) (w 0x442fd4c5186f2 0x40c1ba80608bf7 0x4a629c4230842 0x315615782330212)) (q (w 0x315e17182e10025 0x223a522c46f1489 0x301c44e488f98a2 0xafc0858bf4980f) (w 0x226a628c05b03fe 0x304c2df4c599142 0x102c1a7840498b7 0x1bd44d989aa869f)))) (q (q (q (w 0xf262ec08b0762 0xadc2884c5f8186 0x3186372872e8a23 0x1f92631c9d7104d) (w 0x21b2632c27504ee 0x1082633c8651326 0x2b32518c6e11462 0xdb426584d309de)) (q (w 0x1a1432d861d000a 0xa4c4ca8c18800b 0xc4c19b461d8522 0x29da189c3b107e6) (w 0x16002805103aa 0x1a54189866d0c3a 0xdc49c86190cb6 0x4d41d886e111d2))) (q (q (w 0xfcc51887dc87e7 0x5fc48a8449082e 0x1c2c29588cd02fa 0x2cdc38888a11356) (w 0xfce2c9870911ae 0x275c18980050cd9 0x24e430c865b0d2a 0x5f40bf80370a56)) (q (w 0x2cdc09a83b10dc2 0x9f40718a86800b 0x2c2c12b8673014a 0x5ac15882bd0f7a) (w 0x1ee4544830913ae 0x2140278083010e 0x16ac002804d0096 0x243c2ff89ab07e6))))))) (q (q (q (q (q (q (w 0x1c5447888a111ae 0x1c2c38887090e26 0x105c2c988cd122a 0x23a425240058a56) (w 0x9d400242bd9226 0xc4c0ad866c800b 0x186432886950306 0xec416b813500d6)) (q (w 0x228446b89ab166e 0x233438587110e12 0x200a189c52b0b26 0x264c0bd87db08aa) (w 0x1f942c887111142 0x1e0418982770ffa 0x14ac00286db0f6a 0xc4e1d68af6800b))) (q (q (w 0x134429982b703a9 0x197435183131166 0xe3c08d861100a6 0x1dfc4ca81f702da) (w 0x244c47486e10b0e 0xfce275875d0f9a 0x23e4081850d0f95 0x2a12252c2cf1772)) (q (w 0x1f34277861d88b6 0x14cc480875d0f32 0xc8c30346738b7e 0x1d743cc87cd0922) (w 0x40c21146079202 0x93c41682c317ea 0x181c0b583df0cda 0x112433986830926)))) (q (q (q (w 0x206c2df85331226 0x1c2446b84a5107a 0x29ca303c5910e16 0x222c0b6849309de) (w 0x14cc41e845b0c0e 0x21a425285bf1202 0x1c2448983f311ae 0x1f3420b85910e16)) (q (w 0x1121f9c75d0f32 0x5c41c7811b112a 0x23a42c3877f132a 0x1d743cc87cd1226) (w 0x21a42528a6c808b 0x201c1f98957008a 0x13ec2484005800a 0x1c640214045864a))) (q (q (w 0x7d40fc86050366 0x187430c871702e2 0x9d422d845905ae 0xfce491871683eb) (w 0x7d42df8537150a 0x129613a845b08b2 0x235c30b85ff107e 0x1c44384871511e2)) (q (w 0x1d843ce87d10b22 0x181e002880910c6 0x1f3a339c447165d 0x29f4445469583fa) (w 0x17b236dc5ed0ce2 0x110458648b38886 0x244c3658aa10886 0x1e743e8870b0e26))))) (q (q (q (q (w 0x16f429b89490ec2 0x1c2446b887110c6 0x1e5c3e5882e92af 0x235c4ab8b670af2) (w 0x20243038c1f0e12 0xe7a002c561000a 0xdc250460786ee 0xe3c24849578072)) (q (w 0x2bc2536c91309f6 0x29de38a85ff0576 0x124253ec1db00c1 0x211419283918722) (w 0x1c2c48983f2950f 0x9721f9c7150bfe 0xaac0ed81790aae 0x306456882a9143a))) (q (q (w 0x14dc24f4a1d859e 0x22cc4454af182fe 0x2c3622c845b1167 0x22845788957127e) (w 0x244c5508a6d0e22 0x10f43e04b2f8e16 0x12944224b2f965e 0x235c4788b2f0fba)) (q (w 0x24fc38a85ff0e12 0x22844ab870b1226 0x116430e44a58e22 0x1c2c489893f0c3b) (w 0x1c444508af112ae 0x12962528590965f 0x307e400843d101d 0x248a252cc3b094a)))) (q (q (q (w 0x1c542ff88f103ea 0x1c444508957127e 0x2cbc38589130e2e 0x2140438a0683eb) (w 0x1c542ff850103ea 0x16ec0d0830683eb 0xc9c186849d0942 0x17b424884930292)) (q (w 0x24fc38a85ff09fe 0x1a1c345870b1226 0x2bc44ab84591116 0x13fe22d87111142) (w 0x2dc2343c38303cd 0xb54413868b946e 0x1a1c27f4a07859e 0x131c2b08a0707e6))) (q (q (w 0x1f0428085ab0892 0x7d613a859303ea 0xb3c16a868b0ffd 0x162424586cc87e7) (w 0x2dc40ed82c50912 0x260c4918492858b 0x17fc38589130c3a 0x1f9227fc5910e2a)) (q (w 0x13fc13b87fd1566 0x1ffc1f989d70a6e 0x200c38488d7058a 0x1ed440084550b22) (w 0x11240fa87450f02 0x1bb411b865683eb 0x1a2c5dc42c588b6 0x112426382c5059e)))))) (q (q (q (q (q (w 0x235c2ff87990f9a 0x164413a87090e2a 0x158425281f5100e 0x29b433941f5800a) (w 0x25242e08a1d058b 0x244c49f870911ae 0x228457889570e16 0x40c53e43f38e22)) (q (w 0x2b44252c2ab0552 0xfcc5508a1c89ff 0x244c38488d70b82 0x88427043f38e16) (w 0xddc1ea89cf0b0a 0xfcc28b805f0a06 0x177c2318275122a 0x170416c88b287e7))) (q (q (w 0x21141b88a6d1292 0x255c5788a4d07e6 0x228446b86cb127e 0x1c24389891311d2) (w 0x14231870b0e22 0x1a941e743f383ea 0xfce1f98c1e8b0b 0xb1e2528a37058d)) (q (w 0x12961bb83d5073d 0x12722efc50103ce 0x6c2ef43a5874a 0x2a7230ec5010bbf) (w 0x18741f946578022 0xb3c27f43f3800a 0x1c2441688d70b82 0xe7a343c46314de)))) (q (q (q (w 0x140c1bb83d50036 0x7d41f988070d0e 0x21c1834005800a 0x1ddc58641f5810a) (w 0x29b445088d706e2 0x1c2c388870911d2 0x6ce02181b287e7 0xdc2343c50103cd)) (q (w 0x2fc2345caa11112 0xf3c0a246a5800a 0x14c2f686a91116 0x19ce16b8672828b) (w 0x1a922efc5df0d49 0xad44da46ed8f96 0x222c3fb85ed04e6 0x5ec548845b0fb6))) (q (q (w 0x31244c98bb10762 0x26cc0fd85ff133e 0x1cb439787330da6 0x1e943b489d71042) (w 0x219c437852b0fb2 0xec6419880d1086 0xcc41f781450155 0x230c12785ef0646)) (q (w 0x17cc3068a710c4e 0x15840fd843f12e2 0x1cbc3ec87a50ed2 0x1cc4365872d0d5e) (w 0x267c421852b0b7a 0x5f40bf88331086 0x3124369880d0bf2 0x14ac2de872d1366))))) (q (q (q (q (w 0x1bb41d8886f10ce 0x16d2002c0050bbe 0x15e4352850b0016 0x2b0c0304005800a) (w 0x177e03b83808763 0x1f0a352c8950f2d 0x7dc2d64117822e 0x1642376c4fd1382)) (q (w 0x130400247459896 0x1f0e1ec8814800b 0xaaa0ebc1d70551 0xb4c07f42298452) (w 0x554151c29d0546 0x2faa001c003049a 0xddc5684889800a 0x273e2bc85b69167))) (q (q (w 0x16d2503cb591111 0x287644489cf939e 0x19b4127824d1131 0x222a537c32307d6) (w 0x52c198830305a6 0x93c00f80ab062a 0x5b453883ef0cda 0x18343128a6f0b4e)) (q (w 0x2ec421f8a7312e2 0x1304408827503f6 0x23743d687710fc2 0x17fc38888a10e16) (w 0x21f442385910e2a 0x187443988370562 0x15f41cf83650706 0x281c285801b0b62)))) (q (q (q (w 0x2224005800510d6 0x19d444c4005943a 0xcc64b8831594e2 0x211230eca61064d) (w 0x96233ac84105f2 0xb12090c1210246 0x14dc3ea88770dda 0x23a42de85c10a42)) (q (w 0x235c4a48913127e 0x1644385870907e6 0xbe43ea87650f42 0xb3c58988228247) (w 0x5ec43b85210b7e 0x1c2445088d7126a 0x48c43b85910e22 0x13145f38c3b0cea))) (q (q (w 0x1d7a091cbeb000a 0x1a0c18e848d02c6 0x22fa162c27b0806 0x1f6c0d8846908da) (w 0x22a461043f394ca 0x16d450782c30016 0x178c50282f30b62 0x1d5a002c123000a)) (q (w 0x16dc5eb81238166 0x40c26d83b08ddb 0x2bdc34e864689b7 0x275c409469d82e6) (w 0x22260ed85888ebf 0x15aa4a7c94f0dc5 0x1bdc292849f0422 0x3141a74a079142)))))))))) (w 0x1026235840f0812 0x1c1a50ec41506b5 0xba410680150022 0x14c3))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,777511577262185825676904652828),(2,1144050660432199899),(4,15089733908562725355524),(5,16980213949),(6,968378385838825631),(7,59152836500852785484785768382091804676),(8,113261375897747),(9,113261375938718),(10,113262785314974),(13,129758010237125),(14,1080970574069645424),(15,188186834760201105790816354310),(16,153941828894725),(17,9150639029325103300719),(20,104465885880343),(21,130305819607204),(22,2194800032385321308686015562851482927395126465505192361988),(23,188022595969094),(24,106663500726279),(29,106663500726409),(30,106663500767378),(31,106663836401810),(32,109414427410578),(33,17716936713),(34,195721459048525),(36,11275534473),(41,15089778950057228369924),(42,16980074605),(43,792354169325653143197533536288),(44,129207516225731),(48,13691617436),(53,14942214005766452543494),(54,66528037658660),(55,101166076854423),(56,1720444884228071483),(57,106663500832914),(58,106664373272722),(59,113812473921682),(63,117658147291287),(64,871606505891931988561775493152),(69,1657386792527847503),(70,210015244574767),(71,1860056470931521615),(72,1540292101295194191),(75,1270064574820999191),(77,127242468005662085500534803),(85,1243008891927830546),(86,1243039678521843730),(90,85772108734610),(95,1252017190694215698),(96,1252047977422446610),(102,1148518521434792083),(106,819742003801809042),(107,963857191877664914),(109,12618144951404268347417),(111,15384863813639971684378),(119,76775976884360857431294102),(120,1058450378587398298),(121,7969822195093500838038),(122,2292105426830165765949484571869188),(124,15121510078609214046209153087049875460),(126,435580206647270394557213524506863172894724),(138,1441185969377509405),(139,1000352269940497351730329354269),(144,12349350045),(145,1139541013624463509),(150,12617996332616565383199),(151,17613853160288775911932482322849480708),(153,837759151493054619),(162,3925083617061781419944554586466004942257700868),(166,10805821596),(167,855785096552505513),(183,119988322769652000655196164),(185,1315075283132653602),(188,94569275629730),(193,1324083581899038754),(194,732949363068074816991870132232),(195,70124486727690471777525896),(203,819750800968704162),(204,1035923583082487970),(205,1035927981128999074),(206,1035927981531652258),(214,8053252101),(215,17181909145),(216,968378385838825625),(217,89470250784581447735083032),(219,126458200178887),(221,16711868585),(225,136903627448473),(235,855787295844196525),(236,8707921659766834151599),(239,1058450378587496602),(241,139652943757487),(243,16980476108),(250,175926021652497),(253,1914088669464338473),(255,104466155413658),(257,11879686292),(262,1148531167496462499),(276,846779546028302490),(285,1333096279047479334),(288,11216124826914795126824),(290,97318457409704),(291,72544109294885952004866184),(292,1040432681274646678),(293,131953275011240),(296,19949416075656205592215556),(310,7600914343464887763102),(316,1139540463869190347),(326,1121489226686472342),(337,6369374840931826283952350211309586),(339,71939794188739549316243643),(350,229260523446379),(354,579425459811513074286670979224),(355,9335110967619680190651),(366,210015244214303),(367,14905536699748875354142),(376,139650796044470),(377,140754468716763),(380,69827377897575),(383,4685981960860928032809),(393,12175278980096028401733),(394,1022656043621925392297821782020),(395,128656686538949),(403,1459212463857246274),(405,13691822274),(408,562160594742472112168636382775622680756228),(411,1468220762757849154),(412,1468229558850871362),(419,1035945575865442498),(420,103371644043164846922571798),(423,128108004565142),(425,1878061525001658410),(426,138553968836754),(427,544982289659494429),(433,1724930340168572950),(439,1785981),(440,25502392365),(452,1720444884026581023),(454,193520355352608),(456,23891386436),(457,16107839691),(458,1153061707239186583),(466,1612349146651041871),(467,117269973957713831009583108),(468,210015244394575),(471,12175351037690066329669),(472,986400481130938538),(486,202317723713613),(487,1513271052884099148),(491,131955422773452),(499,14647124667723489001476),(500,4464621033075992100905),(505,8080646800014145151129),(508,14362320982),(516,77077618169577487453143193),(527,8670974137770540777659),(530,120410080534679),(559,1720444884026613839),(561,25233924137),(562,94569275646117),(563,12617973797),(588,23891640325),(594,8892393622247378100420),(595,9150404808061968646292),(598,77077839584549566758051999),(607,981897980142665853),(618,1765472632016846924),(621,71637525768281903221538973),(639,1058466322647072955),(646,139104396091548),(647,1139543209426747545),(648,4612194985665668538409),(659,210015244656719),(682,1144046262788374758),(683,112161730027669),(686,112162736734356),(687,1878133001713328188),(689,130307900293339),(690,96718235033275085355417632),(691,210015244501023),(698,76473302905775407435628702),(703,16913399920),(706,1747458233507364940),(707,195721459228708),(708,986391685037899923),(710,28723265586),(723,8120729636),(737,1720444884026638395),(739,4685968442363786805298),(742,9298276034508115968060),(751,8633995072433504403602),(755,25233924121),(756,1657386792662171689),(757,14499438098204019703812),(758,14499483139698522718212),(759,14647012050793696116740),(760,14794586003383372529668),(761,14794631044877875544068),(762,15089787958356128956422),(763,25636626463),(764,572015983461122086),(765,1117005968963780728),(766,1423205656064114732),(767,3547457),(768,27716632626),(770,3252489),(771,8707921669113823994052),(772,1720444884228071518),(773,1582216129875072045039775274549252),(774,14610163604140780027908),(775,104465886814358),(776,14942204997467551956996),(777,126034501461787381667807268),(778,14351918195407746891782),(779,3481957),(780,14610172612439680614406),(781,1787960941326123026),(782,1703915548325005355557445796233222),(783,229256563925051),(784,1121499672852316308),(786,3252501),(788,3186967),(790,11216124833512066236456),(793,1720444884228071511),(794,3449113),(795,572025879401316411),(796,16980082797),(797,3186971),(798,3219739),(801,3219749),(802,3252517),(804,3350821),(805,3186983),(807,3252519),(810,3449129),(811,927837192025522216),(812,3186987),(813,3219755),(815,28454830130),(816,28253503538),(819,3514711),(820,3416379),(821,3416411),(822,27985068082),(824,307032101584110996091390001156),(825,21104029944759379477336912660824899588),(826,1135039056016367700),(827,106663500726277),(832,2629913),(833,15705358483),(834,3219787),(835,139104396075212),(837,8388976681),(838,3285317),(840,3187015),(842,11476992165),(843,3285319),(845,3187019),(846,1825610005947136752539713860313122),(848,106663500726289),(850,69827109306427),(853,140754199961753),(854,4464535452036943626296),(855,3449173),(856,486435494503677972),(857,4464535452037144838166),(859,3449175),(861,1441211807900737568),(863,851282594758877330),(864,210015244443679),(865,4685981958111276548134),(866,927843789497942074),(867,210562785607712),(869,3514721),(870,873790697559441448),(872,544983389372465174),(873,3449189),(874,100616656699542),(875,38387564232380473602957353),(877,29231415499001094665654242567843471907301810552836),(878,4058747618660606165062),(879,3383659),(880,3416427),(882,3481963),(883,1035941175671111782),(884,11073953900),(885,927837191354384408),(886,1139539910958850201),(891,3481969),(892,1053948976305422442),(894,65289927183393321821347976),(895,9372081033455855141047),(896,4612194985665601437738),(897,1135013769598091388),(898,106664843034770),(899,106663500726356),(902,2891897),(903,963883581633183830),(907,195720317870121),(908,1441184869328953369),(909,3473529),(910,563016481123041336),(911,136904701313177),(915,3023205),(916,563012083210747952),(922,101166345371796),(923,66524614721561),(924,106663500767381),(925,90717830389867),(926,131954080358574),(927,115461787800176899405111358),(928,8855473085557985108026),(929,8120844338),(930,572023680311025726),(931,12617973923),(933,1720444884026613847),(935,1697919189308506192),(937,1004420374849577106),(939,139104127639708),(941,9371950409822120460434),(943,1720477324451766382),(945,132507057873052),(947,972895727884877970),(949,4259929638372363518329334689455885696635027460),(951,14094393462680718401630),(953,972895730032459922),(954,11806479191216354689049),(955,1720571878760570927),(956,1711499815500619836),(957,208915598762043),(959,195721459228740),(961,792351144575886188716407324704),(963,13355951675504417628234),(965,896345364087651972125243048010),(967,14094393464879741657182),(969,4685981960860928294960),(971,210015244501051),(973,1720477324451766366),(975,128657491206250),(977,1035950524204638402),(979,571994494771393794046346641558),(981,64685132263725575039074459),(983,279798931323641768027426439172),(985,195720317820963),(987,1769938845497073698),(989,17181909161),(991,1950092726733447193),(993,12214526035),(995,855785096552456355),(997,16980476091),(999,94569476980901),(1001,210015244574799),(1003,8486331036854419488920),(1005,118209782268057),(1007,188574767702078),(1009,1148520721666203814),(1088,12617809977),(1089,100066833408057),(1090,196825936879654),(1091,544983389372350514),(1092,8670956106328527184019),(1093,14462598659850004201478),(1094,1582191371073917402547305542893572),(1095,1148538315395580050),(1096,140203504918735),(1097,113261375971486),(1098,3137657),(1099,1541626551262151142884897198227460),(1100,14351864145614343290884),(1101,1612350796187099174),(1102,122060489056403),(1103,1148548761293119647),(1104,3481959),(1105,129205636685970),(1106,1148557009375576286),(1107,1148557009375445199),(1108,140754468577483),(1109,12618716999275512823830),(1110,1148554810352296158),(1111,1148549312122773662),(1112,14094393464882962882654),(1113,1058466322579955899),(1114,12617678885),(1115,1630365194897940522),(1116,69823657405488098287272086),(1117,3088743),(1118,136901479940246),(1119,113262516822174),(1120,12618036868861838114895),(1121,4685954936513512489010),(1122,3137879),(1123,13209409044479287640143),(1124,1148550411634393254),(1125,27649843256),(1126,544996034964029478),(1127,3088681),(1128,1148538315932745878),(1129,1720444884227596335),(1130,66527836299334),(1131,3383679),(1132,3137913),(1133,136904768684201),(1134,3416405),(1135,25703686200),(1136,27918278712),(1137,986406529182982294),(1138,210015244476478),(1139,210021687222334),(1140,3416445),(1141,3121529),(1142,1040453574143271062),(1143,1153061708514517182),(1144,3481897),(1145,136901949841558),(1146,186922815889413),(1147,38387342839918694645801010),(1148,139100973129882),(1149,1121518367435841689),(1150,572023679438274616),(1151,195721459277860),(1152,210015244378174),(1153,1144036913717887150),(1154,16711876777),(1155,544997681479884825),(1156,3088705),(1157,3449209),(1158,13208440772759499882534),(1159,3514649),(1160,3383639),(1161,3416421),(1162,572023680512278584),(1163,10920981429183024775176),(1164,18858582072),(1165,1720568580225490976),(1166,140754200232119),(1167,196825936937063),(1168,1153058409979633880),(1169,1441211808303480877),(1170,100065961246871),(1171,127005875314838),(1172,69827109437502),(1173,1153061707843354831),(1174,101167350997015),(1175,210015244443710),(1176,1148521271623344282),(1177,4685936913318104653894),(1178,1612358493171146790),(1179,13577871053491706396720),(1180,14462675234789779685392),(1181,186931338715141),(1182,1612358493171146822),(1183,2916357),(1184,188421),(1185,1144019321196175518),(1186,1144036913717919911),(1187,4686035996356653686809),(1188,1720444883556876367),(1189,103366375317668),(1190,986392784549527699),(1191,2973817),(1192,136904768684215),(1193,69827109306430),(1194,67103463594872390540550306),(1195,24025817095),(1196,3763473600043745951748),(1197,544982289659494420),(1198,828762948092846230),(1199,138551485546642),(1200,569483248557709473859642834972),(1201,122060220801174),(1202,77380144830941916288123055),(1203,70126220762173494508462216),(1204,1663173),(1205,3121273),(1206,2089303612203088261587729672962052),(1207,8121057348),(1208,14315015698961427202052),(1209,1148557009375559868),(1210,196823789453415),(1211,196828621758567),(1212,117571246064808974679588868),(1213,17181941947),(1214,1441182670104338464),(1215,122060488761491),(1216,896368328881499156793367478314),(1217,1441185969377484837),(1218,131405465313438),(1219,100616455241791),(1220,195720653922372),(1221,140204713124076),(1222,12349374525),(1223,140204713058540),(1224,120410080764051),(1225,1612358492768493606),(1226,208915598762044),(1227,12349374485),(1228,136901815623844),(1229,70124745022643199228035208),(1230,1139547611097522360),(1231,195720251088973),(1232,8744810636617775857818),(1233,1044953874094899336),(1234,1724193003145262854089452858425348),(1235,8634112146777865838632),(1236,1135020367473262716),(1237,1612358492768493638),(1238,25703579684),(1239,10330361346455935025160),(1240,8855513644349823500479),(1241,3449191),(1242,11806488197316097802265),(1243,210015244476475),(1244,140204713124028),(1245,1153061708111470767),(1246,66527701696548),(1247,3137895),(1248,8121057316),(1249,1825610005947136739028914172723204),(1250,1153061708111732943),(1251,14899962053),(1252,140754200363177),(1253,16980475965),(1254,1612350796187099206),(1255,139104396058812),(1256,963872583362273338),(1257,131956295295185),(1258,572023680311025758),(1259,210015244632123),(1260,4685981958111276613694),(1261,3023169),(1262,3800421137436423536662),(1263,1148557009375518942),(1264,210019539738734),(1265,8560118005452406923303),(1266,113261375897751),(1267,1148554810351902895),(1268,1058467972920991898),(1269,188574767890526),(1270,1657386792527724585),(1271,1148557009912447198),(1272,1148520721598955670),(1273,140203706269759),(1274,193132549882357634578994298886),(1275,102265051635863),(1276,9408974521053518610654),(1277,999917328065355935),(1278,9408956492909703970936),(1279,1153061706769293471),(1280,572019282264440880),(1281,122060489089183),(1282,17181941995),(1283,1914091971288031279),(1284,1148554810352271576),(1285,1144036913717919918),(1286,12988048106798344429600),(1287,131957302050973),(1288,1040435979809480854),(1289,1040435979876753577),(1290,119852606586963),(1291,1540282755446251587),(1292,1148548761561784510),(1293,1053911039865626708),(1294,74961296959428143818670216),(1295,69827109437531),(1296,1720444883825385566),(1297,140202632265839),(1298,1148547113099706558),(1299,1044957723593662600),(1300,6789163015433339715732),(1301,128650444644436),(1302,6369374840931900075437192479227932),(1303,9445818463006825767088),(1304,15385584476995955048555),(1305,193528073011232),(1306,130307832791211),(1307,1139539911093215405),(1308,1139540456217493529),(1309,139652339056723),(1310,279798931323641769676693880836),(1311,129207516225743),(1312,139652608213087),(1313,571994493996662073095202496662),(1314,1153061708514418895),(1315,140754468577477),(1316,572008835225968690),(1317,195720250761257),(1318,23623090193),(1319,140754200355031),(1320,1153058409979633848),(1321,3969705527226055608408041352943449498923876356),(1322,12961514543364230834515504117107965956),(1323,3137857),(1324,1657386792661942313),(1325,1441214007192395801),(1326,2679109),(1327,11806461204855593074729),(1328,9408767324131020882004),(1329,14698537114),(1330,999917878961954969),(1331,13577312604388932247593),(1332,1117012018962178185),(1333,2515296122368746694291070814126084),(1334,27985420365),(1336,14351949740946371952644),(1337,1769961385753706500),(1338,1720444883825049647),(1339,1697925783156621341),(1340,544997684500004920),(1341,231453036814386),(1343,1540282755446382614),(1344,231452902449202),(1345,9187523502032366895240),(1346,210473382429295761660389146628),(1347,195729982193741),(1348,1333096278779002897),(1349,970660447901263577446470516742),(1350,544987785875390520),(1351,127008022913177),(1352,1144050659156230239),(1353,14499523693536048365572),(1354,1540300897388240918),(1355,12212095882857438904326),(1356,74961961069241892819468457),(1357,1697298635157733154850),(1359,1157562009069781155),(1361,855785096552505507),(1362,14698496159),(1363,74961924180252394809081976),(1364,202317723713581),(1365,1540282755446382662),(1366,113261912899742),(1367,1582191376212774491127563522457604),(1368,1612349146650714147),(1369,122060220588185),(1370,1441185968840581145),(1371,1720444884228071486),(1372,188022327492615),(1373,103366442459305),(1374,202317723713553),(1375,140754468872379),(1376,572019282264440900),(1378,14698406047),(1379,1148544913472209071),(1380,1927017100693637863179502787624964),(1381,188180185631299740482142339076),(1382,1342104577746755623),(1383,136901949841574),(1384,13691756731),(1385,968378385771577491),(1386,8486331036854419472534),(1387,138554371817629),(1388,1630365194897940554),(1389,1724175665335251888982071854546948),(1390,14094366441083222614110),(1391,136903694680233),(1392,210474893512765293103008497668),(1393,139100973129898),(1394,106663500726397),(1395,1153058409375260841),(1396,122060220342422),(1397,68727597793340),(1398,208915598770235),(1399,100616321048724),(1400,1612358492499599401),(1401,175926021652509),(1402,1153061707037786271),(1403,12175256455500821782597),(1404,563016481055932472),(1405,117572721930475793989894150),(1406,1630372891680661546),(1407,544969643799281696),(1408,1148547110146531482),(1409,1612349146651156559),(1410,9482775010346799063275),(1411,8781695141206178521257),(1412,106397868842559740739944480),(1413,139100771614868),(1415,8892402627796626964589),(1416,1441255788768591897),(1418,1441184869865873447),(1419,4685968447312394436646),(1420,819742003801809045),(1421,131406539481295),(1422,1148548761762881719),(1423,1148550411768807614),(1424,131954214576300),(1425,210015244001311),(1426,1148547112294277310),(1427,1540278907021344790),(1428,76473229060259465408258235),(1429,188022595969046),(1430,1148557009375445182),(1432,279798931434322232469683748868),(1433,9187518994583777738888),(1434,1540300897656692758),(1435,1720444883825385534),(1436,1896085267950510102),(1437,1153061705091506343),(1438,1148536114761744543),(1439,1671365),(1440,8191322751510791831698),(1441,9187518994583777738920),(1442,130304477339796),(1443,77380661222659848177696918),(1444,130304745775252),(1445,136354945187960),(1446,9335137999664885350570),(1447,8781695141206715383966),(1448,1148545463832141990),(1449,132506654990502),(1450,207266465562683),(1451,963862687354896441),(1452,139104396058811),(1453,140204713058491),(1454,145655974592827369775372087065332959723524),(1455,139101912670395),(1456,65893504672012992762839186),(1457,1153061707843092655),(1458,139104396091581),(1459,17181942001),(1460,1441214007326613529),(1461,1053959968133062742),(1462,1053925883809447993),(1463,100065759666233),(1464,1058467972921122988),(1465,77380661380285835404099735),(1466,71939794188730202393526444),(1467,1148519072331587750),(1468,1148544910922014895),(1469,1071983719336976550),(1470,6198849191775569092754),(1471,6789158512933156855954),(1472,15503384722),(1473,104465886994601),(1474,9408974521053518479550),(1475,2292112849937298661624139822972932),(1476,1252047977422446613),(1477,8523364145386782736542),(1478,127006345191593),(1479,999917328065290387),(1480,1144027566728003710),(1481,127008022913175),(1482,12064512921968861904900),(1483,1040449724174753967),(1484,9408807860375689478291),(1485,1148544912465404070),(1486,1148531167764930743),(1487,855784546259771542),(1488,1148557009375183023),(1489,69823399110542519071654035),(1490,1148540514955804839),(1491,17114833137),(1492,9408879929516747178130),(1493,1044949476383965320),(1494,122060489056415),(1495,1612347497383321638),(1496,1612347497383321641),(1497,102815747006615),(1498,13135162773048992120900),(1499,76775645036653097337471014),(1500,1035930177400258623),(1501,1724940783850954777),(1502,16912957498),(1503,1144046261109653599),(1504,16644022392),(1505,17046683773),(1506,572023680713711703),(1507,1035945570563047519),(1508,1144052858179518559),(1509,136901815509156),(1510,117660227100730),(1511,131955757547603),(1512,13135216819544397938756),(1513,138552223965370),(1514,14094366414690983927902),(1515,103365435662484),(1516,102265185853589),(1517,8855274894738653503546),(1518,139651869827258),(1519,1148531167496429731),(1520,100616656683156),(1521,206720401080441),(1522,138554573144173),(1524,139654889193557),(1525,17047715966),(1526,986394981894971547),(1527,74962256307206961366515768),(1528,16913465464),(1529,138555109081173),(1530,846777346266726546),(1531,25234997496),(1532,13135225826743652696132),(1533,106663500800151),(1534,9298212981914779746415),(1535,72543150109230114912059504),(1536,999919526283018391),(1537,67405695090315592111341726),(1538,932350138709885086),(1539,986391134409572499),(1540,1616862092395864126),(1541,138552827412563),(1542,113262516879511),(1543,1148538315999994054),(1544,77077249234685017944711326),(1545,1080992568865448047),(1546,15704498282),(1547,1053944575909773375),(1548,1135009369202589759),(1549,1491069),(1550,1040435979809579158),(1553,120410080755861),(1554,13577366650333441122352),(1555,14094366432287129591914),(1556,7010600518156775817371),(1557,9372026984762365960366),(1558,16913350762),(1559,118477608298061224646672390),(1560,1720444884228038715),(1561,1121499672315396242),(1562,138553900974165),(1563,138554572144725),(1564,16913186902),(1565,16913317990),(1566,111230473320231948390350956),(1567,136901479956628),(1568,9187397385846684614802),(1569,139650191056955),(1570,999919527357014175),(1571,67103463590368790980288686),(1574,8633923006041897058458),(1575,986399931912011934),(1576,8080529691030603538596),(1577,999919526887252140),(1578,4827755765672994872631162500858019),(1579,927846539149631651),(1580,1914091971220922406),(1581,14094393464882962882622),(1582,38387564223372725196677199),(1583,873798943896707223),(1584,3137899),(1585,1720477320760639572),(1586,92369178271801),(1587,108207716346633456886612006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2454559,get4 s2454559 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2454559 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257a537c5d91409 0xafc4448a7d8912 0x1840028a6f0916 0x257a15fc01b094a) (w 0xa9c0f08c0706fa 0x13fc1d88b0105d2 0xafc02e805b0206 0x7860028a6f0a76)) (q (w 0x9f4153c43d1045 0x12244af80af0e6a 0xafe245800514de 0x2b5406184890e0d) (w 0x122c15f881504fa 0x96c057895e857f 0x122c0bb82870912 0x308c5eb44a594de))) (q (q (w 0x129403082cd06ee 0x7840028a6f057e 0xafe2388a0283c3 0x28643d1857d1439) (w 0x12960028b1f0ba2 0xbac2bec2a71029 0x129415f895f0022 0x29bc00d84891122)) (q (w 0x124002853b0916 0x20520f0c1e10982 0x2dc488881714fe 0x108c05187090892) (w 0x2bbc4af811f0b22 0x14059840904ba 0x129a204c05b02f2 0x257c00880b105d6)))) (q (q (q (w 0x102402484a5057e 0x122c44884c1000a 0x6c0028a6f0a76 0xa3a00dc1e10912) (w 0x1f3c015825d0166 0xb0408183b11262 0xae28185050ec6 0x208c1fb8aed1799)) (q (w 0x31406184491872 0x4040518423016e 0x1c24474891112be 0x173a080c0b30e16) (w 0x122408041e188d6 0xd6c44883468203 0x12420a84890656 0x4060f085910202))) (q (q (w 0x40215fcaed1779 0x15ec271802b0916 0x6c2bc85030ec6 0x13040028a6f0a76) (w 0x42c4f485888037 0x40629d85ce8057 0x3052160c48b00e9 0x12521d8cbbd0ef6)) (q (w 0x52c0b580dd07da 0x98c13a87f904be 0x1304411880f0196 0x2dc0508bd90d7e) (w 0x108c58f834f0276 0x244c4228713121e 0x164438588e90762 0x102600d80050bb2))))) (q (q (q (q (w 0x115c0a386a71611 0x7ec5798a850bda 0x130440782751762 0xf644638b1f059e) (w 0x21144cf84091872 0x1f74434883510e2 0x17fc1d8876d0f52 0x23a445089110d96)) (q (w 0x1c2438987151226 0x15842c8870b0e22 0x102600d80050bb2 0x203c2f781fb0c19) (w 0x1304126824f0666 0x2a1c21f860107ea 0x20d4438884507b2 0x29343b687a910d2))) (q (q (w 0x244436583b11872 0x1c24389891311d2 0x11ac2c8870b0e22 0x142ec84090892) (w 0x4fc1a744098036 0xbb44d444a588d6 0x152425289a8894f 0x11ac0f08b1f148a)) (q (w 0x129617585d083c3 0x49c4d485038a92 0x2ec40fd8a45150a 0x13044638823101e) (w 0x21140f08c3907b2 0x1f74434883510e2 0x24441d8876d0f52 0x1c4438488e91142)))) (q (q (q (w 0x102400285910e16 0x2d944e741e18036 0x140f08409931e 0x15cc58e8c1a83c3) (w 0x2c742ec8823000a 0x14160f080050ae6 0x1a6c26683af09a1 0x7dc15489710396)) (q (w 0x9c1c782b10236 0x1dfc4ca84eb0b0e 0x17b461786da875f 0x9d45d888c71496) (w 0x203c21f83d914fe 0x21a44228853150e 0x30b41d7876d0f52 0x1b2c2ff8a4d0982))) (q (q (w 0x23a437088a11222 0x1c2438987151226 0x172c2c8870b0e22 0x1764282844908d6) (w 0xa4400d8005082e 0xb9458f450583c2 0xb945b98b468ae7 0x6c5ad8c2c8af3)) (q (w 0x306a00dc00503c2 0x142b988230ae6 0x15ce00281e116b6 0x30441068c0715c9) (w 0x11bc20b83af05ce 0x1124526882308e2 0x15cc23784710af2 0x23a437086cb0036)))))) (q (q (q (q (q (w 0x164438587131226 0x140f0850516b2 0x78612683308037 0x17ea282c2eb0bf5) (w 0x15ce17682eb148a 0x2fc22bcc5490ba1 0x1764080401b8036 0x14204801a8203)) (q (w 0x10261b984208037 0x244c47486e1075d 0x15ee1738ba0875f 0x20f2166c11f0599) (w 0x227403946a7887a 0x1dee00d85e48ec7 0x2b923bfc5590ba9 0xec23d1c0110026))) (q (q (w 0xbb43d147cf91d2 0x1f3c2a68c1b173a 0x173c11885910e16 0x1e8e3bd80050ba6) (w 0x1f3e3bd85cf0009 0x129e2e98231094d 0x143e78b1b1046 0x15623bdc7a30ef6)) (q (w 0xe023d1c07b00f2 0x9f406b47cf97a6 0x21b452c880892bf 0xddc26b81e6939f) (w 0xc8c0f049e98842 0x27a64f4877a83c3 0xd3a1c8c38f0721 0x279250ec489007a)))) (q (q (q (w 0x33e1a78a1d019e 0x18250ec3770841 0x2a761038a87823e 0x1752550c51915b1) (w 0xbac2ea4ac385da 0x2c3603d8c049613 0x1afc0868a0f0b6d 0x20f2589cac30d06)) (q (w 0x14644274b1f9542 0x2a8440d4b2f9096 0x1c2c370881d103e 0x2c4c550c3650b22) (w 0x1dec00284230842 0x20c23bdc01b13d2 0x2e0c2ac4b5980da 0x131421083bf1362))) (q (q (w 0xefe00d89e90ef6 0x27a41df8aa10841 0x52c3f943bf8036 0x20c42f487fe8ef7) (w 0x29ee53d885093d3 0x208456185050ba9 0x1444883bf000a 0x192632481728a0b)) (q (w 0x1e1c1c583a30d39 0x1b940e988ff0ad2 0x1c0411e86d30dee 0x1ca439087230b9a) (w 0x146443d8aed056e 0xe2e43784e510ce 0x15ac2e6c6df0de1 0x108c58988208d3b))))) (q (q (q (q (w 0x13140cf85050716 0xefc419841710ea 0x108a1c5c0050036 0x122c282c05917da) (w 0x153c2a685fb0e03 0x161df838b000a 0x124c0b58be11041 0xd943c386e30da6)) (q (w 0x219c211842117b2 0x21bc272838b0f46 0x6c0028875098a 0x2c6c4d84005877e) (w 0xefe45385fa8717 0x211a371c01115c9 0x2132394c83f0a56 0x1f5a550c8550a56))) (q (q (w 0x122439c4b1391f6 0x9fc2458c3f15aa 0x251e22a894696b7 0x265a5b2c4bd0009) (w 0x2d6c002499782d6 0x1ff421f800e96e7 0xf64330824f0f72 0x124419189b312ae)) (q (w 0x24fc02288170da6 0x13d457687210da6 0x2d945b98815103e 0x11600284c3177a) (w 0x14425b9c43d1081 0x2e8641f88010a32 0x1145f28b73087a 0x2ef400284c316ca)))) (q (q (q (w 0x145ad8822808b 0xa6c08a4b73808a 0x133419181a3001e 0x267c249849f049e) (w 0x198437085ff17a2 0x1bcc37d86d31366 0x1db411f85e90dea 0x14645f287dd0f52)) (q (w 0x203c5b9887710e2 0x211442983d90986 0x2d940028045106a 0x68e5ed8836808b) (w 0x92a288c5111001 0x137c17882330406 0x33c0cd873909ba 0xd3c5ad848b0842))) (q (q (w 0x1034201833b067a 0xbe45f540cf800a 0x1cd20cdcb650afe 0x1f3c54f42038e72) (w 0xe542ce82030916 0x100c210833d0676 0x130c002840d069e 0x1140cd8233800a)) (q (w 0xbc613f8b128337 0x244c249816b1046 0x100c196849d0db2 0x14067840d17ca) (w 0x114119887f0a42 0x130c0cd8b6510ee 0x302444d4045800a 0x22f4479817b059e))))))) (q (q (q (q (q (q (w 0x8ce0098bfe8337 0x21ca3e7c03f1179 0x26c254fcc130a32 0x26c62e985cf161a) (w 0x2c4e43b852110fd 0x30ea288ca1b0a21 0x2bbc3eb4045808a 0x17745b34a1b84fe)) (q (w 0x2d9e5ad881e95df 0x198454a80991349 0x1cb40be83330d6e 0x11541ec8b170dba) (w 0x1e1429082d513ae 0x209440a87490f72 0x269640b84f909ee 0x205c29084550dad))) (q (q (w 0x204c3fe89a5104a 0x33c5b38b5b134b 0x33e002804515de 0x2d9e05b8a95109d) (w 0x22f45b3840d0805 0x319c4d5817b065a 0x275c39686b71366 0x21e4420886d1826)) (q (w 0x1140678aef1062 0x1c9c2494b67800a 0x1c9e43984e50bd2 0x280217fc4e505fd) (w 0x1ffc4178455047e 0x2132500c829106e 0x17a25b9c83f152a 0x2a544014bdb89ca)))) (q (q (q (w 0x2dc5b98bdb1002 0x1bdc24f817b117a 0x1cb439786b71366 0xc8c0074be793ae) (w 0x1ac41c1824f087e 0x29400586d30cc2 0x17a450d82570dea 0x21cc39384e502d6)) (q (w 0x1f844088a3b108e 0x28045f387710f5a 0x1ac65778a9f04fe 0x10840b1831f0405) (w 0x1413f82f1069e 0xbc43588b6685e3 0x1ac60678005008a 0x3002393c20904ad))) (q (q (w 0xeec500c38100ba 0x103421084030636 0x1ac440f89a5069e 0x140228aef019e) (w 0xd3e30381e6819f 0x33a303ca1d0015 0x1b5a358c0050986 0x2f1c4318c1309ca)) (q (w 0x20b440382f116b6 0x140228aef10ca 0x1426186b110d6 0xbc4067881a85e3) (w 0x2b52067c0050986 0x28141c542f181a2 0x175c2e989ef15de 0x160678045000a))))) (q (q (q (q (w 0x200441c89470fd5 0x2d2022c845108e 0xb32067c09f023a 0x96c12c8c3f02ee) (w 0x90208ec423019e 0x120418283cf00d2 0x1143f5819f0296 0x1cc436582d50826)) (q (w 0x11543cb87330bfe 0x184433288471872 0x1d443e080530d52 0x1a620685a8808b) (w 0x96412d8bd31539 0x13f40224241819e 0x115422184410c6e 0x1164138839056e))) (q (q (w 0x208a166c27f1835 0x2494202438b84fe 0x104c2d44637881a 0x251e176870e8d63) (w 0x20524d2c7750fcd 0x1ac250dc43d023a 0x286e1668a1b000a 0x16a4209811d1045)) (q (w 0x286c1c58a1b000a 0xe2e13f85a4823b 0x175250dc675108d 0xf944bc4a1d961a) (w 0x3fe31d80fe92f3 0x26c254ecaef0239 0x169454e8a0504fe 0x26c608e80050bae)))) (q (q (q (w 0x144a5b3c1770389 0x281c4454be7872e 0x20742f580db09ca 0x1984126824f0fce) (w 0x1adc1ec83350666 0x24f401c86d3127e 0x206c37b8abd1366 0x1cbc40f8815102e)) (q (w 0x209460989d70e5a 0x26c64098a9d1362 0xc7c246816304b5 0x9fc2118421019e) (w 0xc7c24649b19362 0x9fc61f825b02ea 0x108c21080cf0c6e 0xa2c35846379362))) (q (q (w 0xd3a31bc0050c6e 0x10841c9896909ae 0x47608e8637153a 0x281c30681f90609) (w 0x9344b685ef0472 0x52c06d80b90cc2 0xfd40d683330fce 0x2a5421d843f149a)) (q (w 0x1adc1ec8ab908aa 0x1cc4365872d0e5e 0x14844eb87330bfe 0x36e6218815102e) (w 0x6b62ec85731659 0x1a9226bc4551441 0x14dc2e2457388aa 0x60424f463785ae)))))) (q (q (q (q (q (w 0xbac12341818a4a 0xc22352c7c70312 0x2bfa358c085010e 0x18624d8c2d3028e) (w 0x22620b7ca8502de 0x17b44b8888b0302 0x2a761c28af68303 0x2a7a189c3850625)) (q (w 0x9f41f943858936 0x1e9e0ca87a687e7 0x15d254fc46b0841 0x9457045758026) (w 0x24ce19a893295c3 0x182545c0871515 0x126400744db89b6 0x294e2988a52801f))) (q (q (w 0x1b6a0a2ca4d0289 0x15841c246db83ea 0x2bde1758b96870b 0xfa2178c01705e1) (w 0x16e439f43e984ea 0x2bfe1cd83d68e7f 0x282625e84131411 0x20fa573c4c315cd)) (q (w 0x4c3834bed8a32 0x50409b828c9803 0x11c2618a2708f2 0x176c2bc428d8826) (w 0x4400a8c008af3 0x68e0d188349803 0x301656c899f06d9 0x15e4604c2eb1029)))) (q (q (q (w 0xa2426189e29823 0x2e8428c8c25093e 0x104c48249e3907e 0xbac5c18b5a9743) (w 0x23fc0b589e3102a 0x1c8c36989b30dee 0x300427a85ad0e42 0xadc08e847108de)) (q (w 0x11bc6008c111082 0x2b3a27ac11d08e2 0x175c40a82eb1676 0x11c460084f5108a) (w 0x16a227ac11d08de 0x211c02282cd097a 0x211c33a8561108a 0x20540bd8ace808b))) (q (q (w 0x211c16a84490d86 0x2bbc0f18a0b1082 0x11608e84f5008a 0x17fc2bc82cf1349) (w 0x208c1d88725155a 0x1c942ff89a4859b 0x1604271882315da 0x174416782ef044a)) (q (w 0x169413882cd0a76 0xb362ed8a09097a 0x22f227ac2eb0af1 0x13d429dc9e51126) (w 0x474238846f059a 0x6d458742cd95de 0x57c474819915da 0x104c1fb806f0d6a))))) (q (q (q (q (w 0xf6405b84bd0b52 0x23cc567827f07f2 0x30643ef88aa836b 0xf140da885310fe) (w 0x2dc0a089e50772 0x282c22482a711e6 0x4741668aef03c6 0x226c5ad8870836b)) (q (w 0x2dc1fb86b91142 0x2e0c56788f302f6 0x26a443b83d905d6 0x1124153843d10a6) (w 0x474238846f036a 0x93c21f801e859b 0x1b4c330899f0926 0x1b742f483330dea))) (q (q (w 0x104e272851907b2 0x1ee43c2881d0ffa 0x205c50287bb103e 0x16062eb8ae689eb) (w 0x16d434181250169 0x160450281af187e 0xb3422485d709ea 0x2092092c1b5023a)) (q (w 0x207c14680db81b6 0x47402281b5024a 0x209417f881c859b 0x1cd4057875a89eb) (w 0x36c145848b0912 0x310c40f87fd09ea 0x47402281b5024a 0x2ce439640db859a)))) (q (q (q (w 0x109a166c0b7036b 0x27941de828d00fe 0x282c479814103c6 0x13d6092811d03c6) (w 0x13d456781670331 0x47409281e31416 0x2ef2022c04501b6 0x175c5de40db95de)) (q (w 0xbac567822f0ba2 0x47423784710d8a 0x1ae44508934824b 0x23cc0bd80b7152a) (w 0x78c41b8a0b159e 0x204c06d8831024a 0x4740228829104e 0x17442eb8c34808b))) (q (q (w 0x206c1758acf045e 0x47423784710dce 0x23cc40d40db907a 0x1cb435b8a95016e) (w 0x78c4358a0b0f2e 0x20f4425882d01b6 0x11608e8449008a 0x2f0206dc5d71409)) (q (w 0x24b444d4125808a 0x197c33388a114fe 0x2b6227ac3d90b1a 0x25c41b6823d0d3a) (w 0x17bc34f843f0876 0x13d4127824d1132 0x203419a833304f6 0x146420984e50dba)))))))) (q (q (q (q (q (q (q (w 0x21d441083d910de 0x21443b487d90f4a 0x181c12c44f59086 0x141417687c68b03) (w 0x14145ec84228a0b 0x122c0bc45058b02 0x181c2db82570a12 0x142641085058a0a)) (q (w 0xf0c35e89f30f7d 0x268c196834707ea 0x124406823f00b2 0x9f413d87f7082a) (w 0x13d41ec80050a12 0x2e9c42888751042 0x20cc421812510f6 0xf0e20b804510ce))) (q (q (w 0x9a455184890405 0x6dc4d145099706 0x9f420a80490912 0x6de5c184c50a12) (w 0xf0c2e5846f13fa 0x105c41084f5140a 0x49443d8ba710ce 0x5ba1e1c0451066)) (q (w 0x93c45b8323042e 0x1b8424884931136 0x1bcc36989b314f6 0x1da423d85690dea) (w 0x115c22987a50fb2 0x1394433851910a2 0x5be43a884310de 0x112441088330a0a)))) (q (q (q (w 0x108210bc045174e 0x268c1a384f58776 0x1240b78059000a 0x85c13e827b082a) (w 0x2e9c1e184491042 0x114419812510f6 0x714111819c824b 0x51c4b6416f8392)) (q (w 0xa840f581cd060a 0x25c431f82b3012e 0x93c12688990bde 0x1f643b4843b0cda) (w 0x19a442183d90f4a 0x1ccc2ff84170666 0x1adc1fa8a95087e 0xb543cb872b0e5a))) (q (q (w 0x2a44433884307b2 0x20cc092885110fa 0x10f46004045808a 0x2afa092c9a9012f) (w 0x2aa44b8419d8bba 0x10ec31b83890c2a 0x1b7419a86f50e5a 0xccc19341cd87b2)) (q (w 0x298210bc49d079a 0x1224160422385ce 0xb061be8c468543 0xe2603c84710ec6) (w 0x2c021e1c10901e2 0xf0a150c2a10216 0x224415089a905d2 0x142611c856a8a0b))))) (q (q (q (q (w 0x7363648a4d0399 0x30022c0c1470901 0x176c522822315ea 0xba42e9422393ce) (w 0x25d43f1458d88e2 0xccc24e46078506 0x16dc15880808c7f 0x138c364867d08fe)) (q (w 0x7fe0ff81e48103 0x224c4f289f11559 0x11fc49b85b68cbf 0x199e18083070562) (w 0x1a8c33aca9d0995 0x1a7622984570bea 0xd7235ec23f0f25 0x40c62646c987aa))) (q (q (w 0x136a3b1cad100c2 0x20f226dc7cb0a0e 0xf407747bf9436 0x28dc01f807500e6) (w 0x3be16184db1112 0x1a540bc82070b11 0x1eec5ad82a6840f 0x122c07785e10f7e)) (q (w 0x163c02284db8912 0x4c10683c28b13 0xe2437147df8542 0x36c28288910fbe) (w 0x1142c482a10912 0x52c3fd40db8b1e 0xac45984288713 0x107c4c8402b8216)))) (q (q (q (w 0x29f4603802b0286 0x36c2c7804515de 0x11453e802b03c6 0xae06d8aef0b1e) (w 0x44282cae51351 0x22b42448a4508e2 0x122c01582a10bb6 0x163c02280db15de)) (q (w 0x16c34a8c408057 0x36e62682ad00be 0x33a2c4cc130b89 0x5dc6268c53051a) (w 0xb0c1448bcb04b2 0xac246858f008a 0x171646b8c5a851b 0x1f2a2c4c4550b11))) (q (q (w 0x30cc371c1790412 0x1a0c14680db0206 0xac2c780450586 0xa362f087ba81b7) (w 0x1fc34a82550559 0x2b5439a81af00de 0x1efc14682a704fe 0x163c02280db0bc2)) (q (w 0xb0c13f874680ff 0x36e03f858f008a 0x2b8c16789ad0b11 0x283c619816b02c2) (w 0xac00b87cb09c6 0x1fc2c780450586 0x21da03fc0db104a 0x1bdc21e80db987a)))))) (q (q (q (q (q (w 0x304c22a85bd0e5e 0x1efc1468be917ca 0x26e203fc02b00fe 0x223c3d542558586) (w 0x23cc1578bb30d06 0xa362c7804505ca 0xa340f281fd18a1 0x163c02282e51706)) (q (w 0x1fc12a82a6851b 0xa342c4c58f008a 0x2052146c02b00fe 0x146415e86d90c0e) (w 0x20f4420883f108a 0x163c022807f04aa 0x1f1a303c2890056 0x181c146858905ca))) (q (q (w 0x1fc2c780450512 0x1ae462c8c2c851b 0x15fc61a83d907ee 0x6641178b1d0892) (w 0x5ec146802b04aa 0x23cc05b827f0fc6 0x163c022807f05ca 0x1fc13f87e302ce)) (q (w 0x16262c4858f008a 0x205437982e5075d 0x211440085190bd2 0x20f43e08841107e) (w 0x9545f2828d0b12 0x163c022841700fe 0x5744c0407f8056 0x18344b8861b0d36)))) (q (q (q (w 0xfd421f80990666 0x1cac35b86e1152a 0x230c27784ed0e5a 0x21c45fe89330b7a) (w 0x1db443f8bc90fba 0x942146c43d07b2 0x133404c833302ba 0x1adc3708a9507ea)) (q (w 0x230c26b872d0e56 0x2f243d4887117fa 0x10f41ec876d10fe 0xc4c4604251851a) (w 0x105c128428d86da 0x163c02282911876 0x94603f8aef0056 0x29142c6843d1351))) (q (q (w 0x11412889e70bb6 0x94603f8aef0b1e 0x135c13f82bd0e55 0x21141118847102a) (w 0x2bbc128883d107e 0x163c022802b00fe 0x122c24480ee8057 0xac2c780451872)) (q (w 0xb3c0e58ae280ff 0x1b3c36f85c5116e 0x9fc12b816b0926 0x213c40b84e50586) (w 0x21542c7804515de 0x212c03f884d1542 0x1fe0158c390056 0xac03f82551871))))) (q (q (q (q (w 0x2882015c58f008a 0xb3c58b407f86c6 0xf401f826a81df 0x88e45f826a807f) (w 0x9465af83771321 0x1ff21b1c0cb12b9 0x162640e881f0d7a 0x207a2e2cbd51035)) (q (w 0xaa303c81d09ca 0xb0c3a3461b8386 0x21945ed88068d7b 0x1af437182568e8f) (w 0x186e30d828b0586 0x300a0a7c2e1029d 0xb1435ec46908da 0x186c26d8283029e))) (q (q (w 0x81412542c58056 0xcf462b8c550552 0xc743b9816702d2 0x89c57141698806) (w 0x268a102c2e104ce 0x9ba125c35f0632 0x2cfa371c76702ce 0x16c457f835b073a)) (q (w 0x124102824b0b3a 0x100401586bd08d2 0x5a435e82e10dc6 0x136c2aa802b058a) (w 0x249421141698c36 0x218a162c405040b 0x1bdc24e85558e8e 0x1714396872f1366)))) (q (q (q (w 0xcb448288251826 0x112423680d5080e 0xac30d8169058a 0xac341840d09b6) (w 0xb1637f816989b6 0x5a416282a70f7d 0x2b7a0b4c02b081a 0xac20682c58506)) (q (w 0xfce20683f289b7 0xbc461f816316f9 0x136c1f9827f0fae 0x122401e42f18056) (w 0xfce1968407018a 0x12542718321069d 0x6ec015434f8926 0x122c1f9893c8377))) (q (q (w 0x2074272858887e7 0x1cb44d9881b07e6 0x474224881f0ede 0x10440dd82f102d2) (w 0xfce17888250056 0x2ee44038b690fe1 0xd7c1cc83d68823 0x1674502436186c2)) (q (w 0x2c6400b87350d06 0x1034203836101aa 0xbe44ec8823065a 0x207c208881305aa) (w 0x11243b787330bfe 0x5a408e846d08d2 0xbc41f980490056 0x5a617888250376))))))) (q (q (q (q (q (q (w 0x6ee2d684eb1859 0x2542178c8d70b89 0xac2068169097a 0x8a611482ac8733) (w 0x5a457783990af9 0x90c0c581c682d3 0xa1411181b08487 0x103456f42238196)) (q (w 0x10401e840a8733 0x1e743e8860a807b 0x1ca441e43d78ec2 0xba41e187a287e7) (w 0x2a0a1e1c07b113e 0xb143f180490b3a 0x30b2111c40d0446 0x127436c88231462))) (q (q (w 0x17a451886f2858b 0x2194403886910c6 0x88c06a81c3058a 0x145c4c289c717ca) (w 0xb9c1508a19113a 0x176c4e983c313ca 0xcb419e83950bae 0x4742068c0f080a)) (q (w 0xae015816908d6 0x47603c807b0581 0x42444e80f100e5 0x1fd20e1c11d02d3) (w 0x205a111c7f105f2 0x68c41642c18f86 0x72639e81c88347 0x53a111c2230ff1)))) (q (q (q (w 0xd440e342c58506 0x146c41f41c78b52 0x10401d8b32872b 0x121424389c713a6) (w 0x10821e1c02b113a 0x101603e807b189e 0x104600a80130079 0xd5225ec33f1685)) (q (w 0x22740158355890a 0x16fa26dc3c3033a 0x156a2c4c4cb18c2 0x146c2c4455b8462) (w 0xe561ca88408b13 0xfd20ffc1ff055d 0x7fa157c8170582 0x253403a42c180f2))) (q (q (w 0x25322cecc2b0456 0x12bc03a85c5844e 0x12ba2cec59d169e 0x156e2ce88bf0ab6) (w 0x156c03e8c0700ed 0x120c243848509b6 0x94c2d4455b8056 0xff4114859d8146)) (q (w 0x2d3c23c810b0802 0x156c25483c10082 0xac243848509b6 0x182e17b81fe8ab7) (w 0x156e01584b70ab5 0x101c2d480e90091 0x3a61a0840d0496 0xff620083fd0b39))))) (q (q (q (q (w 0xff425788bf0b89 0x1f42a281e30452 0x136c1aa810b0c16 0xac2588483090e) (w 0x1d6a0cec55b033a 0x1f3a1aac1e3180e 0xff624384851702 0xff400882e11745)) (q (w 0x121426d835508d2 0x6760ce802b090e 0x67408481430581 0xac26d84870906) (w 0xd56243802a833b 0x5321fec2e7158d 0x121403a41218242 0x53412a8124829b))) (q (q (w 0x6741e1846f0056 0x71e14481c684ab 0x1b9426883651321 0x30b441189950e46) (w 0xa2c38f44db97ca 0x175c0e584da8ab7 0xa845b182b1129a 0x42c008822905ce)) (q (w 0x11bc015848704aa 0x2de21e1c19d0786 0x11bc32f84db84fe 0xf0c2438255113a) (w 0x2d3a12ac19d0056 0x176c4f38a450a82 0x67401582550962 0x42417482c084ab)))) (q (q (q (w 0x11c41748a25090e 0x956015819d04aa 0x24aa1e1cb7f0e69 0x22fc4cd459d88de) (w 0x722d4cb0d05de 0xea2e2c011002a 0x5201dc011002a 0x177a305c46f08e2)) (q (w 0x177e2108c4f090e 0x1da30dc2eb1839 0x176c52846bd890a 0x1b962a88a1c8dc7) (w 0x108237fca030ba9 0x13ac43d47299402 0x2eb432f474790de 0x13943a785908eb7))) (q (q (w 0x174c2a085e48e9f 0x1b945c785de8ecf 0x177e235807d068a 0x4c0ee820d0551) (w 0x16441d7870a83bb 0x41e08384288edf 0x1dce242848700e9 0x13143d5c04906b9)) (q (w 0x79c0058b488f77 0x1f1e13788208f87 0x75a3e7cbad0bf5 0x1cc08641d785ce) (w 0x2e7a1bac05d06ea 0x153c4fc47df85d6 0xa0402382428fc7 0xbac0c8826e913f)))))) (q (q (q (q (q (w 0x22ce52683ae915b 0x1752460c4b30035 0x63c5a848ff85d2 0x24b6191801e924b) (w 0x208a49bc4bb160d 0x1f1a49ec5e5168e 0x29fc44d80b702f6 0x1dca3e3c6b50db2)) (q (w 0x17442f288f90216 0x20524aec55305ce 0x133a4cac0b7183a 0xce40e9851d0756) (w 0x1b841fb83fb12f2 0x1a4438489110e16 0x266c60489949337 0xe3c50b83270d12))) (q (q (w 0x244c24d84e51312 0x164438489110e16 0x20e4413878d0ea2 0x1eba4cac44908d6) (w 0x7c4f68171017a 0x267c19189370ffe 0x83c5ac84e51312 0x7c30d87fc9337)) (q (w 0x267c3368323049e 0x1c2c489806d1312 0x10fc4cd89370b22 0x1c4437b89130aa6) (w 0x2ae438588dd11ea 0x2dc555832d07b2 0x1644384891114fe 0x1c4c3658a4d1337)))) (q (q (q (w 0x25744ca85910892 0x1dcc049801e9347 0x205c1758b8d1006 0x2ed4036899f0646) (w 0x1e442c8870b1226 0x29344ca89a3087e 0x11242c887130d96 0x207a4aec95d08d6)) (q (w 0x213c53f80b70c36 0x2444224895d1082 0x257623585910e12 0x29fc05b861b1039) (w 0x24444ae883f109a 0x11ac22485910e12 0x124421f892c92bb 0x244c496c99f0926))) (q (q (w 0x203404983f70d6a 0x186c5c18773016e 0x1e94224882105d6 0x210c42883d90fb2) (w 0x11ac437887509ca 0x8f4324461b92ba 0x17a42b587b30d1e 0x262428c889b042e)) (q (w 0x210441e84e500da 0x1bdc3858913107e 0x85e2c887111142 0x3b40758aff06b5) (w 0x95c2db8103016a 0xb0c47c8b0b0d06 0x24f2075c2e708de 0xb9c1d780eb016e))))) (q (q (q (q (w 0x186c238846f082e 0x1a8c146878681db 0x93c12680091036 0x2ae437088130cda) (w 0x1054024835e851b 0x9a43ef827d098a 0xc8c076828d05d6 0x1b44c4816b0642)) (q (w 0x244c20b899f09ca 0xf6438986cb149a 0xcb438588dd11ea 0x85c53f80b71556) (w 0x164438489110892 0x3aa076c61b08d6 0x270419480eb82d6 0x42c2718763003a))) (q (q (w 0x23e43e581dd03ae 0x11c423782e70586 0x9f405d87f483af 0x934175826912da) (w 0x20c4336881f049e 0x219421e887703ae 0x1c4c3658a4d01da 0x237447a83d9041e)) (q (w 0x2dc555832d0e16 0x2444224821714fe 0x3b630d85910e12 0x131420a804906c1) (w 0xbac1348b8304fa 0xcb405b80ed103a 0x11bc10b8aab14fe 0x11ac2c887091222)))) (q (q (q (w 0x2e52076c4490c36 0xf2c2b58337047a 0x1d3c1e684e50646 0x2cbc5da843f139a) (w 0x1d5441c884d109e 0x1b2c52680ed1096 0x1c4c48986f71142 0x11242c8870b0e22)) (q (w 0x2582076c46b0c36 0x10ec506878303ee 0x52c05d823f0356 0x226c3f88807087e) (w 0x1f7c138827d02f6 0x83c175826904de 0x1b2c38888a111e2 0x2dc38a85ff0e26))) (q (q (w 0x1644384891107ee 0xc8407541d787b2 0x10f4248849310f6 0xb9c3e3891309ca) (w 0x146436e832d008a 0x210c1ec887510de 0x1124433846b10a2 0x2052075c61b01da)) (q (w 0x3b6075802b09b6 0x1c8c4098aed1045 0x5ac5f284930c2e 0x24dc1a881c50bae) (w 0x241414489c9031a 0x136c25b855304aa 0x19c20c6c0eb0056 0x1b4c49641c583ee))))))))) (q (q (q (q (q (q (q (q (w 0x2da43b9867d0126 0xa9a0eec4e5059e 0x1f9c0ee8b630bae 0x6343dc87850ffa) (w 0xac07684db0ab6 0x136c40e40ed81d6 0x3b6075802b01da 0xac07684db103d)) (q (w 0x2be442240eb81d6 0xec2076c843107e 0xe5c4c8418d91d6 0x88456883d50b06) (w 0xb9c085894d0556 0x2de440a41dd8a92 0x211415b80ed04e2 0xec441140ed904e))) (q (q (w 0x25ac1d8422191d2 0x30e21a8c8230653 0xd6e38489111556 0x2324138832d0b2a) (w 0x2fcc1a8819516f2 0x121c0a681dd01da 0x3ac2248ba71182 0x1dbc42240ed88d6)) (q (w 0x22620a6c7c1107e 0x5143fc41dd8666 0x9c413e817b0476 0x1f7c134826f101e) (w 0x10fc19a899f1046 0x2dc107887110d2 0xd7c4598c2c86bf 0x23d45558a7f1572)))) (q (q (q (w 0x237447889110d96 0x1c4438487131226 0xb9c0a683d90e16 0x158422484170b22) (w 0x536075857b01da 0x1f14426876f10a5 0xb9c2358417029a 0x15ec5f880eb0af6)) (q (w 0x2e9c075414d81d6 0x25e40e982a286bf 0xa8e31d858b07ca 0xfd4127824d03b9) (w 0x13c44b882a30cda 0x24442218aed09e6 0x1c2c38488e90cd2 0x227c3f541dd856e))) (q (q (w 0x9d413b88151002 0x209c42281dd0b2a 0x1f043c6883f107a 0x9f43fc41dd8ea2) (w 0xbac4b682690176 0x83c41a8823049a 0x19b421e8099016e 0x293446e88f507b2)) (q (w 0x24443658c3b14fe 0x1c2c384871306b6 0x105c1af81dd0b22 0x114075801b0892) (w 0x6e076846b029a 0x11ac00d8ba71871 0xd2c4b2401b81d6 0x8b41128921095e))))) (q (q (q (q (w 0xac2bc85db0962 0x6e07585490036 0xa425040eb8906 0xbac0db402987f6) (w 0x11ac075846f102a 0x244415740ed8036 0xa8402285910e12 0x536224846b0036)) (q (w 0x776049848900e9 0x29cc07a82b30611 0x222c4fa814b0876 0x8fc37687fc8547) (w 0x2ec18382b10fce 0xa8c0a382d31362 0x1ff40578a288547 0x9c413a8b6f0242))) (q (q (w 0x206c19a881f0546 0x23d453f80b7087e 0x2934409809308e2 0x83c00d82a1008a) (w 0x205c01c844908d6 0x17fc38588dd029a 0x244438986cb0e2a 0xa8402285910e12)) (q (w 0x92a090c46b0036 0x11bc0db414d8092 0x122403a812105d6 0x11ac07580ed0916) (w 0x3b600d8a6f0036 0x4862f289bb0af9 0x1c2445089110051 0xbac22485910e22)))) (q (q (q (w 0xb2014c46b1072 0x2e0c40082751362 0x122424587070126 0x23c445084430882) (w 0x1c4419a83331226 0xadc2c880290e16 0x20e441e8845104e 0xbac3a887c10f1a)) (q (w 0x6c15080450afa 0x29ac007402988d6 0x9d40bd843b0476 0x131c5c1880f04de) (w 0x77421f843d016e 0x22b452688f505d6 0xe41998a7f016e 0x237447889110d96))) (q (q (w 0x1c24389835b1226 0x30ec2b0870b0e22 0x3b4090857d0052 0x6c15080eb008a) (w 0x1142c8844908d6 0x11ac075801b0542 0xa623580ed1872 0x6c01484830055)) (q (w 0xa601a89f48037 0x3ae238846f1559 0x93421f8983112d 0xc9419185ff049e) (w 0x1b453c8715110e 0x9ac2c882cf04e2 0x19dc01889e504de 0x3004235870f0d42)))))) (q (q (q (q (q (w 0x120c37c865f0d8a 0x11bc00880131126 0x72076c60b08e2 0x4c0768121974e) (w 0x182c238846f0022 0x4428289fd01d6 0x11bc23880130c16 0x1b5432b40ed8036)) (q (w 0x27944498413036f 0x28142e5826e83bb 0x1c3c22481dd0df2 0xc44f2889308d6) (w 0x4c30580110d42 0x3004075865f0d8a 0x11c4373846f08e2 0x48400d80ed08de))) (q (q (w 0x11c4009860b0022 0x44282801b08de 0x11bc00d80130c16 0x6c07540ed88e2) (w 0x6c44989e5117a 0x6e076846f08e2 0x3ae00d8c09158d 0x1ee4241899b1039)) (q (w 0x277c1fe8821103e 0x3ac00d8ac705d6 0x17b4159830081db 0x2bcc090c1f501ea) (w 0x96c39d881c83bb 0x9c45b780af0906 0x1c542ff843b03ba 0x1d243dc888b0b22)))) (q (q (q (w 0x1dcc40f88130f0a 0x115c17582cf041e 0x5ac0d9423b88a6 0x3b411d88208543) (w 0xff407582eb13be 0x210a075c01b158e 0xe4c5d540ed842e 0xa8e58488148477)) (q (w 0x3ac00d80ed0a9e 0xabe2a488a481db 0x1752076c01b01da 0xd6e173834b8036) (w 0xb9c1ad822b15c5 0x75c28b869c86b7 0x2624272881b1612 0x244c10787cd10c6))) (q (q (w 0x244455c870b0dc2 0xd7e1ec85910e12 0x181c248899f0519 0x244448983d903ae) (w 0x1c2c46e88f50e12 0x1c4445089cd0666 0xfa40c141d78b22 0x1ac32884e50f66)) (q (w 0x226c55e81d708ae 0x1bdc489820f0a32 0xd7c4638ab90e16 0x1c2448884170036) (w 0x1142c887111142 0xf641f880eb06b6 0x257c137428d81da 0x2614175835f84ce))))) (q (q (q (q (w 0x20741cbcb090d06 0x1e403e801b051a 0x207a146c0eb07e2 0x1f400d828d072e) (w 0xa361f880eb00f2 0x77647a81dd1115 0xa1c023818702dd 0xd3c0b5801f0ffa)) (q (w 0x2f424087e70792 0x2a620b7c1470176 0x15c419087fd0792 0x17b427c84910e2e) (w 0x10ec0b7888b01ea 0x10fc1968333066a 0x244c00283f707ea 0x1c4c36587110dee))) (q (q (w 0x2ae438588dd11ea 0xf642c887091222 0x11400d854f1612 0x83c1f880eb01da) (w 0x1ff402385a882df 0x774138827516de 0x204c21d85d5059e 0x1e40b7845708a6)) (q (w 0x1c2c46e87150bfe 0x164438489111572 0x153c584881b07b2 0x6c0028045051a) (w 0xfc407580ed06b6 0x153c58487b9041e 0x2c2440f801b051a 0x3ae00d828d0a9e)))) (q (q (q (w 0x3b61af897f04dd 0x3ae00d82af01d5 0x120c5fb82210e15 0x6c56383fd05d6) (w 0xe8c4e1416f81d6 0x18fc220844303e6 0x1de43c3856b0ad2 0x23a437086f71142)) (q (w 0x139c28c870b0e22 0x1f043a888410b22 0x2e120c3c83f107a 0x3ac110c01b05ce) (w 0x7e40fb89c0851b 0x237447a811b12e2 0x17520fcc5910e16 0xb9c00d834f8a92))) (q (q (w 0x1f8c0c3428d851a 0x3ac422801b082e 0x1524151418782de 0x75a0c3c01b030e) (w 0x1f745e885190d3a 0x244c107887110ee 0x1c244888ab90dc2 0xf642c8870b17ca)) (q (w 0x146414b88b683af 0x1de461b8c2d177a 0x1b841ec866d03ae 0x164438588e91876) (w 0x153c58482a683af 0xa34075841703ae 0x5be0c3816f0036 0x5bc2a48b090af9))))))) (q (q (q (q (q (q (w 0x3ac5f8801b01d6 0xd3c1ad822081d7 0x205a0b7c01b05ce 0x3b20c3cac705d6) (w 0x226c0bd881705d6 0x212c2c887111142 0x6c426884f030e 0x2342076c0eb00f2)) (q (w 0x6c24287290682 0x61e076816f00fa 0x75e210836515b1 0x88638586e10a2e) (w 0x6c40d851903ad 0x16440c3870b0dc2 0x2c220ebc81f103a 0x88600d81d70442))) (q (q (w 0x23440658b830f75 0x145c175849d065a 0x2284431828d9612 0x61c2c887110442) (w 0x75c21083170726 0x88603e801b01da 0x1c44450828d10c9 0xe4c18b82210b22)) (q (w 0x3b40c381d70842 0x1d2076c07d0036 0x29a41ac418780b2 0x75e4b483930476) (w 0x3ac2a78b09102d 0x88600d82af01da 0x28642b1827903b1 0xabc076854f0442)))) (q (q (q (w 0x1d2110c01b02de 0x9e603e8729115a 0x3b42a48b0906a1 0x3b6110816f0036) (w 0x3b42a7822113f1 0x2c24411428d8036 0x25fc4b142a38a9e 0x138c2458583030e)) (q (w 0x8945de82a315da 0x30e450c8483000a 0x3b42a7828d01d6 0x23a400d816f0442) (w 0x2084076c5910e16 0xd745c1804882df 0xc5c18d88d10196 0x2b4c21082790726))) (q (q (w 0x153c2a98985000a 0x1f40b78b0905d6 0xabc075885100f2 0x2fc4076835b0036) (w 0x9c439a40eb81da 0x1f9c2ff8775038e 0x156c41183b10e4a 0x12bc2438813096e)) (q (w 0xb3c2118bd9096e 0x9544f7822505d6 0x6c563822d00f2 0x120c075802b0aa6) (w 0x23e2075c0eb0056 0x154432f40ed8212 0x3ac0c3c0ed02df 0x1da110c01b0baa))))) (q (q (q (q (w 0x255213cc405090e 0x121419f848703ae 0x3ac00d84bb169e 0x10ec0e2806c851b) (w 0x2bcc35086f914be 0x5432b88830cee 0xb3c148820d0022 0x121c35e41c585d2)) (q (w 0x2c2c12b828f015e 0x2074161806d02d6 0x1c542ff85ab038a 0xa3407588150b22) (w 0x6c4ef822105d2 0x95c057828e838b 0x2d2c24382071616 0xba414681c50586))) (q (q (w 0x71600d89df0442 0x81e174820d0b89 0x1b6c33882370601 0xa3e4c189c0841b) (w 0x267c579820d09de 0x1c2c38a89130bfe 0x81c44184630742 0x1d9443a886d1016)) (q (w 0xa340e287d50f42 0xba440a82910b56 0x6c4ef8221059e 0xba4075816f01d6) (w 0xb940c3416f8442 0x6c075816f163a 0x61e28e874e82df 0xe401a86d10f21)))) (q (q (q (w 0x1d3c598856a838b 0x244445420789ca 0x2bcc10385ed0a3e 0x244438886f707b2) (w 0x12644cf81f50e12 0x260c385891309ca 0x165438a85ff00da 0x1b9437f8aac8123)) (q (w 0x133a103c0eb0036 0x1a8c0b98a9d02aa 0x8e430c85f50c8a 0x15ac2f483cb03e2) (w 0x29e43a78abd038a 0x1c2c37084e500da 0x145c2ca87110dee 0x2ab40938417040e))) (q (q (w 0x81e075801b0dca 0x95c02384bb0391 0x2dbc441806d02d6 0x2074075820704e2) (w 0x5bc00d89df102a 0x81e2298aaa8393 0x277c40f81c91041 0x45419841c98036)) (q (w 0x5b419182cf041b 0xd7c21d823f03f6 0x1be4366806d14f2 0x23d455c86d50d42) (w 0x5400986c507b2 0x1c3c449801113ca 0x1c2c46e87111802 0x1c542ff87091222)))))) (q (q (q (q (q (w 0xce455542218b2a 0x260c02984570d32 0x10ec57980910646 0x20a44178bef16b2) (w 0x2444413874d0f12 0x1c542ff81f50e12 0x1cf40df40918b2a 0x252c13d806f01ca)) (q (w 0x396493818f17c2 0xc1c08a851f1479 0x200411f83e913da 0x1b40b5898301ca) (w 0x1d443c6883f09ca 0x1c542ff87110dee 0x63c5cd41bf8b2a 0x5d44bf80768473))) (q (q (w 0x277c49380e5080a 0x221c4c181e081cb 0x1c240368a79133e 0x2bcc47a81f51226) (w 0x1c2c46e87150bfe 0x5b410641e18b2a 0x267c191823f03f6 0x1d545da880300da)) (q (w 0x244c384871103c2 0x1c542ff81f50e16 0x95a0f0c1c50b2a 0x183413e86050542) (w 0x10ec15882b30fe6 0x8fc52f890715e6 0x3940f088090ec2 0xb3c0fa8091037e)))) (q (q (q (w 0x3ac1d085510baa 0x5bc00d89df0936 0x17fc38888f10392 0x27a2048c5950e2a) (w 0x78641784e5171a 0xf3418783cb0c39 0x29e41688ad90e9e 0x1f043c6883f037e)) (q (w 0x1c4437b870b0dc2 0xa6c44341bf8b2a 0x165438586e1116e 0xd45938790841b) (w 0x2f6c401428d8072 0x1c4437b8b8d041a 0x8362ca85d50a2e 0x1ebc0a4811b00ad))) (q (q (w 0x20244e783e909f2 0xb441068761171a 0x1c542ff87110dee 0xbb42ea8517024e) (w 0x16543848911051a 0x2a740e88a9680af 0x1d3c56c88b70796 0x49c38586e114f2)) (q (w 0x7d43848911051a 0x8362ca87150bfe 0x1fcc150c0c70c1d 0x8345c68809120e) (w 0x145c0f081bf00ae 0x88409382ed0baa 0x165438886f70122 0x6c4ef80eb082e))))) (q (q (q (q (w 0x1f9202bc1c902de 0x9b45c68269018e 0x24613885d50aa2 0x39649380e513c9) (w 0xc841b983d1073d 0x95c4c4800b0b5e 0x1b4385816b1226 0x39432b85910b3a)) (q (w 0x39440441bf84e2 0x9d404882ed037e 0x3ac00d805704ee 0x4a424040578392) (w 0x1c24488845714fe 0x392048c7130d96 0x26a072cb8d05da 0x7c12780fb017a))) (q (q (w 0x124c21f832307da 0x19f4369899f0922 0x26e1ec8147060e 0x1fdc5b482950e31) (w 0x1b842ff88b70542 0x145c2f486f30df6 0x8fc27282ed0baa 0x4a608a812081f7)) (q (w 0x4a433f81fb14e5 0x8fc04d843b1116 0x173445b409b89ca 0x139428f81d10bd2) (w 0x9640578b4a8253 0x6fc204800a837f 0x26c13882730fee 0xe842a889f30252)))) (q (q (q (w 0x39440680fb0bf6 0x1e943b4801b01d6 0x21bc42188330fb2 0x7240b7805710a2) (w 0x2f7c5ce8bfe80af 0x224c1af409b85da 0x2a741ab40fb8022 0x222c26986850bda)) (q (w 0x2ad2094c2d10536 0x28340948af314aa 0x49c15087f50296 0x26c2ea851701f6) (w 0x221c3b287a10faa 0x1b8421d884f04ea 0x244438881fb0e16 0x17fc38986cb0e12))) (q (q (w 0x1cda07dc4630e2a 0x28e405541298562 0xc8c248895b09c6 0x25c42f988990c4e) (w 0x15442ea82cf15e6 0x244c0fd85ff01f6 0x1c5421d824f049a 0x118c443870b0e22)) (q (w 0x2f3c072880b04ea 0x213c43a883110da 0x21043ea87a10eca 0x105c0b781c900ae) (w 0x15e00d89df01d6 0x15ac3d9823d1535 0x181c4de8a070bd2 0x158440d85191136)))))))) (q (q (q (q (q (w 0x1c4445086f71226 0x1ba2072c5910e16 0xb0c07288810c0e 0x15aa072c0570ac2) (w 0x301207dc23d09d2 0x93c12685ef0d3e 0x18fc46388130cda 0x244447a881b0a32)) (q (w 0x244c46e86e11142 0x71438587110e12 0x205c40a83d90b22 0x39602b841701ca) (w 0x20720b7c335040d 0x2e9c43240e581ca 0x3945d3881e837f 0x156447f85fa81cb))) (q (q (w 0x39607288208393 0x7862ec858d077d 0x792040c47b0101 0xd7c5fa816503fa) (w 0x2b8c47c81030216 0xb943d181658586 0x3ac00d8b1d040f 0x8362b080e500ae)) (q (w 0x8862ac8ac30dcd 0x2aac28f84570c31 0x1a4c3518339180a 0xc8c2f580090bde) (w 0x19b44c4824f049a 0xf643cc87cd0eba 0x9b6370891310c6 0x17fc0a385650121)))) (q (q (q (w 0x1c2c46e81dd0e2a 0x9b20eec7150bfe 0x164438587091222 0xe8441e882d082e) (w 0x6c2b080eb0442 0xfc13e84148443 0x4401d804106c2 0x17541768bdf173a)) (q (w 0x60a01fc5610ab2 0x26040e8829714be 0x17ac004864d0d46 0x85a020c24f049a) (w 0x10210bc0570ac2 0x1804127824d155e 0xb2c07380b48083 0x252c5f086d506b2))) (q (q (w 0x5ac4f483210792 0x1a0c27289890e9e 0x5ec020856116b2 0x226c55e863f065a) (w 0x6c0028519139a 0x244c38481c507b2 0x1c4445086f70dc2 0x237447a87150bfe)) (q (w 0x105c1d085910e16 0x17544bb835e84db 0x11c352888e8537 0x9c413a8b6d1012) (w 0xe842b0852503ba 0x22620eec7d10b22 0x7e404080bd0f66 0x115c4d8809114fe))))) (q (q (q (w 0x1c2448889131216 0x1c2c46e843b11ea 0x20407a86668103 0x1c542ff86f715e6) (w 0x237421d87d111ea 0x1c44450863f0e16 0x11c12340818b22 0x9d45b68809048f)) (q (w 0x127c0bd808104e2 0x10ec14d82cf03ba 0x71403d85610d06 0x20bc2c887111142) (w 0xfc1d0821704da 0x834002822101d6 0xfe072801b00ae 0x2062ac8ac30e1d))) (q (q (w 0x17a43d98ae10081 0x2ed4272806d0646 0x1e443e287550ac2 0x3f20eec84d01f6) (w 0xe840ee40fd822a 0x22842ff889b0102 0x1c5448986e10dee 0x164438587110e12)) (q (w 0x2134597884b1052 0x1584106803f1072 0x15c075801b082e 0xbb4600403f81ca) (w 0x2064208b2d114e 0x2c741728b2d0ab1 0x22b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,777511577262185825676904652828),(2,1049465171914481850),(4,15089733908562725355524),(5,16980213949),(6,968378385838825631),(7,7220805236920506040623262741954566),(8,113261375897747),(9,113261375938718),(10,113262785314974),(13,17114587355),(14,1080970574069645424),(15,188186834760201105790816354310),(16,153941828894725),(17,9150639029325103300719),(20,23575750718061234689818640),(21,16711991515),(22,2194800032385321308686015562851482927395126465505192361988),(23,188022595969094),(24,106663500726279),(29,927837191622869129),(30,999917327796682898),(31,631425893744273588777481347185),(32,20741763426724249177349645951259565799296638332801216273235972),(33,17716936713),(34,1035948325181276280),(36,11275534473),(41,15089778950057228369924),(42,16980074605),(43,77078356169955272872911062),(44,129207516225731),(48,13691617436),(52,136904768676024),(53,14942214005766452543494),(54,66528037658660),(55,101166076854423),(56,1720444884228071483),(57,106663500832914),(58,106664373272722),(59,113812473921682),(63,38387342839918694645800982),(64,77078356052833641188687956),(69,1657386792527847503),(70,210015244574767),(71,1860056470931521615),(72,1697904893979394079),(75,113261375897725),(77,77077876365434529353416816),(85,1243008891927830546),(86,1243039678521843730),(90,85772108734610),(95,1252017190694215698),(96,1252047977422446610),(102,1148518521434792083),(103,10403119253),(106,819742003801809042),(107,963857191877664914),(109,111230473644515311555035244),(111,15384863813639971684378),(114,77078356169955272067563702),(116,1121523866067984552),(117,17114554543),(118,1139531115000193183),(119,7047228253789777281062),(120,1058450378587398298),(121,7969822195093500838038),(122,2292105426830165765949484571869188),(124,15121510078609214046209153087049875460),(125,1657386792662163501),(126,53171411944246874335597354065779015684),(127,14351972229807048187922),(128,1148557009375551710),(131,999919527356784787),(138,5172640917321701310167740673613998),(139,1000352269940497351730329354269),(142,8670969634170376511647),(144,4382532011717853905141649793682105619584172036),(145,1139541013624463509),(146,138552290951326),(148,103911969505305),(150,12617996332616565383199),(151,17613853160288775911932482322849480708),(153,837759151493054619),(162,479136183723361989739325511043213493846020),(166,1044953874094686360),(167,842274297670394025),(178,5132029051858842861378548188692638),(180,71032583243123174829154463),(183,1540287703248707663),(185,1315075283132653602),(188,94569275629730),(192,32702359267591966461027046038783956510260336836612),(193,1324083581899038754),(194,732949363068074816991870132232),(195,544997684500103247),(198,1697995613688774781),(203,819750800968704162),(204,1035923583082487970),(205,75262384454951414499467367),(206,139654688628923),(209,9372081028507381481530),(214,631425893744305115624476434552),(215,17181909145),(216,968378385838825625),(217,89470250784581447735083032),(218,1724948482110431254),(219,62266432002201985425260584),(221,1711506412570386492),(223,1148557008636346470),(225,8670969634170040967327),(226,117655865040903),(227,9187523493234126168230),(228,42374172997507848567006163008973291640),(230,571695480213794367312541464811427097264132),(235,74962256298215164335407273),(236,8707921659766834151599),(239,1058450378587496602),(240,5172640921553347507195711220727928),(241,139652943757487),(243,16980476108),(250,175926021652497),(252,117270269006544769584177168),(253,1914088669464338473),(255,8633932013241286017178),(257,873799494055248023),(258,999919526014550167),(259,347130055963094041642948932133118834827438),(273,9298240003514221715480),(276,103366643802266),(281,8855365003568129228912),(284,1148544912465518761),(285,1080991467542462600),(288,1135009373028049048),(289,72846340749794557503545480),(290,97318457409704),(291,72544109294885952004866201),(292,1040432681274646678),(293,127557845958792),(296,9335110967618673533075),(298,16711901371),(316,1040453574411804818),(326,188030850342919),(327,11806461202106813972525),(333,7261734054630612606573326516764775),(336,104465886863513),(350,229260523446379),(351,1711506409349161068),(352,8633932013240480686234),(354,1121499123834806441),(355,9335110967619680190651),(358,1724961678934335573),(366,210015244214303),(367,14905536699748875354142),(376,15238064573652946378846),(377,140754468716763),(380,69827377897575),(383,572019282264178729),(393,1486240109874995269),(394,1022656043621925392297821782020),(395,128656686538949),(403,1459212463857246274),(404,1135035761441087609),(405,13691822274),(411,1468220762757849154),(412,1468229558850871362),(419,1035945575865442498),(420,103371644043164846922571798),(421,140203706245310),(425,1878061525001658410),(426,16711901347),(427,544982289659494429),(432,8855482109255216578696),(433,7932928714643200041113),(439,1785981),(440,25502392365),(442,66196252703304158041825426),(450,1144042955796766823),(452,139648178307105),(453,140754200363191),(454,193520355352608),(456,2916429),(457,16107839691),(458,1080992561953103956),(460,136903627571369),(466,1612349146651041871),(467,117269973957713831009583108),(468,210015244394575),(472,1711506412570886269),(481,828754701285785746),(486,202317723713613),(487,1513271052884099148),(491,579387977797812130688010534940),(499,14647124667723489001476),(500,544997684701659177),(505,1144042963648503892),(508,14362320982),(510,1148544913472184495),(516,122060489220301),(520,8191322755908301471890),(527,8670974137770540777659),(530,120410080534679),(559,1720444884026613839),(561,25233924137),(562,94569275646117),(563,12617973797),(588,23891640325),(594,1153061708312797359),(595,633902378433350628878411292796),(598,77077839584549566758051999),(606,9187518994584381718696),(607,981897980142665853),(618,1765472632016846924),(619,1720444883825385559),(634,122060489220295),(639,1058466322647072955),(641,1153061708514123951),(644,1657386792662171695),(646,139104396091548),(647,1139543209426747545),(648,70728359116476656340598843),(659,210015244656719),(669,1121509569195262110),(682,111230030895670032574824550),(683,112161730027669),(685,16711999641),(686,112162736734356),(687,1878133001713328188),(691,210015244501023),(697,69827109249083),(698,9335119983615162040478),(702,2064566),(703,16913399920),(704,193520355377183),(706,1747458233507364940),(707,195721459228708),(708,4685981960860928131134),(723,8120729636),(737,1720444884026638395),(739,4685968442363786805298),(751,5172593874693108241112054520823966),(755,25233924121),(756,1657386792662171689),(757,14499438098204019703812),(758,14499483139698522718212),(759,14647012050793696116740),(760,14794586003383372529668),(762,15089787958356128956422),(763,25636626463),(764,572015983461122086),(765,1117005968963780728),(766,1423205656064114732),(767,3547457),(768,27716632626),(770,3252489),(771,131957100298349),(772,1720444884228071518),(774,14610163604140780027908),(776,14942204997467551956996),(777,126034501461787381667807268),(778,14351918195407746891782),(780,14610172612439680614406),(783,229256563925051),(784,1121499672852316308),(786,3252501),(788,3186967),(790,11216124833512066236456),(793,1720444884228071511),(794,3449113),(795,1720444883556876335),(796,16980082797),(797,3186971),(798,3219739),(799,1612349146651091011),(801,3219749),(805,3186983),(807,3252519),(810,3449129),(811,927837192025522216),(812,3186987),(813,3219755),(815,1148531167227920542),(816,28253503538),(819,911220592314170521191958642736),(820,3416379),(821,3416411),(822,27985068082),(824,307032101584110996091390001156),(825,21104029944759379477336912660824899588),(826,896368328881503669739649089605),(827,106663500726277),(832,2629913),(833,15705358483),(834,3219787),(835,139104396075212),(837,8388976681),(838,3285317),(840,3187015),(842,11476992165),(843,3285319),(845,3187019),(851,15436062822),(853,140754199961753),(854,4464535452036943626296),(855,3449173),(856,175925887434769),(857,4464535452037144838166),(859,3449175),(861,1441211807900737568),(863,851282594758877330),(864,210015244443679),(865,4685981958111276548134),(867,210562785607712),(868,8892375591354784841864),(869,3514721),(873,3449189),(874,100616656699542),(875,38387564232380473602957353),(879,3383659),(880,3416427),(881,1148554810352263352),(882,9408879931165477650614),(883,1035941175671111782),(884,11073953900),(885,927837191354384408),(886,1139539910958850201),(891,3481969),(892,1053948976305422442),(894,65289927183393321821347976),(895,1148548761763143839),(896,129207516225695),(897,1135013769598091388),(898,106664843034770),(902,2891897),(903,963883581633183830),(907,195720317870121),(908,1441184869328953369),(909,3473529),(910,563016481123041336),(911,136904701313177),(915,130304745865389),(916,70730351788226114873671831),(922,101166345371796),(923,66524614721561),(924,106663500767381),(926,131954080358574),(927,14094393462682865885246),(928,8855473085557985108026),(929,8120844338),(930,572023680311025726),(931,1135043461243666541),(933,1720444884026613847),(937,1004420374849577106),(939,139104127639708),(941,9408839397119496773806),(943,1720477324451766382),(947,77078319276469874232901822),(949,4259929638372363518329334689455885696635027460),(955,1720571878760570927),(957,128653061865505),(959,631421964218832994419017760942),(963,13355951675504417628234),(965,896345364087651972125243048010),(967,14094393464879741657182),(969,4685981960860928294960),(971,210015244501051),(973,1720477324451766366),(975,128657491206250),(979,69823546725023656029962390),(981,8560226107788530876568),(983,279798931323641768027426439172),(985,195720317820963),(987,1769938845497073698),(989,614090803521164625594140655768),(991,1144052859925217364),(993,139101912539284),(997,16980476091),(999,74961592156877316515283064),(1001,210015244574799),(1003,8486331036854419488920),(1005,118209782268057),(1089,100066833408057),(1090,196825936879654),(1091,544983389372350514),(1092,8670956106328527184019),(1093,14462598659850004201478),(1094,1582191371073917402547305542893572),(1095,1148538315395580050),(1096,140203504918735),(1097,113261375971486),(1098,3137657),(1100,14351864145614343290884),(1101,1612350796187099174),(1102,122060489056403),(1104,3481959),(1105,129205636685970),(1107,1148557009375445199),(1108,140754468577483),(1109,12618716999275512823830),(1111,1148549312122773662),(1112,14094393464882962882654),(1114,12617678885),(1115,1630365194897940522),(1116,69823657405488098287272086),(1117,3088743),(1118,136901479940246),(1119,113262516822174),(1121,4685954936513512489010),(1122,3137879),(1123,13209409044479287640143),(1125,27649843256),(1126,544996034964029478),(1127,3088681),(1128,1148538315932745878),(1129,1720444884227596335),(1130,66527836299334),(1131,3383679),(1132,3137913),(1133,136904768684201),(1134,3416405),(1135,25703686200),(1136,27918278712),(1137,986406529182982294),(1138,210015244476478),(1139,210021687222334),(1140,3416445),(1142,1040453574143271062),(1143,1153061708514517182),(1144,3481897),(1145,136901949841558),(1146,186922815889413),(1147,38387342839918694645801010),(1148,139100973129882),(1149,1121518367435841689),(1150,572023679438274616),(1151,1148548761762881695),(1152,210015244378174),(1153,1144036913717887150),(1154,16711876777),(1155,544997681479884825),(1156,3088705),(1157,3449209),(1158,13208440772759499882534),(1159,3514649),(1160,3383639),(1161,3416421),(1162,572023680512278584),(1163,10920981429183024775176),(1164,18858582072),(1165,1720568580225490976),(1166,140754200232119),(1167,196825936937063),(1169,1441211808303480877),(1170,9408884439712907321513),(1171,127005875314838),(1172,69827109437502),(1173,1153061707843354831),(1175,210015244443710),(1176,1148521271623344282),(1177,572013783364026447),(1178,1612358493171146790),(1179,1071983718196175017),(1180,14462675234789779685392),(1181,186931338715141),(1183,2916357),(1184,188421),(1185,1144019321196175518),(1186,1144036913717919911),(1187,77076917134742696456732758),(1188,1720444883556876367),(1189,103366375317668),(1191,2973817),(1192,136904768684215),(1193,69827109306430),(1195,24025817095),(1196,3763473600043745951748),(1200,569483248557709473859642834972),(1203,70126220762173494508462216),(1204,1663173),(1206,2089303612203088261587729672962052),(1207,8121057348),(1208,14315015698961427202052),(1209,1148557009375559868),(1210,196823789453415),(1212,14351958748145626693636),(1213,17181941947),(1214,1441182670104338464),(1216,896368328881499156793367478314),(1217,1441185969377484837),(1219,100616455241791),(1220,195720653922372),(1221,140204713124076),(1222,12349374525),(1223,140204713058540),(1225,1612358492768493606),(1227,12348334101),(1228,136901815623844),(1230,1139547611097522360),(1231,195720251088973),(1232,8744810636617775857818),(1235,8634112146777865838632),(1236,1135020367473262716),(1237,1612358492768493638),(1239,10330361346455935025160),(1240,544968544220545055),(1241,3449191),(1242,11806488197316097802265),(1243,210015244476475),(1245,1153061708111470767),(1246,66527701696548),(1247,3137895),(1248,8121057316),(1250,1153061708111732943),(1251,14899962053),(1252,140754200363177),(1253,16980475965),(1254,1612350796187099206),(1256,963872583362273338),(1257,131956295295185),(1258,572023680311025758),(1259,210015244632123),(1261,3023169),(1262,3800421137436423536662),(1263,1148557009375518942),(1264,210019539738734),(1266,113261375897751),(1269,188574767890526),(1270,1657386792527724585),(1271,1148557009912447198),(1275,102265051635863),(1276,9408974521053518610654),(1277,999917328065355935),(1279,1153061706769293471),(1281,122060489089183),(1282,17181941995),(1283,1914091971288031279),(1285,1144036913717919918),(1286,12988048106798344429600),(1287,131957302050973),(1288,1040435979809480854),(1289,1040435979876753577),(1290,119852606586963),(1291,1540282755446251587),(1292,1148548761561784510),(1295,69827109437531),(1296,1720444883825385566),(1297,140202632265839),(1298,1148547113099706558),(1299,1044957723593662600),(1301,128650444644436),(1302,6369374840931900075437192479227932),(1303,9445818463006825767088),(1304,15385584476995955048555),(1305,193528073011232),(1306,130307832791211),(1309,139652339056723),(1311,129207516225743),(1312,139652608213087),(1313,571994493996662073095202496662),(1315,140754468577477),(1316,572008835225968690),(1317,195720250761257),(1318,23623090193),(1319,140754200355031),(1321,484583194241461855984582593814504256094212),(1323,3137857),(1324,1657386792661942313),(1325,1441214007192395801),(1326,2679109),(1327,11806461204855593074729),(1329,14698537114),(1330,999917878961954969),(1331,13577312604388932247593),(1333,2515296122368746694291070814126084),(1334,27985420365),(1335,140204713058539),(1336,14351949740946371952644),(1337,1769961385753706500),(1338,1720444883825049647),(1339,1697925783156621341),(1340,544997684500004920),(1341,15533275520426828275762),(1343,1540282755446382614),(1344,231452902449202),(1346,210473382429295761660389146628),(1347,112162871017627),(1348,1333096278779002897),(1349,118488824206697214043758598),(1350,544987785875390520),(1351,127008022913177),(1352,1144050659156230239),(1353,14499523693536048365572),(1354,1540300897388240918),(1358,1486237360290619461),(1359,140202431144138),(1362,14698496159),(1363,74961924180252394809081976),(1365,1540282755446382662),(1366,113261912899742),(1368,1612349146650714147),(1369,122060220588185),(1370,1441185968840581145),(1371,1720444884228071486),(1373,103366442459305),(1374,202317723713553),(1376,572019282264440900),(1378,14698406047),(1380,1927017100693637863179502787624964),(1381,188180185631299740482142339076),(1382,1342104577746755623),(1383,136901949841574),(1384,13691756731),(1386,8486331036854419472534),(1387,138554371817629),(1388,1630365194897940554),(1389,1724175665335251888982071854546948),(1390,14094366441083222614110),(1392,25692736024507482068238342),(1393,139100973129898),(1395,140754199961769),(1396,122060220342422),(1397,68727597793340),(1398,208915598770235),(1399,16980582641),(1400,1612358492499599401),(1401,175926021652509),(1403,1148544913002389679),(1405,117572721930475793989894150),(1406,1630372891680661546),(1409,1612349146651156559),(1410,9482775010346799063275),(1413,139100771614868),(1414,113812272791734),(1416,1441255788768591897),(1417,9372081028500267327591),(1418,1441184869865873447),(1421,131406539481295),(1422,1148548761762881719),(1423,13356478599409598890058),(1424,131954214576300),(1425,210015244001311),(1426,1148547112294277310),(1428,76473229060259465408258235),(1429,188022595969046),(1430,1148557009375445182),(1434,1540300897656692758),(1435,1720444883825385534),(1438,1148536114761744543),(1440,8191322751510791831698),(1442,130304477339796),(1446,9335137999664885350570),(1447,8781695141206715383966),(1448,1148545463832141990),(1449,132506654990502),(1450,207266465562683),(1451,963862687354896441),(1453,1121525515268055208),(1454,145655974592827369775372087065332959723524),(1455,139101912670395),(1456,65893504672012992762839186),(1458,8892380108699918360762),(1459,8560118007651766681736),(1460,1441214007326613529),(1461,1053959968133062742),(1462,1053925883809447993),(1463,100065759666233),(1464,1058467972921122988),(1465,12618626906386405867542),(1466,71939794188730202393526444),(1467,1148519072331587750),(1469,1071983719336976550),(1472,15503384722),(1473,104465886994601),(1475,2292112849937298661624139822972932),(1476,1252047977422446613),(1477,8523364145386782736542),(1478,127006345191593),(1480,1144027566728003710),(1481,127008022913175),(1483,1040449724174753967),(1484,9408807860375689478291),(1486,1148531167764930743),(1488,16711491737),(1490,1148540514955804839),(1491,17114833137),(1492,9408879929516747178130),(1494,122060489056415),(1495,1612347497383321638),(1496,1612347497383321641),(1499,76775645036653097337471014),(1501,1724940783850954777),(1502,16912957498),(1503,1144046261109653599),(1505,17046683773),(1506,572023680713711703),(1507,1035945570563047519),(1508,1144052858179518559),(1510,117660227100730),(1512,13135216819544397938756),(1513,138552223965370),(1515,103365435662484),(1516,102265185853589),(1517,1657386792662163497),(1518,139651869827258),(1519,1148531167496429731),(1520,100616656683156),(1521,206720401080441),(1522,138554573144173),(1523,1080994218401947820),(1525,17047715966),(1526,1053904442661593172),(1527,74962256307206961366515768),(1528,16913465464),(1529,138555109081173),(1532,13135225826743652696132),(1533,106663500800151),(1538,60154788164160925385088920266708992066),(1541,138552827412563),(1542,113262516879511),(1545,1080992568865448047),(1547,1053944575909773375),(1548,1135009369202589759),(1549,1491069),(1553,120410080755861),(1554,13577366650333441122352),(1555,14094366432287129591914),(1556,7010600518156775817371),(1557,9372026984762365960366),(1558,16913350762),(1560,1720444884228038715),(1561,1121499672315396242),(1565,16913317990),(1567,136901479956628),(1569,139650191056955),(1570,999919527357014175),(1574,8633923006041897058458),(1581,14094393464882962882622),(1582,38387564223372725196677199),(1583,873798943896707223),(1584,3137899),(1585,1720477320760639572),(1586,92369178271801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2454559 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ac5d3809b0efd 0xb940b2409b8036 0x15c04d807b01d6 0xa6a0b2c03f01ca) (w 0x164438888a10d06 0x6c072807b00ae 0x252c39e81c083bb 0x9ec44781750312)) (q (w 0x7061e780908313 0x1aa40e08bb11509 0x9d40fd8af300a6 0x1c542ff87111142) (w 0x16443858913133e 0x8340c4880a841b 0x1e843ea83a10d06 0x229c41880050eca))) (q (q (w 0x5940ee82cf0102 0x6fc00d80eb0136 0x20602b80e5007e 0x2f7c5ce80110df1) (w 0x21b459688a705da 0x2cb445389468137 0xfc04d8081109e 0xfe07280eb0036)) (q (w 0x6c58e81ad040d 0x3ac0728057008a 0x15e2be803f807e 0x174c2f285470eb5) (w 0x3ac00d8b1d05ca 0x2112040c057007e 0x26e01f80810652 0x17944fc892b094d)))) (q (q (q (w 0x5962438c5e81cb 0x9d43fc880f124e 0xf2404841ad84ee 0x8d411b85831116) (w 0xfbc27180ab156a 0xc5431283230922 0x7ec53989710c1a 0x10ec21f8239101e)) (q (w 0xf64443824f049a 0x20d43d4876d0fba 0x1c441d082cf10e2 0x1c2c46e89130e12) (w 0x6b42ca87150bfe 0x175417689a9090a 0x12cc075801b0a82 0x20402b801b01ca))) (q (q (w 0x1cd2048c09b007e 0xca404840e5890e 0x214a048c03f0102 0x20401f80910652) (w 0x127c31f80408123 0x1c5437088a10bfe 0xe8438587110e12 0x27e42ac85910a32)) (q (w 0x1ea43b687dd10ee 0x106438886907b2 0x6b6434891f06b1 0xc5c212897504dd) (w 0x22841508415035a 0x145c43480050e22 0xbb42e985d50aee 0x20441a80411352))))) (q (q (q (q (w 0x15c04d809110a6 0x105c00d80eb007e 0x179c15087f8835b 0x3ac4d482ed035a) (w 0x134a02bc03f00ae 0x222c54e81d10a5e 0xc8c00485eb0d46 0x2435481c0835b)) (q (w 0x1c2c3708323035a 0x169c2778aca835b 0x1f7410681ad0922 0x93c48987a90eda) (w 0xf64385866d049a 0x21c4434843b087e 0x175416783a10ac2 0x20d402080570a8e))) (q (q (w 0x26c04888530102 0x6c20b80eb007e 0xfc0c640418b22 0x1062c880410102) (w 0x2fc202bc7670ba9 0x16da01fc03f0082 0x6c59480eb0aea 0x23fc01f85d51122)) (q (w 0x94444440418036 0x424078807316e2 0x6c0758aad023a 0x2041748aac8103) (w 0xfc020854d01d6 0x197c1bb8c448083 0x1041728b25058e 0x10601f80eb0036)))) (q (q (q (w 0x70c0758b250249 0x206020801b007e 0xba402080eb0249 0x10601f88910102) (w 0x17ec08e82e902d1 0x2b1417740819122 0x2461a5804101d6 0xc2427c81490bd9)) (q (w 0x1ca04dc23f07d2 0x60c0eb8151020e 0x9d404d40f18ffa 0x185432781f901e2) (w 0x1c542ff888b0c32 0x207c3dc88f5038a 0x1c2c46e843b024e 0x6c01f80590b22))) (q (q (w 0x1c4437b86668137 0x2dba078c7150bfe 0x1ff40788271048e 0x26c168821102fe) (w 0x127c0bd849d065a 0x207c4098aad02de 0x228400285171036 0x164438489110e22)) (q (w 0x152c0758041102a 0xfc00d81010122 0x108401d823a8123 0x2f7c17683470137) (w 0x1408085d500b2 0x3c600d80eb0906 0x3ac24187010dcd 0x8ec21041098036)))))) (q (q (q (q (q (w 0x6c009809a823b 0x334451409b81d6 0x26c28b849f02f6 0x140848059068e) (w 0x1c44450804101e2 0x40404884830b22 0x205c048c03f0036 0xe4c4b483588137)) (q (w 0x9bc0638421082a 0x127c24e817b065a 0x175428b8041000a 0x1c44450870f05da) (w 0x26c241884b0b22 0xfc00d810101d6 0x24601f88910122 0x2c142e9409b8afa))) (q (q (w 0xbb409240c78baa 0xfc04d8091018e 0x6c51f801b01d6 0x120c0224091807e) (w 0xfe01f80410122 0x6c44e8bad0821 0x1042020c03f01d6 0x4e421140458022)) (q (w 0x1141a1809191c6 0x286400d8b2d0ab2 0x234204dc0eb007e 0x10404d87290952) (w 0x286400d8b2d0ab2 0x15c04dc0eb007e 0xfc07580451406 0x235461d40578036)))) (q (q (q (w 0x286402b8517065a 0x3ac0228a030136 0x114048801b007e 0x15e01f801b01d6) (w 0xf2048c0c915d1 0x26e24584dd020e 0xdf404d40c78676 0x28640758045153e)) (q (w 0x2b1402b801b007e 0xfc00d80eb008a 0x23440628278808b 0x227406a4057868a) (w 0x1ec372805780ae 0x6c022834511a2 0x2e645d440c9807e 0xfc07583450192))) (q (q (w 0x1a0c5a040c9808a 0xfc00d833d01ab 0x3c6064804500f6 0x3c40228b1b1639) (w 0x6243dd41018036 0x25a44688b990196 0x1421083bb076e 0x3240788101020f)) (q (w 0xfc00d88a701d6 0x3260228891008a 0x40658d8b0d1431 0x42603d84090bbd) (w 0x3c6022889101e1 0x174c092c5470bc9 0x6c07882e5163a 0x2a7a093c0c9008a))))) (q (q (q (q (w 0x5a603d85df06e6 0x2b5c2c181bd04bd 0x1245ec86bf021a 0x98c1db835d0846) (w 0x234454f8b990196 0x1ec07589c709ea 0x27e451f8169000a 0x2c6c50c80f10192)) (q (w 0x49c00d803f008a 0x1161a287ce800b 0x204022833d0391 0x32617480ec808b) (w 0x32406a80570bf5 0x784040804511a2 0x1401f80eb0036 0x116002884317e6))) (q (q (w 0x45402bc4ad1679 0x20458d8b1d0bf6 0x4940204081963a 0xb9458e85d30102) (w 0xfc075801b008a 0x8144684041800a 0x2cb42ac80910682 0x3ac2fd8a031432)) (q (w 0x116002801b007e 0x234450880cd154d 0x156402280d3095a 0x17ec5018a19165a) (w 0x1401f80eb0036 0x4040848106808b 0x3ac00d8045114e 0x2862020c041007e)))) (q (q (q (w 0x17ec06385fb158a 0xdf404d8a18808b 0x1144688a9f027e 0xfc075801b0bf6) (w 0x1044488041000a 0x16002884317e6 0x4c01d84b70239 0x142eb82f28077)) (q (w 0x22bc01d403f8036 0x174c2ea85db0aa2 0x1401580eb0036 0x441ba83808077) (w 0x12f2020c4230842 0x2d3c49289c713a6 0x176c2e482ef096e 0x95401580eb0036))) (q (q (w 0x10201dc03b000a 0x6c49580150026 0x1412a802b01d6 0x6c37f403b8076) (w 0x144442240418076 0x1ca45218422808b 0x6c2be807b090a 0x1401d82550056)) (q (w 0xfe02085c9007e 0x174a020c4b91391 0xec00d803f1406 0x16002802b0906) (w 0x6e15881d30539 0xee2c9855f0e15 0x5400880130df1 0x1ee17285d2807f))))))) (q (q (q (q (q (q (w 0x20637b83c913d9 0x2464f28893036d 0x210204dc0150465 0x178c4bd4045808a) (w 0x164446c878e818f 0x32400288248193 0x2b62064c8210892 0x10ac43040cd8a36)) (q (w 0x8dc1688ab481ab 0x3b6215885e81d7 0x3c61ed83d91091 0x40623b800508f1) (w 0x41e2c888bb0941 0x402076c0ed1089 0x265c1f741098282 0x4562158840821b))) (q (q (w 0x211208ec42f10ed 0xdbc07641258856 0x7c40d08aca81db 0x49e249856b0f66) (w 0xe9a0a0c30d066d 0x2aec030416989ee 0x6260788a1482ff 0x63642f84eb10b1)) (q (w 0x20e20d0cc431025 0x14078c18901e2 0x231455541899476 0x20620d6c455125e) (w 0x10ac41541b78856 0x2bbc2be41bd904e 0x70612a80ec837f 0x109c1ff83bd0211)))) (q (q (q (w 0x1d4a0e1c2490846 0x23cc0c982030032 0x9fc0f18a0b159e 0x1cd404e83c2838b) (w 0x95412084228393 0x6fc13f899d01da 0x11b43d3826a83af 0x70c0eb81c507fe)) (q (w 0x1b8c25889510482 0x9fc4ce80ed04aa 0x282c21141c5837e 0x9fc13588f3032a) (w 0xbd20ebc0ed04aa 0x75c0ca81dd8276 0x30fc073826b11e6 0x3b412a827f12a2))) (q (q (w 0x70c0508b8081cf 0x3b40e280e70492 0x267437184b112a2 0x2062073c1bf04fe) (w 0x11542258825000a 0x1f2400287e0837f 0x8a426c8a34838b 0x2b442ae8557055a)) (q (w 0x786450888483af 0x112401ec03d0e1d 0x4c00885c1125e 0x14ec55641e3802a) (w 0x2cd422e89ea83f3 0x7e42c885fa840b 0x8363ab85b6840f 0xf622484550079))))) (q (q (q (q (w 0x224c2e089870e09 0x54009801113ca 0x4401e870911ae 0xf610380150026) (w 0x2460cf80911559 0x1baa103c005097d 0x2b54167827d120e 0x2794009889304de)) (q (w 0x24432b81f90bf6 0x26c5888972842f 0x17ec32b8275042e 0x224c13782cf03f2) (w 0x279456a827d0dd6 0x126c55680130122 0x17ec23187150bfe 0x85e048865703f2))) (q (q (w 0xfc5338ba70135 0x1bdc10b84e30aea 0x24432b84630e22 0x26a204dc1f90bf6) (w 0x17ea04dc09b040e 0x24432b81f904ea 0x1c2446b81e2840f 0x9d404d8b910b32)) (q (w 0x7e42fd80910cae 0x27944498705130e 0x26e00a80130022 0x4404b8ba70e05) (w 0xf45c88013002a 0xb3c1378aac807b 0x147c07e889313ca 0xc411f85e913da)))) (q (q (q (w 0x17fc38886f70cee 0x244c24981710e2a 0x17ec10385970e16 0xf400e84e503f2) (w 0x26c3738483007e 0x195c00980150022 0xb242d940118122 0x5651383608027)) (q (w 0x43a00ecb6115c5 0xb0c57182ad05c6 0xb1437681e48063 0xc40fe81610d2a) (w 0x2cc12b8255015e 0xc6161828b04b2 0x1f2a01ec0d5108d 0x10ac423403f8eae))) (q (q (w 0x76161801c8123 0x43c11482f70555 0x1e401f81e4812f 0x7f42eb8031012e) (w 0x2bc00e825702c2 0xa2c12c80b304aa 0x7616185b50586 0x824018c16302f1)) (q (w 0x17402d81d6812f 0xb0c14480971866 0x1364156405b8f96 0x96405a80cf141e) (w 0x7416187cb00b6 0x6aa02dc97b0bba 0x20e204bc23f04e6 0xbfc401409b8856)))))) (q (q (q (q (q (w 0x1f0a07ec84d016b 0x5c161862100be 0x8043e5416180b6 0x58c01f8c4c82c7) (w 0x58406780b1055a 0x16c00b801d0586 0x17441e285d2803b 0x2fb4420403f961a)) (q (w 0x586176801080b7 0x58e2de821f0b81 0x32c37e813701e5 0x42079c04714ca) (w 0x4de17582ed124a 0x420ebc27d0361 0x420f1c5450a86 0x1ce039807700ea))) (q (q (w 0x1d642c806d10b5 0x27ea03bc51b10e9 0xd0420541e58286 0x14dc16d85be83f3) (w 0x16444e807283fb 0x80623a801080b3 0x4a103c5210e95 0x13e409342098e4e)) (q (w 0x8c40e384ae824f 0x4fc0bb82f51642 0x249c5c6818f00de 0x1be073855b0986) (w 0x3520bbc01d104a 0xa240bb81c78056 0xb840ef4177908e 0x85e0bd891683bf)))) (q (q (q (w 0x88629183a50ad1 0x6c43ed894511f5 0x71c4234233850a 0x14f429f8010838f) (w 0x38c04a80ac846b 0x4a412c40ad81c2 0x2e04061809d0ff6 0x2e3407382cf10fa)) (q (w 0x1ca04ec27b124e 0x9f412c40b18162 0x5420140c38166 0x6d60da86328253) (w 0x27144dd89ff0021 0x66e05b819a8473 0xb544db8a571569 0xb4c1598b868483))) (q (q (w 0x1c4404424785a2 0x962128c80b0ffe 0x50c2e742638512 0x28c039426d8ba2) (w 0x9e616a882a8147 0xa6e42585f91099 0x42151c36916b9 0x1fea153c54d0a9e)) (q (w 0x121403942238446 0x11e2157c02b06aa 0xe741cd8a4f097a 0x2f9c2898041154a) (w 0xbcc577802b000a 0x1062d885b50416 0x250a162c5891039 0x1447988bd158a))))) (q (q (q (q (w 0x12e40e188da858f 0x9fc16381c90142 0x28600b8005033a 0x209440e81ad0169) (w 0x2d61968815103e 0xac25b80e90496 0x140ce81a115de 0x2d411d41c38092)) (q (w 0x308c02481a101d2 0x70c2cd859f0e6a 0x140508017033a 0x2bbc01582af0082) (w 0x2d655b8c268083 0x68416284e51039 0x20540d6881681d3 0x9344ac85888387))) (q (q (w 0xa7c3038749103a 0x1cac33481c31026 0xd9407440b5816a 0x1040bb881f084e) (w 0x2bbc01582af0142 0x98a074c005033a 0x3dc04f80b50562 0x5dc1cc881f01d2)) (q (w 0x2840d080410512 0x140ce82af0126 0x106577802b0936 0x106020855b0055) (w 0x82204fc14b0fe9 0x28616485a10b36 0x12e405ac5e11391 0x6fc40b40e981ce)))) (q (q (q (w 0x67607380b482ef 0x216a062c0c51701 0x20c20dfc005085e 0x1442d41c38f2e) (w 0xac08a885a8393 0x59c56a42098ab6 0x7245df424b84d6 0x12420e4c3f10896)) (q (w 0x324201426387d6 0x3261a0840f151e 0x1ab2157c3d9011d 0x2c4c49442c587b2) (w 0x8fc12042c790fe 0xb260a587f88483 0xb462de87970e81 0x11216dc2ed117d))) (q (q (w 0x11641e882700b6 0x43a06bc01701ad 0x640874017802e 0x24e04980728033) (w 0x1ca085c10b00e5 0x34403940af815e 0xb04082807281a3 0x4162d583b080e7)) (q (w 0x49a087c5ab057d 0x255c0c0405180a2 0x6062eb85d0824f 0xafe24284870e71) (w 0x3ce140840f01e5 0x14a4160c2d70b7d 0xba6536876a85cf 0x25c43398afb0b7d)))))))) (q (q (q (q (q (q (q (w 0x4a2177c447088a 0x241402484b70682 0x85430a4129881a 0x63c13742f3876a) (w 0x6f601581bc85ef 0x6f4187c4830081 0xc5e22d8580837b 0x10ac5de81bd1055)) (q (w 0xa1438f41bd904e 0xc6e2308566850b 0xca64a485351605 0x665fd81390031) (w 0x5e00c8139002d 0x20fa00cc02b01d9 0x314203433189d6 0x11b42348010818b))) (q (q (w 0x24dc1a68582866b 0x440f182250486 0x12cc5098249027e 0xcc2112c18f16a6) (w 0x63c2574243887a 0x11cc1004331896a 0x128410e849c8403 0xcee2178818843b)) (q (w 0x21c2118c2311819 0x42a1a1c87715fa 0x122c1bb84270912 0x26fc49a434789fe) (w 0x2bec22f4207840e 0x259a1a5c31b0c2a 0x17841c5434d8976 0x92e065824a869f)))) (q (q (q (w 0x298c0088ac5083d 0x16408581df084e 0x239c02c43518916 0xd561a3848b059e) (w 0xd421accb1310d1 0x12dc43543518912 0x21c21adc879070a 0xd7e43488770a32)) (q (w 0x141b0c42f10ad 0xd7c609851910d6 0x143cf4369896e 0xd7c609836910e6) (w 0x6fc1af4369896e 0xda425b8c1310f2 0xd8428c879e837f 0xda61c2886a86c3))) (q (q (w 0x22f21b9c42f1009 0x1f5c0bc846501ae 0x12dc13f891d0142 0x175c252820104da) (w 0x2b9c0df851713de 0x20f2050c1bf0bae 0x28206bc8570856 0xd6c0df85d70d56)) (q (w 0x16e02d883c8143 0x5e640f85191039 0x16c0bc842b10ad 0x12dc0df80a10082) (w 0x16c25b8c1280b7 0x2374086849480b7 0x146c42c40a19226 0x10ac1ca410d90b6))))) (q (q (q (q (w 0x2072086c041021a 0x16e402d85e10716 0x207a0bcc51b021a 0x16c2f081bf8716) (w 0xd6e2dc85ab02f2 0x5e41ad810d10ed 0x4742eb81be821b 0x21e4002885b00b6)) (q (w 0x141b0411d821a 0x5e608e810d06d2 0x9fc01f840d0201 0x27bc2d2826d003a) (w 0xd7c2eb85a30a2e 0x4741b4817900b6 0xa2c094803f821a 0x5e402d806882f3))) (q (q (w 0x9841e084ae80d3 0xbac0a185a50022 0x5e64f781810bae 0x20920dfc00501d9) (w 0x291c195426d821a 0x121c0cb81b906ba 0xf045a884850772 0x50c2d2810100fa)) (q (w 0x9b44f781810bae 0x16c01f80691046 0x10443f40698a2e 0x43401e8041800a) (w 0x50e09b8b8c807b 0x1a401e817901d9 0x43402d85170082 0x167c00a403d807e)))) (q (q (q (w 0x1a613782690956 0x175403482bf187d 0x16c14280490ba2 0xf1a034c03f0a2e) (w 0x8ec2e587230102 0x2f9413085a5020a 0xbb4008833f16a2 0x12403482e505d6)) (q (w 0xfc02d8517050a 0xd3c01e811d0b56 0xfe01e85ab00b6 0x9b4002833b0079) (w 0x141b9403f807e 0xf4086803f1022 0x4dc1418a12807f 0x141b7803c80d3))) (q (q (w 0xf42d5803f016a 0x10f4020403d80b6 0x4201fc84701aa 0x10615482e305c2) (w 0x16e0a5827301c1 0xfe0e38483007d 0x6f43af861f0e55 0x20601f882304aa)) (q (w 0x207c04084830219 0xfc01584b7069e 0x2a4c300408181da 0x134428e8a9c816b) (w 0x1a8c56d81ed01f6 0x9341278009087e 0x1c2c37084e51382 0xc8c2c887110dee)))))) (q (q (q (q (q (w 0x5cc1698906821b 0x3240e7888b0ff6 0x30143c584d10a3e 0x105c3f087ad153a) (w 0x21cc43c84e510fa 0xf2c0c340c98646 0x190435180c8823b 0x1eb405a8a710012)) (q (w 0x2d61ef83230ee2 0xd0449b83350841 0x2044435851706ca 0x5b444d88b709a2) (w 0x47405a815302aa 0x2fe408687430312 0x1c2448986e11142 0x16444e0870b0e22))) (q (q (w 0x2814439884709ca 0x1f843b887ad082e 0x20dc2f1887d10f2 0x93430040b5818e) (w 0x2d605a80d4818f 0x32619c8a5d064d 0x2d65f580b5108d 0x2e621880b9024d)) (q (w 0x223206ac0050f29 0xcda086c7a50ed2 0x2ac40be84a10766 0x164c48486b0824f) (w 0x5f612e82b102f3 0x61e2c988cf1511 0x5f20cbc0e30f61 0xac4358417d84ea)))) (q (q (q (w 0x95c13e87b88373 0x17fc07187b10372 0x16443898715121e 0x5f40528083010a) (w 0x156c3ec417d84ea 0x13942b641b982fa 0x8ee0438089038f 0x21437a8635135d)) (q (w 0x6e43d880a50106 0x158401e823a8373 0x194025806307ae 0x8ee0268067009e) (w 0x8ee11d80e70fa9 0x5f43ec84830372 0x19fc37b823a8373 0x97413882b10d62))) (q (q (w 0x5f43ec81b904b6 0x9cc3d8417d8906 0x71a0dcc2710e3e 0x1f7457787d5007a) (w 0x195448986f50b0e 0x21c0448a890ca6 0x194025806307ae 0x6e40268067009e)) (q (w 0x6e6241817d02d6 0x5f40b58275030d 0x1f220bec1b90fb2 0x5f43e0802b086a) (w 0x6e621781c4830f 0x5ec3dc89e1159d 0x235c37a89b3126a 0x1f542908abd0de2))))) (q (q (q (q (w 0x25840c387dd15de 0x19c025804f02fa 0x5f60318065009a 0x61e0e2842b0f81) (w 0x10ac3e4417d82fa 0x65a0e3c7c10056 0x97412b80a504fa 0x5e438982b1121e)) (q (w 0x9d404180850b26 0x2a240b5817d0fb2 0x5e60be87d904ea 0x1f64478871108c5) (w 0x5e43dc417d82fa 0x1c34240417982fa 0x1f320cbc45502fb 0x146c29087d10906))) (q (q (w 0x61c38886f7157a 0x77421141878b22 0x12043e4844900b2 0x1c4c46b86cb11ca) (w 0x264c3e885910e12 0x214044871b1142 0x5ec0eb82cf0b72 0x258413883630316)) (q (w 0x9dc3d887db031e 0x13c0bc87b50f72 0x19402680670096 0x65c3e2405980c6) (w 0x166042808900b2 0x214044844b02f9 0x3b20bec059038a 0xbac16d8ba5114e)))) (q (q (q (w 0x5f43e281d70fb6 0x61c3ea82770f62 0x1ee402c87e1000a 0x7d434080e080b3) (w 0x62c16786d5016e 0x20c04280111706 0x5f602c81790f6a 0x16520c3c91901c1)) (q (w 0x5cc24a419780b2 0x128419b8007061a 0x18bc0bd86430d2e 0xfc406086d50c56) (w 0x1ed405b892712c2 0x19c025804f02f2 0x3060318065009a 0x112c0e2c4550389))) (q (q (w 0x3043e28a4d03bb 0x1b2c07180e1014e 0x1c4c48988a1121e 0x2140cb870b0e22) (w 0x29e3d880590106 0x1c19981830941 0x1a340b58495064e 0x188c313825b0c96)) (q (w 0x243c07180ad014a 0x1c4438989131142 0x21402585990e16 0x5e40418065009e) (w 0x1b43ea40ad80b2 0x5f41eb816b16a6 0x4fc24182bf04b6 0x1340c78b8d124e))))))) (q (q (q (q (q (q (w 0x194031804f0096 0x5e43da827b00ce 0x254060406d8f62 0x228448780e301c2) (w 0x1c4438987c51226 0x25842cc80ad0e16 0x12c02680a700da 0x194031804f010a)) (q (w 0x9ec02c808300ce 0x12e3d881790f6a 0x1f043e2842b0389 0x120418382cf03ae) (w 0x1c4c38a86cb0bfe 0x65c04380850112 0x12e3dc804b00b2 0x1f640bc82890f69))) (q (q (w 0x175c4e4404d8096 0x1f840dc87dd009f 0x1ed402587d90972 0x1b1c497405982f2) (w 0x18e042808903ba 0xb5403183990f89 0x1f64026801d0f7a 0x1640bc87b50096)) (q (w 0x12c3ec84b9033a 0x1642dc81790f6a 0x12c0e387d8809b 0x2bbc42e404b809a) (w 0xafc12c404d90b6 0x277202cc27b124e 0xf8401b80350072 0xe41fd40638f2a)))) (q (q (q (w 0x143d68455006a 0x1e5c1a881bc80cb 0x1cb4486879d0f0a 0x19435c86b71142) (w 0x1eb401b803908aa 0xe40834065800a 0x194033c7a5006e 0x10bc3d4406380c6)) (q (w 0x19600285d70f2a 0x7439789d70f11 0x148449a87a91142 0x1943d6803705f2) (w 0x28c41a3879c80db 0xb3c224844f0f2a 0x275c2df85bd037a 0x128c36c88a10e5e))) (q (q (w 0x2bbc3d480370072 0xb3c06888f28107 0x1e5422785c10f0a 0x1e44245848906aa) (w 0x2d944a8408580c6 0x11243ca840d0f0a 0x2143c48797136e 0x1e4424d88a10e5e)) (q (w 0x1e7425087ad00c6 0x1b43d080830a56 0x1943d680370072 0x1962c887a4806f) (w 0xd8a01bc03700cd 0x52c0c3406d8502 0x802041c033006a 0x103448e40858a06))))) (q (q (q (q (w 0xdc03187910f0a 0x10bc3ca403780ce 0x1ea42b085e1000a 0x18c07387a080c7) (w 0x1e62031c0370f32 0x1e6409480370ab6 0x293c0318aef006e 0x1eb2031c0370f32)) (q (w 0x74037406781aa 0x16c3c0806901d2 0xd42ad827f0efa 0xdc3cc84b70066) (w 0x115403340338c62 0xd401c83fb1656 0xce0198784806b 0x244403180350f21))) (q (q (w 0x103c06240338066 0xcc03240358682 0x244401a828c8073 0x1e3401b87990e12) (w 0x9dc04140378072 0xcc3d280370efa 0xde34a8b0a8067 0x17b201cc04b12e1)) (q (w 0x12c30640638096 0x14e025805280cb 0x1aa033c04b0c21 0x17d2034c0330096) (w 0x1852035c0330096 0x1862041c04b0066 0x222a043c0330096 0x2262044c0330096)))) (q (q (q (w 0xcc2f740958066 0x2b601985ea814f 0x22060c0330be1 0xcc3d740098066) (w 0x12c0198a52818b 0x3a60258a7281ab 0x2b22083c03314e1 0x12c4b641798096)) (q (w 0x61e025893882fb 0x3e0258033001d 0xb602580330059 0x7e019804b003d) (w 0xf9a0cbc0331515 0x12c338419d8066 0xcc0258afa8373 0xcc02580f8838b))) (q (q (w 0xcc025867281f3 0x5160198144838f 0xc520eec03315c1 0x12c07a41f58066) (w 0xcc0e640f58066 0x8ee0258a6a839b 0xa212ac03312f1 0x12c54240298096)) (q (w 0xcc090425b8066 0x9b60258aca8243 0xa2e019804b15b5 0x91a0b4c04b02d1) (w 0x12c02842478066 0xcc02582ee80a3 0x12c01982e8851b 0x12c01982f28553)))))) (q (q (q (q (q (w 0x12c01982a285b7 0xcc025834a8547 0x2e602580b88067 0xe2025c04b0219) (w 0x25401c410d8106 0x51c07f803885d3 0x10c403240ff8292 0x1bca176c41d033a)) (q (w 0x1442e42ef86a6 0xbce4288a910896 0x3ba17cc5250a11 0x3be135826902f6) (w 0x21aa03bc07710dd 0x7fa18ac87d119a 0xa94099432b85c6 0x1d8208fc13b023e))) (q (q (w 0x4ce3b8875d0a56 0x1da09dc32b0021 0x8444c94077807a 0x148437b88a10ad6) (w 0x8641778c248423 0x8443978ab711a6 0x148449442118a42 0x18c000836c854b)) (q (w 0x46c0f783870832 0x6940c140018b5a 0x264c2c9856b02b2 0x1c8c4d9890b0dee) (w 0x1e1c26680010e42 0x1ac35180890a42 0xa9409a80870c9e 0x2254304894f0422)))) (q (q (q (w 0x12741d587868003 0x1cb439589b30dc2 0x6962908c5d0b7a 0x2b8c41540018002) (w 0x20c05e809483df 0x8461238308817b 0xa9618381f30371 0x2220b0c2eb02c1)) (q (w 0x72442742ef8d0a 0xcae0ba8be08393 0x2b5219ac69b0071 0x2e24071433781a2) (w 0x16e0a5827300b6 0x38e043864f0305 0x40603e80790201 0x1bdc05080510515))) (q (q (w 0x1cac397824d049e 0x29044eb86c30b8e 0xe640de827901e2 0x10fc3ac8289003a) (w 0x13401f85211076 0x6f2028c58f01da 0x1b3c46b89d7003a 0x13401f852100a2)) (q (w 0x3b402780ed0b1e 0x13a028c4c310ae 0x13e07680510972 0x216442480b70369) (w 0xa0c24183990492 0x144027803f1032 0x163c41d80ed009a 0x14607385e0809f))))) (q (q (q (q (w 0x6f413c8bbb0f2d 0x13400e804f100a 0x29042c785a500a2 0xa143f784b7007e) (w 0xb34077405184fe 0x2bbc00e827f05a2 0x215c2c7804d0a42 0x9e421e885e84f3)) (q (w 0x2904424803f00a2 0x4a4618885680a3 0xb545b4867911ae 0x1343f7804f100a) (w 0x740de8aef0b1e 0x14401f801d0466 0x13641d881901da 0x116c22084430219))) (q (q (w 0x10f441d405188b2 0x9e6577812990be 0x1341b7898b10bd 0xa0c283800a8507) (w 0x175c2da836f10be 0xa0e026836f10be 0xac438c81af0fdd 0x15ac37d85ff0b6a)) (q (w 0xa0c42c803d09ca 0xdbc42f85d7047e 0x2014026827910b6 0x164442e404f809e) (w 0x1aec38e4279809e 0x19c33242838572 0xa2662f826a850b 0x2f434442cd8502)))) (q (q (q (w 0x25bc503838f064e 0x22205ec5910e22 0x57c0cc43278cb6 0xea4041858482bf) (w 0xac092804c8673 0x6fc040404d837e 0xcec073804c8677 0xd9c0e782e8809b)) (q (w 0x132c266824d06d6 0x102a19dc6df0c02 0x58419fc3451726 0x154c02b8010868b) (w 0xd142ea40578aa2 0x2bdc100405780ae 0x121405780e4868b 0x29c34f40e5890e))) (q (q (w 0xa3e491828e868f 0x4ae180812b0611 0x23bc19883c102c1 0x229a198c9df0a82) (w 0xac0db434b945e 0xc3c0db434f902a 0xd3c40a843d1046 0x140db8814869f)) (q (w 0xd460628480836f 0x38e250821d01c5 0xcee336824f0675 0x2aa16fc06905bd) (w 0x582055c3ef06ae 0xd421a9cb2d114e 0xaa208cc7590232 0x164c42e42a98652))))))))) (q (q (q (q (q (q (q (q (w 0xb0c02c4351809e 0xd6e069840a86ab 0xd76098813514fd 0x166438886f717b5) (w 0x7fc09c826904e2 0x145c0c78193100a 0x216c1728a2510b2 0xff42a880110a82)) (q (w 0x7fe027885d163a 0x4e449882c30bc9 0x150400881ff04de 0xb9403d8b1d0aa2) (w 0x296a03dc04f07fa 0x1fbc52c8907048e 0x445c682a1100a 0x145c2a8855302c2))) (q (q (w 0x1bdc027885d0eb2 0x4e638a85ff0e22 0xac44a5816b00e9 0x52c5b48303100a) (w 0x7fe027885d0ac2 0x1fbc13e816504d5 0x4e42ea82cf03fe 0x1ec41587150bfe)) (q (w 0x5961a884850906 0x1fbc24284870599 0x9d413b88050543 0x596027885d02ca) (w 0x59442d89df0251 0x2bb4241818c8253 0x1ec41588e910be 0x596027885d11c2)))) (q (q (q (w 0x9840b5898d14bd 0x17fc2ea81ab059e 0x1c4438a813911e2 0x277c42d823f06a2) (w 0x20ac027885d02ca 0x63c402817b00f6 0x63c40282750252 0x1ee027885d0252)) (q (w 0x4a6027827510b9 0x20140c782770541 0x4a6027885d0252 0x6aa09cc4850511) (w 0x297c11f82b108ce 0x4e40bd818f100a 0x17fc0ff87ef04fa 0xd44388871511e2))) (q (q (w 0x2e9c241885b090e 0x13c42e8129059e 0x2dc359883a82cb 0xd14424844904d2) (w 0x13c42e812900f6 0x1764477418d82ca 0x25f408d81b88357 0x17fc04b838d0612)) (q (w 0x1c4c38a88f10d96 0x216c1a8823f0e22 0x1ec22487590356 0x5ec0b281290b56) (w 0x1fbc0a5818f100a 0x120204bc18d04fa 0x1c5436585ff0422 0xd4411f89070e26))))) (q (q (q (q (w 0x52c04b8ba710b6 0x20140c6827d0fde 0x1ec2248759031e 0x25e027885d0252) (w 0x29e41c883e30191 0x1acc1fb83fb0742 0x42442c89131222 0x120c3858709016e)) (q (w 0x2e9c42d835104de 0xd1442484490936 0x13c42e812900f6 0x1ee076809702ca) (w 0x296a04bc34706d9 0xc2084c9070526 0x20ac0f48b0b17ae 0x4a619181f48063))) (q (q (w 0x1c2c48987590922 0x13c42e85950e12 0x59413180c682cb 0x1c243ac81b90072) (w 0x10fc2ca870b1226 0x16dc271883b0876 0x13c42e885f0562 0xc4091807482cb)) (q (w 0x17640b282b303ee 0x217443085b70b6a 0xdbc42f82b1009e 0x5ac31c89c08063) (w 0x9d440c88051296 0xac41b7885f0062 0x4a2018c04f10ba 0x1252091c0a1018e)))) (q (q (q (w 0x48c1f581070006 0x20ac42d81690c76 0x1d6421f87cb131e 0x19a4489870909c6) (w 0x9c441d85910e16 0x13c42e836f10be 0x2214205412990c2 0x5ec0c58ba502cb)) (q (w 0x62e07887db0196 0xc0a094c0310251 0x23320c6c14706ba 0xe40418b15042a) (w 0x7a6180892315e6 0x29fc46684491445 0x9a413380b702f6 0x231c0c681e9059e))) (q (q (w 0x13c42e843b0eb2 0x4320f4c07b10ae 0xe840a38149042a 0x233418183011246) (w 0x75c0bd82cf02c2 0x215c0f488490fb6 0x10ec3ac807b04fa 0x2aa0f4c04f10ba)) (q (w 0x2ae032828b0c4a 0xc443081e91031 0x1c2448887111142 0x20ec2c887150bfe) (w 0x7a6094804f10ba 0x7fe16781d71031 0x20ac40c82e503ad 0xc0c49180ff053e)))))) (q (q (q (q (q (w 0x162c334875903fe 0x4a40f480f107be 0x164438587150bfe 0x20ec018804f10ba) (w 0x2c4b940f190c2 0x13ec27b885f10b6 0x218407884e30706 0x21240c5824a81e3)) (q (w 0x228438588870cda 0x13c42e85910e22 0x1ec42b827d1076 0x8f409540ff90c2) (w 0x2b421f80390112 0x162c126824f0246 0x2284110827d01fe 0x1bdc5d3885b05f2))) (q (q (w 0x124419183250e22 0x217c430807b10ae 0x1c542ff8819087a 0x164438589130e12) (w 0x217441d803101e2 0xc1207fc759009e 0x15c4044847f06ba 0x9b4127823d015a)) (q (w 0x2124063866d087e 0x9d440280f30316 0xbe4192832301fe 0x216c24889c10442) (w 0x206403d8ba710ae 0x1c2c48988610eb2 0x244438888a10dee 0x164438a85ff0e12)))) (q (q (q (w 0x2174078843d10be 0x2b6018883b009e 0x217413886e904ad 0x5c13440ff809e) (w 0x9f417280c31262 0x17641068074802f 0x95c059816b0b6a 0x1d6027885d04b2)) (q (w 0x3140e581710c25 0x87c167814903de 0x27b452f83090256 0x21743ac823f0bd2) (w 0x2e9c42d40b3809e 0x1d414388050166 0x2b441582c301fe 0x1c5442f86f70bfe))) (q (q (w 0x164421e870b0e22 0x20ec430803101e2 0x2172018c04f10ba 0x9b203ac04f1382) (w 0x55c04c843f003e 0xc9419183eb0cda 0x97405280dd0922 0x1d6403a816b12fa)) (q (w 0x1c2c489814b04ee 0x1c542ff8713121e 0x217401887ef0bce 0x1d631c883b009e) (w 0x128408c80a902f1 0x99c05b817b01ba 0x8f4402827b04d2 0x215c5d3885b14b6))))) (q (q (q (q (w 0xb3c169881900f6 0xc0c41583830426 0xac4161800b0612 0x9dc430875900ea) (w 0x243c38888a10296 0x1c542ff87130d96 0x217401887ef0bce 0xc6076883b009e)) (q (w 0xb5446f8a8d0f2d 0xb6c1c8803880eb 0x235c2ff89d7060e 0x1c2c38487151226) (w 0x1d6422d847d0b2a 0x1d415a82b305aa 0xb5447e804f10ba 0x1d6027885d0062))) (q (q (w 0x64c39a88ed015d 0x18c0f58a2c80f7 0xb540cb82fd0c7a 0x2c061817e8153) (w 0xcb42508856815b 0x1f6c205892702f6 0x1e5c2248a410196 0x1c4438488a111ae)) (q (w 0x20143f782790b72 0x1d413a82771032 0x1d6018804f10ba 0xb0c2da850f0bc5) (w 0x20ac01885b9009e 0x2064076827d00ea 0x7cc33785fc815f 0x17fc183830305b6)))) (q (q (q (w 0x9dc2d585950e2a 0x2ce0a5804f10ba 0x17fc183821500a1 0x165454687150572) (w 0x217413b80310eb2 0x217a062c14b009e 0x17042df80c50166 0x17dc05787ef00ea)) (q (w 0x33c12c40b38062 0x9ec0678036818b 0xb0c40c80af018a 0x1d441588f903de) (w 0xde46b80b3059e 0x144221838d0071 0x17fc48d82830106 0x165438987150d96))) (q (q (w 0x2cc16b803710be 0xc43ac88d70bee 0x52c027885d04ee 0x9dc46580af0fde) (w 0x13c42e80af0fde 0x34445c826e8063 0x120c243848500e6 0x5640038980806f)) (q (w 0x18c26a404f8306 0x196216806480a3 0x114422683910219 0x1ce053836b083a) (w 0x6743008299049e 0x3ac18182b500ca 0x19ac48987090296 0x7ec38a85ff0e16))))))) (q (q (q (q (q (q (w 0x1cc03240758e22 0x196385866b1226 0xba2039c47d0839 0x192057c36b06ce) (w 0x2bc0398307046e 0x19ac15a82930532 0x7ec38a85ff0e16 0x21f2032c24f0e22)) (q (w 0x6f44194073807e 0x2ce190839e815f 0x3160a382d90605 0x20f200ec01d0381) (w 0x1bdc2aa40dd8692 0x2edc14d872f040e 0x2bbc01f803d1162 0x141b740f1809a))) (q (q (w 0x43619381d481ff 0x1340af822f0301 0xadc56780731332 0x1c6416782d50562) (w 0x740de858f16d2 0x39c0404119847e 0xc2040c005061e 0x2002073c0810856)) (q (w 0x175c01f806f0482 0x1fac1a7827f0716 0x740de84b701ce 0x4542ad80810062) (w 0x3b457780810062 0x10b4176406f8102 0x9fc1cc8b5a8103 0x2cd404d40e780de)))) (q (q (q (w 0x210204dc72d0d6e 0xc4215883d126a 0x26c05b86d502f6 0x2904168872d1366) (w 0x2d6c57385d7007e 0xc40768aef01ce 0xd3c00e806f0056 0x8140cd88408137)) (q (w 0x20e4577803f07e6 0xe6441f80ed0bae 0x105c04d806f15ce 0x462073c34f04fe) (w 0x210427285e913b6 0x20040768aef007a 0x26c037883f0fd6 0x39e20b834f01ce))) (q (q (w 0x39a08ac06f0055 0x39e08a80310856 0x1bc073802b01ad 0x39e002803081af) (w 0x175c01f844f0dad 0x6f40228a2b1002 0x26c01e8209003a 0xc406b8ba1035e)) (q (w 0x3f201ec06f0056 0x1adc05b82cf152a 0x5ec39688bd159e 0xd3c11980f11162) (w 0x1342eb803f089e 0xac018803d087a 0x6bc04d8209003a 0x7606b806f1742))))) (q (q (q (q (w 0x1bc00e8aef0031 0x7607c80808033 0x2d2015c34500ad 0x1ac377403d8032) (w 0x11600c85e4807f 0x13600c8b6f1041 0x2fc19980c10c5d 0x1be50b801e80af)) (q (w 0x2060028a6f01d9 0x26e2fb81630105 0x219a05ac0190989 0x643fb40bf8032) (w 0x35e00c88428183 0x21ea076c01910a1 0x6443a40f18032 0x3f600c882081f3))) (q (q (w 0x105208ac01910dd 0x642f141198032 0x4a600c87688247 0x2fba095c0191019) (w 0x6453d415f8032 0x5e600c874682e3 0xbca025c0190095 0x6418a417f8032)) (q (w 0x6600c80228303 0x22da011c0d104dd 0x2fc08a8a2118c2 0x284a0c5cc1301f2) (w 0x63c1a68b671642 0x65e21480308327 0x64a0cdc4210061 0x9220c9c0470976)))) (q (q (q (w 0x2db408a419d8196 0x676140819c835f 0x50a09bc4bb026d 0x9f405641438976) (w 0x6f62c880f0815b 0xa2a012c02504d9 0xc340644027804e 0x1600280168193)) (q (w 0x6ea00bc5d90695 0xb1c07841bb8b56 0x49e00381268383 0xc20e6c5210399) (w 0x11a401841e986ee 0x7be1bd803083d7 0xc20f9c46d0061 0xde401841038206))) (q (q (w 0x42e085803083ff 0xc2102c4230061 0x105c0884031884e 0x81e20b837e8223) (w 0xcc2000c4e70001 0x11540e642098bb2 0x1f6c11681d6839b 0x14541658058841b)) (q (w 0x120c1128b4500c2 0x142c5e9405984f6 0x964170822500b2 0x121415f80110406) (w 0x9ac1338b53027e 0xcec3844059890e 0x2c545d7413f8e16 0x176404283528407)))))) (q (q (q (q (q (w 0x84611b8028810b 0x9f462f824901c9 0x2102072c487090a 0x10ac07342139456) (w 0x6ac109c213042b 0x120450680508357 0x13bc276814b0862 0x213c0e487f507c2)) (q (w 0x6aa028c02110da 0x3e20d5c1bf0906 0x912110c11509ca 0x8242ec80170026) (w 0x58417582210027 0xd1419f401789c6 0x85c09c420982c2 0x241c3f9804304fa))) (q (q (w 0x249c243880904ea 0x2cac03180b70c06 0x1c2447889110862 0x13dc5b585910e22) (w 0x82416780e709f2 0x6fc2728761002e 0xc02031c1ab0906 0x1d44d88b2b0422)) (q (w 0x93403289110bfe 0x9d43848715049e 0x4dc40585910e86 0x1d94427883107c2) (w 0x5c104806310da 0xbac17283a10026 0x6fc0d582cf02c2 0x4e24184e301ce)))) (q (q (q (w 0x90c07380850249 0xcf420540178102 0x584245848901a2 0x662031c2010baa) (w 0x34c134827b0916 0x18c15385c9167a 0x241c40440638472 0x27a032c4e50fe6)) (q (w 0x1fd203ac77b09ca 0x2160d7827709ca 0x8e2069c0630425 0x34a022cbe5008a) (w 0x28a069c0170026 0x17408885b704a6 0x89c57184e1040e 0x1224068833704de))) (q (q (w 0x1f4073854f0916 0x1e61758b8300f2 0x2c1cf80751465 0x1c4c36585b709c6) (w 0x88463284e30b32 0x644246831f0632 0x52005c449041a 0x2c13783ff0802)) (q (w 0x2e0c02480b50baa 0x11403c820d05d6 0x91c2b7400b89c6 0x8fc37b85ff0612) (w 0x202441787110e2a 0x139403285930ec2 0x134a00ac22100ea 0xb4c14a82b50546))))) (q (q (q (q (w 0x3840d383070612 0x1c54370890f0bfe 0x2334277870b0e26 0x20c4405814b0b32) (w 0x21b43b287f510ca 0x2b8c13880b7002a 0x8bc1158b7704de 0x1e4110800b0a2e)) (q (w 0xbac1068b83008a 0x138c07380d3041e 0x142005c013002e 0x1c4c488890f0d96) (w 0x88413b85e70e12 0x31c00e40158fea 0xb9424f88310992 0x2dc135826902f6))) (q (q (w 0x24440178b2b0666 0x1c2413e866b1142 0x164400a870b0e22 0x21941f084ed09de) (w 0x21b43b2884f0392 0x884005801301ce 0x10c4097801c802b 0x20bc04c8333018e)) (q (w 0x13e427b866d10c6 0x19ac22583e109ca 0xe84488802f1656 0x2504134816105ca) (w 0x1c244888b2b016e 0x164400bc0e70e16 0x166200ec22104fa 0x2e2022c221010a)))) (q (q (q (w 0x1fcc0988a0d0666 0x13dc032807510c6 0xbc01084e509f2 0x1b2c138827b1656) (w 0x5c4508911121e 0x11438887090e26 0x545b583e1003a 0x4c00580e70442)) (q (w 0x8845d38178802b 0x7602a80ae802f 0x12140f5810b0275 0x11601b8487172e) (w 0x3b2024c2730255 0x3440fc4051952a 0x12c185848700ab 0x2404224817f0a66))) (q (q (w 0xb543cb89d70bee 0x121c242805480cb 0x1d6224817f00ab 0xac44da82710141) (w 0x30421f80270b6e 0x1cc126824f0b16 0x1cac39985ff01ca 0x3f4127807300ca)) (q (w 0x32c0284065849a 0x1cc13e80ef016e 0x1234195804880a3 0xac418580a5136a) (w 0x9c2db809507de 0x144060843f0072 0x1cc00c80bf0252 0x4ac195848c8093)))))))) (q (q (q (q (q (q (w 0xfbc578830b014a 0xe4013825b012a 0x116421f80bf0252 0x26cc2ff804908b6) (w 0x1cb439986af0d6e 0x3f4127858b13ae 0x1260398019049a 0x252028c11500ca)) (q (w 0x10fc01c85b70036 0xf74395866905aa 0x4a44618a2107be 0x13b402880bf00e6) (w 0x13bc00b80d709c6 0x292200dc179022a 0x19603980ed07b2 0x1f6c0658a0b00f5))) (q (q (w 0x1ee13e81d7041a 0x6541328a0b03f1 0x7cc0f5801080fb 0x19ec07b80de810b) (w 0xac412989b50146 0x2140ca826b0b6e 0x121c24280d103f2 0x1ec06082730856)) (q (w 0xb5414884e30256 0x2e4c493407b80e6 0x6c07e806500f6 0x5e400b80d700a2) (w 0x138c08a84ed09de 0x19603a80fc8037 0xa744c082b50669 0x7440e9804a80f7)))) (q (q (q (w 0x19a437083df00f6 0x1cb439586611502 0x19405f8019166e 0x14408a812905aa) (w 0x1cc22c845b089e 0x13bc27684e30036 0x35c08a801702f2 0x17dc0e285be802f)) (q (w 0x5e400b801c8037 0x260418889aa802f 0x76044868509a6 0x96412e827b0d29) (w 0xb0c57188f9019e 0x1461b2819a8097 0x1ee46b808f0135 0x43204dc1c7166d))) (q (q (w 0x5fc47b40a38432 0x31c0fa40a581da 0x26e396809a816b 0xc205cc3db0335) (w 0x2540b440d38206 0x37e0f4819a812b 0x3be244848b0215 0x1344266853106d9)) (q (w 0x8144548a8681ef 0x16c42da820b0336 0x4d4096410d91ce 0x49628681228223) (w 0x1ffa096c2751021 0x4be13a88030ae6 0xb0c3e581250b69 0x18e03c8062824b))))) (q (q (q (q (w 0x2812038c0711051 0x2b8c0d040798246 0x15c43fa4131859e 0x7c44be847f0296) (w 0x20c209bc431004a 0x1fa209cc87905aa 0x2c8c0a581490152 0x8418083030712)) (q (w 0x19a446b890f0bfe 0x1c2c38487130e2a 0x2a60ab80248043 0x64a051c0a3116d) (w 0x3bc018413b8502 0x2e2c205416183d2 0x121417082e301a2 0x60201bc487006e))) (q (q (w 0x4d405141798436 0x182455b851b0116 0x28e0eb804a8117 0x14e20c0c89518c5) (w 0x10dc090403f807e 0x164c38a85ff0866 0x3d40b4856a8243 0x6465b5884e81eb)) (q (w 0x20720c9c31d0919 0x3f20cac2cf0146 0x1fa20ccc2cf0146 0x6863af89d70276) (w 0x60a0d3cb550b21 0x18b4181415b82b6 0x44c01341ab860e 0x44e271850d0922)))) (q (q (q (w 0x44416f821f02f1 0x21045e288388223 0xe20bcc03d107e 0x1ee22a84ef00f6) (w 0x4920e3c2c30b65 0x49609181c7141e 0x1c20e1c1c90385 0xf461381c30c66)) (q (w 0xe540c04071912a 0xacc0d480d48303 0xc1c0d580e1056a 0x1fd404f8277136a) (w 0x100c205840f016e 0x244c48785ff0682 0x1d9438587130e2a 0x6c22486630a66))) (q (q (w 0x235c2fb85c10b7e 0x4e441885910e12 0x6e01e807110da 0x57c04fca9d0199) (w 0x146c30489d7089e 0x17dc17380890d0a 0x20bc090810c81ab 0x22406a8761182e)) (q (w 0x1b8429385f705ce 0x146c0d040e18e16 0x20740ce81ae821b 0x9dc13a8251021a) (w 0x1c4091859101c2 0x49400d803d0302 0x75c3f4401b912a 0x275c3af82cf04ee)))))) (q (q (q (q (q (w 0x149c28d8ab701aa 0x207c16780a281ab 0x219426b85bf109e 0x235c4eb886d1062) (w 0x22a070cc130e12 0x2f1c0c8849f0f66 0x244c48a80fb0c66 0x228437b870b0dc2)) (q (w 0x1c2446b89d70e22 0x10fc0e6408b9826 0x15aa086c84d10c6 0x18cc045819105f6) (w 0x304c0bc810d0b7e 0x235c38886f71216 0x1c2c489893f0e12 0x22e01e801b01c2))) (q (q (w 0x1b84489809f1311 0xb9c29380890d0a 0x1c2446b870b0bee 0x27c0ca8c5a813f) (w 0x22c38488d7143e 0xf400d8c1301c2 0x27c06a882e813f 0x304c4eb80e10116)) (q (w 0x1c2c370803d0036 0x6e2c8870911ae 0x34461582e105ed 0x63c24284af006e) (w 0x22e1a084bb090e 0x22c095819905fd 0x45431980ed01fa 0x22e00d80f9007a)))) (q (q (q (w 0x22c05780750b85 0x6c01e807701fa 0x19b404c802680eb 0x3b41ec81b5087e) (w 0x10fc013408b81ae 0x55424284870126 0x35c248849301f6 0x1b4c37b86e1099a)) (q (w 0x1d4396872b0e5e 0x45403b801701f2 0x22a03ac03d0036 0x2b043958159047a) (w 0x135c2fc818b0f26 0x5c07c80ed02fe 0x2ba045c115017e 0x316c4eb80938332))) (q (q (w 0x6c03a808b00ee 0x1edc349409f807a 0x2f6c07d81550282 0x124424989cd099a) (w 0x1b4c4d986e10dee 0x27c396872b0e5e 0x3e40d2808b07e2 0x2fc01e8077002e)) (q (w 0x1e400d811500ea 0x143408189a08037 0x1d624387cb0586 0x3a427789830925) (w 0x1c5448985ff00ef 0x20e403cc5950e16 0x2242dd84550eaa 0x22e22c845b0a66))))) (q (w 0x27e0bb835516ad 0x5dc06ac0e50095 0x1c2446b85bf059e 0x115404f85950116) (w 0x11543aa80788117 0x1164299808905aa 0x9f88b6 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4686036011203685081191),(1,777511577262185825676904652828),(2,1148521271623344281),(4,1842008533760098308),(5,140202162446445),(6,968378385838825631),(7,107598382784731776127565842),(8,13825851550),(9,140203236188269),(10,1148549862079783021),(11,15704457325),(12,1053968765165699183),(13,17047724272),(14,492788352830468668895249913766291731464222),(15,2804202359321729925138),(16,7647097350337295550652178883903544),(17,7932973754488703991970),(18,2804103279580172009500),(19,3136257265096450080786),(20,2877899257575834312722),(21,140203236450487),(22,32705069070835729072779648942522450199650622390276),(23,188022595969094),(24,13557252186),(25,14353287334229856444462),(26,15503909017),(27,1040453574143205559),(28,1747438439814627332),(29,8855491066420986871864),(30,17047617662),(31,33854018603831621241389086),(32,927844889882189994),(33,17716936713),(34,70730683811596246573310042),(36,345768926414268268761111191335783528554540),(37,1139515171880231064),(38,12215058489),(39,60154260732378640807988774637947650087),(40,14898905163),(41,1842014031989407748),(42,127008492937399),(43,2089303612202645521712263934918660),(44,1085494516138827942),(45,84635064150061134695833608),(48,13691617436),(49,77078356115912627033137335),(50,15503130719),(51,1823999633479925764),(52,222656339492894),(53,224855362748446),(54,968374536541331609),(55,6936816843473197728969946137067538),(56,9372026982012244410489),(57,17046683768),(58,9335137997465593536602),(59,973128477082652737134907555844),(60,118781426371135047660404740),(61,8376949636025294951268710671941636),(62,76775312909669942135546023),(63,38387342839918694645800982),(64,17114734827),(65,213860246470686),(66,122609976328282),(67,217708537167902),(68,215509513912350),(69,626467483240533870438911926367),(70,210015244574767),(71,1860056470931521615),(72,17046683739),(73,1139528911278301242),(74,34156176091577611851022340),(75,222852783929093840212819329028),(77,69787045954245099477025600059384102916),(78,9372031483960523825278),(79,4340750128525537659778824843780152),(80,1878102205388177476),(81,1139528915976937655),(82,64682217362868169142345778),(83,1787965338231652356),(84,2804134806976788209692),(85,462804125310120418610815963883814187581444),(86,1139522868193075353),(87,12483231802),(88,106663500816533),(89,1062963875027697733),(90,124835942824950861052469252),(92,122059347370067),(94,164715443125929957392687251334259487727620),(95,15436021862),(96,10201530392),(97,103366375219353),(98,1441221703773913119),(99,227054654545955),(100,3763514136291501989957),(102,1630372891680661578),(103,10403119253),(104,968380584794800279),(105,111063225049178),(106,1139537712069959863),(107,983124),(109,111230473644515311555035244),(110,12618608891987896352790),(111,129207516110938),(113,108202661236107751830339614),(114,15503646873),(115,2089050),(116,216059739471876),(117,1441184319506030617),(118,14362280022),(119,129205166891098),(120,16912449656),(121,118209782292633),(122,7870486084241975203505903931457540),(123,7343049355335212795869379200303146),(126,1491064),(127,2089085),(128,14967029935),(130,208922914275453),(131,1751946989861617668),(132,96718530190175368596758553),(133,873801142919979098),(135,208919692550252),(136,56829649121334983535621028581499945016),(137,881489781421679424395364548626),(138,15704457322),(139,1000352269940497351730329354269),(140,14564376728),(142,66528037658703),(143,105016045363355),(147,13209336986885182267427),(148,983045),(149,11275272232),(150,1144006672785547321),(151,7896044225445879554105),(152,1144053405788225599),(153,1144042963648503813),(155,500948818095607486145702011093647209308194),(157,1080990916444233881),(159,7646740800030267676188003130376196),(161,140203236188329),(162,58488303677168211638101258672267272196),(166,1044953874094686360),(167,842274297670394025),(173,1324086331080769575),(176,129206375112794),(177,210015244501039),(178,13208868674100882366502),(180,1747458785141817348),(183,1540287703248707663),(184,1896133098920910898),(185,1315075283132653602),(187,14362787935),(190,255041944849009797557095907332),(191,14362280031),(193,1324083581899038754),(194,732949363068074816991870132232),(195,1765463285496799278),(196,14362329171),(198,103374963885117869402816543),(201,128658297118882),(202,9335106461819888025663),(203,122059347935322),(205,14899822682),(206,1040449723704877209),(209,9372081028507381481530),(211,69827109437499),(213,792373507637284014229966618656),(214,572004987136688190),(215,128653061865529),(216,968378385838825625),(217,89470250784581447735083032),(219,2089142),(220,37479504587904174327562244),(221,208922913775676),(222,25234997372),(223,2089212),(224,9372081028500267262014),(226,1751970081485447198),(235,118210252169369),(236,8707921659766834151599),(238,3136320315491635994658),(239,1058448729051619482),(240,233659576410150),(241,132507192058014),(242,118210789105823),(243,16980476108),(244,129206375243866),(245,122609976598618),(247,129206509461594),(249,122609976205402),(250,124835942824942064489480196),(253,1914088669464338473),(254,1720444883556589615),(255,113813078171738),(257,108210667253658274253701167),(258,14899429466),(262,118209782341785),(266,2089045),(270,196819494158383),(273,9372081028507381202968),(276,103366643802266),(280,131405465510039),(282,132507192090782),(285,307042983687591149205452980228),(289,15704498285),(293,8486470648993630453913),(298,1751948089373245444),(301,3136297798593279148036),(305,195720318197843),(322,1373639670742876164),(326,7748194943147796437575462155436036),(327,1441218405373247533),(338,53171635038373114295630696966674153476),(340,69293758047160790948467845551450456068),(343,1860056470931546191),(350,229260523446379),(352,210015244632111),(354,4464535452037144952888),(356,138548666662945),(366,210015244214303),(371,210015244656687),(375,181974409265182),(376,15238064573652946378846),(393,1486240109874995269),(395,193522569969695),(397,210015244476447),(404,1720571878760570959),(412,115457101750639501997621278),(417,109417084915129651878133802),(427,544982289659494429),(428,9372081028507380973679),(429,999917328065290399),(440,25502392365),(454,193520355352608),(456,2916429),(486,202317723713613),(487,1513271052884099148),(508,14362320982),(561,25233924137),(588,23891640325),(619,1720444883825385559),(647,1139543209426747545),(659,210015244656719),(702,2064566),(703,16913399920),(707,195721459228708),(723,8120729636),(755,25233924121),(763,25636626463),(767,3547457),(768,27716632626),(770,3252489),(772,1720444884228071518),(788,3186967),(795,1720444883556876335),(797,3186971),(807,3252519),(812,3186987),(813,3219755),(816,28253503538),(820,3416379),(822,27985068082),(826,896368328881503669739649089605),(834,3219787),(835,139104396075212),(837,8388976681),(840,3187015),(845,3187019),(851,15436062822),(857,4464535452037144838166),(859,3449175),(861,1441211807900737568),(864,210015244443679),(868,8892375591354784841864),(869,3514721),(873,3449189),(874,100616656699542),(880,3416427),(891,3481969),(907,195720317870121),(923,66524614721561),(927,14094393462682865885246),(929,8120844338),(930,572023680311025726),(939,139104127639708),(943,1720477324451766382),(955,1720571878760570927),(971,210015244501051),(973,1720477324451766366),(981,8560226107788530876568),(991,1144052859925217364),(997,16980476091),(1001,210015244574799),(1005,118209782268057),(1089,100066833408057),(1098,3137657),(1104,3481959),(1109,12618716999275512823830),(1114,12617678885),(1119,113262516822174),(1123,13209409044479287640143),(1126,544996034964029478),(1130,66527836299334),(1131,3383679),(1134,3416405),(1140,3416445),(1144,3481897),(1153,1144036913717887150),(1157,3449209),(1159,3514649),(1160,3383639),(1161,3416421),(1162,572023680512278584),(1165,1720568580225490976),(1171,127005875314838),(1172,69827109437502),(1175,210015244443710),(1177,572013783364026447),(1181,186931338715141),(1183,2916357),(1193,69827109306430),(1214,1441182670104338464),(1216,896368328881499156793367478314),(1220,195720653922372),(1231,195720251088973),(1235,8634112146777865838632),(1242,11806488197316097802265),(1243,210015244476475),(1246,66527701696548),(1248,8121057316),(1253,16980475965),(1256,963872583362273338),(1258,572023680311025758),(1259,210015244632123),(1275,102265051635863),(1282,17181941995),(1285,1144036913717919918),(1296,1720444883825385566),(1317,195720250761257),(1334,27985420365),(1338,1720444883825049647),(1339,1697925783156621341),(1351,127008022913177),(1354,1540300897388240918),(1365,1540282755446382662),(1369,122060220588185),(1371,1720444884228071486),(1382,1342104577746755623),(1384,13691756731),(1390,14094366441083222614110),(1397,68727597793340),(1401,175926021652509),(1417,9372081028500267327591),(1423,13356478599409598890058),(1425,210015244001311),(1429,188022595969046),(1435,1720444883825385534),(1446,9335137999664885350570),(1455,139101912670395),(1465,12618626906386405867542),(1466,71939794188730202393526444),(1469,1071983719336976550),(1478,127006345191593),(1483,1040449724174753967),(1491,17114833137),(1496,1612347497383321641),(1502,16912957498),(1505,17046683773),(1507,1035945570563047519),(1508,1144052858179518559),(1510,117660227100730),(1512,13135216819544397938756),(1518,139651869827258),(1521,206720401080441),(1525,17047715966),(1541,138552827412563),(1548,1135009369202589759),(1549,1491069),(1556,7010600518156775817371),(1558,16913350762),(1565,16913317990),(1586,92369178271801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2454559 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x9dc0bb80e50fd9 0x27440d38455013e 0x22e22a88390116 0x19445668a4b009d) (w 0x1a400e865b0d0a 0x2cdc04689d7030e 0x1b8445088d7093e 0x1c2c38887091226)) (q (w 0x2f1c295859111aa 0x116422a884d0116 0x1d2403b408b88b6 0x1c2c38a89130bfe) (w 0x22402a88150b2a 0xd402640778a66 0x15440e805500ee 0x116c22c84490b76))) (q (q (w 0x22543af40778116 0x1dc00d807500aa 0x209a03bc08b0892 0x1d1416782d50146) (w 0x27e41f883d102a 0x3a2070c52b1035 0x38440e40f9851e 0x1b40c9840a81c3)) (q (w 0x9d43f889a70196 0x14cc044807904ee 0x5ec0b2406d8a56 0x3e203cc7db0196) (w 0x22842ff8079035e 0x164404487110e2a 0x38403688630a6e 0x116422481330b76)))) (q (q (q (w 0x228400e406d88b6 0x72c38587110dc2 0xb5c40d81310b22 0x2b32065c929103a) (w 0x2284027801d1496 0x1c4446689130dc2 0x1a8c2c882770e16 0x20bc3f486510cba)) (q (w 0x75c034806b105a 0xb3c16a82d70146 0x27c03680cb1252 0x116422d80770116) (w 0xb3c06a401d889e 0x1e5c4978827009f 0x20e440a870911ae 0xb3c022406b8b22))) (q (q (w 0x1b63cb85c1104e 0x118c3f5819d1001 0x1b4396890b0bce 0x1ae00e881500d6) (w 0xa40a583390901 0x19b421d80298132 0x6c03a879a80db 0x1de2c8870911ae)) (q (w 0x10ec03d87170071 0x3543ff8829179a 0xb3c0e2893b171a 0x244c2e085bd0bee) (w 0x10fc38488d70f2e 0xfa03dc70b11ba 0x16f40b185f7055e 0x158403d884d11ae))))) (q (q (q (q (w 0x74384849b0036 0x1545cb8084807f 0x742e082cf00f7 0x1dc38488d7007e) (w 0xfe2c8801d00d6 0x1ae41f89d51079 0x1de2c882f10e11 0x212c06e83d900d9)) (q (w 0x28842fb81631222 0x28c46b85bd0a62 0x235c38585c1059e 0x1b638986cb0e12) (w 0xa62fb80290cd9 0xa2045c1b90319 0xf640b780298876 0x2444385884d16e6))) (q (q (w 0x218c31b87130d96 0x1ac03b8add00da 0x7401f801b0ac2 0x170204fc70911ae) (w 0x1dc56e806d032a 0xfc00d856100d6 0x27c38488d7003a 0xa3c0dc8302807f)) (q (w 0xfe01f859080d7 0x20f441380d51029 0x28843cb85c1059e 0x1b6215870911ae) (w 0x74036842b107d 0x1cda00ec591007e 0x143a01fc14b054a 0x74412406d850e)))) (q (q (q (w 0xb3c579803e80ef 0x17fc2d5829101aa 0x3ac12d403f8e2a 0x1dc401f883703f6) (w 0x1c542ff8711108e 0x32e07287fa813f 0x2744cf8811013e 0x115c3858913108e)) (q (w 0x4b402a885508a6 0x21cc00d8077013a 0x32a03bc449003a 0x211c21d8771007e) (w 0xe41018082807f 0x4441478af30372 0x244438888a10ee2 0x267c38a85ff0e12))) (q (q (w 0x27e385891310d6 0x744297869f1301 0x29e199817d014e 0x38c0448a4b01d1) (w 0x93c12680a7043a 0x1c4445086e11226 0x24440b7870b0cda 0x1b43fd40a78e12)) (q (w 0x16ac04f812d04ee 0x2444435816f0036 0x27e41b88470e12 0x62442a8457014e) (w 0x32e423886b0ee2 0x356277897d0925 0xa4405182cf00d5 0x73c268406b8b56)))))) (q (q (q (q (q (w 0x66c013836509de 0x93412786e10142 0x59c08f8c288147 0x8142db848d0596) (w 0xe408980b50616 0x28c13d88111496 0x1ac41b824f049a 0x1e43fd814b087e)) (q (w 0x1c243b8866d104a 0x1c542ff87111142 0x21cc435899f0892 0x28e3858913108e) (w 0x17fc385891301a9 0x1e441240b58e2a 0xc7c05c40dd8ff6 0xe40838151091a))) (q (q (w 0x267c2248771087e 0x28c3858913108e 0x52c05a80cb0036 0x37400e887300ee) (w 0x21ac22487111142 0x7443980770196 0x28c13b80dc8147 0x21ac22487111142)) (q (w 0x7443980770196 0xfe01f882480ef 0x2ec075832f0105 0x292c01c80ab03ea) (w 0x934412809d1022 0xb1404c803f106e 0x62442a866d0d66 0x17fc46e87090ee2)))) (q (q (q (w 0x21cc4cf843f0e2a 0xfe3858913108e 0x292c01081131395 0x27403d8811059e) (w 0x19b4063824f104a 0x211c439899f0e12 0x1d441b870b1226 0x18ec15880028043)) (q (w 0x138c01c81dd0b6e 0x169c248897d003e 0x841ee83df07d6 0x19a43b880d90296) (w 0x267c21f87150bfe 0x1c2c489884710e6 0x7e01f8075106e 0x1fea001c9cb0005))) (q (q (w 0x7401f801f006a 0x27a00fc01b00ee 0x22c01640218176 0x1fec03688111496) (w 0x6c2d582910042 0x1c4445088f10ee2 0x267c21f87150bfe 0x24440b7870b1226)) (q (w 0xccc35980990e12 0x864358847058a 0x51c05d80b50155 0x8441b80a7018e) (w 0x215433686b30132 0x237438487710312 0x211c435899f087e 0x2092010c70b1226))))) (q (q (q (q (w 0x1c542ff877100d6 0x244c423899f087e 0xeac269402d8e16 0x14b409388d503aa) (w 0xe404186590d22 0x1b44088a4b1762 0xb40a3814b0ff6 0x1c4445086e10ee2)) (q (w 0x244c423899f087e 0xb614883f10e16 0xc0c0d482d300b5 0x169c0b982b10612) (w 0x9c31486470b6e 0x2d401c80670226 0x1c542ff890f0296 0x244c4cf8713087e))) (q (q (w 0x83404240278e16 0x1fec02dc079007f 0x31c1278825004e 0x1c2438587710cda) (w 0x9e1f887111142 0x18ec08384e30005 0xfac01c84910b4e 0x10fc334814b016a)) (q (w 0xe3858913133e 0xc3fd805b1049 0x840168837004e 0x1dc400d801f10d6) (w 0x1dc38888a110e6 0x1b22001c01d108e 0xc8419684c1008e 0x62442a80a11556)))) (q (q (q (w 0x274056886b00b6 0x4b413b87fb104a 0x1c2c423801b04e2 0x1c2448887111142) (w 0x1dc00e8003003f 0x164400e88470856 0x170402780ae8007 0x19200ec0fd0f2e)) (q (w 0x4640a640218006 0x3f449384b301ca 0x2a5455580b7065a 0x6c00e872d0d6e) (w 0x9e076807301ae 0xa5c0a285310999 0x9c409589b503f6 0x344107826b0daa))) (q (q (w 0x1214042807d0182 0x10fc02a807b006a 0x1b2c2ff843b01fa 0x1ccc05786610dc2) (w 0x1cb4395872f0e62 0x158400e8075090e 0x9c03980d70252 0x6c00b81150042)) (q (w 0xd04257401d8006 0x7cc45f81e30966 0x3f402a807b03d6 0x741ec80ed0036) (w 0x25a00ec00301ae 0x1334265833302ba 0x1adc370843b1556 0x24cc04c872d0e56))))))) (q (q (q (q (q (q (w 0x5fc052807f09ae 0x16fa010c12901da 0x9e03989d70126 0x122016c2c30081) (w 0x2bc12781cf0226 0x3f40cd81eb005a 0x5740e5843b0da6 0xd943968661099a)) (q (w 0x9c39586e10996 0x6406b80bf0042 0x45400d8017003a 0x2e2010c00300e6) (w 0x7b40ee402d8892 0x3c1f5849702aa 0x52c016843f071a 0x1b4c1ef83dd0182))) (q (q (w 0x133439886cb0e5a 0x1cac37084cb06ca 0x842c580a5004e 0x7400c80bf01ae) (w 0xc0398115002e 0x8340428ab2801f 0x35c2c580a5001e 0x2fc039802101fa)) (q (w 0x3e0018115003a 0x3a00bc42b01ad 0xe00180d70856 0x79a007c5010f95) (w 0x76224801981be 0x6c00180218a02 0x164438488d70f36 0x3e00d8003001e)))) (q (q (q (w 0x9e0a482b50605 0x34a007c00f1049 0x76c008806103de 0x2d7c15582ad05c6) (w 0xb6077816103be 0xc280801d12a5 0x140400c40358036 0x9bc24480d08083)) (q (w 0x2744466817b0916 0x8a023c2cf0b76 0x2d342458101044e 0x6402f81e916ea) (w 0x245428b848903ce 0x40200cc02d0a02 0x12245ba848b0046 0x8e0f381e900be))) (q (q (w 0x20b416780470031 0x6616a802d0906 0x284023c3d50165 0x2b402d81e9179a) (w 0x9d413b87ff0fd2 0x1c44450801904e2 0x120c41685910e16 0xb416a88270a02)) (q (w 0x6c001800f006a 0x8ec02384908033 0x16ac0f3838303d2 0x1dc428084c70ac2) (w 0xb441b8027051e 0x1c542ff870b1226 0x8400f40278b22 0x6400d80030b22))))) (q (q (q (q (w 0x2dd41138b4c803f 0x7a402f802d0046 0xc2011c50103ce 0x7a40118235027a) (w 0xb3c28081e70082 0x6c007801f004e 0x3f4007c0190006 0x6c34380028033)) (q (w 0x93c1268056803f 0x5c41ec81ad07ee 0x2fc06b812901da 0x8e2e0872d0d6e) (w 0x3140608041007e 0x17fc2db82b1136a 0x140401085c10e66 0x1cc01680af05aa))) (q (q (w 0x6c00180190906 0x52c0114021801e 0x1aa41e783170902 0x93c12683330012) (w 0x5c41ec81ad1266 0x2fc06b812901da 0x170439886cb0e5a 0x764134400985aa)) (q (w 0x37c018808513ee 0x1741c181e90012 0x84138801d003e 0x1cc28085610906) (w 0xc00c802d015e 0x209a004c00f0036 0x1c2446b89b70f96 0x6c21585010b22)))) (q (q (q (w 0x2404880090006 0x6dc001c009002e 0xb94002804a8013 0xba002c0030586) (w 0x20f401588390192 0x10c4216813f0a32 0x1c24488875101ce 0x244c4c4811d0b22)) (q (w 0x2c7a007c5910e16 0x3c0c4802b0836 0x209c2c8870b0dc2 0x39c2dc883f1082) (w 0xc5d38215002a 0x252007c009000a 0xccc33680bd049e 0x2cac241883d118e))) (q (q (w 0x21043a88839005e 0x244438888a10e16 0x164438480e7018e 0x209c001800f0102) (w 0x4da00ac009000a 0x30c13887eb0212 0x1d5c336816b04ae 0x2c03189c10b5e)) (q (w 0x281406380150906 0x209c21684311082 0x1c2c0738009000a 0x17fc38886f70e12) (w 0x3c04085910e2a 0x2c445a40058006 0x12244e085af0eae 0x120c245800b00c6)))))) (q (q (q (q (q (w 0xc2dc80050312 0x10ac0078a050012 0x39c00b800301ce 0x112402840038006) (w 0x2452002c609019a 0xa32004c4590a62 0xb04019400b855e 0x29d2007c31b038a)) (q (w 0x4d4177401585ae 0x2adc10c83ad0626 0x2f441a180cd0c12 0x5e001856110e2) (w 0x13f42d681f70925 0x1a415d81168033 0x6e19487770552 0xb6453b82850355))) (q (q (w 0x1c542ff801b1646 0x29b448988e90032 0x1c4445087770e16 0x6e2c9870911ae) (w 0x21400ec1ef032d 0x8622182a8803f 0x203a011c0031069 0xc42940278006)) (q (w 0xbe001887e805b 0x21da018c00310d1 0xc42240338006 0xfe00187f8806b) (w 0x208a020c00301e1 0xc43840478006 0x12e001876c8093 0x3062027c0031155)))) (q (q (q (w 0xc5de40518006 0x17600181bc80af 0x2f2202fc0030afd 0xc61d40618006) (w 0x1960018c2c80c7 0x2c4a033c0030f7d 0xc06d40698006 0x1b6001857c80d7)) (q (w 0xb22039c0031815 0xc0e040758006 0x1ee001822280ef 0xd6203ec00317d5) (w 0xc0df407f8006 0xe00181a28103 0x1840398029009d 0xb8c00640298fa6))) (q (q (w 0x110c16e82a8801b 0x235c38888a100ae 0x43c027c4fd0e12 0x1a9c03e870b11d2) (w 0x164c3858913127e 0x22402880f880af 0x17fc0fe82dd0fa6 0x1644384871511ae)) (q (w 0xc4011802f006a 0x1d4202bc0570096 0x10ac01a40899276 0x22c07f80568117) (w 0x1faa02bc05701ce 0x23a40824091887a 0x15c24185950e16 0x63c13d80588127))))) (q (q (q (q (w 0x2e1b8800a80b3 0x2561a08a8f0f55 0x11a04bc06112a5 0x1e5c224806100aa) (w 0x15c2ca870911ae 0x156049802f0046 0x2661a081f306b5 0x112c218838f00dd)) (q (w 0x12443368493049e 0x244c0a180270026 0xac073802d07c2 0x164c38587091222) (w 0x8c02b8055008e 0x9dc04840138126 0x13a011c01301e6 0x23a408788dd0112))) (q (q (w 0x1a9c5e185910e16 0x78438840238046 0x5ec17a859103ca 0xc410687db03ae) (w 0x8c0098277007e 0x8c0178051012e 0x75c5058ab28047 0xae0098c65041a)) (q (w 0x2002027c12f0025 0xac0274051887a 0x4c011802b825a 0x13e13a80268047) (w 0x142011c02300d9 0x8c02c804f04ea 0x18a011c06d0026 0x235c224873f00f2)))) (q (q (q (w 0x1c4438489531142 0xc01e859105aa 0x1b4011813b0046 0x14613b807a8007) (w 0x63c2418b7b00e1 0x2e344938bdd0462 0xc026802300a2 0xac44140038026)) (q (w 0x3fc001c0130006 0xe00180e70116 0xac456881610375 0x164438588e90006) (w 0x44224801c8027 0xaac16782e312a6 0x77c009800301de 0x19200ec00301de))) (q (q (w 0x742c8870b057a 0xae1438bc30047 0xaac48184df032d 0x3bc00982ad0452) (w 0xac60d40138006 0x244436580288057 0x1c2438982d711ae 0x1842c889530e16)) (q (w 0x158407280f30062 0x1360238035005e 0xae026842f0056 0x20f42fb868b0041) (w 0x235c38888a11002 0x1c2c489893f0e12 0x9f401140218b22 0x8621e80208047)))))))) (q (q (q (q (q (q (w 0x1f421780231835 0x212c194809a8047 0x234014404d909a 0x394018808b00b6) (w 0x2284385802f0ac2 0x1c2448888d70e22 0x13c2c987130d96 0x11c01180350056)) (q (w 0x21401b40238046 0x2c431402b841a 0x2e46b884b107a 0x19a011c0810045) (w 0x39c0118037887a 0x15660d80e5085e 0x20f44238001107d 0xc416780768003))) (q (q (w 0x8c001802b0362 0x15e073827d00aa 0x1fc018815b093d 0x21c327813b0c02) (w 0x235c15786c105ce 0x17438887091142 0x67c02b802d00e6 0xbc01180350066)) (q (w 0x92a02cc05501ce 0xae13e80030056 0x5a41ab848f0365 0x1b0404380830c0a) (w 0xac0168073055e 0x1c2447888d705ce 0x9c2c9823f0e22 0x39c0178059009e)))) (q (q (q (w 0xd4019804b01b2 0x22a015c0550046 0xae015805980aa 0x127c4e081530305) (w 0x154011807f0062 0x16e0cf84830056 0x8fc03480430309 0x16c027802700d6)) (q (w 0x1b0404386050c9e 0x228446b801705ce 0x244c37086f711e2 0x1c2c3888709011e) (w 0x15c016807300ba 0xcc06c80e7005e 0x16402a802b0046 0x6a00bc055008e))) (q (q (w 0x7c008402384ee 0x7e13d800d03be 0x1fac42380231079 0x7403e4023802e) (w 0x8c21a80138026 0x244c49f819f0ac2 0x7601b85910e16 0x33c085817504bd)) (q (w 0x2140cd820503fe 0x244c49f8023086a 0x1644575870b0562 0x9ec006814f0022) (w 0x90c0cf80170006 0x2a43a1400d803a 0x111400c80119382 0x16b4011811b04c6))))) (q (q (q (q (w 0x1c2c48988e9127e 0x90c0cf801717c6 0x1b040054019803a 0x2284485804d0036) (w 0x111438488d70e22 0x24fc01182b911d2 0x67c2c8870b1226 0x90c00c800d15d6)) (q (w 0x624008400b803a 0x3dc0aa80248023 0x124419189c1035e 0x14c35180110016) (w 0x46c21a84450572 0x244c370893f0046 0x342c88aeb0e16 0x90c0cf80170032))) (q (q (w 0x98c300400b803a 0x1114012891302ae 0xaec15c870b0e12 0x1442c9803b137a) (w 0x90c00585610002 0x3fc0cf8017003a 0x607f807d0042 0x3da005c42f0025)) (q (w 0x9434d800702aa 0x161c0fb83910072 0x90c24c806500fa 0x1b840cf80078236) (w 0x2bac2c8870b1226 0x22fa006c00b0486 0x78c257804507a6 0x12cc04c8341012a)))) (q (q (q (w 0x4660d83210006 0x9540e2808f0ce9 0x1a6c00883f90d82 0x292c0b683910072) (w 0x1f400385870922 0x1c2446b86e100ca 0x1c2c08d89130932 0x90c0008aeb0b22)) (q (w 0xe2003c00d0016 0xae4423883f001e 0x46c0038439086a 0x1c2448988d70932) (w 0x90c2c88aeb0e16 0x120c00040078016 0x194002805e8003 0x1c2446b86e1007a))) (q (q (w 0x16443858001000e 0x11a000c0ff085e 0x1aec38b4005803e 0x9c21f843b0072) (w 0x1ddc0148083000a 0x244c13b804b0006 0x244438888a10e16 0x17dc21587150bfe)) (q (w 0x1c2446b80751236 0xfc2f387130d96 0x40178035002e 0x142418030800b) (w 0x401a842b01de 0x3d2001c5610006 0x12c03f83cd087e 0x149c04184830066)))))) (q (q (w 0xb9c38886f70bee 0x1c2446b80030066 0xd400b803f0bce 0x96a001c001005e) (w 0x1d42fb800901aa 0x1c542ff82770096 0x12400a870b1226 0x179c38488d70006)) (w 0xbc01a8017007e 0x401a82150002 0x35a001c0410003 0x18001087a))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h27 h32 h44 h46 h48 h50 h52 h58 h59 h61 h64 h89 h90 h100 h105 h106 h114 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2454559 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4037 u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u70 Z1093 70),Z2214,Z3341⟩,⟨Z315,Z1409,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3618⟩,⟨Z613,(R (R u32 Z1609 32) u64 64),Z2781,Z3837⟩,⟨Z911,(R Z1901 u69 69),Z2907,Z3945⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4074 u27 27),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1139 71),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3405⟩,⟨(R u65 Z405 65),(R Z1452 u61 61),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3668⟩,⟨(R u70 Z670 70),Z1693,Z2811,Z3876⟩,⟨Z952,Z1958,Z3098,Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4119 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1186,(R u48 (R u46 Z2343 46) 48),Z3488⟩,⟨(R Z500 u27 27),(R u90 Z1513 90),(R u100 Z2692 100),Z3752⟩,⟨(R u71 Z730 71),(R u100 Z1780 100),Z2837,Z3903⟩,⟨Z999,(R u71 Z2002 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z3993 u106 106)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4139,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1353,Z2398,Z3531⟩,⟨(R Z552 u44 44),Z1571,(R Z2750 u125 125),Z3803⟩,⟨(R u65 Z824 65),(R u100 Z1850 100),Z2859,Z3929⟩,⟨Z1048,(R u57 Z2076 57),(R (R Z3314 u96 96) u112 112),Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4043,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1102 70),(R Z2221 u123 123),Z3372⟩,⟨(R u7 (R u6 Z319 6) 7),(R u90 Z1416 90),(R u121 (R u113 Z2531 113) 121),Z3632⟩,⟨Z622,(R (R u32 Z1613 32) u64 64),Z2788,Z3858⟩,⟨Z926,(R u6 Z1915 6),Z2911,Z3951⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4080,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1150 71),(R (R Z2328 u105 105) u125 125),Z3422⟩,⟨Z434,(R (R Z1476 u89 89) u125 125),(R u113 Z2632 113),Z3696⟩,⟨(R u7 Z691 7),(R u100 Z1720 100),Z2815,Z3881⟩,⟨Z963,(R u7 Z1968 7),(R (R Z3102 u122 122) u123 123),Z3975⟩⟩,⟨⟨⟨Z188,Z4123,Z188,Z188⟩,(R Z1214 u96 96),Z2382,Z3496⟩,⟨Z507,(R u90 Z1525 90),Z2703,Z3760⟩,⟨(R u48 (R u32 Z755 32) 48),(R u100 Z1828 100),Z2841,(R Z3909 u27 27)⟩,⟨Z1003,Z2011,Z3246,Z3997⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4156,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R Z1371 u89 89) u123 123),Z2419,Z3557⟩,⟨Z561,Z1576,Z2757,Z3817⟩,⟨(R u113 (R u65 Z837 65) 113),Z1866,(R (R Z2880 u52 52) u64 64),Z3933⟩,⟨Z1057,(R u57 Z2083 57),Z3318,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4047,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1116 7),Z2259,Z3378⟩,⟨(R u71 (R u70 Z345 70) 71),Z1428,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3642⟩,⟨(R Z630 u69 69),(R u1 Z1653 1),(R Z2801 u114 114),Z3862⟩,⟨Z935,(R u46 (R u6 Z1925 6) 46),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3959⟩⟩,⟨⟨⟨Z88,Z4086,Z88,Z88⟩,(R u71 Z1156 71),(R u48 (R u46 Z2333 46) 48),Z3432⟩,⟨(R u90 Z453 90),Z1481,Z2678,Z3712⟩,⟨(R u7 Z703 7),Z1758,Z2820,Z3885⟩,⟨(R Z976 u52 52),(R u7 Z1976 7),(R (R (R Z3205 u110 110) u122 122) u125 125),Z3979⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4129,(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R Z1237 u26 26) u27 27),(R u48 Z2386 48),Z3505⟩,⟨Z516,(R u32 Z1536 32),(R (R Z2725 u49 49) u61 61),Z3776⟩,⟨Z792,(R u100 Z1834 100),Z2849,(R Z3917 u106 106)⟩,⟨Z1019,(R u100 Z2038 100),(R (R Z3259 u123 123) u125 125),Z4005⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4160,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1375,Z2424,Z3602⟩,⟨Z575,(R Z1582 u96 96),Z2761,Z3826⟩,⟨(R u50 Z858 50),(R Z1876 u5 5),(R (R Z2885 u52 52) u64 64),Z3937⟩,⟨(R u6 Z1069 6),Z2170,Z3323,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4068 u27 27),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1124 7),(R u46 Z2278 46),Z3385⟩,⟨(R u1 Z382 1),Z1434,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3651⟩,⟨(R u46 (R u6 Z651 6) 46),(R u113 (R u65 Z1676 65) 113),Z2807,Z3868⟩,⟨Z947,(R u70 Z1944 70),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3967⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4113 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u32 Z1172 32),(R u46 Z2337 46),Z3437⟩,⟨Z478,(R u32 Z1496 32),Z2682,Z3721⟩,⟨(R u71 Z723 71),(R Z1769 u36 36),Z2829,Z3898⟩,⟨Z985,(R u71 Z1993 71),Z3211,(R Z3985 u27 27)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4135,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R u48 Z2390 48),Z3517⟩,⟨Z527,(R u32 Z1544 32),(R u113 Z2733 113),Z3786⟩,⟨(R u1 Z804 1),(R u100 Z1846 100),Z2855,Z3921⟩,⟨Z1034,(R u57 Z2067 57),Z3292,Z4009⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4164,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1395,(R Z2433 u112 112),Z3614⟩,⟨Z590,(R u32 Z1589 32),(R u50 Z2766 50),Z3830⟩,⟨(R Z894 u114 114),Z1889,Z2896,Z3941⟩,⟨(R u6 Z1077 6),(R (R Z2194 u44 44) u59 59),Z3333,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4038,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1095 70),(R (R Z2217 u105 105) u123 123),Z3352⟩,⟨(R u7 (R u6 Z316 6) 7),Z1410,(R u121 (R u113 Z2525 113) 121),Z3619⟩,⟨Z616,(R (R u32 Z1610 32) u64 64),Z2782,Z3839⟩,⟨(R Z919 u27 27),Z1905,Z2908,Z3946⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4075 u27 27),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1142 71),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3412⟩,⟨(R (R Z417 u89 89) u105 105),(R Z1453 u61 61),(R (R Z2620 u49 49) u59 59),Z3670⟩,⟨(R u70 Z673 70),(R u50 Z1701 50),Z2812,Z3877⟩,⟨Z953,(R u7 Z1962 7),(R (R Z3099 u122 122) u123 123),Z3972⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4120 u106 106),(R Z163 u36 36),(R Z163 u36 36)⟩,Z1196,(R u48 (R u46 Z2345 46) 48),Z3489⟩,⟨Z503,(R u90 Z1514 90),(R u100 Z2693 100),Z3754⟩,⟨(R u71 Z732 71),Z1786,Z2838,Z3904⟩,⟨Z1000,(R u71 Z2003 71),(R (R Z3235 u61 61) u64 64),(R Z3994 u106 106)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4153,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1354,Z2399,Z3545⟩,⟨(R Z553 u44 44),Z1572,Z2753,Z3805⟩,⟨(R u113 (R u65 Z828 65) 113),(R u100 Z1851 100),Z2863,Z3930⟩,⟨(R Z1051 u69 69),(R u57 Z2078 57),(R (R Z3315 u96 96) u112 112),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4044,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1103 70),(R (R Z2222 u105 105) u123 123),Z3373⟩,⟨(R u71 (R u70 Z342 70) 71),(R u90 Z1417 90),(R u121 (R u113 Z2532 113) 121),Z3633⟩,⟨Z625,Z1640,Z2793,Z3859⟩,⟨Z929,(R u6 Z1918 6),(R u57 Z2928 57),Z3952⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4081,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1152 71),(R u48 (R u46 Z2330 46) 48),Z3424⟩,⟨(R Z442 u26 26),(R (R Z1477 u89 89) u125 125),(R u113 Z2636 113),Z3707⟩,⟨(R u7 Z694 7),(R (R Z1744 u106 106) u114 114),Z2817,Z3882⟩,⟨(R Z973 u52 52),(R u7 Z1971 7),Z3158,Z3976⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4126,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1215 u96 96),(R u48 Z2383 48),Z3498⟩,⟨Z510,(R u90 Z1526 90),(R (R Z2721 u49 49) u61 61),Z3762⟩,⟨(R u48 (R u32 Z758 32) 48),(R u100 Z1830 100),Z2843,(R Z3910 u27 27)⟩,⟨Z1004,(R u48 Z2019 48),Z3247,Z3998⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4157,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1372 u89 89) u123 123),Z2420,Z3559⟩,⟨Z567,Z1578,(R u50 Z2758 50),Z3823⟩,⟨Z845,Z1869,(R (R Z2881 u52 52) u64 64),Z3934⟩,⟨(R u6 Z1060 6),(R u46 Z2122 46),Z3319,(R Z4021 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4063 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1118 7),(R u100 Z2269 100),Z3380⟩,⟨Z368,Z1429,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3644⟩,⟨Z633,(R u1 Z1655 1),(R Z2802 u114 114),Z3863⟩,⟨Z939,(R u70 Z1935 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3960⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4087,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1158,(R u46 Z2334 46),Z3433⟩,⟨(R u90 Z459 90),(R u32 Z1483 32),(R u100 Z2679 100),Z3716⟩,⟨(R u7 Z704 7),Z1760,Z2821,Z3886⟩,⟨(R Z977 u52 52),(R u7 Z1977 7),(R (R Z3206 u122 122) u125 125),Z3980⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4130,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u90 Z1307 90),(R u48 Z2387 48),Z3509⟩,⟨Z519,(R u32 Z1537 32),(R (R Z2726 u49 49) u61 61),Z3778⟩,⟨(R u1 Z795 1),(R u100 Z1837 100),Z2850,(R Z3918 u106 106)⟩,⟨Z1022,(R u100 Z2043 100),(R (R Z3260 u123 123) u125 125),Z4006⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4161,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u32 Z1392 32),Z2425,Z3603⟩,⟨Z577,(R Z1583 u96 96),Z2762,Z3827⟩,⟨(R Z866 u26 26),Z1880,Z2890,Z3938⟩,⟨(R u6 Z1071 6),Z2181,Z3327,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4071 u27 27),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1127 7),(R u46 Z2281 46),Z3386⟩,⟨Z391,Z1439,Z2594,Z3661⟩,⟨(R u46 (R u6 Z653 6) 46),(R u65 Z1679 65),Z2808,Z3873⟩,⟨Z948,(R u70 Z1947 70),Z3095,Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4114 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u32 Z1174 32),(R u48 (R u46 Z2340 46) 48),Z3441⟩,⟨Z481,(R u32 Z1497 32),(R u100 Z2683 100),Z3722⟩,⟨(R u71 Z726 71),(R u100 Z1774 100),Z2834,Z3900⟩,⟨Z986,(R u71 Z1997 71),Z3231,(R Z3986 u27 27)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4136,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u48 Z2392 48),Z3519⟩,⟨(R Z549 u44 44),Z1549,Z2736,Z3787⟩,⟨(R u1 Z806 1),(R u100 Z1847 100),Z2856,Z3922⟩,⟨Z1039,(R u57 Z2070 57),Z3295,Z4010⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4165,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u90 Z1403 90),(R u48 (R u46 Z2437 46) 48),Z3615⟩,⟨Z592,(R u32 Z1592 32),(R u50 Z2770 50),Z3832⟩,⟨Z898,Z1892,Z2897,Z3942⟩,⟨Z1079,(R (R Z2195 u44 44) u59 59),Z3335,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4039,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1097 70),(R (R Z2219 u105 105) u123 123),Z3353⟩,⟨(R u7 (R u6 Z317 6) 7),Z1411,(R u121 (R u113 Z2528 113) 121),Z3623⟩,⟨Z618,(R (R u32 Z1611 32) u64 64),Z2783,Z3840⟩,⟨(R Z924 u27 27),(R u6 Z1912 6),Z2909,(R Z3949 u27 27)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4076 u27 27),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1144 71),(R (R Z2326 u110 110) u125 125),Z3415⟩,⟨Z421,Z1457,(R u113 Z2623 113),Z3689⟩,⟨(R u70 Z676 70),(R u50 Z1710 50),Z2813,Z3879⟩,⟨Z956,(R u7 Z1965 7),(R (R Z3100 u122 122) u123 123),Z3973⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4121 u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1210 u96 96),(R u46 Z2346 46),Z3491⟩,⟨Z504,Z1516,(R Z2695 u114 114),Z3756⟩,⟨(R u48 Z746 48),Z1789,Z2839,Z3905⟩,⟨Z1001,(R u71 Z2004 71),(R (R Z3236 u59 59) u64 64),Z3995⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4154,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1365,Z2401,Z3550⟩,⟨Z555,Z1573,(R u50 Z2754 50),Z3806⟩,⟨(R u65 Z830 65),Z1852,Z2869,Z3931⟩,⟨(R Z1053 u69 69),(R u57 Z2080 57),(R (R Z3316 u96 96) u112 112),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4045,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1105,(R u100 Z2257 100),Z3375⟩,⟨(R u71 (R u70 Z343 70) 71),Z1421,(R (R u113 Z2537 113) u114 114),Z3637⟩,⟨(R Z627 u69 69),(R u1 Z1644 1),Z2794,Z3860⟩,⟨Z931,(R u46 (R u6 Z1920 6) 46),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),(R Z3957 u106 106)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4084,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1153 71),(R u48 (R u46 Z2331 46) 48),Z3425⟩,⟨(R Z446 u26 26),(R (R Z1479 u89 89) u125 125),Z2639,Z3708⟩,⟨(R u7 Z695 7),Z1746,Z2818,Z3883⟩,⟨(R Z974 u52 52),(R u7 Z1973 7),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3977⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4127,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u57 Z1234 57),(R u48 Z2384 48),Z3500⟩,⟨Z512,(R Z1531 u96 96),(R (R Z2722 u49 49) u61 61),Z3763⟩,⟨(R (R Z789 u96 96) u112 112),(R u100 Z1832 100),Z2846,Z3911⟩,⟨Z1006,(R u48 Z2025 48),Z3257,Z4003⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4158,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1373 u123 123),Z2421,Z3591⟩,⟨Z569,Z1579,(R u50 Z2759 50),Z3824⟩,⟨(R u50 Z849 50),(R Z1874 u5 5),(R Z2883 u64 64),Z3935⟩,⟨(R u6 Z1063 6),(R u46 Z2135 46),Z3320,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4066 u27 27) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1120 7),(R (R Z2272 u106 106) u112 112),Z3382⟩,⟨(R u1 Z370 1),Z1430,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3645⟩,⟨(R u6 Z647 6),(R Z1661 u49 49),(R Z2804 u114 114),Z3864⟩,⟨Z942,(R u70 Z1938 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3961⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4088,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1163,(R u46 Z2335 46),Z3434⟩,⟨(R Z469 u106 106),(R u32 Z1484 32),Z2680,Z3718⟩,⟨(R u7 Z706 7),Z1763,Z2823,Z3896⟩,⟨Z978,(R u7 Z1978 7),(R (R (R Z3207 u110 110) u122 122) u125 125),Z3981⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4131,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u90 Z1312 90),(R u48 Z2388 48),Z3510⟩,⟨Z521,(R u32 Z1538 32),(R u113 Z2727 113),Z3780⟩,⟨(R u1 Z798 1),(R u100 Z1839 100),Z2853,Z3919⟩,⟨(R Z1025 u5 5),(R u100 Z2049 100),(R (R Z3263 u123 123) u125 125),Z4007⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4162,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u32 Z1393 32),Z2427,Z3611⟩,⟨Z578,(R Z1584 u96 96),(R u50 Z2764 50),Z3828⟩,⟨(R u90 Z873 90),Z1883,Z2891,Z3939⟩,⟨(R u6 Z1073 6),(R (R Z2191 u44 44) u59 59),Z3328,Z4028⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4072 u27 27),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1129 7),(R Z2302 u61 61),Z3388⟩,⟨(R u65 Z396 65),(R Z1450 u61 61),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3663⟩,⟨(R u70 Z664 70),(R u113 (R u65 Z1682 65) 113),Z2809,Z3874⟩,⟨Z950,(R u70 Z1950 70),Z3096,Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4117 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u32 Z1178 32),(R u48 (R u46 Z2341 46) 48),Z3443⟩,⟨Z487,(R Z1506 u26 26),(R u100 Z2690 100),Z3724⟩,⟨(R u71 Z727 71),(R u100 Z1777 100),Z2835,Z3901⟩,⟨Z989,(R u71 Z1999 71),(R (R (R Z3232 u59 59) u61 61) u64 64),Z3987⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4137,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2394,Z3524⟩,⟨(R Z550 u44 44),Z1550,(R u113 Z2738 113),Z3789⟩,⟨(R u1 Z809 1),(R u100 Z1848 100),Z2857,Z3927⟩,⟨Z1041,(R u57 Z2072 57),Z3301,Z4011⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4166,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u90 Z1404 90),(R u48 (R u46 Z2439 46) 48),Z3616⟩,⟨Z599,(R u32 Z1601 32),(R u50 Z2771 50),Z3833⟩,⟨Z902,Z1895,Z2902,Z3943⟩,⟨(R u70 Z1089 70),Z2201,Z3337,(R Z4033 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4042,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1100 70),(R (R Z2220 u105 105) u123 123),Z3359⟩,⟨(R u7 (R u6 Z318 6) 7),(R u90 Z1415 90),(R u121 (R u113 Z2529 113) 121),Z3629⟩,⟨Z619,(R (R u32 Z1612 32) u64 64),Z2787,Z3854⟩,⟨Z925,(R u46 (R u6 Z1914 6) 46),Z2910,(R Z3950 u27 27)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4079 u106 106),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1148 71),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3417⟩,⟨Z425,Z1468,(R u113 Z2624 113),Z3690⟩,⟨Z686,(R Z1715 u36 36),Z2814,Z3880⟩,⟨Z957,(R u7 Z1967 7),(R (R Z3101 u122 122) u123 123),Z3974⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z4122 u106 106),(R u100 Z187 100),(R u100 Z187 100)⟩,(R Z1213 u96 96),(R u46 Z2348 46),Z3495⟩,⟨Z506,Z1517,Z2700,Z3758⟩,⟨(R u48 (R u32 Z749 32) 48),Z1798,Z2840,Z3906⟩,⟨Z1002,Z2005,(R (R Z3237 u59 59) u61 61),Z3996⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4155,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1370 u89 89) u123 123),Z2408,Z3555⟩,⟨Z557,Z1575,Z2755,Z3811⟩,⟨(R u113 (R u65 Z834 65) 113),Z1860,Z2875,Z3932⟩,⟨(R Z1055 u69 69),(R u57 Z2081 57),Z3317,(R Z4017 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4046,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1110,(R u100 Z2258 100),Z3376⟩,⟨(R u71 (R u70 Z344 70) 71),(R Z1426 u96 96),(R u50 Z2560 50),Z3641⟩,⟨(R Z628 u69 69),(R u1 Z1647 1),(R Z2800 u114 114),Z3861⟩,⟨Z933,(R u46 (R u6 Z1923 6) 46),Z3052,(R Z3958 u106 106)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4085,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1155 71),(R u48 (R u46 Z2332 46) 48),Z3427⟩,⟨(R u90 Z450 90),(R (R Z1480 u89 89) u125 125),(R Z2645 u123 123),Z3710⟩,⟨(R u7 Z697 7),Z1757,Z2819,Z3884⟩,⟨(R Z975 u52 52),(R u7 Z1974 7),Z3199,Z3978⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4128,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u57 Z1235 57),(R u48 Z2385 48),Z3501⟩,⟨Z513,Z1534,(R Z2724 u61 61),Z3775⟩,⟨(R (R Z790 u96 96) u112 112),(R u100 Z1833 100),Z2847,Z3912⟩,⟨Z1013,(R Z2034 u36 36),(R (R Z3258 u123 123) u125 125),Z4004⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4159,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1374 u89 89) u123 123),Z2422,Z3598⟩,⟨Z574,(R Z1581 u96 96),(R u50 Z2760 50),Z3825⟩,⟨(R u50 Z852 50),(R Z1875 u5 5),(R (R Z2884 u52 52) u64 64),Z3936⟩,⟨(R u6 Z1065 6),(R (R Z2141 u44 44) u58 58),Z3321,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4067 u27 27),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1122 7),Z2276,Z3384⟩,⟨(R u1 Z379 1),Z1433,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3647⟩,⟨(R u46 (R u6 Z648 6) 46),(R u65 Z1673 65),Z2806,Z3866⟩,⟨Z945,(R u70 Z1941 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4089,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u32 Z1168 32),(R u46 Z2336 46),Z3436⟩,⟨Z474,(R u32 Z1485 32),(R u100 Z2681 100),Z3719⟩,⟨(R u71 Z721 71),(R Z1768 u36 36),Z2824,Z3897⟩,⟨Z981,(R u71 Z1988 71),(R (R (R Z3209 u110 110) u122 122) u125 125),Z3982⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4134,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R u48 Z2389 48),Z3512⟩,⟨Z522,(R u32 Z1543 32),(R u113 Z2732 113),Z3784⟩,⟨(R u1 Z800 1),(R u100 Z1841 100),Z2854,Z3920⟩,⟨Z1032,(R Z2061 u112 112),Z3291,Z4008⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4163,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u32 Z1394 32),(R Z2430 u112 112),Z3613⟩,⟨Z580,(R Z1585 u96 96),(R u50 Z2765 50),Z3829⟩,⟨(R u90 Z882 90),Z1886,Z2893,Z3940⟩,⟨(R u6 Z1074 6),(R (R Z2193 u44 44) u59 59),Z3331,Z4029⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4073 u27 27),Z35,Z35⟩,(R u7 Z1130 7),Z2317,Z3390⟩,⟨(R u65 Z399 65),(R Z1451 u61 61),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3665⟩,⟨(R u70 Z667 70),(R u113 (R u65 Z1685 65) 113),Z2810,Z3875⟩,⟨Z951,(R Z1952 u110 110),Z3097,Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4118 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u32 Z1181 32),(R u48 (R u46 Z2342 46) 48),Z3445⟩,⟨(R Z495 u27 27),(R u90 Z1512 90),Z2691,Z3735⟩,⟨(R u71 Z729 71),(R u100 Z1778 100),Z2836,Z3902⟩,⟨Z998,(R u71 Z2000 71),(R (R (R Z3233 u59 59) u61 61) u64 64),Z3988⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4138,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R u90 Z1321 90) u122 122),Z2396,Z3528⟩,⟨(R Z551 u44 44),(R Z1560 u27 27),(R u113 Z2745 113),Z3801⟩,⟨(R u65 Z821 65),(R u100 Z1849 100),Z2858,Z3928⟩,⟨Z1045,(R u57 Z2074 57),(R (R Z3313 u96 96) u112 112),Z4012⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4167,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u90 Z1405 90),(R u48 (R u46 Z2450 46) 48),Z3617⟩,⟨(R Z602 u5 5),(R u32 Z1608 32),Z2777,Z3835⟩,⟨Z905,(R Z1900 u69 69),Z2903,Z3944⟩,⟨(R u70 Z1091 70),Z2203,Z3339,Z4034⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
