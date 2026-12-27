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
private def s2474264 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138555109113976) (lf 286739) (lf 286739)) (lf 3288719403) (lf 16711884953) (lf 3522841)) (node (lf 401425) (lf 34638710399003) (lf 15638257831) (lf 3514795)) (node (lf 981871590655615122) (lf 13624713411) (lf 69826572574767) (lf 14630821978)) (node (lf 96218610196643) (lf 15906513101) (lf 16980476092) (lf 17046839422))) (node (node (lf 1122437) (lf 1450033) (lf 6376087639) (lf 3244331)) (node (lf 1243008891726479364) (lf 4094124077) (lf 1925227) (lf 3285391)) (node (lf 2080595991) (lf 14430036163) (lf 140203773485263) (lf 1187975)) (node (lf 10920688686960707141640) (lf 13893198023) (lf 141304359002361) (lf 126455112319016))) (node (node (lf 6198790635083801870468) (lf 1378133375235407890) (lf 122610245099727) (lf 3473729)) (node (lf 118209782161559) (lf 4228341807) (lf 62129722712109) (lf 3539321)) (node (lf 270367) (lf 1044949476048404616) (lf 141303419363565) (lf 15704580202)) (node (lf 10994520702001000833058) (lf 6107619411) (lf 3416479) (lf 119859250413626))) (node (node (lf 647185) (lf 8120639529) (lf 1925351) (lf 3342667)) (node (lf 7969714099905612644488) (lf 4228358193) (lf 139104396091597) (lf 1105925)) (node (lf 1368227) (lf 129207314768067) (lf 25233924152) (lf 12483436602)) (node (lf 4094009381) (lf 1540278906820018198) (lf 3162383) (lf 131956025983066)))) (node (node (node (lf 1204359) (lf 3154468903) (lf 122610245001371) (lf 3490079)) (node (lf 1450129) (lf 11584834534455804051498) (lf 1071984270166769830) (lf 3457381)) (node (lf 4093911069) (lf 1663171) (lf 69826438324303) (lf 15704563818)) (node (lf 127005875314855) (lf 5436465227) (lf 210015244632126) (lf 117657945423896))) (node (node (lf 1105927) (lf 62125695672361) (lf 6376054863) (lf 3309873)) (node (lf 1220755) (lf 8389107757) (lf 1630363545496281162) (lf 3457393)) (node (lf 86441664369572614550798358) (lf 127008023109831) (lf 8855513644349823500462) (lf 11275395112)) (node (lf 101716168335525) (lf 16040714439) (lf 141304291885304) (lf 138549740404776))) (node (node (lf 368645) (lf 12349374612) (lf 140202699612319) (lf 3490115)) (node (lf 6715326495144419672198) (lf 8523341855) (lf 8389533805) (lf 3391869)) (node (lf 88521290481808) (lf 1663051) (lf 141303419314385) (lf 16644104312)) (node (lf 102815948431523) (lf 6107586579) (lf 3547567) (lf 136351925076026))) (node (node (lf 1433745) (lf 12416639129) (lf 1925283) (lf 3359063)) (node (lf 50031738724379) (lf 1441185969646010400) (lf 1080994218401956012) (lf 1187973)) (node (lf 3020234789) (lf 1053962173398212802) (lf 141303956185273) (lf 14630920282)) (node (lf 11879686315) (lf 122060287959238) (lf 3293455) (lf 128658296356966)))) (node (node (node (lf 1597587) (lf 12819243183) (lf 122060489179290) (lf 3162407)) (node (lf 1812127763) (lf 105016045559963) (lf 16712016103) (lf 3424615)) (node (lf 12684861595) (lf 13758931139) (lf 140203907735787) (lf 16644087928)) (node (lf 8486285992611741450374) (lf 6375989323) (lf 141304358887647) (lf 131951596797976))) (node (node (lf 581639) (lf 97318524526761) (lf 8523603999) (lf 3391803)) (node (lf 1237015) (lf 12685107357) (lf 15906726091) (lf 3391859)) (node (lf 10671579287) (lf 14027382921) (lf 62129856946257) (lf 12483354682)) (node (lf 6789194545579406164104) (lf 7583965263) (lf 3162371) (lf 14631223386))) (node (node (lf 1417361) (lf 101717107859607) (lf 1004422578034032798) (lf 3260741)) (node (lf 31338296188951) (lf 140200551866551) (lf 8389501005) (lf 3539325)) (node (lf 2885984291) (lf 12175256455500821782594) (lf 8892402629997261095088) (lf 17046757502)) (node (lf 129205167022243) (lf 14497120404) (lf 3293449) (lf 126458199326806))) (node (node (lf 1695879) (lf 136901614297241) (lf 23891312676) (lf 3539287)) (node (lf 10404368998033204142098) (lf 1597507) (lf 62129856929895) (lf 11275378728)) (node (lf 11611185315) (lf 5436448837) (lf 140754200232120) (lf 15704662122)) (node (lf 11879686309) (lf 122060220711062) (lf 3277077) (lf 139653412798566)))) (node (node (node (lf 73733) (lf 12819226791) (lf 1024077) (lf 3424553)) (node (lf 10403094675) (lf 104466222637210) (lf 136905372803241) (lf 3441003)) (node (lf 846764701413228692) (lf 56630687883331) (lf 132507192058031) (lf 17046741118)) (node (lf 31338833174565) (lf 7449862223) (lf 140754603065566) (lf 12215189544))) (node (node (lf 1630343) (lf 797232803100295312) (lf 69825364451407) (lf 3350935)) (node (lf 10256524826167014998022) (lf 16980091053) (lf 1071986469458493610) (lf 3424633)) (node (lf 14966579351) (lf 15638077637) (lf 1657386792662171696) (lf 14630838362)) (node (lf 1400875) (lf 16174948559) (lf 3227907) (lf 16644489336))) (node (node (lf 1679533) (lf 855785096552431766) (lf 778321) (lf 3260743)) (node (lf 10330428896601853558792) (lf 140200551833759) (lf 132507057873101) (lf 3441023)) (node (lf 11208532131) (lf 120410282221763) (lf 24830951474) (lf 11275477032)) (node (lf 3288703019) (lf 52232641470535) (lf 3244301) (lf 138552827412566))) (node (node (lf 927837191354318982) (lf 1116994424628641944) (lf 196819964190758) (lf 3375457)) (node (lf 120407194820755) (lf 5033746499) (lf 69826572574823) (lf 12483338298)) (node (lf 56627600613411) (lf 14027432139) (lf 208915598770236) (lf 16644186232)) (node (lf 15906218149) (lf 16711885015) (lf 3408153) (lf 139653681234026))))) (node (node (node (node (node (lf 548883) (lf 139654620758136) (lf 548883) (lf 548883)) (lf 3288719399) (lf 1794139) (lf 3162395)) (node (lf 663569) (lf 33539064487979) (lf 16040911015) (lf 3375461)) (node (lf 981886983952629915) (lf 1614019) (lf 69826438324327) (lf 15435874309)) (node (lf 100616656707747) (lf 15906480325) (lf 2089087) (lf 92369177608216))) (node (node (lf 1220741) (lf 3288719401) (lf 6376087631) (lf 3309867)) (node (lf 10268876947) (lf 4094124061) (lf 61030211084363) (lf 3375473)) (node (lf 4228112411) (lf 14430101703) (lf 140203773485231) (lf 10200743943)) (node (lf 10920724715757726105608) (lf 14966972619) (lf 141304359002353) (lf 128654135607336))) (node (node (lf 237585) (lf 12685090965) (lf 140202699612375) (lf 3506497)) (node (lf 100615985488019) (lf 4228341791) (lf 8389501035) (lf 3187075)) (node (lf 270365) (lf 1044953874094915720) (lf 141303419363561) (lf 16107044871)) (node (lf 96218878664867) (lf 5839151171) (lf 3449251) (lf 126456320278586))) (node (node (lf 647215) (lf 8120639513) (lf 1892547) (lf 3178833)) (node (lf 7969822190145161576584) (lf 4228259873) (lf 139104396091565) (lf 1089543)) (node (lf 1400995) (lf 981897982156300482) (lf 25233924152) (lf 14362001425)) (node (lf 7315234853) (lf 1540282755446259734) (lf 3211535) (lf 136354072559706)))) (node (node (node (lf 1335431) (lf 4228243495) (lf 14899962058) (lf 3195173)) (node (lf 1712273) (lf 11584834534455803985946) (lf 136905372803303) (lf 3539301)) (node (lf 270365) (lf 1613893) (lf 69826438324271) (lf 16107044869)) (node (lf 100617059360931) (lf 5436465223) (lf 210015244501054) (lf 119856968712216))) (node (node (lf 73735) (lf 7583703085) (lf 8523604055) (lf 3162419)) (node (lf 10537345173) (lf 8389107741) (lf 1630363545496281130) (lf 3482023)) (node (lf 10805829787) (lf 8486466157489704943750) (lf 9372026984762097385646) (lf 1490951)) (node (lf 92919941079177) (lf 16040845519) (lf 141304291885296) (lf 139649252048936))) (node (node (lf 368669) (lf 12617810068) (lf 140202699579599) (lf 3178821)) (node (lf 7895918115861830975622) (lf 69823216705567) (lf 7584194637) (lf 3416479)) (node (lf 88521156264080) (lf 58829979623499) (lf 141303419314353) (lf 16912449543)) (node (lf 129205167038635) (lf 14564237461) (lf 3383707) (lf 138550948364346))) (node (node (lf 1695889) (lf 16711622839) (lf 128658297077922) (lf 3424599)) (node (lf 50031738740763) (lf 1441185969645944864) (lf 1135037413930401964) (lf 10200743941)) (node (lf 10773096719422698307588) (lf 1679437) (lf 141303956054201) (lf 15435874321)) (node (lf 11611234469) (lf 122060287959190) (lf 3326223) (lf 131956831289446)))) (node (node (node (lf 1597603) (lf 11745452199) (lf 745549) (lf 3227943)) (node (lf 3422740499) (lf 103916399583387) (lf 136904835915945) (lf 3457383)) (node (lf 10805813397) (lf 1679557) (lf 132507192090799) (lf 16912449541)) (node (lf 8486322024707295297670) (lf 7449731147) (lf 141304358887615) (lf 136349643374616))) (node (node (lf 1122439) (lf 132503030849709) (lf 52232909938767) (lf 3178813)) (node (lf 47830433718291) (lf 16980091067) (lf 130307900137643) (lf 3252619)) (node (lf 12819095707) (lf 15638143175) (lf 62129856946225) (lf 14362001415)) (node (lf 8560081976655523119240) (lf 7583965261) (lf 3187075) (lf 15436529766))) (node (node (lf 1679505) (lf 104465954168998) (lf 1144036915530088606) (lf 3342661)) (node (lf 84626873552489231146975240) (lf 140200551866543) (lf 8389500973) (lf 3359103)) (node (lf 3422855203) (lf 12175328513094859710530) (lf 9445818464107209818288) (lf 10200743953)) (node (lf 837765199746654370) (lf 1605780) (lf 3326217) (lf 128657222615126))) (node (node (lf 1433759) (lf 12416524441) (lf 195720318058532) (lf 3391835)) (node (lf 120407060603027) (lf 4765294659) (lf 69826572574827) (lf 1490949)) (node (lf 11611218085) (lf 663629) (lf 136904768684216) (lf 16107044881)) (node (lf 12685025453) (lf 1777879) (lf 3211543) (lf 131957099724906)))) (node (node (node (lf 172037) (lf 16040452263) (lf 1024029) (lf 3457321)) (node (lf 10403111059) (lf 103366643761306) (lf 16175145129) (lf 3457387)) (node (lf 1302559) (lf 56630687948871) (lf 140203907735759) (lf 139271)) (node (lf 26940786663433) (lf 14027448523) (lf 140754603065534) (lf 102265856147496))) (node (node (lf 9739988966106397196292) (lf 1080961229026295952) (lf 69825364451359) (lf 3375425)) (node (lf 10256777031044682629126) (lf 16980091037) (lf 1941613) (lf 3449251)) (node (lf 14966841503) (lf 15638143173) (lf 13577312605488510795824) (lf 15435874311)) (node (lf 58827831877675) (lf 16174948557) (lf 3285391) (lf 16912924796))) (node (node (lf 918828892453732484) (lf 104465886920854) (lf 778273) (lf 3162443)) (node (lf 10330428900450345598984) (lf 860289795624386718) (lf 132507057873069) (lf 3473791)) (node (lf 11476967587) (lf 129207314784459) (lf 2039929) (lf 1490961)) (node (lf 3288703013) (lf 52232641372183) (lf 3260685) (lf 139652339056726))) (node (node (lf 1187857) (lf 1531963) (lf 196819494158374) (lf 3440993)) (node (lf 120409073901723) (lf 5570617411) (lf 62129856897103) (lf 14362001413)) (node (lf 56628003282983) (lf 13758980293) (lf 17181941996) (lf 16912449553)) (node (lf 15906349229) (lf 2040025) (lf 3424537) (lf 136355548954736))))) (node (node (node (node (node (lf 548899) (lf 139654889193596) (lf 548899) (lf 548899)) (lf 4228259887) (lf 6107521051) (lf 3195163)) (node (lf 1187977) (lf 33539064487963) (lf 15503777959) (lf 3391845)) (node (lf 1286173) (lf 13624729795) (lf 61030076833871) (lf 15436128358)) (node (lf 100617059377319) (lf 1062963875027697860) (lf 69826438225983) (lf 12215058456))) (node (node (lf 1351813) (lf 7583703087) (lf 8523604059) (lf 3457325)) (node (lf 10268876947) (lf 8389107771) (lf 61030211084331) (lf 3408241)) (node (lf 4228112407) (lf 15503843527) (lf 140203773452495) (lf 10201653272)) (node (lf 10920724719606218145800) (lf 16040714443) (lf 141304358969585) (lf 131952670539816))) (node (node (lf 368657) (lf 12617973924) (lf 122610245099679) (lf 3522881)) (node (lf 118209782145171) (lf 8523341883) (lf 7315742797) (lf 3219847)) (node (lf 270361) (lf 1044953874766020744) (lf 141303419347177) (lf 16107233392)) (node (lf 102816082665643) (lf 5839151123) (lf 3482023) (lf 128655343566906))) (node (node (lf 9961593105864873607174) (lf 66524279021593) (lf 1892515) (lf 3211601)) (node (lf 7969822190145161560200) (lf 11806195463340117327904) (lf 1135039063399416012) (lf 1187845)) (node (lf 1351717) (lf 1053955576194228418) (lf 25233924152) (lf 14362484822)) (node (lf 7315365933) (lf 122610110881943) (lf 3244303) (lf 138553095848026)))) (node (node (node (lf 1597575) (lf 7449468967) (lf 14899962010) (lf 3227941)) (node (lf 1204243) (lf 11584825526706189451290) (lf 16175145191) (lf 3359079)) (node (lf 499741) (lf 1459208065340948484) (lf 69826438291535) (lf 16107217008)) (node (lf 127005875298467) (lf 7449747535) (lf 1720444884026638398) (lf 126454038577176))) (node (node (lf 188423) (lf 7583703081) (lf 6376054815) (lf 3195187)) (node (lf 1253525) (lf 11658900734477227884572) (lf 1630362445917274154) (lf 3539313)) (node (lf 12819112095) (lf 14564253893) (lf 9372022478413690945710) (lf 1491079)) (node (lf 128105521225897) (lf 8781650092566125297862) (lf 141304291852528) (lf 12483739706))) (node (node (lf 630829) (lf 103366442385556) (lf 140202699579551) (lf 3195205)) (node (lf 7896026205551489900678) (lf 105015911309487) (lf 7584194605) (lf 3441021)) (node (lf 1335331) (lf 58829979639883) (lf 9445818464107210014928) (lf 16912539772)) (node (lf 102816082649251) (lf 1769668) (lf 3211529) (lf 139650460008506))) (node (node (lf 1302663) (lf 101717107875993) (lf 23891640388) (lf 3473751)) (node (lf 50031738707987) (lf 1441185969377509408) (lf 1135039063399170220) (lf 10201636888)) (node (lf 95119098552483) (lf 5167996997) (lf 140754200363224) (lf 15436226662)) (node (lf 12684992683) (lf 118761685827734) (lf 3178773) (lf 136354877866086)))) (node (node (node (lf 873787397950718084) (lf 12819226795) (lf 1024091) (lf 3309863)) (node (lf 5570224147) (lf 105015911211163) (lf 15638257833) (lf 3359083)) (node (lf 12684894365) (lf 1630279) (lf 140203907735783) (lf 16912523388)) (node (lf 1384489) (lf 6375989319) (lf 141304358756543) (lf 138548666662936))) (node (node (lf 1237127) (lf 132503030849705) (lf 69825364451415) (lf 3277117)) (node (lf 47830836387863) (lf 139100906021037) (lf 16040943819) (lf 3375481)) (node (lf 14966579355) (lf 15637995657) (lf 62129856716849) (lf 14362402902)) (node (lf 8560118009301034123400) (lf 12396716465226540220432) (lf 3195139) (lf 15704965226))) (node (node (lf 1417373) (lf 104465954168982) (lf 1144036915530023070) (lf 3162439)) (node (lf 10330320810210796666888) (lf 140200551866527) (lf 110016824881924623630434348) (lf 3383707)) (node (lf 2886000675) (lf 12175328519692063703115) (lf 9445818464106941382832) (lf 10201735192)) (node (lf 1053937981860438178) (lf 14497120404) (lf 3178765) (lf 131955757547606))) (node (node (lf 1695903) (lf 16711622825) (lf 1892455) (lf 3277149)) (node (lf 120409073885339) (lf 5033730115) (lf 62129856929871) (lf 1491077)) (node (lf 774711505958748292) (lf 630853) (lf 2072701) (lf 16107315312)) (node (lf 15906250925) (lf 16711885015) (lf 3277079) (lf 136355146301546)))) (node (node (node (lf 303109) (lf 16040583343) (lf 1567320846086275100) (lf 3162411)) (node (lf 84672462880915) (lf 104466155389082) (lf 16712016041) (lf 3506539)) (node (lf 4228128799) (lf 12027664488512300269574) (lf 140203907735727) (lf 1187847)) (node (lf 26940786647049) (lf 14966989007) (lf 140754602934462) (lf 117659019165736))) (node (node (lf 9740061023700435124228) (lf 3959840803) (lf 69825364418639) (lf 3408193)) (node (lf 100615582834835) (lf 1135011022429847708) (lf 7584194667) (lf 3473785)) (node (lf 2214846489) (lf 1044953874766020804) (lf 1657386792661942320) (lf 15436144742)) (node (lf 58827831894059) (lf 1080978823360118928) (lf 3326211) (lf 17047142526))) (node (node (lf 253969) (lf 1515577) (lf 663585) (lf 3195211)) (node (lf 10330428900450345582600) (lf 1144019321196232862) (lf 139104127639757) (lf 3506559)) (node (lf 1351843) (lf 120410416439491) (lf 3080313) (lf 1491089)) (node (lf 4094042157) (lf 1540282755446358086) (lf 3293453) (lf 126458467762266))) (node (node (lf 139273) (lf 34638710399027) (lf 1612349146650951718) (lf 3473761)) (node (lf 120409073868947) (lf 11880072519325024026691) (lf 62129856897071) (lf 14362386518)) (node (lf 56628003266595) (lf 15906480331) (lf 140754468831420) (lf 16912621692)) (node (lf 8707709976289488486564) (lf 1777817) (lf 3473689) (lf 138554572243056))))) (node (node (node (node (lf 9518817198302440767492) (lf 7449485359) (lf 12765570287405265141786) (lf 3359007)) (node (lf 1319057) (lf 34638576115739) (lf 131407143297191) (lf 3424613)) (node (lf 237595) (lf 1630403) (lf 61030076833839) (lf 15704342533)) (node (lf 127005338443943) (lf 1695823) (lf 210015244632158) (lf 102264782405656))) (node (node (lf 1613957) (lf 3288703017) (lf 6376087583) (lf 3211569)) (node (lf 10537312403) (lf 68723570860077) (lf 59930564976683) (lf 3441009)) (node (lf 6375858207) (lf 15503909063) (lf 140203773452463) (lf 11274616839)) (node (lf 10920724719606218129416) (lf 14966972615) (lf 141304224751857) (lf 136350717116456))) (node (node (lf 630801) (lf 12617973908) (lf 140202699612367) (lf 3547567)) (node (lf 118209782210711) (lf 8523341871) (lf 7315742765) (lf 3375485)) (node (lf 88521290514576) (lf 1044953874766004360) (lf 141303419347153) (lf 16643981319)) (node (lf 129204361732267) (lf 6107586627) (lf 3514795) (lf 131953878499386))) (node (node (lf 1302673) (lf 12416639145) (lf 1925315) (lf 3342673)) (node (lf 1269787) (lf 1441185969646010416) (lf 1135039063399415980) (lf 1089553)) (node (lf 2751766563) (lf 1053962173263995074) (lf 141303956185305) (lf 14630469649)) (node (lf 90673421238059478307651620) (lf 122609976533143) (lf 3260687) (lf 139652607492186)))) (node (node (node (lf 1335443) (lf 7449600047) (lf 14698496154) (lf 3309861)) (node (lf 1543675923) (lf 11584834533905444192282) (lf 132506789404841) (lf 3408231)) (node (lf 10537361557) (lf 1614019) (lf 69826438291503) (lf 16643981317)) (node (lf 127005875364007) (lf 5302214727) (lf 1720444884026638398) (lf 128653061865496))) (node (node (lf 319495) (lf 91882494582086001678942224) (lf 8523604047) (lf 3309875)) (node (lf 1286293) (lf 12685107373) (lf 1630363545428901930) (lf 3359091)) (node (lf 14966595743) (lf 15637995717) (lf 1974385) (lf 12482723847)) (node (lf 128105521160329) (lf 1712209) (lf 141304157634800) (lf 14362787926))) (node (node (lf 9887797121271134814212) (lf 105015777091751) (lf 1144036915530088654) (lf 3227973)) (node (lf 18143619768329) (lf 105015911309471) (lf 68727060930605) (lf 3473789)) (node (lf 2617548835) (lf 58829979607107) (lf 9445818464107210014896) (lf 17046683655)) (node (lf 129205167055019) (lf 1769620) (lf 3227913) (lf 119861129461846))) (node (node (lf 1433735) (lf 136901614297257) (lf 23891640356) (lf 3490135)) (node (lf 10404224882845128286226) (lf 1441184869865881632) (lf 1957999) (lf 11274616837)) (node (lf 11342749859) (lf 7315497035) (lf 140754200363192) (lf 15704342545)) (node (lf 15906218155) (lf 999917878962077846) (lf 3195157) (lf 138553901154406)))) (node (node (node (lf 1089541) (lf 16040452267) (lf 745501) (lf 3408169)) (node (lf 10134659219) (lf 104466222637226) (lf 16712081641) (lf 3391851)) (node (lf 12684861589) (lf 47834057990211) (lf 132507192058063) (lf 17046683653)) (node (lf 26940786663461) (lf 7449731143) (lf 140203773386943) (lf 139648178307096))) (node (node (lf 1368199) (lf 132503030833321) (lf 52232909938719) (lf 3309885)) (node (lf 47830836371475) (lf 139100906021021) (lf 15772246187) (lf 3408249)) (node (lf 12819095703) (lf 14564335813) (lf 1657386792662171728) (lf 14630469639)) (node (lf 8560118009301034107016) (lf 14027448525) (lf 3219847) (lf 16107618416))) (node (node (lf 1679517) (lf 101167352037526) (lf 1144036915261587614) (lf 3227975)) (node (lf 10330428900450345598996) (lf 140200551833775) (lf 139104396091627) (lf 3408255)) (node (lf 3422871587) (lf 120410416455883) (lf 679987) (lf 11274616849)) (node (lf 1417261) (lf 1761367) (lf 3195149) (lf 136353804124246))) (node (node (lf 1695919) (lf 16711622809) (lf 196819964190790) (lf 3318163)) (node (lf 102815008776339) (lf 5570601027) (lf 62129856929839) (lf 12482723845)) (node (lf 1368103) (lf 893005) (lf 8389500989) (lf 16643981329)) (node (lf 12684992677) (lf 14564384921) (lf 3375385) (lf 138554169589866)))) (node (node (node (lf 565253) (lf 8781505959783715651750) (lf 1826911) (lf 3195179)) (node (lf 1220629) (lf 1548349) (lf 1117024664621465768) (lf 3342701)) (node (lf 6375612447) (lf 12027736546106338197510) (lf 140203773485287) (lf 1105937)) (node (lf 10920724719606218145828) (lf 16040730831) (lf 140203706269886) (lf 119858042454056))) (node (node (lf 11342651529) (lf 3959840787) (lf 69825364418591) (lf 3440961)) (node (lf 100615985504407) (lf 1564735) (lf 68727060930667) (lf 3506553)) (node (lf 2214846489) (lf 972891882010476680) (lf 1657386792527724592) (lf 15704342535)) (node (lf 58827831861283) (lf 50033618214979) (lf 3350935) (lf 117660227125306))) (node (node (lf 385041) (lf 3825541145) (lf 193520355377184) (lf 3293515)) (node (lf 6789122479188201341064) (lf 1144019320927797406) (lf 139104127639725) (lf 3539327)) (node (lf 11476983971) (lf 129207314800843) (lf 25233924152) (lf 12482723857)) (node (lf 7315267629) (lf 1540282755446358038) (lf 3326221) (lf 128657491050586))) (node (node (lf 270353) (lf 34638710399019) (lf 16040927463) (lf 3490145)) (node (lf 837756402579759250) (lf 13356277955) (lf 69826572574799) (lf 14630469637)) (node (lf 10846892702916925472774) (lf 14027432133) (lf 17181941948) (lf 17046683665)) (node (lf 1433647) (lf 16711884953) (lf 3490073) (lf 139654083887216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x43c07f806700b5 0x912403c0230132 0x9843cc480984ba 0x203618a847a9017) (w 0x157c35786d50d69 0x170c366480f8ab2 0x204e2f180649023 0x1942da86c50bc5)) (q (w 0xc9c1f44815800e 0x2066223840a902f 0x137402d481b86be 0x1ad42ae481d89be) (w 0x1b0c2ea481f8b96 0x2086003804f0b62 0x11e2411c5b1000d 0x16dc2eb482589e2))) (q (q (w 0x175e2f185b7809e 0x1a222f1c2b71039 0x1af423686898b8a 0x20a618a83ac904f) (w 0x1a4a415c0fd0819 0x1b2c35b46938d56 0x168c2cc482d8d0a 0xdf42bd482f8a36)) (q (w 0xdf40f7805a9063 0x20d623280149067 0x1a5241bc21d00f1 0x20e636386958daa) (w 0x12aa41dc4c30951 0xea441b483d897a 0x196c361864a906f 0x80610081c0907f)))) (q (q (q (w 0xf3a420c3f507d5 0x1b5434648438152 0x211e1358256908b 0xfb2424c5150aa9) (w 0xc6c1ee484b87e6 0x195a219c3c10866 0x1aec36c46578d66 0x11da427c66b109b)) (q (w 0x214618d83dd0732 0x212a429c68508e1 0x14542444855864e 0x1ad42b24857891a) (w 0x184a42dc5cb10b3 0x1aac35e46138d66 0x217e22183f090bb 0x1b4a430c8450d69))) (q (q (w 0x219635a88638daa 0x219e27c85650b12 0x214a434c2750ae5 0x99c12b48538b82) (w 0x21b6432856090d7 0x186a437c6b70ac1 0x10942c5485d90ba 0x21ce20f858a90e3)) (q (w 0x1b22429c8530c2d 0x14542cd48758d96 0x21e60d186ee90ef 0x186a43dc3110799) (w 0x9ac12a487d8b8a 0x2206159829890ff 0x21962b088650b15 0x1812441c4c908dd))))) (q (q (q (q (w 0x127443446058d8a 0x170c35c855e90d3 0x1aec31f48858c7e 0x1b0c30148878d72) (w 0x22262e186b88c07 0x1622445c50308f9 0x1a042ff484d909a 0x158406e86bf111b)) (q (w 0x2246271805a911f 0x161a449c6cb0d09 0x1afc2b0489590da 0x21e244bc5ff0b8e) (w 0x21e600e8019093a 0x10bc22f838d0b0d 0x226e13585709133 0x1e244ec5c30cf5))) (q (q (w 0x218c33c489f8432 0x22860c4886a8cf3 0x223e00d8019111d 0x162440fc81f0da5) (w 0x514131888e9147 0x22962928598911f 0x224c30b48a78896 0x8b442981a69153)) (q (w 0x9bc24b86ef0e16 0x7400c85710ada 0x10ac2c54853803e 0x22b616882989157) (w 0x9ac0bb88790add 0x13e423c48af908e 0x22ce24e856e9163 0x224245ac4f908ed)))) (q (q (q (w 0x74238489189c2 0x170434288b7803e 0x1a0a45cc55d0d6e 0x1aec30c48bb90c6) (w 0x22f628685868c33 0x372454c8a9116d 0x21cc1f548bf828a 0x3742fb85cb0da6)) (q (w 0x230600d8019028a 0x2302461c26b0ae5 0x1bba460c6fb0162 0x18fc176822d10d2) (w 0x51406e85fb0b86 0x230438b85a50e16 0x1bec1fc801b0032 0x2c443f86f29183))) (q (q (w 0x1bca460c8c1057e 0x1bec1fa88c110a6 0xe9c09d807890a7 0x211c0c283ed07d6) (w 0x97c37986ef10fe 0x23061fc86e50dc2 0x214a462c25d0ae1 0x1bee37d80b11182)) (q (w 0xb4438982a50ded 0xba445587170b42 0x172c369887f057e 0x17ec2e1863f0bee) (w 0x51400c801b01ba 0x186c45746d38de6 0x6406e85fd0b8a 0x2c436981450036)))))) (q (q (q (q (q (w 0x1bba2e2c6fb0de6 0x17141fd886904be 0xbb429a845e8b8b 0x1942df85ea8a6b) (w 0x1714447870e8b7f 0x17ae05683ce8b8b 0x1a0a2fec8a910f1 0x5dc2fe461b908a)) (q (w 0x15ca2fec6f3108e 0x1714375827707fe 0x17f605885fd0da7 0x19aa334c6d50cd1) (w 0x213c1ee466b8d76 0x17f62fe870e8df7 0x68611688a90341 0x1bba422c56710d1))) (q (q (w 0x125c38588450342 0x64379884702ee 0x1c3c36980b1003a 0x1b1e43186c68343) (w 0x171437584011189 0x68638785fd0342 0x15722fec2770ae1 0x22242ae46d38d7a)) (q (w 0x214e40f858a908b 0x1adc2ae48798856 0x682454c5c1111f 0x60c12b41a19172) (w 0x22e6416855c915f 0x163232dc6c30cb5 0x22a4364458d858a 0x208e2d988229183)))) (q (q (q (w 0x11b2462c40b0ed1 0x6243ae48c79172 0x6cc3ac48c9836a 0x107c21288c49197) (w 0x23362ea804e918b 0x22c04485a31091 0x233e0a280d69093 0x64e0c980130655)) (q (w 0x1d72468c2b30afd 0x126c0db48d384ce 0x23564698089010a 0x12bc255836f06a1) (w 0x23560b288d486df 0x6dc1a0826f0325 0x1c841fc849d0366 0x224042806b00d2))) (q (q (w 0x64e18584750116 0x11e40bb88d30361 0x157435a85cb0d1a 0x21423681930ef2) (w 0x13c434281650112 0x1dc446a8775097a 0x7840ed82ee8327 0x175e2eb80648367)) (q (w 0x16d2469c14505dd 0xafc12d45b58d8a 0x62413381b091ab 0x59404480850eba) (w 0x11b20c9c1930eda 0x16842bd48d7897a 0x236e14f824491b3 0x15e246ec26b0eb9))))) (q (q (q (q (w 0x27c12448df8986 0xbbc0ce80dc91c3 0x170c2e3863f0bfe 0x5142b286b90d7e) (w 0x238414f88e384ca 0x239618583d291c3 0x1602473c3f30ec9 0x9a43ae48e98976)) (q (w 0x23b6056824891d7 0x1d541fd88e10ef1 0x5940c9875911da 0x233a470c165048a) (w 0xdd402748ed84ba 0x23be26182ab08da 0x23bc478c10d0559 0x18ac2d985d50c66))) (q (q (w 0x1b9403d827d0482 0x168c274462b8ee2 0x10ac3c0859d0b02 0x23ce0298051083e) (w 0xefc140834f080d 0x19d400382ad083a 0x16cc2dd85b10c6a 0xdcc02785d50bb6)) (q (w 0x15d4479845f021a 0x1dc438e86e500f6 0xf0c4114281857e 0x23bc2ac85d5077f) (w 0xbb431582810efa 0x1ec0ce80cf11c6 0x1a14339871d0dca 0x18fc0b381690d62)))) (q (q (q (w 0x2cc35c85c30cf6 0x171c2ff809f11da 0x1de412e85630d7e 0x2384473877107f6) (w 0x27c45f81930eb2 0x158c35f85c70bfe 0xfec3bc88e104ba 0x1d52067c1650496)) (q (w 0x1db2067c0cf07fa 0x166c277851508f2 0x65c3c087750b46 0xbbc15f82c5045a) (w 0xacc3b0814505d2 0x172c34688df0efa 0x1ae42e1863f0d6a 0x1d5414f825d0ac6))) (q (q (w 0x1de447080cf11d6 0x1b240c9875907f6 0x13bc23c40cf8ee2 0xa0613285648327) (w 0x33a20ec50308f1 0x9ac12245b19152 0x16ee40886868b67 0x124c3ba88250ed9)) (q (w 0x6c40db81770932 0x14e20dbc089010a 0x16ec46f4499832e 0x16c446e87788b8f) (w 0x17fe0b282488bab 0xb92315c25f01b9 0x51412f80dd033a 0x1d7414f8255057e))))))) (q (q (q (q (q (q (w 0x97c46780b1048a 0x1d642ff809f02ca 0xb94200875485cb 0x1de42ea8165036e) (w 0x17e431e868f0b62 0x33e3b880cf0b82 0x1e040dbc42b0b0d 0x16c627981b685cb)) (q (w 0x19122eac50308ed 0x1b7c17485c98b92 0x3c008846a8bf3 0x191613185628bff) (w 0x11bc34285c10d6e 0x17061fd8779019e 0xba233ac5a30af5 0x20461628685828a))) (q (q (w 0x19d43c048a984c6 0x1ae42e1863f1152 0x1dd415987610c8a 0x12ec26184bd0efa) (w 0xa7c1fd87790b82 0x168c2be45c18ee2 0x22a616288708ec3 0x12ec26185810ef9)) (q (w 0x11ba2e0c5c10ee2 0x97446448e19172 0x117a464c089010a 0x9d42b7413f827e) (w 0x23841fd877891c7 0x1d522e0c0cf0b82 0x17062e088e7815a 0x14e2475c4f30b0d)))) (q (q (q (w 0x135c2a948ed845a 0x23be04580890a22 0x692479c6690d69 0x227435c48f5845a) (w 0x1ba423188348d73 0x1abc2ac48358e42 0x1aec34845cb8b96 0x157244ec6d90d5f)) (q (w 0x12ec23646b98d72 0x170c36c858691ef 0x207c2c345c38d22 0x23ee056827891f3) (w 0x23f63aa80ad01c9 0x1d5406083f701c5 0x21412e82630eba 0x2a412548ff810e))) (q (q (w 0x23fe47f855e9203 0x11b2481c6d50d45 0x20e425549058992 0x19fe340867e920f) (w 0x232613288c90eb1 0x16222f2c5e500c9 0x1aac3544909858a 0x242e15f82528d53)) (q (w 0xd12486c4ef0b11 0x1902487c759093a 0x216c34649118d52 0xd1c187832a90b7) (w 0x214390806b068a 0x1a4c33649138116 0x168c28a8598922b 0x246615f8588922f))))) (q (q (q (q (w 0x246e41a88b50ed9 0x1db448ec4610ee1 0xa7248fc4f909e6 0xfcc40b4921896e) (w 0x12de25b8410902f 0x161a2fdc6bb0bf5 0x248e33786810dba 0x14fa343c6bb0d0d)) (q (w 0x16842cc46bb845a 0x249e0b2846e924b 0x17d2494c2d104b5 0x19405c85e70d42) (w 0x179e2d785988173 0x9e011802707a5 0x8e01181171121 0x186e23b861b08d9))) (q (q (w 0xd92495c3fb0fc5 0x1b0c2f0492d8602 0x24be09b83f08bc3 0x1672498c74900f1) (w 0xf3a499c2d9089a 0x14742aa493587ea 0xb4c2cd4937846a 0xdc44f49398a3a)) (q (w 0x24ee099840c913f 0x156249ec2bb0afd 0xa943e245598d62 0x24fe2d2856c8d63) (w 0xfaa4a0c13b05b9 0x4be0898147025e 0x4bc071833507d9 0xf72071c2710182)))) (q (q (q (w 0x4be214845f0716 0x210219ac84d0d21 0x20c402d46918276 0x103420581fb0222) (w 0x13a24a1c57f109b 0x94a4a2c05700aa 0x1b0c32a49478312 0x139402c84e68cab)) (q (w 0x15e443a86a489cb 0x240c34644e78a72 0x240e26484e68d1b 0x23e24a4c1d1052d) (w 0x140c2c3494b884a 0x167a4a7c425129b 0x1b242bc451f8a3e 0x57c14b46c98d96))) (q (q (w 0x1936362864c92a3 0x1a327c6b30c9d 0x12fc2bc45b58b6a 0x10d41e083dc92a7) (w 0x13c33b85dc92ab 0x255e218858a8bbb 0x7524acc3af08bd 0x1784032495b83de)) (q (w 0x25760e582968bc3 0x257e26c84db00b5 0x1ada4b0c1350531 0x1b2c34b46c98d92) (w 0x12ce259840e8d2f 0x158201fc03f01c9 0x1aac34d40e58d92 0x1b261af83ac8d37)))))) (q (q (q (q (q (w 0x24b24b1c35f0815 0x940ba492d86f6 0x5d601b8190804b 0x3320a3c087028d) (w 0xd406540cd806a 0x32601a80c88197 0x8020c8c039106d 0x21c0a541d983b2)) (q (w 0x10601980408297 0x8ea0a4c0870291 0x22411c42018112 0x8ee04583bc8473) (w 0x23ba195c0390655 0x6401e43bd8b46 0xed604183b4807b 0xc3201dc0190075))) (q (q (w 0xc418f430d803e 0xc76018831c863f 0x2ea0bfc02f02fd 0x740b540bb805a) (w 0x28600d80a082d7 0x1a117c081045d 0x16f400345b98b72 0x16f62ed804e800f)) (q (w 0x13a2ecc5d9009d 0x17a4032404f8bbe 0x176e303812880cb 0x79a094c6090251) (w 0x18bc12041e78c4a 0x90631682408bbf 0x79a17ec64905f9 0x1a0433741e78d56)))) (q (q (q (w 0x4a634081288bd3 0x180217ec68105f9 0x1b542ed46018c8e 0x181e36586308bb7) (w 0x1562304c6cb0ce5 0x1b0c30845598d96 0x1876361861c8c23 0x182a2f7c6c50bdd)) (q (w 0x1b1430f460b8d8a 0x1896362865c8c3f 0x173a120c6c50481 0x1acc30645cf8d66) (w 0x16e635985b88c1b 0x1962316c6a10ca1 0x1a842de462f8d42 0x174633b85d08b7b))) (q (q (w 0x192318c6770cbd 0x18e42e940658cee 0x1e31c80068ba7 0x52027c639009d) (w 0x1c400a4035806a 0x18e6370801480e3 0x52014c0290029 0xdc00a40338066)) (q (w 0xe601c8014806f 0x52036c06d0029 0x1c7c00a406f80de 0x192639080148c8f) (w 0x52328c7390029 0x1ca400a46598e62 0x197e39e80148cbb 0x52337c7250029))))) (q (q (q (q (w 0x1d4400a46738e82 0x1a063a480148cef 0x52350c74d0029 0x1cd400a46ab8e5a) (w 0x563a280148d67 0x1e2004c00900f1 0x3403c400b8016 0xf6015803c801b)) (q (w 0xf201dc02b0075 0x1f401d403d80fa 0x10601080408077 0xa200bc0170c71) (w 0x8401940298dc6 0xce37386468043 0x194203cc6e90c91 0x1be432c46398e02))) (q (q (w 0x1926378865c8c8f 0x19ba328c7050cbd 0x1c2433946598dda 0x197e38c86768cbb) (w 0x1a82337c7110d01 0x1bd435546738e2a 0x1a0637e86b28cef 0x11ba00ac70d0029)) (q (w 0x97c17746a182d2 0x12442b946ab828a 0x92361c3fb0d67 0x7de124824703ee) (w 0x2bc49680ff081d 0x912362c3cf079a 0xc3c19f46cb82ba 0x1b5609c80ca867f)))) (q (q (q (w 0x1b86038806d08ad 0x113e2298075089d 0xeac295807308ad 0x132426187f288a7) (w 0x1b9e15288de8dc7 0x3fa374c4c308d9 0x13c425446ed826a 0x1fe43ff87f10de3)) (q (w 0x1be626187f88deb 0xb142c546fd88da 0x1f7a382c7ad0e03 0xe9c1954709882a) (w 0x33609c80cc8e1b 0x1c4601c803507d9 0x1e1238ac4c30f69 0x154238cc79904ca))) (q (q (w 0x175a38fc3370676 0xd12390c3b30762 0x1f8a392c39d074e 0x71c25c4729882a) (w 0x1f6c21087e6838f 0x109421587ce8e5b 0xf041ef472d8e5a 0x181630288128e63)) (q (w 0x79a39ac4c70d41 0x181407741e7898e 0x24005863881df 0x117a302c769001a) (w 0x15b231cc08300fe 0x1cf61fd87398922 0x20823a0c22d0ffd 0x6ec0f340ed81da)))))))) (q (q (q (q (q (q (q (w 0x79e0b482a1044e 0x2332113c5c90dbd 0x8b429e47458cb6 0x1d3611686aa8e93) (w 0x9523a8c6550c95 0x8b417347698182 0x23be2f0864a906f 0x25960bd81791029)) (q (w 0x259e1fb80c107d5 0x175a4b4c4f111d9 0x162a4b5c76b0e76 0x13c34f496d8596) (w 0x98443244d589aa 0x16e24b7c2c50d3f 0xfec1e743c98792 0x103c04c86ec92e3))) (q (q (w 0x25c408b805b1062 0x15ec0fd80271286 0xe8c49649438afe 0x15fc426857a92e7) (w 0x25d626284aa909b 0xece26583b30a6d 0x25de0068009006d 0x67a39cc3f90e71)) (q (w 0x69a106c207041a 0xa320d3c07d0102 0x171406c497982aa 0x1fb200dc01b0032) (w 0x2c33740d98a06 0x25ee00586488b8b 0x25f609384291025 0x246090809101e1)))) (q (q (q (w 0x1984027871b000d 0xa94342400786a6 0xa9c26985788243 0x29e0538118854f) (w 0x1a8238dc2c50241 0x62c129497f89a6 0xdce1b9845e9303 0x1aca4c1c10b08bd)) (q (w 0x20c39046b38802 0x8a426785388e43 0x133e1e183dc8453 0xf324c2c37b081d) (w 0x173c2ec498787e6 0x262e0a282ec9313 0x1264237498d84be 0xb9a24cc8b10992))) (q (q (w 0x97c38d41998332 0x26462798588931f 0x264e04180810a79 0xf324cac6a90a6d) (w 0x10e445e49978616 0x2c00680348873 0x266e18989869333 0x26761ca81271025)) (q (w 0x167a4cfc1310191 0x14e24d0c44b0a4a 0x82c10288b10d1a 0x2672346c4f90992) (w 0xfd41f449a38b6e 0x1774307816a934b 0x53c1ba810d134f 0x12642bc899303c2))))) (q (q (q (q (w 0x11bc23688b71162 0x1a1c35788750d52 0x132436c86d70db6 0x116429b449989f2) (w 0x13e424c85870992 0x268e01889a29353 0x1d6c4d5c26b04a5 0x7844d1855d0eee)) (q (w 0x15e40bb8375021a 0x11bc23688b71162 0x1a1c357888910ea 0x13244d486a70d4a) (w 0x162434682bf0b0e 0x14e2346c4f90932 0x21d4353857905c2 0x1a3423b868f0d5e))) (q (q (w 0x132427c84990b12 0x16240bb890a8933 0x242e16c80ca8d1b 0xa5a4d1c36d0619) (w 0x265c23649a985a2 0x8240aa81c0935b 0xa640f6829c8413 0xbfe17f832a935f)) (q (w 0x26c615c82bb00b5 0x205618c831b1029 0x24561f0891508f5 0x9dc4d9c0ad048d) (w 0x26de1d1840e936b 0x19124dcc4c90029 0x514174863f1112 0x230646085789377)))) (q (q (q (w 0x161a4dec2a50af1 0xba24dfc4ff085e 0x42417349c18216 0xb2c4ab410985da) (w 0x6c612e81b08597 0xd424abc5cb0d69 0xe4e1c989c385ea 0xf822dec5bd0c69)) (q (w 0x17821f0c56111e6 0x13cc41e46358a12 0x2716446864291e7 0x271e2b0888705d1) (w 0x27260e782d30539 0xa724e5c39508ed 0x14442d749cd839e 0x61e0c38488939f))) (q (q (w 0x92a4e8c2d3052d 0xa7c34249d38566 0x82c10182e693ab 0x18f643a863c93af) (w 0x167a4ecc21902e9 0x150c2ce49db85a2 0x47c2c549dd8b3e 0x111c2cf411d823a)) (q (w 0x10841ef411f8a42 0x168c2ce49df8782 0x278e15f825493c3 0x278a4f2c4350b15) (w 0x10d41ef49e38162 0xebc110855093cf 0x27ae281858893d3 0x524f3c3c113cd)))))) (q (q (q (q (q (w 0x10f445e49ed8932 0x27c6063825a93df 0x27ce1e0842107b9 0x32a4fac43511d5) (w 0xaa42bc49f78262 0x59c41049f989a6 0x11e24fdc1691043 0x16da106c17b041a)) (q (w 0x2594409819f03be 0x11bc350882092cb 0x1a8410689648d43 0x211c33b420d93f6) (w 0x20860138035006e 0x91c12582750049 0x91c055865892cb 0x1962055c25d04c6))) (q (q (w 0x27fe11689fd931a 0x95c32482bf04d2 0xdc01a886b04b6 0x135c00a8677004e) (w 0x2ac2b286c10b92 0x19bc03c881d0576 0x74a055c0271042 0x44407f482183d6)) (q (w 0x26ee13189ba9403 0x280e01383f50e21 0x161a4abc9570ab9 0x2bc1e74a05886a) (w 0x26564ca86bc940f 0x20722f1c0270bc5 0x9c02d481d804e 0x20ce013883280b7)))) (q (q (q (w 0x257a448c0271121 0x9c01c495f804e 0x1c4601387108073 0x1c201bc027006d) (w 0x9c01a4071804e 0x1b6013806c806b 0x1ba370c0270dc1 0x9c4bb406f804e)) (q (w 0x2136013884c92ef 0x26c24ccc0271331 0xa7c1774027804e 0x14ce25d85330b02) (w 0x133a4d8c30b130d 0x8ac2eb44cf85e6 0x3400486589413 0x1032505c7550016))) (q (q (w 0x2bc08049b7936e 0x20b446b4a0d8152 0x1d4c2ee4a0f8abe 0x742394a118dd6) (w 0x116c4e34a13803e 0x240068676942b 0x207250bc75d0016 0xadc448493d927a)) (q (w 0x3ba50cc57f0af6 0x3be2038123020e 0xf32083c3c70791 0x3e4206412387ea) (w 0xabc158805a878f 0x9521e4c2450563 0x12a250dc25713b2 0xacc14b4a1d897a))))) (q (q (q (q (w 0xd1417f8346943f 0x2cc0a988149443 0x15641ee820f016a 0xf044f289e71296) (w 0x1adc38e807b0dca 0x157435a866910c6 0x103415988069447 0x201e02880530b02)) (q (w 0x474512c3b508bd 0x13c2db86671026 0x13444f7850f144f 0x1df40db84990836) (w 0x78c5118605100e 0x1ac23684710976 0x1ec03480670dca 0x218c35b88930e3a))) (q (q (w 0x157435f867f0d6a 0x1ac22b83cf132e 0x201e2c183d700ce 0x10ac40385eb0ea9) (w 0x97446488fc900f 0x204a043c087010a 0x15442da877509fe 0x11b423884bb02ce)) (q (w 0x1d7412d81890eb2 0x13bc15f820f024a 0xf0c05885870b16 0x19a41ee83e3078a) (w 0x1adc35a889310c6 0xc5418580870ac2 0x1ec3728345068e 0x1c740458089010a)))) (q (q (q (w 0x1ee403842b0eda 0x10ac3b688eb1239 0x218c3b6848d0eea 0x201c03d855d0d6a) (w 0x13fe46e857080f7 0x1e22dac0fd081d 0xd9420684690136 0x109446283070c0a)) (q (w 0x10ac3b283e907d6 0x19c0358053083e 0x247c2c346e580d2 0x1d760b288da8e3b) (w 0x11a4275852d0aa1 0x14403580a900f2 0xf3c045808900d2 0x125c27f85a50b4e))) (q (q (w 0x14602983cd0606 0x144029c0a91069 0xc544874051879e 0x1abc354891b11da) (w 0x1b9447586d90db6 0x13c425e808b010a 0x1d62372c0510eea 0x224c35288ed10d2)) (q (w 0x1e042d0877d0dd2 0x17fc25e84f10dca 0xf3418584ff0ee2 0x14602887750eda) (w 0x13fe23480a900f1 0xf3418183cf00a2 0x102a028c3cf00a6 0x119c03c4053896a))))))) (q (q (q (q (q (q (w 0xf4c2e080a908d2 0x1461fd8050896b 0x11b426184ff0ee1 0x1b9605483d28b83) (w 0xed2403c4150c09 0x12d41e648c58cca 0x33c26188e0896b 0x232602887790ee2)) (q (w 0x1544277851105c9 0x12ec26487650eea 0xc2c236833b07e6 0x22c04480a907a6) (w 0x224c233846900f2 0x157435a88630d6e 0xb9602887791192 0xf3a464c4c308dd))) (q (q (w 0xc0c18585c105ca 0x1de445c82e5079a 0x3f414d42e580a2 0x237609e82e88b83) (w 0x11e411681771195 0x98c0a2853305de 0x22404283bd0eea 0x1a4c1fe87550676)) (q (w 0x59436085c90d7a 0x12ec2c0829f08e2 0x157435b889308da 0x11843b684b50616) (w 0xb943be80510ef2 0x18140298550877b 0x10ac38e8a230eea 0x12ec1de878108ae)))) (q (q (q (w 0x224c431846d08e2 0x1db42ae86b70d6a 0x1a4033806b08c2 0xcec185808b0112) (w 0xfcc3b283fd0eaa 0x14e0288779096a 0x1a62ae882d08e1 0x1443bc8053019e)) (q (w 0x1dd2029c4b50616 0x244c4248087141e 0x12d418582e50efa 0x14c03d878107ae) (w 0x235a043c0510ef2 0x123435b87751126 0x1de425a830b0aba 0x283a067c08700a2))) (q (q (w 0x2143ba849f0362 0x6c602887790112 0x6c433a84bb118d 0x33c235815d02c2) (w 0x1df403d8781010e 0xc2c028877905ca 0x1dc402984b50606 0x115415986c480f7)) (q (w 0x11b425d85810cea 0xb943be806700d6 0x19e02984b50616 0x1af42af826511cd) (w 0x126c3ac80670d12 0x1e40ae81610362 0x212c1f48097106a 0xc2c0288779065e))))) (q (q (q (q (w 0x14c1e784b50606 0x19e03d87650ee2 0x1e0427785a30aa9 0x22c04485d508ee) (w 0x23fa035c2e50efa 0xc5403586930d7a 0x2141a283270eda 0x1443bc80530116)) (q (w 0x13c425e861a80a3 0xc9c3b680510eea 0x1d940338345062a 0xc2c045808500f6) (w 0x13fc3b88053096a 0x12d41818053079e 0x14e0ef82e680a3 0x2382033c3070655))) (q (q (w 0xb2431a406b897a 0x162c2c388cd058e 0x1ee15988e880f3 0x102a042c22d05dd) (w 0x13cc484408786c2 0xb1c28785888113 0x33e42382de8117 0xf7a0d8c2251411)) (q (w 0xfec43442e5824a 0xef626b857a8657 0x157a25ac4cd1199 0x59412244ff84c2) (w 0x237c3ae846e8a67 0x10942c345558986 0x186e164858a8c0b 0x9a412a46c58862)))) (q (q (q (w 0x1d560ee822e8e3b 0x77e0ef81e505dd 0x23823acc2c91155 0x82c23c476582ca) (w 0x11ba105c50f0b12 0x9d4459414f829e 0x1dc624b893e8edb 0xba41778205045d)) (q (w 0xff4056803e8eeb 0x60c129403f84e6 0x1df6056824a8ef3 0xf3a3c0c0ad07a5) (w 0x16f4156483587fa 0x212615985808b7b 0x1aea425c15b0049 0x9cc12448b38d52))) (q (q (w 0x10bc45e4273815a 0x30413482569197 0x23ae168825291cf 0x227a47ec00b12ed) (w 0x26c4fb489f80a2 0x24006865091ff 0x267a487c0510016 0x56c41049138136)) (q (w 0xbd617a89a282b7 0x25aa410c0311339 0xc440a491b8e06 0x247600e89fa902b) (w 0x247e028810f00b5 0xfaa47ec05111f9 0x86c47e493f818e 0x25de09b819092d7)))))) (q (q (q (q (q (w 0x2c00680090ce5 0x874294499780a2 0x267e291859a933b 0x268e22585210b31) (w 0x94a4cfc2d7133d 0xde411d49ef830a 0x27de20583798736 0x266602880091331)) (q (w 0x1442ce89770b31 0x27ee04d80fe92ef 0x28264de86c70e01 0x288e466861d0381) (w 0x26f2514c3491075 0x28ae48486c78d8e 0x1662516c1410e41 0xc8c1f44a2f8a36))) (q (q (w 0x28ce07a829a9463 0x27ea51ac13b1275 0x149c2cf49fb8262 0x28e600880ca946f) (w 0x15ea51dc0c504b5 0x191a49ec051127a 0x1440058009001a 0x2400680aa947b)) (q (w 0x227423c4a3f80a2 0x4ec4b0458f8b1e 0xfac04b80c892c3 0x144006897a8193) (w 0x1c6c31e89bc92f7 0x7ec0fc824c8e37 0xac602882b0849b 0x332520c86d13c9)))) (q (q (q (w 0xe0c1e94a4387ce 0x166c4b5825a948b 0x111c2248930948f 0x342e2493180a2) (w 0x7e412545c580a2 0x1194231866e9493 0x2c01c84889497 0x14447e8009001a)) (q (w 0xc961928488949b 0x178a527c48d0a2e 0x14440e45e380a2 0x16e028805a903b) (w 0x1020c8c0510321 0x144419404180a2 0x224602888909067 0x257a011c0510045))) (q (q (w 0x144071495f80a2 0x36028800c81c7 0x2a004c0510011 0x1444a1400b80a2) (w 0x2136028884c9287 0x2862013c051004d 0x1441e44a1980a2 0x296052883480a3)) (q (w 0x1e32029c1e500a5 0x92a01fc7a1007e 0x151442441e5941a 0x23ec12543c99432) (w 0xd2c2eb4835848a 0xadc15a805a94a3 0xa6c099810094a7 0x295e293859a94ab))))) (q (q (q (q (w 0x15ec52cc4e1004d 0x5bc1224a5b8afe 0x297e116898c94bb 0x1072530c4bd0fa5) (w 0x1dc22e1c5030b86 0x98c3c7477187f6 0x2996131878494c7 0x12741fd826f0ae5)) (q (w 0x257615a895c84df 0x16a2fec4010bf9 0x103420580f506b6 0x45c1c1805a94cf) (w 0x7f2091c9350246 0x95a49ac54b0a8a 0x146c4cc4a698312 0x18d2535c9390b36))) (q (q (w 0x8d42a846358a16 0xb5c12945138a26 0x29be24a848894db 0x29c623284630069) (w 0x167a539c26713dd 0x25ae4cc82d712d6 0x1672442c88514bd 0xa8c3904a758b5e)) (q (w 0x24005868094ef 0x8b42734a79801a 0x29f6133894694f7 0x1134063848707e1) (w 0x24006865e890f 0x2a060628a7094ff 0xb644f84a8390aa 0x96c51d8a7093e3)))) (q (q (q (w 0xc9629283249477 0x28c2538c6290ee9 0xdc12d4a3187e6 0x2a1e16b8a46950b) (w 0x23f251dc18f1475 0x168c52d4a898896 0x2a262268a889517 0x20da537c32714dd)) (q (w 0x3a4076483784c2 0x3b651682ec81d3 0x1032516c3f70bd5 0x24b42074a8d81f6) (w 0x13244704a8f936e 0x29fe0058a7e9523 0x5ec549c50708f1 0x216e42d8478952b))) (q (q (w 0x2a5e09b81310539 0x16a519c2b11465 0x6b40fe4a99856e 0xa5407a805100b6) (w 0x6b60b789b70626 0x111c20583a50b31 0x2a7621587d69537 0xa4423281ad093d)) (q (w 0x89c52f41ad936e 0x1dc10081fc953f 0x1ffc21587d48403 0x2a8e21587d09543) (w 0x2a96402842b0fb1 0xc4c02d815d0401 0xa4407a8295093a 0x1420d6c1ad136e))))))))) (q (q (q (q (q (q (q (q (w 0x16c1e788fb02e2 0xd5c19d849b05a2 0x8064db80f51032 0x1bf206cc0d90fe9) (w 0x200c402855d105a 0x1bf64c5878e852b 0x1bf44f58aa30b15 0x1ad436088630b92)) (q (w 0x27ac45d86e88dfb 0x22ee3fa87ed1002 0x14412e86fd0ac9 0x7c414a88bb015a) (w 0xf3c2d485530442 0xc2c5188581057e 0xe6c19d848d00b6 0x102c1ab835f074a))) (q (q (w 0x26dc148820101ea 0x1ba440041f1835a 0x11a41cdc55d0fea 0x1a1c44485810616) (w 0x107c15f858b0db2 0xc2c0d68201052a 0xa442c081f108d2 0x6b60d68497136e)) (q (w 0x7c619d832f07d1 0x11b2100c8d70fed 0x8043fe46fd8dc6 0x1bf644986fd0403) (w 0x43c45dc33b079d 0x3c4db898b81fe 0x3fa0d6c1ad00ea 0x12643e34aa7821e)))) (q (q (q (w 0x1d403b82dc9553 0xb6416b800a9557 0x13c41528902955b 0x13fc3d54aaf845a) (w 0x2ace532855e9563 0x1b8c3fb84bd0ff9 0xb4c16a800a956b 0x3c4c58a8e956f)) (q (w 0x263a4c5c46900e6 0x2abc3cc498f844e 0x2a557c7ad0f6a 0x262e0d68a351316) (w 0x1b2a55cc33b0bd5 0x5c40fe4abb8ad2 0x84410a831300b6 0x2c547829101ea))) (q (q (w 0x11a44c581ad146a 0x15c02c82bc835b 0x2af624c87fa9317 0x1ada55fc6e30af1) (w 0x1ba37ec55d0dfa 0x2645534ac18606 0x1fe446b87fe9587 0x2b1e0048014958b)) (q (w 0x22ea564c7110dc1 0x2a3c0998acb9586 0x1fdc28187ee959b 0x263e4c78700959f) (w 0x32a568c0a900dd 0xf3c42385eb0152 0x1a1c444839a95a7 0xa5614a858b0db2))))) (q (q (q (q (w 0xc06496830100e1 0x107c15f830b0529 0xc0c50186e0852b 0x25ea14ac2d1052a) (w 0x124c505801514be 0x157449889b50916 0x1a242e486bd08d6 0x1974261846d0d16)) (q (w 0xb4c40c800d132e 0xb7a1cdc40b057e 0xc2c14a839b1582 0x102c1488581146a) (w 0x6b454780fd0602 0x1dc16d4295959a 0x6e00d86ea8737 0x1f1a245c8611049))) (q (q (w 0x16d2375c7c309f2 0x102a444c0090746 0x1fb2501c82b0602 0x2af64018801157a) (w 0xc0c037833b1085 0x2b2c2064ac1835a 0x19242f589fc9597 0x542a9849b0442)) (q (w 0x224c2e4846d0992 0x242ae86b70d82 0x2b4c16d49fd801a 0xce419d89fd0cde) (w 0xc2c56585970b2a 0xe44cc885f057e 0x206c0068009113e 0x6b414a8a351582)))) (q (q (q (w 0xa5451a881b132e 0x214c2e24acd9582 0x28d456682dc95a7 0x165416e4acd9582) (w 0x2b04566857b1596 0x258c0044acd946a 0x125c248852a95ab 0x59449a80148a57)) (q (w 0x2b5e4d684710992 0x1c451a82d1142d 0x2b34415808700de 0x171256cc1ad052a) (w 0xafc277852b1146 0x14ae32f806f00e2 0x1af455c82810cb1 0x19244fe8ad70d12))) (q (q (w 0x5424b849b0b8a 0x14ac230890f0932 0xce44cb8ad90cbe 0x72c14885810676) (w 0x299c206806f00e2 0xafc18580871056 0x28d45668295035a 0x265c15f89fc8503)) (q (w 0x17ac2e489fe852b 0x1924264846d0d16 0x19bc24b849d002a 0x15ec15f8997052a) (w 0x111c18183390676 0x6b418585950b2e 0x2b341408ac11112 0x107c5694295946a)))))) (q (q (q (q (q (w 0x243a295c65f00e2 0x125c24880150932 0x1c432f86730a56 0x22240d682bf061e) (w 0x28d456682811582 0x261402d41ad852a 0x160415a82b70522 0x10420d6cacd035a)) (q (w 0xa0603a8133125a 0x2432e84c3118d 0x24c414ac00d0016 0x16ac44d42b5932e) (w 0x14ae234806c856f 0x2212344c2690491 0x8742cc488584c6 0x228e13382489113))) (q (q (w 0x26620dbc1b70f7d 0x110c1f44985826e 0x209e413855e93fb 0x1b2622385210d91) (w 0x110c4fe81910b31 0x27fe4f58aa28323 0x7f2140c13b0501 0x140c3f94a6782e6)) (q (w 0x13cc3f44ab98fd6 0x87a55ccab909f2 0x58428e859b0a96 0x152e23581630016) (w 0x102c56580751259 0x111c22482b49583 0x2b4e16287c4959b 0x1bb256bc2c50f95)))) (q (q (q (w 0x2b0a56cc40f0bfe 0x2a3c1e78adb826a 0x2b7e560833b15bb 0x2b863e98ad31155) (w 0x17ac05486d51509 0xcbc4fe8469079e 0x6b456f89dd0676 0x2a16561824a93fb)) (q (w 0x11a41e780a90ced 0x27f656f89fd0676 0x103456580990a55 0x102c56d840e95c7) (w 0x191c4b7866e95cb 0x2a4234865f0c92 0x2252323cae3083e 0x191c1e746498856))) (q (q (w 0x191e56f833b13fa 0x191a4fec0f90a55 0x25c38846478936 0xc4c013471187da) (w 0x166a574c58115cf 0xe944964aeb8b5e 0x2b7656e8ac095db 0x912577c4990f6d)) (q (w 0x2bb42054af182e6 0x118424f4af38b3e 0x1b257acadf0c8e 0x2b8c1e740f981f2) (w 0x2bde56f833b15c7 0x265c00589050029 0x2be645c89058012 0x24c257dc52315d5))))) (q (q (q (q (w 0x112457d8af995f2 0xcbc0d6830b0d92 0x2bdc3238adf0672 0x1c46234871095f7) (w 0x243c00589ed14fd 0xf3a4f6c009132e 0x2b7c19d832f0e22 0x7b4572824a95fb)) (q (w 0x12e4234815b03a6 0x114c22b807706be 0x125457b8afb15fa 0x56e3238adf15ea) (w 0x111423488430dc1 0xcec57b8afb02b6 0x2b9445d415b95be 0x74e5608447125a))) (q (q (w 0xd20f6c27903ed 0x2ba40ad4097812e 0x114e35a8ab282b7 0x1f52323c0270b01) (w 0x912560c79d010a 0x10ac3df4adf84ce 0x6da57ac2c515d3 0x2a7440141b79212)) (q (w 0x2bee16287c295ef 0x14e204dc09b0069 0x140c57d4afd897e 0x242257fc58b15a6) (w 0x21fc50b4b0189f2 0x2a404b806f00da 0x2b741e786c908d2 0xce619c832f0676)))) (q (q (q (w 0x924364c15d03ed 0xce40ad4b0384d6 0x1d4561415b835a 0x2b94547892d0673) (w 0x1c4423486e0960b 0x2a4197815b15c6 0xf3c582833b079e 0x1b44f6415b8676)) (q (w 0xf3a197c06f00e2 0x82c2eb46e195ca 0x1fd427f87a28e23 0x171e2e386e893db) (w 0x19bc33980710529 0x7240e581c501f6 0xac402d82970532 0x2bc054830b0626))) (q (q (w 0x56c42481ad079e 0x72c23542958676 0xac402d82970392 0x56c0d680af0626) (w 0xcec14a8491079e 0x1fcc04287a282b7 0x6b634b84aa810b 0xa563fe84f31009)) (q (w 0xcee25f890712a5 0x10341bd80f500b5 0x171c40049078816 0x87a571c7f512a7) (w 0x102449041818302 0xe741d585529243 0x7141588296960f 0x2bfe57f85869613))))))) (q (q (q (q (q (q (w 0x1ed2542ca011509 0x26aa585c5870a06 0x23b43d44b0d82ea 0x2c461ff85ea961f) (w 0xfba0adc30302b5 0x1ef21f7c039006a 0x3ec2084b13858a 0x17543fa4b15801a)) (q (w 0xd740064b178fda 0xd761ae80709633 0x16a2e2c0090b89 0x103420580f506b2) (w 0x28be2238a2e9637 0xf4a1aec35d1031 0xccc1f54819815e 0x2f401a433387e2))) (q (q (w 0x29ee1528a7a817b 0x2c7613082630f05 0x2c7e06283210071 0x102a346c68d08f1) (w 0xfa2514c6971452 0x161c18a841f07e6 0x140c34786d70baa 0x2c8e329830c9643)) (q (w 0x131c1044b25899e 0xc1a884a9095e 0x906312861f0482 0x9ec13e88df15ad) (w 0xf6417d831c964f 0x7044ba42fb872a 0x2c9c120c241009a 0x187c32b82fb0ab2)))) (q (q (q (w 0x21d401788210bca 0xf6609383950d2e 0x100c1ec8a290ef5 0x5e40bd8895083e) (w 0x175435b850310b6 0x218c4f586bd0d26 0x15621ecc55f0d6a 0x195c48482fb0482)) (q (w 0x140c41085e50c3e 0x1a5c0bc817b005e 0x5e64f58127072a 0x27c13480dd1421) (w 0x1d7c4e982450c6e 0x24240b2829f055a 0x2043ad81a705de 0x10c03f804700fa))) (q (q (w 0xf642ba8179008a 0x218c44685c90baa 0x1afc360887d0d26 0x225435b86bd0d6a) (w 0x140c201855f10b6 0x224c43a855482f3 0x5e613081788483 0x5fc17d81570ab1)) (q (w 0x1942f286150cae 0x27ac1ca82c7024e 0x1ad434988630baa 0x157c42d86b70d7a) (w 0x10ac3ce42ad8a06 0x1a4c20e817711ce 0x1e643c1855d0d7a 0x1d5c39382ad04c6))))) (q (q (q (q (w 0xe3c3a289c285f7 0x20ec1ba81e1021a 0x1a1c46486e911be 0x1b5c34b88750db2) (w 0xbec47c438f8b0e 0x270a0bcc50302f2 0xa940e042fb8722 0xbec41d84ad0a16)) (q (w 0x177402786230cc2 0x7840b38375021a 0x1a5c46486e911be 0x1c0c3b5889310ea) (w 0x224442442fb8986 0xafc57d888101ea 0x56c4c38aa28723 0xbec3f78a5b0a8a))) (q (q (w 0xbee201855d0d6e 0xdd4086881f00f1 0x232437488df02d2 0x1cec3b5889310ea) (w 0xe4434f40798e06 0xbec44780790fde 0xf3203cc1790f42 0x10ac3e983f303e2)) (q (w 0x212a0bcc079083e 0x106c2db41eb83d6 0xc2c47b815a83e3 0x106c20c8a2685f7) (w 0x1afc449867f12fe 0x1c1c39f876f0d6e 0x1fa42c3850f117a 0xe4635a88630fee)))) (q (q (q (w 0x151438088490f89 0x1ad4431839114b6 0x1e43d1817913da 0xbc23d40798a5e) (w 0xdd423641798062 0x27021c8c89309a2 0xe5636085c90556 0xf6623484670ced)) (q (w 0x18de23484670d01 0x11b232bc1cb00b5 0x247c125468186ee 0x252414c81cb004a) (w 0xafc56b82b1052e 0x5ec28784788d3f 0x10c40f888128e8b 0x3d432b41f1885e))) (q (q (w 0xac432bc299052e 0x223e33183b49097 0x195e32b895d1531 0x191c1ad83bb0709) (w 0xe2c23b48f789ae 0x23de0ad88f68717 0x18da47cc00912f5 0x107c41589870856)) (q (w 0x25d60ad80790c6f 0x1b941e989fd154d 0xbb24bdc40d010e 0x25ea4e0c07f0102) (w 0x56c03c8975083e 0x27e410581f092eb 0x21d41c8869310c6 0x27b635b86bd0d6a)))))) (q (q (q (q (q (w 0x247c45c82fb07a5 0x107c4ba84db081a 0xc4c1c2497580f2 0x13641ad83bb8776) (w 0x25d603c897509b3 0x143428789f9144d 0x106443a88630cfe 0x1ad435f88950836)) (q (w 0x27f62ae82630d6e 0x212c4b7875f0f0e 0x5e42c582bf0d3e 0x224c3498863116e) (w 0x157435b86bd0d6a 0x1e043c1469f8f02 0x1c9c3ab87a913fa 0x25d40ad869f0dde))) (q (q (w 0x1a7e297807909b2 0x162c15f884b15f5 0x9942af86b510c6 0x1e840ad87810f1a) (w 0x25d403c84d90d3e 0x206405788ba84cb 0x994377c95f0d3f 0x135c323426580f2)) (q (w 0x1e603c84d904ca 0x9964bf85bb13f1 0x15dc0278b2508d9 0xaac4c387d706e6) (w 0x1c3c12f814505d2 0x25fc3c087930eee 0x1a1c335867f0b92 0x162c36c86dd0dbe)))) (q (q (q (w 0x136442582bf0c6e 0x2a423483ee89af 0x2bdc1f9846707a2 0xed409f43ef883e) (w 0x13c2db86671026 0x1f241f7898e827f 0x1e9c3c0879309ae 0xfbe03c880102b6)) (q (w 0xe3c2c3889d162d 0x1fd428187770e1e 0x2c8454e438f8fda 0x1fd43f685031452) (w 0xe3e201838f083e 0xe3a26bc98715ed 0xfbe03c880107de 0x21241f745bb91ee))) (q (q (w 0x1e4c12f88108c6f 0x16041e6829f07fa 0x135c2c386df0b92 0x1fd428186370f92) (w 0x1fb40ad83ef0b76 0x1bbc1f7c0790f4e 0x1e603c8801071e 0x1e427080270afd)) (q (w 0x299a03cc3ef0a8a 0xe3e15782370396 0xd921f7ca3300b5 0xabc57844d780e2) (w 0xe3e26d838e8b77 0x29c226dc81f0e01 0xb2448d410b8216 0x1e624d80788c6f))))) (q (q (q (q (w 0x8c0888a8f07a5 0x15fc1de857b1122 0x85610a8298877b 0x1e0e03c88451005) (w 0x20ac04384690cbd 0x141c0a88a228cbf 0x20ec25688e10832 0x1c5c3bf840b0692)) (q (w 0x9ec34c87f11006 0x15e408682a90ff2 0x1e0c36688050df2 0x197e03c865f00f2) (w 0xa2414682c301e1 0x6000823d02a2 0x12ec37c815b12f5 0x201432f87cd137a))) (q (q (w 0x3c63c186cd00f2 0x216a0a8c35b0561 0x5c449a428982ee 0x15142c0428d8392) (w 0xf261e480f08cbf 0x3c432fc65f0afd 0x28d412a87bc913b 0xf4c4fd8ac30486)) (q (w 0xaec270815b081a 0x3c444e83c9004e 0xff42f540f180f2 0xed41c6838a8793) (w 0x106c22f85b70cca 0x1e5a1c5c1450832 0xbec4bf838b0f02 0x1adc35e88930d26)))) (q (q (q (w 0x14bc3c18ab10cf6 0x1fc440187170efe 0x1eac40280f1083e 0xc322f5c49b00f2) (w 0x11e4267838d11de 0x8140ce819b08e2 0x117c06e80d7024a 0x5144dd86ab06e6)) (q (w 0xa7c3ed83fd0f2e 0x197c4c383cd013e 0x19fc2e482fb07a6 0x224c3498669111a) (w 0x1af435a86bf0d82 0x1dfc130855f0d6e 0x1eac20f87f10e9e 0x1e440180f10bd6))) (q (q (w 0x2c043e540798936 0x5340bf40f18ffa 0x20ac30a8467065e 0xab416380650fee) (w 0x161c43389bf0862 0x13e442d877b0e96 0x6762c3841f0ffa 0x27f417d87810f21)) (q (w 0x1dcc35b89ed1126 0x157424c87430e16 0x1ff427c819c855b 0x3c43c0879504c6) (w 0x1ad4449886305f6 0x157415681950d6e 0x14dc28081f081e3 0x1aa44fc84590832)))))))) (q (q (q (q (q (q (q (w 0x132435b86bd10ea 0x1c0c39d876b0aba 0x140431b419d8fde 0x26fc2c584190836) (w 0x21d443189f90b0e 0x6742ae86b70d6a 0x127c07887eb0fde 0x5aa078c079157a)) (q (w 0xbec3c0419d8c1a 0x2af42ae86b71126 0x2b7c3de42ad80f2 0x59426480e5053e) (w 0xab43cb82631522 0x1ffc4028abd093e 0x2b62078c0f100f2 0x251415980271062))) (q (q (w 0x24f4426857b0afe 0x1e607880790b5a 0x3c607a84b307dd 0x5ac4e186310c1d) (w 0xcbe0e585c0855b 0x27aa1c6c5e30afd 0x2b941e943ef8bf2 0xacc013838306fa)) (q (w 0x1a62259c57f0af6 0x80c29c45e3908a 0x1a4c35484fd08f2 0x17e62d1893c8bd7) (w 0xac419782d107b1 0xe2c32843d99096 0x18e432c8673002e 0x25ec572841f06c2)))) (q (q (q (w 0x17e429783d30dca 0x75c23483d90f02 0x19fc35e869309b2 0x1e40ad855d0d7e) (w 0x183634f805a87b3 0xf6637784d907b2 0x1702318c92113b9 0x166225bc0fd096e)) (q (w 0x2b0c1e945c18a22 0x1966234806e8c6f 0xf4c561813313b9 0x15140ad869f881a) (w 0x25fc1c546ef80f2 0x1f0c3cd87870717 0xe2c3c747038dee 0xe2e3f487070f46))) (q (q (w 0x1c0e31c87030dce 0xf4c2a5830915c9 0xf642a2815b0ed7 0x1bbc2ca8449088e) (w 0x4dc19946ef80f2 0xfcc0c847838886 0x64622189dd0f06 0x1e41ec81d30d3d)) (q (w 0x19fc1e4870283a7 0x1afc44988750d26 0xf6429786b70d7a 0x157424d81d3083e) (w 0x147416c899683a7 0x265a34fc59913ba 0x1a7c22486d5150e 0x1eec51787810bfe))))) (q (q (q (q (w 0x157435b889305f6 0xf6403c819103a6 0xb5c2cd41d38dde 0x296432f469f8a3a) (w 0x1e40e986ef8cea 0x15562aa87ba83a7 0x9e444988750f6a 0x168c2ae87810d6e)) (q (w 0x150c4ed854502b6 0x1e40e983d90936 0xe14584860c8a87 0x15242a58309001a) (w 0x1124223854502b6 0x12b22a4c0790b2a 0x6e432d84ab0726 0x4340f08297119a))) (q (q (w 0x232400f8375053e 0x7e37488df0986 0x74c1ec85490a85 0xe4e16889dc8373) (w 0x35c0bd83db08f5 0xf4c2db809f1026 0x10a40a284190836 0x298c3c7897f085a)) (q (w 0x126c3c087a30716 0x1a4c446867f05f6 0x1adc35e86bf1126 0x1c1c3e987f70aba) (w 0x14bc3f4876f0e7e 0x6e41de819107b2 0x9e42aa417b80f2 0x224c43a82fb0f02)))) (q (q (q (w 0xe4c0c8c55d0d6e 0x6e41de81d30936 0x291a17dc17b00f2 0x6441c5c2d114d6) (w 0xbec22384490936 0x6e41de81d302f6 0x1b94337417b80f2 0x15140ad846708d2)) (q (w 0x6e616b85c48323 0x1fd20e9c6e500dd 0x1ee20c8c17b0322 0x5ec03c893105ae) (w 0x14440c885c10b36 0x6460bd80790fea 0x1e043c9825f0241 0xc2c15f849b0f4e))) (q (q (w 0x237c36885c90b8e 0x5ec40087c9054a 0x11243b542fb8322 0x1e417d89dd088e) (w 0xa942e3830b0942 0x6440bd88010f92 0x16a0c8c0790dde 0x3d41488357051a)) (q (w 0x20ac206840b06ba 0x64416982d50b8a 0x1714517807902f6 0x1e40c882d305aa) (w 0x1a5c00f428d82f6 0x1ee200fc89310ea 0xa344ee429182f6 0x18c425c428d80f2)))))) (q (q (q (q (q (w 0xbee0e7851d05a6 0xbee17d85451271 0x111c2a4838b0521 0xa3449882fb0892) (w 0x5ee0bd80790322 0x2b0a0c8c6370819 0xa3620683d30266 0x16ba148c82b00d9)) (q (w 0x2b2c0c842fb82f6 0xe4e099859e8717 0x26f4004800b1371 0x24ec1c543d9947a) (w 0xbee03c82fb0b3a 0xe2e03a80730a51 0x2b7a1edc98b06c9 0x12c4323442d82e6))) (q (q (w 0x150e17d840b06b6 0x16a2a2c3750d01 0x13c450e45498222 0x155616c859e8a97) (w 0x16021cdc0750735 0x280407f85c1928a 0x1f522e3c5550bfe 0x1f5450e87d109e2)) (q (w 0x18c64dd87908c1b 0x1ed43db854b0f65 0xd242ae86b70d2e 0x103420585c70a97) (w 0x5ec2a182fb00f2 0x10b615c842c85f7 0xe944ce8a730a51 0x150c17d849f0816)))) (q (q (q (w 0x152c20542fb82f6 0xbee0bd854305f6 0xd922a5c1450f1d 0x23b43cd4365874a) (w 0x6e42cf46378f8e 0xbec03c87b90aaa 0xab20dcc0791036 0x14dc37883710712)) (q (w 0x1aa434d81bf1106 0x2b8c19d822b0d0e 0xa9448186cd0d9e 0x1fb42788801137a) (w 0x1a8a156c7f5097a 0x171c3dc433b8d2a 0x6540dc82ad081a 0x1f2420187fb093e))) (q (q (w 0x1e603c817b05f6 0x3e604380f90819 0x228c3dc41b988d2 0x1a64343846f02ca) (w 0x102c56183490de2 0x1e41c587ed081a 0x1fec24f87f5097a 0x1e617d817b0a86)) (q (w 0x2c0c50d8467012d 0x1e2156c26b08d2 0x2aa43e642fb892e 0x150e2818a2a86e3) (w 0x2aea2aac09703ed 0x15a42aa846907b6 0x102c191832112ee 0x1e41fc833307d2))))) (q (q (q (q (w 0x2b1a199c079093a 0xfec15b43db8016 0x171e24e82ac856f 0x32a340c3090815) (w 0x26ac12482d9015a 0x11ac0b0815d108e 0xccc2e385ff0d02 0x1e413582fb056e)) (q (w 0x2ae427887f88667 0x1ba657787ba8da3 0x19da377c3fb0799 0x13b40fd81f91202) (w 0x1bbc0ad8313061e 0x56c1e644ed88d2 0xfec27684e50e07 0xcce199807905f6))) (q (q (w 0x13b63fe84f91009 0x23b23b5c5a714b5 0x20745824783897a 0x10341e6810f02b6) (w 0xccc4a18567079e 0x18c117407980f2 0x18e22f82eb076a 0x5220adc26b0add)) (q (w 0x167a096c119025a 0xd1c17f83a90736 0x89c455422f868a 0xcce1e283be844f) (w 0xfe41f58b1f07d1 0xf161be84e8877f 0x136a2b3c42b1299 0x10a41aa44db8856)))) (q (q (q (w 0xbf62f482fd07ba 0x11e21aac4fb1025 0xbba0bec4fd02fa 0x271a214c07f0102) (w 0x208a2f4c2c30282 0x16dc466881302fa 0xdb61b689c282fb 0x1b42091c1fb0245)) (q (w 0x2c51f46d188ea 0x38e20080e28fa3 0x2412078c0f100b5 0x2b741e64845801a) (w 0x1a8650986a0909b 0x1b4209fc639027d 0xb5c51d46d18a5e 0x2276063896a9107))) (q (q (w 0x1f2a45dc5ff1401 0x13243ff48ef86e2 0x466079811891ef 0x26aa481c4970ae5) (w 0x23f4423490582ee 0x11a401249359332 0x260423385549273 0x240a49dca7304aa)) (q (w 0x119c32c44018802 0xa441b08b149207 0x2722148c0730892 0x4fa481c90301fa) (w 0xbba4a1c14506e6 0x16724b5c5391222 0x11da4b7c44905aa 0x26bc0ea49758632))))))) (q (q (q (q (q (q (w 0x26644948a1692ef 0x1374078492991fa 0xd406740f19092 0x257401b806f00da) (w 0x33e15980f1065e 0x1042078c1450f2d 0x54607e84b702a2 0x1972197cb0f0ff9)) (q (w 0x212208c82b1636 0x18f435540858a96 0x163e15f858e896f 0x22ba1c6c38d0af5) (w 0x2c2c3d9463d8182 0x117c33c894c92bb 0x1ed425e87b68cf3 0x1fac3c187a092f7))) (q (q (w 0x26be16689ee9303 0x10324dcc16104b5 0x26043f449bf9226 0x1b6c35786a908ee) (w 0x1ef455c895d0db2 0x270e164872092bb 0xd141a1837f0475 0xd1624b88c28687)) (q (w 0x90c10ac2150535 0x11145218009013a 0x11a401c80fd02a2 0x8d40c281b486ff) (w 0xe401a83f0836b 0x1cfc3b785d6846b 0x12643c845d78e0e 0x23bc3e149c78f1a)))) (q (q (q (w 0x71458d806e91df 0xa5a4e4c82b039a 0x7a611c81e903e6 0x1e524eec3590709) (w 0xb4c49449c7938e 0xde41a049ed85aa 0x102c50180390042 0x2c6420549ef9056)) (q (w 0xa724fec07700ea 0x2846039897792ee 0x28da511c18f0911 0x118c0374a2785a6) (w 0x9de13b86b2945f 0xd0a519c00b08d5 0x10427283fb0e06 0x1674221876d00ce))) (q (q (w 0x19e2fe821d0966 0xb4c1fd884d0ad9 0x19e3b880670b36 0x266444f884705b5) (w 0x16642cd844913da 0x19e03387710a52 0x19a2ddc2750b75 0x119c0e940679536)) (q (w 0xf3c1818ad083a7 0x112416d8703879a 0x11a41fd856d00f2 0x148c50b484d80ce) (w 0x16742cd811f0892 0x24a2426c067109a 0x14844f6489f888e 0x28ec44f85989477))))) (q (q (q (q (w 0x24a244fc90312de 0x240c4b7889f023e 0x19c1568067109a 0x2abc3d940678eda) (w 0x169419587bb0f6e 0x1eda08fc0670b42 0x1a1c4d6476d8992 0x1b361fd89bd0d9a)) (q (w 0x28f41fd84690e05 0x47c3dd876d0d9a 0x112422385a50b42 0x27dc117411f80ce) (w 0x1e403385a50082 0x1e619583fb023e 0x47c03c89bf1081 0x54403840799622))) (q (q (w 0x1d4148411f888e 0x51c08983ce82a3 0x2400680208227 0x8be44989ac8043) (w 0x13c411786a511d9 0x1ecc1fd87990f6a 0xa4655a832b0f6e 0x240c233811f1251)) (q (w 0xa4408fc46902a2 0x19c2d080790b4a 0x211c485825280cf 0x1b542cf407984d6) (w 0x5d410d89d91436 0x111c224800c82a3 0x5440c286810523 0x17fc03c8161006e)))) (q (q (q (w 0x1e6588806704d6 0xd0a0a8c8ff04b5 0xab403c42ff85fe 0x26aa03cc06704de) (w 0x28c41df8aad113a 0x19c03c84431082 0x1e616b8a5680cf 0xf321dfc46100cd)) (q (w 0x293451780fd151e 0x15b422384490b22 0x19c23283fb0922 0x118c4f74681877e) (w 0x1dc423283bf0d02 0xf3a1dfc0670922 0xefc1fd86ef160a 0x2002033c06708c2))) (q (q (w 0xd721dfc7f50986 0x178c41d435d88ca 0xd722f1c5c5132e 0x26542ae435d9056) (w 0x168c1de4681897a 0x1b36146859e877b 0x1c0e3fe8a1d0fed 0x1c0c55f883b0d61)) (q (w 0x1f12381c8750d2e 0x1194036476d91be 0x7ec480484d88c6 0xa44519489d83f2) (w 0x1bb244fc449088e 0x17062ff8a010b82 0x2c0e68ab7052d 0xa4c41985808ddb)))))) (q (q (q (q (q (w 0x240607d89289067 0x3d441982d1143d 0xe4a419c40b081a 0xa4c2c043938716) (w 0x248426e84b9081e 0xa4e2c885950cae 0x195e01e88bf0f09 0x11b418686530ba6)) (q (w 0x1afc44686b71126 0x20d245fca650aca 0x238445f8165032a 0xdac1788a45013e) (w 0x3f402d825b00de 0x23fc0e281cd0426 0xf2450f82b31102 0x19c25d84e5128a))) (q (q (w 0x242e42482d30886 0x19c48582d315d5 0x118c232806e9217 0x1eec00f87b4928b) (w 0x157435b85af148e 0x111c485892892df 0x1041a0490b8892 0xb5c5754995893e)) (q (w 0x133c1ba88be935b 0x19a435b889308da 0x22fe53285650d6a 0x2654182c3050e19) (w 0x18344bd88bf032a 0x1adc34b87b5128a 0xd2404f841f0aca 0x22fe1e48a6506f2)))) (q (q (q (w 0x96c0c58309006d 0x1b541e98ae5117e 0x16541e4890b0886 0x170201bc0670966) (w 0xc3c547806f08ca 0xde4858449006e 0x1edc3d986f10f69 0x25142ae86b70d2e)) (q (w 0x242c1e98ae50692 0x92a2e0c037156a 0x2a3c50087658eca 0x2ad422485c1160a) (w 0x291a2e0c90b006e 0xdc2e082d70b5e 0x111c22180670daa 0x292201bc3c90892))) (q (q (w 0x1bf42e0c647004e 0xc4c54780f300b6 0xdc37280a90616 0xccc18f83dc806f) (w 0x12a437881bf09ea 0xf4c5728349095a 0xdd4186864b0caa 0x19a4236830b099e)) (q (w 0x1adc35a88930d2e 0x5c01484bd0aba 0x29e451e80150cba 0xdc14880090016) (w 0x111c221841f1216 0xd2438140378892 0x1b9436a896f15ca 0x13bc223840307a6))))) (q (q (q (q (w 0x1adc22487810b2e 0x157435f867f0c72 0x107c01b85910966 0x1bb22cbc44300ce) (w 0x57454286558562 0x103c37ec5ff00de 0x165c187831312e6 0xdc22484470a4e)) (q (w 0xbd441f836c8b2f 0x1a042f18acd0762 0x2400580150cba 0x164425985970522) (w 0x19c201803709de 0x254a01bc449088e 0x19bc376829f14a6 0xdb622484470b6a))) (q (q (w 0x287c109825b0f71 0x165e033893105a6 0x73402d89dd0cdd 0xe1415841c5838a) (w 0x71414e82970812 0x7c3528537075e 0xb4c2cb880109ca 0x12f449887770806)) (q (w 0x1e0437286d51032 0x1fec3f684f10886 0x1ee20e2c0670fea 0x24c4259859514e6) (w 0x26f4400459780ce 0x265434d86cf0b2e 0xd241bc83050de2 0x1fb40e287c915ca)))) (q (q (q (w 0x12f437283d31496 0x19c22187f50ff6 0x13a20e2c781006e 0x1ee2182c6470b82) (w 0xc1437e8527135a 0x111c547836d160a 0xdc3fa89310892 0xc4c187830b00ce)) (q (w 0x2afa01bc1c512e6 0x17120e2c4a91072 0x289c2f38525151a 0xdf426b436d80ce) (w 0xde6424840b0dca 0xde42f3847f13dd 0x11fe033846508c6 0x5ac30785d10cad))) (q (q (w 0x2c641bc88e1029a 0x1afc1698195111a 0x15940eb8297106a 0xf140f781f9013e) (w 0x102c07d8a650976 0xacc42483d31066 0x19c01b8781081a 0x1944378801486f3)) (q (w 0x29d2208cb1b0822 0x247c1ab8411156e 0xf4c3728ab500ce 0x1046206840b0692) (w 0x179a26bc9c913a1 0x135c58c836586ca 0x1a5c2088059055e 0x103407d855d0d6e)))))))))) (q (q (q (w 0x19c01b847f0816 0x202441342af86f2 0x212448384bb03f2 0xc4c158830b006e) (w 0xd942054379855e 0xd96189830f00ce 0xabe01b82af06f2 0xde603388330f71)) (q (w 0x16e405b82e10251 0x1a1c2ec8721029e 0x1a6434e81dd0406 0x1bc40e28975104a) (w 0x261c1a480e70fae 0x116422e840b081a 0x14e429b83b30836 0x13c4514868f0d4a))) (w 0xde4400836d0fda 0x1ddc3a3870f006e 0xabc3fa87fb097a 0xe780ce)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,777511577262185825676904652828),(3,17613853160288775911932482322849480708),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,106663500726277),(13,153941828894725),(15,126037527299814958069137424),(16,927837191622869129),(17,1139543212782231701),(18,94569275629730),(19,16980213949),(20,106663500726279),(25,106663500726289),(26,106663500767378),(27,1148549862080110811),(28,109414427410578),(29,17716936713),(30,17717067785),(31,1035915882070867992),(32,11275534473),(39,15089778950057228369924),(40,112162736898212),(41,1441211808303480877),(45,13691617436),(49,3925388547617817375448307576290143029193670688),(50,14942214005766452543494),(51,17114800347),(52,8120729636),(53,66528037658660),(54,106663500832914),(55,106664373272722),(56,113812473921682),(60,1153061707843035311),(61,16980074605),(66,792354169325653168489388015672),(67,129207516225731),(68,1720444884228071483),(69,210015244574767),(72,1270064574820999191),(75,106663500767381),(77,106663500800151),(80,151734483853330),(82,1253523),(83,846764701413228691),(85,9335119983614356635794),(92,193132549882357634578994298886),(93,1252047977422446610),(94,873798943896707223),(100,67103352950425747769720981),(101,963857191877664914),(102,1004420376862851223),(103,628950013702600819973387935906),(108,9150639029325103300719),(113,9187528005630316191893),(114,563016481123041336),(115,9408920470159999140027),(116,15121510078609214046209153087049875460),(118,435580206647270394557213524506863172894724),(119,3858156880637391879129872562009310750438457350),(120,139648178307105),(124,1058467972920918175),(131,14647124667723489001476),(132,1441185969377509405),(133,1000352269940497351730329354269),(137,14496833694),(140,8080520668986196787347),(142,210015244001311),(143,140203504918715),(144,11806479191216354689049),(145,136905104220349),(150,7047502999208993161364),(151,12988048106798344429600),(159,479136183723361989739325511043213493846020),(163,10805821596),(164,10805821592),(165,10805805208),(167,195720317820963),(168,7896062248093343768728),(173,140754200363191),(181,1315075283132653602),(186,1035923583082487970),(188,24025817095),(189,1117025214377279707),(190,32702359267591966461027046038783956510260336836612),(191,1324083581899038754),(192,71938096822548198619160739),(195,8781695141206178521257),(200,999919526954352798),(201,196828621234214),(204,96716353235677842633973797),(206,1787953244006555682),(208,188421),(211,1333096278779002897),(214,1878061525001658410),(216,2292105426830165765949484571869188),(217,1441182670104338464),(218,72846340749794557503545480),(219,1720492717882990702),(220,129207516225695),(227,8781713157803979694253),(233,129205771034786),(236,1342104578082299938),(239,1441211807900737568),(242,981888083866927259),(243,1914088669464338473),(244,855786745417285800),(245,11476992165),(246,9150404808061968646292),(248,2576175533388375817046445634142212),(251,101166345371796),(256,13135216819544397938756),(260,1342104577746755623),(261,1720571878760570927),(262,2194800032385321308686015562851482927395126465505192361988),(266,103366643802266),(275,176480139796542),(276,13577366650333440614441),(279,27986165868),(282,999917327796682898),(284,97318457409704),(285,131955422773452),(288,229260523446379),(294,130304477339796),(306,8388976681),(311,16711606441),(313,11342741657),(315,16711999641),(320,1053962722549948575),(324,752167665607172152),(326,999919526954393786),(328,1148540515224412334),(329,77682892889257429654266043),(330,9372081028500267327595),(339,208915598368813),(342,1121525515268055208),(343,9408920470159999066233),(344,13691756731),(346,42374254146953303543986015364676042820),(347,1144052860529279159),(357,210015244214303),(370,12617996332616565383199),(378,21743886405),(381,8892380108699918360762),(382,71286544731605811105251309416549482563),(383,594281345040995349531188568200),(384,1053953926456688786),(386,1139542662825214100),(390,178125984538690),(398,1468220762757849154),(399,1468229558850871362),(402,1148545463832141990),(405,2039977),(407,111230473644515311555035244),(409,14351958748145626693636),(410,197370860912702),(412,113811936993429),(413,3023211),(415,972891882010468488),(417,8855482109255216578696),(418,136905372663991),(426,970579147049783329211019296774),(430,9408879931166283129019),(434,77078319240438327830864069),(439,896368328881499156793367478314),(440,9372026955617991974970),(441,193520355352608),(444,9408979010358085116024),(447,39050514756261587397473790933752791192),(453,1080995317913796767),(454,140754468823227),(455,1085496715363328169),(456,27985420365),(457,77077876491556762013655195),(458,1697925783156621341),(461,113812272791734),(473,202317723713613),(474,1513271052884099148),(477,132506990518474),(478,140204713058523),(479,1135043461243666541),(482,1080994218401947820),(483,122060488827027),(484,153),(492,940906973006998245636121542781),(493,8855365003568129228912),(496,4464503924089967542294),(503,38387342839901100647579680),(512,136905372401817),(526,1612358492768493606),(532,175925887434769),(534,139100503253161),(537,1540287703517159503),(540,1720444883556851791),(551,139652943790294),(553,226511610380409),(579,77077839584549566758051999),(581,1697919189107138598),(588,69827377897575),(601,17181941979),(602,117269973957713831009583108),(603,1715904446598553625),(615,1540282755446251587),(618,2515296122368746694291070814126084),(620,132506923524301),(621,69827109249083),(626,138554573168874),(627,4612194985665668546608),(630,9372081028500267327591),(639,25233924137),(649,72846488553457668425375913),(655,1148547113099706558),(661,129205636685970),(665,12617973797),(666,871606505891940995761164451872),(673,4686036004056456814651),(674,2916429),(676,112162871017627),(677,128653061865505),(682,873799494055248023),(684,27985068082),(691,1720444883825385559),(710,1720444884026638395),(711,7047228253789777281062),(728,1720444884228071511),(729,136901815623844),(730,120410080764051),(731,14499483139698522718212),(732,14647012050793696116740),(733,136901748433065),(734,307032101584110996091390001156),(735,15089787958356128956422),(736,139101912539284),(737,572015983461122086),(738,1117005968963780728),(739,1121525515469766839),(740,3547457),(741,27716632626),(743,3252489),(745,3350793),(746,1612358492768493638),(747,579387977797812130688010534940),(748,14610163604140780027908),(749,124825059142337090847719446),(750,14942204997467551956996),(751,1819486138717716498),(752,14351918195407746891782),(754,14610172612439680614406),(755,9408974521053518610654),(756,544968544220545055),(757,1914091971288031279),(759,3219733),(764,140204713058539),(765,3449113),(766,17181909145),(767,15705358483),(768,3547417),(769,3186971),(770,210015244632155),(771,3416379),(772,3416411),(773,3219749),(774,109416642148224890116423754),(776,3186983),(777,3252519),(780,3449129),(781,210015244501023),(782,3186987),(783,3219755),(786,3219787),(789,10330361346455935025160),(790,3285317),(791,3285319),(792,8855121769051915272252),(794,117572721930475793989894150),(795,111230030679463161708249146),(796,23623090193),(798,7932928714643200041113),(802,25233924121),(803,16980476108),(804,572023680512221240),(806,3219781),(807,3252549),(810,9408767331277846372510),(812,129205636817042),(813,3187019),(814,1053948976305422442),(815,139104396058812),(820,3383639),(821,3449175),(825,1135013769598091388),(826,140204713058540),(827,106664843034770),(828,4685954936513512472608),(831,3514721),(832,544997684701651024),(834,1441185969646010393),(835,3449189),(836,100616321048724),(838,115465624470716807497236583),(840,1121514517534335126),(841,3481959),(842,3383659),(843,3416427),(847,1153061708514123951),(848,7220805236920506040623262741954566),(852,3481969),(853,1441184869328953369),(855,3449191),(856,1053944575775555645),(857,136904701313177),(860,2891897),(861,1657386792527724585),(865,16711999672),(866,25636626463),(867,210564866211899),(868,101166345396372),(869,12617973923),(870,9408911456363674632378),(872,1144042955796766823),(873,3473529),(874,1004420374849577106),(880,120411020411066),(881,131957099831405),(882,1605779),(883,208915598762043),(884,1135039059707551847),(885,8855473085557985108026),(886,9408767322481753350302),(887,2040004),(888,13355951675504417628234),(890,896345364087651972125243048010),(892,1144042956669296749),(893,1724930340168548422),(896,210015244501051),(898,1720477324451766366),(900,128657491206250),(902,1035950524204638402),(904,4259929638372363518329334689455885696635027460),(906,128655075287149),(908,819747501359702073),(909,4686036004053235204121),(910,104465886814358),(911,8892402629996254372016),(912,279798931323641768027426439172),(914,1044957723593662600),(916,136354072600696),(918,139652608213087),(920,1540282755714834454),(922,195720250761257),(924,140754200355031),(926,17181909223),(928,1144046255203557417),(930,1612358492499599401),(932,1657386792661942313),(934,1441214007192395801),(936,2679109),(938,11216124833512066236456),(940,210015244443679),(942,12348530725),(944,1148557009375559868),(946,103364026114156),(948,968378385838825625),(949,16980582641),(950,14020579440595034406970),(952,17114800369),(954,792373507637275007030577659936),(956,855785096552456355),(958,12617810073),(960,1605785),(961,1657386792662163497),(1000,9335119983615162040478),(1027,981897980142665853),(1029,100066833408057),(1030,196825936879654),(1031,66525956866098),(1032,11806488197316097802265),(1033,14462598659850004201478),(1034,2089303612203088261587729672962052),(1035,15503966423),(1036,1605789),(1037,140203504918735),(1038,139104127639708),(1039,3137657),(1040,14462675234789779685392),(1041,14351864145614343290884),(1042,1612350796187099174),(1043,66527701794872),(1044,8781650092566125297735),(1045,122060489056403),(1046,3088741),(1047,1148557009375445199),(1048,140754468577483),(1050,1116996073896083620),(1051,11806461204855593074729),(1053,1630371791967707210),(1054,1630365194897940522),(1056,136904097587350),(1057,1769619),(1058,107603696185692318107680836),(1059,136901479940246),(1060,16980476091),(1061,1058466322647072955),(1062,15503450258),(1063,3137879),(1064,13209409044479287640143),(1065,69827109306430),(1066,15503909014),(1067,1148550411634393254),(1068,27649843256),(1069,544996034964029478),(1070,3088681),(1071,1148538315932745878),(1072,3088743),(1073,3383679),(1074,572023679438274616),(1075,4686017992406457630776),(1076,16711876777),(1077,100616656699542),(1078,25703686200),(1079,27918278712),(1080,210015244476478),(1081,210021687222334),(1082,3416445),(1083,1153061708514517182),(1084,69827109249086),(1085,14497194179),(1086,3481897),(1087,136901949841558),(1088,139100973129882),(1089,1148544913002389679),(1090,544997681479884825),(1091,3088705),(1092,1153061707239121071),(1093,13208440772759499882534),(1094,3514649),(1095,1747458233507364940),(1096,139104396091548),(1097,3416421),(1098,572023680512278584),(1099,18858582072),(1100,1720568580225490976),(1101,140754200232119),(1102,15906218131),(1103,9408893446363480285358),(1104,127005875314838),(1105,100616656683156),(1106,1153061707843354831),(1107,1153061707843297487),(1108,210015244476475),(1109,210015244443710),(1110,1148521271623344282),(1111,828762948092846230),(1112,1612358493171146790),(1113,1914091971287842857),(1114,1612358493171146822),(1115,2916357),(1116,2924665),(1117,8634112158326697738395),(1118,1720444883556876367),(1120,68727597793340),(1121,136904768684215),(1122,1765472632016846924),(1123,8121057348),(1124,195721459228708),(1125,210015244574799),(1126,14315015698961427202052),(1127,1261038683667218452),(1128,17181941947),(1129,1441184869865881625),(1130,100616455241791),(1131,195720653922372),(1132,140204713124076),(1133,12349374525),(1134,11806195463340117188633),(1135,208915598762044),(1136,8121057316),(1137,140754200363177),(1138,1212485),(1139,118209782268057),(1140,16980082797),(1141,1148520721666203814),(1142,1657386792662171689),(1143,9372081028507381481530),(1144,1423205656064114732),(1145,1630372891680661546),(1146,10920981429183024775176),(1147,1144046255204180077),(1148,927837192025522216),(1149,1116994424628641941),(1150,113261375971486),(1151,117658147291287),(1152,9408825879172513906843),(1153,1148547112294113455),(1154,136901949841447),(1155,999919527021469868),(1156,210015244632123),(1158,210022760964158),(1159,1035941175671111782),(1160,3023169),(1161,100065961246871),(1162,3800421137436423536662),(1163,1148557009375518942),(1164,210019539738734),(1165,569483248557709473859642834972),(1166,188186834760201105790816354310),(1168,8670974137770540777659),(1169,188574767890526),(1170,1148557009912447198),(1171,23892107372),(1172,1148531167227920542),(1173,119861331034202),(1174,128656686538949),(1175,999917328065355935),(1176,9408956492909703970936),(1177,1153061706769293471),(1178,1121509569195262110),(1179,77380661380308926557708457),(1180,129204160364709),(1181,1058450378386235567),(1182,17181941995),(1183,999917878961954975),(1184,1144036913717919918),(1185,58488303677168210531287598254144929796),(1186,15503581330),(1187,1040435979876753577),(1188,1058450378654703779),(1189,69827109437531),(1190,1720444883825385566),(1191,1720444883825385563),(1192,855787295844130979),(1194,1540300897656692806),(1195,8120844338),(1196,193528073011232),(1197,1067481766225600674),(1198,628946084140262211876436033606),(1199,132507057873052),(1200,122608164495519),(1201,129207516225743),(1202,1121499672852316308),(1203,122060220588185),(1204,13577312604388932247593),(1205,34156213174231239150141472),(1206,1720444882952609823),(1208,2039956),(1209,128657827389637),(1211,8633932013241286017178),(1212,94902890714777103783714842),(1213,131957100298349),(1214,118478235595455469220659206),(1215,195721458720809),(1216,111230030877621545312542822),(1217,193520355377181),(1218,113262516879511),(1219,1761476),(1220,9777116656828877504516),(1221,138552223965370),(1222,1441185968840581145),(1223,4686035996356653686809),(1224,1720444884228071486),(1225,202317723713553),(1227,1135020367473262716),(1228,113261375897751),(1229,1761485),(1230,8855513644349823500479),(1231,1153061708111470767),(1232,1148544913002586302),(1233,1153061708111732943),(1234,136904097587398),(1235,188180185631299740482142339076),(1236,1148521271623344298),(1237,136901949841574),(1238,77078319276470424458158255),(1239,842274297670394025),(1240,1761349),(1241,12617973913),(1242,16711647385),(1243,14698537114),(1244,104465886896278),(1245,66524614721561),(1246,208915598770235),(1248,175926021652497),(1249,2576145818595712983922730300653572),(1250,2629913),(1251,9298240003514221715480),(1253,1612349146651156559),(1254,1058450378587496602),(1255,9482775010346799063275),(1257,139100771614868),(1258,1441255788768591897),(1259,1441184869865873447),(1261,1148548761762881719),(1263,188022595969046),(1264,1148557009375445182),(1265,101167351193623),(1266,1720444882751512638),(1267,1540300897656692758),(1268,8892402629997260054577),(1269,1720444883825385534),(1270,140201558532283),(1272,1148536114761744543),(1273,188022595969094),(1274,14093884491596361850967),(1276,25502392365),(1277,102265051635863),(1278,122060489220291),(1279,115460902239311139005259838),(1280,851282594758877330),(1281,8634076146023091626146),(1282,1720444884026613847),(1283,1769629),(1284,572025879401316411),(1285,927837191354384408),(1286,119857371898005),(1287,544997684500004920),(1288,8633932013240480686234),(1289,23891640325),(1290,544987785875390520),(1291,113261912899742),(1292,140754468872379),(1293,8486331036854419472534),(1295,139100973129898),(1296,70126184012817579743232136),(1297,8781695141206178586799),(1298,106397868842559740739944480),(1299,1148544913472184495),(1300,15385584476995955048555),(1301,572025879535648827),(1302,1761433),(1304,14899929295),(1306,14698406047),(1307,1148544913472209071),(1308,963877533245440151),(1310,927843789497942074),(1312,4686017980310755983416),(1314,15906480276),(1318,8781695141206715383966),(1319,132506654990502),(1320,145655974592827369775372087065332959723524),(1322,65893504672012992762839186),(1326,103366442426531),(1327,1441214007326613529),(1328,1053959968133062742),(1329,1053925883809447993),(1330,100065759666233),(1332,1040432681274646678),(1334,1148519072331587750),(1335,1071983719336976550),(1337,104465886994601),(1339,2292112849937298661624139822972932),(1340,963883581633183830),(1341,4612194985665668538409),(1342,127006345191593),(1343,1144027566728003710),(1344,127008022913175),(1345,15503909047),(1346,837759701248860306),(1348,1148540514955804839),(1349,17114833137),(1351,128657558904986),(1353,1612347497383321638),(1354,1612347497383321641),(1355,102815747006615),(1359,1724940783850954777),(1360,1144046261109653599),(1362,1144052858179518559),(1365,139651869827258),(1369,206720401080441),(1370,138554573144173),(1372,1080992568865448047),(1374,9372081032906099441784),(1376,792354168587783369254035193888),(1377,102265185853589),(1378,13135225826743652696132),(1380,9371950410921632088210),(1383,9298212981914779746415),(1385,1053944575909773375),(1386,8670969634168966987923),(1387,1135009369202589759),(1389,122608030015637),(1391,103366375317668),(1392,14094366432287129591914),(1394,120410080755861),(1395,16980156605),(1396,963872583362273338),(1397,9408974521053518610622),(1398,131407344656581),(1400,103366442459305),(1401,9408893441965165158590),(1402,963872583362273343),(1403,1144050659156230239),(1404,347129889971856317912804862441721123029060),(1406,13577366650333441122352),(1407,14094366441083222614110),(1409,136901479956628),(1410,1053962722549907605),(1411,9445818463006825767088),(1414,75264118629069118711857314),(1416,2039961),(1417,139650191056955),(1422,92369178271801),(1425,224305472905282)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474264,get4 s2474264 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474264 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xabc073837906c9 0x21340c840e7806e 0x10340c883930dca 0xc12094c0e7006e) (w 0xa0416d41c5960a 0x7141b2420395e6 0x4a401b80e70626 0x39e149838c806f)) (q (w 0xd6c40c881d0c8d 0xdc1e980e715ca 0xdc481892881cf 0xf62094c449088e) (w 0x265c2ae86b710ea 0xdc03386591262 0x2b941b08449088e 0x39c01b86e507a6))) (q (q (w 0x240c07f40e78252 0x14ac0c840ff80e6 0x206437280ff1202 0xdc40d8087081a) (w 0x148c2f340e781ce 0x11dc3f740ff80ce 0x716469878c8253 0x2aa140c8d30f0d)) (q (w 0x1962055c64708d2 0xdc0738293861e 0xdc03380ab15f2 0x39c189830f0616) (w 0x2072157c449088e 0x9c05281490232 0x71a08cc0a90c8e 0x1024079805b113a)))) (q (q (q (w 0x26b405280cd013a 0x2a400485230232 0x110c2238449055e 0x39c189803700ce) (w 0x91c0b78278814b 0xa4e1498036855f 0x14ac2e288b91089 0x2ac4b1830b00ce)) (q (w 0xa4c01b830f0626 0x462055c0e7014a 0x29407f800f01f2 0x39c18980ab006e) (w 0x39c1e38ad481cf 0xde01b80a50156 0x29616b818b04b5 0x1ed43dd8639003d))) (q (q (w 0x2acc35b86bf0cfe 0x84c14b401f8f72 0x7c12a825b0486 0x1b9c3d6401f85a6) (w 0x1adc43a87b50f76 0x1ba055c7b91566 0x2b9405580a50612 0xdc1de8403003e)) (q (w 0x110c36a8067083e 0x227a00fc3d30f02 0x23f4005803910ae 0x111c01b801f0522) (w 0xabc542401f8892 0xf2436a80a51402 0x2c142218067151e 0xc4c187806f0caa))))) (q (q (q (q (w 0xad400f84470892 0xef4033801f0616 0x7e2248447006e 0x12340bd40e78dca) (w 0x8cc44e871e81f3 0x16d437080f300b6 0x14744b98313151e 0x111c224800901ce)) (q (w 0xc9200fc037003e 0xfcc49f40e78312 0x167c1698a1681ff 0x4664ed840d01f6) (w 0x704464819d0c41 0x1ecc51484ad0a0e 0x224c34b87bb0f6a 0x12ec3dc85610d6e))) (q (q (w 0x7f40ca825d02f7 0x1040eb8af1046e 0xac40a681710392 0xe84038834100b6) (w 0xee44fe835706ba 0xdc07c83bd0232 0xf24205834900ce 0x276c13d88190dca)) (q (w 0x46600f86cd003e 0x96c184816108d5 0x146c480828d0156 0x23fc08c85150a3a) (w 0x19c01b83bd130e 0xf2400f840d0816 0x8dc0bd85508157 0x91441a825d032a)))) (q (q (q (w 0xd740a6817103ae 0x280c48389db0562 0xc4c1a480f904f6 0xdc1dc83bd15da) (w 0x7c20580ab125a 0x93c0fb411980ce 0x1194450832515e6 0x28c447f80770406)) (q (w 0x10341e4840b125a 0x574125417b960a 0x5ec2ff83011402 0x24b403a8119160a) (w 0x3e4205840d0156 0x7e00f8067006e 0xbf2053c0f3014d 0x8cc2a740ab8632))) (q (q (w 0x74a08cc95f00b6 0x8cc38f417b88d2 0x1ea20cec95f00b6 0x2aa0e0c7950d56) (w 0x5142dc87890786 0x223400d82ef0002 0x23342ec86030cb6 0x6c03481e309a2)) (q (w 0x5e423681c1111a 0x172431c8281038a 0x224c30386930cfe 0x1adc35e86bf0d82) (w 0xc6c4a140018ac2 0x19ac33f897f07c6 0x1aac31f86430d0e 0x1f5c3c987ed0f4e)))))) (q (q (q (q (q (w 0x438787471002 0x1c7c49d822104ba 0x12c405880cd0a26 0x3cc14f840f013a) (w 0xcdc0ce8105014e 0x2340548461079e 0x5ec185830f00de 0x14bc201859508d2)) (q (w 0x136428884a1077a 0x7fc20f803701f2 0x19c221801f1206 0x622483c90292) (w 0xa7c3dc871901c9 0x12ec13c82470f76 0xf3c19b854d126e 0x267c08c80af1032))) (q (q (w 0x14441de83c90002 0x19c01b80f909b2 0x8841774001803e 0x11b425d85770e3e) (w 0xebc1a08a210616 0x224c33f85c908be 0x158435b86bf0d82 0x845268263028a)) (q (w 0x44c07040a78016 0x29c50580ad07fa 0x265c00580210e1a 0x24c41488a4d1332) (w 0x7c28883bd0002 0x107c033803701f2 0x622484470886 0xf3c0ce80f30cb1)))) (q (q (q (w 0x21c2068ac30322 0x1444481807309b2 0x860008037003e 0x25f2055c11f003d) (w 0x10640ef85b70582 0x28f44de841b0242 0x1b0443a85c90156 0x29c0a285610d6e)) (q (w 0xa400b80f904c6 0x29e41de89970066 0x17144cc803910be 0x2b54005808700ce) (w 0x8440d83c91416 0x401b85110372 0x4dc2cf4001803e 0x8624a8186803f))) (q (q (w 0x23e2019c02d0171 0xa842db403790d6 0x13d43404039821a 0x29e05f871c80cf) (w 0x6f4476833b1079 0x14e2055c4bd09ee 0x3b205cc22b0982 0x119405e40bf8212)) (q (w 0x38623281f6819b 0x3b62cf89cf0b39 0x238a079c48713e1 0x2c32e40f98926) (w 0x1672084c00d0012 0x23f401b411385a2 0x341ed40379332 0x15fc2a085808233))))) (q (q (q (q (w 0x2bc0fc805a823f 0x2632028c24700a2 0x1fd20a4c2230582 0x5ee3fd87ed104a) (w 0x61e228800108ad 0x6462ae886108f5 0xf520cec139030d 0x2b40dcc0270626)) (q (w 0x65c4d341c1936a 0x11bc29c814f03b6 0x71626584b4829f 0x51a0e4c4250f61) (w 0x1f7a08ac1150256 0x2012095c7e50986 0x1c543dd41478df2 0x76e3b687ca83a7))) (q (q (w 0x102a0f1cb130f59 0x118423283011592 0xf3c1e680a9061e 0x1eec20a87b107f6) (w 0xb720fec7710ed6 0x9ac36142038266 0x1f3a0fec1fd0467 0x1ec211bc7d9082a)) (q (w 0x10ac21087bd0002 0x1d9c000877e8503 0x158c41688c8851b 0xd3428284a88523) (w 0xabe15f89048527 0xad609c88430195 0x29e216dc6931019 0x22ac20f8235846a)))) (q (q (q (w 0x3400580090b16 0xbf649a8a1685c3 0xc064f384351245 0xc1617e855d0b89) (w 0x8d219bc81d0b01 0x19da11ac41f0856 0x266447e858b11aa 0x218c006800b0012)) (q (w 0x2c00482350d6a 0x122211ac305001a 0xbe41a94305921a 0xf0421a80ef07ba) (w 0x65401b8a1681df 0xcee0008806806f 0x282a1a9c23514fe 0x286c15f8269110a))) (q (q (w 0x266400588fd04b6 0xdc47c82fd0b8a 0x4644ea876086bb 0x171447c826106ba) (w 0x23f412d82bf05fa 0x266450d82691416 0x11d450b800b006e 0x171427f86c10b92)) (q (w 0xd7601b88f905fa 0x4244b48a8b0231 0x1aa41ae84bb0fa2 0xdc47c84ff0d7a) (w 0x265a08cc2fd0b8a 0x171208cc1190676 0xdc47c82fd04c2 0x1ad443182e08677))))))) (q (q (q (q (q (q (w 0x98408c8a7f0aca 0xbf42e2803711f2 0x266447e867711aa 0x466006800b0012) (w 0x241a98a8b0ce5 0x8d453f800b001a 0xafc12d8a16846b 0x13dc05f88fd1332)) (q (w 0xa411688ed0d76 0x172435e86a9002e 0x224c23781690d82 0x171419d85630d6e) (w 0x8d400a84bd05fa 0x46448784610212 0x23e4005800d0012 0xae42be4009806e))) (q (q (w 0x3639283428017 0x561598a55143d 0x257200bc2b31369 0xd0c4208315083e) (w 0xb7c03b894505fe 0x15ac07d8913079a 0x54020826b0ad2 0x16ec0288a1f0536)) (q (w 0x16402a84df03de 0x169c2d080170566 0x207200ac84911a2 0xe0c1e64017940e) (w 0x21242d3801709d2 0x5600a83fb11a2 0xa60fc815d0049 0xde116825f033d)))) (q (q (q (w 0x2a4123856b079d 0x1b9406789728213 0x23442d0882b0b6a 0x33e00a8011001e) (w 0x234400a82b30211 0x42602c85c0802b 0x167208cc30f0799 0x8d61cd859b0756)) (q (w 0x162a15cc2d90011 0x22107c587041e 0x39e16b82d901ce 0xb8621a86fb13c9) (w 0xbf64f2884f13cd 0x2217fc2690ed1 0x112c22683270042 0x146428b80088677))) (q (q (w 0x1c403780088687 0x1ac3f0406d80da 0xf04170406f8fbe 0xb8627987fa80e3) (w 0xfc21a9c13b125d 0x7e4012435d864e 0xcf6187833c83f3 0x286c03981371619)) (q (w 0x20ac036436184d6 0x11340044087810e 0xa5c09982de86cb 0x13340a7436d8536) (w 0xde616689cc829f 0x23d21c1c243079d 0xab4064438d82ee 0x43c08083f50882))))) (q (q (q (q (w 0x15ac1f543a18132 0x241dec44b1346 0xa6c1b681331226 0xef416f436d852e) (w 0x1a44004407580ea 0x25c04c829900ea 0x744125846700da 0x1d6135836d03d6)) (q (w 0xa6c09983a10011 0x91412381eb052e 0x11a4564407580ea 0x2641fa84671082) (w 0xa5c166891305a6 0x71a0e8c215039e 0x119c1bf805906c6 0x11a41f6802503f2))) (q (q (w 0x92c12383f500ee 0xb3410e891303a2 0x1660e78215052e 0x16602c846100e9) (w 0x28203ac5ab0add 0x28606d80dd011e 0x15cc2b884970b55 0x73e2128678838f)) (q (w 0x166c1c583ab030d 0xfa20e8c5a10b3a 0x24cc00441f9801a 0x29da16fc9a3133e) (w 0xdb616082c30542 0x1e8a1bfc4350e01 0x30c01a43a18986 0x166c09d8598806b)))) (q (q (q (w 0x27604e806c8187 0x1ec21d5c2c50f81 0x29421dec7af0782 0x148c004434d869a) (w 0x271c3cb43c78a42 0x33c582897087b3 0x5143c840cf8dde 0xa0614087ae87b7)) (q (w 0xfb620f83151349 0x9d4067800100e9 0x25341f685d480eb 0x1d624e807487db) (w 0x13a0e3c3fb038d 0x15b21fac653082e 0x10543f044098b42 0x1c043e344118002))) (q (q (w 0x111e05686888887 0x2892224c0010fc1 0x1124550444d86e6 0x1e52224c3d70842) (w 0x1c043754451828a 0x10843ec44578b0e 0x3c065447f8fca 0x3e00781008197)) (q (w 0x1b2008c0110201 0x264036408d811a 0x3f607e806c8133 0x1b2051c0a300d9) (w 0x3dc03640c5818a 0x1b6054806c81ef 0xe4a054c0f71421 0x1dac0e84101826a)))))) (q (q (q (q (q (w 0x136026814e83a3 0x166a0a7c17902f9 0x1b41e941798b42 0x118c232809682fb) (w 0x140416385888727 0x124e1c88710890f 0x105c52f84cd1385 0x17243a286370a7a)) (q (w 0x1b6c36f86af0d52 0x1bdc39785870db2 0x1f1c27c879b045a 0x12c615680ce895b) (w 0x104248832703f1 0x17820fcc3f910d2 0x1f2a193c399040e 0x9ac3d64399882a))) (q (q (w 0x12b413787ac896b 0x10943e183c90f0e 0x9bc25844ad8f9a 0x1f2c25687c10f5a) (w 0x71a1b8c7c306e2 0x1eb41b8876b04d6 0xfec25a857086e3 0x12b42d08398895b)) (q (w 0xdc61b880010f82 0x1b0a1ccc461019d 0x1b21b8c371096a 0x4dc06544ad88d2) (w 0x1194231806c8963 0x9c613886b2896b 0x272a21dc43b0c35 0x42260c8bd0a1a)))) (q (q (q (w 0x3a04dc09b0262 0x153204dc09b0262 0x1e3a1dcc48d0772 0x97c3ca44d78986) (w 0x97c26b44d98f52 0xefa26bc4d90742 0x135c26cc2611622 0x13643d444f58742)) (q (w 0x1f4a26cc4d709ea 0xc2c03444f58986 0x175a280c3d309ef 0x1fa2286c4c309a6) (w 0xcc42a844c38986 0xd0c10881b50042 0x251c53481370012 0x860c48a4f091a))) (q (q (w 0x6d625d86e304ce 0x382108c4150255 0xd0c244839304a2 0x946371848d036a) (w 0x119412884630069 0x42158146806b 0xf04334812b07c6 0x15d42b283e10d6a)) (q (w 0x7f41df42518162 0x1b8c01a831504a2 0x13d42ba81b509b2 0x7f437140359506) (w 0x13c591806884a3 0xf0c26984d1123a 0xf7431c802d012a 0x51c215841b07c6))))) (q (q (q (q (w 0x27cc00d812b0002 0x1afc334888d0cfe 0x9441df85650d6a 0x15d40da84d90742) (w 0x25618a8a8309ea 0x51c45582bf0e39 0x19a44f9812b0002 0xefc2b086b510c6)) (q (w 0x6d426c82710aea 0xd454184f50aea 0x4aa04ac315012a 0x4cc0a38a41081a) (w 0x95415f813b05b2 0x2a0c27a81b509b2 0x1b8c0fe83bf006a 0xc140a340358aea))) (q (q (w 0x4ee15f82d9049e 0xe5417382230a19 0x76c38082c5087a 0x172435a88630aea) (w 0x21d41bb85770d82 0x410841db8d6e 0xe840ed8147828e 0x13d42ba81b509b2)) (q (w 0x4ec054811b1506 0xd42b286b510c6 0x6d426c81fd077e 0x1b8c24684650aea) (w 0xd0c5118008806b 0x1b8c2468095006a 0x160c2d4403588c6 0x9442ba81470aea)))) (q (q (q (w 0x12ec01a85170772 0x62424440358dc6 0xd40e94095891e 0xd9201ac4c30aea) (w 0x9a44d9411b8896 0x6d620d850c8277 0x6d20edc3210679 0x22c26888cb0d8a)) (q (w 0xd42ae86b510c6 0xf7a01ac575028e 0x22e1e08437016a 0xfec24b88c303a5) (w 0x15d401a83bf0dc6 0x51e1fd88c2806b 0x1a3c1f685670f5d 0x10543d841b58dae))) (q (q (w 0x6d2108c00103a7 0x1dc41fd87bd045e 0x1ed401a81fd0f66 0x107415789ea836b) (w 0x8be120868f0dae 0xd5210ec21d1309 0x23cc3fb425189fa 0xb4c08d42af8ffa)) (q (w 0x3f2169c5990b36 0x11a41ad840f08ce 0x16ac0ad43059096 0x2451a892082b7) (w 0x3f41bc840f136e 0x21a198c469010e 0xc1423482bf10e6 0xd0e27687ee867b)))))))) (q (q (q (q (q (q (q (w 0x8ba198c4670661 0x12d4581422f84d6 0x1b4424887f086ab 0x13c43fb43658ffe) (w 0x1f721bcc7ef0ffa 0x1fc400083a1882a 0x12441bc8ab909e2 0x1fe400087088773)) (q (w 0x12441bc8ab90772 0x1ffc20883788773 0xee61dc84911572 0xe861d084f10e11) (w 0x226a1f0c6d10fe1 0xee42d083ed87f6 0x48c2bf441186ca 0xee42d081238af6))) (q (q (w 0x541cd443786ca 0x10dc0c3841102f2 0xee42d080c3124a 0x2ae21b2c36509de) (w 0x1ed21b2c3650922 0xe6e1b284f3028e 0x1edc0a3c365028d 0xe821cdc39b0773)) (q (w 0xee41cd83e10002 0x8d41fc81868743 0x15bc061801504d6 0x16842b684ef124a) (w 0xf841d0836506f2 0x3821d0c39b0772 0xee6232846300da 0x19f2208c06d048d)))) (q (q (q (w 0xe6c3de44379166 0xe6c1fd84088737 0x51e0a383650f76 0x32204c0e714f9) (w 0x96c12a84850ad6 0x10f41c98b02887b 0x9c4020859b0b3e 0x9c61d084ef06ca)) (q (w 0x24192824f0d85 0xd9413882d705b2 0x15d41b2815b0742 0x74c0a3415b828e) (w 0x51e0ad839b0002 0x51c13a86c30741 0x1a1c49385b2828f 0x14e44b586a7053e))) (q (q (w 0x1ef412f8145097a 0x1ffc3d587f9028e 0x1e5c19587ab0e82 0x56c1ff81c082b7) (w 0x76413d86e082b7 0x188c3308351000a 0xd242ee804f0762 0x20f41148afd0a6e)) (q (w 0x224c34a86a51076 0xf34185846d0d06 0x106403a87ab07f6 0x51c20a87e70836) (w 0x201425f877f0e2e 0x1d63fc87ff02b6 0xa5c16782cd0011 0xe0c036824a82b7))))) (q (q (q (q (w 0x97c06d41c188d2 0xab403a41d3828a 0x1ef413581c70ed6 0x11840fe807483b3) (w 0x7f40fc407583b2 0x143c163833483b3 0xec403342298e8a 0x9c62d684b280cf)) (q (w 0xbd213ac23d0b95 0x1bd41d980b907ea 0x12f43bf871707c2 0xb3e35487f90ffe) (w 0xc7e18f87510619 0x1cb44f98375099e 0xb3c23a89870fb6 0x1af435a86970cd2))) (q (q (w 0x1f9c2ae80670d6e 0xc2c3fc88030ffe 0x200c49e88b9158a 0x2012138c2710b5a) (w 0x200a167c27111ee 0x11642674325918e 0x193c01e830d0d76 0x27e406e85d90b9e)) (q (w 0x98c0a287db013e 0x1e043cb898707a6 0x106c185877f0e2e 0x1adc43a88050832) (w 0x1ad433486bd0d52 0xc942ae86bf111a 0x1ffc13882cf1006 0x105c059814e84e3)))) (q (q (q (w 0x924233806c829f 0xbdc2ac42cf82e6 0xc96000873685ef 0xf5219ac4990efd) (w 0x9bc3de43518616 0x2b3c094407580ea 0x221c2144129900a 0x92c14f83658abe)) (q (w 0x157c42e81a68707 0xe8606e87528737 0x10a21c1c2610705 0x9a43ad43b1853e) (w 0x3743a983b1048a 0x1afc360888d0b92 0x27c03e807f0aba 0x1dda1c1c2610706))) (q (q (w 0x14ea1d8c38304ee 0x20404183e1897a 0x1a9c2fd862a87ff 0x1d4c04f807d00fe) (w 0x51c1ff43b18762 0x10c02e85d70a5e 0x114030804700be 0xffc0fe877287ff)) (q (w 0x1ddc23083b107ff 0x1aa41ff43b18706 0x97414f84290c82 0x1ddc1d882490496) (w 0x1d4a1c1c4610706 0xec612e86b304be 0x1dac3b9814707c1 0x224c35388c90ef6)))))) (q (q (q (q (q (w 0x20c0d386170c32 0x10c02e85d70102 0x114030804700be 0x11841c181650762) (w 0x594130839a8763 0xe0e1d887770706 0x27c06984010ea5 0x9ac42382490162)) (q (w 0x6940b281770eb6 0x20403e807f034e 0x20631f86190bf6 0x5d403b821302b5) (w 0x1d6c2d989ab02b2 0xa7c15282bf0ebe 0x65404084291382 0x2c443a940818706))) (q (q (w 0xa32040c08104be 0x246c19a8583082a 0x18402180470706 0x1dcc02e805f008a) (w 0x24644d540818102 0x1abc45881770eb6 0x264c35188630d4e 0x1dec3b5877309f2)) (q (w 0x11c1c1891b0102 0x17c02280610086 0xfb43ad40d380ba 0x1dec069877f0b42) (w 0x9a41d040818102 0x22341258245013e 0x157c1b286bf053e 0x1ddc130807d00fe)))) (q (q (q (w 0x9840d381650102 0x13fa069c0810eee 0x2043bb887d0d7a 0x204069875a8103) (w 0x34e35c845e8103 0x80c20641a58856 0x117c3b3841f010e 0x1afc431867f10e2)) (q (w 0x10743b7855d0d6a 0x1fc04186d30d26 0x5dc17f82bf0b06 0x246c12e863d030a) (w 0x98c3a988e70312 0x11c04087570eb6 0x17c02280610086 0x6943b1408780ba))) (q (q (w 0x21e03f8083010e 0x1fc041842101a5 0x259a041c087051a 0xbfc47382d71512) (w 0x98c3a980830ec6 0x20e3ad80870efe 0x2c44e089c501b5 0x29cc0c282bf10d6)) (q (w 0x1d5c03e807f0012 0x36a043c0830102 0x20c2b040d3912e 0xbcc0b58470830b) (w 0x18bc23d831d000a 0x17cc2fa81770c16 0x246c1eb80bb10d6 0x2043ab80b11142))))) (q (q (q (q (w 0x1140308043008e 0x11ea05dc05d00be 0xc34002831902fe 0x1844316816508e2) (w 0x27c2f685f10492 0x1a4c44680dd0142 0x1adc35e86bf1126 0x11c03f80430aca)) (q (w 0x20c040807d00be 0x293c035877282d7 0x92404385d702ca 0x228409b84610726) (w 0x10c022818914fa 0x18402f805d008e 0x1d4c040875704ce 0x36c04780ba810f))) (q (q (w 0x224c349888d01ba 0x1adc35e86bf0ec6 0x21c48d856502d6 0x11c03f8043008a) (w 0x1f4030805f00ba 0x2043ab82670106 0xa7c09d40438ea6 0x61436085c90852)) (q (w 0x10e3ad80430106 0x2043ab826f0eb5 0xf2021c0430eee 0x6602180191312) (w 0x1163f0876b0fc5 0xa644a4846701ed 0xe4c123404785aa 0x245202ec2671142)))) (q (q (q (w 0xf04017802d0062 0xc41f1405f8e6e 0x43a7842b005a 0x1c04198837080c3) (w 0x1b64445873f0e56 0x184336866b0d26 0x1d3c01780310856 0xc40c840618002)) (q (w 0x18403ec747005e 0x10543a5405f80be 0x18600085a10e6e 0x5436d89090e5d) (w 0x13e4458874b0d26 0x1843a7802f0932 0x28a4182873e80ff 0xafc20f84250e6e))) (q (q (w 0x24242c4858706e2 0x11f434786930db6 0x1dac3a5802f0062 0xafc062887e8103) (w 0x1cdc212858b0e56 0x1ccc2348467067a 0xbec461408380be 0x107c39b83f90e56)) (q (w 0x20c39787011152 0x1ccc23a86930db6 0x1cfc23d874f00be 0x1fc3a180810a06) (w 0x1843a7802f0062 0x514069406180fa 0x46a03fc02b005a 0xfe444d40818d3e))))))) (q (q (q (q (q (q (w 0x18402f87330e56 0x105439b405f80fa 0x1d2c29785ab0002 0x1840fe874280c3) (w 0x1cea030c05f0e76 0x1cec0fc805f04ee 0x1ce4030876b00be 0x1d3a030c05f0e76)) (q (w 0x9bc393407d864a 0xb413b872303a6 0x17dc02f873b0056 0x277c215807c8107) (w 0xb6016803107c6 0x1cca018c0830e55 0xc43348061005a 0x1c8c131807e8063))) (q (q (w 0x1f603f872280c3 0x157435a86690059 0xc43a380c10e66 0x2284018874700c2) (w 0x111a016c05f0e76 0x1af443e81a302ca 0x1d1c017802b0abe 0xb439382610062)) (q (w 0x98403e80310e8e 0xc43a3802d0e4e 0x7ac4e9402b8e56 0x95c2588252805b) (w 0x5e00b8646805f 0x16da018c0431199 0x10c2ec405f8086 0x13e021804e80c3)))) (q (q (q (w 0x19203ec0430bb9 0x16fa032c02b0086 0x178203fc02b0086 0x1792041c0430056) (w 0x204a043c02b0086 0x208a047c02b0086 0xac2dc40bb8056 0xac021897c81a7)) (q (w 0x5ae015872081ef 0x20820c2c0431029 0xac35041918086 0xac10641a38086) (w 0x10c48e41a58086 0xac08341a78056 0x74e02185bc820f 0x80e01580430c69))) (q (q (w 0x3a6015804301d1 0x7c6021802b03e1 0x6c209fc02b027d 0x13520d8c02b0086) (w 0xac199420d8086 0xce021803284df 0x269a05fc02b017d 0xac077428d8086)) (q (w 0x10c0e240ef8086 0xb56015836c838b 0x13201cc0430071 0xac249404d8086) (w 0xac19342fb8086 0xac1a643058086 0x10c1fa431d8086 0xac0218250864b))))) (q (q (q (q (w 0x10e021814e8057 0xc20a7c0830061 0x105c03042518176 0x1f8a193c407020e) (w 0x1f5c57b84210002 0x9540bb858e8667 0xbc4036433584ae 0x51c17087f4867b)) (q (w 0xd3650f87c085c3 0x2ea1b2c3fd07a9 0xbba05bc083016e 0x2c742b2436d85aa) (w 0xae616b82b88707 0x107c212840b0fc5 0xe8627083ba8737 0x61c00488890b39))) (q (q (w 0xeee22487d48763 0x22b21eac06d079d 0x228a0a8c2d102a2 0x112c51843e182de) (w 0xec44ce80c287eb 0x30e0e885a10ed6 0xae42c985950759 0x1b41b08a3883a3)) (q (w 0xeb60628a1a86c3 0x6ee0de81bb0639 0x61e03b8073030d 0x2fa1d8cb110f15) (w 0x1724476853d099a 0x242436d86df0d52 0x8cc3ee84f90452 0xcac3cf822d0dfe)))) (q (q (q (w 0x1d41d583710f62 0x1e7c12f83b0817f 0x5405f42338656 0x16ac39e40bf8466) (w 0x1f9424c87dd0467 0x2fe03a852f017e 0x7f419582ad0f61 0x1ec2156c0bf0fc2)) (q (w 0xab43ef422f845e 0x1f840fe87dd045e 0x156c05f80450fca 0x106c0a7404580ea) (w 0x2fe21784310832 0x16942ad892b0ad9 0x1ec2117c497008a 0x23b4352824104d6))) (q (q (w 0xcac3cf87df028e 0xab611787e10992 0x252404c81cb12c9 0x263415f8299052e) (w 0x1ab414f85c908ce 0x29ec47684e706e2 0x7041224099845a 0x119c14f846f02ca)) (q (w 0x72e25b85788383 0x167c15a887f0f61 0x1a2c2e4898d057e 0xa941b880590382) (w 0x13bc49581cb053e 0x13242ad878b0132 0x1f841168045055a 0x2c44195879f045e)))))) (q (q (q (q (q (w 0x16446c87e480b3 0x13740134099808a 0x15fc02c87e50132 0x11402c87e50b42) (w 0x1aac2fe878a8133 0x1ab42e4857f053e 0x1f7c0a384bd0a72 0x1f942d0822d0132)) (q (w 0x11411787e100b2 0x1f8a022c32b0f3e 0x39202cc0450aba 0xbd204cc2a903be) (w 0x13c437883b3064a 0x8be03e86288383 0x5942af882d08e5 0xad605e8256855b))) (q (q (w 0x2dc325426d84da 0x231c2f58375061a 0x26a05bc55d0d7a 0x12442e343258222) (w 0x1d3407187948757 0x5942d98249053e 0x1ab434385c908de 0x1fdc55a89690d4e)) (q (w 0x1fbc3fe849d0f52 0xfb42b484970922 0x5640ba40e38756 0xdc4141819882b3) (w 0x23ac2e5846f057e 0x209425581771356 0x1a1c35786970b92 0x1a9c35286a30d5a)))) (q (q (q (w 0x1fdc0a38ab512d2 0x38c3ec83c10756 0x11411683ed0ad2 0x1ff424e87a90002) (w 0x1eec24887ef092e 0xfec46187ba81c7 0x2e40e040e381c6 0x38c15b87ba8333)) (q (w 0x706041888e81c7 0x1eec1fd834501c5 0xca454083f081c7 0x22141c2b90493) (w 0x149429380f381e6 0xadc141859e856f 0xade441811a8507 0x119423180a301c1))) (q (q (w 0x10ec21c80828147 0x4f416483ee81c3 0xca60328628827b 0xae21a2c5230235) (w 0x145443b8095074e 0x2c1c41743ab922e 0xece20a87ba8763 0x8ca1f6c1fd0f6d)) (q (w 0x14bc108c5750422 0x2a7c382423387da 0x1e1400a83ef83c6 0xa0419587991622) (w 0x8cc3dd87bd07da 0x2c441f787848467 0x543de832b0f32 0xfe62d0873c87df))))) (q (q (q (q (w 0x14bc11982110f76 0x7f458881f907da 0x84605f898e83f3 0xfec23384ad079d) (w 0x15d437481b50467 0x5a0dac1f90f66 0x33c1fd83cd0626 0xfba00bc1b50f76)) (q (w 0x1edc2c180170392 0x5e0da87bb0ed6 0x5449e82350185 0x5c3de81f90b42) (w 0x5c3de85a10246 0x1ef400087b10766 0x2a2c1d94017802e 0xc7a061c0010f62))) (q (q (w 0x235c1798375016e 0x15740a986b71126 0x172c4bd806b00ce 0x27cc4ef87b50de6) (w 0x1ee400087b10cd2 0xef43d787b7002e 0x1f72035c0c30002 0x1e2a05bc7f10002)) (q (w 0x20bc15c40c3828a 0xc9414b412393c2 0x6d626082fa82a7 0x2b413981650a01) (w 0x1f8c131878b0393 0x9843cf41f9808a 0x1143f181f983f2 0xbee43d83d4846b)))) (q (q (q (w 0xece022855f0fc5 0xa721dec4d100bd 0xf52192c15b064a 0x137403743ed8232) (w 0x99c56f805102ca 0x14615980450fc6 0x159435e86a90f05 0x25dc098825504ba)) (q (w 0x13bc0c4818d0f3e 0x1f84168851f0fbe 0x289c29280090a2a 0xfbe02287e313b6) (w 0x4c445682b30b5d 0x145400483ef04b6 0xb4408989db0a4a 0x1d321f7c045144e))) (q (q (w 0x1e2c3a4888505aa 0x2453e80a70f3e 0x13bc29285270572 0x1aa402287e30dfe) (w 0x29e36085c90d7a 0xa7c56f816500dd 0x51452f82e90f3e 0xffe02287e30a5e)) (q (w 0x1e2c13480cd04ad 0x29c2cf82bf07fe 0xfbc3e086c10b92 0x3361d9846308c2) (w 0x1e2c231846504d9 0x984131879f0803 0x33602287e3019a 0x237c214c4610fbd))))))))) (q (q (q (q (q (q (q (q (w 0xa941d986b710ea 0x245c215c7e5046a 0xfbc3e080cd0fc2 0x26f4230812a819b) (w 0xfbc3e088750fca 0x10e602287e310de 0x93c0b288db106d 0x17242cf819f057e)) (q (w 0x1af436080a710fa 0x245c3f0822d0766 0x1f0402287e30872 0x6243cf817707de) (w 0x6243cf8261019a 0x29e02287e3019a 0x33602282610fc5 0x1e7c0c482630801))) (q (q (w 0x33602287e3019a 0x67a127c4630569 0x20dc116829f0a66 0x93c0bb81890f3e) (w 0x17241ff878b04d2 0xecc35e86c110fa 0x2a2c23087e108ca 0x1143f180cd057e)) (q (w 0xad60c483b8833f 0x74a1f7c5a310ed 0xdcc17781b3021a 0x21f433f85c9006e) (w 0x8b435e86bf0d82 0x1bfc1f787e10766 0x3342ba80a7083e 0x6243cf8177033e)))) (q (q (q (w 0xad4134878b028a 0x17241b6845e806f 0x221435f86c10cfe 0x2a2c3f083b3045a) (w 0x9a43c58145006e 0x1bfc0c4879f056a 0x1f8c06680a7083e 0xf0c18f4037808a)) (q (w 0xf8c1c38a0f0a8a 0x1f7c449866907be 0x1adc35a80b1033a 0x1f841d9825b08c2) (w 0x1f3c20f84751516 0x1f8c06680a7056e 0xde01b819f008a 0x79445640cd8856))) (q (q (w 0xa4414f816512c2 0x158435b887511be 0x29c01b87e5046a 0x3343e080450fc6) (w 0x44400740378852 0x29e1ba830c801f 0x27c05688cf0f15 0x1460288848819b)) (q (w 0x274c50680470201 0x26a4456805103d6 0xde01b8a8b0566 0xa7c16a88e90a7d) (w 0x11e11688850e9a 0x111c05682690d91 0x1bfc3cf80470f16 0x11c2028c0450fc6))))) (q (q (q (q (w 0x111c056816511ca 0x5f6233817c8203 0x574238806f0616 0x1be02287e302ca) (w 0xa7c06689e305d1 0x51403782451146 0x14413381010f16 0x17243d880370f82)) (q (w 0x1b0444986a9111a 0x157c35b86bd0d7e 0x1f8c3f38a8b0fc2 0x1143f181f9008a) (w 0x9e416889b8806f 0x2b406681950162 0x7843e083d3051a 0x23244de85790616))) (q (q (w 0x21d4120888d08da 0x1adc35f841b1126 0x1f9c37f80590832 0x5343f28235008a) (w 0xdc234812b0fbe 0x1dd413980c280a3 0x11b4238857702ca 0x1adc4498195046a)) (q (w 0x189c02c86c10b92 0x1bfc20d841900be 0x224c23684c909a6 0x62037c0590d6e) (w 0x1e2c0a280dd0132 0xc2c1e9809f015a 0x8d420d841900de 0x172435f888d032a)))) (q (q (q (w 0x1143f180590d82 0xc32037c0370fca 0x193c0b2824b067a 0x15dc03088e108da) (w 0x1bfc14f82ab0832 0x26435b889300a2 0x157c36085c9028a 0x1f9402287e3046a)) (q (w 0x1c7c0be40c3806e 0x1f84110851107da 0x1d3435584bb0256 0x1f9c3c580c301ca) (w 0x157c36085c900a2 0x1f9411a806f0f3e 0xf2402287e3006e 0x21b450a8700806f))) (q (q (w 0x15140184051858a 0x2424176830500df 0x1b0444988630b92 0x116c2b086b70d6a) (w 0xa8416286ff0862 0x1143f180510546 0x1f8c01b82c510ca 0x11ec3ee40c3808a)) (q (w 0xfc44508177062a 0x107c39680c111ce 0x1ad434988630e02 0x1e2c02c85830d7a) (w 0x98413187b10f3e 0xdc02287e30186 0x77431988f080b3 0x172417682e9060a)))))) (q (q (q (q (q (w 0x98c2ba85610d82 0x30e0a280450fc6 0x17241768207017d 0x158450a86c10552) (w 0x1f8c13180370dfe 0x1f92066c145008a 0x162c2c480cd0186 0x1b141e4878b00b2)) (q (w 0x4c450640c3806e 0x2832066c24704aa 0xacc506896101fe 0x1ec40668267005a) (w 0x1f04440834d0566 0x37606182bf00b2 0x84c0ba84b50059 0x33412d826712a2))) (q (q (w 0x22041a682b30f62 0x23fc15f80590f82 0x1643e0888101ba 0x218c06182bf0792) (w 0x106c1b98030805b 0x26404180bf00b3 0x1b0433f85c91132 0xb43f285610d7e)) (q (w 0x218c36280c3058e 0x1f8c13180370dfe 0xf243c58145008a 0xf243c5826310b2) (w 0xdba016c0450fc6 0xde0bf8155000a 0x1ba022c05f1189 0x104c030406f9306)))) (q (q (q (w 0x108c2a2814e8133 0x34c1a78407084e 0x172c142823f017f 0xba41518099020e) (w 0x224c35a81450292 0x1b042e486b70c12 0x262061c6bd03ce 0x1adc3048893017e)) (q (w 0x2fe22d84068133 0x3361a7834b04a1 0x2fc17682230131 0xa8c13e8285019a) (w 0x1b042e486b70c12 0x26611f86bd03ce 0x1f2205fc0751005 0x5407140d386e2))) (q (q (w 0x37620a802c802b 0x40e34015802a 0xcc41358015019e 0x38a00ac017002a) (w 0x406e40e5882a 0x56410d817881bb 0x26ac05f85b301c6 0xafc162829f054a)) (q (w 0xdc42ad8a5f0d56 0x286a07fc22d002a 0x5a080c1f706c2 0x1684072410786aa) (w 0x51c50280bf01cb 0x1b6408380f903fa 0xb42ad89df0cd6 0x5c450835481f3))))) (q (q (q (q (w 0x3e623080f90162 0x51c07186c7036d 0x541b880cf156a 0xf5c230800100ea) (w 0x16aa07cc1fd01f2 0x38c39e81fd01ba 0x16342308146820f 0x297c396863b10c6)) (q (w 0xb1413b87890732 0x1f5400a83710b06 0xcac3ce81070ed6 0x6ec25440f981f2) (w 0xfe405f412b8956 0x764083855b01f2 0x104c19340f984ee 0x4c625683d2820f))) (q (q (w 0x40207fc91101fd 0x4dc22a89a50196 0xc5442389ab1556 0x1abc23c847702ee) (w 0x1d421284570db2 0x9ac20180f9002a 0x125c0728233028e 0xcac1fd889b1186)) (q (w 0x9ac00b4075802e 0x8cc00080cf038e 0x32c03a802c8197 0x1fac07f898080eb) (w 0x8cc3f4876b028e 0x1faa065c0f90f42 0x72c11681c70ee2 0x32c0718035054a)))) (q (q (q (w 0x8cc00a83710f42 0x1e34195826b01f2 0x5600b80f900ea 0x5200bc0010059) (w 0x3a408340159622 0x32e15b828280eb 0x252067c01504e1 0xf405040958a2a)) (q (w 0x199433385ef0ba6 0x19fc097845f076a 0x105c2098669111a 0x11fc2b086b50d7e) (w 0x401683c108a2 0x14bc3ca82630fb2 0xf600a8801032a 0x2baa050c4510899))) (q (q (w 0x97414440e3802a 0x13bc400825504b6 0x3c14e40e5802a 0x3a654b800f852e) (w 0x25dc0ea80550135 0x38c0f4855080ab 0x2a44ed8a4d073a 0x5d424084630906)) (q (w 0x26e168825b02c2 0xa5c1218a450561 0x26c168825512b6 0x276c2a081128153) (w 0x57c007829d026a 0x404d84e50152 0x1fba007c2d104b6 0x99c12a409b81ca))))))) (q (q (q (q (q (q (w 0x54a007c00f05a2 0x3a202ac97700aa 0x3c000805502c6 0x61c4ed400f85a2) (w 0x1dc1688325042e 0x200202ac00f0002 0xf9408c40a98e52 0x7344ed8055018a)) (q (w 0xb440008325042e 0x4202ac00f00ee 0xa5c14e846b0222 0x96c0528213031e) (w 0x4007807300aa 0x542d7400f85a2 0x46c39887d88023 0x156000802d083e))) (q (q (w 0x29600a8a650f71 0x2a2072c3f3079d 0x133c0d340e9802a 0x119c1f983d481f3) (w 0x10543f740ff88d2 0x494029820c8203 0x255c04981a50346 0x27cc4ef82610632)) (q (w 0x224c3d484170826 0x1af4349887d0d6e 0x10cc1e086c10b92 0x10542ae86b50cd2) (w 0x1adc44988b7046e 0xb408084a10aba 0x5400080a90002 0x14c20a803c80a7)))) (q (q (q (w 0x17e407f84610a5e 0x3a40e48001005a 0x118407f852f00a6 0x127a000c0010bf2) (w 0x543f64053802a 0x3a600a87928153 0x200207fc0150fad 0x543fd4101802a)) (q (w 0x46600a87b88227 0x16b20a3c0150fe9 0x543874149802a 0x55600a87a682a7) (w 0x23ea0aec01504f1 0x5441a415f802a 0x5e600a8abc82c7 0x3b20bec015077d))) (q (q (w 0x540bd40ed802a 0x5fe00a81ec82f7 0xcca0c7c0150735 0x5406c419f802a) (w 0x117c4f482ee802b 0xb206cc14504c6 0x298c0a341a38816 0x39e24a80e68377)) (q (w 0x10220e3c3f303b5 0x157408041c9892a 0x7600e828c8397 0x1320e6c5a30761) (w 0xd6c01640498092 0x7561ab802c809b 0xb20ecc4410059 0x111401641db86be))))) (q (q (q (q (w 0x7961ac802c83bb 0xb207dc0fb0059 0x3f401640f581ea 0x7a6206802c81fb) (w 0x113a016c40f0059 0x100c08141ed8806 0x7e620183688207 0xd9a0fec40306c5)) (q (w 0x168c1d542078806 0x2160dd8084841b 0x122119c267059d 0x86417f40498096) (w 0xaec02e404b91ce 0x84126805b09d6 0x262a02ec26708c2 0xb34010805d09c2))) (q (q (w 0xe4c0048555048e 0x94c527813708c6 0x6c2010c46504ae 0x275c549405d882e) (w 0x168c0408122826f 0x1334298806e8103 0x20c32680a708da 0xae27e84fb0056)) (q (w 0x172019c2230065 0x28dc079405d8826 0x1be15b89a10b3e 0x199c12a82690141) (w 0x1d402780b1062e 0x105c02a83dd019a 0x19a413a867f030e 0x167c1e084210c12)))) (q (q (q (w 0x131435b86b50d7e 0x1f2c3ec8713098e 0x157c29785150fee 0x2ad401a84d9011a) (w 0x1bc231846502fa 0x1184007801714fa 0x2f453480a280ab 0x236232846304d2)) (q (w 0x191406182750d69 0xf0401e84d70f52 0x2ad40be80170fb2 0x1c4c00787cb0fee) (w 0x924051c0350f2a 0x165415c82bf011a 0x33620b8030814f 0x15623080a700a9))) (q (q (w 0x8e405181f30275 0x12ec55a8553012a 0x22941d3839d0a4a 0x1e415f82b9114e) (w 0x1e443b8ab480f3 0x11202ac46100aa 0x51420b845f025e 0x1e441e084c7098a)) (q (w 0x6c3f987d50776 0x11c20b81d280f3 0x1e3c042837303be 0x108425e854b0f46) (w 0x19fc35e86a90aea 0x223400d86c10b92 0x1e453085650d7e 0x1afc334888d0cfe)))))) (q (q (q (q (q (w 0xee412e85650d6a 0x29f41f78017011a 0x1be02a846100de 0x2560a384bd0225) (w 0x15423083ef00de 0x734005823880df 0x254005c20d0b46 0x28e25d82b905ae)) (q (w 0x29e15c82b70491 0xec134838d049d 0x1e8c13088850f1e 0x2c42e688a108ca) (w 0x19a420b89df00be 0x157435e86b510fa 0x5c26684cb14c2 0x1c1c05180a7057e))) (q (q (w 0x1bc2308055097a 0x277c01982e68077 0x19a42e480c30bd2 0x1b0411f823d0132) (w 0x15744ab82610d6a 0x1f1c1e080e70f4a 0xec3f9870b0faa 0xe1c00580a3014e)) (q (w 0xafc15c82d705a2 0x12ec00b805500de 0x27c072400b88c2 0xb5c12d80b101ae) (w 0xce473879504c6 0x242cf80c70135 0x4fa01dc11b0572 0xcc0bb885b0a0a)))) (q (q (q (w 0x1afc446867f082e 0x167c26c855d083e 0x1474539879508a2 0x5c0ff82d70096) (w 0x131c3f787130a5e 0x2040be87f7098a 0xce0058001006a 0xcc08d8a310075)) (q (w 0x2c0008081006a 0x31419183f08067 0x167c15c846908ce 0x11a40ba403b8236) (w 0x27c4063825504ce 0xb7c01d83c70b26 0x1e3c44287a28077 0x12f41ed4055897a))) (q (q (w 0x12f43c8406f8a96 0xae2040c1bb04c6 0x26608d859f1462 0x26e1d480c107e1) (w 0x1e9423c819705dd 0x12f44c0806900de 0x1aa434985c9010a 0x2c741c186bd0d82)) (q (w 0xc441e5846b07c2 0x16041c2829f0616 0xe9404d83e90c8e 0x13bc29483a9073e) (w 0x12ec01d80950132 0x4416f403b8236 0x2c01d8085956a 0x90c04e403b8066))))) (q (q (q (q (w 0x7f402b81030b02 0x96c1098a1f0972 0x11a423380c5075a 0x1cc03b80170a46) (w 0x2562039c2d714e6 0x12ec013838500de 0x159435f867f0b02 0xc0c04a8b1d0976)) (q (w 0x12c0c5846b0612 0xf9c0064077883e 0x167c03b825b07ca 0xb5c539804100a6) (w 0x12ec04280730096 0xbbc16a853c801b 0x1b0411686a90b92 0x1c1c3d187c50d7a))) (q (q (w 0x1bc25e80550abe 0xc742574077812a 0xbbc161827f0546 0x172406d819b05da) (w 0x1afc3608697111a 0x159442d84c70d6e 0x1fac3e387a5028a 0x1dc3f9870b0f22)) (q (w 0x96c50f825d0162 0x13bc10d821714da 0x2140398095001a 0x7fc16b804b14e6) (w 0xcc25d80170076 0x19fc03c400d8016 0x1ad435f8669111a 0x1e4404a82630c8a)))) (q (q (q (w 0x128c13a80748067 0x5dc16884790f8e 0xc64058825704aa 0x1a4c33489f313be) (w 0x1af435a82690c12 0x131c2ae80330d6e 0xeec3f583c1098a 0x5c3f9870b0faa)) (q (w 0xce04a800d0016 0x9d420b800700e9 0x1fa43e280930632 0x12f426684cb0ab2) (w 0x277c30484210782 0xb441c3866913e6 0x2c40d082550572 0x1adc35a866913be))) (q (q (w 0x9a42ae8007802e 0x2042b2403b812a 0xc640214073812a 0x1fa43c78125025e) (w 0x1334265805500de 0x277c4f9801b097a 0x223433f825d04ce 0x1afc00386930cd2)) (q (w 0xec03986bd0d6a 0x2540198a610782 0x1e005800d002e 0x11e2019c6750fed) (w 0x4fc28380bb02ae 0xf0418d83190ab2 0xee21084170062 0x131c01d86750fdd)))))))) (q (q (q (q (q (q (w 0x27cc0598033098a 0x14bc25d801713be 0x19a435e86930d6e 0x157435f867f0d6a) (w 0xcc33a87948067 0x1adc44988b70976 0xd42019c0350aba 0x2b40b2806907fa)) (q (w 0x1f62019c033088e 0xce01a80331516 0xee04a8a8b02f9 0xa3a021c6d71151) (w 0x23c07584070aae 0x1294251841700be 0x181c21285090a16 0x7e41d040558c12))) (q (q (w 0x3ac0478387004e 0x41c2c0805f05e2 0x6f40df841700ea 0x5f404a84bb095e) (w 0x131c02a86970c12 0x10940a98147098a 0x15601d80bf058a 0x10142c0829f0515)) (q (w 0x12ec3038055094e 0x2fc162817d028e 0xec05f80430076 0x10c03d80d28087) (w 0x80c066404382fa 0x50c0a0814e80ab 0x1be159813a80d3 0x2042039c37b0c8d)))) (q (q (q (w 0x2341dc80e904ba 0x46436f85c91142 0x63c06982c50b16 0x1cc016811113f6) (w 0x2fc2c0829f07a6 0x24b419c81e880eb 0x2b6c016407792e6 0x12d403a40798346)) (q (w 0x464121825480eb 0x45c56189fb0266 0x55424d855080f7 0x19e412f8221075e) (w 0x3a40a2881105d6 0x17240c3852d07fa 0x51c05489eb0dbe 0x20620f80bf058a))) (q (q (w 0x204412e83350149 0x2041fb83e501d2 0x1ec0f4841f0746 0xa7c03c8077079a) (w 0x27ac36f85c9002a 0x34c16281470152 0x4d445d4077817e 0xf4c03981a3005a)) (q (w 0x1604424807500ee 0xec04a84bb0086 0x3141ae403b82fa 0x22021c46508c6) (w 0x1752039c1dd03b2 0x1894257836f05f2 0xd240d14075811e 0x119c23480fc80ef))))) (q (q (q (q (w 0x11a4233841080f7 0x21652e806c8103 0x1522046c1db0345 0x7ec0d181e91062) (w 0x107c0a4857b0afe 0x45c2c040958b06 0x11aa04cc05b079e 0x16542c881810676)) (q (w 0x70c235409b8236 0x46c118833b0136 0xc2c413409b8b22 0x9741a3800d0147) (w 0x5c4365804102c6 0xfd411d80ad004e 0xfa419080971336 0x168c02983f307d6))) (q (q (w 0x9fc06940a7902e 0x3a43768a5f0d56 0x2b401380c7107a 0x1ab408c86970b92) (w 0x13c4476822d0d4a 0x51c01d80a902aa 0x266c1fa80a70226 0xc8404b85a3102e)) (q (w 0x29e1f983eb07d2 0x2b7c064838b003d 0x29c0b683c9004e 0xfac1f48321012e) (w 0x266c2d183f3102e 0xcfc0d78244803f 0x9c0b981c70642 0x25e4cd83f30136)))) (q (q (q (w 0x71c03680270d95 0x8ec04b805302be 0x26204bc3f51336 0x25c00f409989d2) (w 0x26401381730496 0x23a04bc3f31336 0x109444a4099884e 0x29e09382e48137)) (q (w 0x3060f1828110a5 0x52061c3c90149 0x43c0f588a1066e 0x287c123824511fe) (w 0x34c159806f0532 0xc0417e82bf058a 0x22440a4406f87ae 0x15fc2c080af018f))) (q (q (w 0xbe0c1802e8193 0x3361238ae707a5 0x640a384f10171 0xdcc03680d508ce) (w 0x1aa4300867b082e 0x51433686710cd6 0x3fc017819f13be 0x5c1e480e9032a)) (q (w 0x7240548a8b0226 0x16c4cd80cd013e 0x6621680cd015e 0xe8403c814911a1) (w 0xbc036806f03ca 0x2bc02d899b01fe 0x2fc21683c9019a 0x1be12e80c30032)))))) (q (q (q (q (w 0x2b409d83fd0371 0x55412f80e90173 0xae2037c0c300de 0xebc0e780bf076e) (w 0xc240a38079070a 0x95c0c1806d08ce 0x228405480d104aa 0x974159806f0162)) (q (w 0x30c074825f02aa 0x1a3c34b812a81a3 0x3fc05a817b082e 0x54c12b81771336) (w 0x44c27880e90162 0x1e406ac1470152 0x12ec011837d103a 0x55403780b11142))) (q (q (w 0x97406180e904be 0x8e15980d300ae 0x3441e588af05f5 0x1bc058825d0046) (w 0x30c074825f02aa 0x3460a4857e8047 0x15fc12a830703a1 0xdf4448838101a2)) (q (w 0x2142c080db80ae 0x55403780b10046 0x97406180e904be 0x91a011c25d019a) (w 0x8c013805b015e 0x3a412f8155085a 0x8e1e480c304ba 0x2bc02d81731639)))) (q (q (w 0x9c09d8247048a 0x1be01180c304ba 0x111c056825d0d91 0xc4c1b240e78186) (w 0x40e13087aa81e7 0x9843ce84db0f35 0x37c0d5826c820f 0xc4405e809d022a)) (q (w 0x4ec073816f07a6 0x30c12e8447015a 0xb1417e40bd80de 0x98c3c387890f2e) (w 0x1bf 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17114734827),(3,1148549862079783021),(4,13825851550),(5,140203236188269),(6,140202162446445),(7,1148556459149582519),(8,17249042672),(10,1053968765165699183),(11,2089050),(12,77078355881696855013130262),(13,153941828894725),(14,2804103279580172009500),(15,636378258548792359578095689877),(16,1085494516138827942),(17,16979525689),(18,94569275629730),(19,16980213949),(20,15906177189),(21,7221409362843901623858831242280964),(22,13557252186),(23,7896035226495780937880),(24,1747438439814627332),(25,631422266450287893676720857197),(26,15704498285),(27,60154260732378640807988774637947650087),(28,1769956439092584452),(29,15704457325),(30,77078319244930928784638076),(31,1035915882070867992),(32,11275534473),(33,127008492937399),(34,33852911673072113168908292),(35,7464719092237980071018853161967620),(36,13578406981847363199015),(37,118209782341785),(38,129206375243866),(39,1842014031989407748),(40,572023677156548664),(41,131957033582760),(42,314470321617993996908305301508),(44,117278791573448554891706372),(45,13691617436),(46,4169374031108691443716),(47,1769956437951479812),(48,1783467236833591300),(49,3925388547617817375448307576290143029193670688),(50,222656339492894),(51,66528037658703),(52,2878034374362090708996),(53,1860126849541783734),(54,13020446869),(55,16980213817),(56,572007186294161470),(57,122609976328282),(58,492788352830468668895249913766291731464222),(59,14898905163),(60,111063157874778),(61,129205166891098),(62,1823999633479925764),(63,224855362748446),(64,15772123320),(65,213860246470686),(66,873801694152302741),(67,217708537167902),(68,1720444884228071483),(69,1540281106178498585),(70,129207516127322),(71,215509513912350),(72,1270064574820999191),(74,1139542655643672666),(75,5213210694031928424644089090588841),(76,1765463286839099438),(77,572023680512254008),(78,873787398487720084),(80,871611346723598970849870987342),(81,108310016393272),(82,12215058489),(83,1540278906819960863),(84,15436021862),(85,508965585724760105),(91,126452293746778),(92,16980041881),(93,1751936541212688388),(94,16979796025),(95,17046683768),(96,9371909862031505743993),(97,1491001),(98,968380584794800279),(99,1157564759191429276),(100,139654956810389),(101,140203236450487),(102,16980050068),(103,17047617662),(104,139654957236412),(105,12483231802),(106,2676407966338576003788416271389721875681075223),(108,58492522782368505672031641141240102937),(109,626469296297257961392254148758),(110,2089085),(111,628938224351195971399476256790),(112,14353287334229588009006),(113,1148556459552653502),(114,1761428),(116,10201530392),(118,1148556459216978110),(119,31608786783903552322944493797692688067226759446546),(120,139648178307105),(121,13758570644),(122,102814874558554),(123,1765463286570541102),(124,6936816843473197728969946137067538),(125,102815008776282),(126,873801142919979098),(127,14362280022),(128,16912449656),(129,1144006672785547321),(131,7896044225445879554105),(132,16979959956),(133,1000352269940497351730329354269),(137,16107110512),(140,1491064),(141,140202699579566),(142,210015244001311),(143,139104396107964),(144,11806479191216354689049),(148,108208232936534519982293062),(150,7047502999208993161364),(151,12988048106798344429600),(152,15772188866),(155,108210667253658274253701167),(158,38387342839900000867311641),(159,58488303677168211638101258672267272196),(163,15704457322),(164,17249059056),(165,10805805208),(168,77076917053675704140742808),(169,983045),(170,11275272232),(172,1035923583082487973),(173,927844889882189994),(174,101717040758936),(181,34155142983842989261160452),(188,1144052859925217400),(191,819747502031044756),(194,255041944849009797557095907332),(200,1765463285496799278),(201,196828621234214),(204,61151830318190350381782599819715977220),(206,122609909481623),(207,14362280031),(210,32705069070835729072779648942522450199650622390276),(211,2804202359321729925138),(214,1878061525001658410),(216,34155032438489284604035076),(217,1441182670104338464),(218,69293758047160790948467845551450456068),(219,1720492717882990702),(221,128653061865529),(224,4132435506966810705950),(226,1747458785141817348),(228,140203236188329),(229,25234997372),(232,77682892686577302802784439),(234,113813212455002),(241,139650460467263),(242,112713566543962),(243,1914088669464338473),(244,14899429466),(245,11476992165),(246,139652943757403),(248,38388006886666652814245892),(251,101166345371796),(256,13135216819544397938756),(257,1751970081485447198),(259,1053954476615417947),(260,1342104577746755623),(261,1720571878760570927),(263,210015244501039),(264,314474551087272537458680733700),(266,103366643802266),(270,131405465510039),(275,176480139796542),(276,69825900961833),(279,1373639670742876164),(281,1058446529357226146),(306,8388976681),(311,1751948089373245444),(314,227054654545955),(329,13355929156956256428111),(330,9372081028500267327595),(339,208915598368813),(342,743160466217926712),(343,109417084915129651878133802),(344,13691756731),(348,140201558532279),(357,210015244214303),(361,1153061708313059515),(362,4169328986866886074372),(365,233659576410150),(368,1080992561953177711),(378,21743886405),(379,229252805451826),(383,118210252169369),(390,178125984538690),(404,167680758104094),(407,111230473644515311555035244),(411,139103993036956),(417,9372081028507380973679),(418,1148549312391405783),(425,118210789105823),(441,193520355352608),(444,9298240005718479437935),(447,1720444882751512635),(453,1080995317913796767),(455,1085496715363328169),(456,27985420365),(457,15503384725),(458,1697925783156621341),(464,139104395829450),(477,131955757547615),(478,14499703851815465615364),(482,1080994218401947820),(484,153),(492,9372081028507381202968),(502,1769634),(506,17114521807),(526,1612358492768493606),(534,139100503253161),(537,1540287703517159503),(539,1589832798117167145),(541,210015244476447),(545,14094393438487771480158),(547,12282265753),(552,138548666662945),(553,226511610380409),(579,210015244656687),(581,1697919189107138598),(598,15772172437),(602,1892501),(608,1720571878760570959),(615,1540282755446251587),(621,69827109249083),(635,13221437476),(666,871606505891940995761164451872),(673,4686036004056456814651),(674,2916429),(677,128653061865505),(684,27985068082),(691,1720444883825385559),(710,1720444884026638395),(728,1720444884228071511),(737,572015983461122086),(740,3547457),(741,27716632626),(749,124825059142337090847719446),(751,1819486138717716498),(756,544968544220545055),(765,3449113),(769,3186971),(770,210015244632155),(771,3416379),(772,3416411),(774,109416642148224890116423754),(777,3252519),(782,3186987),(783,3219755),(786,3219787),(792,8855121769051915272252),(804,572023680512221240),(807,3252549),(815,139104396058812),(820,3383639),(821,3449175),(828,4685954936513512472608),(831,3514721),(834,1441185969646010393),(838,115465624470716807497236583),(841,3481959),(843,3416427),(852,3481969),(856,1053944575775555645),(866,25636626463),(869,12617973923),(896,210015244501051),(898,1720477324451766366),(909,4686036004053235204121),(922,195720250761257),(934,1441214007192395801),(938,11216124833512066236456),(940,210015244443679),(942,12348530725),(946,103364026114156),(954,792373507637275007030577659936),(956,855785096552456355),(958,12617810073),(1029,100066833408057),(1031,66525956866098),(1032,11806488197316097802265),(1039,3137657),(1044,8781650092566125297735),(1060,16980476091),(1064,13209409044479287640143),(1065,69827109306430),(1066,15503909014),(1069,544996034964029478),(1073,3383679),(1075,4686017992406457630776),(1080,210015244476478),(1082,3416445),(1084,69827109249086),(1086,3481897),(1094,3514649),(1096,139104396091548),(1097,3416421),(1098,572023680512278584),(1104,127005875314838),(1109,210015244443710),(1112,1612358493171146790),(1114,1612358493171146822),(1115,2916357),(1120,68727597793340),(1123,8121057348),(1125,210015244574799),(1134,11806195463340117188633),(1136,8121057316),(1139,118209782268057),(1141,1148520721666203814),(1143,9372081028507381481530),(1147,1144046255204180077),(1180,129204160364709),(1182,17181941995),(1184,1144036913717919918),(1189,69827109437531),(1190,1720444883825385566),(1191,1720444883825385563),(1192,855787295844130979),(1194,1540300897656692806),(1195,8120844338),(1197,1067481766225600674),(1203,122060220588185),(1206,1720444882952609823),(1209,128657827389637),(1212,94902890714777103783714842),(1219,1761476),(1224,1720444884228071486),(1229,1761485),(1233,1153061708111732943),(1236,1148521271623344298),(1239,842274297670394025),(1240,1761349),(1245,66524614721561),(1246,208915598770235),(1263,188022595969046),(1266,1720444882751512638),(1267,1540300897656692758),(1269,1720444883825385534),(1270,140201558532283),(1273,188022595969094),(1274,14093884491596361850967),(1276,25502392365),(1277,102265051635863),(1279,115460902239311139005259838),(1284,572025879401316411),(1289,23891640325),(1292,140754468872379),(1295,139100973129898),(1301,572025879535648827),(1302,1761433),(1308,963877533245440151),(1327,1441214007326613529),(1335,1071983719336976550),(1342,127006345191593),(1345,15503909047),(1349,17114833137),(1354,1612347497383321641),(1362,1144052858179518559),(1365,139651869827258),(1369,206720401080441),(1370,138554573144173),(1376,792354168587783369254035193888),(1383,9298212981914779746415),(1385,1053944575909773375),(1387,1135009369202589759),(1392,14094366432287129591914),(1396,963872583362273338),(1402,963872583362273343),(1407,14094366441083222614110),(1422,92369178271801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474264 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x98c3cb88790f11 0x7540ce81e881cf 0x2c44fd80df00f2 0x39c15f825500ae) (w 0x8c05e806f019a 0x15fa06fc25d0186 0x15c1598849018e 0x266c06f40c780de)) (q (w 0x1ba063c06f018e 0x4e42cf40df9336 0x39e12a8a390716 0x1e4401f848b0ab9) (w 0x28e412b817704c6 0x119c0dd80e705b2 0x33401784b500da 0x6540638a8b01be))) (q (q (w 0x15c05e8b1d0296 0x974061802300de 0xfb423280968047 0x1b2a017ca8b07e6) (w 0xfcc1f6802f02ba 0xc4c1e9402f8afe 0x119c256824a807f 0x7b4414807080af)) (q (w 0x287c07a82bf040e 0x4ba037c15b0536 0x117c018804504de 0x19ac0f3867f06e6) (w 0x1c0436c86db0dba 0x47c2a3806e80e3 0x67c03880d31432 0x4c0a680e501fe)))) (q (q (q (w 0x99c0aa802503d6 0x414057824b048e 0x1604271889109c2 0x5140a3811902a6) (w 0x2a2c05f852f01d2 0x204411380fe8027 0x9c069899b058a 0x2fc009829f0566)) (q (w 0x4e07480231516 0x218c2c684250129 0xa7c17088110c76 0x87c08d402581a6) (w 0x7d400f81610b22 0xae41e783ed03de 0x266c1fa83f309d2 0x2544109895a803f))) (q (q (w 0x1be0a889a905a2 0x21427480b101b5 0x99c21682470032 0x46400980d10b02) (w 0x42401f84e880e3 0x10dc22f403f8b02 0x1d340f38640812b 0x25e16182d502d6)) (q (w 0x79c06b80b502d5 0x297c31f86410bf6 0xfc04f8095012e 0x105c03881550156) (w 0x3fc0cf806f01a6 0x5c2bf8581003e 0x4640a9802301a2 0x3a40a2803b028e))))) (q (q (q (q (w 0x6201fc0130226 0xec13381c901aa 0x46400b802701a6 0xfc1598025017e) (w 0x6601180e90026 0x5ac07580b50bb5 0x190431d809703ce 0x554055874d012a)) (q (w 0x67c00b84170032 0x944cd80bf01fe 0xa7c159802701a6 0x5140098113007e) (w 0x51c0a9802301d2 0x4e08c80b90076 0x92c12382671271 0x160419b84df015e))) (q (q (w 0x3ca00cc1190026 0x119c0984025815a 0x640138313007f 0x27d43e340138026) (w 0x10d44f2870115a6 0x1c604487be8033 0x6600c87d30faa 0x22621084250fb5)) (q (w 0x5c4125817302fd 0x1c3b240958496 0x2bfc57a8870812f 0xb44b981e88157) (w 0x6a4244846a816b 0x92c123815d02de 0xf3c1e9830f065a 0x91c13380288173)))) (q (q (q (w 0x47c32f80b90496 0xf2406480d10b02 0x51429f87908053 0x1ac22940b988ba) (w 0x742035c0290026 0xf1418380e70702 0x99c216808509d2 0x160425a857f1516)) (q (w 0x183417989f2810b 0x13c32982f5061a 0x1a5c00b8413082e 0x13e449846d1426) (w 0x1fcc3d180470f89 0x75c02740478f1e 0x159435a86690d6e 0x1e740b4804e817b))) (q (q (w 0xe041a0831513e6 0x5c02380bd09d2 0x1b042e486b50cd2 0x1aa402980411426) (w 0x11b418588e10d7a 0x8c2b286b71126 0x1ac03784b51516 0x21425d80130052)) (q (w 0x106014858100d6 0x1604020801f005d 0x7e0148a8b0afe 0xf4c189809509d1) (w 0x7c0148a8b0b02 0x2a2c009801f012e 0x13dc1e8401f8052 0x2b41fe877d02ca)))))) (q (q (q (q (q (w 0x92a00fc013003e 0x8c1e9830b055a 0x2bc2c084bb0026 0x1e5a00fc01f066e) (w 0x1a143c440299376 0x218c2e480291156 0x266c2b086b50d82 0x9c14f80130046)) (q (w 0xa600f82b303c6 0x8942a5806700d1 0x6c17382e90456 0x1afc360888d0b92) (w 0x22c097805c805f 0x6c17787af0782 0x19a4446867f0b92 0x51435a86bf0d82))) (q (q (w 0x266c3c287b71566 0x8c01480171516 0x7c013829f0026 0x279c05980ee8053) (w 0xb1404787bf0c4a 0x1e5a020c2c9058e 0x11e3c4878706fe 0x1b0443185c90d0a)) (q (w 0x25543df404f8d6a 0x18141628041072e 0x3c44ff8afe8083 0x218c2e482e90a96) (w 0x2bfa029c6b50d82 0x11ea033c2c515d2 0x2cc12c818502ee 0x17a40a280d70162)))) (q (q (q (w 0x1f343ed80b70582 0xafc00d80670f2e 0x14c3498863111a 0x158435e86b50d7e) (w 0x794036814d08ca 0x27c1218079009a 0xa7c009802307a6 0x266c18980290566)) (q (w 0x362029c01f004e 0x13bc2c2848d09c2 0x6630280ab0032 0x172c1a48287080d) (w 0x33c1e083a10112 0x266c00c87cd0fb6 0x70422f401990c6 0xf040448145025e))) (q (q (w 0x1f6c29782c10bd2 0x24f402081490f9a 0x172402380190942 0x182443186690cfe) (w 0x1ad435f86c1009e 0x4c01185610d6e 0x266c1b582b3053e 0x66029801f004e)) (q (w 0xdac011803f005d 0x6454586310626 0x4c00f829f004e 0x117c02e81c0805f) (w 0xf040538421025e 0x39c2354041840a 0x2b0413381c90ef2 0xdac14f82ef0082))))) (q (q (q (q (w 0x172433f86b50cd2 0x223400d82bf0d82 0xa42b2802f0d7e 0x9c00c80171516) (w 0x1060118013003e 0x1c02082e30171 0x159435e86a9005e 0x8c01480191516)) (q (w 0x9c189803f0026 0x7c013899b003e 0x1e00f8027004a 0xb2009c0b507a5) (w 0x117a00cc04d00f6 0x5142098417008a 0x14d200fc6bf0cfe 0x224c01580a70282))) (q (q (w 0x172435f867f0d6e 0x19a41ee83190d82 0x262011c5610d6a 0x1a422f841700be) (w 0x9e30e8030804b 0xa60d881c50a71 0xae176875505d1 0x1c2016c3bb0885)) (q (w 0x33c570802d0b62 0xda017c81f005b 0x189430a82090e6a 0x64403280750c3e) (w 0x131c0d9846e807f 0x1b042e486b71126 0x96c23380c48083 0x3ec004404788d2)))) (q (q (q (w 0x26039808d03d2 0x136025815911cd 0xfcc42a8393079d 0x14e2308034809f) (w 0x134c2bc81e108dd 0x194155810a80bb 0x196260820b036a 0xb241ca822f0055)) (q (w 0x1b042e48065023a 0xe44449887500ba 0x1af4349820b0d6e 0xae2af86b510c6) (w 0x2b3c4a780370839 0x184c03f86610fee 0x1c3f784c1010e 0x19620d81b4806f))) (q (q (w 0x6b2033c4d30779 0x25342e186d70412 0x1ae00387ca80d3 0xaf2036c0070f51) (w 0x1c3ec406f800e 0x1d6003880480e3 0x1ff203cc0070fdd 0x1c3ca407f800e)) (q (w 0x460038010810b 0x1eea043c0070201 0x1c3fb4089800e 0x2560038712811b) (w 0x2ad204bc00715ad 0x1c1004099800e 0x29e0038178813f 0x2b3a055c0070395))))))) (q (q (q (q (q (q (w 0x1c55240b1800e 0x2de003832e816b 0x114205cc00701d9 0x1c1ec40bd800e) (w 0x31e00383788187 0xa52064c0070685 0x1c15740cd800e 0x3460038128819f)) (q (w 0x38a050c0070141 0x1c00740d5800e 0xf6003803c801f 0x2e2003c00711dd) (w 0x268c16989ed068a 0x1a5c03b84a88173 0x106c16581b480ef 0x36621f896c81af))) (q (q (w 0xaa008c0110171 0x1f0c37b87cd0a5e 0x12b401a4007800e 0xf3c4c389bd061e) (w 0xfcc2af86b710ea 0x274088806e8173 0x12b404080c50466 0x1be133846708d2)) (q (w 0x21d400389bd006a 0x1e0ca855f0d6e 0x162026c04d088d 0x1b140a281f10106) (w 0x82c1c889f91196 0x21d43e187cd0f0e 0x13405c8893116e 0x1ad443186bf0cfe)))) (q (q (q (w 0x157c35b86bd0d26 0x1bc01b4007800e 0x1a4c35b8697032a 0x1ad443182cb0d7a) (w 0xde03a806b0abe 0x21440885450071 0xb2c0478037009a 0x218c2e484c10416)) (q (w 0x1ad436088930d26 0x1d42af86b70d7a 0x1c04a807900d6 0x21d415380d6800f) (w 0x218c35e86930f66 0x1adc44988b70d6a 0x2243d687bd0abe 0x1d640324007800e))) (q (q (w 0x17445b80070f7e 0x1a4c35b889310ea 0x157c35a88630d7a 0x21d402e88b701ae) (w 0x1af434986b71126 0xde2af86b510c6 0xdc3e182a500a1 0x9bc0488978806f)) (q (w 0x214423d83e30aae 0xb0407b808f0636 0xf243cb40398c06 0x19c01880390242) (w 0x1c5c20a841b0bd2 0x1a4c30382a50fb6 0x172435a86690d7a 0x1744de85450d82))))) (q (q (q (q (w 0x157c35b889310ea 0xdc3e680070fe2 0x218c05a8700806f 0x1ac03a855f0d6a) (w 0x2372003c007006e 0x37400340378586 0x4dc19487748073 0x594122829f006e)) (q (w 0x34133846f0526 0x1a5c34985c90112 0x1af436080411126 0x5c01e85610d6e) (w 0x23403580790a5e 0x2140ca80070002 0xde01c83c9017a 0x133c1ba8093034d))) (q (q (w 0x105c46388e1101e 0xcc1e0842113be 0x1b4000801700e2 0xce2af86b50cd2) (w 0xe40038089009a 0x116400f403d806e 0x104c0068293004a 0x14bc00b80330e6a)) (q (w 0x1adc34b8893012a 0x1a4c54a86bf0cfe 0x1e4000808d0d7a 0x214055808900da) (w 0xe40038037007a 0x344d8846c803f 0x8c05d8028801b 0xc6404582750166)))) (q (q (q (w 0x10844f984170866 0x3403883c113be 0x1aa435b8893012a 0x104c35a86690d7a) (w 0x1e403f8565002e 0x7c03583c9010a 0xe40448039000e 0xc4101878e800f)) (q (w 0x106420d84610c92 0x1e1c3c480d9054e 0x218c35b88750f2e 0x1afc446801b0d6a) (w 0x360038a830ac2 0x10641078509027d 0x1f3457489f9036e 0x15e4358810d137a))) (q (q (w 0x3400d8461006a 0x218c446867f0792 0x1adc35a86bf10ea 0x1c2978a830ac2) (w 0x6e0278006801b 0x7e3e68ae90e09 0x21d400380531379 0x1ad4431801f0d6e)) (q (w 0x374006801b0ac2 0x6241338020801b 0xb405189868037 0x1ad44318461006a) (w 0x37400680070abe 0x7e05a8852801b 0x107c05a80430111 0x158435a88630e02)))))) (q (q (q (q (q (w 0x3403a806b000e 0x105c1ba80f88047 0x1564237823f0842 0x724036800b08da) (w 0x5c03883c11126 0x1adc35a86690196 0x1c01180890abe 0x1e1a003c00d00d6)) (q (w 0x98c3c687970a86 0x1bc01a8a2d0376 0x136c3c4400b800e 0xf2413187970f0e) (w 0x1af2005c0070016 0xb742ae835305b6 0x12c47382ff02ee 0x1c131808500f2))) (q (q (w 0x1d404b801f0016 0x25044b3400b8016 0x1c58e804b05fe 0x340838006801b) (w 0x1c005800d8206 0x1c51680a48017 0x7c06087bc803f 0x82005c00b003f)) (q (w 0x2c7405681f7031a 0x1c12e800b0036 0x98c061400b803e 0x1184537802e803f) (w 0x2284555821d0312 0x294005801f14fa 0x202a005c0070792 0x2e003800b001a)))) (q (q (q (w 0x36460875d11c1 0x212005c0dd0015 0x2c1e4800704c6 0x2e1c48044800f) (w 0x1ec15882150011 0x2bc09640098032 0x1ec158805b0532 0x1c1e4838f0032)) (q (w 0x7c385802a8043 0xf2401087eb11ee 0x7e20a8035032a 0x7a008c0010021) (w 0x64c06a401f81ba 0x99c47582d102ee 0x7a011c52f000e 0x99c006401f8992))) (q (q (w 0x961338080801b 0x7432780050619 0x174236846f00c2 0x1064002c579021a) (w 0x1adc44988b710ea 0x65400683c91566 0x7ac02b400d803e 0x6403d82b10536)) (q (w 0x1c0068415003b 0xc2ef82f6803f 0x193c0028167061a 0x11bc2a2806100fa) (w 0x21d445b82a908da 0x230435b810d1126 0xf2413d8b1d0ac6 0x1c00f8035001a))))) (q (q (q (q (w 0x1c010801c8007 0x118c07e8012800b 0xa006c465096a 0x34003401388c2) (w 0x10540018013003f 0x198c21280a08007 0x19fc10584c101c2 0x1ad435f869310c6)) (q (w 0x1e4131855f0d7a 0x1d429783c9010a 0x118400280030002 0x27ac093803e8003) (w 0x218c10580d10982 0x1ad444986970d26 0x225442d86b70d7a 0x1d405882630abe))) (q (q (w 0x214003827b002e 0x1e4000808d0792 0x2c404d40058006 0xc042826300ea) (w 0x3c04440138792 0x1c0028013001f 0x7a002c0030002 0x222009c0050002)) (q (w 0x21c400fc2bf14fa 0xdcc02a402180ea 0x25405e894b084a 0x218c21d86bf0cfe) (w 0x214131855f0d6a 0x1b439a80030792 0x1435a88630042 0x98c2af86b71126)))) (q (q (q (w 0x4c03a83c9010a 0x3c0018001011a 0x600180070002 0x82406780470169) (w 0x6440bb80490c3e 0x22c42c382bf0112 0x3242438867116a 0x224c003827b00ea)) (q (w 0x1a4c35486b70d2e 0x157c35a88630d7a 0x1fc1e4808504c6 0x8c044400580f2) (w 0x31c0cc809e8027 0x224c04a808d0132 0x1af435486b70d2e 0xf2404282630abe))) (q (q (w 0x1400b807900fe 0x692010c0030002 0x10cc18c89570126 0x27cc20b89df0116) (w 0x4c038806d0782 0x1c20980210022 0x21f435b8893012a 0x1ad433486bd0d26)) (q (w 0xf2404282630abe 0x1400b807900fe 0x1184002c0030002 0x264400f80b68023) (w 0x440468099019a 0x218c35e86a900ea 0x214131855f0d6a 0xc000807f0792)))))))) (q (q (q (q (q (w 0x11840074001800a 0xc00380050002 0x54a001c0870003 0x408c40058002) (w 0x189c3328062800f 0x134c02f867f0b92 0x106c36e86df06ee 0x3fc0cf88ab1412)) (q (w 0x3a40a2800700de 0xb14152852f0792 0xc0ca80d3017e 0x28aa003c001000a) (w 0xc05f803b002a 0x844074400f8002 0x55413282290792 0x3c05f80a9000e))) (q (q (w 0x4002800301a6 0x1a3c36b868c800f 0x51c01d801500ee 0x1c05480bf0012) (w 0x99c4d780730002 0x10540008119000e 0x10bc034400f8006 0x1f402f8623011e)) (q (w 0xc002841b0832 0x5401d81470152 0x9a008c001017e 0x10c408680690832) (w 0xec00a8011027a 0x1405480bf028e 0x24008c0010006 0x8a4132800704f6)))) (q (q (q (w 0x55412f80bf0152 0x451680e9001e 0x2600184150006 0x3e00c82b10049) (w 0x1a5c4fc800b0951 0x159c33c86d710ea 0x3c0a3803b002a 0x3fc054852f0832)) (q (w 0x4640008003000a 0x3a40cf81450836 0x2fc00380090792 0x42002c0030002) (w 0x74132822904be 0xf24074800502aa 0x1c13d80a9017e 0xa002c0030002))) (q (q (w 0x3740028007882a 0x46400d80058006 0x14c38d40098002 0x14004815504be) (w 0x34c05f83c901d2 0x32004c0010006 0x1420a800b88c2 0x5a002c0030012)) (q (w 0x44a002c005000e 0x29a004c0050002 0x14001800101ba 0x242648002801b) (w 0x3e230800c8013 0x34c05f82e11455 0xc0028001001e 0x1c006800b0012))))) (q (w 0x18415002e 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u42 := (R u106 Z2117 106)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2474264 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4165,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1113 7),(R u100 Z2269 100),Z3439⟩,⟨(R u7 (R u6 Z318 6) 7),Z1431,(R u113 Z2624 113),Z3763⟩,⟨(R Z628 u69 69),(R u65 Z1673 65),Z2815,Z3922⟩,⟨Z925,(R u70 Z1947 70),(R (R (R Z3209 u110 110) u122 122) u125 125),Z4014⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1163,(R u48 Z2383 48),Z3521⟩,⟨(R (R Z446 u26 26) u42 42),(R u32 Z1483 32),Z2700,Z3823⟩,⟨(R u7 Z697 7),(R u100 Z1774 100),Z2846,Z3942⟩,⟨(R Z974 u52 52),(R u71 Z1997 71),Z3291,Z4042⟩⟩,⟨⟨Z188,(R (R Z1237 u26 26) u27 27),Z2419,Z3617⟩,⟨Z510,(R u32 Z1536 32),Z2757,Z3864⟩,⟨(R u48 (R u32 Z749 32) 48),(R u100 Z1848 100),Z2887,Z3970⟩,⟨(R Z1025 u5 5),(R u57 Z2076 57),Z3331,Z4081⟩⟩,⟨⟨(R u7 Z287 7),(R u32 Z1393 32),(R u121 (R u113 Z2525 113) 121),Z3670⟩,⟨Z575,(R u32 Z1589 32),Z2793,Z3896⟩,⟨(R u113 (R u65 Z834 65) 113),Z1895,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3988⟩,⟨(R u6 Z1074 6),(R (R Z2194 u44 44) u59 59),Z3382,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1122 7),Z2317,Z3465⟩,⟨(R u71 (R u70 Z344 70) 71),(R Z1450 u61 61),(R Z2645 u123 123),Z3780⟩,⟨(R u6 Z647 6),(R u113 (R u65 Z1685 65) 113),Z2820,Z3930⟩,⟨Z933,(R u7 Z1962 7),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4022⟩⟩,⟨⟨Z88,Z1176,(R u48 Z2387 48),Z3550⟩,⟨(R u106 (R u90 Z457 90) 106),(R u32 Z1496 32),(R (R Z2721 u49 49) u61 61),Z3829⟩,⟨Z709,Z1789,Z2855,Z3946⟩,⟨Z979,(R u71 Z2003 71),(R (R Z3313 u96 96) u112 112),Z4046⟩⟩,⟨⟨(R u6 Z259 6),(R (R u90 (R Z1319 u89 89) 90) u122 122),Z2424,Z3629⟩,⟨Z521,(R u32 Z1544 32),(R u50 Z2764 50),Z3874⟩,⟨(R (R Z790 u96 96) u112 112),Z1852,Z2902,Z3974⟩,⟨Z1035,(R u57 Z2083 57),Z3339,Z4087⟩⟩,⟨⟨(R u71 Z302 71),(R u90 Z1404 90),(R u121 (R u113 Z2532 113) 121),Z3716⟩,⟨Z590,(R (R u32 Z1610 32) u64 64),(R Z2802 u114 114),Z3902⟩,⟨(R u50 Z858 50),(R Z1904 u69 69),Z3096,Z3998⟩,⟨(R u70 Z1086 70),(R (R Z2217 u105 105) u123 123),Z3388,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1144 71),(R (R Z2328 u105 105) u125 125),Z3498⟩,⟨(R u1 Z379 1),Z1457,(R u100 Z2681 100),Z3787⟩,⟨(R u70 Z667 70),(R u106 Z1724 106),Z2834,Z3934⟩,⟨Z947,(R u7 Z1973 7),Z3245,Z4028⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1190,(R u48 Z2392 48),Z3591⟩,⟨Z474,(R u90 Z1513 90),(R u113 Z2732 113),Z3835⟩,⟨(R u71 Z723 71),(R u100 Z1832 100),Z2862,Z3952⟩,⟨Z998,(R u48 Z2019 48),Z3317,(R Z4068 u27 27)⟩⟩,⟨⟨(R u70 Z272 70),Z1356,(R Z2430 u112 112),Z3637⟩,⟨Z533,Z1573,(R u50 Z2770 50),Z3879⟩,⟨(R u1 Z798 1),(R Z1874 u5 5),Z2908,Z3978⟩,⟨Z1048,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3357,Z4126⟩⟩,⟨⟨(R u71 Z310 71),Z1411,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3724⟩,⟨(R Z602 u5 5),Z1640,Z2807,Z3906⟩,⟨(R u90 Z876 90),(R u6 Z1918 6),(R (R Z3101 u122 122) u123 123),Z4006⟩,⟨(R u70 Z1095 70),(R (R Z2222 u105 105) u123 123),Z3417,Z4157⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u71 Z1153 71),(R u48 (R u46 Z2343 46) 48),Z3510⟩,⟨(R u65 Z399 65),(R (R Z1477 u89 89) u125 125),Z2691,Z3805⟩,⟨(R Z682 u110 110),Z1760,Z2839,Z3938⟩,⟨Z953,(R u7 Z1978 7),(R (R Z3258 u123 123) u125 125),(R Z4033 u27 27)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1210 u96 96),Z2396,Z3613⟩,⟨(R Z495 u27 27),(R u90 Z1525 90),(R Z2750 u125 125),Z3860⟩,⟨(R u71 Z730 71),(R u100 Z1837 100),(R (R Z2881 u52 52) u64 64),Z3962⟩,⟨Z1004,(R u100 Z2043 100),Z3321,(R Z4074 u27 27)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1373 u123 123),(R u48 (R u46 Z2437 46) 48),Z3647⟩,⟨(R Z551 u44 44),Z1579,Z2782,Z3883⟩,⟨(R u65 Z821 65),Z1883,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z3982⟩,⟨(R u6 Z1060 6),Z2181,Z3375,Z4130⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1426 u96 96),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3758⟩,⟨Z619,(R u1 Z1653 1),Z2811,Z3912⟩,⟨Z902,(R u70 Z1935 70),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4010⟩,⟨(R u70 Z1102 70),(R u100 Z2257 100),Z3433,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4166,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1116 7),Z2276,Z3441⟩,⟨(R u7 (R u6 Z319 6) 7),Z1433,(R u113 Z2633 113),Z3775⟩,⟨(R Z630 u69 69),(R u113 (R u65 Z1676 65) 113),Z2817,Z3927⟩,⟨Z926,(R u70 Z1950 70),Z3211,Z4015⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u32 Z1168 32),(R u48 Z2384 48),Z3524⟩,⟨(R u90 Z450 90),(R u32 Z1484 32),Z2703,Z3826⟩,⟨(R u7 Z700 7),(R u100 Z1777 100),Z2847,Z3943⟩,⟨(R Z975 u52 52),(R u71 Z1999 71),Z3292,Z4043⟩⟩,⟨⟨(R u6 Z255 6),(R u90 Z1307 90),Z2420,Z3618⟩,⟨Z512,(R u32 Z1537 32),(R u50 Z2758 50),Z3866⟩,⟨(R u48 (R u32 Z755 32) 48),(R u100 Z1849 100),Z2890,Z3971⟩,⟨Z1031,(R u57 Z2078 57),Z3333,Z4084⟩⟩,⟨⟨(R u7 Z297 7),(R u32 Z1394 32),(R u121 (R u113 Z2528 113) 121),Z3689⟩,⟨Z578,(R u32 Z1595 32),Z2794,Z3897⟩,⟨(R u113 (R u65 Z837 65) 113),(R Z1900 u69 69),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3995⟩,⟨(R u6 Z1076 6),(R (R Z2195 u44 44) u59 59),Z3384,Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1127 7),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3489⟩,⟨(R u71 (R u70 Z345 70) 71),(R Z1452 u61 61),Z2678,Z3783⟩,⟨(R u46 (R u6 Z648 6) 46),Z1693,Z2821,Z3931⟩,⟨Z935,(R u7 Z1965 7),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4023⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u32 Z1178 32),(R u48 Z2388 48),Z3553⟩,⟨(R u90 Z459 90),(R u32 Z1497 32),(R (R Z2722 u49 49) u61 61),Z3830⟩,⟨(R u71 Z714 71),Z1798,Z2857,(R Z3949 u27 27)⟩,⟨Z980,(R u71 Z2004 71),(R (R Z3314 u96 96) u112 112),Z4047⟩⟩,⟨⟨(R u6 Z261 6),(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2425,Z3632⟩,⟨Z522,Z1550,(R u50 Z2765 50),Z3875⟩,⟨(R (R Z791 u96 96) u112 112),Z1860,Z2903,Z3975⟩,⟨Z1039,(R u106 Z2158 106),Z3341,Z4088⟩⟩,⟨⟨(R u71 Z303 71),(R u90 Z1405 90),(R (R u113 Z2537 113) u114 114),Z3719⟩,⟨Z596,(R (R u32 Z1611 32) u64 64),(R Z2804 u114 114),Z3903⟩,⟨(R Z866 u26 26),Z1905,Z3097,Z4003⟩,⟨(R u70 Z1089 70),(R (R Z2219 u105 105) u123 123),Z3390,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1148 71),(R u48 (R u46 Z2331 46) 48),Z3501⟩,⟨(R u1 Z382 1),Z1462,Z2682,Z3789⟩,⟨(R u70 Z670 70),(R u106 (R u100 Z1730 100) 106),Z2836,Z3935⟩,⟨Z950,(R u7 Z1974 7),Z3246,Z4029⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1193,Z2393,Z3598⟩,⟨Z478,(R u90 Z1514 90),Z2736,Z3854⟩,⟨(R u71 Z726 71),(R u100 Z1833 100),Z2863,Z3959⟩,⟨Z1000,(R u48 Z2025 48),Z3318,(R Z4071 u27 27)⟩⟩,⟨⟨(R u70 Z273 70),(R (R Z1370 u89 89) u123 123),(R Z2431 u112 112),Z3641⟩,⟨Z548,Z1575,(R u50 Z2771 50),Z3880⟩,⟨(R u1 Z800 1),(R Z1875 u5 5),Z2909,Z3979⟩,⟨(R Z1051 u69 69),(R (R (R u106 (R Z2168 u105 105) 106) u110 110) u122 122),Z3359,Z4127⟩⟩,⟨⟨(R u71 Z311 71),(R u90 Z1415 90),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3735⟩,⟨Z613,(R u1 Z1644 1),Z2808,(R Z3909 u27 27)⟩,⟨(R u90 Z882 90),(R u46 (R u6 Z1920 6) 46),(R (R Z3102 u122 122) u123 123),Z4007⟩,⟨(R u70 Z1097 70),(R u106 (R u100 Z2251 100) 106),Z3424,Z4158⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u71 Z1155 71),(R u48 (R u46 Z2345 46) 48),Z3512⟩,⟨(R u65 Z405 65),(R (R Z1479 u89 89) u125 125),(R u100 Z2692 100),Z3806⟩,⟨Z686,Z1763,Z2840,Z3939⟩,⟨Z957,(R u71 Z1988 71),(R (R Z3259 u123 123) u125 125),Z4034⟩⟩,⟨⟨(R Z163 u36 36),(R Z1214 u96 96),Z2398,Z3614⟩,⟨(R Z500 u27 27),(R u90 Z1526 90),Z2753,Z3861⟩,⟨(R u71 Z732 71),(R u100 Z1839 100),(R Z2883 u64 64),Z3967⟩,⟨Z1013,(R u100 Z2049 100),Z3324,(R Z4075 u27 27)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z1374 u89 89) u123 123),(R u48 (R u46 Z2439 46) 48),Z3661⟩,⟨(R Z552 u44 44),(R Z1581 u96 96),Z2783,Z3884⟩,⟨(R u65 Z824 65),Z1886,Z3052,(R Z3985 u27 27)⟩,⟨(R u6 Z1069 6),Z2188,Z3376,Z4131⟩⟩,⟨⟨Z315,Z1428,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3760⟩,⟨Z622,(R u1 Z1655 1),Z2812,Z3919⟩,⟨Z905,(R u70 Z1938 70),(R (R (R Z3205 u110 110) u122 122) u125 125),Z4011⟩,⟨(R u70 Z1103 70),(R u106 (R u100 Z2263 100) 106),Z3434,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4167,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1118 7),(R u46 Z2285 46),Z3443⟩,⟨(R u71 (R u70 Z342 70) 71),Z1434,(R u113 Z2636 113),Z3776⟩,⟨Z633,(R u65 Z1679 65),Z2818,Z3928⟩,⟨Z929,(R Z1952 u110 110),Z3231,(R Z4017 u27 27)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u32 Z1172 32),(R u48 Z2385 48),Z3531⟩,⟨(R u106 Z451 106),(R u32 Z1485 32),Z2704,Z3827⟩,⟨(R u7 Z703 7),(R u100 Z1778 100),Z2849,Z3944⟩,⟨(R Z976 u52 52),(R u71 Z2000 71),Z3295,Z4044⟩⟩,⟨⟨(R u6 Z256 6),(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2421,Z3619⟩,⟨Z516,(R u32 Z1538 32),(R u50 Z2759 50),Z3868⟩,⟨(R u48 (R u32 Z758 32) 48),(R u100 Z1850 100),Z2896,Z3972⟩,⟨Z1032,(R u57 Z2080 57),Z3335,Z4085⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1395,(R u121 (R u113 Z2529 113) 121),Z3690⟩,⟨Z579,(R u32 Z1608 32),(R Z2800 u114 114),Z3900⟩,⟨Z845,(R Z1901 u69 69),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3996⟩,⟨(R u6 Z1077 6),Z2203,Z3385,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u7 Z1129 7),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3491⟩,⟨Z368,(R Z1453 u61 61),(R u100 Z2679 100),Z3784⟩,⟨(R u46 (R u6 Z653 6) 46),(R (R Z1715 u36 36) u42 42),Z2823,Z3932⟩,⟨Z939,(R u7 Z1968 7),(R (R Z3235 u61 61) u64 64),Z4026⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u32 Z1181 32),(R u48 Z2389 48),Z3555⟩,⟨(R u106 (R u90 Z463 90) 106),(R Z1506 u26 26),(R (R Z2725 u49 49) u61 61),Z3832⟩,⟨(R u71 Z720 71),(R u100 Z1827 100),Z2858,(R Z3950 u27 27)⟩,⟨Z995,Z2005,(R (R Z3315 u96 96) u112 112),(R Z4063 u27 27)⟩⟩,⟨⟨(R u6 Z263 6),(R (R u90 Z1321 90) u122 122),Z2427,Z3633⟩,⟨Z525,Z1571,(R u50 Z2766 50),Z3876⟩,⟨Z792,Z1866,Z2906,Z3976⟩,⟨Z1041,(R (R (R u106 (R Z2164 u105 105) 106) u110 110) u122 122),Z3352,Z4089⟩⟩,⟨⟨(R u71 Z308 71),Z1409,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3721⟩,⟨Z599,(R (R u32 Z1612 32) u64 64),(R Z2805 u114 114),Z3904⟩,⟨Z872,(R u6 Z1912 6),(R (R Z3099 u122 122) u123 123),Z4004⟩,⟨(R u70 Z1091 70),(R (R Z2220 u105 105) u123 123),Z3412,Z4155⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u71 Z1150 71),(R u48 (R u46 Z2332 46) 48),Z3505⟩,⟨(R u1 Z383 1),Z1468,(R u100 Z2683 100),Z3801⟩,⟨(R u70 Z673 70),Z1746,Z2837,Z3936⟩,⟨Z951,(R u7 Z1976 7),Z3247,Z4030⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1196,Z2394,Z3602⟩,⟨Z481,Z1516,(R u113 Z2738 113),Z3858⟩,⟨(R u71 Z727 71),(R u100 Z1835 100),Z2869,Z3960⟩,⟨Z1002,(R Z2034 u36 36),Z3319,(R Z4072 u27 27)⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1371 u89 89) u123 123),(R Z2432 u112 112),Z3642⟩,⟨(R Z549 u44 44),Z1576,Z2777,Z3881⟩,⟨(R u1 Z804 1),(R Z1876 u5 5),Z2910,Z3980⟩,⟨(R Z1053 u69 69),(R (R (R u106 Z2169 106) u110 110) u122 122),Z3372,Z4128⟩⟩,⟨⟨(R u71 Z312 71),(R u90 Z1416 90),Z2594,Z3746⟩,⟨Z616,(R u1 Z1647 1),Z2809,(R Z3910 u27 27)⟩,⟨(R Z894 u114 114),(R u46 (R u6 Z1923 6) 46),Z3158,Z4008⟩,⟨(R u70 Z1099 70),(R u106 Z2252 106),Z3427,Z4159⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u71 Z1156 71),(R u46 (R Z2354 u42 42) 46),Z3517⟩,⟨(R (R Z417 u89 89) u105 105),(R (R Z1480 u89 89) u125 125),(R u100 Z2693 100),Z3808⟩,⟨(R u7 Z694 7),(R Z1768 u36 36),Z2841,Z3940⟩,⟨Z963,(R u71 Z1993 71),(R (R Z3260 u123 123) u125 125),Z4038⟩⟩,⟨⟨(R Z164 u36 36),(R u57 Z1234 57),Z2399,Z3615⟩,⟨Z503,(R Z1531 u96 96),(R u50 Z2754 50),Z3862⟩,⟨(R u32 Z745 32),(R u100 Z1846 100),(R (R Z2884 u52 52) u64 64),Z3968⟩,⟨Z1019,(R Z2061 u112 112),Z3327,(R Z4076 u27 27)⟩⟩,⟨⟨(R u7 Z285 7),Z1375,(R u48 (R u46 Z2450 46) 48),Z3663⟩,⟨(R Z553 u44 44),(R Z1584 u96 96),Z2787,Z3885⟩,⟨(R u113 (R u65 Z828 65) 113),Z1889,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3986 u27 27)⟩,⟨(R u6 Z1071 6),(R (R Z2191 u44 44) u59 59),Z3378,Z4134⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1429,(R (R Z2620 u49 49) u59 59),Z3761⟩,⟨Z625,(R Z1661 u49 49),Z2813,Z3920⟩,⟨Z911,(R u70 Z1941 70),(R (R Z3206 u122 122) u125 125),Z4012⟩,⟨Z1105,(R u106 (R u100 Z2264 100) 106),Z3436,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1120 7),(R Z2302 u61 61),Z3460⟩,⟨(R u71 (R u70 Z343 70) 71),Z1440,Z2639,Z3778⟩,⟨(R u46 (R u6 Z642 6) 46),(R u113 (R u65 Z1682 65) 113),Z2819,Z3929⟩,⟨Z931,Z1958,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4018⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u32 Z1174 32),(R u48 Z2386 48),Z3546⟩,⟨(R u106 Z454 106),Z1490,Z2710,Z3828⟩,⟨(R u7 Z706 7),(R u100 Z1780 100),Z2850,Z3945⟩,⟨(R Z977 u52 52),(R u71 Z2002 71),Z3301,Z4045⟩⟩,⟨⟨(R u6 Z257 6),(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2422,Z3620⟩,⟨Z519,(R u32 Z1543 32),(R u50 Z2760 50),Z3873⟩,⟨(R (R Z789 u96 96) u112 112),(R u100 Z1851 100),Z2899,Z3973⟩,⟨Z1034,(R u57 Z2081 57),Z3337,Z4086⟩⟩,⟨⟨(R u71 Z301 71),(R u90 Z1403 90),(R u121 (R u113 Z2531 113) 121),Z3696⟩,⟨Z580,(R (R u32 Z1609 32) u64 64),(R Z2801 u114 114),Z3901⟩,⟨(R u50 Z849 50),(R Z1903 u69 69),Z3095,Z3997⟩,⟨Z1079,Z2214,Z3386,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1130 7),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3495⟩,⟨(R u1 Z370 1),(R Z1454 u61 61),Z2680,Z3786⟩,⟨(R u70 Z664 70),(R u106 (R u100 Z1721 100) 106),Z2824,Z3933⟩,⟨Z942,(R u7 Z1971 7),(R (R Z3236 u59 59) u64 64),Z4027⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1186,(R u48 Z2390 48),Z3560⟩,⟨(R u106 (R u90 Z466 90) 106),(R u90 Z1512 90),(R (R Z2726 u49 49) u61 61),Z3833⟩,⟨(R u71 Z721 71),(R u100 Z1828 100),Z2859,Z3951⟩,⟨Z997,Z2011,(R (R Z3316 u96 96) u112 112),(R Z4067 u27 27)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1353,(R Z2429 u112 112),Z3635⟩,⟨Z532,Z1572,Z2768,Z3877⟩,⟨(R u1 Z795 1),Z1869,Z2907,Z3977⟩,⟨Z1045,(R (R (R u106 (R Z2166 u105 105) 106) u110 110) u122 122),Z3353,Z4123⟩⟩,⟨⟨(R u71 Z309 71),Z1410,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3722⟩,⟨(R Z601 u5 5),(R (R u32 Z1613 32) u64 64),Z2806,Z3905⟩,⟨(R u90 Z873 90),(R u6 Z1915 6),(R (R Z3100 u122 122) u123 123),Z4005⟩,⟨(R u70 Z1093 70),(R Z2221 u123 123),Z3413,Z4156⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1152 71),(R u48 (R u46 Z2333 46) 48),Z3509⟩,⟨(R u65 Z396 65),(R (R Z1476 u89 89) u125 125),(R u100 Z2690 100),Z3803⟩,⟨(R u70 Z676 70),Z1757,Z2838,Z3937⟩,⟨Z952,(R u7 Z1977 7),Z3257,Z4031⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1202,Z2395,Z3603⟩,⟨Z487,Z1517,(R u113 Z2745 113),Z3859⟩,⟨(R u71 Z729 71),(R u100 Z1836 100),(R (R Z2880 u52 52) u64 64),Z3961⟩,⟨Z1003,(R u100 Z2038 100),Z3320,(R Z4073 u27 27)⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1372 u89 89) u123 123),(R Z2433 u112 112),Z3645⟩,⟨(R Z550 u44 44),Z1578,Z2781,Z3882⟩,⟨(R u1 Z806 1),Z1880,(R u57 Z2928 57),Z3981⟩,⟨Z1057,Z2170,Z3373,Z4129⟩⟩,⟨⟨(R u71 Z313 71),(R u90 Z1417 90),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3756⟩,⟨Z618,(R u1 Z1649 1),Z2810,Z3911⟩,⟨Z898,(R u46 (R u6 Z1925 6) 46),(R u46 Z3178 46),Z4009⟩,⟨(R u70 Z1100 70),(R u106 Z2253 106),Z3432,Z4160⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1158,Z2382,Z3519⟩,⟨Z421,Z1481,(R Z2695 u114 114),Z3817⟩,⟨(R u7 Z695 7),(R Z1769 u36 36),Z2843,Z3941⟩,⟨(R Z973 u52 52),(R u71 Z1994 71),(R (R Z3263 u123 123) u125 125),Z4039⟩⟩,⟨⟨(R u100 Z187 100),(R u57 Z1235 57),Z2401,Z3616⟩,⟨Z506,Z1534,Z2755,Z3863⟩,⟨(R u48 Z746 48),(R u100 Z1847 100),(R (R Z2885 u52 52) u64 64),Z3969⟩,⟨Z1022,Z2075,Z3328,Z4080⟩⟩,⟨⟨(R u7 Z286 7),(R u32 Z1392 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3668⟩,⟨Z574,(R Z1585 u96 96),Z2788,Z3886⟩,⟨(R u65 Z830 65),Z1892,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3987⟩,⟨(R u6 Z1073 6),(R (R Z2193 u44 44) u59 59),Z3380,Z4135⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1430,(R u113 Z2621 113),Z3762⟩,⟨(R Z627 u69 69),(R u65 Z1670 65),Z2814,Z3921⟩,⟨(R Z919 u27 27),(R u70 Z1944 70),(R (R (R Z3207 u110 110) u122 122) u125 125),Z4013⟩,⟨Z1110,(R u106 Z2265 106),Z3437,Z4164⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
