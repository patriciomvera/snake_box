import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s2174530 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13422878792) (lf 155653) (lf 155653)) (lf 88859811120685952419553286) (lf 140749837828256) (lf 1071984270166999206)) (node (node (lf 1433735) (lf 102266661453876) (lf 1433735) (lf 1433735)) (lf 4094009381) (lf 8560262142083443769480) (lf 140203773452495)) (node (lf 6715326495144419672198) (lf 29140480991253) (lf 6107586627) (lf 3260675)) (node (lf 10671579287) (lf 16711622825) (lf 69825498701915) (lf 3293515))) (node (node (node (lf 73733) (lf 10201735192) (lf 73733) (lf 73733)) (lf 1384489) (lf 46734412128323) (lf 495455339820105802)) (node (node (lf 1543675923) (lf 136351656640566) (lf 1543675923) (lf 1543675923)) (lf 7449468971) (lf 5167996997) (lf 7248412720)) (node (lf 119307817394325) (lf 99517749035156) (lf 14966907031) (lf 3293455)) (node (lf 15100813469) (lf 105015911211163) (lf 14967070879) (lf 57349))) (node (node (node (lf 1630343) (lf 15435874321) (lf 1630343) (lf 1630343)) (lf 128105521160357) (lf 12027736546106338197510) (lf 1941613)) (node (node (lf 46731190509587) (lf 139651399532616) (lf 46731190509587) (lf 46731190509587)) (lf 1450033) (lf 6376005711) (lf 2097388)) (node (lf 102815008776339) (lf 855785096552530086) (lf 136903762026697) (lf 3227941)) (node (lf 12013854883) (lf 69823216705567) (lf 843875) (lf 12482723845))) (node (node (node (lf 1417361) (lf 126454038577176) (lf 1417361) (lf 1417361)) (lf 129204361732267) (lf 40136872591368) (lf 7449927727)) (node (node (lf 7822122132367603810436) (lf 128658296356966) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691405331) (lf 8781650092566125297862) (lf 140203706269886)) (node (lf 10805813397) (lf 101717107974313) (lf 14967070875) (lf 3309885)) (node (lf 99517413499043) (lf 140200551866551) (lf 7315431461) (lf 17046683653)))) (node (node (node (node (lf 9518817198302440767492) (lf 14630838362) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774371) (lf 5570601027) (lf 136904835915977)) (node (node (lf 1695919) (lf 123157382692916) (lf 1695919) (lf 1695919)) (lf 15906218155) (lf 58829979639883) (lf 1076488969238724782)) (node (lf 18143619768329) (lf 270246767524986916) (lf 46734814781461) (lf 3211529)) (node (lf 14966579351) (lf 1531963) (lf 69825364451407) (lf 3277139))) (node (node (node (lf 1122437) (lf 12080783412) (lf 1122437) (lf 1122437)) (lf 2066251531580122365960) (lf 5167980613) (lf 131407546245323)) (node (node (lf 5570224147) (lf 119859250413626) (lf 5570224147) (lf 5570224147)) (lf 4058562945784431853606) (lf 14027432139) (lf 6577340466)) (node (lf 7969822190145161576596) (lf 34638307680295) (lf 122060287819926) (lf 3162391)) (node (lf 2617548835) (lf 104466155389082) (lf 9371954918371161129118) (lf 139269))) (node (node (node (lf 79791760533807327459983364) (lf 16643981329) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118009301034123428) (lf 127007486189767) (lf 893005)) (node (node (lf 46732801155093) (lf 128657088397396) (lf 46732801155093) (lf 46732801155093)) (lf 97318524526761) (lf 6375989319) (lf 8523726910)) (node (lf 981871590655615122) (lf 855784546461073558) (lf 123709622395033) (lf 3309863)) (node (lf 1351717) (lf 11732696719070832476190) (lf 7181492323) (lf 14227767301))) (node (node (node (lf 1679493) (lf 98967321215016) (lf 1679493) (lf 1679493)) (lf 129205167055019) (lf 128107132035271) (lf 61030076833871)) (node (node (lf 30238247673875) (lf 139653681234026) (lf 30238247673875) (lf 30238247673875)) (lf 12282405043) (lf 5436465225) (lf 141304358969569)) (node (lf 2214846487) (lf 12416639129) (lf 1794261) (lf 3178821)) (node (lf 1368103) (lf 140200551833759) (lf 7248314404) (lf 1187975)))) (node (node (node (node (lf 1204359) (lf 15436144742) (lf 1204359) (lf 1204359)) (lf 100617059360931) (lf 13624713411) (lf 136355080093896)) (node (node (lf 270353) (lf 139650057355316) (lf 270353) (lf 270353)) (lf 1062946280693907620) (lf 129207314784459) (lf 7449976881)) (node (lf 252219172996694024) (lf 270246767524872212) (lf 5704810516) (lf 3244301)) (node (lf 53328528793629) (lf 34638576115739) (lf 15101321435) (lf 3318163))) (node (node (node (lf 1105927) (lf 13422362641) (lf 1105927) (lf 1105927)) (lf 252227970163572744) (lf 112713432342723) (lf 131407411962027)) (node (node (lf 10403094675) (lf 136351925076026) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 14027432133) (lf 141303956185305)) (node (lf 1269787) (lf 252231819058266134) (lf 16711885013) (lf 3162395)) (node (lf 3422871587) (lf 33539064504349) (lf 6510329888) (lf 10200743941))) (node (node (node (lf 7379382255801213173892) (lf 92369177608216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118009301034107016) (lf 15503777987) (lf 130307833036972)) (node (node (lf 117108257235091) (lf 126458467762266) (lf 117108257235091) (lf 117108257235091)) (lf 797232803100295312) (lf 14966989007) (lf 141304358887647)) (node (lf 4093878299) (lf 66524279136309) (lf 1794139) (lf 3309867)) (node (lf 3557072931) (lf 17114325179) (lf 15772475619) (lf 15033171973))) (node (node (node (lf 918828892453732484) (lf 116559507521576) (lf 918828892453732484) (lf 918828892453732484)) (lf 1417261) (lf 128107668906181) (lf 69826438291535)) (node (lf 87421443301523) (lf 12550856883) (lf 6510223433) (lf 2105593)) (node (lf 4228112411) (lf 136901614297241) (lf 1843413) (lf 3162439)) (node (lf 30239724216359) (lf 17248542897) (lf 56631426072614) (lf 11275395112)))) (node (node (node (node (lf 1597587) (lf 16644104312) (lf 1597587) (lf 1597587)) (lf 6715398561535624495238) (lf 1017924579749298371) (lf 1925227)) (node (node (lf 1319057) (lf 119858981978166) (lf 1319057) (lf 1319057)) (lf 4228259887) (lf 129207314768067) (lf 7382859824)) (node (lf 101715094462613) (lf 828761849185206420) (lf 14295802005) (lf 3162383)) (node (lf 10625756950164884652048) (lf 270248416591036442) (lf 140202833862863) (lf 3342703))) (node (node (node (lf 581639) (lf 14630469649) (lf 581639) (lf 581639)) (lf 128104984289447) (lf 954875284611965060) (lf 1071986469458690218)) (node (node (lf 801725406134829203) (lf 123158724870216) (lf 801725406134829203) (lf 801725406134829203)) (lf 12819226791) (lf 1941709) (lf 140754200232120)) (node (lf 10404224882845128286226) (lf 101717107859607) (lf 15101272217) (lf 3211553)) (node (lf 11476967587) (lf 34638576148527) (lf 17248821471) (lf 12080021509))) (node (node (node (lf 368669) (lf 109961363914776) (lf 368669) (lf 368669)) (lf 58827831861283) (lf 44535120453701) (lf 7449960527)) (node (node (lf 117108525703317) (lf 126458870415456) (lf 117108525703317) (lf 117108525703317)) (lf 3557187619) (lf 16040714443) (lf 140754603065566)) (node (lf 270233571774644244) (lf 66524279119913) (lf 51683154018330) (lf 3309873)) (node (lf 3557138469) (lf 17114325167) (lf 15772442787) (lf 15704342533))) (node (node (node (lf 1302673) (lf 128654135607336) (lf 1302673) (lf 1302673)) (lf 7315234859) (lf 8560262142083443769540) (lf 131407411994831)) (node (lf 12282175639) (lf 12550824083) (lf 1008921229187940496) (lf 3187075)) (node (lf 10805829787) (lf 101716973658265) (lf 1745053) (lf 3162443)) (node (lf 56628540137507) (lf 140750240546992) (lf 131407277777063) (lf 12214919222))))) (node (node (node (node (node (lf 548871) (lf 14227767303) (lf 548871) (lf 548871)) (lf 88859811120685952352403462) (lf 1597507) (lf 1044962122311188646)) (node (node (lf 1695879) (lf 109963242962996) (lf 1695879) (lf 1695879)) (lf 7315365933) (lf 8560262142083443753096) (lf 140203773452463)) (node (lf 1253401) (lf 33538930286629) (lf 6107586579) (lf 3326211)) (node (lf 12819095707) (lf 16711622809) (lf 53332690034719) (lf 3342667))) (node (node (node (lf 172037) (lf 11274616849) (lf 172037) (lf 172037)) (lf 26940786663461) (lf 5167947843) (lf 495455339820105770)) (node (node (lf 1812111379) (lf 139650191573046) (lf 1812111379) (lf 1812111379)) (lf 4228243495) (lf 5436448837) (lf 811091)) (node (lf 119307280490633) (lf 101167217803412) (lf 14899937478) (lf 3326223)) (node (lf 15100813465) (lf 102816351084699) (lf 140202699612367) (lf 1105925))) (node (node (node (lf 1122313) (lf 15436226662) (lf 1122313) (lf 1122313)) (lf 128104447385737) (lf 13490512067) (lf 893035)) (node (node (lf 46732801122323) (lf 119860995244116) (lf 46732801122323) (lf 46732801122323)) (lf 3288719401) (lf 7449747535) (lf 2089087)) (node (lf 120409073901723) (lf 855785096552530070) (lf 119311307448473) (lf 3162407)) (node (lf 15235080355) (lf 69823216672815) (lf 876643) (lf 12483338298))) (node (node (node (lf 1679505) (lf 128653061865496) (lf 1679505) (lf 1679505)) (lf 102815948431523) (lf 43985364631560) (lf 8523735119)) (node (node (lf 7822230220957683957892) (lf 136354877866086) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959840803) (lf 1712209) (lf 17249067257)) (node (lf 1319069) (lf 101717107974297) (lf 14698504347) (lf 3211583)) (node (lf 99517413531813) (lf 140200551866543) (lf 7248560196) (lf 17046741118)))) (node (node (node (node (lf 1204357) (lf 15033171975) (lf 1204357) (lf 1204357)) (lf 100617059377319) (lf 6644342851) (lf 136904835915945)) (node (node (lf 927837191354318982) (lf 126455917625396) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879686309) (lf 58829979607107) (lf 1144045712696787118)) (node (lf 18143619751945) (lf 270246767524986900) (lf 5704925252) (lf 3227913)) (node (lf 14966841503) (lf 34638710399019) (lf 69825364451359) (lf 3162463))) (node (node (node (lf 1220741) (lf 12214255633) (lf 1220741) (lf 1220741)) (lf 252227970163589156) (lf 5704851525) (lf 131407546245291)) (node (node (lf 3422773267) (lf 123157785346106) (lf 3422773267) (lf 3422773267)) (lf 11879702699) (lf 13758980293) (lf 1859763)) (node (lf 7969822186296669536392) (lf 34638307581975) (lf 14899789974) (lf 3211543)) (node (lf 2885984291) (lf 102816283967642) (lf 1843297) (lf 1187845))) (node (node (node (lf 79791760605864921497911300) (lf 16644186232) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560081976655523119240) (lf 15503794375) (lf 892973)) (node (node (lf 46732801187861) (lf 136353669906516) (lf 46732801187861) (lf 46732801187861)) (lf 11879702701) (lf 7449731143) (lf 8523595838)) (node (lf 1286173) (lf 1515577) (lf 136904298930329) (lf 3162411)) (node (lf 29139809902627) (lf 12819325111) (lf 6913024067) (lf 14228168788))) (node (node (node (lf 1417373) (lf 100066832859176) (lf 1417373) (lf 1417373)) (lf 129205167022243) (lf 128107668906183) (lf 61030076833839)) (node (node (lf 30238650343447) (lf 139654620758136) (lf 30238650343447) (lf 30238650343447)) (lf 12550840499) (lf 6510223439) (lf 17249067257)) (node (lf 4228128799) (lf 16711622839) (lf 14698586269) (lf 3195205)) (node (lf 25841275035683) (lf 9371806279240076607646) (lf 1892455) (lf 10200743943)))) (node (node (node (node (lf 1335431) (lf 15704342535) (lf 1335431) (lf 1335431)) (lf 127005338427555) (lf 15235326147) (lf 136355080093864)) (node (node (lf 401425) (lf 102266795671606) (lf 401425) (lf 401425)) (lf 1433647) (lf 120410416439491) (lf 7449747505)) (node (lf 252219172996677640) (lf 101716973740197) (lf 14564368581) (lf 3260685)) (node (lf 53328528793625) (lf 34638576050203) (lf 15101321423) (lf 3342687))) (node (node (node (lf 73735) (lf 13422960712) (lf 73735) (lf 73735)) (lf 97318121824421) (lf 117111478853827) (lf 131407411765419)) (node (node (lf 12013707411) (lf 139650460008506) (lf 12013707411) (lf 12013707411)) (lf 11745452199) (lf 1712333) (lf 136904835801273)) (node (lf 50031738724379) (lf 279253966913847318) (lf 14564368537) (lf 3195163)) (node (lf 3422904355) (lf 1423171021246398492) (lf 53332622835744) (lf 10201636888))) (node (node (node (lf 7379454313395251101828) (lf 98966247473176) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1400875) (lf 15503843527) (lf 1957999)) (node (node (lf 99516339626131) (lf 128657491050586) (lf 99516339626131) (lf 99516339626131)) (lf 1466419) (lf 16040730831) (lf 141304358887615)) (node (lf 2214830101) (lf 66524279136297) (lf 52232909905995) (lf 3178801)) (node (lf 29140078370853) (lf 12819292335) (lf 15504007363) (lf 15033475168))) (node (node (node (lf 647175) (lf 119858042454056) (lf 647175) (lf 647175)) (lf 3288703019) (lf 128106595131529) (lf 69826438291503)) (node (lf 10268893331) (lf 12282388643) (lf 101553310987325458780586000) (lf 2105569)) (node (lf 6375596059) (lf 12416622761) (lf 1843405) (lf 3211591)) (node (lf 56628003282983) (lf 17248542881) (lf 60480052314150) (lf 12080021511)))) (node (node (node (node (lf 1597603) (lf 17046683655) (lf 1597603) (lf 1597603)) (lf 8486285992611741450374) (lf 1613893) (lf 61030211084363)) (node (node (lf 1450129) (lf 123157516910646) (lf 1450129) (lf 1450129)) (lf 7449485359) (lf 981897982156300482) (lf 60480387940400)) (node (lf 119307817394327) (lf 101167217918116) (lf 118761551593620) (lf 3211535)) (node (lf 10805829785) (lf 279255615845777434) (lf 140202833862815) (lf 3252619))) (node (node (node (lf 1122439) (lf 14630920282) (lf 1122439) (lf 1122439)) (lf 128105521160359) (lf 1630279) (lf 1071986469458493610)) (node (node (lf 1220629) (lf 126457259802696) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 1695823) (lf 136904768684216)) (node (lf 10404368998033204142098) (lf 105015642841239) (lf 16711885001) (lf 3277089)) (node (lf 12013838499) (lf 34638576148511) (lf 15101321377) (lf 12080685108))) (node (node (node (lf 630829) (lf 116558433779736) (lf 630829) (lf 630829)) (lf 10994520702001000833058) (lf 44535120437257) (lf 7449960495)) (node (node (lf 117110136316053) (lf 128657893703776) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 14966972615) (lf 140754603065534)) (node (lf 10805813403) (lf 66524279119897) (lf 50033282596890) (lf 3277107)) (node (lf 88253503491431971867082756) (lf 17114325151) (lf 1053968771877191842) (lf 15704563818))) (node (node (node (lf 1433745) (lf 136350717116456) (lf 1433745) (lf 1433745)) (lf 3288703013) (lf 7969930299079227113608) (lf 131407411994799)) (node (lf 10671546515) (lf 6863008549520194945170) (lf 6107603027) (lf 3195139)) (node (lf 10805829783) (lf 136901614280873) (lf 1008926177527169180) (lf 3195211)) (node (lf 56628540203047) (lf 140750240546976) (lf 128108608413863) (lf 12482723847))))) (node (node (node (node (node (lf 286739) (lf 14228185172) (lf 286739) (lf 286739)) (lf 96218610196643) (lf 4765294659) (lf 1071984270166769830)) (node (node (lf 1433759) (lf 116560312827956) (lf 1433759) (lf 1433759)) (lf 11879686315) (lf 1663051) (lf 1144045712696983758)) (node (lf 18143619768341) (lf 31339638464533) (lf 12470404363979179180050) (lf 3350935)) (node (lf 14966579355) (lf 136901614182553) (lf 69825498701903) (lf 3178833))) (node (node (node (lf 303109) (lf 11275477032) (lf 303109) (lf 303109)) (lf 26940786647049) (lf 5704818755) (lf 486447590205374506)) (node (node (lf 5570207763) (lf 109963645616186) (lf 5570207763) (lf 5570207763)) (lf 7449468967) (lf 7315529805) (lf 811059)) (node (lf 6789122479188201341064) (lf 1499191) (lf 14899937430) (lf 3227925)) (node (lf 8264866511433774596240) (lf 104466155454634) (lf 17114587343) (lf 1089543))) (node (node (node (lf 40134926082057) (lf 15704342545) (lf 40134926082057) (lf 40134926082057)) (lf 128105521225897) (lf 127007083520195) (lf 7315742797)) (node (node (lf 29139004497941) (lf 123159530176596) (lf 29139004497941) (lf 29139004497941)) (lf 3288703017) (lf 6375989323) (lf 69826438225983)) (node (lf 120409073868947) (lf 828762948696850582) (lf 136903762026649) (lf 3211559)) (node (lf 12013887651) (lf 69823216672799) (lf 811075) (lf 13422362629))) (node (node (node (lf 1286277) (lf 136349643374616) (lf 1286277) (lf 1286277)) (lf 129204227498147) (lf 43985364615176) (lf 8523735087)) (node (node (lf 7822230220957885309060) (lf 139653412798566) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959840787) (lf 53331750412365) (lf 17249067233)) (node (lf 1286293) (lf 136901614297269) (lf 122060489179290) (lf 3277119)) (node (lf 774711505958748292) (lf 140200551866527) (lf 7248560164) (lf 1187847)))) (node (node (node (node (lf 1335429) (lf 15033491552) (lf 1335429) (lf 1335429)) (lf 127005338443943) (lf 5570617411) (lf 128108608430249)) (node (node (lf 1187857) (lf 128654940913716) (lf 1187857) (lf 1187857)) (lf 15906250925) (lf 12175256455500821782594) (lf 1144045712428351662)) (node (lf 252219172996694036) (lf 252230719546621972) (lf 5704925204) (lf 3178765)) (node (lf 8191210140627843104918) (lf 34638710399003) (lf 12913153249393756454942) (lf 3211615))) (node (node (node (lf 1351813) (lf 12215001142) (lf 1351813) (lf 1351813)) (lf 252224121671548936) (lf 5704884293) (lf 130307900334251)) (node (node (lf 3025491222364862709779) (lf 126456320278586) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879702695) (lf 1679563) (lf 1851570)) (node (lf 7969822190145161576584) (lf 279253966913945638) (lf 15101272277) (lf 3227927)) (node (lf 3422855203) (lf 855786745484361882) (lf 53332689952801) (lf 1089553))) (node (node (node (lf 110512261243017) (lf 17046683665) (lf 110512261243017) (lf 110512261243017)) (lf 8560118005452542083208) (lf 13893165251) (lf 15906726093)) (node (node (lf 83418980732527781374738436) (lf 139652204838996) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702697) (lf 7449862223) (lf 69826371108926)) (node (lf 2214830107) (lf 31339772813353) (lf 136903761928345) (lf 3195179)) (node (lf 2751766563) (lf 12819325103) (lf 6913024035) (lf 14630469637))) (node (node (node (lf 1679517) (lf 102265856147496) (lf 1679517) (lf 1679517)) (lf 837765199746654370) (lf 128106595147913) (lf 69826438324303)) (node (lf 10256524826167014998022) (lf 12148170915) (lf 5436448841) (lf 17249067233)) (node (lf 6375612447) (lf 101717107875993) (lf 1794253) (lf 3227973)) (node (lf 30239321546787) (lf 17248542905) (lf 60480052543558) (lf 10201653272)))) (node (node (node (node (lf 1597575) (lf 15704580202) (lf 1597575) (lf 1597575)) (lf 127005875298467) (lf 13624729795) (lf 128108541313192)) (node (node (lf 663569) (lf 109963377180726) (lf 663569) (lf 663569)) (lf 3288719403) (lf 129206509461699) (lf 7315529777)) (node (lf 88520954929301) (lf 99517816152213) (lf 14564368533) (lf 3293453)) (node (lf 53328528777241) (lf 279256166205636650) (lf 17114603743) (lf 3211631))) (node (node (node (lf 188423) (lf 14227767313) (lf 188423) (lf 188423)) (lf 128104447402149) (lf 918844288368394372) (lf 129207851638955)) (node (node (lf 10403111059) (lf 116561655005256) (lf 10403111059) (lf 10403111059)) (lf 12819226795) (lf 1679557) (lf 140754200363224)) (node (lf 50031738740763) (lf 279253416822489110) (lf 15101272265) (lf 3277083)) (node (lf 3615787041520735256611) (lf 1423171020843745308) (lf 53332622835744) (lf 11274616837))) (node (node (node (lf 237573) (lf 100065759117336) (lf 237573) (lf 237573)) (lf 58827831877675) (lf 8486430125394151096454) (lf 7449960551)) (node (node (lf 117110136283283) (lf 136354072559706) (lf 117110136283283) (lf 117110136283283)) (lf 3691421747) (lf 13893198023) (lf 141304358756543)) (node (lf 4093911069) (lf 66524279136281) (lf 51683154083914) (lf 3211569)) (node (lf 3020234789) (lf 12819292319) (lf 15504007331) (lf 15435874309))) (node (node (node (lf 385055) (lf 123156577386536) (lf 385055) (lf 385055)) (lf 3020251173) (lf 128107132035209) (lf 110621361574202983892762670)) (node (lf 100615985504407) (lf 12282388627) (lf 123709085573321) (lf 17249018081)) (node (lf 6375596055) (lf 12416622745) (lf 1843357) (lf 3227975)) (node (lf 56628540153895) (lf 17248428193) (lf 128108608643271) (lf 12080701492)))) (node (node (node (node (lf 873787397950718084) (lf 17046757502) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322021408760414342) (lf 42336097181763) (lf 61030076801099)) (node (node (lf 1712273) (lf 126456051843126) (lf 1712273) (lf 1712273)) (lf 3154468903) (lf 1053955576194228418) (lf 60480387940400)) (node (lf 119309428007063) (lf 101167217918100) (lf 14967054535) (lf 3244303)) (node (lf 15100813471) (lf 105015911276715) (lf 14967070927) (lf 3187075))) (node (node (node (lf 1237127) (lf 15033171985) (lf 1237127) (lf 1237127)) (lf 97318121808009) (lf 56630151028807) (lf 1062978719843958954)) (node (node (lf 29138736029715) (lf 128656283091016) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 5436465227) (lf 1153058409375531192)) (node (lf 102814874558611) (lf 100617327796375) (lf 14564270233) (lf 3178789)) (node (lf 15235063971) (lf 69823216705591) (lf 9445746397715736690848) (lf 12214255621))) (node (node (node (lf 9887797121271134814212) (lf 119856968712216) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 10994736874783114616866) (lf 43985364631620) (lf 8523735143)) (node (node (lf 117110136348821) (lf 136354475212896) (lf 117110136348821) (lf 117110136348821)) (lf 3959873587) (lf 16040714439) (lf 140754602934462)) (node (lf 10537361557) (lf 66524279021593) (lf 423388398255423514) (lf 3178813)) (node (lf 95119098552483) (lf 105015911309487) (lf 7315677253) (lf 16643981317))) (node (node (node (lf 1695889) (lf 139649252048936) (lf 1695889) (lf 1695889)) (lf 4094042157) (lf 8560226109437932765320) (lf 140203773485263)) (node (lf 12282159251) (lf 1482805) (lf 5704933443) (lf 3219847)) (node (lf 12819112095) (lf 136901614280857) (lf 1826911) (lf 3244363)) (node (lf 88858040197222780681601030) (lf 140750240481440) (lf 131407143297191) (lf 12483354682))))) (node (node (node (node (node (lf 548899) (lf 14630469639) (lf 548899) (lf 548899)) (lf 100616656707747) (lf 5033730115) (lf 1071983720075411622)) (node (node (lf 1695903) (lf 119858847760436) (lf 1695903) (lf 1695903)) (lf 11611234469) (lf 58829979623499) (lf 1144045712696983726)) (node (lf 13745439023113) (lf 33538661720085) (lf 1744981) (lf 3178761)) (node (lf 12819095703) (lf 9150418326558640242840) (lf 69825498701855) (lf 3162451))) (node (node (node (lf 565253) (lf 12080021521) (lf 565253) (lf 565253)) (lf 31338833158153) (lf 46734412161093) (lf 495454789460115498)) (node (node (lf 1812127763) (lf 116560715481146) (lf 1812127763) (lf 1812127763)) (lf 7449600047) (lf 7315497029) (lf 679987)) (node (lf 7969714099905612644488) (lf 34638441930791) (lf 14497136790) (lf 3277077)) (node (lf 1335331) (lf 104466155454618) (lf 17114587295) (lf 1106053))) (node (node (node (lf 79790579942186610048679940) (lf 15704662122) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 6789194545579406164104) (lf 13893181639) (lf 7315742765)) (node (node (lf 46731190542357) (lf 126458065109076) (lf 46731190542357) (lf 46731190542357)) (lf 11215841098488869093392) (lf 7449731147) (lf 8523726942)) (node (lf 837756402579759250) (lf 855785096552431766) (lf 136904298930377) (lf 3227943)) (node (lf 15235113123) (lf 11732412989545260630046) (lf 811043) (lf 13422862408))) (node (node (node (lf 1417349) (lf 139648178307096) (lf 1417349) (lf 1417349)) (lf 129205167038635) (lf 128106595147973) (lf 69826438324327)) (node (node (lf 1237015) (lf 136355146301546) (lf 1237015) (lf 1237015)) (lf 92484965266054652776169490) (lf 53331750412361) (lf 2105599)) (node (lf 1302559) (lf 12416639145) (lf 1843419) (lf 3350935)) (node (lf 810742502000967812) (lf 140200551833775) (lf 6577225764) (lf 1105937)))) (node (node (node (node (lf 1597573) (lf 15435874311) (lf 1597573) (lf 1597573)) (lf 127005875314855) (lf 13356277955) (lf 136904835670185)) (node (node (lf 139273) (lf 136351522422836) (lf 139273) (lf 139273)) (lf 15906218149) (lf 12175328513094859710530) (lf 7449976913)) (node (lf 252215324504653832) (lf 270245118056103956) (lf 46734747664404) (lf 3195149)) (node (lf 1318945) (lf 34638576115755) (lf 12913288357382577569822) (lf 3277151))) (node (node (node (lf 1613957) (lf 12483436602) (lf 1613957) (lf 1613957)) (lf 252227970163589128) (lf 97926090784102505085681668) (lf 131407411962059)) (node (node (lf 10134659219) (lf 128655343566906) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 15906480331) (lf 2039929)) (node (lf 7969822190145161560200) (lf 279253966913945622) (lf 14564368585) (lf 3277079)) (node (lf 2886000675) (lf 33539064504365) (lf 6510329936) (lf 1187973))) (node (node (node (lf 6198790635083801870468) (lf 17046839422) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118009301034123400) (lf 127007486173379) (lf 15906726061)) (node (node (lf 99516071190675) (lf 123159932829786) (lf 99516071190675) (lf 99516071190675)) (lf 11879686313) (lf 14027448523) (lf 69826371108926)) (node (lf 1946378261) (lf 31339772813337) (lf 9150593986187708924056) (lf 3244331)) (node (lf 3020202019) (lf 12819325087) (lf 7181459523) (lf 14630821978))) (node (node (node (lf 1679533) (lf 109962437656616) (lf 1679533) (lf 1679533)) (lf 1053937981860438178) (lf 128107132035269) (lf 69826438324271)) (node (lf 10256632915856606773254) (lf 12148170899) (lf 6510223437) (lf 17249018081)) (node (lf 2080595991) (lf 136901614297257) (lf 1794205) (lf 3342661)) (node (lf 56627600613411) (lf 12819243169) (lf 60480052543526) (lf 11274616839)))) (node (node (node (node (lf 1335443) (lf 16643981319) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 15235375299) (lf 136355079848104)) (node (node (lf 1187977) (lf 116560447045686) (lf 1187977) (lf 1187977)) (lf 3288719399) (lf 129207314800843) (lf 7382859856)) (node (lf 84122774184073) (lf 101716973625493) (lf 119311307415701) (lf 3326221)) (node (lf 10625473221738958618640) (lf 279256166205636634) (lf 15101321375) (lf 3285391))) (node (node (node (lf 319495) (lf 14228267092) (lf 319495) (lf 319495)) (lf 101716705222823) (lf 954875284410613892) (lf 1071986469458690250)) (node (node (lf 12013723795) (lf 119860189937736) (lf 12013723795) (lf 12013723795)) (lf 16040452267) (lf 15906480325) (lf 140754200363192)) (node (lf 50031738707987) (lf 101717107957911) (lf 16711950553) (lf 3178785)) (node (lf 11208532131) (lf 1564735) (lf 6510215200) (lf 11275378728))) (node (node (node (lf 368645) (lf 102264782405656) (lf 368645) (lf 368645)) (lf 58827831894059) (lf 1646665) (lf 8523735147)) (node (node (lf 99516339658901) (lf 139652607492186) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 14966972619) (lf 140203773386943)) (node (lf 4093878293) (lf 31339638497305) (lf 51683154083866) (lf 3244337)) (node (lf 3557105701) (lf 17114325175) (lf 15772442819) (lf 15436128358))) (node (node (node (lf 9961593105864873607174) (lf 126455112319016) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4094009387) (lf 128107668906121) (lf 140203773485287)) (node (lf 10671562903) (lf 12550824099) (lf 1008921229322190992) (lf 3162371)) (node (lf 6375858207) (lf 16711622837) (lf 1745101) (lf 3342663)) (node (lf 56628003266595) (lf 104465954111648) (lf 131407277777095) (lf 12214255623)))) (node (node (node (node (lf 1089541) (lf 10200743953) (lf 1089541) (lf 1089541)) (lf 8486322024707295297670) (lf 4899512387) (lf 61030076801067)) (node (node (lf 1204243) (lf 128655075131446) (lf 1204243) (lf 1204243)) (lf 4228243499) (lf 1053962173398221003) (lf 7382630448)) (node (lf 88520954912905) (lf 828761849185206420) (lf 14967054487) (lf 3260687)) (node (lf 10805813401) (lf 105015911276699) (lf 17114587355) (lf 3219847))) (node (node (node (lf 1368199) (lf 15033573472) (lf 1368199) (lf 1368199)) (lf 128104984289445) (lf 12027628456416746422278) (lf 1071985919098699946)) (node (node (lf 46730922074131) (lf 136352864600136) (lf 46730922074131) (lf 46730922074131)) (lf 8781505959783715651750) (lf 5436465223) (lf 2105581)) (node (lf 120409073885339) (lf 105015642742935) (lf 16711884953) (lf 3195173)) (node (lf 11476983971) (lf 69823216705583) (lf 1859683) (lf 12214902838))) (node (node (node (lf 1286289) (lf 123155503644696) (lf 1286289) (lf 1286289)) (lf 102816082665643) (lf 360328107062231048) (lf 7449927759)) (node (node (lf 6641530511650192507012) (lf 139653010145376) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3691405347) (lf 16040845519) (lf 1153061708313116862)) (node (lf 1286299) (lf 12416639157) (lf 14967070923) (lf 3277117)) (node (lf 99517145063587) (lf 105015911309471) (lf 6644342821) (lf 16644087928))) (node (node (node (lf 1302663) (lf 100067638165556) (lf 1302663) (lf 1302663)) (lf 7315267629) (lf 8560262138234951729288) (lf 140203773485231)) (node (lf 12282224791) (lf 31339638579237) (lf 5704933395) (lf 3227907)) (node (lf 14966595743) (lf 12416524441) (lf 53332690034767) (lf 3260747)) (node (lf 88859811084653856798556166) (lf 1153025970560958624) (lf 1071984270166999238) (lf 13422362631))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23b60a3800b00e1 0x149a477c20f0c05 0xdb409648f181f2 0x104c208863691e7) (w 0x23de38d807691eb 0x1dc37d879f0e35 0x7e40fd88f98012 0x23f621588b891f7)) (q (w 0x1b2247fc44b0a45 0x1aac4774901877a 0x240e17583a691df 0x2416327864d00e1) (w 0x17437b879d0e19 0x72484c009120f 0x18f2485c5d70bb2 0x22486c5d70932))) (q (q (w 0x1be4061890f8dee 0x244e32a85ee9223 0x17448ac6fd0e1d 0x22a48cc71b122f) (w 0x7248dc67f0cfa 0x1c248ec2f705f2 0x764483491f8ada 0x1bec00449078012)) (q (w 0x248e2e886ac9243 0xcb247ec8fd1189 0x169c370492583ea 0x2ec286492787ca) (w 0x24ae38c80769253 0x24b642f80c91111 0x24be1f283e30115 0x2362498c25f0751)))) (q (q (q (w 0x175400e49338caa 0x22a20bc417126b 0x190c3114937857a 0x9ac31f49398b86) (w 0x24de26e89369277 0x1de63bc879d0ed1 0x149214ac29504b5 0x1714004493d8a62)) (q (w 0x1aa249fc6fd0df6 0x17042f2494189f6 0x251621585e69287 0x251e16a834d0619) (w 0x149a4a4c6e70d81 0x13ec287494b8a5e 0x253e2e486a8929b 0x8c23bac79b0ee9))) (q (q (w 0x180a4a8c0250042 0xc343dc49538896 0x112c4a5495586ee 0x25661b586b892af) (w 0x256e01280230619 0xdac35b495d85ae 0x25863cd874692bf 0x258e17a82f30039)) (q (w 0x9c01285c10bcd 0x14aa4b3c7d512cb 0x197436449698b3e 0x25b6278846492d7) (w 0x1ae24b7c43b0a4d 0x844b649718de2 0xd841a24973804e 0x11843e2497585d2))))) (q (q (q (q (w 0x25e624c856492ef 0x14aa4bdc94b0f89 0x84116497d8b42 0x1654292497f804a) (w 0xd0a4c1c52d1303 0x1b2a4c2c2e906be 0xf4448149878b02 0x262e37586b69313)) (q (w 0x8c4c6c2d50619 0x14ec35a498f804a 0x264e1bb86b69323 0x25324cac57d0d95) (w 0xc324a6c0270046 0x14c435c499785ae 0x266e37a86b49333 0x267630583810d6d))) (q (q (w 0x267e2ce84970ac9 0x1ed24d0c2f10685 0xd7c1fd42298452 0x269617883a69347) (w 0x1c6c399c79f0e65 0x22a38dc0770276 0x133436449a78b4a 0x1e7439849a98d96)) (q (w 0x26564ca85248e63 0x26624d5c44b0a51 0x255435c49ad86ee 0x14924aac0250046) (w 0x15f436349af8b22 0x26ce1bb86b89363 0x16d4261c4c30d8d 0x10ec2f649b58b0a)))) (q (q (q (w 0x26e615c808a936f 0x1b224bac20f12e9 0x112c2ff49bb8ce6 0x117e22f87c4937b) (w 0x16943e2c6810db1 0x27061078600937f 0x17ba4d0c3cb1341 0x17c24e1c5c10cba)) (q (w 0x17042f649c58b82 0x1b324e4c65d138f 0x7a411649cb8b0a 0x273e33886c6939b) (w 0xe924e8c65d0d8d 0x5141d649d3856e 0x275e2be85b493ab 0x103c22a49d989e2))) (q (q (w 0x1ef416a895493b7 0x1bc44d987b912b2 0x9c011851092ab 0x277e29887c913bb) (w 0xd2c35c495592aa 0x25564aa86f113be 0x1f224efc6ab0c71 0x13c42da49e18a22)) (q (w 0x1dc382872293c7 0x14bc21d845e8e0b 0x14443e485250a56 0x8c010857d0b5a) (w 0xbac18d445f804e 0x10ec22589768e47 0xfda4bbc0270042 0xbac49149e5859a)))))) (q (q (q (q (q (w 0x1f043ea87d913cf 0x1b1c1de865d0cae 0x84089845f0d96 0x1f843e883550046) (w 0x1ee407386e70de6 0x8a24f4c9550fba 0xff41fd82c106e6 0x9401083b70656)) (q (w 0x1f2429689948453 0x1be43c5858d129a 0x117c3e881990e6e 0x8a436486cb099a) (w 0x44c0c780550f52 0x1f741aa80e701d6 0x27a4010802312aa 0x25dc4bd42298f72))) (q (q (w 0x8c4f087d512e6 0xf6c045432b804e 0x1b6436e82bd0d02 0x1f5419587d10b2a) (w 0x1e8c11487e112ca 0x8a607389e90f56 0x1cda195c4c10985 0x3bc0cc87290f3a)) (q (w 0x1b2c089817508be 0x8c01080010f42 0x1f841db80550f52 0x39c3dc898507ae) (w 0x259a000c2290f7a 0x41ae87b5041e 0x1ee4174835f068a 0x1f7411487bd01ce)))) (q (q (q (w 0xd6c4c7400192aa 0x25fa02ac9550fba 0xd9c1a487b503d2 0x1f0416989a10796) (w 0x94011895d061a 0x402a87bd06b6 0x607389550fba 0x1d9202ac1e90be5)) (q (w 0xf1c114c71f0f2e 0x17442ff43c780ee 0x130e1be86b688bf 0x1802394c37d0d71) (w 0xd123b2c5bf03d2 0x7a4303478b842a 0x1ea632986c68f43 0x1b224aac1a30259))) (q (q (w 0x113c30389738ca6 0x816102824c889f 0x263a4bbc2cf04a1 0x112c293497b86a2) (w 0x263e174834492ff 0x17fa4cac6a31289 0xdfc4aa49e18892 0x27a61eb86dc92ab)) (q (w 0x51a48fc56f123d 0x159429580b50ade 0x27b629888cc93d7 0x27be1ab80450225) (w 0x22e24f8c4b5086d 0x1c24f9c53b0a6e 0x27de25c89f58aea 0x1b6436e83db126d))))) (q (q (q (q (w 0x27ee256849a93f3 0x4024fec3670681 0xd2c20049ff816e 0x10da501c30d1403) (w 0x178a502c4110956 0x3241854a078856 0x282e29a88329413 0x20da487c6f9121d)) (q (w 0xedc1d24a0d8a5a 0x2846150825a941f 0x172509c0c90a19 0x7a42f74a158e1a) (w 0x28661b98828942f 0x23e250dc0e70a55 0xccc0d682e101d6 0x1f943d5808d065a))) (q (q (w 0x287e1eb86da943b 0xcba510c0c50615 0x1d541634a2385aa 0x1432512c297011a) (w 0x17421780c109fe 0x1bec387876b0012 0x128c22c8a250dfa 0x17b434b8699080a)) (q (w 0x1f943d5808d0bde 0x14c441b470f8442 0x289629d88330856 0x1a640d4827b0e1d) (w 0x190c32a85e30bde 0x2862387c8470b86 0x189250cc33105aa 0x2420386211422)))) (q (q (q (w 0x1cf437c86f70e96 0x6b416e82e103b6 0x28342158a0a8c4b 0x28362be85b09417) (w 0x1b82508c91900ed 0x1a4e329869313ae 0x1bf637e84251241 0x76c06281950219)) (q (w 0x1be4386873d00ba 0xa6c41081ff0e86 0x1a8434b853304f6 0x281c21484f1106e) (w 0x91c306834b1066 0x2340f481a90496 0x1f943d5809b012e 0x178442182210392))) (q (q (w 0x28661a58a189243 0xd5419882d50c49 0x1a84299827b1042 0x20cc50384f1106e) (w 0x248450c82510c1a 0x1f943d5809b012e 0x210c11081c90b86 0x1896505883f0bc2)) (q (w 0x15f4490c4f10b5d 0x183429588331433 0x25c12382510bf6 0x289e07381c90136) (w 0x1c3402e81950d25 0xedc03b87190df2 0x20844278a1d01d6 0x14cc32c86570cb6))))))) (q (q (q (q (q (q (w 0x107c27888370d2e 0x1eac0468a070852 0x9ec2f085c30fca 0x1834225847c8d27) (w 0x1bea50ec09d012e 0x243a28a298f3e 0x20840d481ff01d2 0x1a5c29986930cb6)) (q (w 0x107c27888370d42 0xd2c50e8833140e 0x282c41f8625144e 0x8842e187e50f56) (w 0x18962f0841b1086 0x20b41078367048d 0x211c04d80970c4a 0x189638788430392))) (q (q (w 0x1a4e2e186430bc5 0x942312c625108e 0x1894425860b0702 0x26c04b870f1086) (w 0x31c48446258392 0x1f943d5808d017e 0x1444285864509fa 0x382387c5c30bc6)) (q (w 0x1ebc18d832305de 0x10b42f14a0b80be 0x282a50ec5c30c8a 0x40c0eb88290392) (w 0x282c28a83229417 0x20940eb88290392 0x13fc4844a0b8c4a 0x2ec2884a2789fa)))) (q (q (q (w 0x20dc21583231457 0x208429e85331066 0x75c41481c91416 0x17c2505c625104a) (w 0x11444218a2d83ea 0x7441684190876 0x1aac17682ef05d2 0xc84517c7e90f5e)) (q (w 0x15a424f4a31904a 0x144c03e8063145e 0x145419088470b86 0x14aa517c8251052) (w 0x105419082e913fe 0x15ec518855f093a 0x1e43f4806300be 0x211c0e485c300fa))) (q (q (w 0x20940eb88290b56 0x7240eb8a2f0c4a 0x1c3a518c625104a 0x211c29a88330856) (w 0x106c3874a339042 0x2084519883f1462 0x7540e68a2f106e 0x189441281c903ae)) (q (w 0x28342b24a31908e 0x65428684fb1076 0x1bdc37c870d00ba 0x23438784250012) (w 0x1bde50e87e50f56 0x14d44198643140d 0x2c424e86f7107e 0x2ec0708019013e))))) (q (q (q (q (w 0x18c02f87af1462 0x208442385c300fa 0x7540e68a2f106e 0x724312882503ae) (w 0x75c4148a0b06ea 0x17ba312c625104a 0xedc1fe46f78cce 0x282e27886a08e1f)) (q (w 0xcba517c4f10d2d 0x10ac4b64a3185ba 0x28ce2ed86ac92db 0x211c51ac5c30bc9) (w 0x12742b24a378c4a 0x28dc32188469473 0x28ee32b86c6946f 0x181a51ec2150c05))) (q (q (w 0x5d42da4a3f842a 0x290e1bd86b69483 0x29162be86530db1 0x142a523c3b70d95) (w 0x75c1864a498856 0x1ebc2e989349497 0x642ed49358fd2 0xb543544a4d802e)) (q (w 0x18fc1ce826c949f 0x1aac03d80610db6 0x17040fc85ee94a3 0x295607c812c94a7) (w 0x280604d80991401 0x26c04c870f0d95 0x16e4427857d14af 0x29660eb85e88b73)))) (q (q (q (w 0x17ba52dc9d11085 0x297e2e08a5d83ea 0x1aea530c0c90619 0x14ec2404a638a76) (w 0x27404b844b0c12 0xfdc11d821894cb 0x174449d86070bfe 0xedc1de8847105e)) (q (w 0x1b1c36586530cae 0x210c49088330896 0x26403d87e913a2 0x178a49dc3250136) (w 0x15f449d4a678c82 0x26dc23d493b909e 0x213c2be8a5a94d3 0x9b43d4863e94d7))) (q (q (w 0x174435682f105e6 0x15f403d806114d6 0x1ea431b4a6b909e 0x28ec535884694db) (w 0x157c49d882d0afa 0x20fc031805f0af6 0xe9a2dcc84f0b72 0x14fc394493b948e)) (q (w 0x16542cf857a94d7 0x16e6031805f0b72 0x146a537c1d71285 0x140c3544a718836) (w 0x194c36d4a7385b6 0xcb42f783b714eb 0x29c605d8a7094ef 0x1044491801b14a1)))))) (q (q (q (q (q (w 0x146c32886d7086a 0xc3405d86c107fa 0x26403180610f5e 0x20a40eb82d50136) (w 0x29941b589b3105a 0x1b8c29886b90696 0x299632086c094a3 0xc2253cc6e31365)) (q (w 0xb5453b4a7b85aa 0x1b8c1b5882d03ea 0x29f641485c10696 0x210c37186b914f2) (w 0x146a528c53114a2 0x40400c80af086a 0x1e43f480630f5e 0x146c00c80de94ff))) (q (q (w 0x29fc29389db08aa 0x183c1bd836f0c16 0x1ad45288825070a 0x1ebc37185310d72) (w 0x294603e87e900be 0x29fe225837f0c25 0x18f41db86bf07f9 0x1ab416981c5065e)) (q (w 0x126c34988470bb2 0x3cc20d8433003a 0x29fc4a5847b01ce 0x25c03e87e90f5e) (w 0x20b404e809b0132 0x29441a589211066 0x20fc2dc80630b3e 0x24aa0e2c57d0b2a)))) (q (q (q (w 0x1c342f786f903f6 0x1a3c491805d1086 0x1a4c2f188470c96 0x27fc20d86ad0b7e) (w 0x1e43f4894b08f6 0x1eac04e8097011a 0x246237cc82d0fca 0xb54501807703b2)) (q (w 0xdcc2f8882903f6 0x26404686130b82 0x210c3f287ab0136 0x119c225851b0176) (w 0x6540c986f90876 0x16c437384eb09de 0x20b40e288210b5e 0x16e452889211066))) (q (q (w 0x14bc2be8595107e 0x16e42be89211066 0x16ba046c595107e 0x17042f685e30d1e) (w 0x106c21d844b1086 0x25c29784830902 0x20fc2dc857d013a 0x17242f641c58b2a)) (q (w 0x112c30946f98caa 0x1ab449a86128e1b 0x1c344a580fd066e 0x20cc0e2808d06ce) (w 0x165441f8a511242 0x1002046c5b90afa 0x26c04c808d0dce 0x15a42b885a8811b))))) (q (q (q (q (w 0x7162dc807d00f2 0x25c07c83710259 0xedc1ff45b98132 0x23604681c48f57) (w 0x208429980db025d 0xd2c1a883551052 0xfda0e2c099012e 0x2bc08047e5876e)) (q (w 0x46603c87e90232 0x20ba48cc5c11459 0x75c412492b9462 0x18c6318826e9407) (w 0x1ebc49a890b0d11 0x28b603e807b0fd2 0x126448683a30ac9 0x2946073832e8747))) (q (q (w 0x10ac20c84451065 0xea42b186930836 0xe8c423868904de 0x1ec0308569106e) (w 0x2474355808d00fa 0x29fe17b87e90f5e 0x106412584330c21 0x17b40fa843b104a)) (q (w 0x1ebc0f385c10bde 0x210c04d809700c2 0x9bc3198677043e 0x29fc2bd81490752) (w 0x18c030805f0d7e 0x1b84329807b00f2 0x1ebc48e86ab011a 0x20b417c82f70fd2)))) (q (q (q (w 0x92e37682eb05e2 0x28b60a28a2d0d59 0x52400b86310d59 0x92c1d283a7145a) (w 0x1e4030805f0dc2 0x2472125c08d00f6 0x1bac12546318746 0x640a28a388497)) (q (w 0x92e12586dc945b 0x1eaa51cc08d07a2 0x27a23d5c09b0132 0x7144168a7f8dce) (w 0xb741db832e838b 0x29fc373882d0dba 0x14c442581c501ce 0x28e60468a39105e))) (q (q (w 0x1b1a540c3bd0d95 0x27fc3564a838cce 0x14bc4908832950b 0x28e44278a878b02) (w 0x1e5c39d81969473 0x20fa544c0770e3e 0x24ac4164a87950e 0x4241db8a7f07a2)) (q (w 0x1b9c2db84630dba 0x14ac0e284f10876 0x20fc046852f1066 0x2a1e543884f1042) (w 0x28e454385311095 0x18c2bd8533107e 0x1da51cc83b00be 0xddc2004a878e3a)))))))) (q (q (q (q (q (q (q (w 0x28d2545c09b0132 0x13ec5244a8d8c86 0x14d441b8833151f 0x28e641d8a390a5a) (w 0x8b2548c2ef0d59 0x17043544a93808a 0x26c04c870e952b 0x20ec2c08a568e1f)) (q (w 0x2a5e3788571107e 0x18c33b86510d81 0xe0430a4a9980c2 0x20941bb8a7c9537) (w 0x1ad435c8a9b0c1e 0x213c36c8a991086 0x28e404686f1152e 0x2a5e528852494fb))) (q (q (w 0x20ca54cc43b0a45 0x296c2c0892111fe 0x242c3564a5b8b02 0x2a7e37386d8953b) (w 0x1704550c5ed0ca6 0x296c42785230876 0x28e441d8571107e 0x280c1864aa3811a)) (q (w 0x6ec08c8829048e 0xb4c0e082f305da 0x2bc49a801d0d5a 0x114421a851b0176) (w 0x1494551884311fe 0x1fa403181c50a46 0x213c04d80970f5e 0x20fc53e884b14b6)))) (q (q (q (w 0x23441d8a390ae2 0x6ee37985bc8233 0x18c51c81190af6 0x23404e809900be) (w 0xcbc35285ec80bf 0x194c33b83b71086 0x127437386d90dba 0xd5400c80b50aca)) (q (w 0x208453f882d0202 0x1e43f4807d00c6 0x24aa031c0e70876 0x1b7450083b707a2) (w 0x3e441681198dce 0x148c29280e700c6 0xe9a031c08d00be 0x4044ff81c5816a))) (q (q (w 0x28061db86c89257 0x13c4501c42b08b9 0x112c52dc8331473 0x10ec4e4884314fb) (w 0x20fc2b488370a46 0x213c046805f0ace 0xdfc1fb406380c6 0x2a9621585109547)) (q (w 0x1a2a553c6770db1 0xcf419d86070dba 0x2aa603d807d0d5a 0xbcc4f584990039) (w 0x2aae29580fd05e2 0xcdc1fb4aad8d5a 0x3f449a86ad0676 0x2642a7844b0a56))))) (q (q (q (q (w 0x18c357808d0136 0x258a19bc05f0ace 0x280a49ac7af0fd2 0x20cc29584f10876) (w 0x23419b853d01f2 0x159c41f883700c6 0x29fc427433780be 0x210c21d85ed0cba)) (q (w 0x242c51b49638b7e 0x1fa44b1852b01fa 0x24d435649638f5e 0x1ebc3f48aac926b) (w 0xe2c1854aad80f2 0xd6c064862712d6 0x1b844148485109e 0xcec174882f13d6))) (q (q (w 0x195435682d305e2 0x2ab442386890b92 0x1f429580f91042 0x210c4b1807b00f2) (w 0x17c0318837066e 0x110c52d407d811a 0x258c03e89350876 0x20dc031808d066e)) (q (w 0x1f602f8567107e 0x194c32e8a9f109d 0x210c21d85c10bda 0x20dc21d8a7d011a) (w 0xcde02f8567107e 0xef43d586e7109d 0xbb44148351065e 0x1fa448e801d105e)))) (q (q (q (w 0x28da19dc2d30f5e 0x47419d89eb0932 0x2dc3f4807913fe 0xcee416852b01ce) (w 0xcba125c08d0495 0xbac41483510fca 0xb4c4ff811d0676 0x26c04c80790fd2)) (q (w 0x39c03e882d00c6 0x1ab4046805f0a56 0x1b9c36e411d866e 0xcee1db808d066f) (w 0x5140e3890b04dd 0xef441783a7074a 0x1fa41db833b109e 0x17c03d80610f5e))) (q (q (w 0x174442340618d56 0x1b2432e86571086 0x210c4db89ea838f 0x194c51b85d10c5e) (w 0x71c42786e10496 0x1842df808d00f2 0x17c03e882d023a 0x39c08c41c780c6)) (q (w 0x2a8208cc82d011a 0x23408c852b0876 0x4662e888430b7e 0x5142b286350755) (w 0x1fa4485811907d6 0x23403d80790f5e 0x17c03e811d0d56 0x15a40318a37038e)))))) (q (q (q (q (q (w 0x35418e406380be 0x1f629788fe80f7 0x1ae208cc6eb0db1 0x1bac36e411d8dd6) (w 0x3240eb8946838f 0xe0441088250497 0x2a2c35c88290706 0x15a441b882d0de2)) (q (w 0xcee02f80631096 0x256403186f11095 0xcee031884b0676 0x10ec2788a2508b9) (w 0x20cc02f8567107e 0x18c425833b0a76 0x289431285e68c4f 0xcba317c5bf0c4b))) (q (q (w 0xc8441482d5069e 0x20b403089450392 0x1fa448580fd015e 0x20842b488370f5e) (w 0xcec29d88330a7e 0x14ac35585bf01ce 0x17c031884b0c4e 0x212c19d862f011a)) (q (w 0x1724312406180c6 0x27fc3d78aab108e 0x234313852b00f2 0x14fc03086ad0fd2) (w 0x17c031884b0676 0x180c3588aa88c4b 0xcf455586251086 0x14ac03086ad13fe)))) (q (q (q (w 0x212c19d853f0c4e 0x1e43d787e900c6 0x1ab202fc05f011a 0x192c2f2406185e2) (w 0x1e61f0834880c7 0x127219dc2d70611 0x1e7438c46258822 0x17042e188e08c4f)) (q (w 0x18d60c3852a8c5f 0x1b723d5c5310d69 0x20be1f487e58b4e 0x211e045892f0fc9) (w 0x242e16b82d51125 0x24be015802f0a35 0x26e249ac3d90db5 0x17045034947807e))) (q (q (w 0xf5407a834292c7 0x26e62b989f4936f 0x27ae2bc857700e1 0x24f24fac5d51479) (w 0x1942512c1870316 0xd22036c06d00d6 0xef41cb4a37842a 0x2a744644a3d85ba)) (q (w 0x29f6107834094b7 0x17942f485c5085d 0x1d4c3ce87709517 0x1d4a54ec43f0ee3) (w 0x2a8616380770c4e 0x2aa603b86270e0d 0x17ba555c2ad07ed 0x17244644aad8b82))))) (q (q (q (q (w 0x1b84329891b0bde 0x2abe40288370b4a 0x296a558c4950831 0x3f410788c70cce) (w 0xd9c17883411342 0x233455688050f96 0x20dc105808b155e 0x231c4d080ff100a)) (q (w 0xbc41a081e9041e 0x183c35e4a5b86ce 0x2ace3078a62955f 0x69255ac2531271) (w 0x272255bc17902b6 0x15f42918ab98876 0x2af632e8abb8d8e 0x169442382b107f1))) (q (q (w 0x20dc37386db0dba 0x14f455e4abf900a 0x2b062218522957b 0x2af655f8abd1199) (w 0x14d4561c57d0a45 0xbe40e24ac58d8e 0xb3c48f88c2838b 0x5ec36383f70b02)) (q (w 0x20dc3e581c50202 0x1bcc4628a5b100a 0x24aa563c8cd0cba 0x2af4563492b82f6) (w 0x24ac1fd4abf957e 0x201455f8abd158f 0xbac1d24abd94b6 0x2b262218526957f)))) (q (q (q (w 0x2b2e1d38ab707ed 0x1b1a566c26b0749 0x26c42954acf8b02 0x233432e89c90876) (w 0x269c3704ad18dce 0x99c1d44927924e 0x2b4e2c08a82934f 0xfe255ecabd15a1)) (q (w 0x1b7426f8847059a 0x2adc1d34ad18db6 0xb04532869895ab 0x2b44466865d07f2) (w 0x2af64028837157a 0x198403b82290791 0x134404542298cbe 0x834293852301ee))) (q (q (w 0x14f4026824f0902 0x298a56bc60d0896 0x24ac1fb4a638c1a 0x2af44638ad714b6) (w 0x26c2495c837100a 0x1aac2ff852b0ca6 0x24ac41b86f31596 0x20dc37388cd15ae)) (q (w 0x231c306844b100a 0x1344291492b957a 0x13407b84810116 0x2b2e40288370a7a) (w 0xb4c30181e90661 0x4040c083a70d56 0x2b2c42d8355038a 0x20140738a631196))))))) (q (q (q (q (q (q (w 0x18342258a5b112e 0x24ac1668abd118e 0x249e368892694c7 0x28ec329845f1191) (w 0x249c4668ad79362 0xb34531852b0afa 0x112c30688371256 0x24ae4028abd118e)) (q (w 0xfe41668acb158d 0x231c3068a5b0896 0x298e4958805157a 0x298c295857d15ad) (w 0x20dc4958ad1119a 0x2af4463844b0c1a 0x26c4466492b900a 0xcc4073852b124e))) (q (q (w 0x1b82493c805106e 0x10ec2ff4a638cee 0x2b1e13783a4957b 0x2b2e0e081bf0749) (w 0x79a568c18f07ed 0x57407141e78372 0x190c4644ad78162 0x1dae3cf876a95b3)) (q (w 0x101416384eb1539 0x178c34c869703b2 0xe9a54ec5c11286 0x71408081810c62) (w 0x190c46489b10a56 0x2b3c4618a9d0c82 0x272432e81fb0876 0x231437388cd1386)))) (q (q (q (w 0x20d440187cb0de6 0xdfc22b8221100a 0x296c44b8373110a 0x18c630688c71256) (w 0x2b6e14c82970659 0x232456ec44b08bd 0x194c32e8657118e 0xe94486891c95bf)) (q (w 0x2b84133891e95c3 0x1f2c32086431192 0x2b3c4618805106e 0x2a7654e89c895c3) (w 0x180c30286ab13a5 0x2a74463844b041a 0x88441a88030526 0x2a724e9cadf08ae))) (q (q (w 0x159254ec9c303f6 0x180c08084170302 0x249c29581e9038a 0x26c454e88c70896) (w 0x2b3c4618ae113a6 0x233456f86f3118a 0x20d440187cb0dce 0xdfc22b8221100a)) (q (w 0x225c1b9888505aa 0x18c4495834b14b6 0x105e3cd876c838b 0x10fa318c9df0749) (w 0x17042f686a9081a 0x17448a87548edb 0x9fc1634915858e 0x10fc27586970d3e))))) (q (q (q (q (w 0x1e6c3cf87570ee6 0x140400486ff0df6 0x7e44a78a730bda 0x1a0c46385c914ee) (w 0x211c46188c90526 0x16942cf88c51236 0x1b6c36e85950b4e 0x20d43e48803106e)) (q (w 0x1bee16a8a75100a 0x22423cad507f9 0x183456f491b9452 0x1bec466865d118e) (w 0xd2c1b98885038a 0x296c44b84571256 0x2b8454e49278442 0x233446288351006))) (q (q (w 0x14d455d49d38df6 0x71437d88cd13a6 0x24ac1a58373110a 0x88452d889708ae) (w 0x286c19849d3924e 0x1aac30181e91362 0x2b1a423c837108e 0x180c35585d10baa)) (q (w 0x277e16682cf046e 0x249c4ef8ac5108d 0x274c463860d0896 0xdfc0e286fb119a) (w 0x225c16a822108ae 0xd2c1b9888514b6 0x14fc35c41c59256 0x1ae2423c3810df7)))) (q (q (q (w 0x50400e49278a6e 0x274e1d3826b1257 0x1c524efc6a30bc5 0xe9a38ac05d0f22) (w 0x24744e9492b9256 0x114c22886310116 0x8e435086070c82 0x63c1fb82c1059a)) (q (w 0x201441b87cb0b6e 0x194c0e288b509e2 0x231c32b88c90ba2 0x2b8434b49d38cba) (w 0x231427889d31453 0x22d437388cd0de6 0x247449549d3838a 0x63c5658aab0116))) (q (q (w 0x16dc300845308a2 0x231c46485d10bfe 0x1f2c329865d0cae 0x13c45148805106e) (w 0x71445a86f3118a 0x247637388cd13a6 0x7fa495c6e71199 0x42c198830d03a2)) (q (w 0x181c21d84630212 0xd2c11088030476 0x118a4e9c8c705aa 0x7a421d83310212) (w 0x1d1c4e986010bfe 0x64c03b871d0f36 0x231c46485d10b6e 0x199432e86630cae)))))) (q (q (q (q (q (w 0xd2c41a88030ca6 0x13c451484f105aa 0xdcc44286f3118a 0xdfc42d8a5b112e) (w 0x24ac0e288b5123a 0x1d1e2e886068e3b 0xf1448ec5870d95 0xa9c152832c9257)) (q (w 0x28a62ca86dc93a7 0x299434b4a73918a 0x1c7453a8a7789e2 0x29cc0e288b5119a) (w 0x9ba539c8cd0e3a 0x63c2db4a758512 0x247c2bd4a9d87fe 0x18dc1fd8163095a))) (q (q (w 0xb0416786a10c82 0x231c46485d1153a 0x1f2c329865d0cae 0x16ac539871d106e) (w 0x2a760e288b509e2 0x2a7434f82c107f1 0x71445a871d09e2 0x189e3138076953b)) (q (w 0x26e2555c71d07f1 0x20dc3e58aab059e 0x16da54eca9d118a 0x63c4628aab89e2) (w 0x99c4dc4abb87fa 0x2aec0d089050c72 0x2aee41b87cb07fa 0x2aec12282370c01)))) (q (q (q (w 0x195c46388c90ba2 0x29cc38e86530cba 0x8de0e288b5153a 0x1b02122c2670749) (w 0x9ec1844abb920a 0x1d4c1638ac584fa 0x13a403b87190f3a 0xb5434c869715b6)) (q (w 0x28ec36481770c86 0x2aea274c8351006 0x13a446487198aea 0x1f2c11b8a77118a) (w 0x29cc38e8221106e 0x221452d88970696 0x71445a8a9d06e6 0x8de0c283a6838b))) (q (q (w 0x4ba0adc15b07f5 0x197450044e9809a 0x7141e888cd0e3b 0x161c5504a5b918e) (w 0x125c1d0863e94e7 0x1b2c2c088c3133e 0x195c4648653076e 0x20dc1e683cf0116)) (q (w 0x195c46485d1100a 0x296c0e283d1119a 0xf4446683b70d92 0x14e45424a77838a) (w 0x174440285230a56 0xedc36584530afa 0x20dc1e683cf0116 0xf4446683cb100a))))) (q (q (q (q (w 0x195c4648a5b038a 0x1b240e283d1119a 0x23341db8a77118a 0xcb20e2c1c507a2) (w 0x114c3034a5b83d2 0x2a16026812c94ef 0x281254ec2f114f9 0x12ac3124a05805e)) (q (w 0x2a860158ad68c4b 0x79255bc099156d 0xbc21c41e5805a 0x10d601784348873) (w 0x86a21bc02f086d 0xfc10f421b807e 0x87601f821c843f 0x862072c02b01c9))) (q (q (w 0xf40804219807e 0x24de02089368203 0xa520d2c0990349 0xec028427384e6) (w 0x13e01d804e80a3 0x38a04dc09b05a1 0xac07040e38056 0x37e01580de81c3)) (q (w 0x13e214ac09d09ed 0xec02942d1813a 0x1156020845480a7 0x27c227bc03d13fd) (w 0x1044ed44f9805e 0x16e629f85b893b7 0x1b024f8c3770e45 0xa1c0f349ff8de2)))) (q (q (q (w 0x12e010804a83cf 0x122023c021008d 0x25427940498042 0x10be013842e89e7) (w 0x10fa220c0390881 0xdc101443f8072 0x80601b82008407 0x7fa0fec03703f9)) (q (w 0xd407741ff806e 0x76e01281da81df 0x332163c093058d 0x2440cc40cd8046) (w 0x65e04881968333 0x26da076c03501d9 0xbcc51b49b786d2 0x27e602089f8946f))) (q (q (w 0x8a247dc03711f5 0x170c4a042298cba 0x1bfe37f8008958f 0x22380c7010011) (w 0x1c4c02e40098e06 0x1c46388805c8e07 0x1da02ec71700b9 0x1c8403b47138e3e)) (q (w 0xb9e3ad82e680ef 0x141238bc7870a09 0x1e743a145058f12 0x1c863ce874a8e3f) (w 0x1cfa38bc79d0e2d 0x1e7c3a6473f8f3e 0x1d2e3cf877a8e87 0x1c92385c79b0e15))))))))) (q (q (q (q (q (q (q (q (w 0x1e6c39647258f36 0x1d063cd87408e5b 0x1dfa37fc79b0dfd 0x1e5c380474d8f2e) (w 0x1c0e3cb87028e03 0x1e02389c7970e25 0x1e4403b475b8f22 0x263b3800880ef)) (q (w 0x7202ec76700b9 0x20c00e403d807a 0x1d9e3d1801c8107 0x72018c0310039) (w 0xfc00e403b8076 0x106020801c807f 0x7203fc07f0039 0x1f9c00e40818102))) (q (q (w 0x1dfe3f4801c8ef7 0x723c0c8090039 0x1fc400e47878ffa 0x1e46408801c8f13) (w 0x723cbc7ed0039 0x200400e479b8fea 0x1e7e40a801c8f3b 0x723d1c81d0039)) (q (w 0x203400e47e79032 0x1fb63fc801c8fd3 0x22a00ec8050039 0x4c04540118022) (w 0x5600a808a8027 0x12a045c7a70115 0xcc023404b8066 0x1260198048808f)))) (q (q (q (w 0x11a025c08f0095 0x23c0244047811e 0x14601480508093 0x14a027c029009d) (w 0xb40f340538052 0x1d9e00f876683cf 0xea018c7a50061 0x1eb43bd403b8052)) (q (w 0x1dfe3d7877e8ef7 0x2692045c7af0115 0x1f3c3c047a78796 0x1e1e3e187868f03) (w 0x1e423c4c7b70f11 0x1ecc3cb47918fae 0x1e6e3dd879a8f2f 0x1e7a3cec7c70f39))) (q (q (w 0x1f8c3d1479f8fb6 0x1f9e3ef87e68f47 0x1fb23f4c7d30fd1 0x1f2c00e47ed8f7e) (w 0x1fc60ea8942803b 0x1fd631b82890c7d 0x181a3fcc6090d75 0xc8a3fec041007e)) (q (w 0xd1a400c02d0056 0x201617d803d007e 0x1804303846b0c2d 0x203607e83429013) (w 0xbea408c1650a35 0x14a40ac00b001a 0xbb40f24053812e 0xc6a04bc31d0646))))) (q (q (q (q (w 0x206617686ad037a 0x17fa40ec93311b5 0x175c35649338ba6 0x2b5617686ac934b) (w 0xac18f4ad78bb2 0x17dc2934adf805a 0x16a404281890d1a 0x246445145f789be)) (q (w 0x16a248cc87d11ca 0x170c2f14ae1810a 0x1882572c79f15c7 0x28ec44f4ae78caa) (w 0x172437b4ae99502 0x215c54088548def 0x10401e852695d7 0x136c26b841895db))) (q (q (w 0x18fc3fa826c95df 0x2bce04484d715e3 0x22844588a8111d5 0x84e109860695eb) (w 0x8c257bc17f0349 0x214257cc35d008a 0x215257dc35506a6 0x2bee57d886b06ba)) (q (w 0xc72575caeb10cd 0x13ac5084afd81ba 0x6540c98aff89de 0x212443285b10b5e) (w 0x2c063ee88dd102e 0x2c0e26884db0901 0x2c162d285a70029 0x2c1e28d840f0a4d)))) (q (q (q (w 0xcb2584c2610c75 0xd444354b0b85ba 0xd6443f4b0d90d2 0x23e2586cb0d06a6) (w 0x171c2d780a3097a 0x14342ab85550b8a 0xf041df84bd8d52 0x1fbc3da88230d96)) (q (w 0x16c40c783fa961f 0x65c0a685569623 0x16c419587130e76 0x65a589c4fb0b5e) (w 0x2c4c42e4b158e6e 0x207e3f5881f10be 0x231a58bc0c91495 0x10b42854b198b82))) (q (q (w 0x2c764878a151637 0x171c06580c3075e 0x1aa4186833b0b8a 0x1d3439d4b1f85ae) (w 0x1cea3a6c197091e 0x1062590c1970e06 0x86a591c4ad096a 0x1cb45434b2585e6)) (q (w 0x2ca61c186b8964f 0x234a595c2d70d51 0x17042e188d10cee 0x123e3be848e965b) (w 0x2cbe0eb8359163d 0x201c41c887311aa 0x4c3c04b318f9a 0x2cce41d80150022)))))) (q (q (q (q (q (w 0x2cd61b8854d0d71 0x16d259bc5791575 0x1ad259cc0950122 0x2cf62a08b3b8c12) (w 0x1f8c4278b3711d1 0x2cfe2788462909f 0x218c41087b3166d 0x2d0e2a28b289683)) (q (w 0x22325a2c1371211 0x1c043934b47966e 0x170c3544727819a 0x212c59b88e69693) (w 0xefc5084b4b8fbe 0xec45a7c3c1169b 0x1b1c33686450c8e 0x191448b4b518d96))) (q (q (w 0x1a7a5a9c5e511ee 0x195c5674b558586 0x210c59b88e096af 0x20cc59b48438fae) (w 0xcba419c8bd0f8e 0x28ec4644b59877a 0x1bde0fa86f696b7 0x2d761d781d30611)) (q (w 0x16a25afc0f90685 0x255c4de84df0312 0x7bc47c4b6180fa 0x65c2db4b6383e6) (w 0x2d9e28086a896cb 0x3e429245cf8b9e 0x189a5b5c53316d3 0x6d4273819303d6)))) (q (q (q (w 0x16bc2d880cd085e 0x1bfc392841704b2 0x19142818711142a 0x173c2f286a90bce) (w 0x213c1d883af0b86 0x141c1ac830d0612 0x75c426881b0fc2 0xc32066c2d710fa)) (q (w 0x170c0f5c5e714e2 0x1c9616b84e783ae 0x213c29886b90696 0x224443e80cd11d6) (w 0x189c14b822c819b 0x230450a804515f2 0x191432383b110ce 0x179418485330a5e))) (q (q (w 0x206c3f0835903d6 0xb5c43e81d7109a 0xd2c0f54a718b86 0x23ac5b6c5310d72) (w 0x21f40eb85c314e2 0x15fc2c1884f05ae 0x33646b8891019a 0xc2430d838d0ab1)) (q (w 0xb5c2e181d70bca 0x107c282455986b2 0x1aa42f3830d014a 0x22dc2e181d70e26) (w 0x19b42ac88071072 0x1b2c36383c1077e 0x14161ac82d70a0e 0x1c922acc1d703d5))))) (q (q (q (q (w 0x1416282852f06b2 0x10241d887171429 0xc3405286450c8e 0x1aa42f285e70612) (w 0x1f3441c85c303ae 0x141c1ac85050b02 0x195c34b40a585ae 0x75c5b6450589e2)) (q (w 0x28ec2c088d50b86 0xcea052c2d7014a 0x170c1ac85e516a2 0x294066461b83ae) (w 0x2a1c1e086ca814b 0x1604567866f0cda 0x1c96540886a8e2f 0x1bfc0e882590369))) (q (q (w 0xb5c35485cf0a06 0x2584100884f8b86 0xc9456787170cde 0x1ed44118ad30e4a) (w 0x29443985810fde 0x2cdc43c40a5819a 0x80605288250f6e 0x17040eb82d716d9)) (q (w 0xce410c47179696 0x17dc2d486070112 0x103c58385230312 0x146c2bb84350036) (w 0x7ac18685bf0176 0x110219cc34b0a62 0xce435c4725880a 0xb5c29887ab1676)))) (q (q (q (w 0x1c5c5a5884303ae 0x20ec59b88d28673 0x17a238bc5810f9e 0x2ec28d841b14ca) (w 0x1cb4077483b861a 0x63c4da8111150e 0x8b4160803707fa 0x2d040228af9017a)) (q (w 0x14cc2978b391066 0x75c1ac830d1076 0x7ac35185569077 0x23dc25389169087) (w 0xefc41d49b58bce 0x1b2c54083b70782 0x80419c871705ae 0x1bfa052c0cd014a))) (q (q (w 0x173c35482018a06 0x1c5e3208a0a8673 0x20a44438b57168d 0x29606680a50f76) (w 0x14c416b84e710e9 0x2cdc46d40cd8696 0x1f4c29886b9019a 0xa5c31340cd907e)) (q (w 0x1c4450a8af9109e 0x14bc322885f1172 0x17942c4858b0a66 0x236c2e1861b03d6) (w 0xcec1d883af166e 0xb5c06688dd06b2 0x21d4467888903ae 0x1f4441e87d3107e))))))) (q (q (q (q (q (q (w 0x29605288df1016 0x21cc2c084fb161d 0x2ca2066c2d710e2 0x186e42e84e78a7e) (w 0x191627e84ff121d 0xdac36583b71621 0x2baa41dca81112e 0x1ae450989590706)) (q (w 0x14fc509881e909f 0x13ec509481f909e 0x20ec27d881e909f 0x1b2c1df83c10712) (w 0x16a4042821a903f 0x149c2928451089a 0x29c64278b129077 0x207c46588171092))) (q (q (w 0x207e36583bf0782 0x2174569c357162d 0x22641b586b90a7e 0x2a0440f88c311aa) (w 0xd5c530481f85ae 0xb5c569861a95d7 0x1974480461b8b02 0x230c30d88d4960f)) (q (w 0x1bea30dc81f0b02 0x1a8c2f246fb86d6 0xe3436086410aae 0x1b2c1ac81d70676) (w 0x1d321c6c0cd1186 0x1cc30e84a10196 0x142c28685b10006 0x213c58986a90aaa)))) (q (q (q (w 0x2ce436382d709f6 0xe36583bf0782 0x1ce35185090bcd 0x75c598861d861a) (w 0x1d361ac86af05ae 0xe066838d0006 0xd641c6c2d716b9 0x16043a688c2903f)) (q (w 0x294066861b0006 0x33627388668007 0x186e46684fb1426 0x13ec30d8b2f11d5) (w 0x213443e88cd11ae 0x29400187e11036 0x186e32e88d88007 0xd5c35c853f10bd))) (q (q (w 0x139c42f474d8696 0x1d3416b830d0192 0x24023a6c87503ae 0x1d344624b0f8cae) (w 0x2c723a6c0a50006 0x17142e380cb0186 0x75c354881f061a 0x20f43e8880b05ae)) (q (w 0x2d32588c35909f6 0x1b1c09a84a1098e 0x142c2ab85550d96 0x2c4446e4b1d89f6) (w 0x231443a88cf0e9a 0x155a001c0a50006 0xe4425e474d8722 0x155c3658135077e))))) (q (q (q (q (w 0x209c44384fb0b02 0x221444487b90fe6 0xe05280031122 0x2322052c56f1575) (w 0xdac1fc4135946a 0xa86150871a8723 0x28ea25ec1d70675 0x75c09a471b8afa)) (q (w 0x247c36086410c9e 0x4d643887cb106e 0x2ca62e1866f16a5 0x170453786731369) (w 0x13bc34b49b583ae 0x15a409a4b2f8c92 0x2cc62288606826b 0x245a5a0c04508c9))) (q (q (w 0x4401f4b47965e 0x5fc1fe4b4d802a 0x4d609a800296a3 0xb5c1d880cb0615) (w 0x195c052887896a7 0x21aa5aec7b7104a 0x1b2448083b70722 0x1edc48f86c1051a)) (q (w 0x99431c4391904a 0x127457689050bb2 0x51c2b284d5082a 0x149429180f701e6) (w 0x2d741c84b6d8a7e 0x2dbe0648aa48723 0x3245b8c4e70f65 0x21429f81a496e7)))) (q (q (q (w 0xfec1fc828d0136 0x75c1c84b758ade 0xe0c1b5885496ef 0x1efc37d87b296f3) (w 0x2de41fc828d123e 0x1bee16b830d0192 0x24041db870f0d82 0x2cea387cb770d92)) (q (w 0x10ac2f44b778a76 0x2dee2e8863896f3 0x1b2c1db8a810df5 0x218a37dca570d82) (w 0x15b448f890516da 0x15bc53086530cae 0x139c53087b294af 0xb5c1c48a5716db))) (q (q (w 0x1bec2be86c100be 0x1bee1c8870f03ae 0x1f1a387c4e710c5 0x295e3df87b3166a) (w 0x18bc45e860912bd 0x170c52b8905113e 0x15bc2f485e50856 0x16e44104a578c82)) (q (w 0xa341fc45b9905a 0x75c52b4b35923e 0xd5c1a686c10b72 0x16ba1c8c3910df6) (w 0xa841ca45b98656 0x2c9c07646fb872e 0x212452bc32f13a6 0xb5c18580c3102e)))))) (q (q (q (q (q (w 0x13f4210850a964f 0x13fc061850c8843 0x2c7e30e8b1e96fb 0x2e0616b8b7f83ae) (w 0x28542108b7d0dfd 0xefc5c1c627150e 0x1b1c36485870b0a 0x10b42884b8596a6)) (q (w 0x28525c3c627142a 0x14342888645085a 0x2e2418386fa9713 0x7445a982d716fa) (w 0x7445ae8b848df7 0x1fbc3da882303b2 0x208c3da87ef163e 0x102c3544b1f85ae))) (q (q (w 0xa6c152822a8817 0x10ac4ca850a970b 0x13fc077810c932b 0x2e2e2e188e69713) (w 0x23e04780930461 0x2e0401980370459 0x2e3616b895b011e 0x2e3e0cb84ef0b6d)) (q (w 0x2e463138737142a 0x1b2c2c38585170a 0xe345a9895b0d92 0x2e4e16b830d0192) (w 0x2c7e58f81d71719 0x212c3ef8b350d81 0x2e36215850e966b 0x24145cac65711cd)))) (q (q (q (w 0x212c3ef856f0d82 0x2cd61db8b34972f 0x2e6610a84531699 0x25fa5cbcb970d91) (w 0x16745a6497f8a7a 0x2e665cc82150a56 0xe441ac8b35172d 0x2bfa59acb1f0696)) (q (w 0x7641c985ad02b2 0x1a5c36385090606 0x1aa434985e51272 0x190448288790b86) (w 0xb5c2b78b5d0d82 0x1edc3f787b51046 0xe4e1df83c1104a 0x144435183051289))) (q (q (w 0x14f4437842b0a16 0x21442be80f90a4a 0x3e44bf450986b6 0xe4c28486ca96bb) (w 0x2c7c59a887b161a 0xbd43d143918722 0xd645c0439385e6 0x1426426881b0fc2)) (q (w 0xb5c2738b1710cd 0x2c7e43e850911d6 0x23ac58f83570199 0xc1c8887d0a12) (w 0x6fc13640cd826a 0xd5c0648996826b 0x13fc48d439183ae 0x195c46d450989fa))))) (q (q (q (q (w 0x2c7e0ba832e932f 0x2943208a3511b5 0x20fc3e981d70d82 0x33600180cd10ea) (w 0x2943208a351119 0x2cd641487bb0d82 0x250c101c5c70405 0x9f4141822b0bca)) (q (w 0x55c5c4850c972f 0x1cb45cb83b502aa 0x1dc543875d0e92 0xed25c4c5850c4e) (w 0x171c49f4b97972e 0x179c17186fc927f 0x181a37ec93f0d52 0x9e41cc4b9b8896))) (q (q (w 0x4340ca8b870276 0x1a9c27f85e501de 0x1cb447b87330d46 0x112c2954279950e) (w 0x9e613c850c973b 0x209c3f987b90b0a 0x2e7e1df83bd0782 0x1314246874b11ed)) (q (w 0x28743108a3b084a 0x22342e186570d26 0x154436080a50c82 0x20a43dd88270fe6) (w 0x2854210891a9743 0x1432210c0c7017e 0x189c47b84210a12 0x2e8e0e681d50843)))) (q (q (q (w 0x2e861e083bf1741 0x3041978b97072d 0x1d2417280a10146 0x23dc03b875d0dfa) (w 0x21fa37ec0730c4e 0x149407380f91462 0x2e2413c4a318a7a 0x9e65c28587099a)) (q (w 0x7d40f48b9b1115 0x214c13c82dd065a 0x1bf44ca88831462 0x209c3f987b9170a) (w 0x15f436484cd0ca6 0x142a13cc6cb0b0e 0x28c4441842b0a12 0x209c3f987b911ee))) (q (q (w 0x161c2be86c9099a 0x29444646fd8d96 0x20a43dd86fd0cde 0x1994210466f8d92) (w 0x1fcc3dc866f10a6 0x161c36484cd104e 0x10ac230466f8d96 0x10ec29e88830dfb)) (q (w 0x214c07c852b0a4a 0x19bc1ae8b0d044e 0x15f459a81cd03aa 0x19be4348ba10d96) (w 0x109450a80c11235 0x1424286850b085a 0x2222060c62711ee 0x2dd4360466f8cde)))))))) (q (q (q (q (q (q (q (w 0xef443f836b0d72 0x195c3644b35876e 0x1eec052888d16eb 0x195c4464b979052) (w 0x2e8632e888a9737 0x16ba5d2c5c31119 0x2cd45cb4ba795fe 0x2212337c66f111e)) (q (w 0x334448866f0ad2 0x16142dc40038006 0x16e60e88508819b 0xc3a337c53f16d1) (w 0x187c12e430f8196 0xcac0cb85b48c3f 0x23dc2c2873911ee 0xefc1e0838d122e))) (q (q (w 0x2e5e07c812a966b 0x8c0108001021d 0x864bd87bc8003 0x1e224bdc0130fcd) (w 0x13b42314ba98026 0x5bc053813a9757 0x2eb632e88c682df 0x16c431381531629)) (q (w 0x201258acb39019a 0xd0c17982f51076 0x1e6a41dc0f9068e 0x20a400880150026) (w 0x2d625d8c3d3175f 0xefc47b4b5985ba 0x161c5c84bb38782 0x203a5dac3bf0b0a)))) (q (q (q (w 0xbd440284510be6 0x3e41a1852b05e6 0xe43d280370fd6 0xedc2be8389176a) (w 0x1cdc5b24bb58d8a 0xda43f58b90976f 0xefc2c28587176a 0x13c445f49dd93ba)) (q (w 0x65c2db838d06b2 0x16142c386270e6e 0x3e4292853d077e 0x15f440f881710ca) (w 0x13c43ce49dd93ba 0x5640988565082a 0x38c092818f0b6e 0x52c1a182f305ea))) (q (q (w 0x3e4292853d0a56 0x149429e805306d2 0xec41db857d01f2 0xd645a941598196) (w 0x2ed40ac8864976b 0x75c5c9415993ba 0x2cfc3ff49dd86b2 0x2ee64ee8b938066)) (q (w 0x19942788627176d 0x10ec5dc8817117e 0x3e4292852b0a7a 0x2ede2c285870afa) (w 0x2edc43287eb13b9 0x11545bd849c976f 0x15b420a84d50a7a 0x1594292852b0d7e))))) (q (q (q (q (w 0x2194129813101f2 0xec45da8395072e 0x194c2be82d7176e 0x25404885b696f7) (w 0x2dea0acc159176f 0xc0ac86c9176e 0x49405d8a4a82b3 0xda427885b7031e)) (q (w 0x149429e8053116a 0x232c42d835901f2 0x56616b857d02b2 0x65c39c84ef122d) (w 0x2ed44ae85b10b5e 0x1b2c1e08359103e 0xe6412986388e73 0x52c1d8814d120a))) (q (q (w 0x2dee16b85b1032e 0x20145cc845112f9 0xd1c51b82f5042e 0x238c402c0f90686) (w 0x212c43283690cba 0xedc1c487390fbe 0x2ee659c86c70d96 0x231c39b85d116f5)) (q (w 0x2d6c331865d0c4e 0x20dc3e588351006 0xf041df86531772 0x5660ac86cb0d8e) (w 0x20141a3805510ed 0xe241db86c506d2 0x14ac21d87b7104a 0x118a5adc57d01f2)))) (q (q (q (w 0x19943138707008e 0x21bc5ad86c909e2 0x1494295853d0876 0x15f42c3858501f2) (w 0x2d6e42887ef1046 0xda432e880510ed 0x2d6c36586c7076e 0x56441287b710a2)) (q (w 0xcc08741598712 0xc340e58421006a 0xd5c16b881f12ba 0x2cbc50a41cb8192) (w 0x28825adc8350f92 0x2d6a510c2d70762 0x161c1df86c50c4e 0x2d6e40188350b0a))) (q (q (w 0xc1c12e81af0459 0x42c09d83970736 0x292c1ab82d7017a 0x2bfc39987430b6e) (w 0x1b2432b866511ee 0x232c40f8a2116b6 0xe443e488351006 0x161c2a882d706ae)) (q (w 0xb1c34e43078b0a 0x245c3a984a70d3b 0x1b145d9862715fe 0x2d6e2c28587077e) (w 0xebc5ad86fb0d91 0x14445a9830b061a 0x21ec438835b0192 0xc1c41187b50fde)))))) (q (q (q (q (q (w 0x154416b85870b0a 0x2edc06681ca860f 0xe340818b008397 0x1b2c1df83c10396) (w 0x28845d341cb86ae 0x20d440188cb103e 0xd5c0e586fb8f92 0x72e36583bf0782)) (q (w 0xc2c2d783af15fd 0x21c41ad80c916a6 0x208c3da87ef10f6 0x1b2c1e083bf0396) (w 0x56616b8159060e 0x189c59a8737171d 0x161c1de83bf0fee 0xc1e1ac895d0b0a))) (q (q (w 0xd401b83350fed 0xb5c5da830713ba 0xebc3328b90860f 0xd344808b270762) (w 0x1f7440b88a1077a 0x2edc2c28587060e 0xcbc0508a4a860f 0x2c061de890114ae)) (q (w 0x200c465889706b2 0x161c16b8307106a 0x9741cd43078b0a 0x1ccc3a186570276) (w 0x274c07481ed11ee 0x2404510832f1616 0x232c44b881f077a 0xd5c1c888351006)))) (q (q (q (w 0x161c2a882d7060e 0x6a428443078b0a 0x32450988f7061a 0x2df452b8b0b13a6) (w 0x21ac58683bd1202 0x1ed43f7887b10e2 0x161c2c283071046 0x72c39c430785ae)) (q (w 0x2bd443588971056 0xe240ac83071502 0xef43fb8bb282b3 0x65c57f85b48397) (w 0x27741df8b90832f 0x23541c8881f176a 0x201c41c88731186 0x16042c385850f9a))) (q (q (w 0x1ce659c8738860f 0x235440b88491625 0x1b2c1df83c10e72 0x2c541d8830a8e73) (w 0x1c4c39d82d7032e 0xefc1e086c70cc6 0x20d43e481978d96 0x232c1ac881f1006)) (q (w 0xe4437d47398e72 0xefc1e0873906ae 0x29c443843918d96 0xe4441187ef10e6) (w 0xc1c36583c1077e 0x1e3c2c6415982b2 0xefc1e083078e26 0xd1c02a88d88723))))) (q (q (q (q (w 0xe4426480f9100a 0xef4362889b06d2 0x20f44058389076e 0x154442f883f0fa6) (w 0x94c35f86388723 0x174418381730736 0x195c33288d911b6 0x1b244d4896b0ca6)) (q (w 0x20f440582d70722 0x5cc15043918aa2 0xc2c1cb83950186 0x2da444d417385ae) (w 0x2c4446742a1877a 0x231443a80030722 0xd6446282d7162e 0x2c74467439190ea))) (q (q (w 0xe2442f8369100a 0x236441f87d31016 0x207c1ac8b531136 0x2c5c41e87d110ea) (w 0x1b2c36383b70cba 0x23141ac83911502 0xb5c0ac887511ba 0xe460eb8b2882b3)) (q (w 0x2dac1ac8b011131 0x15a4403887310ba 0x16042be82d7176e 0x1bee0ac85850b0e) (w 0x2e4a39cc1f51615 0x2d1c5d947b58072 0x1b145db8569100e 0x28844ae85850b02)))) (q (q (q (w 0x1192411c81f06b6 0x22dc02284630e4a 0x2344543807d0eea 0x20e432e866515fe) (w 0x208c3648569100e 0x16042be8159103e 0x28844ae85850b0e 0xb1a37dc6fb06b6)) (q (w 0x13c434b869f04fe 0x1bec2b488729047 0x235237dc58102b2 0x160437d882b8ad2) (w 0xf045d346fb82b2 0x65a41ccb39077e 0x75c11641979672 0x29c6019803713bb))) (q (q (w 0x257440f86cb1072 0x181a41cc3591442 0x14cc41d4b01842e 0x1fac3fb83691077) (w 0x207c2b481970f4a 0xe241ac883912ba 0x1bec36583b71502 0x252c30b419782b2)) (q (w 0x11442d485ff0312 0xbcc3c4883995e6 0x17442b486ad05ea 0x14ac19e860692bb) (w 0xbcc3c48b1188a2 0x21ac32986ad05ea 0x197443b85d11502 0x257451d88790d8e))))))) (q (q (q (q (w 0x2a0443586530712 0x21e4363865d10ee 0x1bec0ac81971476 0xe463368390832f) (w 0xbd417988390ff9 0x19b62e885690d5a 0xbd41798b110ff9 0x1f7c329866d0d5a)) (q (w 0x238c51d88e70ba2 0xe2457a86c70cba 0x20ee402883a9073 0x65c41c495d86d2) (w 0x2d020cbc1590df6 0x11427684630e4a 0x19b448b807d1172 0x20f43e883891442))) (q (q (w 0x207c46c83590fa6 0x155a276c8dd10ea 0x257442f466d8266 0x2a1c46c877509da) (w 0x198c32e88db1766 0xf041df86531476 0x1b2c363889b076e 0x20f440583891502)) (q (w 0x52276c83f0fa6 0xcf430386790cf6 0x1fa4228852b01fe 0x174435682f505e6) (w 0x11045d546fb907e 0x2ecc54389170eea 0x20f43e8880b077e 0x1c941c886c88e4b)))) (q (q (q (w 0x288437d88db0b9e 0x1f445c8045103e 0x1f4440582d70bd6 0xe4646e8359107a) (w 0x27bc08880bd01dd 0x6643b680ef808a 0x1c4c39687750e76 0xb5c1df86c5150e)) (q (w 0x2884192883d1016 0x1bec4da86c88df7 0x207c41e87d11016 0x1ab237dc3591442) (w 0x2362392c2f30bb2 0x162446e83910df6 0x15f42b488cf0b16 0x10ec20e84608723))) (q (w 0x7b448b852b1236 0xcb447b80e701d2 0x207c51089d3065e 0xb5c03e88b9008a) (w 0xd6441e87d11016 0x41d91ba 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3758301189),(1,9445877003202025816123),(4,15089733908562725355524),(8,927837191354343568),(9,927837191689978000),(10,927848737300267152),(14,954869784503271508),(16,100063678734341),(24,106663500726279),(29,106663500726409),(30,873787398286360708),(31,873790147803627652),(32,896322989347455108),(35,145138219417609),(36,145140366901257),(37,145140367032329),(39,92369178460297),(40,109961364504713),(41,13423149193),(42,91816603738182),(46,15089778950057228369924),(47,145),(48,15168135351),(49,6577037348),(54,15906717853),(57,46734814511125),(59,14942214005766452543494),(60,9408681751339450286230),(61,959367887847833747),(62,127008492921033),(63,873787398823231620),(64,873794545850138756),(65,932351786366419076),(69,113261375897733),(70,1826961),(71,30789077336081),(75,828761848782586004),(77,97318457409704),(82,1153050711921131652),(96,1724197948860790897544003651158020),(102,8523620431),(111,810733705035423890),(112,954848893111279762),(113,954862087519248530),(114,954862087519273109),(118,1252017190694215698),(119,5638690625987854005055562593845273),(128,819742003801809042),(140,140204444598494),(142,140204444418232),(154,837765199746654375),(172,5152346125294677964945738852425781),(173,1153025970560802971),(183,1270064574820999191),(185,10140227016895845920811819837317568344313110331398),(203,5152346125293497319259283911041077),(204,1297089471455674396),(210,1008894837821505688),(221,1013431976446263456),(226,116560783286356),(227,140204444467390),(229,118481445509076527255871504),(237,10773132750418941878306),(242,94569275629730),(243,12080996517),(245,65289853013548929068187684),(254,10846928735012546469922),(255,10847144907794660253730),(256,119989245278008415965200388),(257,10847144936932657971239),(258,70124486727690471777525896),(265,8781690634857772081315),(268,819750800968704162),(269,1035923583082487970),(270,1035927981128999074),(271,1035927981531652258),(276,33551491807343808140673030),(283,1004407183059075231),(290,1058450378587521197),(293,382836208453361689),(313,1342104578082299938),(316,2520229231841605540359222521602944348232949796),(330,123159329751244),(336,554664240952521535484949159995),(355,1369121227842879528),(360,123159329734856),(371,120894722026998438381764626),(387,237713202851774099552966148102),(391,3136216737648679878685),(405,8523489359),(411,17114579134),(412,982956733574238323103563300868),(413,270248416993779748),(454,265743167897575465),(456,337597330690059303419230142152411799953433),(457,1144020970262388862),(465,71335294326897291684176051),(483,193137688850243785514731831302),(517,45084607799346),(523,3252549),(526,1520408451724110743330121393551485768879069630187618680857),(528,14124629597067599032680482858759929860),(535,11953868503918762827842),(538,112163609419970),(539,116561924366530),(540,116561924391109),(543,1468216364308684866),(544,1468229558850871362),(551,69823804943418487947124798),(554,1035941177416278210),(559,1071985919501590726),(583,14610298730824520523842),(606,270248416993779753),(609,1153058409375244441),(627,17181909145),(628,65289410679062857581273236),(630,345768095403329979353418926807851322531893),(633,12396644407632502292552),(635,819753549076562071),(636,14228693186),(642,572016533485396041),(644,14499523693536048365572),(684,65289853013548929068187689),(732,118780098097457755651620868),(743,58829979541554),(763,76775608138658059206213848),(781,1035951068121260128),(782,3136320322089578283044),(783,90069069184355891866329122),(786,128656686538949),(787,14351918195407746891782),(791,15705358435),(792,8781713157803174486186),(794,122059079803039),(802,14351949740946371952644),(822,423388398255300637),(823,136904097325209),(841,876612),(846,91882421060840776687517736),(891,572015983460802601),(892,7181492294),(894,46734143701000),(895,14647012050793696116740),(896,14794586003383372529668),(897,14794631044877875544068),(898,15089787958356128956422),(901,3252489),(902,1117020814183030952),(903,1153058409508847640),(904,14610163604140780027908),(905,14794640053176776130566),(906,14942204997467551956996),(907,130298638049328),(908,1153050712323784836),(909,14966317163),(910,12818833511),(911,3186983),(912,3186987),(913,102816686710948),(914,15772082339),(915,1703885825068828578298268649308164),(916,1153058408301502617),(918,3252503),(920,3186971),(921,3219739),(924,3800308534800416170025),(927,3219749),(928,3252517),(929,3219755),(931,1071985919434211494),(933,3219787),(934,3468397758507691499571),(941,3318091),(946,1071984270165958695),(947,106663500726277),(949,3219781),(952,2679089),(954,3252551),(956,2711877),(957,106663500726289),(959,106663500726417),(960,981891382267494490),(963,873800593164091450),(964,873790697559441448),(965,8523224525002509672598),(968,1035934577795940454),(971,873787398353469464),(973,873797294629208116),(974,900826588974825544),(975,1053948976305422442),(976,1071983720075411495),(977,1144020968852832382),(979,12550856858),(980,16040058974),(981,140754200363221),(986,13422567431),(994,1153061707843354831),(1010,140754602672287),(1011,1116999371088609400),(1012,1008912980031717472),(1014,873798394140835894),(1016,59380540481577),(1018,1071985919098699949),(1020,1121523315305423032),(1022,71939609680752668994322564),(1024,12349513861),(1026,38385900696466082314202934855156760708),(1028,74962182506741867878875302),(1030,855785096552530067),(1032,118761551593629),(1034,837769598330101893),(1036,12349513891),(1038,1053968771675185248),(1039,544967994061987881),(1041,11216115846105631408168),(1045,136353737015386),(1047,140754602614943),(1049,1153038616017846344),(1053,23203914533626909424123374748902759301098274685060),(1057,4381527865258610704165633595310106),(1059,140754199847065),(1063,50033483751449),(1142,61662079763847515659788432),(1143,8560329690579088072873),(1144,118760544854169),(1145,65288746528717261354745992),(1146,1071986469458452675),(1147,14462598659850004201478),(1148,1582191371073917402547305542893572),(1149,2089281327771555914135819929124868),(1150,1008922878186094661),(1151,127008492945609),(1152,69826370822199),(1153,104466155479194),(1154,1067482314773233796),(1155,12629004730223369785420599748915675140),(1156,1541626551262151142884897198227460),(1157,102266795630643),(1158,1062978719374139562),(1159,14351864145614343290884),(1160,963143042672901591944499609604),(1161,58830785101862),(1162,188181697009966716149051817988),(1163,14499483139698522718212),(1164,9371981917425580884038),(1165,14499438098204019703812),(1166,69825498431519),(1167,120408067145860),(1168,6510329929),(1169,15772475570),(1170,3800308533151081578537),(1171,140754200305848),(1172,9999917138),(1173,69825498374175),(1174,8264952076524132671509),(1175,14497259653),(1176,855786745283059866),(1177,1071984270166769859),(1178,140754603065519),(1179,1076469725167599760),(1180,7382851626),(1181,842270997188960350),(1182,136904097570966),(1183,1769969080590188548),(1184,53882177364018),(1185,7248601124),(1186,53881774612516),(1187,927846537807249552),(1188,2089196),(1189,117111478861974),(1190,6107602949),(1191,58830784970802),(1192,30789547139077),(1193,1044962122311213222),(1194,8302007703607811686536),(1195,127007888842902),(1196,140754200232119),(1197,30789882757125),(1199,140754200363191),(1200,3252519),(1201,59380540809289),(1202,843781),(1203,1884165),(1204,140202431004822),(1205,8523669566),(1206,53332018798600),(1207,14496743495),(1208,16711876792),(1209,16040058942),(1210,1040432131384615062),(1211,8560118007651766665352),(1212,1058467972921188506),(1213,614080526323379183558149144696),(1214,120409812099222),(1215,127007083143318),(1216,140202833805462),(1217,140202833780886),(1218,104465887043734),(1219,69825498669118),(1220,140200283381914),(1221,140204444549304),(1222,252231819259576340),(1223,828762948898177174),(1224,140754200363209),(1225,140754200363189),(1226,5704851492),(1227,1053965466630742112),(1228,140754200207544),(1229,136904768757976),(1230,140754200354985),(1231,129207314800794),(1232,102816686727318),(1233,1153025970493890720),(1234,15772180658),(1235,1058450378587480218),(1236,8523472958),(1237,1040453574210429078),(1238,140754200207541),(1239,123709756735638),(1240,14966317166),(1241,140754200232117),(1243,100617260621977),(1244,123706602029188),(1245,69825901084719),(1246,1071984270166999241),(1247,140754603008207),(1248,8781695141208057634985),(1249,8523669542),(1250,6912786470),(1251,7382818886),(1252,8523669574),(1253,572017632325787710),(1254,752131926848208904),(1255,69825901346895),(1256,8523669598),(1257,499930348655099951),(1258,8080529691030267969683),(1259,122602056712224),(1260,122602056654880),(1261,1035941177416278213),(1262,252230718942658568),(1263,7248437316),(1264,8781695141208057831625),(1265,53332622778400),(1266,855785096015585440),(1267,129208119943349),(1268,140754602934455),(1269,117109532262532),(1270,1144051209113419860),(1272,136901748498596),(1273,136903761068104),(1274,1044962120432017571),(1275,1067476818288836740),(1276,1153061707239186576),(1277,119860593516738),(1278,855784546461098150),(1279,2040044),(1280,12818833518),(1281,46734613487686),(1282,14228742341),(1283,59380205264969),(1284,3136216739298148761625),(1285,59380138057776),(1286,14966071328),(1287,102816283967551),(1288,1582216129875072045039775274549252),(1289,46734747541529),(1290,14315015698961427202052),(1291,91816603738210),(1292,14966071369),(1293,14899789847),(1294,7181344845),(1295,140754603065527),(1296,265743167897444377),(1297,279253966913970198),(1298,136903493410975),(1299,1724210337328127398455371941068804),(1300,140754602959038),(1301,9999917124),(1302,70730351788226115544768659),(1303,60480388079689),(1304,549706132606661428538486751284),(1305,1053968769662468258),(1306,7248633892),(1307,1040435979809480854),(1308,53332018798662),(1309,8523702366),(1310,571990141984759834),(1311,8781690634857772146851),(1312,436893146467786775),(1313,1153058409375244457),(1314,140754602025055),(1315,12818833502),(1316,5704925257),(1317,252230719546662932),(1318,128658297348243),(1319,53881573138485),(1320,680077632351952946),(1321,60480052191267),(1322,7969822202790015082632),(1323,151098332143503642042877495923767377002502),(1324,59378191736873),(1325,752135226389880882),(1326,495452590436704297),(1327,60480052191273),(1328,3136198723250170396697),(1329,1148547113099706558),(1330,2097261),(1331,15905603652),(1332,534852968530378137405884260450),(1333,140754199945369),(1334,8707921672961711399006),(1335,59380540547113),(1336,30789882683399),(1337,21103462062049277020071906463400984582),(1338,1067481766225600674),(1339,1071983720075485350),(1340,140204444418229),(1341,270246767659229220),(1342,8523251547150365376681),(1343,17114579127),(1344,69825297080375),(1345,69826169856094),(1346,65289410679062857581273238),(1347,14610172612439680614406),(1348,193132549993065123368197554182),(1349,97926976263849039387459588),(1350,876580),(1351,6107603017),(1352,15168086163),(1353,2693476858883266084889),(1354,6912884786),(1355,8191327180335171952690),(1356,14899937351),(1357,1121524415756566713),(1358,8523251548799699968169),(1359,17114710238),(1360,116560313409685),(1361,855780697566347417),(1362,5704851476),(1363,1153061708111864030),(1364,9777125665127778091014),(1365,6510157856),(1366,7382818854),(1367,9445854480807251869865),(1368,8670987641972017627331),(1369,136902688047273),(1370,11476516971),(1371,123156108107928),(1372,13355704423),(1373,1153050707693273220),(1374,1071984270166999111),(1375,104466155479210),(1376,122060287844547),(1377,14497136735),(1378,252230719546728493),(1379,58829979689010),(1380,118760746279062),(1381,104466155364515),(1382,1058450378587521187),(1383,69826371133531),(1384,104465954111521),(1385,382835108740407321),(1386,15168086179),(1387,15772065955),(1388,128657088421972),(1389,252231819058356271),(1390,1071985919501590729),(1391,101167217918085),(1392,9371954918371161129135),(1393,7248633924),(1394,8633950013894020661316),(1395,486447590541115466),(1396,1053942376886419515),(1397,3136185210801416863769),(1398,972884183012753540),(1399,1017936125225369795),(1400,71939757254709658328088738),(1401,71939757254721204609564834),(1402,9372062984418836283486),(1403,1008928922883293336),(1404,4464440855001540362265),(1405,819747501359702073),(1406,959367887847833757),(1407,1967594291744846636897522040225796),(1408,8781690634857772146863),(1409,8560293671679284551816),(1410,1148540513613627536),(1411,69825901060151),(1412,8781713157803979694253),(1413,279255616248537126),(1414,819754099503210553),(1415,69826169495607),(1417,21103462059577327278580459067853111302),(1420,126458065084500),(1421,5704925261),(1423,3505160627971728752671),(1424,188180185373013794954013704196),(1425,124258572878019),(1426,8486326531056171548839),(1429,53881573171253),(1430,1148549311249539162),(1431,7382769741),(1432,1071983720075387046),(1433,981897980142665818),(1435,1153050711518478468),(1437,1153058409308422345),(1438,1153058409308397769),(1439,53331213467656),(1440,360328106927792153),(1441,140754200207513),(1442,123875410563966681466545386598760192196612),(1444,7181320242),(1445,1153057858343862378),(1446,62266099929281262238433412),(1447,21103076649220553042591711637287256068),(1448,1153044112905470111),(1449,382838407678042141),(1450,60478508621865),(1451,69826169806939),(1452,571989592027619350),(1453,1416229365451041985818148084943683966252138500),(1454,127007083389081),(1455,855785096552530073),(1456,628943666177924526870420431049),(1457,17115392637100354808231985657279463428),(1458,10625761479603035275288),(1459,53882177216562),(1460,122060287697049),(1461,122060086370457),(1462,633900560653602471779427041316),(1463,46734143561753),(1464,140754199552024),(1465,9445854435169733615637),(1466,8523702334),(1467,140754200355017),(1468,59379332751396),(1470,5704687635),(1471,1724150910161944715587098545012740),(1472,210467640400628012089960611844),(1473,115708965801159593283899495581450191814660),(1474,499930348118155300),(1475,14124629597067598885097520321049706500),(1476,778580327455801778369946805972140810647059683749302239238),(1477,136355146301539),(1478,46734747705364),(1482,1117021358972141679),(1483,7969822202789545279624),(1484,4685778891495519330987165787226244),(1485,1053941277374930996),(1486,127008492822678),(1487,134703592647377791367269128307285723536258753087348756),(1488,1035926878865449012),(1489,14124629597066692448996236329136209924),(1490,128654940856372),(1492,510089935508051612032952303656),(1494,1035944471051493460),(1495,927840490963058740),(1496,7600918846514557861940),(1497,118479416146543790858043398),(1499,794641)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2174530,get4 s2174530 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2174530 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x240420e873911b1 0x162c1c8889b077a 0xd642b488cf0b12 0x2a5a1c8c57d11ba) (w 0x2dac299889b0542 0x13b42be839110be 0x65c43a88dd06b2 0x17ba0acc2d702b2)) (q (w 0x135424e41978b7e 0x103c23384348543 0xb1432586988723 0x5643788002883b) (w 0x28841c6891682b3 0x14ec47f446186ae 0x1bee35f863689db 0x1fe239cc5090d51))) (q (q (w 0x2bfa39dc3830a9a 0x248445b476d812a 0x20e605d812a8ff3 0x75c2b4884311ad) (w 0x7ac2e088e49087 0x23da4aec52f00fa 0x2d04161842908c2 0x257446084f115f2)) (q (w 0x75c2b488d70afe 0x206c3f088df05ae 0x23ac43e8359109a 0x8c2230c57d02b2) (w 0x64c085876d0586 0x75c18685b10b5e 0x1f8446f82d71442 0x23ac1ac881f1036)))) (q (q (q (w 0x1c9a4dac15910fa 0x7ac09b85c50b8e 0x248446085431086 0xc341d8856911ae) (w 0x26d443381d7097a 0x206c3f088df05ae 0x23ac43e83590a0e 0x2e1434f472782b2)) (q (w 0x16dc2308a890586 0x15fc2c188c109e2 0xec42b488d712ba 0x1c9c2be81d7097a) (w 0x213440d88df05ae 0x56443e88eb06b2 0x13bc25386968587 0x16bc0b685b688c3))) (q (q (w 0xb0c5c088cc894f 0x206c3f088eb06b2 0x1bc40ac887d109a 0x15a444342c38006) (w 0x75454547278b02 0x1a3c0ca876b122e 0x16bc2d88bb309de 0x1c9c06686cb0d8e)) (q (w 0x1fcc3dc88891122 0xb0c4348507104e 0xda441d888a9087 0x1b1c43f83b70cba) (w 0x1eec1c48a810d96 0x1c9c42988911052 0xb0c44488911086 0x104425584349077))))) (q (q (q (q (w 0x224439389208957 0x1c9e16188891076 0x75411582030bc9 0x1792101c2c50c96) (w 0x7342e385af0d1e 0x2a1c4b082030842 0xf041df865d0cc6 0x1ee454086cb0d8e)) (q (w 0x80e43488270fe6 0x20ee2e681ef0bdd 0x222c2e88ba304f1 0x199432b865d111a) (w 0x209c3f987b90d8a 0x9e62c085850b0e 0x7340638b89173d 0x161c3dc8421122e))) (q (q (w 0x1fcc5d983bf0b02 0x1b2420e8585104e 0x80c13c8901165e 0x1c9c442889110d2) (w 0x28c2101c2c31112 0x222a13cc6cb0afa 0x2c4c32e8887100a 0x1eec1c486c7083b)) (q (w 0xedc41387f31052 0x21fc1b483bf0782 0x2da2210c853077a 0x1084421c57d0a7a) (w 0x214c13c83bd10fe 0x1c9c44288910406 0x80e16188831112 0xedc1e083bf0839)))) (q (q (q (w 0x1eec1c486cb0d8e 0x214c41387f31052 0x2c341ae88531086 0x224444182030696) (w 0x2224393888510d2 0x118a101c2c3111e 0x40c022854f1532 0x9e644484f108ae)) (q (w 0xd1c445843b00a9 0xda407c88050a56 0xedc1de86c510fe 0x15f441487bb0712) (w 0x20141ea8bb080ab 0x107641487bb06d2 0x108627f80a10a19 0x201616e832f14ae))) (q (q (w 0x1bec24b841d10fe 0xe244b5888b0ba2 0x194c42988270fe6 0x14aa37dc657111a) (w 0x222c07c841d08a6 0x1b2437d865d161a 0x221c13c885300aa 0x15f42c085870b0a)) (q (w 0x221443483891242 0x1c9c101888f1112 0x1bc416188910006 0x199436440558006) (w 0x179405e893e8407 0x9e60eb8649061a 0x2d3a20ec53511fd 0x15213ccbb304f2)))))) (q (q (q (q (q (w 0x66407746fb8de6 0x2952077c3591442 0x6660d183690a72 0x13ec48b84270a15) (w 0x1c4c47b878f0b1a 0x32440182788b1b 0xe340eb808f061a 0xd5c51082d712b6)) (q (w 0x10b43248a5884f3 0xc344888a148e4f 0x1e3e16b838d16a6 0xc3e16b83b1061d) (w 0x15d455d8a8d1191 0x75c2b888370f96 0x1f3e2b387ce9053 0x26604c809d0b79))) (q (q (w 0x171c11680370f1d 0x1c2435480490b8a 0xc3448b80c900e6 0x2d4c0eb8727011e) (w 0x256c22b80551052 0x1ce1ac881f05ae 0x13ec55d8b4911cd 0x159c46a85711196)) (q (w 0x1cc3ef884b0aea 0x1ce37d82d700aa 0x26204ec5710f95 0x1cb4077408d811a) (w 0x189c54388630e6e 0x2ba440988450332 0x28ec54085ab117a 0x198c36583bf0782)))) (q (q (q (w 0x66442d40998d8e 0x1faa077c89704f2 0x245c5a781cb0332 0x75c13c8727011e) (w 0xb5c4ad80ef16a6 0x2cda0e5c81f06b2 0x2340e58507013a 0x14b40e5427980a6)) (q (w 0x198c04c827900a6 0x14c3658a810d8e 0x66457588648133 0xb5c02a838915ea) (w 0x66445041cb80a6 0x9e61ab834d10ca 0x75c5a581cb1195 0x26651d80550132))) (q (q (w 0x23a0e5c1d71329 0x10ac349408f83ae 0x1e3e1df82028e5b 0x1a7a414cb530b19) (w 0x22d241bc0950126 0xb5c4ad87ff16fe 0x23fe2b388c29097 0x29620e5c5710396)) (q (w 0xec448b86490852 0x256c40184bd11ee 0xd64047881f05ae 0x13340e5858b1052) (w 0x207c16b895b0b56 0x15c4538808f0f1e 0x15c447f41cb86b2 0xcac2648a02897b))))) (q (q (q (q (w 0x256c2d58b530b1a 0x163640f835905ae 0x163407785890979 0x72c36489010782) (w 0x23c3c785711096 0x23e029835914e2 0xe345a98727122d 0x23dc5d9820281df)) (q (w 0x212440b87dd01de 0x159c46a858b0b12 0x23c13c85711196 0x1bec02980550132) (w 0x164c5a6405380e6 0x1e1427940738b2e 0x2aec5a48878811f 0x21cc2b8887109f6))) (q (q (w 0x209416b85750ace 0x14c02a86f30f6e 0x28ec32e88e080a7 0x75c54640998d8e) (w 0x3242b888c881df 0x1c3c0eb834d061a 0x72e37a8959113e 0x1c6413cc0ef113d)) (q (w 0x2721c6c08d0f7e 0x72c186871916e6 0x195c37a808d03ae 0x1bd44ac838d1202) (w 0x25641c6834d05ae 0x14c02a85370dea 0x21e4587886a811b 0x1edc412871912b2)))) (q (q (q (w 0x14c04685370dde 0x1bd4273408d80aa 0xe3605780de8397 0x1b1a25ec4fb0aad) (w 0x13ec4a7458d8b12 0x149c26d89da8df7 0x20960d1812e903f 0x20a600980150079)) (q (w 0x244a424c6ab15e1 0xb6c185484b8b92 0xdbc12648ff817a 0xa8c1984911841e) (w 0x5dc47b4913865e 0x1e7a4aec4c912b7 0x4024dac5d30baa 0x1bb451449ef8302))) (q (q (w 0x28c637584e69407 0x148a545c3750e45 0x245c4ae4a9793f2 0xb643544a998072) (w 0x7444834aeb8b8e 0x4c00887e8920f 0x1284217483f907e 0x1794352830895e3)) (q (w 0xeac15a8a7495ff 0x36c18e4b119206 0x2c560ec8a349627 0x1e1a58bc531125d) (w 0xac41ff4b1d85d6 0x66c07a8124964f 0x2122594c02b0052 0x10944844b358cf2))))))) (q (q (q (q (q (q (w 0xf440e34b39885a 0x2d1e33b86da838f 0x20925bdc6f10d6d 0xe0c35d4b7f8a96) (w 0x171c4844b818a7e 0x1a8c2874b898b8a 0x2e465258788971f 0x340058b938702)) (q (w 0x2e5a5cfc2d3001e 0x22a5cbc02b0052 0x1b6c2d385a507b2 0x1f2c1698b6c9747) (w 0x1e240eb834b162e 0x3c29d860f0d72 0x1ae25b6c00b001a 0x29942f14ba7870a))) (q (q (w 0x2dc406485109757 0x1f1c58b87cb0856 0x3245cf4b6d96da 0x1adc58b87cb0696) (w 0x2c006853f0f2e 0x1bc45b686b5001e 0x17142e3890e96db 0x1c9c5c48944973f)) (q (w 0x75c3d687a5003e 0x2db41bb87ba9713 0x14dc37a89b29763 0x1eec5d88800976b) (w 0x16043e94b6d96da 0x2c2b485710f02 0x4925d8c00f001a 0x6141d44bb9830e)))) (q (q (q (w 0x75c2f24bbb8316 0xf441eb8814977b 0x2efe0ca85b6902b 0xc345e0c5e10a21) (w 0x1aa42ee850a9787 0x1aa42ef850e8bbb 0x2f1e5d186d8978b 0x12323f2c3db0fc9)) (q (w 0x274c3644bc98672 0xdd44004bcb8786 0x2fc5e6c7bb0f66 0x2f3e27f850d0186) (w 0x24845e8c52f0f39 0x744978bb117a7 0x340058bcf17ab 0x20043dd4bd7801e))) (q (q (w 0x14925ecc34b06a2 0x1bcc3e94bdb8a72 0x1b9c3f14bd797ae 0x2ec43f14bd797ae) (w 0xedc2d7857d0dba 0x1f2c27f8a4897bb 0x24ba5eec4f117ba 0x1e745e7801d0a5e)) (q (w 0xb4c5eb832f17ba 0x2f3e007800d0016 0xbac5ebcb7d0f35 0x28a43f183bd0f0e) (w 0x2f3c3e985710f96 0x34005832f076e 0x1f4c37982d3001e 0x10862108bcf979e))))) (q (q (q (q (w 0x108400e8533125d 0x2c5e780e90f66 0x1f9c5ec800f001a 0x3c006800b16da) (w 0x82c1e983468843 0x1fb41748bd6979f 0x2c007800d0842 0x2f7655587c697af)) (q (w 0x1f2a0ccc0290331 0x22a5ebc57117ae 0x253c3ed4bdf8d06 0x1a0c33f85030f22) (w 0x167c36d808b0f02 0x1b9c40a85a70b4a 0x10843f682e905a6 0x2f86005800f001a))) (q (q (w 0x83c3038521068d 0x194c32e83b70fae 0x56436386cb06ce 0x1aac2be8be10fc6) (w 0xba43cd82f10f86 0x3421087ed17ae 0x1e7a5f0c00b001e 0x190432186530c72)) (q (w 0x9b427886a10d3e 0x183416082cd0f8e 0xb4107824d048e 0xbc435580670052) (w 0x1fb41b38bd70fa6 0x2c007800d0842 0x2ec45be87ca97c7 0x2f8c3c8865d0d8e)))) (q (q (q (w 0xbc43e187e302b2 0x1fb45eb82e90f36 0x2c007800d0842 0x2f5c5f08a7e97af) (w 0x3400584210fda 0x63c2d84421801e 0xb042ca87d307fa 0x15f436d86530d32)) (q (w 0x1b5c5e34bd78dce 0x1f9a36bc6e717ae 0x340058b6d17b2 0x157c24d4bc7801e) (w 0x2f5e007806909ae 0x1b5e36b86411291 0x1f8a5ecc37f15ed 0x1bfa5f0c6d71362))) (q (q (w 0x17942f1840903a2 0x23dc543893f0d52 0xbac3cd8be10cc6 0xf0c1de83c50f0e) (w 0xb4c3d687a5003e 0x1f8c36086410842 0x3c006800b0dae 0x15f436b87e30d96)) (q (w 0x1aa42dc85e497c3 0x2f5c53645b9927e 0x28ec3cf8be10d7e 0x1aac2be86d70fc6) (w 0x1b5e007800d0016 0xb4c3d2801f0b71 0x130447b85b98842 0x1eb43d286410d2e)))))) (q (q (q (q (q (w 0x32c50a4a6d8d8e 0x189c2dc864b1786 0x1f4c0668b2f11ee 0x7c53686c10de6) (w 0x2f1c16987ad0f4a 0x32c0e8830c94db 0x19243548a150a12 0x7c2dc893f0c96)) (q (w 0x108416987ad0f4a 0x198c2dcc8f70c4e 0x2f1c3d687a514da 0x2ec45e987d294db) (w 0x29b400e892f0ae2 0xf143c382eb0f36 0x3400583c3077a 0x1e942dc4a6d801e))) (q (q (w 0xedc19b45b98f5a 0x29b653687e30dae 0x1b225e9c53d0a49 0xe5c58e4bd794da) (w 0x2c169830b0f76 0x54c0a6800f001a 0x2f420a6cbc714da 0x15c43e985b709e2)) (q (w 0x3c006800b125e 0x32c0638bcc963b 0x112c02287c6979b 0x7d43eb852b0226) (w 0xdcc1ba87890f2e 0x2f3418587bb1002 0x1b5c0a68b1d0f96 0x29b419780e7065a)))) (q (q (q (w 0x3c00582d3178e 0x112c3ce414d801a 0x2c0fa80450fae 0x19125e6c00f001a) (w 0x12c3c8870703f2 0x7c00584570896 0x2f463d2800f001a 0x2f345e885670a9d)) (q (w 0x13ec29585250f02 0x2f1c3cb81130a1a 0x2c5b687cb01ce 0x1f4a5e6c00f001a) (w 0x14945ed853d17ba 0x55c58e8bcd01ce 0xcbc196814d02aa 0x2f1c36b82d314da))) (q (q (w 0x68c2a48126829b 0x1eda093c02b0052 0x2a2409281f106fe 0x1e940158029031e) (w 0x1a7a58ec7b30f5a 0x1c4c2788bd195b6 0x14f439787d30f8e 0x1ecc0768a5717b6)) (q (w 0x149421087ad0f4a 0x2f1c536832f01ce 0x16d2210c6d705a6 0x1f1c2a784f11762) (w 0x2f5c32e87d70896 0x39c292852b0fa6 0x2db45e38a6d065e 0x1bf22dac6d705a6))))) (q (q (q (q (w 0x1f2c3e38bcd020e 0x40c2da85710a6a 0x1494295843b065a 0x2f1c536832f01ce) (w 0x272a083c6d705a6 0x290421045b58cc6 0x1f4c3e385b509e2 0x41c3d98bdb0a7a)) (q (w 0x29b419780e70a4a 0x41e36b82d3178e 0x1f1a210c6e713f1 0x1f5c225872f967e) (w 0x2c740848bd70cba 0x53419687d30b6a 0x1f8c08381690876 0x1b5c073852b0842))) (q (q (w 0x2f1c536832f0f5e 0x13ec286414d85a6 0x2c2b387811397 0x414520c00f001a) (w 0x15c45ed87cb0f2e 0x10843f18107029a 0x29b419780e70a56 0xb4c3d78bc70dae)) (q (w 0x41e007800d0016 0xba43cd80c91481 0x3400581070fda 0x5362b887cb001e) (w 0x1fb40a681990f65 0x2c007800d020e 0x1b5e1ad8a08829b 0x24722dcc6630b71)))) (q (q (q (w 0x16e43cd491d8782 0x1f4c48e878f05d2 0x1fb417887c3029a 0x2c007800d020e) (w 0x1b9c40a86da8b73 0x2484306879c9483 0x743eb8bb11382 0x1f8c02a85b90cba)) (q (w 0xbc43e186ab1482 0x2c08387ed05d2 0x5343e9800f001a 0x10ec39745b98ca6) (w 0x270402386070c1a 0x189c3eb8707041e 0x1e3c48e865d0cc6 0xd643db8a410fc6))) (q (q (w 0x1e9432985b906b6 0x2db43f386ab0f5a 0xbc43e182e90f36 0x3c00681070fda) (w 0x16e60a687d30016 0x14ac2b284d50115 0x2ca407c88ed179e 0x1ebc033806500d2)) (q (w 0x2d6a397c36705e2 0x28845048511075e 0x1cbc3cb835b0192 0x1e042be8bb10f96) (w 0x1b2456782210d8e 0x1e9400f87e300aa 0xbc43e182d30f5a 0x2db43f382e90f36)))))))) (q (q (q (q (q (q (q (w 0x1fb42dc814d0fa6 0x2c007800d020e 0x1b9c1b383fa8b73 0x16c40c782e9102a) (w 0x1fb42dc8a7f0afa 0x2c007800d020e 0x26a397c14d0fa6 0x1cbc1fe89c18562)) (q (w 0x29042be85b1031e 0x16e43738a7f102a 0x41c3f682e900ce 0x1f4c007800d0016) (w 0x14cc0804107829a 0x13ec00e8a970a56 0x3400585650f02 0xb744a787af001e))) (q (q (w 0xf4436987c311da 0x137c3df87af00ca 0x2c3c884d909ba 0x1a04007800d0fb6) (w 0x22c33e806900ce 0x53604584df066e 0xc822dcc2dd129d 0x1cbe083802b005a)) (q (w 0x342ed81070d59 0x534341800f0cfe 0x1bb42cd86dc829b 0x16fc35645db87b6) (w 0xf6c2d383368f5f 0x205654f814d829a 0x2e8a476c5690f01 0x53640a814d0dce)))) (q (q (q (w 0x1f7a40ac4070919 0xd3c1a887b316fe 0x290601580290696 0x209601580291049) (w 0x13ec3e74a6d8a72 0xe0c41247cf813a 0x1f5c4ce8b90952f 0x1e5c06486f10b82)) (q (w 0x3c397879b152e 0x1aa404e800d0016 0x3c397879b1482 0x1f3c29b800d0016) (w 0x14423e7c7c305ba 0x6a43228a15084e 0x1eb43d2801f065a 0x2d4c29d87c705ba))) (q (q (w 0xb7418583af061a 0x1cbc3cd83bd1426 0x2dc4006800b001e 0xa213c6f10fc6) (w 0x1f3c3e186b90702 0x1cbc37887bf029a 0xc5b984268007 0x1f2c397879b0f86)) (q (w 0x1efc0a687810ad2 0x2c006800f0de2 0xc1a78b708007 0x3c397879b0de2) (w 0xe3df800b001a 0x72213c6f116e1 0x109c42787cf962e 0x3c397879b0006))))) (q (q (q (q (w 0x23b2001c00b001a 0x2c54084278b02 0x23b63f1800f001a 0x3a447b893f0e71) (w 0xcb40d4817513a6 0x2a0436489a9065e 0x1eb43d2801f061a 0x3241aa83bd05ba)) (q (w 0x2c3f3879b0fc6 0x1ce6397800f001a 0x74476809d0fa5 0x3c006800b0e72) (w 0x39c299812a8e73 0x2740ac837f065e 0xb740158029003a 0x1e6c1a887e3077a))) (q (q (w 0x34005800f0e5e 0x1b244d4880491db 0xef43d687a5123a 0x1e6c02987e2900b) (w 0x14e007800d0016 0x39c09389950f8d 0xef416e81d7065e 0xd4447688050fa6)) (q (w 0x1f8c3f3872f0f36 0x3400787390f66 0x294409241278016 0x68c09387b706fe) (w 0x1ecc47688050fa6 0x1cbc3cd873906a2 0xb741de80030fce 0x3c006800b0f86)))) (q (q (q (w 0x5343f1802b0052 0x174430840038f7e 0xa4097853d0d5a 0x11ea093c1070056) (w 0x138c278879d088e 0x49c0c7811b0b6e 0x604155826f0116 0xe9c1d2824d048e)) (q (w 0xcbc19883b703d2 0x34005802d01ce 0x19c0178029001e 0xd4416a86af020e) (w 0x29b43e980030f7e 0x2764270411b86fe 0x19e42fd87c705a2 0x22c10f84970c1a))) (q (q (w 0xe940a482b304de 0x7a419683b7074e 0x1a4016824704a2 0x41c03380650052) (w 0x2c3e980030f7e 0x112423e4069801a 0x1a8427184f10f3a 0x174433c86370c82)) (q (w 0x340058239043e 0xb040178029001e 0x1f1c38b8636824f 0xb4630685d10cf2) (w 0x934168853d0c21 0x22c0a48497024e 0xb341d383a504de 0x66c03482c107de)))))) (q (q (q (q (q (w 0x46c092812b031e 0x1940158029005a 0xb54357810700ce 0x1f4c00187bf06a2) (w 0x34005837f14da 0x15c442787ca80d3 0x3400585670f02 0x1c0c3af411b801e)) (q (w 0x274c15441258766 0x6a40d583c315b6 0x1e9400f86450c4e 0x13c402541278f5a) (w 0xeca154c5b70226 0x1c1c3ae82a9032a 0x24ac14080cd024e 0x324504830d1426))) (q (q (w 0xe9a093c35105aa 0x1b2c2ab83b70262 0x49c5ea41318b02 0x3c1c4811b0fa6) (w 0x1a43cb800b001a 0x1f8c007800d0016 0x8843df8003029a 0xf14075832e80d3)) (q (w 0xaa629c87b2824f 0xf1419781750d95 0x1d84324871485a3 0x1eb400f82830766) (w 0x131c2ae43ef82ae 0x189c3c085810d8e 0x27448985690fa6 0x28c06180a1003a)))) (q (q (q (w 0x1a8c2e385c5121e 0xc2416883ef177a 0x1eb43d2801f061a 0x3c0eb835105aa) (w 0x13ca04ec00b001a 0x16ac350832b08b6 0x124064842e8143 0x2d921f7c7690e0e)) (q (w 0x1f4c1f78af908b6 0x29642e282d10142 0x9f41418231177a 0xc240ab83b300b6) (w 0x75c1a882d5061a 0x2743c2875d0e6e 0x2c03487890712 0x5343f1800f001a))) (q (q (w 0x181a034c0030f7e 0xc843dd409d8432 0x41c015802d00d2 0x2862a58a9680d3) (w 0x14ec3e58b6f0f8d 0x27c43cd8b710a62 0x34005800f005a 0x2e4c35c414d8de2)) (q (w 0x3400587cb0192 0x146c1a782d5001e 0xac0a684e70f2e 0x27c43cd87bf005e) (w 0x1a43ef86f1005a 0xc005800d001e 0xbe15b83ac8007 0xc1a034c91b12b9))))) (q (q (q (q (w 0x1aea0a6c6cb1352 0x1a045ef43ad8c16 0x13ce26485ec87df 0x1a7a2a5c20d0c09) (w 0x1094285455d89e2 0x10ac5c78a068d77 0xb8427f86a88e2f 0x1ce61eb87e28e6f)) (q (w 0x1aa23c2c21b0691 0xaec10d47bf85b6 0x23b615c821a900b 0xda44ecc0f91341) (w 0x5ac0b686ca93e3 0x20962a488249413 0x1eea0ccc1990005 0x1e5c1ad831f863e))) (q (q (w 0x34005802d0332 0xd2c083802b001e 0x290639787ba8333 0x41c5af4a5186b6) (w 0x199c3c84a6d8006 0x267c1a287db041e 0x1b242c0878101f2 0x1f8c0a3808b0d96)) (q (w 0xedc1eb83cb07a6 0x194007800d0016 0x1f6e0018b29020e 0x1e6c1ac87b714da) (w 0xb4083802b0632 0xd2c006800b001e 0x6643e98a510f66 0xb430589108333)))) (q (q (q (w 0x144218cc0030052 0x251456f879b060a 0x41c30787c70856 0xc643c885c10696) (w 0x2446007800b001a 0x7a400189c30e71 0x1ce6014802d049a 0x29461ab80f90f65)) (q (w 0x1f7c1a5891116f5 0x29443c44a6d8332 0xc083834314da 0x3c1a588010f36) (w 0xb0a528c00d0016 0x1e241ab87b30142 0x1e6c37886b71222 0x2c007834b1002))) (q (q (w 0xf2c3e186c3001a 0x29440cc87df0006 0x1ade26f808a8143 0x1bac10586dd0db6) (w 0xd2c08383d70682 0xfbc40249118006 0x2ca448886db001a 0x41c1eb83410dd6)) (q (w 0x1b721f7c0030696 0xd5c3db89110312 0x1bac1a183ef0f2e 0x41c05087e307ae) (w 0x1f7c400879b0006 0x2c007834b0332 0x1f6c16140a1801a 0x34005800f0f36))))))) (q (q (q (q (q (q (w 0xc1e587c30fa6 0x1ecc5cb80028333 0xd2c400879b06b6 0x28400e8b170fce) (w 0x14cc005800f001a 0x20043cd835b0f66 0x7458b87e70696 0x3c006800b0142)) (q (w 0xb0e1f086da8143 0x143c06180cb1711 0x1e6c0eb89450d46 0x34005864b0e5e) (w 0x29021f0c42b001e 0xf8621583e114b2 0x75c08387af0bc9 0x3400588010f36))) (q (q (w 0x1b9c02943ef801e 0x243a029c3b30d82 0x1e9400f82db05b2 0x1ebc02983088f5f) (w 0x7c50a87030ebe 0x3c3cd86af0f5a 0x1e9a029c00b001a 0x1e1c59487038292)) (q (w 0x55c062833b0f66 0x194007800d0016 0x131424740c58006 0x5442ab855b0dfe) (w 0xc4435382db05b2 0x7c02980c5061a 0x343c0879b0f4a 0x179a00fc00b001e)))) (q (q (q (w 0x7c029c41f0b8a 0x1904324864b0ad2 0x1e6c0eb80ef07de 0x2c1f0801d1002) (w 0x884050800f001a 0x31633386c8803f 0x1b8200fc01f0f8d 0x194c07f808b0b4a)) (q (w 0x1ce43f185ef0686 0x7a43c889c30b82 0x1edc126820b041e 0x34005802d003e) (w 0xc0838029001e 0x7c5bd87de803f 0x292c3528944803f 0x1bd4493408b83ae))) (q (q (w 0x17043788baa8623 0x2c00783190f22 0x2e2218cc42b001a 0x296406580c30c96) (w 0xc643c4842b0116 0x2c00788010f36 0x3400587cf001a 0x22e3e380a1001e)) (q (w 0xd0437085f90c21 0x248218cc003020e 0x15a43c083e18b02 0xd0c28f83190fc6) (w 0x343e38003020e 0x14b43e9800f0016 0x109c3654319925e 0xc641db83d70fc6))))) (q (q (q (q (w 0xc497852d0fa6 0x3c006800b0116 0x324154401f803e 0x13ec2c0850f0fa6) (w 0x159c0cc854e8553 0x1cbc3cd82a90f02 0xedc1eb87e30d96 0x3c006800b0006)) (q (w 0xaa63e387cb0856 0xb418ccb6f063d 0x3e43cb81070056 0xc08382a90686) (w 0x3c006800b0116 0x22e3e3801f0f96 0x1e5a154c3d71405 0xb40458b970632))) (q (q (w 0x2c00181070056 0x7c3e5800f001a 0x6645af401f8f8e 0xae3978003020e) (w 0xd0436d82bb0d6d 0x41c1eb8a7f0dce 0x2094015408b8006 0x7c0018b290116)) (q (w 0x66615683fe8057 0x1e5c397811b0f35 0x46e007800b001a 0x46a18cc19d07f5) (w 0x6241a1431f8056 0x41c1eb8a7f0116 0x3fc1a1408b8006 0xfbe001810707aa)))) (q (q (q (w 0x154213c23907ed 0xacc11c809a891f 0x41c03383a507ee 0x156c24787c28ab7) (w 0x1cbc00181070682 0x123e03281a50116 0x154306896b0f21 0x123c1db83cb0f86)) (q (w 0xc015831f07de 0x2c007872f003e 0x7e04587e3001a 0x83c18fc9c30f21) (w 0x46c55b83f70136 0xe941a082b303d2 0x41c03383cb0f4e 0x22c3f1802b0006))) (q (q (w 0xae007800d0016 0x93410781e9063d 0x3c006800b005a 0x1f0c04680030052) (w 0x22c3f1801f0056 0x34005872f0f36 0x2994537401f801e 0x2c046879a8053)) (q (w 0xae361800f001a 0xd22014c6e70051 0x1a9c509402d81fe 0x1f2c033c0c9061a) (w 0x1e240eb80a10ad2 0x1e6c1b4879706ce 0x2c00f800306be 0x1f8a045c00f001a)))))) (q (q (q (q (q (w 0x3fc3c2402b8056 0xc083800d010a 0xac3c383cb0e06 0x1e6c3c480290116) (w 0x34005835f06ce 0x7c0018065001e 0x115429540298bd6 0x3bc491879e8057)) (q (w 0x1e2401487d7020e 0x2c00f800306ce 0x1eea005c00f001a 0xc00f800b06be) (w 0x2e2a38b3a8007 0xf5c006c367068d 0x74416c830c801f 0x1fb403c8786803f))) (q (q (w 0xf416982d505ae 0x2a72014c003007e 0x2422032c3670796 0x22e0ea8079839a) (w 0x17ba050c6f30e31 0x245a083c1f3170a 0x2d8c47b822b04fe 0x250c3f880788237)) (q (w 0x1e4083811a80f3 0x241a083c5c10116 0x7fa08dc42d084a 0x283c36441af835e) (w 0xc7e001808114ea 0x792050c0030141 0xfbe18e832106f6 0x1e8c2e086770f21)))) (q (q (q (w 0x21243298acf0d52 0x1fa43c089fb09f6 0x15e44dc891f003a 0x241432780810106) (w 0x123e00182d30efe 0x194c32e87fd0f21 0x123e175848e8ab7 0x142c23e842b0f39)) (q (w 0xc8427d81e50482 0x10dc14a8781063a 0x26e448f8165003a 0x10401d80830af2) (w 0x1dfc482864d0c9e 0x181a120c003091e 0x2f22247c5d10cee 0x1c14543838f0f06))) (q (q (w 0xa7c20381770f0e 0xc7c19584a30356 0x24e43108a3b0d92 0x195c34b8ae50bca) (w 0xc43bd87670b86 0xc7e120879f0c82 0x1fb41de8b750f3d 0xc7c17582e90f0e)) (q (w 0xb9419c431f8482 0x1d4448d848d04e6 0x1dc47b8a870f06 0x128c203829f0e0a) (w 0x188449c86990356 0x1a5c19585e50bc6 0x170c51d86c902ee 0x1904018877b0ece))))) (q (q (q (q (w 0x256a172c79f0cae 0xd4453d43398982 0x199e0af81488b8b 0x1aa235bc1630349) (w 0x16ec36e470385a6 0x69436082e50f46 0xc03f877f1576 0xfe41fe837502c6)) (q (w 0x16dc2608a8685cb 0x3ac08286ff0b62 0xcbc2e781f103da 0x1e1c05f82dd1616) (w 0x1e7c27d83d10a1a 0x9043f4801d0f46 0x1b044dc89eb063e 0xd7c3c487970fda))) (q (q (w 0x10041a5837306ea 0x1ac2b7878102c6 0x1dfc018877b0ece 0x16ee00182e5076e) (w 0x1a6437f8659150d 0x7340f880eb0152 0x1024585832f0446 0x170c35485e50bc6)) (q (w 0x1e8c1e8878705ba 0x1fb43608641063e 0xdd41af87890f2e 0x1dec3b3834b06e6) (w 0x1e7c17283b70062 0xc3bf85bb1576 0x6942b880e08063 0x3ac0908aec81d7)))) (q (q (q (w 0x12e4328828f0646 0x16ec55d807f0d82 0xc01884010efe 0x3ae25c86508063) (w 0xc43608241051a 0x240c54087868063 0x15a43c081490b02 0xc03f816501c2)) (q (w 0x1e443a3879e8483 0x24044b586530cae 0xb9601f8041077a 0xa1c190431f8006) (w 0x57c0a483a5123e 0x240c03f877f0482 0xc7c3c3800305d6 0xdd41af83ed0fda))) (q (q (w 0x1bcc3f486e70f46 0xa1c48f42418062 0xedc3c083a5063f 0x195c51d86c90b02) (w 0x5222ddc0030efe 0xbac48183a5063e 0x248c3c8431f8006 0xc7c1db86c90cba)) (q (w 0x1dfc0b285bb0f3e 0xc7400182eb00fe 0x1bcc3f482eb0e46 0x90401886e70f46) (w 0xc7c1728786863f 0xc437387ed0f46 0xc2ad40318006 0x146428a847a85cb))))))))) (q (q (q (q (q (q (q (q (w 0xc218fc1650af6 0xfc01e8241131e 0x194c30340318006 0xc2988aec8483) (w 0x15f4490879c8ab7 0x15c43f4852b1296 0x16ee001803d0082 0x14aa38cc4af0939)) (q (w 0x1cbe001803d0082 0x12a39cc15f0751 0xc482475f8e12 0x1c600180708ecf) (w 0x27da3bdc003123d 0xc4dc477f8006 0x1e1600189ea8f03 0x1023c4c0030ff9))) (q (q (w 0xc57640418006 0xfe001803e8f4b 0xf2041c0030105 0xc03f403d8006) (w 0x206001808080ff 0x2d323d6c0031731 0xc05247af8006 0x1ece0018b36814b)) (q (w 0x20a23dbc0031575 0xc03947bb8006 0x1ce32a888c8007 0x4c00a80110f2d) (w 0x194c3d047c39042 0x1e861de8901065a 0x1f1e39b82df0dfd 0x1f2e01380250bd1)))) (q (q (q (w 0x4c00880150fd9 0x1a0c49a47cf905a 0x1f943e747d38dce 0x1f5e37389bf0fa6) (w 0x1aa23edc20d0c01 0x24fc09c82e385c6 0x2a1c47b87350dfe 0x28c0a782a70e26)) (q (w 0x12f436584c702e2 0x140410041718aaa 0xfac043868a8403 0xa6410144c7857a) (w 0xa6638287988407 0xd0a3ccc01901c1 0x18823efc34511da 0x1d240fe47e38c86))) (q (q (w 0x1a94186474980ee 0xbac35647ed8bce 0x1ff60f486028fe3 0x1b32173c70105cd) (w 0x862380c3c30cca 0x104c21a48019596 0x20862098436900b 0x209635583670685)) (q (w 0xeaa414c0fd0a55 0x8ec1a1482d828a 0x64c2d848ed8692 0x17fc11d8616920b) (w 0x133434b49078c0e 0xd9c53e49098982 0x19941e186c89223 0xd0c5928346923f))))) (q (q (q (q (w 0x256e20a8454925f 0x7924c7c64b1429 0x7244ca49b9836e 0x277e4ef850a93d7) (w 0x178a4fbc01901bd 0x198c34b49fb8b82 0x190c34b4a0f89d6 0x19d2528c4f11483)) (q (w 0x6a42f242998532 0x1d4c1634a6d8b8e 0x2eba38fc1ff0e3e 0xb541984a7b81de) (w 0x2a760db831a952f 0xd0255dc01701c5 0x6e40f24207840e 0x212620a88489597))) (q (q (w 0x2d0a56fc3d70681 0x70410c4ae58dd6 0x2bb61b9831a8383 0xc2a57cc585139d) (w 0x37a58bc0c9069e 0xd8c1a24b1d802e 0x2c2a592c2e901f2 0xd7c56f4b29877a)) (q (w 0x2cde16e833095bf 0x251a3d7c0130f5d 0x4c3c4494780be 0x1e2602f8011002a) (w 0x543c849e193c2 0x2cee02f80130022 0x27ba4dac5d11369 0x13544ad49ef816a)))) (q (q (q (w 0x4d6159813492b7 0x2f3a578c40715e1 0x17541094b4d86ce 0x257601c895c8427) (w 0x2bca19cc0950671 0x170c3f14af389be 0x2460488a888fc7 0x562544c03716c5)) (q (w 0xbf404641598d86 0x46e012811a96b7 0x232045c0250115 0x1a943e3408d8d86) (w 0x1a1404486868f8f 0x1a1e17a880c8d0b 0x562406c6471629 0x1b0c5ad415985fa))) (q (q (w 0x236110808c962b 0xd223d0c2dd0f41 0x443e7803f007a 0x17c2d38b050026) (w 0x1ebe02f87ae96b7 0x1341284b638576 0x2db60c3893696cb 0x11fc24084b1086d)) (q (w 0x2dce0d185bc96e3 0x1b6a5bfc2bd0d11 0x19f436c4b858cfe 0x19fc49a4b898b4a) (w 0x2e161f38b84926b 0x12a626784a90529 0x1eea039c0731115 0x22ea267c05f0022)))))) (q (q (q (q (q (w 0x2db436c4b8f9472 0x51a5c8c05f0dba 0x75c4364b93816a 0x2e66256849c972f) (w 0x2e8e44082dd10fd 0x148a5d5c3d9175d 0x8241264bb18a6e 0x82e10589fc978f)) (q (w 0x1fa4fec0551101 0xb7419a4bc981e2 0x3ec03f4335877a 0x2eae1ed8baa979b) (w 0x2f3e0fa81f903b5 0x21fa5eac2dd1691 0x111c2914bd786aa 0x2e4e0c08b9297b7))) (q (q (w 0xd225eec65d159d 0x18344a94bdf81fa 0x135420a849a92a7 0x176415a826c97c3) (w 0x1e1a5f1c6370c76 0x17c0098011002a 0x18dc15b826c97cb 0x14dc4c0426d8c7a)) (q (w 0x2f9e15d82189303 0x2fa635586031266 0x40211bc18b046d 0x57c5c94beb815e) (w 0x13642b2896917db 0x180c5b6860092d3 0x2ea2300c05f068a 0x4025b6c05f002a)))) (q (q (q (w 0x2ea6291852b0a7a 0x2fbe02f87670c71 0x25e06b8375012d 0x1e125f8c28f0645) (w 0x2d8c1a4478580be 0x2c143f34bf38db6 0x17c2d385a50026 0x169c2d2801097eb)) (q (w 0x25ea5fac05f17ea 0xc824bdc05f002a 0x2fe63608bf7851e 0x29525fdc5330a35) (w 0x1043024a5586da 0x1ebc00880150026 0xa0c1844bfd80be 0x23ea5ffc1d91286))) (q (q (w 0x199a600c4fd09fe 0x199e1d583a50306 0x1c23b3c05f0ecd 0x17c49b407180be) (w 0x14602f8050926f 0x1dea027c05f009d 0x17c4fc477b80be 0x1dfe02f877e93f3)) (q (w 0x2c123c0c05f0f01 0x17c00a4b0580be 0x4602f8010802b 0x1eb2009c05f0025) (w 0x17c05247ad80be 0x1ece02f87b2814b 0x1eea3dbc05f0f6d 0x17c00147bb80be))))) (q (q (q (q (w 0x28602f80a08007 0x284202fc05f0841 0x60c0a44421890e 0x198c2c64c038756) (w 0x301637887b28b1b 0x148a075c28f01d5 0x153430a4c078a62 0xd12261c4c30e52)) (q (w 0x35c18e4c09841e 0x30361ed86da9817 0x1c2607c3691341 0xfe41fd82cf02c6) (w 0xaac04d4c118702 0x12e414680710e72 0xbe42b381489827 0xea41d28ab702f2))) (q (q (w 0x58c1c180710512 0x1bc460983fd07f2 0xbb43d14c138972 0x1944384c1585de) (w 0x305e4538897118e 0x133a60ccb050a55 0x181260dc6810d06 0xa2c04d4c1d8c1a)) (q (w 0x2a4e1ae8a92983f 0x30861ae8045021d 0xc6c070806b03c9 0x17542e9803c9847) (w 0x309e0b280e0984b 0x2ff43c485f50a55 0x4c3408a769853 0x102615c2150baa)))) (q (q (q (w 0x30b622884530022 0x29f6174836114f9 0x1c42617c5fd0a55 0x19e426747418e82) (w 0x2fc0454c318cf6 0x30d60098c2c9867 0xd7c1e984cf0689 0x30de1ea894705d2)) (q (w 0x30e600880150f45 0x30d261dc6011221 0x30d622983d507a6 0x30f607f83d50691) (w 0xf2016c3e90059 0x2f7c60d8c251662 0x306a016c02d0692 0x11440204c1b81fe))) (q (q (w 0x542268c18987f 0x183422288ee9833 0x146c40880de9883 0x310e2978bda81bf) (w 0x311607c8369068d 0x181a3ddc7bb1851 0x20c2e98c19067e 0x1b4c6158c2d0f76)) (q (w 0x14aa369c3e707d2 0x1b8460d8a37187e 0x17f45ef46d38da6 0x17f641482f50dc2) (w 0x17f41f383e91859 0x27a21f4c0171052 0x1e7a1f4c3e90da6 0x30ac5d78b6d01de))))))) (q (q (q (q (q (q (w 0x169c3418677160a 0x17f650f83e90b4a 0xbd400883e717e5 0x16942d385fd01fa) (w 0x85c5ef43e787d2 0x84a2fec2f50022 0x85c1a4802d0a42 0xbcc61f8606805b)) (q (w 0x17f410b802d0d56 0x1e22016c5a70b4a 0x1b440168b5b0d56 0x169c2d283e70daa) (w 0xbcc2dd402d87d2 0x281423e421385ea 0xf9e15c82188693 0x2d121f4c44b1839))) (q (q (w 0x36c5fd41338266 0x1b460f183228bfb 0x26f2369c0db0f0a 0x2f1a36ac5d10cee) (w 0x302c03847bb83be 0x27a660a83209053 0x69250fc2eb0641 0x2c161fc83fd06d2)) (q (w 0x164c5a2c0131871 0x5d40884b5b8b2e 0x23da088c1930b62 0x246c5e3c3b90776) (w 0x195c4da879097bf 0x2492172c2e50cba 0x3bc438492585aa 0x302e2e185e697e7)))) (q (q (q (w 0xc6c190837901c1 0x30662ea86ac982b 0x148a60dc2cf0521 0xdd45894c1d88e2) (w 0x11c423385229627 0x30a61af831a88cf 0x1954615c5c914b9 0x311e2e485ee9873)) (q (w 0x30a406e81e100e1 0x2344474c4985e6 0xaf415a86389897 0x313e34988e8989b) (w 0x11be23784b10871 0x31461db86cb189d 0x272629c2e90639 0xd44448409d8c16))) (q (q (w 0x2e5c4404c559146 0x316661f852698af 0x2242000c0010f61 0x312c43d4b9b9736) (w 0x1e22625c8b111d6 0x2c245f14c5b8d16 0x60c0a34b09857a 0x15f46284be382be)) (q (w 0x1bc42734c518b3e 0x317e378895898bb 0x645f18c510ac9 0x2f8e20d8a0509f2) (w 0x21c0c186250ac9 0x2f8e2b48be28c4b 0x31462948b930ac9 0x148a1f5c08907d5))))) (q (q (q (q (w 0x144c6284c618a26 0x12d421c84ab0ad6 0x12ae25a8391183a 0x133c21b894b0869) (w 0x157c2ce8b09002a 0x12d41c884ab0316 0x137c00a44ab97c6 0x2dce3768b728ad7)) (q (w 0x1b625f1c2e91851 0x21c1f54c29857a 0x318e0b2832087d7 0xc8418d836301c1) (w 0x233458a888498cb 0xbbc3d24c67914e 0x16740094c6985da 0x5415e860698d7))) (q (q (w 0x31b60c5859d128e 0x382637c0551165 0x31c618d832305de 0x148a639c187099d) (w 0xbdc3d24c758b3e 0x189263bc6ad05f2 0x15a427c46258316 0x31ee133863c98f3)) (q (w 0x1382636cc6d0a45 0x1a141e680150b3a 0x12ac3128c6d18ea 0x31e4209840f0822) (w 0x12d421c847108de 0x15940c5856a8c4b 0x18f462688f50742 0x18421d0c4130822)))) (q (q (q (w 0x1894289843318da 0x31e41d08413081e 0x23821d0c9ff0956 0x225a255c65d0cae) (w 0x844267456b877a 0x8461a18341007a 0xf2312c90b1745 0x149c35680fd0bb2)) (q (w 0xfe41ba86b691eb 0xbb460c490b87fa 0x31b60f1831a9747 0x13a263ac0850d19) (w 0x2a0444e4c7d833e 0x215263fc65d115a 0x18f2640c35106b6 0xf2641c637056e))) (q (q (w 0xb744504c85815e 0x1d063a081da990f 0xfe41fe837f156d 0x322e064850e9913) (w 0xe641cb829f04b9 0x1a7c13f86968733 0xba41b0831a84ff 0xf401f800c991b)) (q (w 0x9841658290991f 0x31fe63f86c69923 0x223205ac0b50079 0x22ba649c8af162a) (w 0x1152574cae91476 0x2a242f8445589b6 0x84e10986ac9513 0x38207ac0f5099d)))))) (q (q (q (q (q (w 0xdf6190831b06fa 0xd0264ac1bd03c9 0x320c3464c97842e 0xbac5894c998c6e) (w 0x20c03f8c5a9937 0x8d415f4c9d8102 0x228c16a894e846b 0x136c26f8606993f)) (q (w 0x328e17b86ac9943 0xbe43564ca58baa 0x2b3617b8acc994f 0x8d612f82350521) (w 0x32a644281d710e1 0x32ae15982b70c0d 0x21e2282c6430a09 0x2232656cae314b2))) (q (q (w 0x1a2a656ccad15c6 0x168400a4caf89be 0x157c6418cb18b3a 0xfe2659cc790826) (w 0xb3c5ecc3fd17b2 0x15f404c8c4e996b 0x1b1c3298b00996f 0x32dc2be8c4f15d2)) (q (w 0x24c4209840f0836 0x15843bd8c791962 0x2c06659859f0742 0x14a263cc4b50871) (w 0x148a659c041007a 0x144c58084b50722 0x541648234996f 0x50c309868509c2)))) (q (q (q (w 0x20841c883a118f6 0x2c042b2877b08de 0x32dc50284b5086e 0x10e4238839118a2) (w 0x281425a8b010ade 0x2c041d08337196e 0x307421c423593fe 0x318425a83911602)) (q (w 0xb2625a83911602 0xaa1d0c901112d 0x14aa015c015099e 0x444bd443792b6) (w 0x13861ba882888df 0x3262342c4430831 0x126420c863709ba 0x20a617c882c9043))) (q (q (w 0x20b61cf84930ac9 0x224a4bdc4ab0d91 0x214a502c86d06a6 0x225a580c35906ba) (w 0x225260ec88506a2 0x1492630c88306a2 0xc8a235c52b08d6 0x32de1a58afb01ae)) (q (w 0x10ba65ccc370685 0xd7c1a04cbb8ed6 0x103421f4cbd85d2 0x131440a440d8992) (w 0x3062c380c0997f 0x8d2565c2871595 0x17c211ac41b14ce 0x2ab2533c039006e))))) (q (q (q (q (w 0x8420f9c1f30ce6 0x111c2218c370d0e 0x17b2108c35f05d2 0x445b644bf897e) (w 0x330619486a896db 0x1a162eb84990d09 0x330e1bf81a30801 0x33160ee82650521)) (q (w 0x2bb60f182eb15d9 0x99c4148cc50fcd 0x142c0658a26998f 0xbcc1034a278a22) (w 0x1c143bb840c840f 0x22ac16b88889993 0x81c3438c8e9997 0x29365268ca6991f))) (q (q (w 0x33361b981e3048d 0x1aa2667c01701c1 0x5441f461d8c3a 0x33461088522907f) (w 0x2d42669c2b5074d 0xbdc1d54b518316 0x2714265843e99ab 0x146a0f7c1ef1076)) (q (w 0xb5430e44cb8a5e 0x335e5608c689077 0x288a0b0c1610639 0x79c1234a2386a2) (w 0xa8c0d8874899b3 0x31a23a4c6c90d52 0x14f42fe8b130866 0x31a620686a88bfb)))) (q (q (q (w 0x32445f18cc5043d 0x1afc0f182cf199a 0x336e02680a50ef6 0x1dec2b781e318e1) (w 0x336c66ec3730ad2 0xa4266dc6130c22 0xae415983f90d7e 0x2f8c18d82ed043e)) (q (w 0x1dec0f182cf199a 0x33740268cdf86e6 0x2282670c6110c26 0x33964588ce39202) (w 0x29a2673c4d90d19 0x8d62e0865d046a 0x29a632e869709c6 0x20a674c6a70a19))) (q (q (w 0x13442b28c51028a 0x8d421d84a9052a 0x79c31d4ceb9392 0x12a414a824709a6) (w 0xb3c4e1823503d2 0x33842b6877b0c9e 0x18442b3837f009a 0xfcc47641e78c26)) (q (w 0x184429e81e68c77 0x236c3218a6883cf 0x12ec14b8a7291db 0x138c14a869f0b5e) (w 0x20dc53389c3046a 0x8842b6877b04e2 0x14f4476865d0b82 0x184c3088567009a)))))))) (q (q (q (q (q (q (q (w 0xd4430e41e783ce 0x32445a681c9113a 0x267c35186a71676 0x2ec058819b0a1a) (w 0x1e44079812b025a 0x1dec46382cf198a 0xb24342837f0ad2 0x15bc3b34235809a)) (q (w 0x8d629e82350f23 0x23b60e48ab50521 0x1dec534c2cf151a 0x33b61db897a94e7) (w 0x1dec35f82cf07f2 0x2384255837f14e6 0x33840f3888b046a 0x338a0f3c6130c22))) (q (q (w 0x66c4cf8011169a 0x3cc095812d1542 0x331466387e71162 0x1342b4877b059e) (w 0x1a1429e865d06fe 0x238c3098ce10592 0x8d63c8861103ce 0xb3c66385d71041)) (q (w 0x6fc10f499f8ef6 0x91c5b48aa18566 0x2a0c0e4857d0522 0x190c026853d1286) (w 0x18441bf877b059e 0x8d447388e30c26 0xb3c1fc4cc783ce 0xedc671c77b0d7e)))) (q (q (q (w 0x8d44738cc7018a 0x184c1bf81e711c6 0x8d6133882883cf 0x331e440835b10ad) (w 0x324407d8497099d 0x11b4121852918a2 0x15bc659823519d6 0x184416486850ace)) (q (w 0x184c3bd82cf198a 0x90c23d40fb8ada 0x2e400885211922 0xa5464c86ab0f4a) (w 0x16742b0855f0b42 0x15bc072856701f6 0x1a142b48ce103ce 0xb3c66286110592))) (q (q (w 0x3ee2b686130ef6 0x1e6c0e4835b00cd 0x71411a82910f2e 0x90e1678cc504ce) (w 0x1e3c4808cc90e91 0x132444488810b0e 0x1b240bb870488db 0x10bc5be891b03ee)) (q (w 0x10fc3b987770ed6 0x250c2f38649080a 0x1704533896508ae 0x132432e88371386) (w 0x7ec06047499392 0x226a3cbc8ab1126 0x1e5c3c789010182 0xe8445340c18cba))))) (q (q (q (q (w 0x74412383670182 0x132423687490392 0x299c4b284570442 0x197441b89c90b82) (w 0x90c36389c303d2 0xb3c07d84770cba 0x338430886130d0a 0x159c2b482c903ce)) (q (w 0x18da060c77b04e2 0x3ee254829509a6 0x90e133890d0485 0x44a1d0c46d0d8d) (w 0x1c2450a804b032a 0x14442848645085a 0x23640648a13003e 0x1dec2b388c704e2))) (q (q (w 0x1f5440788410ad2 0x11b6445886106b6 0x115c0f380c119c2 0x30630982210c22) (w 0x103223bca691119 0x7c28480990ee6 0x1d261ad80c91426 0x29b4212829d00d1)) (q (w 0x24e454180c516fa 0x1d2443186430d26 0x20dc53389c91386 0x11dc0e2806992ca) (w 0xe844e1429d8956 0xe8641387f31392 0x10245d984a31975 0x253c4b58697141e)))) (q (q (q (w 0x229c32182d70d26 0x231440188351192 0x88414e83a100d2 0x29cc470429d8956) (w 0x15a43bd8567053a 0x338430884570c26 0x304255862f03ce 0xa7637986c08183)) (q (w 0x2054101874b12b9 0x272404c80c5019a 0x277c50e87e30d32 0x209c444888d110a) (w 0x288448b40c58956 0x283c4b58bb308c2 0x7141ad88a70d26 0x200c41a87c91192))) (q (q (w 0x31403488c510b6 0x193c317846d0956 0x15a43bd856704e2 0x30432082210aa2) (w 0x184422b8ce103ce 0x158405c40698c26 0x1f9c17a80fd08d6 0x22c448088a10d0a)) (q (w 0x394167899f198a 0x1844309877b0ade 0xb24471865d19c2 0x178a05cc1e700d2) (w 0x2e2060c9430236 0x170406040b98ad2 0x2e63c880b88183 0x239c471865d11d9)))))) (q (q (q (q (q (w 0x190c47185c10bca 0x184c3bd82cf11ce 0x1d6205cc0690172 0xea467240c58eb6) (w 0xedc6718c8906ce 0xa2414686bf0d92 0x159c471865d0ef6 0x1a630980690172)) (q (w 0x46a05cc649144d 0x24343d140e58186 0x18720f3c267046a 0x224416b88cd0b82) (w 0x7442f08a26846b 0x2d4c0608649046a 0x2df440d87e1109a 0x18ea11ac891119a))) (q (q (w 0x14f407c8a550726 0x23da1c9c04d0d0a 0xe86330868f094e 0xb2411a839318a9) (w 0x33140f388b3014a 0x23943bd8271059e 0x19142f0850e846b 0x184a1c9c01f061a)) (q (w 0x1a44758611046a 0x288450a423599b6 0x90c322842d1166 0x1dec509851104e2) (w 0x7c40d87e1109a 0x219c1ad88cd0192 0xe4c50a42439122 0x8d412143938c92)))) (q (q (q (w 0x1a466d88eb0c26 0xa5c34c42358ad2 0x8d2121c661155a 0x2df40ed42358f22) (w 0x1d4c3aa890f0e7e 0x109413d82c70352 0x90c62786991096 0x190c40d87e1151a)) (q (w 0x23320edc8e90caa 0x88411a81db0ad2 0x1a603488e50c26 0x1b620edc0f30079) (w 0x11ac21b42358b3e 0x167c0c381830aca 0x11b616783f688c3 0xc7223bc1830dc1))) (q (q (w 0x77c19144a786e6 0x314163463b86e6 0x5f40c3812c818b 0x24dc4b484ce8dc3) (w 0x1b7415e846108d6 0x1d262e48ae68e7f 0x1a223aac4dd12d1 0x32323c8c087010a)) (q (w 0x1e6e3bd879783c6 0x1a23eac5c11115 0x284c42a47e7953e 0x1cfa413c89710fe) (w 0x184403487e70dce 0x124c0a385648e7f 0x12720a3c0870032 0x1bb436c449389b2))))) (q (q (q (q (w 0xf641ed846e8fcf 0x39606580e488df 0x2dfa41acbed0ac9 0xd3444747558eaa) (w 0x1b643aa86dc906f 0x148c4ad88348eab 0x23b629b89af1083 0x4022b5c56b114d)) (q (w 0x7244a2495d8032 0x25a62158ae292cb 0xc6a420c8410a49 0x2302381c70312ca) (w 0xaa4b2c8cd0856 0x1b642308b89057a 0x210435886dd0eaa 0x2adc1fb44618c1e))) (q (q (w 0x12ac32a88e8933f 0x283e0438c74935f 0x38252ac2b9043d 0xa3c5f8831b0166) (w 0x15bc3bd84c314d3 0x29ce4ff86f106ee 0x1cfa24ec56d0939 0x48c5f84a8394e6)) (q (w 0x337466f877b0e52 0x48e1bd89ff0de2 0x142a394c73f1506 0x2a0e2158ad30d4e) (w 0x229c43688a510ae 0x2924fec05513fa 0x1544564ad38de2 0x1ab42ec849c95cf)))) (q (q (q (w 0x105426a804105e6 0x14ec07e88350a46 0x127639f861508d6 0x338c20083d50349) (w 0x15bc1b789ff059e 0x21043588bed8ef6 0x1cfc24e860f0cde 0x1cfc24e860f11da)) (q (w 0x210429f89fc893b 0x1c62337c73f0e52 0x13544ff86f1014a 0x14ec41a8523082a) (w 0x11ae39f866f08d6 0x10041f5817d128d 0xa3c67182470cdf 0x1443bd89ff059e))) (q (q (w 0x210435986b10a7e 0x127439f846b0c1e 0xa3c360446b8ace 0x15340d2449d8ef6) (w 0x13e2358c6b90802 0xe0c027847b028e 0x1dec14686b10d66 0x2941ed8b7f09a6)) (q (w 0x4644ff89f90ade 0x11ac39f86e30dba 0x190c44640a58c2a 0x294230846a828f) (w 0x2962b485670e7e 0xc72230ca491181 0xb4c353846b9252 0x2c40ae80e08d63))))))) (q (q (w 0x61c21b85648d67 0xae29d802b0306 0xaa1c2c3850d79 0x1d5436e8b890cfe) (w 0x29437586b50db2 0x338c33782488057 0x27fc146828f0702 0x14ec4fe44378ef6)) (q (w 0xac05284370d6a 0xac5218a728057 0x159c4af84e7014a 0x12bc328402b814a) (w 0x10de31786a8814b 0x23644708a511175 0xae378802a8cdf 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10201006085),(1,1013432523383169186),(4,15089733908562725355524),(5,1153058409308496073),(6,855784545857093782),(7,1148518521636176022),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,954869784503271508),(15,30789882634260),(16,100063678734341),(20,9408713264989821378611),(21,9187514498682141180090),(22,9408879909723188822070),(23,8818399453978650075290),(24,106664775925906),(29,106663500726409),(30,106663500767378),(31,106663836401810),(32,109414427410578),(35,145138219417609),(36,145140366901257),(37,145140367032329),(39,11275534473),(40,13423018121),(41,4899495972),(42,1144037462735388731),(46,15089778950057228369924),(47,17114579143),(48,15168135351),(49,6577037348),(50,127006143865001),(51,382836758209134617),(52,1144050660432199899),(54,15906717853),(56,13691617436),(57,1053968768722395188),(59,14942214005766452543494),(60,17946667219472375166415629777144692740),(61,959367887847833747),(62,127008492921033),(63,106663500832914),(64,106664373272722),(65,113812473921682),(69,188186834760201105790816354310),(70,810717755874910249),(71,14315105791298295660616),(72,23575750731575332442406918),(75,815246101829623961),(76,128658296528990),(77,97318457409704),(78,5050909321196418182810300444950690),(80,1925345),(82,130307833028780),(90,106663500800151),(92,2210993117158405077354568799535108),(96,267426181461682414784704806918),(98,1490718417781882920),(102,8523620431),(111,7969952814327376576658),(112,954848893111279762),(113,954862087519248530),(114,25692219556204164505796614),(117,15906717861),(118,1252017190694215698),(119,7181082665),(122,927842140230459543),(125,8707921672963188465868),(128,819742003801809042),(131,1148594558451811162241908863297452767048679428),(136,436879952261095432),(140,140204444598494),(141,210470662604424519479910858758),(142,140204444418232),(145,1121522765750771881),(146,22971841336687916407193604),(147,4685725226541284319257),(152,6899883994126542921810),(153,15121510078609214046209153087049875460),(154,102266125508775),(163,128654940938292),(166,314465787518850522659967598598),(172,1008898684031033397),(173,1153025970560802971),(176,828761849185181853),(183,1270064574820999191),(184,172881887341050088670237030047452584001540),(185,10140227016895845920811819837317568344313110331398),(203,124801952571430),(204,9445588750835305996448),(210,1008894837821505688),(215,10847144907794861588519),(221,1013431976446263456),(224,819753550150434983),(226,116560783286356),(227,140204444467387),(229,16711950489),(237,106663500783767),(242,94569275629730),(243,628944875251286548547894526078),(245,65289853013548929068187684),(247,12027741046407094935587),(249,69825900961833),(254,10846928735012546469922),(255,10847144907794660253730),(256,14647124667723489001476),(257,8523227183),(258,70124486727690471777525896),(259,855785096552456355),(261,855784546461147305),(264,905332938790838430),(265,124259109716151),(268,819750800968704162),(269,1035923583082487970),(270,1035927981128999074),(271,1035927981531652258),(276,33551491807343808140673030),(282,140754603065563),(283,122608097312927),(288,1040455772025438319),(289,7248601135),(290,1058450378587521197),(293,382836208453361689),(310,71335294344902343740719266),(313,1342104578082299938),(316,1053942371987136553),(319,7382630445),(330,123159329751244),(332,2555858464789129534723152861593606),(334,1933537),(336,1053954476615459010),(340,17114603703),(353,1153061708312830135),(355,1369121227842879528),(356,129758010237125),(360,571987942693027871),(369,53881573171235),(370,873787397950660719),(371,1338782651207984607975840436764676),(387,237713202851774099552966148102),(391,382838407476576285),(392,16711950520),(396,1153045212417163423),(399,554663031731783739946193559688),(405,8523489359),(410,571989591960371222),(411,17114579134),(412,14462675240287337824262),(413,270248416993779748),(420,70125519893996081396629640),(446,75263454505747319071408274),(450,9445854489604351402137),(454,810733705035440277),(456,128106796474565),(457,148377236160930559363034910613588678852612),(460,737844302162181460226912567322),(464,970578542513086573642361470982),(465,71335294326897291684176051),(470,1121523315305283753),(483,193137688850243785514731831302),(496,69825498669129),(499,860287595661549730),(500,1071983718397452454),(501,1144028117624897718),(503,9187293798107989688468),(517,45084607799346),(518,1468225710895726663),(523,3252549),(526,127008694321353),(528,145655974592827369775372087065332959723524),(531,8597038523444263968928),(535,11953868503918762827842),(538,112163609419970),(539,128658296160306),(540,116561924391109),(543,1468216364308684866),(544,1468229558850871362),(551,69823804943418487947124798),(554,1035950523265114306),(559,1071985919501590726),(560,1144024264971296850),(563,128108004450501),(565,828761849184559186),(566,855785095881367712),(567,1148554258247311480),(571,1148548761762652315),(583,1148547113099509926),(585,1076488967493869762),(590,17181663397),(595,99517749076116),(596,15034097867),(597,128658296529007),(606,51683154108442),(607,495452590436917327),(609,9445854488502490955929),(611,9372022478411073536182),(613,117111478845588),(615,113261375897751),(624,918833841732681881),(627,17181909145),(628,65289410679062857581273236),(630,136904701624521),(633,495452590437032015),(635,819753549076562071),(636,14228693186),(642,69826169806921),(644,14499523693536048365572),(677,8781695141206178521257),(684,65289853013548929068187689),(685,1121513418224058514),(686,60479649685552),(693,7822257256847622438975),(710,8523571279),(730,69825498570814),(732,481941790480883767),(733,117111008805010),(738,544968543952085028),(743,58829979541554),(749,17114603679),(750,59929088639026),(763,76775608138658059206213848),(766,117111478722713),(768,574474002033287802400930152614),(781,1035951068121260128),(782,3615944675205281366052),(783,90069069184355891866329122),(786,102266796671027),(787,14351918195407746891782),(791,15705358435),(792,8781713157803174486186),(794,122059079803039),(797,99517145047188),(802,14351949740946371952644),(819,981887535050735762),(822,423388398255300637),(823,8634112177569090355302),(834,1058466322445795523),(835,104465954168979),(841,876612),(846,91882421060840776687517736),(856,101167217156147),(857,116558635663509),(859,123156108132504),(861,5704925251),(872,828761848849703060),(873,959367887847760025),(874,1148547113166889161),(875,4464494904794943995929),(880,7969853728537095381128),(891,572015983460802601),(892,7181492294),(893,481941791085076530),(894,46734143701000),(895,14647012050793696116740),(896,69825297047599),(897,6789217024539443740745),(898,15089787958356128956422),(901,3252489),(902,1117020814183030952),(903,1153058409508847640),(904,14610163604140780027908),(905,14794640053176776130566),(906,14942204997467551956996),(907,59379332751380),(909,14966317163),(910,12818833511),(911,30829416388282042290593826),(912,3186987),(913,102816686710948),(914,15772082339),(915,46734411997225),(918,7181344841),(919,122058811130002),(920,3186971),(921,3219739),(923,53881774465043),(924,104466155389085),(925,136904701452441),(928,1541591888941272553707278082113540),(929,3219755),(931,1071985919434211494),(932,59380809392202),(933,3219787),(934,3468397758507691499571),(938,77380661348782630594371770),(941,3318091),(943,215509111209993),(946,1071984270165958695),(947,15906726044),(949,3219781),(950,240184850066509599230654464004),(952,2679089),(954,3252551),(956,2711877),(957,1794220),(959,15906644140),(960,1843372),(962,1745068),(963,873800593164091450),(964,8781690634858308944030),(965,8523224525002509672598),(967,8523309103),(968,131407344877727),(971,100617462063273),(972,954870333856481429),(973,120408805646505),(974,900826588974825544),(975,1053948976305422442),(976,69823804902848700724215863),(977,1144020968852832382),(978,118760276246674),(979,12550856858),(980,16040058974),(981,140754200363221),(982,69823546580903520151781526),(983,113261375971486),(985,17181794517),(986,13422567431),(987,17181794460),(989,70126220762172394527023240),(991,53881573122067),(993,927837191354384408),(994,1153061707843354831),(995,119989023840512291612180484),(997,884741),(999,927841590474686518),(1001,17114652847),(1002,126455917600820),(1003,140203236180022),(1005,8781695141208057569449),(1007,69520023853916902279889046),(1009,7382851658),(1010,17181958303),(1011,140203706294494),(1012,1008912980031717472),(1014,306275564543836180),(1016,15168135349),(1018,1071985919098699949),(1020,981894676439875674),(1022,1044962122311188519),(1024,7010605021207184343207),(1026,124808261599429),(1028,74962182506741867878875302),(1030,7181082669),(1032,118761551593629),(1034,12175256455500821782597),(1036,12349513891),(1038,1053968771675185248),(1039,8486506695383976550550),(1040,628944875251336109587359629507),(1041,11216115846105631408168),(1042,1022421581300048022),(1043,7822239241351279034422),(1044,120409073991827),(1045,136353737015386),(1046,67103463594868542048526515),(1047,140754602614943),(1049,1153038616017846344),(1050,999919527357005975),(1051,9150395774467387613225),(1052,7969822186296669437973),(1053,3615944675205415608356),(1055,1008919577906888800),(1057,110513200767071),(1059,140754199847065),(1060,589330490434425815846331203746),(1061,7181492262),(1063,50033483751449),(1143,8560329690579088072873),(1144,118760544854169),(1145,65288746528717261354745992),(1146,8670942601027673055410),(1147,14462598659850004201478),(1148,1582191371073917402547305542893572),(1149,2089281327771555914135819929124868),(1150,1008922878186094661),(1151,270246767524782099),(1152,69826370822199),(1153,104466155479194),(1154,53332622434329),(1155,74962182506741866738270393),(1156,7248535631),(1157,9445741876521574203550),(1158,1062978719374139562),(1159,14351864145614343290884),(1160,1040435979809603753),(1161,252231819058339862),(1162,188181697009966716149051817988),(1163,14499483139698522718212),(1164,9371981917425580884038),(1165,14499438098204019703812),(1166,69825498406943),(1167,8523276335),(1168,6510329929),(1169,15772475570),(1170,3800308533151081603113),(1171,140754200305848),(1173,69825498374175),(1174,8264952076524132671509),(1175,69520245219352135603650710),(1176,855786745283059866),(1177,1071984270166769859),(1178,140754603040943),(1179,131404995747998),(1180,7382851626),(1181,842270997188960350),(1182,136904097570966),(1183,1769969080590188548),(1184,53882177364018),(1185,7248601124),(1186,53881774612516),(1187,113262516822174),(1188,2089196),(1189,117111478861974),(1190,6107602949),(1191,58830784970802),(1192,30789547139077),(1193,1040455772226789542),(1194,8302007703607811686536),(1195,127007888842902),(1196,140754200232119),(1197,126457461932231),(1198,878301993499820183),(1199,140754200363191),(1200,3252519),(1201,59380540809289),(1202,1144030867007455301),(1203,1884165),(1204,59380809244745),(1205,8523669566),(1206,53332018798600),(1207,14496743495),(1208,16711876792),(1209,16040058942),(1210,1040432131384615062),(1211,8560118007651766665352),(1212,1058467972921188506),(1213,128658296528958),(1214,120409812099222),(1215,127007083143318),(1216,140204444491926),(1217,140202833780886),(1218,104465887043734),(1219,69825498669118),(1220,140200283381914),(1221,140204444549304),(1222,252231819259576340),(1223,14315164335341316472836),(1224,140754200363209),(1225,140754200363189),(1226,5704851492),(1227,1053965466630742112),(1228,140754200207544),(1229,136904768757976),(1230,140754200354985),(1231,8264997130117961703576),(1232,102816686727318),(1233,1153025970493890720),(1234,15772180658),(1235,1058450378587480218),(1236,8523472958),(1237,1040453574210429078),(1238,140754200207541),(1239,1144042963648503911),(1240,14966317166),(1241,140754200232117),(1242,127008827916394),(1243,100617260621977),(1244,94569275646117),(1245,69825901084719),(1246,1071984270166999241),(1247,140754603008207),(1248,131403519197352),(1249,8523669542),(1250,6912786470),(1251,7382818886),(1252,8523669574),(1253,6107602964),(1254,752131926848208904),(1255,69825901346895),(1256,8523669598),(1257,499930348655099951),(1258,8080529691030267969683),(1259,122602056712224),(1260,102816686727321),(1261,1035941177416278213),(1262,252230718942658568),(1263,7248453700),(1264,71939646596776409353797790),(1265,53332622778400),(1266,855785096015585440),(1267,129208119943349),(1268,9371819787288971477118),(1269,11073658953),(1270,1144051209113419860),(1271,100065961246871),(1272,12550856857),(1273,136903761068104),(1274,1044962120432017571),(1275,878300893853974677),(1277,7248601156),(1278,628941247625191908327524991128),(1279,2040044),(1280,12818833518),(1281,17114603710),(1282,6863008542919232012345),(1283,59380205264969),(1284,8523096095),(1285,59380138057776),(1286,14966071328),(1287,139654017630367),(1288,1582216129875072045039775274549252),(1289,46734747541529),(1290,14315015698961427202052),(1291,91816603738210),(1292,14966071369),(1293,14899789847),(1294,7181344845),(1295,102816485245076),(1296,265743167897444377),(1297,544969643463712790),(1298,136903493410975),(1299,1724193003750057850334886584434692),(1300,140754602959038),(1301,9999917124),(1302,70730351788226115544768659),(1303,60480388079689),(1304,17114800281),(1305,1053968769662468258),(1306,7248633892),(1307,1040435979809480854),(1308,53332018798662),(1309,8523702366),(1310,571990141984759834),(1311,8781690634857772146851),(1312,7382851664),(1313,1153058409375244457),(1314,140754602025055),(1315,12818833502),(1316,5704925257),(1317,252230719546662932),(1318,128658297020563),(1319,53881573138485),(1320,60480320970825),(1321,60480052191267),(1322,1035932929870848162),(1323,151098332143503642042877495923767377002502),(1324,59378191736873),(1325,752135226389880882),(1326,495452590436704297),(1327,60480052191273),(1328,3136198723250170396697),(1329,1148547113099706558),(1330,2097261),(1331,6913015815),(1332,71636677060415880300822680),(1333,140754199945369),(1334,7248076835),(1335,59380540547113),(1336,30789882683399),(1337,9187514497032403722408),(1338,1067481766225600674),(1339,1071983720075485350),(1340,140204444418229),(1341,7600869301969377648681),(1342,1040435979809628329),(1343,17114579127),(1344,69825297080375),(1345,382846104058011673),(1346,65289410679062857581273238),(1347,14610172612439680614406),(1348,17115798315011754492855523434821713924),(1349,102816485245081),(1350,876580),(1351,6107603017),(1352,15168086163),(1353,4464440851153048338457),(1354,6912884786),(1355,252231819259592726),(1356,1927017100693637863179502787624964),(1357,1121524415756566713),(1358,828761849185231011),(1359,17114710238),(1360,126456052408487),(1361,855780697566347417),(1362,5704851476),(1363,1153061708111864030),(1364,9777125665127778091014),(1365,6510157856),(1366,7382818854),(1367,9445854480807251869865),(1368,8670987641972017627331),(1369,136902688047273),(1370,11476516971),(1371,123156108107928),(1372,13355704423),(1373,954862087989067925),(1374,1071984270166999111),(1375,104466155479210),(1376,122060287844547),(1377,14497136735),(1378,252230719546728493),(1379,58829979689010),(1380,118760746279062),(1381,11476992165),(1382,129205368479907),(1383,69826371133531),(1384,104465954111521),(1385,16712032475),(1386,15168086179),(1387,15772065955),(1388,128657088421972),(1389,252231819058356271),(1390,1071985919501590729),(1391,1148518522441580710),(1392,9371954918371161129135),(1393,7248633924),(1394,140204444393625),(1395,76775276056711442180931686),(1396,1053944579600932958),(1397,5503361059),(1398,102816485318825),(1399,1017936125225369795),(1400,1459212463790161989),(1401,8670987650768714547362),(1402,9372062984418836283486),(1403,1008928922883293336),(1404,69825901371471),(1405,819747501359702073),(1406,959367887847833757),(1407,486421748863377444),(1408,810731503931039785),(1409,8560293671679284551816),(1410,77379517452465835387109532),(1411,69825901060151),(1412,8707921659766834151599),(1413,279255616248537126),(1414,819754099503210553),(1415,69826169495607),(1416,71637488730665922738798746),(1417,117110136520857),(1418,92367500042293),(1419,3136216738748392947737),(1420,126458065084500),(1421,5704925261),(1422,810737553594581141),(1423,3505160627971728752671),(1424,188180185373013794954013704196),(1425,124258572878019),(1426,100617462005913),(1427,9445809430516186079392),(1428,571989592027619366),(1429,53881573171253),(1430,1148549311249539162),(1431,7382769741),(1432,1071983720075387046),(1433,981897980142665818),(1434,581901641568073349944506171554),(1435,265743168031735830),(1436,1724175665335251888982071854546948),(1437,1035941175671111782),(1438,1153058409308397769),(1439,53331213467656),(1440,360328106927792153),(1441,140754200207513),(1442,1144027566728003710),(1443,1153061708111863998),(1444,7181320242),(1445,1153057858343862378),(1446,100617059377302),(1447,21103076649220553042591711637287256068),(1448,140752455073951),(1449,382838407678042141),(1450,60478508621865),(1451,69826169806939),(1452,571989592027619350),(1453,1144038015376932990),(1454,127007083389081),(1455,855785096552530073),(1456,628943666177924526870420431049),(1457,131405465313438),(1458,70125113957525223174865049),(1459,53882177216562),(1460,122060287697049),(1461,122060086370457),(1462,927837192025522216),(1463,46734143561753),(1464,70125667485961969869537416),(1465,9408852909568317587609),(1466,8523702334),(1467,140754200355017),(1468,59379332751396),(1469,16712007864),(1470,5704687635),(1471,1076488969238724799),(1472,16712007833),(1473,115708965801159593283899495581450191814660),(1474,1153061708111470767),(1475,14124629597067598885097520321049706500),(1476,140754603040975),(1477,136355146301539),(1478,46734747705364),(1479,8486403049913471115334),(1480,1153061707239186583),(1481,102265051635863),(1482,1117021358972141679),(1483,837761893560393765),(1484,128656686538946),(1485,1144042960293060660),(1486,127008492822678),(1487,1751954682080706564),(1488,1035926878865449012),(1489,15503630499),(1490,128654940856372),(1491,1153058408301404313),(1492,8191259701116008644754),(1493,1148531167496405044),(1494,1035944471051493460),(1495,927840490963058740),(1496,136904298971334),(1497,118479416146543790858043398),(1498,16711950517),(1499,794641),(1500,57732997009081030029770888),(1501,122608097247391),(1502,59380205002793),(1503,53331682893849),(1504,59929088270356),(1505,4021773044826891501588),(1506,382851051658977300),(1507,118477608298068373619736582),(1508,873787398823288983),(1509,571987942693027887),(1510,106663500832919),(1511,88255385108873683681992741),(1512,4058644014976307970095),(1513,122059280818326),(1514,58829375496247),(1515,6715425557287482589209),(1516,77379517601088471381123228),(1517,122060287893705),(1518,69825901371483),(1519,12961311753935049406152310165994520580),(1520,119860459299015),(1521,12282405028),(1522,927843789497942074),(1523,1076460377775333538),(1524,574474001000288147571924598946),(1525,819742003801809045),(1526,77380439942811699874439320),(1527,1071985919098437788),(1528,1067454278904684692),(1529,954855487160614965),(1530,1148554259388022904),(1531,1067452629435916436),(1532,1153021022355955860),(1533,117111142949012),(1534,8781695141206715383966),(1535,463901551501918253),(1536,2089298664070889265111775794298884),(1537,65893504667504445333143698),(1538,16712032469),(1539,136904097571014),(1540,8523224525002509721750),(1541,7181205540),(1542,140754603065503),(1543,102816619372694),(1544,1153058407496269993),(1545,1121526612095361192),(1546,64079746962663682528739474),(1547,7821878900598222798888),(1548,15503605923),(1549,1062944631225131172),(1550,7822239241349198676025),(1551,97318457376933),(1552,4464440851152175808532),(1553,4300326452619072284963998948040850),(1554,127008827957394),(1555,116558434312338),(1556,1153061707239121071),(1557,495454789795504169),(1558,1040440927007817886),(1559,1076487319434092694),(1560,1076489519061254295),(1561,14124589081765086717061592231679492102),(1562,127006949236919),(1563,113262516953269),(1564,58830784749609),(1565,574474002033256276653447127206),(1566,100617260679327),(1567,127006948999314),(1568,8523301092793580413097),(1569,122060086567113),(1570,104465886920857),(1571,60480321019942),(1572,7859231810341714550933),(1573,9372062984418702459000),(1574,1062978719843868847),(1575,139653681233988),(1577,101167352160404),(1578,9371765743541136859193),(1579,837768498012176421),(1580,1040450272051249298),(1581,76775423662211221226373278),(1582,2039961),(1583,16711876791),(1584,7379517383580169338937),(1585,99517749035165),(1586,64079820763155724051382418),(1587,9371900854832117121108),(1588,12027718541053744701490),(1589,1004423125105139870),(1590,828761849185280169),(1591,9371954898027645567102),(1592,7822248249101095501976),(1593,113262516879511),(1595,124259311042747),(1596,14228717765),(1597,8707921672961711890605),(1598,65289410679062857379946644),(1599,1035930181091450974),(1600,819738703185780789),(1601,1062978719843958959),(1602,106663500767381),(1603,1116992771199557683),(1605,382851052867067929),(1606,100617462030500),(1607,873802793664045225),(1608,1062978716421169316),(1609,8633913994994082898026),(1610,124806113853605),(1611,8523251547150365376687),(1612,76775497467204114939756746),(1613,117110539198617),(1614,76775423662211220420968594),(1615,76773504727884166704283701),(1616,1040455773703495846),(1617,15168135331),(1618,15503679651),(1619,15168135315),(1620,954862088324022309),(1621,1040455772025512107),(1622,1053941280126369860),(1623,1144045712696926382),(1624,122610244935854),(1626,77379517601088471179796636),(1627,55012803270515218195619897),(1628,7600887321317233541270),(1630,104465887043750),(1631,12175278980096028401733),(1632,441397847687356455),(1633,1153045211477516441),(1634,8707921645471974891683),(1635,6862999526923884249145),(1637,1008908583192756275),(1638,6678514083336373452936),(1639,954852741670437013),(1640,8191327256759753941150),(1641,842270998598607002),(1642,102815747039386),(1643,999917878022414515),(1644,55617229322867031479206024),(1646,120408671330456),(1649,1067473520962240681),(1651,1144045712428327086),(1652,5704671252),(1654,128658297053311)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2174530 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ae33581fb188d 0x7de33081f70bdd 0x243a35ec37f16c9 0x245c50a88f703ee) (w 0x1ca625088148e33 0x314a39fc59516b5 0x128465f481586be 0x21062ea8a3e8943)) (q (w 0x3332476c5eb135d 0x85c3d64929859e 0x1eb600d8be8842f 0x7da4d7ccb71619) (w 0xbf404641f78b9a 0x17361758b10811b 0x2fb204bc06b012d 0x1f2c03c49f98de2))) (q (q (w 0x5ce266817280f3 0xe4a0b8c02302e1 0x12bc5f043938c96 0x1e2415a863f189a) (w 0x1b642d389470c0e 0x8d42e88b47137e 0xde436942358cee 0xde660989fe856b)) (q (w 0x3192369c5ab02b1 0x159c4fc478985d2 0x5c627d81708f97 0x27e632581d91285) (w 0x245c51fc0cb0a19 0xbea588cb1b13f2 0x3025adc0190036 0x19544644b6596fa)))) (q (q (q (w 0x54009879c97d3 0x19545284bed8022 0x2abe1c08aae9827 0x87a091c12314e5) (w 0x936128824d055a 0x29ce36583b71599 0x8c2628c1950b61 0x1c1c50a804903a6)) (q (w 0x314e2b183a883a7 0x219a632c2e10dfd 0x30441bc4c759426 0x10041e786b69913) (w 0x314e6298c7a9967 0x10e265bc9470689 0x27bc2b24439896e 0x32ee2918525082a))) (q (q (w 0x237c4608c1311d1 0x190c44f4cbf91ca 0x11fc2098b709993 0x15940438b988827) (w 0x149465d89ef0202 0x22e439688da9733 0x11fc25882949977 0x4045644ccd8902)) (q (w 0x334c1d54ac98f4a 0xdc465b8b5e99a7 0x2d7c3e54cb781f2 0xde41b583cb05e2) (w 0xb3c65947cb8796 0x27fc273877b19c6 0x19ba659c3810de2 0x2b4c65f84ab138e))))) (q (q (q (q (w 0x2cec37b879e8cdf 0x4c3e78b4516da 0x10ec295859d1962 0x293408083cd0cde) (w 0x32cc1bc83cf15a6 0x19be3e586f109ce 0x14ec5648c6b1731 0x29341e783cd0cde)) (q (w 0x1bc4569837909ce 0x2182337ccb30f96 0x211450847cb8496 0x27f2409c7d91026) (w 0x1dec14684010702 0x48c2b784e715ee 0x19bc01586f113fe 0x21b437b889289cf))) (q (q (w 0x31bc02a8c9315ce 0x1bc40918959155e 0x139c29d866f15a6 0x139e1e886dc8247) (w 0x48c2cf81c70055 0x48e16a8b168057 0x19be4748c9f1121 0x188a37bc2f913a9)) (q (w 0x159c01548458b92 0x136426a85fe8057 0x180c5b185fe93ab 0xe8e3b383a293fb) (w 0x1e72508ca391179 0x26d43d187e90a0a 0x314a282c5d50ba6 0x1dec2b7876704ce)))) (q (q (q (w 0x1e8e4cb88de8f3b 0x2723f4c6571191 0x11143d649978d16 0x17fc15d868a8f5b) (w 0x4c3974a4d8c06 0x1bc44ce4ac9802a 0x236a58bc37915cf 0x2c5c0154a119422)) (q (w 0xfc020860296c7 0xe8c20a8a4c807f 0x1ab41cf856f0aca 0xae430343a3807e) (w 0x327420a8997057a 0x1841cf856515a6 0xe7e65383a30d5a 0xe7a1d1c2bd0d15))) (q (q (w 0xe7e5b1802b1946 0xec020847d0a09 0x15b427c8295145a 0xe7c2e885d50ba6) (w 0x15b4516403b8056 0x18241cf85d10a0a 0x20a01dc02b0076 0xec65386ad105a)) (q (w 0x98c1d5439f96c6 0x265e17b877b105b 0x135626c84d51081 0xe7c17b8c190055) (w 0x20a453a89fe873f 0x174c04185d10112 0xec1cf802b0baa 0xe7e077886e8077)))))) (q (q (q (q (q (w 0x2214446872d1105 0xee2b3803a9053 0x17fa516c7830e51 0xea526c4db09be) (w 0x2745264b638b22 0x316c657899709b6 0x2c5c1e583cd0ac2 0x1684569803b0056)) (q (w 0xbe41d3409d8076 0x1bdc040499780fe 0x1bda5ccccaf056e 0x2ff430280810566) (w 0xe8c30246f79732 0x334a37bc6f7128e 0x1bdc0208c2d028a 0x174c355803b0b3a))) (q (q (w 0xac04e85d10baa 0x441e68b168def 0x1bdc304859d0a0a 0x2d8c015809d0076) (w 0x50c0c589968a0b 0x2742e985d50a0a 0x26d201dc02b0076 0x2fb401f865314a2)) (q (w 0x71a04ec83f17fa 0xc720e3c03b0b3e 0x10544fe45059846 0x19ec3ed46f793aa) (w 0xe04298811c8fb7 0x168e2d187c4932f 0x2e9a58bc541155d 0xbec4d24b638a8a)))) (q (q (q (w 0xeaa17dc0190036 0x2e661758a1f050e 0xc8a551c19b1545 0x1e4423b4ba781b6) (w 0x2ff637387b288ef 0xa5c50a843d0c4d 0x17045568b2f0bda 0x10f6278827f0aba)) (q (w 0x15761ec867f0dbd 0x11f233fc60d0491 0x106223ec613009e 0x128c2d74c19888a) (w 0x2bc43bc87289847 0x314e0c9876c8ef3 0x214a542c37f1509 0x23125ebcc8117ae))) (q (q (w 0x15844984c5b9976 0x3bc43a45618ef6 0x152a498c8db1112 0x83433f454b8c1a) (w 0x24d233fc373059a 0x12a41a44c6b8dce 0x167c1f183368693 0x327e2218ba88953)) (q (w 0x1d52651c72d1149 0x12a43e987558dce 0x28e445244a98b3e 0x220a653c8a71156) (w 0x31ac2544caf9472 0x31ae00c8c9e8953 0x290264fc42b117d 0x328c45746598cb2))))) (q (q (q (q (w 0x32ee16286989967 0x2ab25aac65b16a9 0xa1c1374cdb83f6 0x167c37384e699bf) (w 0xf6c2cf833699c3 0x2a7e33e8a9e866f 0x336a0dfc1bf0431 0x445644cdb8cc2)) (q (w 0x2f4e07b8bd29593 0x167c25483371591 0xcdc37385a2866f 0x167c67087548953) (w 0xcdc2cf8a9f0952 0xdf6631837c866f 0xcb2254cc291451 0x1e7a2cfc6a90eca))) (q (q (w 0x168e00a80110026 0x232a3aac28d07f9 0x2ba44744765993e 0x1a6462889148f3f) (w 0x152c35e865310ce 0x3bc43e860d059a 0x190c42687e1101a 0xc8a149ca1d0526)) (q (w 0x25fc1ba847b022e 0x22a514c44b0a7a 0x28a439b886718a2 0x19fc43e856d052a) (w 0x259422582931122 0x313c50e841b084a 0x2d1454685c30392 0x228c47488df119a)))) (q (q (q (w 0x16842be881b109a 0x254a149c3370b3a 0xf342b0429583d2 0x15f451d879f0b46) (w 0xa4c19b859d0b42 0x1dc421f42938ad2 0x1a64212827b058e 0x29042758243189e)) (q (w 0x190c22b85ed151a 0x32fc46688ed14ba 0x239445188e911be 0x15f404c862f066e) (w 0xa4e2c882930ad2 0x5a60b58169065d 0x1214197c6570fc5 0x19fe08b85288ac3))) (q (q (w 0x24044568c2b10d9 0x23b452e47718956 0x1dc443e88e50b92 0x22a42c088aa8ee3) (w 0x2ec2514c5690ae2 0x1c7a4c0c9811722 0x6a60d4829704f6 0x16f214bc4fb11ad)) (q (w 0xc3238fc4d309be 0x2a7e1ad82db017a 0x12c4368c6d100e1 0x13a4240847f033e) (w 0xfda5d8c37f009a 0x214166824f128e 0xcfc10f4c298112 0x30a6614824f07ee))))))) (q (q (q (q (q (q (w 0x318e10682cd049d 0x12c4670c46d00e1 0x111406b848108fe 0x61c0cd807f09d2) (w 0x1343dd853d01e2 0x26f2078c60d06fe 0x120406d84d30826 0x3c426784491762)) (q (w 0xdfc026860d18c6 0xb3c61440f18a7a 0x104e642843100e2 0x814009844716e1) (w 0x11fa102c01b03be 0x81464284130886 0x13406d80d7022a 0x816078853d06fe))) (q (q (w 0x3cc22185210e5d 0x2ec416686bd03be 0x111c26744138a7a 0x14f41028bb10826) (w 0xbb460a420581ee 0xcdc034441383be 0x35c08a8ce080d3 0x35c63e444986fe)) (q (w 0x12e42bd447f86fe 0x148c36085950903 0x10c403844b18dce 0x134410f847b1252) (w 0x1bcc66144d18112 0x134426785a9059a 0x12c407b80f9009a 0x3cc209803d0886)))) (q (q (q (w 0x183c03485fd08fe 0x2ea429e80f1040a 0x11fc209803d0886 0x17f407980f901ee) (w 0x12cc23d403d8a7a 0xf429440f18862 0x104c2218030840b 0x4ac06780db08fe)) (q (w 0x10c601e804d06fe 0x812126c1e30499 0x12c42d442058862 0x183430784d100d2) (w 0x78c16786bd0f12 0x81422180f100e2 0x11fc4aa84130062 0xdfc09580cf01b6))) (q (q (w 0xf4542819b009a 0x3c60678030807b 0xf2102c6ab0831 0x1bbc360403d8a7a) (w 0x11fe16a89408863 0x29b413d82230e81 0x27b2258c9430d32 0x83c4a944d18a0e)) (q (w 0x1e2632787808e83 0x149a3ddc649131d 0x2bc00c893d08aa 0x10d206fc51b01be) (w 0x115608080190aee 0x21c0c489db180d 0x207c49e498f88aa 0xdbc40fc0df131e))))) (q (q (q (q (w 0x1ae45b1860b06f6 0xdbe2988b170f56 0x24f645589211149 0x20b24c7cc6d00e1) (w 0x2724456482d85ee 0x148c0c4845493b7 0x1bc41b744558a4e 0x2c5e0c4852286df)) (q (w 0x2dc644d85811131 0x2ec646288fd0a15 0x2be18e80af0a09 0x1eaa282c4fb1761) (w 0x2f744514bb18c2a 0xcdc44c4c15913a 0x19a43104c299146 0x143446646698912))) (q (q (w 0x180a631c0bb01b6 0x30fc58b4be797ce 0x2c5e17482ed09ee 0x143421281710d8d) (w 0x20c42c084fb0a16 0x29245bb88c10ffe 0x31c286417189f6 0x27fc03684809063)) (q (w 0x26ae29a89aa99c7 0x2fba672c4b50a35 0x2eba5f7c06b04ce 0x1e92014c6a90052) (w 0x1e9600a80110026 0x33ae1b583d7068d 0x4400980150139 0x2763d285370a76)))) (q (q (q (w 0x33be0158a8f1665 0x442ad801d013a 0x14ec5f68013002a 0x33bc00e409d8f4a) (w 0x5429d8bed0ab6 0x33be3d280130022 0x182c5b6842b1681 0x20fc278809d19de)) (q (w 0x14fc29b8bed0f86 0x156c00e87a50a76 0x2760098011002a 0x4c008873f0e5d) (w 0x26c4564455b802a 0x442ad82e50e5f 0x2b222adc0150026 0x1cfe2ad883f1432))) (q (q (w 0x440208a0d1751 0x63c41f8013002a 0x133c3d7800f0ab6 0x2a12007c73f17da) (w 0x1e96267855b8a7a 0x744278031175d 0x1043d287c31296 0x2ccc00980150022)) (q (w 0x1cfc5f684cf066e 0x54172400f801e 0x2d14172c0130022 0x1cbc5a244cf801e) (w 0x1b02007c4cf001e 0x80435444cf8f12 0x44018473f83a2 0x170401480150026)))))) (q (q (q (q (q (w 0xa600a80130022 0xa427d85bb0039 0x4c00883371666 0x261402a401d802a) (w 0x1e1e04687868053 0x2d123c4cacf1665 0x2d14397801d0cba 0xc453d401d803a)) (q (w 0x4400a80130e5f 0x4923d2c00f16da 0xc3418481570506 0x1e743c4883e8507) (w 0xb9436483b70142 0x2cec3d289b50b46 0x2ebc3c38011003a 0x5400980110062))) (q (q (w 0x168a018c00f16da 0xc45a2848f0e5e 0x10400e8b3b0f5e 0x2db400980150022) (w 0x190c45e400f801e 0x4e2ca84a88023 0x24d45c487e50139 0xa3404d40158dd6)) (q (w 0xf6c1ec86b70802 0x1b740b18af68063 0x130a018c03107f6 0x151c30a40418dc6) (w 0x27fc53c80410062 0x227a018c6e306ee 0x2c0c66640418e5a 0x12a66018abe85cb)))) (q (q (q (w 0x12a2261c9211129 0x6e41f744a985d6 0x1e14038837d02ca 0x12e417586670512) (w 0x5941f7437d8d82 0x2c45fc43ef80d6 0xfbc3db80710b9a 0x1b0425c82eb002e)) (q (w 0xcdc2b4803a87df 0x1bc41f7837d0b47 0xfbe06e876686fb 0x25c2333c42b10b1) (w 0xa9c365472f86ee 0x2a5c3fb42a78d8e 0x723c3c035006e 0x18fa3c4c5a70b4a))) (q (q (w 0x6dc10c4135826a 0x1e961b18b5e8f3b 0xfea142c2850135 0xc29547af8de6) (w 0x235c27d84608007 0x1f0e5f8878488c3 0x1444bb47e586e6 0x20fe25b843300e2)) (q (w 0x1b621f7c3ef0fc9 0xcdc373849f15de 0x1bcc0d247e58d56 0x21c1f583f707f2) (w 0x25dc66e849e92ef 0x17ec2fc82050fca 0xb3c06d80511252 0x1b432885bb0da2))))) (q (q (q (q (w 0xbac176837307de 0x17e630682ef05d2 0x1aac2dd8c3f0831 0x3a2ddc2ef05da) (w 0x16ea040c0830102 0x16ee2fc8083895e 0x1b4406d851708a9 0x12dc1c883ef00da)) (q (w 0xba41b9860d0b76 0xa3c06d883e8723 0x12dc03686510da2 0xcdc24f44b786e6) (w 0x30642ff89d50d16 0x924028820d088a 0x36c32882cf04a2 0x20c32886d1051e))) (q (q (w 0xfc1b984b700da 0xfbc17782ed0d56 0x2bf44c7403f8722 0x1fc040408386e6) (w 0x20661b8a7c80ff 0x264a106ca8d11a5 0x12e404142498de2 0x182c124403f807e)) (q (w 0xbb41778c9c8723 0x29a432843ef8d56 0x1bdc59a449f80da 0x18d225bc5d1001e) (w 0x112c2a745178316 0xc6a2ddc52b0a4a 0x5ec1fb823f162e 0x17e61b98101030e)))) (q (q (q (w 0x316231ac2ed18b1 0x17e431a831b03be 0xd5445145f986e6 0x12e4038463590ce) (w 0xc7418d80d3051e 0x1002069c37305de 0x30fc0b186030466 0xc7431d86d10d56)) (q (w 0xdcc25c8c270646 0x127a119c6bf007e 0x17e42a784cf0972 0xdcc06982330c1a) (w 0x34e35f8391007e 0x384303867900d9 0x30d404080fd184a 0x83c4ba8a7d102a))) (q (q (w 0xc72069c03f01a6 0x1aac2e985d501e2 0xdcc075831a81c3 0xfac4a3892881d7) (w 0x10041fc811f0336 0x12e43688071059e 0xdcc03680eb05d6 0xb3c66140eb81a6)) (q (w 0x1b4119c0710af6 0x100224fc3370972 0x45430085f9847e 0x25d453e8815191a) (w 0x127c07582e9041e 0xdcc06980e1007e 0x127e07c897481d7 0x251a37bc3150d59)))))))) (q (q (q (q (q (q (q (w 0x1f9661f86070a2e 0x1bdc39184c707d6 0xfae067849f06e6 0x338422481210a4d) (w 0xfac61f8419095e 0x3ac373837301c2 0x10e4067841300fe 0xfc069803d01ae)) (q (w 0xfbc61f8204819f 0x18ec052843905de 0x1b9c0678bf1063a 0x34c01e803f01d6) (w 0x2ee425b403f86e6 0xfec166823f047a 0xbbc03f86bf0802 0x1384191863b05d6))) (q (q (w 0x1d9c327819f01ae 0xdcc069803f0c9a 0x2961e7800e807f 0x19e4067c67b001d) (w 0x3ae1e783a481a7 0x48645c85811181 0x106211ec5811189 0x50448143eb88a2)) (q (w 0x30fc229800f079e 0x19dc09a848e87df 0x29344fe41358ba2 0x112614781e48827) (w 0x127e433865710c5 0x761ed83d90039 0x22aa25bc5cb16cd 0x1b22263c89b1502)))) (q (q (q (w 0x335231dc673077e 0x5840d2426b84d6 0x19363788c8882c3 0x2364468898711c9) (w 0x215416a8a948ce7 0x2acc23046f790a6 0xf441c086cb08c3 0x27fc25c8c11076e)) (q (w 0x20fe0e281c70de2 0xe0441f858108c1 0x27fc25c8c1107a2 0x11860e381c50de2) (w 0xe0455989631171 0xf44339864108c2 0x27fc25c8c11076e 0x71c0e286f1133a))) (q (q (w 0x2acc51788b688c3 0x118446b88cf0cba 0x26741db83d10ce6 0x1bc432084b91822) (w 0x11860e3838113fe 0x1b02339c5a7001d 0x248445d483f80da 0x27e432584b092ef)) (q (w 0x23be4778c088963 0x25c24c9c3811565 0x12bc24d49b18706 0x29da257c6390c7e) (w 0x136431e49b58cf2 0xbac1d549d58c72 0x17042e381fe93fb 0x197c25f8696941b))))) (q (q (q (q (w 0xbe617c807e897f 0x26a2cdc59b001d 0x28661fd8401055e 0x166a526c6b30639) (w 0xbbc03f45998b32 0xb94291459b85da 0x2e14417800e94ef 0x1204360482f9712)) (q (w 0x29ee0278a768903 0x2b262d88c530b5d 0x216a2ffcbe70bfd 0xc1428746678cce) (w 0x21f458a886c95df 0xfec57ec3d70796 0x2c5e42881a310d2 0x2bf442882f116bd))) (q (q (w 0x1bb443e8b1510da 0xd2c586835b162e 0x14f44784b1790d2 0xaec37386da966b) (w 0x21b402a802d125e 0x2bf407c8c45181e 0xd44586834b10d2 0x2c5c434835b10a2)) (q (w 0x268c0bd8160925f 0x85a4d1c2e90686 0xba459280f9136e 0x1b741ed800e842f) (w 0x1dc2c584a0936f 0x131412d87510eb6 0x2c40ae84a88943 0x2c61758a1f0756)))) (q (q (q (w 0x22420aec2971199 0xb5c448429798ea 0xf6c1fe44c59166 0x217412588c28eb7) (w 0x225257ec873110e 0x21ac44b88551506 0x15ac4664b1790fe 0x6245f5851a8ad7)) (q (w 0x148c29384551677 0x21cc27d887088ab 0x22dc27d88b4968b 0x8f611e88c2916b) (w 0x10825afc5c11655 0x30fc2ff44218912 0x254a177c2e905de 0x135c31b42098412))) (q (q (w 0x149c0c485f70b52 0x190c46d44898a46 0x142c06486668bef 0x92c43149538a1a) (w 0x165436c4b6790f2 0xf4425c864c96db 0x11444994ba993fe 0x174c2ea807e9267)) (q (w 0x2244077887c975f 0x328c4534bb991d2 0x2fb602a88af17cf 0x2334474872d1181) (w 0xfe40be86b697e3 0x2ddc5f6417d8802 0xa344ce817d06ee 0xcdc01d89ff0de2)))))) (q (q (q (q (q (w 0x159c3bd85690056 0xbb4177403b98ba 0xeb25f6c6ab05df 0x2fe629883ad8702) (w 0x1ee355807b175d 0x9cc2c185030cd9 0x1c84313890f00ba 0x28da139c7690ede)) (q (w 0x1f92390cc3f0a42 0x32dc49b82f305ea 0x23c42298b690316 0x1a1c39047e58a7e) (w 0x1f943558cb68d0f 0x23c422986870316 0xdc61b8853f16d2 0x1ad2079c0f31849))) (q (q (w 0x6dc10e46878dc6 0x17041a68558843b 0x15144b8455985aa 0x36c40a45458706) (w 0xdd43e186c08d6b 0xabc60f472181b6 0x1f0e06b8814855f 0x1aac1a281c30fbd)) (q (w 0xf0c4e986cc8387 0x1f9601f86c08d9b 0x4d62e887f50269 0xfe40b1828d00e1) (w 0x148a51bc4b907f6 0x14f45ae8baf8526 0x1e142bd4c038896 0x127414784b90efe)))) (q (q (q (w 0x1b0224ec6c102ca 0x12a2607c3cb146e 0x1e142b480d5050e 0x19e44f044a982ca) (w 0xbdc17c49e1801e 0xbe63ed89e085ef 0xabe20082af07f5 0x1f6e42f858110b9)) (q (w 0x1fa4f0c58111a1 0x2562548ca91134a 0xf6c04e4c118dd6 0x24d436c86dd0cfa) (w 0x1344794c258dd6 0x111c29e852891e7 0x40600b8100984f 0x52200bc0170291))) (q (q (w 0x6407141498032 0x27e04f807e8033 0x1fa071c2f500fd 0x2cc03f40b7816e) (w 0x5160a2807e8167 0x1fa068c0d100fd 0x50403f40fd81fa 0x4f609e807e8283)) (q (w 0x38a03fc0d500fd 0x2b4c01d40d585e6 0xbd619b8b2c81c7 0x1e92569cc4101a9) (w 0x172433447a585d2 0x4d633b81348cd3 0x11da016c3250059 0x35447a4477830a))))) (q (q (q (q (w 0x208619b88208cef 0x12fa0f3c33703cd 0x16c25844bf8b82 0x5ce5a981728963) (w 0x1b6a38cca670e31 0x14e45b448f58dc6 0x174c2ea8c8494cf 0x1a8c353861c965b)) (q (w 0xb6c061830c8c3b 0x24162c38904987f 0x28262c38a090b61 0x15f429082410d8d) (w 0xf5c1b383f88483 0x192c0ea8b789883 0x242414d862698a7 0x31662788a2f0d42))) (q (q (w 0x2f9a5f2c5db17c9 0x24dc29185350a5a 0x280c36c8087115e 0x4c372859917ca) (w 0x187457540138dca 0x28400946e583a2 0x15362a689b08027 0xac009801519c5)) (q (w 0x22ac2c08c7e8027 0x18943544937864a 0x22b427d85c11363 0x229c49b8bb5064a) (w 0xac45480131166 0x24de29d89708027 0x24dc5f2ca491149 0x4c44984fb06d6)))) (q (q (q (w 0x4e01588a9114e 0x22cc49bcbdd1159 0x22ac2b8801297cf 0x38c4544be797ce) (w 0x2ec25f3cbe718eb 0x4c5f386eb08ae 0x2ff407788ae9913 0x22942a089b31102)) (q (w 0x2f9c00986eb1912 0x265c0094c8990da 0x1ab2009cc8917ce 0x1bc44cc49978b36) (w 0x3bc4364be786ee 0x1ecc4ce88af1913 0x2f9c44080130de2 0x9245b78880993b))) (q (q (w 0x215c64e88a7114a 0xeb40274b6f9702 0x2ddc22586f514ee 0x4c5b783ad8a76) (w 0x18245f24a779702 0x3274453801314ee 0x229c27d8c748027 0x2a009c013193a)) (q (w 0x1e2436e400b8dde 0xb541684789803a 0x32c2884a7786a2 0x1194064804696df) (w 0x1c1c50a84a50a22 0x75c0ec81d10c8a 0x10ac35185e7140e 0x2f9630083409703))))))) (q (q (q (q (q (q (w 0x13ce4e7867109e5 0x17a2338c73f0bcd 0x17a650a87bb03b2 0x5220cec19d0eb5) (w 0x5a05ac0b50302 0x1e9205ac0b50302 0xba465c473f986e 0xf4c1ea800e8eb7)) (q (w 0x302422880d4939f 0x104a61bc0f911de 0x149c29180f701e6 0x30de1b68c3681e7) (w 0x3a63ac0550025 0x181264ec5a10b3a 0x165c0074605928e 0x174c3034ca38b26))) (q (q (w 0xcfe42080fd067e 0x2d02420c5811501 0x16943394cb78bc2 0x32e629985228ce7) (w 0x17b25c8cb910a45 0x3a152c5f1054a 0x17c63398c4317a6 0x230a666c5d301f9)) (q (w 0x225a66ac85d0192 0x16544c04ce18e5a 0xaf463946e98dd2 0x31ce0a482f69303) (w 0x146a677c5d118ed 0x10d65f5895d086a 0x33c62fa8451132d 0x16ba679c657113d)))) (q (q (q (w 0x2a42272c57f09ca 0x245267ac5d115ae 0x1a5c350827b0536 0x33e6157831a99ef) (w 0x2402282c5051189 0x33ee44d88df0f46 0x276a67ec6ef099d 0x23924edc9191202)) (q (w 0x3bc44848ed91da 0x233443e8be719ff 0x1824460860b140e 0x23a447685c30c86) (w 0x33e41ea81609a03 0x5f24d1c2e91346 0x19ca67cc785051a 0xf643394d038fa6))) (q (q (w 0x194c682c8f50232 0x2d8c67c4d019a02 0xc41bd8ce313fe 0xc637186e90076) (w 0x195c08186f10e1d 0x292445e470f9a02 0x1fa425586091692 0xd943814b639a02)) (q (w 0xdf400982dd113e 0x21e43528a831736 0x12ac30488bd0c16 0x3402683cd010d86) (w 0x341c4314d098cae 0x1fa45b1870f1a12 0x195c469470f9a02 0x11442fa8c7696c7))))) (q (q (q (q (w 0x317c39784551926 0x14c4304860b18ba 0x13ec3f48d090beb 0xec6808b630956) (w 0x1c3c2fa84aa98ef 0x340432b8d0118ee 0x1c3e37887aa8beb 0x92c3f44c778bea)) (q (w 0x227c43c849f18ee 0x257c4ce83831736 0x17d43788b7b0492 0x257e32b84ab0d86) (w 0x31de2e985d500fd 0x23b24c5c3771315 0x23b64af86531a0a 0x30344df851d0c09))) (q (q (w 0x1a1c371811911ea 0x18162fa8b7a8a3b 0x257c329851d17e1 0x18141c185f5075a) (w 0x14762fa870f11da 0x2ee22fac07f0639 0x14dc5da86b90702 0x29bc43e46058dde)) (q (w 0x1bc42a689a28d0f 0x2394343889106ca 0x190c50388c10c12 0x183c65f46878b86) (w 0xdf400948ed8c16 0x1824472866f0b72 0x1a1c50388a31182 0x190c283815d11da)))) (q (q (q (w 0xec47486050b86 0x21f41248cfe8b73 0x237c52888c11326 0x18142dc88e90a3a) (w 0x1bc41bb817c8b73 0x1a6c1608cff02fb 0x13c432186f11686 0x182c304887d1182)) (q (w 0x2334474851d0e1e 0x30e445142c191be 0x21f447289ed18be 0x233416088e906de) (w 0x16e446685710b72 0xf7c1ee800e8583 0x15a401543dd874a 0x18f426c849a87bf))) (q (q (w 0x60c00b449b8c72 0x16e605082c08307 0x16e446f843b167d 0x21f443388c1008a) (w 0x149c0c484348c0b 0x10d63028531180e 0x149c0c48beb19c9 0x14c421a8605180e)) (q (w 0x10d42988c5e886b 0x38c54788d6886b 0x230421a8605919a 0x14ec397443598ba) (w 0x1eb42cd466f886a 0x1cec53d468785d2 0x18242dc844b0a76 0xbdc35645b9886a)))))) (q (q (q (q (q (w 0x10d42a682968d37 0x16e4466802b02ba 0x301416042978cde 0x20fc2404297852e) (w 0x6c2ec849a8583 0x1536068851a886b 0x21cc443808d1151 0x5540ab81128b73)) (q (w 0x325c07a83428cdf 0x9f45cf81d281eb 0x75c1ac812500c6 0xb6459c850a824b) (w 0x2e44ef42d98d4e 0xd0e27586588173 0x219a171c5c705c5 0xdcc1ba887d1866))) (q (q (w 0x213440d80bb0646 0xd7c45146598392 0x206c16987c70636 0x2f1c1ca470f8fc2) (w 0x13ac39188a31166 0x21f467b8373191a 0x13fc322808b0356 0x1d841da870f0d52)) (q (w 0x28543888715122e 0x237c42687e11036 0x109444885e50392 0xe521dac5e3119a) (w 0x22cc169873717be 0x3234391831b1146 0x1a8443e84eb06e6 0xa0413d81cf03aa)))) (q (q (q (w 0x233421283b504ea 0x237c42687e11036 0x22442f281c90bc6 0xed61388784839f) (w 0x33dc04580e91841 0x1c4420b842f09e2 0x2ec06d83b510ce 0x21343f0881b0646)) (q (w 0x7245f188a30a0e 0x10bc1118a0a876b 0xb8407484170662 0x219c0ea808b0e22) (w 0xd2c1b9837510fa 0x21343f0881b076a 0x7245f188a30a0e 0x255c0c48100876b))) (q (q (w 0x1fc1b9891900fa 0x27a44608b130636 0x100c20f84050b36 0x22440e78be3076a) (w 0x17940e485e311be 0x255c47241cf91d6 0x39c0c9876d0486 0x1f8440d810f0226)) (q (w 0xed61ad84f11182 0x18340f489c511c9 0xdfc02686bd048e 0x1af416787848d7b) (w 0x132c05d83b510ce 0x106c283842f080a 0x1f844268711082e 0x1a21dac4f11182))))) (q (q (q (q (w 0x14f423d84830896 0x132e1ad8112882f 0x233408d86450f7d 0x13c4385804b076a) (w 0x21f467b8a150e22 0x73c0eb81d103b2 0x237c42687e11036 0x23ac2f185e50392)) (q (w 0xb8407483308237 0x224437f8be31146 0x2ef40e6835d0446 0x2a1c03b8759058e) (w 0x24240b6829b0122 0x2cbc61185b70d42 0x46c02d84230946 0x237c42687e11036))) (q (q (w 0x23ac2f281c90bc6 0x318c28488cc8237 0x22441ba832301b6 0x1d641638bbd039a) (w 0x2424433807711ee 0x16dc2d781950322 0x72442687e11036 0x1a8414d80590bca)) (q (w 0x15a446b41918d2e 0x13421d831e839f 0x90c55443b58d7a 0x160c08988e50096) (w 0x654628835b12ae 0xb3c1da8867071a 0x146c3c285770176 0x23340e785510a5e)))) (q (q (q (w 0x106c46f884d1036 0x21f417e88c10296 0x73e0ca84ca8227 0x73c433804d082d) (w 0x246c0ae87090096 0x1094072850d16fa 0x74443e81130a0e 0x21343f0881b03ae)) (q (w 0x106c0e488eb11be 0x14f45d741139182 0x166c0ae86850886 0xc6c06d8c6305d2) (w 0x120a0e7c3750646 0xdcc027847b0e1a 0x2462027ccd70636 0x166c18d837306be))) (q (q (w 0xed621d84430896 0x43423e80e70b75 0xed4638834b06e6 0x15f40a588cd018e) (w 0x73c43381950b62 0x14bc02743b591be 0x6542d8857d076a 0x44c44881cf10ce)) (q (w 0x138c27884eb1182 0x72420d811b0322 0x13e46f85e50bc6 0x255c472896f0549) (w 0x84423e41138a5e 0x248c07f80830a32 0x17f42bb82e9102a 0x4e435385568237))))))))) (q (q (q (q (q (q (q (q (w 0xd5448982e105ba 0x44c073811b1146 0x64c3dd8ac90e62 0x16bc2d88c5109c6) (w 0x23ac42687e11036 0x235c32188e90c96 0x44e2fe88670ad2 0xcc419982dd0451)) (q (w 0x334208dca5d03ea 0x39c08d88a301fe 0xd74292884d1036 0x335c472808310fa) (w 0x44c2be858300fa 0x235c29785fd10ce 0x23ac46f85690aee 0x16ec4724113809e))) (q (q (w 0x109406380bf0e32 0x15fc2c1850b0a1a 0x237c42687e109f6 0x46e081857d119a) (w 0x132438287930b1d 0x16ec472891919b6 0x15f4451884d1036 0x7d447241918206)) (q (w 0x5d40bb85bb0666 0x235c66e887d0322 0x23ac08183550236 0x15f445186490c96) (w 0x10ec22589188237 0x219c01e853d0a52 0x239208dc57d0236 0xf443e8a5d12fe)))) (q (q (q (w 0x42c5e0417590ce 0x42e0f8822f0456 0x57448981050a19 0x21f41b98cdd0d62) (w 0x31441aa8ac90216 0x1a5434781750206 0x228c08d85af0b62 0x23ac46f87e11036)) (q (w 0x1ab2085c8cd0c96 0x574491879b0386 0xd7c40a80bb0a1a 0x190c474810b05d2) (w 0x1c94642410b919a 0x143420d815d0d0a 0x233440a80bb0a22 0x333c0f081ce8237))) (q (q (w 0x65459c4175990a 0xcc443381ed021a 0x129c1a5837510fa 0x1dec2cd8175063a) (w 0x13fc0ae86850ade 0x14442868ce90836 0x192c42687e11036 0x46c45180e7119a)) (q (w 0xcc20bac64311d2 0x31c16e8b3903da 0x79c04f88671166 0x7841a5837510fa) (w 0x166c4f4831d094e 0x1f8440d841b0d0a 0x25e20c8c0bb109a 0x287c4f48c9d1726))))) (q (q (q (q (w 0x6442f381c91922 0x1dec2b780bb01ce 0x64608d88a3119a 0x2fc45982e31671) (w 0x219c4f78903018e 0x1f8440d837507da 0x1ac43544193909a 0x57428581930387)) (q (w 0x42c08d81750322 0x237c3608113119a 0x190c474864b0c82 0xb64354410b809e) (w 0x206c0ae8b7d147e 0x2334448884d0fc2 0x228c62a883a8227 0x3064410411b9122))) (q (q (w 0x3f40aec5d70932 0x22cc1e58acc82eb 0x5d40d38b39061e 0x21343f0881b16fa) (w 0x178408d841b119a 0x230432188e90c82 0x192c08988cd1122 0x46e0e880b88227)) (q (w 0x206c46681130bce 0x2244325884d0fc2 0x4cc1d883988227 0x19c4280874f0e22) (w 0xa4413388b30d52 0x74443e8785059e 0x7ac0e485e103ae 0xb542b488d70a5e)))) (q (q (q (w 0x1f8440d88a318aa 0x192c32088eb109a 0x42c44888e90c92 0x3f20bac04f0c86) (w 0xe34392851b0866 0x5d42bc852f01f2 0x190c47488eb0226 0x44e460810b009e)) (q (w 0xdfc02688390725 0x206c02a8b5302eb 0x646448884d0fc2 0x75c5b7817510f9) (w 0x14f40c882830bc2 0x206c4518c5505aa 0x2244324884d0fc2 0x136c5b44175919a))) (q (q (w 0x23cc0cd800f11e2 0x14f44ec8c6f169a 0x64622b811306d2 0x23044b2811b1289) (w 0x21343f0881b0322 0x2244466804f0c96 0x3246748bc28237 0x224408d886706b6)) (q (w 0x46e466804f11d6 0x42c40a89651455 0x196208dc8cd0236 0x142c2db815309fa) (w 0x259427889450a22 0x192446f810b1182 0x142a0c8c8cd009e 0x206c46089651702)))))) (q (q (q (q (q (w 0x64e466884d0fc2 0x64c22b811302e9 0x2f0c06580c910ce 0x6444488c5505aa) (w 0x228c466804f11d6 0x2b4c61d41138236 0x19d208dc60d041e 0x1a6435089d309d6)) (q (w 0x2f1c27585b682eb 0xcb408881050792 0xb14506804b0662 0x1e54215817515b6) (w 0x2ce438387450ec6 0x2e7c49f850b0bba 0x44c35186a50b8e 0x237c42687e11036))) (q (q (w 0x2fc06388eb06aa 0x12e30c85eb119a 0x12c28686a30225 0x15fc2d7404b919a) (w 0x28ac19040c789d6 0x44e4d2807e8223 0x5d621989f70a35 0x23e20c8c4090815)) (q (w 0x260a0c9c8170fba 0x69e2ca852d1722 0x2e240e7c5db001d 0x1654376855d0dda) (w 0x14ec30288c083cf 0xe044b841eb89a2 0x7ae0f5829703e3 0xb1a114c2cf00e1)))) (q (q (q (w 0x30c41a2422f8406 0x146a148c5d10c0e 0xba449142978866 0xb162158464854b) (w 0xb663798bb71079 0x25416c8a650d41 0x56c05a40938126 0x2d62c08098812b)) (q (w 0x3520adc2e915bd 0xfbc29542d99092 0x27bc4bc8bcc85c3 0xc72187c97d0b42) (w 0xd844ba8601165a 0xda6174820f14fa 0x31921c6c53916e5 0xe44e242df85be))) (q (q (w 0xf643aa4393806e 0x1fac3d287f68733 0x2ec08787ea876b 0xd741a983b48793) (w 0xfbe22b87b4876b 0xeb6304873b0759 0xeb437a87b51015 0xe121d6c393101e)) (q (w 0xd3419843858c16 0x1fcc16a83850fde 0xdc429f8a6b0fee 0x203c1d68037006a) (w 0xd5c538434d8726 0xd343f589b30fe6 0x1bf4401434d875a 0xe43f7834d0a62))))) (q (q (q (q (w 0xeb45bb87ff0066 0xeb44ce8393101e 0x3ca1a6c393101e 0x3ce306844b0a7a) (w 0xe4c40786e70fc9 0x107437e87fe86af 0x203c01980390b2a 0x1ed21b8c8030726)) (q (w 0xe161c9880f0c1a 0x30dc3fb83510f0d 0xe4c4078a130fd6 0x205c1ab87f309f6) (w 0x200c19b8807069a 0xd5e1b8880b070a 0xbf41ac802d0f0d 0xd3440b8393101e))) (q (q (w 0xed2016c3570fde 0xdc61a6881707ae 0x13ec28680bb0641 0x7241748337100e) (w 0x1fcc1b88803045a 0xd5c3f78033005a 0x287c3fd4371806e 0x143419880bb05ba)) (q (w 0xcc01a822d0392 0xcdc40384fb006e 0x1fdc1a9802d0fe6 0x205c1ab87ef06e2) (w 0xf22016c803069a 0x1bf21abc3211516 0xd5a01cc0330072 0x7243fd8033006a)))) (q (q (q (w 0x2a5c19887f305a6 0xb440d8035066a 0xd5e0198037045a 0xdc11681c917c5) (w 0x8b61ab87f70066 0x8b61168a710fe5 0xedc00189871015 0x201c0448453042a)) (q (w 0x85c39f8b250f4a 0x1fdc3f587f301f2 0x8b41a9835d06b2 0xd3440b8393101e) (w 0x1ffa001c02d1036 0xe4c40780f30072 0xb600187ef1006 0x1d0447789f51999))) (q (q (w 0x85e225860d06ce 0x1fcc16980bb094d 0xd543c38331021e 0xe43ff82170fee) (w 0x203c01b8033006a 0x1fac00187ef0726 0x200c1a68817005a 0xb4c19887f68007)) (q (w 0xd406d8b13102a 0x2b2a016c003006e 0xc843fd83a506e6 0xb4c16e83b7063a) (w 0x20543fb83310666 0x43a01cc037006a 0xb43f580390176 0x1ffa016c033006a))))))) (q (q (q (q (q (q (w 0xe4c40783ef042e 0xd44ee87ee806b 0x1fcc3c380370066 0xda43f9402d805a) (w 0x203c1aa835b0fee 0xce1a688170726 0x1fda01ac2b50005 0xd43f98351186e)) (q (w 0x203c1c280330fd6 0xce1a688170726 0x1fac3f986b50fed 0x1fbc1ae835906a6) (w 0xd3440b802d0066 0x15c4405402d8006 0xc82001c003005a 0xce5f5802d89ee))) (q (q (w 0xd64388b450a19 0xd44868a8d10f1 0xc6c0e48acb0892 0x2ec01e85fd06ea) (w 0xde1ba831d01e2 0x7843bd803d0069 0xdc18e831b0176 0x335a01ac5fd06ea)) (q (w 0xbac4368a810afa 0xe606d8296806f 0xa3450c40db8b36 0xa5e360822d8802) (w 0x68c1ba83338de6 0xf401b434d807a 0x26bc0cf82ae806f 0xcdc1ba86e70902)))) (q (q (q (w 0x36c01b887d06af 0xf401a834d10d6 0x10fc54440358a7a 0x170404986a909fe) (w 0x18ec57c87050eee 0xb4c3de8457113a 0xc48e859b0806 0xb240ae40378126)) (q (w 0x227c3b3853d0912 0x320a06dc5ab0b86 0x300c24c8cb10ece 0x13ec44c853d19ae) (w 0x111404b80db0d52 0xd5c45180370d0e 0x166c16986ab0a0e 0xd4c01e82eb140a))) (q (q (w 0xe20aec5ab006a 0xcca01cc59b0a86 0xdd40ae889b0346 0xd4c01c8897007a) (w 0x11d42de415d806a 0x1f3c18c818b0dc2 0xb262a481a306ea 0x1c7c16482bd164d)) (q (w 0xb262a481a306ea 0x181c10c83e70331 0xbb435583750592 0x111401e86870346) (w 0xdd423541998b36 0xd4c44b84fb02ba 0xb260ae8b13006a 0x24343bd81e101e1))))) (q (q (q (q (w 0x2b2c546889f0ece 0xc7418d80d70392 0xb2444c831986ea 0xd41a9815d007a) (w 0x7344e68240806b 0x142429e8cd70a4e 0x1c2c06d80490d52 0x1e3c0668a8711ee)) (q (w 0x1a1c2228097123a 0xe44498897006e 0x1aac16982eb0b36 0x159c451889b0632) (w 0xd40818457066e 0xc01e886b0f7a 0x19b404840378126 0x247406685b1054e))) (q (q (w 0xc2d5889916e2 0x1b040cf822c8093 0x228c06dc6e70902 0xdd408185ab0092) (w 0x225c27d82eb1126 0x66421b40499132 0x13ec16986f30142 0x57644c8039112e)) (q (w 0xe40ae80491135 0x225a024c037007a 0xc7458980bb1396 0xdd401b88990092) (w 0x2afc15583f6806f 0x5440b74049879a 0x230a0a8c3950736 0xa120aec50d0262)))) (q (q (q (w 0xdd406d416f8556 0x32843b8879e81b7 0xcc42d481e915e6 0x15f429380e701ee) (w 0xbb42cd8cd70886 0x14f435582d305d6 0x184c0de86068333 0x45c61384df03ca)) (q (w 0x111c3ce847908f6 0xfda08bc53d0112 0x181c31e89c10746 0x38422589b91596) (w 0x11e20dec03d06ea 0x832116c53d0c26 0x10ec48c80990b02 0xf43578c99045a))) (q (q (w 0x1e8c615422d8392 0x8b443a88d911b6 0x45c0de8c951932 0x1bc25984b5095a) (w 0xc7418d80d70af6 0xd41ba86af0332 0xf42fe80db006e 0xf435f8296822f)) (q (w 0x276a08bc11706ea 0x6f655f82bf0ca6 0xfd410e80f10372 0x10ec225844307e6) (w 0x16a400785290902 0x17f406d853d006e 0xc6c0cd819f007a 0x45c1ba831d022a)))))) (q (q (q (q (q (w 0x184c0708606845b 0x309c3ce8b0309be 0x4541168089088e 0x1abc18e831b023e) (w 0x45c29e803d06ea 0x36c01b80350332 0xfda01ac03d0bfa 0x1dec2af82cb1612)) (q (w 0xa4c64e87670092 0x2b04078404986ea 0x335c18d877b03c2 0x35c02483750a7a) (w 0x335c2b7804881af 0x14f41ba80d7063a 0x112448682928093 0x20642cd8cd71596))) (q (q (w 0x3c206bc323063a 0x14f417284431032 0xfd456581bc81b7 0x10ec24e821d07e6) (w 0x309c294831b001e 0x25fc03480db19ae 0x66c06b811f022a 0x1abc01a83370092)) (q (w 0x14f401b803d06ea 0xe6c13b861e806b 0x29c3a886a9147a 0x133452b80770152) (w 0xef45ac8bcb05a2 0xc16e89011502 0x3dc09440378126 0x13ec54a40498336)))) (q (q (q (w 0xd61a6803480d3 0x12e451804b10cd 0x2b3c5b889011151 0x240445540a78d8e) (w 0x29e36380a716e2 0x1e64642404b8096 0x1a2c481804a8153 0x194c4f78085010e)) (q (w 0x14ac28b80350d5e 0x12e20e807d0896 0x17440258ad5061d 0x112c04280870d16) (w 0x2b5410c404b806a 0x17444de86070c1a 0x35e025844b010a 0x36e574858116c5))) (q (q (w 0x38608585c311d1 0x2d6405380db1155 0x2ba45b887db06aa 0x42e5ba88ae81b7) (w 0xcd457d81e907d1 0x42c679811796b2 0x2b8a085cae90d8a 0x3324382832f145a)) (q (w 0x24043c78585113e 0x47e049800319f6 0x22bc19784851069 0x36c2a8810b023e) (w 0x59c06b80e115d2 0x12c225852b01ce 0x240c01a86af083a 0x112c29589ef0a2e))))) (q (q (q (q (w 0x31ac4cb404b806a 0x2b2c19040d78096 0x45c45740db8756 0x3842f28cc90c86) (w 0x107435788350926 0x31ac037803501ce 0x1bc035857b0096 0x16fc20e81c903ca)) (q (w 0x36c03e81010ba2 0xd44f78beb01ae 0xc840258c6b0b36 0x31ac2cd803517d6) (w 0x8f454040d78096 0x33a06dc897114e 0x35c2dd40cf936a 0xd4357807d083a))) (q (q (w 0x18342e882f881af 0x14ac5f5831c81c3 0x31ac2cd80d706e6 0x12e01a844b0096) (w 0x35e19b86e70581 0x42e025841d00fa 0xfb41f381c11539 0x1b5411a83d90c1a)) (q (w 0x42c2258a63091e 0x862025cd030096 0x16a425780850036 0x6fa085c63f09ae) (w 0x297a085c10b1956 0x170402741178cba 0x321c458404f91ca 0x59e00182e6823f)))) (q (q (q (w 0x28520ccc09311f5 0x24c48b41bd8126 0x87604987108433 0x1da02ec09300b9) (w 0x1c4a03bc0030126 0x1c12116c0030126 0x189a11ec0030126 0x2a1a13bc0930006)) (q (w 0x23da142c0030126 0x243a149c0030126 0xc37f42ab8006 0xb26001891a857f) (w 0x295a004c0030011 0x242165c0030126 0xc5a740918006 0x24c5d942e58126))) (q (q (w 0xc5c342e78006 0x24c5c142ed8126 0xc0b942f98006 0xc49f41738126) (w 0xc660018644861f 0x2a62199c0030a11 0xc03c43358126 0xc19c40798126)) (q (w 0x24c00181068673 0xc049808a820f 0x80600182008117 0x2e7a1a6c0931801) (w 0x24c09943578006 0xc5e341338006 0xc513435d8126 0xc18343698126)))))))) (q (q (q (q (q (q (q (w 0xc06043078126 0x24c1d040c18126 0xc07243718006 0x24c0e940e58126) (w 0xe16049891483a7 0x2c421c9c0930e31 0xc21e43a18126 0x24c14143a38126)) (q (w 0xc0498b388507 0x24c0018298875b 0xed60018ac88533 0xf26001809316c9) (w 0x12c21f4c0930f75 0x24c25043ef8126 0x24c1e344018006 0xc21043c78006))) (q (q (w 0x24c62c44098126 0x24c139440b8006 0x24c0a642738006 0x24c2f4414d8006) (w 0xc0498b80882f 0x24c00181248843 0x24c00180b8824b 0x108e0498b208173)) (q (w 0xb7a049c0930325 0xaac0de40038006 0x21ec41b88a08327 0x47c35442df961a) (w 0x10f66408308886f 0x239c4468351113d 0xd9c4e789e4888b 0x14745ca446b8112)))) (q (q (q (w 0x197448486c688eb 0x221c55f88a888f3 0x120e2ec863c88fb 0x23a244c18909ed) (w 0x1604415408f84ee 0x4cc1cb448f91ba 0x174433c863e872f 0x5f414687848927)) (q (w 0x129e2bb88048943 0x16a2257c5a51885 0x2d0c25044b19776 0x3f43ef44a18de2) (w 0x1dd414240fd81aa 0x5f411f89a28967 0x5f61b28be30de2 0x102211fc76b0525))) (q (q (w 0x7f212bc25704aa 0xc721b2c28512c2 0x170421b440982ca 0x12d411a88e2896b) (w 0x57c0b288151312 0x1ecc46584fb0f6e 0x8d619b88d50dce 0x11bc26b84db0269)) (q (w 0x1b9c5538b4707a2 0x170452788a0826b 0xd9c04d44b591c6 0xfec1fe84b5170a) (w 0x26e19b88d509f6 0x13ec04d83d7086d 0x170419b88d51196 0x18ac36d409b91c6))))) (q (q (q (q (w 0x4d404d83d10e72 0x193c0b18235111e 0x1b9c36087b30f6e 0xe9423b8c728137) (w 0x1b7a09ac3370752 0x21ea11ac79116a2 0x8d40d2837f14de 0x1b4328828d0eaa)) (q (w 0x28dc25c88e30c82 0xac448542358dce 0x1b6c36e87910ce6 0x280c3738235111e) (w 0x15c44a088ca846b 0x239c2e4833711aa 0xf441eb811f11c6 0x4044ae8a3287fb))) (q (q (w 0x17c29584f70203 0xf6c1eb83d917ea 0x1b9c360809b046a 0x1b465c8480886f) (w 0xff421b8bf500be 0x1b0419b823507b2 0x1b7204dc09b0dce 0x1f4c4df8bf508de)) (q (w 0xbda04dc6e70136 0xe0c57e4235840a 0x193c23081631432 0x22641be8c050f6e) (w 0x27fc25c864d0796 0xe0c5ba88d28707 0x7ac25c864d076e 0xe0e46a8ba913fe)))) (q (q (q (w 0x19cc28f82bb19d5 0xf5c53f895911ea 0x10542268c988577 0x264c55288b687fb) (w 0x19044ff44378192 0xdec55987f888df 0xc223bc437110e 0x15f43718a43184a)) (q (w 0x11de21b888708ee 0x7ac32e846f145d 0x234455988b708ee 0xe4421b888706f6) (w 0x233a1c8c437110e 0x221c1bd83910622 0x211c42e4311886e 0x230a188c6f10622))) (q (q (w 0xa12188c31106de 0x1cb445b437b8e16 0x1abc37883828723 0xc442d585b90707) (w 0x58c240443783d6 0x58e3788377052e 0x141c2d58311086e 0x16ac1888054852f)) (q (w 0x1bc41c18013135a 0xa5e14b88c30b56 0x234a1c1c6630525 0x33f421bc88701de) (w 0x233c188887306fa 0x3bc439446f852e 0xf2c04a87a688ef 0x233a04ac36b1342)))))) (q (q (q (q (q (w 0x7ac2dc8297176a 0x58a14bc46f0622 0x10dc37489ff0942 0x541888873052e) (w 0x9cc5784311852e 0x1d244228b2f0d32 0x60409642738caa 0xdfc63e412d82f2)) (q (w 0xdae1ac8a4a82f3 0x1e142b482650869 0x168420942658aee 0x5e221ac07d0896) (w 0x28402a40d981b2 0x110c18f417997fa 0x10cc0ed431f81a2 0x3ec18f8bfb0256))) (q (q (w 0x4aa18fc57704ca 0xc7c2eb80d103b6 0x13406c876704ca 0x15a4050817906fe) (w 0x1764253854c82f3 0x2bcc292431f8bae 0x76c24d8261001e 0x11be47882fa886f)) (q (w 0x2fec0248437081e 0x1134558404986fe 0x2a8c1ea82fa886f 0x2f8408a852885f7) (w 0x16a46268c8308da 0x34421b82fb001e 0x99416780490a32 0x2ff405087850aee)))) (q (q (q (w 0x1261bf831f0ad2 0x76c4ab89d11159 0x16043d986bf04ca 0x15a445480a11156) (w 0x11ba08acbfd1166 0x14cc0bc81150886 0x12c433f847a822b 0x175c21b8bfb01f6)) (q (w 0x3ee29984330886 0xe941f983ed0251 0x3ec17b80d103b6 0x15dc2b4826504ce) (w 0x2ff405081150f0a 0x3463d985330d7e 0x2f8424a84b10a45 0x3ee1338c7b0936))) (q (q (w 0x22944558a291241 0x3ec0248c6f00aa 0xc7c3c285770ad2 0x28429986bf01a2) (w 0xcc2024c7b317fa 0x248425b85830332 0x230446b88a311ca 0x2352068c8df0fc2)) (q (w 0x28446e88bf07c2 0x19744f040fb980a 0x31fc05381158c36 0xcd20bcc0a10253) (w 0x118c1dc82810852 0xcb4186830b08ca 0x3440cc81050212 0x160c45188910fc2))))) (q (q (q (q (w 0x24842bf88e5096e 0x13c42db819511ae 0x2b2068c8df1182 0x2f407481370a06) (w 0x228c024886701a2 0x5e446b88b31122 0x2b63128bfd0142 0x2ff460288eb18aa)) (q (w 0x2b40248bd681a3 0x9da056c0d101f6 0x13c1f483a30cc2 0x1f8449080c70b06) (w 0x219c1ad88b31442 0x224447288d70092 0x23ac46080a111be 0xe4a068cc0517fa))) (q (q (w 0x13c2e080530c92 0x1f8460d81c9153e 0x14e13888eb11ca 0x10a41d1821906e1) (w 0x14c43e8b41009e 0x9c41338583032a 0x1e1449080c70b6e 0x28446f84f10fc2)) (q (w 0x30145fe88e51182 0x14c320804e80a7 0x219c2b488d701a2 0x2ff40508c051122) (w 0x2f7445d40538092 0x13c45df40d19172 0x15a446788b710ba 0x1a7c3a9822e81f7)))) (q (q (q (w 0x16141df827704fe 0x234363896b0b0e 0x221c45484f10cba 0x41646788b711a2) (w 0x2362084c9371155 0x7a41f0861b155a 0x2b41678367049e 0x15402886110f0a)) (q (w 0x15a408280d10212 0x2ff460280530092 0xf8406840ad8142 0x197448283a281a3) (w 0x234442e87cd01f6 0x14c2b480d1116e 0x31ca068c0a10092 0x18c412283a9141e))) (q (q (w 0x34430d86c9076e 0x15e43c286bf04ce 0x14c3d98bfd0142 0xc72029c0ad0ad2) (w 0x91405883ed0952 0xbac2b4878504ce 0x313467340ad8f66 0x1fc2eb86390c7a)) (q (w 0x2ff43d983ed063a 0xc5c1fb40b184ca 0x6940078c910562 0x18e431e8a0f09b2) (w 0x228a03fc07f0bae 0x29c472887d14be 0x2b42eb86390ca6 0x20542bb80830ad2))))))) (q (q (q (w 0x1e1458980b100fe 0x2845fe82650af2 0x297445140d180a6 0x3ee05388e510fa) (w 0x21f445181f51525 0x23ac46088e510ce 0x41408a8c7e820b 0x34424d85bf01f6)) (q (w 0x1fc19088150392 0x301458980830162 0x2b42b482650142 0x15dc3c2857917fa) (w 0x14cc35b407f80a6 0xc54189851b07ee 0x3c6268c910562 0x18f4507841109b2))) (q (q (w 0x1fc355859b0c72 0x14c3c28bfd0142 0x2c61ba8ba680ff 0x21f408284f1196d) (w 0x237c4608867009e 0x2c402889290252 0xa1c1308be3043e 0x15a4132878500fe)) (w 0x2b45fe80a1180a 0x1fe3d986bf00a6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,10201006085),(1,1787965339641208836),(4,1842008533760098308),(5,136904701649097),(6,855784545857093782),(7,13825851550),(8,128656283115592),(9,16711630906),(10,17114800363),(11,981874339568910491),(12,954870335467126933),(14,140201558532199),(15,30789882634260),(16,100063678734341),(20,76775054542658520262819899),(21,136904634491092),(22,55012803252497520815956116),(23,8818399453978650075290),(24,9408961002557585277109),(25,6715430084533388771479),(26,905323592807555193),(27,4685738737890257813528),(28,959377233696678041),(29,16712024283),(30,110513066680473),(31,130307631521961),(32,1053942374067675190),(35,145138219417609),(36,129206911926425),(37,9408879919618927796345),(39,9372063008610910716012),(40,13423018121),(41,1058472370565087412),(42,1144037462735388731),(46,1842014031989407748),(47,17114579143),(48,15168135351),(49,6577037348),(50,127006143865001),(51,382836758209134617),(52,56630956433458),(54,15906717853),(56,13691617436),(57,1053968768722395188),(59,222656339492894),(60,32644797501184030200266770),(61,1040456322788032693),(62,127008492921033),(63,129208053047496),(64,1040444775902650537),(65,959378882964111529),(69,2804202359321729925138),(70,69822948220969),(71,29017208394613598349279262),(72,2877899259225504448536),(73,614054530138126393590352691218),(74,1153058408435769527),(75,99517077889177),(76,128658296528990),(77,17114792056),(78,136903023509662),(79,13020446739),(80,1925345),(82,113262516986030),(83,8265123232007442129006),(84,7822149156164592656533),(86,129206911983797),(87,524942193923226597285644402839),(89,106664641708181),(90,1053968765165510747),(91,106664641708183),(92,3136252766445296173060),(96,3984960637415683489810),(98,1490718417781882920),(99,6510305359),(102,8523620431),(103,8818602140154358710430),(105,131407411994782),(106,13020618931),(107,140203437850836),(108,7969952817075417489561),(109,67707889633700758946832468),(111,616563660768700034604783272088),(112,1058472919515340958),(113,2040027),(114,382843905034723349),(117,102816283967647),(118,1252017190694215698),(119,7181082665),(120,873797844385079445),(121,127007083274393),(122,69823066997088299727077529),(126,8486376073401455673506),(128,70730646769482712434802839),(131,17115392661866712007551027287504863236),(133,2832518628077456044809206486789935110659834023),(136,815249400095481924),(137,8670929080881868193941),(138,8486511200078215897183),(139,69825901027369),(140,140204444598494),(141,8523413686082866700457),(142,140204444418232),(143,1116994974384062515),(144,9371954905718522077256),(145,382838957366747161),(146,164709294716178710696158907028704004816900),(147,4685725226541284319257),(150,7969822189595540005000),(152,6899883994126542921810),(153,225328059175747842285173432324),(154,77077655112591486408278172),(158,873801142919995547),(160,873801142920011931),(162,986394983572717723),(163,128654940938292),(164,981891931754954907),(166,4685905389768638054430),(168,85232590976020240381853719),(172,1008898684031033397),(173,140200014946470),(174,539805937096749369328820437012),(176,67706635115487758793293976),(177,9187487474884883685544),(179,163425616602537183590800834564),(180,252231819058225183),(183,11879669928),(184,77380624522849018951983189),(185,2251582701816766806388228986699829),(186,65289853477496115269173400),(190,9187528010578118746264),(193,981889733067243675),(200,4631060530),(201,22972025741072761161400324),(203,124801952571430),(204,255039224581488759049782706180),(206,1153061707440324767),(211,140754602959061),(212,459394102711345189),(215,10847144907794861588519),(221,1013431976446263456),(222,1747438439814627332),(223,819750801170038951),(224,819753550150434983),(225,828761843815850066),(226,116560783286356),(227,136903896236219),(229,16711950489),(231,140202833723566),(233,64469099436978589936927293945808093188),(237,106663500783767),(242,94569275629730),(243,17114685665),(245,17047691390),(247,12027741046407094935587),(248,16711876777),(249,69825900961833),(251,6912598051),(254,10846928735012546469922),(255,10847144907794660253730),(256,1787979085415464964),(257,8523227183),(258,909835989534924979),(259,855785096552456355),(260,1040455772226789539),(261,855784546461147305),(262,128657490919460),(264,905332938790838430),(265,124259109716151),(267,127007083389097),(268,1769956437951479812),(269,1035923583082487970),(270,1783467236833591300),(276,112162065686684),(278,220457316237342),(279,1369164108997689384),(281,77379296190627687076954265),(282,909835989534859443),(283,122608097312927),(286,224855362748446),(287,178675874381854),(288,8523413698176286384255),(289,7248601135),(290,1058450378587521197),(292,16712007861),(293,382836208453361689),(294,4706088536082561945644639861358728),(299,264946674236744958718098243588),(309,129205166956698),(310,71335294344902343740719266),(313,80824969478669680582621227165645790203410666819436548),(315,213860246470686),(316,1053942371987136553),(319,7382630445),(321,269893900294860121152183107588),(322,217708537167902),(328,581901641235950890175106957470),(329,215509513912350),(330,1040455772226789415),(331,139654688620634),(332,38085258972482823352860702),(334,1933537),(336,1053954476615459010),(338,129208119910581),(339,8523595823),(340,17114603703),(341,1751936541212688388),(343,1153022670952243360),(346,117110136447129),(349,140754603155639),(351,1787965338231652356),(352,1153050162501468372),(353,1153061708312830135),(354,46734613487624),(355,1369121227842879528),(356,1769950939722170372),(357,2251540603391880423469506143387666),(360,571987942693027871),(364,589330490434385281800417427618),(367,1116992775226982457),(368,69823657279386209679065238),(369,5503410211),(370,314460346836157933512206548996),(371,1765480878152605755),(374,210473382429295761661194567684),(375,8560329705972116644008),(378,140203772371034),(379,13020651699),(380,1724197950976484913884095781765124),(387,3542202753600092225566),(391,216060678782980),(392,16711893082),(396,1751946989861617668),(405,8523489359),(407,8523702346),(409,1769961388371099652),(411,2089179),(412,1765463286167887918),(413,270248416993779748),(415,8781690619464139595927),(417,7181443151),(420,70125962633868248935350408),(422,255041340828965974745089818628),(427,213861655527428),(430,1765453939111059511),(434,23576045938032805247467550),(436,25692477878183988486750212),(437,544964695325745172),(439,16711852201),(444,136901949874344),(445,145690525548574),(446,16711639221),(449,1765480880367058974),(450,22971398560786952654913540),(454,1148541614937473177),(456,981894677110931541),(459,15121510078610121330982277054583816196),(460,9445881513948143263904),(463,900812291632070709),(464,14499604759432074272772),(470,25692219515670119061798916),(474,29319919320730388876435460),(483,2877975834164675854366),(484,486445390309531676),(494,927844339857899690),(495,16711991515),(496,69825498669129),(499,860287595661549730),(500,213312570884100),(501,1040455772294119619),(503,4058747591719349616644),(510,76775497467204114939699395),(512,2576101250941131395784070798860322),(516,101167217918109),(517,14352053331438477058078),(518,1468225710895726663),(521,8560329705974935371934),(523,14315015712157244555268),(526,127008694321353),(528,3136320331435426938884),(529,22971214034791723016847364),(531,8597038523444263968928),(535,11953868503918762827842),(536,16712040673),(538,8560329705974667059401),(539,1058470171139145923),(540,130306356609221),(542,55011733147632578970664996),(543,1468216364308684866),(544,1468229558850871362),(546,9150639002940380889145),(548,130303403532450),(551,69823804943418487947124798),(554,7969952816527608037528),(559,1071985919501590726),(560,1121519466746175657),(563,128108004450501),(565,100617059377312),(566,855785095881367712),(570,128651384258671),(571,981877084924887093),(572,69826236964943),(574,8043636193531093532724),(575,441402796966076469),(576,1153044664540627100),(577,1062978718233084067),(580,1004402784475480215),(583,9150593983982980759647),(585,1058472919918264490),(590,17181221013),(591,1144042958414012440),(597,128658296529007),(599,140202028425417),(600,76775054691296551969972394),(601,179775386009630),(603,56630956286002),(606,51683154108442),(607,7248601167),(609,900819987542556726),(610,1144016572014116915),(611,8264979114616651776094),(615,17181794529),(618,1040445327000658083),(624,918833841732681881),(626,53332421501005),(627,140754602934459),(628,65289410679062857581273236),(630,136904701624521),(633,69825901379663),(635,819753549076562071),(636,14228693186),(642,1008922878186094683),(654,16712024175),(674,16711852185),(677,8781690621113876734121),(684,7969952763191696465961),(685,905316444572688534),(688,13624139883),(693,9371900854832250650687),(710,8523571279),(716,140202833862830),(717,13020602547),(719,589329584920143750655992324146),(721,16711901371),(730,69825498570814),(732,8043618184635377246298),(733,74961924220797439194628246),(738,544968543952085028),(742,8744810636067617390746),(743,58829979541554),(750,59929088639026),(760,1148535016458141849),(762,7859186774895196782754),(763,128657893728352),(764,9445782405618880258208),(766,117111478722713),(767,70126220951332925597876386),(781,1035951068121260128),(782,382851601817575460),(786,102266796671027),(791,15705358435),(792,8781713157803174486186),(794,9371765728147974070329),(797,69825901060143),(819,954873082366435352),(820,486447590541058127),(821,58830784749615),(823,274750365541539848),(825,17114587310),(827,1058464672977010871),(841,876612),(845,15168192699),(846,91882421060840776687517736),(856,101167217156147),(857,116558635663509),(858,117110270763161),(861,5704925251),(870,4685896363877215911983),(872,7527100343922078220436),(873,756674562896650293),(875,4464494904794943995929),(880,7969853728537095381128),(882,46733002711075),(884,17114800353),(891,6715425574333000073240),(892,7181492294),(893,481941791085076530),(896,69825297047599),(897,6789217024539443740745),(901,3252489),(907,59379332751380),(909,14966317163),(910,12818833511),(912,140751784026265),(913,102816686710948),(914,15772082339),(915,46734411997225),(916,1486237360290619461),(918,7181344841),(919,16711876789),(921,3219739),(923,53881774465043),(924,104466155389085),(929,3219755),(931,1071985919434211494),(932,59380809392202),(933,3219787),(934,3468397758507691499571),(941,927842690590482582),(943,215509111209993),(946,1117009269243183173),(947,15906726044),(954,3252551),(956,3320792278522405650501),(959,15906644140),(960,1843372),(962,1745068),(964,1153061706165239911),(965,8523224525002509672598),(967,8523309103),(968,131407344877727),(971,100617462063273),(972,954870333856481429),(974,819750800968704165),(976,69823804902848700724215863),(977,1144042963245850720),(978,104465887043737),(979,12550856858),(980,16040058974),(981,140754200363221),(983,123707810316448),(985,17181794517),(987,17181794460),(993,100617461932185),(994,1153061707843354831),(997,69518842897453480176689193),(1001,17114652847),(1002,126455917600820),(1003,140203236180022),(1007,69520023853916902279889046),(1009,7382851658),(1011,140203706294494),(1012,1053958869560975444),(1014,306275564543836180),(1016,15168135349),(1018,1071985919098699949),(1022,1044962122311188519),(1024,7010605021207184343207),(1028,74962182506741867878875302),(1030,7181082669),(1032,118761551593629),(1033,579387977797812130688010534940),(1034,12282405012),(1038,1053968771675185248),(1039,616563660768700034603843747992),(1041,11216115846105631408168),(1042,1022421581300048022),(1043,7822239241351279034422),(1044,1053958874460487732),(1046,102815948365978),(1047,140754603040951),(1048,46734747344921),(1049,1153038616017846344),(1055,17181786269),(1056,572010485097390135),(1057,110513200767071),(1061,7181492262),(1063,50033483751449),(1114,981901280421765192),(1150,1008922878186094661),(1151,270246767524782099),(1152,69826370822199),(1153,104466155479194),(1154,69825498177561),(1155,74962182506741866738270393),(1156,7248535631),(1157,9445741876521574203550),(1160,1040435979809603753),(1161,252231819058339862),(1164,9371981917425580884038),(1166,69825498406943),(1167,8523276335),(1168,6510329929),(1169,15772475570),(1170,3800308533151081603113),(1171,140754200305848),(1172,815246651652620424),(1173,69825498374175),(1174,8264952076524132671509),(1175,810740300024061992),(1176,1053965470187978848),(1177,130857454854339),(1178,140754603040943),(1180,7382851626),(1181,842270997188960350),(1182,1008916280176787514),(1184,53882177364018),(1185,7248601124),(1186,53881774612516),(1187,113262516822174),(1188,2089196),(1189,117111478861974),(1190,6107602949),(1191,58830784970802),(1192,30789547139077),(1193,7822320290746912620597),(1194,8302007703607811686536),(1195,127007888842902),(1197,126457461932231),(1200,3252519),(1201,59380540809289),(1202,1144030867007455301),(1203,1884165),(1204,59380809244745),(1205,8523669566),(1206,53332018798600),(1209,16040058942),(1210,1040432131384615062),(1211,1035937872303890526),(1213,128658296528958),(1215,127007083143318),(1216,131405465510039),(1218,104465887043734),(1219,69825498669118),(1221,140204444549301),(1222,252231819259576340),(1223,7527100343922682306716),(1224,140754200363209),(1226,5704851492),(1228,140754200207544),(1229,136904768757976),(1230,140754200354985),(1231,8264997130117961703576),(1235,1058450378587480218),(1236,8523472958),(1237,1040455223880523926),(1240,837769598329438290),(1241,140754200232117),(1242,1058472921193373862),(1243,1153061707239243950),(1245,69825901084719),(1249,8523669542),(1250,6912786470),(1251,7382818886),(1252,8523669574),(1253,6107602964),(1255,13825990839),(1256,8523669598),(1257,499930348655099951),(1258,1062978719843999914),(1259,122602056712224),(1263,7248453700),(1265,53332622778400),(1267,129208119943349),(1269,11073658953),(1271,100065961246871),(1272,12550856857),(1273,136903761068104),(1276,6912647213),(1277,7248601156),(1278,102816485294234),(1279,2040044),(1280,12818833518),(1281,17114603710),(1283,59380205264969),(1284,8523620383),(1286,1324112719359836199),(1288,8634085142770878160966),(1291,91816603738210),(1293,14899789847),(1294,7181344845),(1295,102816485245076),(1296,265743167897444377),(1297,544969643463712790),(1298,136903493410975),(1300,959368983734902842),(1303,60480388079689),(1304,17114800281),(1305,1053968769662468258),(1306,7248633892),(1307,140753394712760),(1308,53332018798662),(1309,8523702366),(1311,46734747541533),(1312,7382851664),(1314,140754602025055),(1315,12818833502),(1316,5704925257),(1318,7822248249102035017880),(1319,53881573138485),(1320,60480320970825),(1321,60480052191267),(1322,1035932929870848162),(1324,59378191736873),(1325,752135226389880882),(1326,495452590436704297),(1327,60480052191273),(1328,3136198723250170396697),(1331,123709957791897),(1332,71636677060415880300822680),(1334,7248076835),(1335,59380540547113),(1337,1058448727709048926),(1338,1067481766225600674),(1339,572023676820955167),(1340,140204444418229),(1342,1040435979809628329),(1343,17114579127),(1344,69825297080375),(1345,382846104058011673),(1346,7969898756287098986646),(1349,102816485245081),(1350,876580),(1351,6107603017),(1352,1058470169394167970),(1353,4464440851153048338457),(1354,6912884786),(1355,252231819259592726),(1357,1121524415756566713),(1358,828761849185231011),(1359,544964694386090003),(1360,126456052408487),(1362,5704851476),(1363,1153061708111864030),(1365,6510157856),(1366,7382818854),(1367,1153058408301666473),(1370,11476516971),(1371,123156108107928),(1372,13355704423),(1373,954862087989067925),(1374,1071984270166999111),(1375,104466155479210),(1377,14497136735),(1378,252230719546728493),(1379,58829979689010),(1381,11476992165),(1382,129205368479907),(1383,69826371133531),(1384,104465954111521),(1387,15772065955),(1388,128657088421972),(1390,1071985919501590729),(1392,9371954918371161129135),(1393,7248633924),(1394,140204444393625),(1395,16711999657),(1396,1053944579600932958),(1397,5503361059),(1398,102816485318825),(1399,3136315825087289139237),(1400,1459212463790161989),(1402,9372062984418836283486),(1403,1008928922883293336),(1404,69825901371471),(1405,819747501359702073),(1407,486421748863377444),(1408,810731503931039785),(1410,77379517452465835387109532),(1411,69825901060151),(1413,279255616248537126),(1415,69826169495607),(1417,117110136520857),(1418,92367500042293),(1419,64080447956958929583538230),(1420,126458065084500),(1421,5704925261),(1422,810737553594581141),(1423,3505160627971728752671),(1425,124258572878019),(1426,100617462005913),(1428,571989592027619366),(1429,53881573171253),(1430,127008827957397),(1431,7382769741),(1432,1071983720075387046),(1433,981897980142665818),(1434,110514207645849),(1435,265743168031735830),(1437,67405584396329904000663703),(1438,1153058409308397769),(1440,360328106927792153),(1443,1153061708111863998),(1444,7181320242),(1445,1153057858343862378),(1446,100617059377302),(1449,382838407678042141),(1450,58829241180201),(1451,69826169806939),(1452,571989592027619350),(1453,878304194133917875),(1454,127007083389081),(1455,56630352240693),(1456,628943666177924526870420431049),(1457,1053962168095858778),(1459,70728359238069996310945845),(1460,122060287697049),(1461,122060086370457),(1462,140754603065569),(1464,8265123229804727623734),(1466,8523702334),(1467,140754200355017),(1468,59379332751396),(1469,16712007864),(1470,5704687635),(1471,1076488969238724799),(1476,140754603040975),(1477,136355146301539),(1478,46734747705364),(1479,8486403049913471115334),(1480,1153061707239325847),(1483,837761893560393765),(1484,842272647731691668),(1485,1144042960293060660),(1486,127008492822678),(1488,1035926878865449012),(1489,15503630499),(1490,128654940856372),(1493,1148531167496405044),(1494,1035944471051493460),(1496,9445854488504638701736),(1498,16711950517),(1501,122608097247391),(1502,59380205002793),(1503,53331682893849),(1505,4021773044826891501588),(1506,382851051658977300),(1508,873787398823288983),(1509,571987942693027887),(1510,106663500832919),(1511,88255385108873683681992741),(1512,4058644014976307970095),(1513,122059280867481),(1514,58829375496247),(1515,819754098429468729),(1516,77379517601088471381123228),(1517,122060287893705),(1518,69825901371483),(1520,119860459299015),(1521,12282405028),(1522,70126220951325229083672742),(1523,16711852213),(1524,1053958868487168084),(1525,819742003801809045),(1526,1044962119291134120),(1527,1071985919098577069),(1528,1144042962441273470),(1529,954855487160614965),(1531,1067452629435916436),(1532,136904701550761),(1534,17114685653),(1535,463901551501918253),(1538,16712032469),(1540,8523224525002509721750),(1541,7181205540),(1543,140750039220407),(1544,140204444418231),(1545,58830785093705),(1546,9371981917420815867958),(1547,7821878900598222798888),(1549,1062944631225131172),(1550,7822239241349198676025),(1551,97318457376933),(1556,100064014581814),(1558,1040440927007817886),(1559,1076487319434092694),(1560,1076489519061254295),(1562,127006949236919),(1564,58830784749609),(1566,100617260679327),(1567,382836758209134611),(1568,1153061704621752489),(1570,104465886920857),(1571,60480321019942),(1572,7859231810341714550933),(1573,9372062984418702459000),(1575,139653681233988),(1576,53332622417945),(1577,46734143496233),(1578,9371765743541136859193),(1579,837768498012176421),(1581,1053965472335724640),(1582,2039961),(1583,16711876791),(1584,7379517383580169338937),(1587,9371900854832117121108),(1588,12027718541053744701490),(1589,999909631282561182),(1590,828761849185280169),(1591,9371954898027645567102),(1594,9372067508909453508776),(1595,1040456322788008085),(1596,14228717765),(1597,8707921672961711890605),(1599,1035930181091450974),(1601,1062978719843958959),(1602,106663500767381),(1604,837761896848769077),(1605,382851052867067929),(1606,100617462030500),(1607,873802793664045225),(1609,8633913994994082898026),(1611,8523251547150365376687),(1613,117110539198617),(1615,1117002666804420677),(1616,1040455773703495846),(1617,15101321390),(1618,15503679651),(1619,8265096218106527268922),(1620,954862088324022309),(1622,1053941280126369860),(1623,7379508330748766109748),(1625,1053952276450418746),(1626,77379517601088471179796636),(1629,60480387653673),(1630,104465887043750),(1632,441397847687356455),(1633,1153045211477516441),(1634,8707921645471974891683),(1635,6862999526923884249145),(1636,128655075156022),(1637,1008908583192756275),(1639,954852741670437013),(1641,102816284008602),(1642,8043735262827290992661),(1643,999917878022414515),(1644,55617229322867031479206024),(1645,6912663599),(1647,1053937981793280162),(1648,954863183741919286),(1649,1121524965109874900),(1652,5704671252),(1654,128658297053311),(1655,1058472920522178747),(1656,128108608413877),(1658,129208119894194),(1660,9445800442010575241368),(1661,9371999954914773827643),(1662,16712032481),(1665,17114652895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2174530 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c606180cb0325 0xa4a068c2ab0e79 0x2a6c3d540fb8e86 0x6dc10d41059332) (w 0x4a615981be8213 0x28ca05ec0bd061d 0x5041d341378f32 0x222c07788e082f3)) (q (w 0x28461c819390ee 0x151c4cd860f0e5e 0x3bc43f41958016 0x6562a3872f032a) (w 0x7ac3548553065d 0xf7c374862f052e 0x21ac43482d50016 0x1b3c2a3899b0c1e))) (q (q (w 0x28428e81eb032a 0x6562a386e90e5e 0x21e444f89251119 0x1cbc0508193032a) (w 0x183c37786b90696 0x65600585471336 0x332443f8a6f10d5 0xedc1bc8013077a)) (q (w 0x1cbc0508193032a 0x183c374800b03d6 0x317c005c5471336 0x322c41441958a8e) (w 0xa5c27d80a10856 0x22ea0d2c6e901c6 0xe7c27d899d129e 0x69444188bd05ae)))) (q (q (q (w 0x38c14b80a10dde 0x199c34941a58dd2 0x2840e581a510c6 0x21c41c08926834b) (w 0x28446486ef01de 0xe0465485e4837f 0x2b642e185370d72 0x4c37781a51192)) (q (w 0x6545da85710142 0x6fe0df8884834b 0x218c4ce8a8310f1 0x1bbc4a08ac70c5e) (w 0x27cc35c41cb8396 0x22f4077886f0702 0x168c14b85ab0396 0x33f40df86e90dde))) (q (q (w 0x22320e5c37d0ae2 0xdf40df81cb158e 0x168c14b8cfd0ae2 0x25a444b41bf8dd2) (w 0x20a20e5c89f112a 0xdf40e581bf05aa 0x10c43208cfd0ae2 0x2562d18094837f)) (q (w 0x65437781a5037e 0x69652488b8832b 0x28e051814f0271 0xeaa099c13302cd) (w 0x640ed41398306 0x59e15f877c829f 0x60e44680c910c5 0xb1c0dfc0770eb1))))) (q (q (q (q (w 0x1a842d7829b0b06 0x1394597864909de 0xb5448941cb80b6 0xb74093814c8437) (w 0x21744548355077a 0x99637d88ca843f 0x1d24334848b04e5 0xa5e5b8892084e7)) (q (w 0x228c0ca889b0056 0x21fc13c886a8537 0x22541b7829a84f3 0x54664429b8c1e) (w 0x183c14d889512c6 0x225c44e838116f6 0x1ab214dcae706de 0xa5c45142b398ee))) (q (q (w 0x226c5bb87d7112a 0xa5e0ca86f101c6 0x2c5a163c6f11679 0xa6c62e86150492) (w 0x1cbc41342fb852e 0x226427d8c5d0a76 0xbec44b82970056 0x38c60a88988057)) (q (w 0xa5c0ca889b0d86 0xa5c14d8bb085f7 0xbec45186e30056 0x3324537887e861b) (w 0xa6c4358bfd0e5e 0x2274015830d0a82 0xae17d88a3052e 0x73a14bc59b1521)))) (q (q (q (w 0x2db20e7c6810d06 0xf1a0e7c1cf0dda 0x1aa214dca09019a 0xbee21285df0006) (w 0x21720ffca6d03fd 0xc4446a8355007a 0x5840bd875a861b 0xd7c17489cf07ee)) (q (w 0x87c16e8bca82f7 0x87e454831111aa 0x1bcc360828f0efd 0xa7c3a583388627) (w 0xcac2518407091a 0xcbc3118b751476 0x170c32b8a410d26 0xc5e05088d30c86))) (q (q (w 0x21cc61c804b11a1 0x226401a8a6906e6 0x230c1c8831111aa 0x15c4360883f0f02) (w 0xc4c5f1831711ae 0xc7e05086f311a6 0xcc65ba84cf11a5 0xcd61ec85990fcd)) (q (w 0x292198c6f30661 0xedc19840a5879a 0x2262198c33511ae 0x2f8430387a1041e) (w 0x2fbc3fa88a90b72 0x2dd446985d10f02 0xc7c4b588d10ae6 0x15d42b98232866b)))))) (q (q (q (q (q (w 0x8a2119c6f30ae2 0x1bcc3d783f90342 0xdfc10f88988343 0x235a10fc34b06ce) (w 0x15cc0d042298db6 0x16ac10f43718662 0x1bcc198822906e2 0x234c18f888708ee)) (q (w 0x8cc42e421f8142 0x23541ac835b10e6 0x8a618f88870622 0x1f8c49c829f0801) (w 0x1b1c0e881d9066a 0x2d8c11485e50d26 0x2db446b85c30c86 0x284469821f0712))) (q (q (w 0x87e18f88870de6 0x62c114c4df001d 0x6fc117418b857a 0xc5c0e788d6837f) (w 0x90c0628728845f 0x1a4c3108699097e 0x3164fc80ef0c86 0xbd406281e711a5)) (q (w 0x87c329831f110e 0x8bc468831711ae 0x8be17883dc843f 0x832119c6b3143d) (w 0x114c14842f58392 0x1b2436588d3022a 0xedc1748c3d16ea 0x235c10f8cbd139e)))) (q (q (q (w 0x58208ac35f02b6 0x1e944c283f701fe 0x2f8a0adc2e906be 0x58630c889905ea) (w 0x1b6a148c6e71215 0xf6437382910562 0xa46042821f11ae 0x2c3c1db8ab508f9)) (q (w 0xa4417acb6316ea 0xa460b0861905fa 0x28bc45b84af01ad 0x19041ed8653001e) (w 0x1b9c36086dd0db2 0xa4430c88d70ce6 0xbf417a821f119e 0x21ca0b0c1610c32))) (q (q (w 0x1cdc191807906e6 0x23444a185c10392 0x109421588b70096 0x20544ef8899085a) (w 0x1b040a581650c82 0x2ff437388c30902 0x584469831111aa 0xbac053404b843e)) (q (w 0x234432e821f063a 0x1e61b9804b11ae 0x57448284f30699 0x251445b803510ba) (w 0x1c8c46181c91386 0x170405380ad05d6 0x233c18888d50f9a 0x234432e8899043e))))) (q (q (q (q (w 0x584469804b11ae 0x1e603c80bb06e6 0x197403c8a5f10e5 0x226402588d711a2) (w 0x33c43d088a880f3 0x21cc1a982eb05de 0x235c356831111aa 0x12c44c80790ba2)) (q (w 0x22a20a5c16111a6 0xc3422587a113ce 0xd54048415d8ba2 0xe540a8815516b2) (w 0xa4c31c873304a6 0x1e3c16e83bd0ca6 0x16dc3f888a9014e 0x248427885870b0a))) (q (q (w 0x226446b815d116e 0x1e40a585d1007e 0xc4446a816111a6 0x1e6025821f119e) (w 0x7a415289c311a1 0x12c46b8079022a 0x792025c16111a6 0xbac190831d06e6)) (q (w 0x2461e189ba80f3 0x1032053cc6b03b5 0x195406241158966 0x221a0aec5c10297) (w 0x52e2e0804b0296 0x247457c81151391 0x1e2208ac9d10c76 0x5863738b89126a)))) (q (q (q (w 0x58446b81151655 0x1704454804b110e 0x87c467814b11a6 0x7640e880b8822b) (w 0x2e621585c1128a 0x10ac23284a506d1 0x25140e881d9140e 0x2884210414b8b82)) (q (w 0x52c023835b1916 0x17044a281d70856 0x1c1c18c850a8297 0x1f344a281d10296) (w 0x1704454804b110e 0x454215831111aa 0x14c60988d28297 0x45422b814b1186))) (q (q (w 0x17ac025821f119e 0x15e4144813480a7 0x1b9c1e886c10f0a 0x574469411597fa) (w 0x65a09ac04b110e 0x22641e380610546 0x172c21f414b8712 0x17b20aec5ef0be6)) (q (w 0xa143ba85c118d2 0x16140a582d50786 0x233c4b586c702ee 0x19740258887043e) (w 0x115c029811511ae 0x4d62f5813500fe 0x16b46748bc30d2d 0x217466a835b021a))))))) (q (q (q (q (q (q (w 0x148c295853d01ce 0x2e44e488b70876 0x233c18888d50f9a 0x15f432e88c3043e) (w 0x58446b89d111ae 0x43609a804b110e 0x19cc15b87390901 0x52e37386db09ce)) (q (w 0xf1c16a834d0d51 0x25ec57c85870546 0x311c0a588d71476 0x43446985c90caa) (w 0x17ac02588870f9a 0x4d446180530712 0xbe2086c21f119e 0x161c1a68a3f17fe))) (q (q (w 0xcb40fc81fb148e 0x226425d82d506a2 0xf441e580a511ae 0x4d4461810d076e) (w 0x87c46787cd00a6 0xc4446a804b110e 0x29452d89b480a7 0x2cca086c5d1076e)) (q (w 0xe9c1d2814104d2 0x153a09acacd05ee 0x18cc11a878508ce 0x3dc1d383a904ce) (w 0x181c30180cf0302 0x14ac0738a9703d2 0x33e1a885d10a46 0x33c22984510269)))) (q (q (q (w 0x87c16a8351021a 0xc4446a804b110e 0x248a067c05311a2 0x33c44c814185e2) (w 0x52e02988d10afa 0x35407f8c311661 0x26d44e78911001a 0x22da006c5d1041e)) (q (w 0x1e8421d844b1472 0x233c46b80cf1152 0x23442e8857d043e 0x1b9c553416180a6) (w 0x22a400681588303 0x235c0b0814b1132 0x12c443821f0302 0x5862be805311a2))) (q (q (w 0x1b9c3e987c5136d 0x65e50d8a228303 0x1b944068a3f0759 0x75c30e85e7187e) (w 0x108459541fb8b86 0x85c45488b716a6 0x170c0fd887300ca 0x221c02988d10f9a)) (q (w 0x3cc45b42358096 0x74400f894519aa 0x2f2c35482930666 0x8d4439889905aa) (w 0x23443e685c303f6 0x230c025888700a6 0x161c461816111a6 0x60446788d70b0a))))) (q (q (q (q (w 0x14c468857d043e 0x234c5b18a5082c3 0x235c46780cf03f7 0x6040b0807d116e) (w 0x14c468821f0afa 0x5460d78150846b 0xa4c142873312c2 0x2ca45ac8bcb0442)) (q (w 0x8d44548159077a 0x235c2c2858705aa 0x15f410f88cf0302 0x12c443805311a2) (w 0x233c00681fa835f 0x7ee02988d1043e 0x75c454814b0419 0x22640fd887300aa))) (q (q (w 0x58403e88b7035e 0x60446b804b110e 0x87c02988d10afa 0x311461a852a8297) (w 0x21cc42e820f01f2 0xd441ac835b1132 0x12c443831111aa 0x15f40a5805311a2)) (q (w 0x85c0fd88b68297 0xfda0b0c05311a2 0x504469416f82de 0x58402a88a91476) (w 0x12c0c0814b11ae 0x58610f805311a2 0x22a40678a3b11a5 0x52c0b088991502)))) (q (q (q (w 0x14c468818111ae 0x24cc11d8426819f 0x1b1a0b0c4510c0e 0x33c68188d70296) (w 0x278a0d7c05311a2 0x22dc483823915a2 0x30b407084131942 0x87c46783110b52)) (q (w 0x7ee02988d10ba2 0x21c0bf81610269 0x22a40868acd03f6 0x226416a83511502) (w 0x194c5b185d1001a 0x23540258887035e 0x340c46b814b0622 0x52e02988d1019e))) (q (q (w 0x180c1c3897f0c2d 0x1e9c0e0816f08a2 0x62411b8bbb026a 0x21c1e7818502fe) (w 0x33c68188d70b72 0xc4407788d30ba2 0x12c443814b10e6 0x42a09ac05311a2)) (q (w 0x114c26f8ca100c2 0x234c2e881350b52 0x52c43985b901de 0x235c0258887043e) (w 0x14c46880cf1a06 0x12c0448ae08097 0x234410f80cf1a06 0x74415f404b80a6)))))) (q (q (q (q (q (w 0x99c3c24053843a 0x106c4fd40cf8c62 0x4d6223800e8217 0xb7401b80050595) (w 0x1f0c4c740059352 0x2a743ef403785d2 0xfa20a5c2e9068a 0x2ef41b5830902ae)) (q (w 0x7ac475416183ae 0x5fe00988b082df 0x25209cc1390749 0x4f41d540958de2) (w 0x27209ec5d70c5a 0x1e1204ec3e507c6 0x57c1354189934e 0x13da0d7c9ff0ece))) (q (q (w 0x706291852b0a7e 0x81209ec6ab0279 0x7ee22884ed0872 0x81609483e70751) (w 0xe7405284950c7d 0x6bc09e82f706f2 0x8363b38c0508c2 0x7ea04ec67d0139)) (q (w 0x30140e3868d0962 0x7ee315862905ee 0x21c26f84dd0381 0xea415e809d03f6) (w 0x57c04a820d0c56 0x1d9c09e86ad0ece 0x21e0ca89ff035e 0x65404ec1c719c6)))) (q (q (q (w 0x11520e3cbf9035f 0x317451283cd185a 0x14c40e3809506f2 0x6bc16381af194a) (w 0xdbc0ca8460835f 0x110c20780de838f 0xbac17b84f70a4e 0x28ca04ac1af012a)) (q (w 0xa2404a81750272 0x1e14512806d020a 0xde44ff81950582 0xec1be8c5d0de2) (w 0xee0e381af010e 0xec29885370139 0x21e07d825a8077 0x337a04ac5f9055d))) (q (q (w 0xec63a409d8372 0x188c12b862081bf 0x148c244852681f7 0x44e18a8112820b) (w 0x335c22184891295 0xcdc02541398b36 0x26641c08158835f 0xec0098883032a)) (q (w 0x14c40f5872f0de2 0x29e4077888282b3 0xe044378015117a 0x4762988159023a) (w 0x2ce58e80b31465 0x64c317851d14b9 0x1bac5578b3d002a 0x1504608802b14f2))))) (q (q (q (q (w 0x146c0ba80b282b3 0x2b9459e80151022 0x42c2a086eb14f2 0x64c0ac88790c86) (w 0x1bac5578b3d002a 0x152059c54114f2 0xec009836f032a 0x47405985410e5e)) (q (w 0x42e29d8c5e8167 0x7c4397800b00a9 0x42c29d803b0026 0x42e37589908017) (w 0x21c444280ef1191 0xcdc025819300d2 0x183c01d801305ba 0x1824375853b1366))) (q (q (w 0x2cc005810b002a 0xac29d8c108217 0x338a005c00b0216 0x54059819501c6) (w 0x12c09089d08057 0x65401581eb01c6 0x182c0b1410b8016 0x654124810b1176)) (q (w 0x42e059800b01c6 0x6540158ae700a9 0xae01d80130216 0x220c0158b5f1175) (w 0x2c07188b50216 0x2e01d80130166 0x207a009c04b151e 0x317c298800b08ae)))) (q (q (q (w 0x65446285310a8a 0x288402940138026 0xae57f880d11fe 0x14e00989210015) (w 0x1e440e081010a55 0x17c15d81191462 0x16040b786eb002a 0x12c00980530afa)) (q (w 0x602009c0e30d5e 0x88c0d440539a06 0x40602980128167 0x4c0808ae701bd) (w 0x5f406d4013832a 0x4c01d80e30492 0x14c018403b832a 0xec0b7898b002a))) (q (q (w 0x58a018c0130d5e 0x65400988d915ce 0x5c44bb403b81c6 0x1c0c2e0803b0b02) (w 0x2c22b86f106ee 0x7ac071804b09f6 0x35a005c0130062 0x31740ca800b002a)) (q (w 0x27f2005c01317ce 0x121c099401384be 0x5e200ac0ab0916 0x2ef4446403185ee) (w 0xee317862310f2 0x22416182b7045d 0x36e0cc89c48157 0xa206fc0ff0f15)))))))) (q (q (q (q (q (q (q (w 0x185a014cb4d07a6 0x2c30840e38016 0x40600588e281ff 0x223a085c00b10c9) (w 0x2c46541198016 0x486005854e823b 0x2282099c00b117d 0x2c1c341598016)) (q (w 0x5c600588e682c7 0x23720bcc00b0fb9 0x2c43d417d8016 0x6560058b4a8327) (w 0x312a0ccc00b1011 0x2c64f41a98016 0x70600587648373 0x13a0e3c00b1715))) (q (q (w 0x2c57a404f8016 0x24e005809283d7 0x47a0f8c00b0b75 0x2c04d411f8016) (w 0x7ee005848e8137 0x1112106c00b05bd 0x2c132421f8016 0xd7c1b380548017)) (q (w 0xd5443042238682 0x8d62b2804a845f 0x1144598818b0a55 0x30241a386ab01aa) (w 0x64a06ac0f9041e 0x31540b7418b925e 0x8e660e811c846f 0x5fa11dcc610265)))) (q (q (q (w 0x17541044249998e 0x8601081788413 0x1b4206ac36d01a9 0x17444da425786e6) (w 0x97e373872084b7 0x3aa0cec6ed0339 0x174c598426585d6 0x3662a180d884d3)) (q (w 0xda144c5d7086d 0xbcc06f403786c6 0x82e1e9820a81bf 0x2c2148c0270759) (w 0xe2463f40b18046 0xabe35f8cf8854b 0x4e215dc43516c1 0x141c4a940398072))) (q (q (w 0xaf62eb83fc8273 0x74a003c00703dd 0x15c1f741d392a2 0x6c22885fe80af) (w 0x124402541ef8ba6 0xb0e24c804a8583 0x12a163c59d0095 0x159c02542cb892e)) (q (w 0xbbe2c8804a85bf 0x12a179c5a10095 0x15a402542f58ada 0x50e0a1804a861b) (w 0x12a09fc13f0095 0x15bc02543118ac6 0xc5e2af804a862b 0x522025c1450095))))) (q (q (q (q (w 0x154400b41458aa2 0x5262a8857a802f 0xe2157c571055d 0x114415e40398a5e) (w 0x15e02c8056857b 0x16659282b90f49 0xae62ea821517c9 0x140c12a80d1179d)) (q (w 0x188c425894314a6 0x51c03985cf0d52 0x2844408625111a 0x73c1e887d51116) (w 0x21fc3dc81af1406 0x220c0398a2e81a3 0x13ec44284af00a6 0x6bc0a38ba50d52))) (q (q (w 0x189444486e71712 0x95606883d11756 0x2d1c44287d51281 0xc7e37381af0f66) (w 0x28bc529805704e5 0x222c039866b1096 0x2b8c35484fb00a6 0xc7c4468147174a)) (q (w 0x21fc06882551112 0x2bc2039c7b9035e 0x280c3b78889145e 0x13ec28182590012) (w 0x173c35486230fc6 0x51c5d2865315c6 0xf5c18f86db111a 0x6bc37387b900e6)))) (q (q (q (w 0x9d400a85568013 0x188c3f185e50366 0x1a943dc81af0c86 0x194c2be83250d4e) (w 0x29fc37383d70db6 0x54417888c802b 0x61411440158dce 0xe9c36d86dd056e)) (q (w 0x5412a8625074a 0x1cc00ac6e705a6 0x2ac0c2800e80e7 0x1b7426f80730f4e) (w 0x2444083d10db6 0x8f2004c6e7002a 0x1dcc3bb82c903ee 0x5c2039c43f002b))) (q (q (w 0x1e1409b40ab8c86 0xc7420481df03c6 0x3461b082e9191a 0x2c1209bc0bf0521) (w 0x47c3544185939e 0x7440fc81b4823f 0x5620d9c5c304b2 0xb1c00741b59502)) (q (w 0x2cb40f881f785e6 0x12c5cc801301e2 0xc5417a85d300e2 0x4e1758ba30d5a) (w 0x2764fe8cd30139 0x7840fcc2f500e1 0x29a0afc15f002e 0x29e5b4852517a6)))))) (q (q (q (q (q (w 0x7e204ec6b30139 0xa7c0434229862a 0x9561298abe810f 0x42a12cc4150541) (w 0x174c1f542a1869e 0xb1e4e582de856f 0x2424578829f047d 0x190c2f1832f1272)) (q (w 0x1b2451d81770b86 0x8fe28384570cae 0x14bc4ab8b3b00f9 0x106c0e485fd17c6) (w 0x8fc4488c4f151a 0x2744614423f8c32 0x4bc05d850d09f6 0x272218fc5b1031e))) (q (q (w 0x8dc066832380e6 0x143427e84fb035e 0x63c0b6812f0176 0x8da0b6cbd70696) (w 0x106c0d7847b1572 0xcc6286851109f6 0x1ddc212843f138d 0xf2402e85e70d1e)) (q (w 0x13bc19880cb060a 0x5b42db84e30982 0xd2c4fc8b7d063e 0x13422b87bd10fe) (w 0x17045eb853d041a 0x93c23481ba80bb 0x14840078947059a 0x68c4aa8187088e)))) (q (q (q (w 0x83402685490696 0x146400c84f882db 0x1524026847b02ca 0x91c37980948033) (w 0x3c1668947049e 0x64106834b09ea 0x4bc4aa818702da 0xd2c106804d0346)) (q (w 0x1bcc1ff40198a92 0x5b61678780812b 0x8341a581a3012a 0x660ac8bd70032) (w 0xd2c04ac53d09d1 0xf641fb4187841a 0x8341a585f1059a 0x6ec4e582388377))) (q (q (w 0x61e0d781870176 0x15f402e81811139 0x9ca0ddc1590b62 0x7440ec82438486) (w 0x2274123ca8d13f6 0x6bc44d87bd0302 0xb341ec8bd88303 0x604139c6e70be2)) (q (w 0x225c5fe821f1992 0x83422b887f0376 0x67c0c780191136 0x6060ac8bd7030e) (w 0x6444d8c150629 0x2f5c10680f30302 0x2dd410f418782b2 0x60411b8bd70092))))) (q (q (q (q (w 0x2aec0a741bb82b2 0x11b41db81ba829f 0x2a14097814f0f0a 0x834026834b0a7a) (w 0x4be0c3815917ae 0x53e0248cc913f5 0x14f427189d70a45 0xc64287418797ae)) (q (w 0x6402e889a8377 0x2f5c10680f3113a 0x53c44b405d82b2 0x834079889d00ba) (w 0x11ea02ec15917ae 0x106c2f6843b030e 0x227432e85c100ba 0x4bc0c780f30a7a))) (q (q (w 0x60411b820d009a 0x5645eb80191136 0x13242c380728033 0x1aa44e884fd09fe) (w 0x63202ec65d0bda 0x66c370812d05e6 0x5b4661412d81ee 0xbfc1cb8892825f)) (q (w 0x10a420f830303a2 0x2a3440683b707a2 0x252410f8a370d26 0x1b9c54788970f66) (w 0x21fc3de834b035e 0x6fa0a7c0190476 0x1b1434f827f0406 0x24840b6c5870b0a)))) (q (q (q (w 0x19941bd418189e2 0x10ac23286c9008e 0x1b2c2c380490472 0x8845ba85b5043e) (w 0x8dc1ad8bd7041a 0x21fc44d84f1029e 0x6040ac80190476 0x8ec10682211136)) (q (w 0x660a782370032 0x834097c6f3025d 0x5645eb8019029f 0x61e16586368033) (w 0x11b20c6c0f70ab5 0xb120dfc6c9076e 0x1243838239008e 0x13c449586cb0816))) (q (q (w 0x19045178b9b0302 0x22440a788890476 0x641a881030012 0x222a0a7c20d0442) (w 0x244488bdd01e6 0x1d9c0508889062a 0x53c106801906a2 0x3cc4e1888a8407)) (q (w 0x244488b75064e 0x87c106801906a2 0x4020a7c14f0406 0x80e27d8a9501e6) (w 0x36411c831505aa 0x640a781190ece 0x59c39440d9841a 0x27ec2f2832f03a2))))))) (q (q (q (q (q (q (w 0x13f4079810108f2 0x4720b3c17909fe 0x2d5c3208167061a 0x36410f81c7149e) (w 0x46400c820d02fa 0x8340978237029e 0x26a06cc14f0136 0x2bbc5bc4167829e)) (q (w 0x71c02482390382 0x46416a86410d52 0x53c06c81330032 0x190423a8a2e84ff) (w 0x4bc0be8167046e 0x53c06c8133041a 0x1240e085e282cf 0x190413f86a302ce))) (q (q (w 0x46206cc0d9029e 0x53e00c8bd70542 0x25b411d40d981b2 0x5720b3c20d0c1a) (w 0x2e843648823064e 0x1d6402381671116 0xa1403b870b0eea 0x40c11080cd1256)) (q (w 0x24448891f029e 0x57600c820d06a2 0x59e36483b707f5 0x59c13fc0a11735) (w 0x57444481a30de6 0x224411c814f0696 0x57600c83510012 0x641a8800904fd)))) (q (q (q (w 0xd2c0d186f302ce 0xd440048891029e 0x1f5450b41678032 0x134079824f1116) (w 0x68c555823a8347 0x222436083f5031e 0x53c06c801906a2 0x59c0ae834b041a)) (q (w 0x22441a581be8347 0x641a8820d0012 0x28ec10f41bf80e2 0xbd418a81be8477) (w 0x22440b38889159e 0x68c00c83510012 0x117c21d8cae8347 0x194c5cd8ba101e6))) (q (q (w 0x5740b388890346 0x8340048891029e 0x57600c83510472 0x22240b3cacf0619) (w 0x641a880091122 0x36414e41a382ba 0x2e6a0d1c1a3037f 0xd44004814f0092)) (q (w 0x5760d1815d0032 0x53a0d1c2c100e1 0x68c31b427f81e6 0x174433c81868347) (w 0x24ac1c186c6830f 0x19941c1429d923e 0x1b1c19c86c88543 0x3644a442c1923e))))) (q (q (q (q (w 0xb2e06c86c0858b 0x1b2217fcb0702fd 0x834110892102da 0x1bcc0be84f10cba) (w 0x57409981010596 0x29420b6c2c5046e 0x117210fc21f08ea 0x2f240e0852b0876)) (q (w 0xb0c18b8261001e 0x53c32986370c72 0x61c2e8850709e2 0x1c406c82cf198a) (w 0xf8410682f5062a 0xea20e0c15d0266 0x99c63d80a50622 0x5fc0e0890084c3))) (q (q (w 0x1c42e8818704c2 0x4cc1f082f5062a 0x87c0ae80d90032 0x8dc0ae816d0266) (w 0x1240b8416d858a 0x53c18685811476 0x5b408e82c5046e 0x6fc0be416d82ba)) (q (w 0x8320b6c15d02da 0x2a5408041bf84fe 0xbd411c84fb037e 0x6408c82d50aee) (w 0x33620dfc15d02da 0x1aac12241c19542 0x1c404483cd04c2 0x12c1d54089862a)))) (q (q (q (w 0x98210fc6ab0bae 0x3a13fc21f13aa 0x7ac044821f13aa 0x774361815d0476) (w 0xc5403880d91836 0x70429e812d041a 0x5b402682cf01e6 0xc54038834b029e)) (q (w 0x29a007c20d037e 0x306c0ee800f0afa 0xb3c079853d0382 0xd2c101831500e2) (w 0x13400c811905aa 0x8340a780d902da 0x3e11c81bf02ba 0x5240cf81650129))) (q (q (w 0x8da00cc12f035e 0x5b41a58019001e 0x3e0df820d029e 0x160407980490131) (w 0x3c4a48237061a 0x3640b6812f02fa 0x3e0ae820d029e 0x18da00cc19b0319)) (q (w 0x17d2044c2c30bae 0x25635585d90bae 0x29e085884f0231 0xc3206cc3e10619) (w 0x1a9c3a6414f930e 0x59634988da82bb 0x204a0b6c5830525 0x53c2d9815302d6)))))) (q (q (q (q (q (w 0x163436386650d1e 0x63646d85810c92 0x6340eb898d078d 0xa9c34785b302d6) (w 0x160413886c7029e 0x21e418687850b1a 0x8620b5c8db0da6 0x1a3c2d9829d02aa)) (q (w 0xb54324830b0d8e 0x1e1444f858104e2 0x236c3ec8065061a 0x33413b415582d6) (w 0xec41f4891d0f1e 0x22bc0cdc2d70616 0x192c186818d02aa 0x59a0aac8db0fb2))) (q (q (w 0x236c0aa818d8956 0x3fc12841558ae2 0x2e44292419f80a2 0x21453a80ea837f) (w 0x6e00d85cd028a 0x98c41680eb002d 0x2161218876802f 0x24e2075c4d50925)) (q (w 0x1ac3c24087810e 0x22340a38ae2828b 0x1c9416c86ac8383 0xedc32980ce83bb) (w 0x36a067c6cb0d8e 0x12dc354850300e6 0x91c45d407385aa 0x1d432d80fa81b7)))) (q (q (q (w 0xeec259844080eb 0x2cc1128b0b08c6 0x333c35985cc8167 0x2254670889e81f7) (w 0x24240bb808683d7 0x21e51d8b750cae 0x21c45e8a071191 0x80e2f281d903a2)) (q (w 0x8362f289450021 0x1aa2005c00b05bd 0x8840714225861e 0xcb4354859f141a) (w 0x68e3b381a2846f 0x3ea11cc4fb1635 0x2fdc00b801b01e2 0x5e175878105be))) (q (q (w 0x2a345a481ad010d 0x2bac40680868037 0x8ee3728086835b 0x1a4c195842d011d) (w 0x328c20e408f8d2e 0x7f2121c44b0a96 0x10b44fd41b18362 0xa4c13b821907d2)) (q (w 0x46e2e8811a83fb 0x222a131c44b0e8d 0x2c2162c8ad162a 0xb1c2858271084a) (w 0x13ec51f40b18f02 0x6f640681bc8597 0x236a16cc2cb0472 0x2d5c44443038476))))) (q (q (q (q (w 0x1ca41974305911a 0xc7e3a583118d26 0x1ee2193c3150f6d 0x1fb43dc40218042) (w 0x8e0138023004a 0xf1a012cbad159d 0x17419482a305ae 0x17042c385850d92)) (q (w 0x7c2013c0b91386 0x2d6400280e70206 0x6f650e81bc8653 0x1792196c34d1981) (w 0x28c25e41d583aa 0x191c0ea40a38a1a 0xc0460541d58b86 0x1aa416d82910a1e))) (q (q (w 0x20342e186e50632 0x13ec05141bd837a 0x1a9c35d80028147 0x1c0e689448007) (w 0x1aa41998292800f 0xc062e08af90dca 0x1ab20b6c57f02d9 0x8ca198c5d117da)) (q (w 0x2272119c26b03be 0xb5416d8cc90182 0x65e0cb88968183 0x227a060c0c10d51) (w 0x9ae01082d5037a 0x91a14cc9d30531 0x91e3e488c915b2 0xb6e165894d0379)))) (q (q (q (w 0x1cac14980ed0435 0x160c0b485b081db 0xcd616480ed0437 0xcde58a8c891925) (w 0x28437980170d81 0xc4c5f140178aea 0xb441de814c8683 0x2cac0d6414d8f1e)) (q (w 0x232456c88850b86 0x6b632181ac868f 0x3bc459806510f9 0x303a1a7c5c31656) (w 0x3bc459887d06ce 0x15ac5ba43519656 0x247c04743599192 0x224c32b86430e5a))) (q (q (w 0x195c0474361915e 0x10644f8cc90082 0x39c32989ab046d 0x2d64480896105ba) (w 0x1e3c1428041077a 0x2ba42be85ab06c2 0x21e40978862811f 0x170c44f835306aa)) (q (w 0x1624047834b0386 0x13ec16f8ae90b16 0x15c400b82df06b2 0x1a6413d801a825f) (w 0x22345cd8147151a 0x105c17d8c3e8037 0xa4c13b8285061e 0x29dc48f81c38d52))))))))) (q (q (q (q (q (q (q (q (w 0x227c007802104d6 0x8e400d81ad0596 0xd1c1c482df0b1a 0x23a11bc571025e) (w 0x22bc53b814d0b1a 0x18945a4888d113e 0x3c2d58347046e 0x2fca047c571025e)) (q (w 0x8de4648885038a 0x8dc135c4fb05bd 0x7ac0a68cb285f7 0xd642be84fb083a) (w 0x23c35382fb15d2 0x15c4097800f0b56 0xc2c14083b2811f 0x102097c0c3187e))) (q (q (w 0x162c1b083bd0f1e 0x5c1ac8c7f12f6 0x15c404785ab05be 0x6b4527889e8083) (w 0x18bc02083890036 0x23c31789b1011e 0x9ac1ac401b8082 0x15c4020801b05f6)) (q (w 0x13ec5ea88b28037 0x10646682df002e 0x313c51a80e5058d 0x15c446680411122) (w 0x6c47486431146 0x2a3416388c88037 0x20545f180bb0392 0x5dc1df83068083)))) (q (q (q (w 0x28ec45384c10aa6 0x8dc520832f16ea 0x23e46487e9068e 0xa7c13a838f0801) (w 0x28ec49c8b490356 0x2a34349832f16ea 0x2e3445e40e58cae 0xbbc533841d0306)) (q (w 0x8e457580b0835b 0x9ac072888d035a 0x2c62d58041011e 0x22bc4f881830a19) (w 0x9ac072888d1656 0x10404780b10c5e 0x10600d85710b56 0x190c5f181c91469))) (q (q (w 0x22441358350811f 0x233447485c3011e 0x15c4379801b0082 0x105c06183568037) (w 0x23e2158b8d0083 0x25ac4e881770659 0x21fc3ea8ba10bde 0x10428740b19116)) (q (w 0x6e050801a8083 0x223443f8b0f1101 0x231c2b5896a81cb 0x21e452e88e0835b) (w 0x1bdc430426b913e 0x62e580818a84eb 0x2c8a14fc7970f01 0x323c0d086ab0a42))))) (q (q (q (q (w 0x328c1e9820b169a 0x2f6c4e7420b86ce 0x82c1b385730342 0x82e57687848343) (w 0xc32163ccfb1155 0x2ba416382ef8b02 0xc1e00d820b05f7 0x17dc54681d1010d)) (q (w 0x22f2185c657159e 0x9c418588db07c2 0xe241868785060a 0x6c18382fb0036) (w 0x14542fd8454860f 0x24a40f1825704a2 0x1e142bc8577059e 0xc1c03f805106e6))) (q (q (w 0x14ac4f7818884a3 0x33c144857d014a 0x114422a86bf0a26 0x1fc2e887b30d36) (w 0x9f421e4189860e 0x8641f486a103b2 0x22940e58c5109e2 0x131c540888110ae)) (q (w 0xfa40ff42898042 0x22ac4448a211652 0x2584144858110be 0xb44142829304ee) (w 0x3c2c68021123e 0x7641d7843c83ff 0x72c510814f05ca 0x224c43f889b10aa)))) (q (q (q (w 0x3c010858d03fe 0xb4c0c4830d0036 0x17ac2e882510d5a 0x626110830700fe) (w 0x1604122871d11b1 0x5d406782f719de 0x14bc3c285790d7e 0x6240ffc7b30036)) (q (w 0x15f449d4251861a 0xa264ab807d13de 0x2d446d830b1111 0x1ac0ba82f70512) (w 0xe24297878504e2 0x624128830d0036 0x174415d420b8416 0xc3c03942518c1a))) (q (q (w 0x226c44488d90526 0x162c51485810f1e 0x27c1288c7f0b1a 0x1afc1678175198a) (w 0x115c29787850af2 0x6c10580210312 0x160416342718f66 0x82c00d827115d2)) (q (w 0x15dc01c80828417 0xc340c4820b0107 0x1ab422881048313 0x220a105c5d119de) (w 0x2162138c88907c2 0x9c4427885f07c2 0x7142b5898684e3 0x1442138c271118a)))))) (q (q (q (q (q (w 0x9fa144c8fd125a 0x1c413382cf198a 0x9fe18a82f50ece 0x24041de857d0651) (w 0xc5c64142bb9502 0x2d6c05b81f103ee 0x24f205bc5d10d5a 0x27bc11a42d3854a)) (q (w 0xbde291852512b6 0xaf616182bd0831 0x53644d814d1155 0xb4c17bc57d05ed) (w 0x624138827f0242 0xb3c66280b70036 0xc5417a876700e2 0x6c0c4827104fe))) (q (q (w 0x3fc52a824e816f 0x127448183f10416 0x1c8c119831d0d66 0x624090805105d6) (w 0x8ce05b83730036 0x93e4538a8f1149 0x16042638a810985 0x6c0c4824f0a0a)) (q (w 0xaf42cd42338466 0x174401f8c790d5a 0x1c4667824c849f 0x3fc18a82f504ae) (w 0xdcc0c48051049e 0x68a028c233016e 0x22418a859b18da 0xfe1b985d1007e)))) (q (q (q (w 0x1a8c10189210021 0x27bc12c82348023 0x442be81f10a46 0x316c09082f50272) (w 0x4205bc01b1052 0x71405b813905ee 0x20a462d81210712 0x6c0c4827100a2)) (q (w 0xaec21d8ca68023 0x240465940b78a46 0x7ac05b84ab035a 0x44574857d0b0e) (w 0x14462d8121001e 0xc72008c01b0312 0x2761758723013a 0xb3c0f181f1033d))) (q (q (w 0x1c43cc8ccf190a 0x160418a82f504ae 0xdcc04e8ae90afa 0x6240288c5b0022) (w 0x183456e40118036 0x2de5e28a6080a3 0x217c444892d05aa 0xa8207fc00f1136)) (q (w 0x282405186c70e66 0x4e627d80ff0b02 0x6c1c481c504fe 0x194c028419f8312) (w 0x6b663f86c70347 0x3fe46284fb01fd 0x80e07f85810359 0x8ce0cf81ad0021))))) (q (q (q (q (w 0x229c58382bb118d 0xb0c11a424d912e 0x3844f78bcd04b3 0x9a070c209173a) (w 0x9c644088ad0cba 0xe6c1d786e504b9 0x22720b9c6c502e6 0x1d440b980271202)) (q (w 0x161c3c780b100ee 0x18940a682710b0a 0x1de00d800f0042 0x2d4c39a8b7d0275) (w 0x1e3c0588077045a 0x161412680e104e2 0x1864119857d0b0e 0x18940088203029a))) (q (q (w 0x6240078021033e 0x203418140778036 0x4ee46d85f71112 0x298462882810769) (w 0x223416a86cd0dae 0x3c51d889f10c6 0x60c087414d8042 0xd24021832f10c6)) (q (w 0x39c4f78235090a 0x3c306844b03e2 0x43e01388e08087 0x5ce321880d0475) (w 0x8402184ab021e 0x5342be80110272 0x1dc1c481c50276 0x67e00d8189001e)))) (q (q (q (w 0x2904188874b0581 0x67c5cd888d10fe 0x4ec0a685850272 0x62403b8389038a) (w 0x227209dc01b001e 0x9c4480810f018a 0x2ba42c084ab0c5e 0x15f42c083590086)) (q (w 0x4ec57482c701ca 0x6c0c4802100ee 0x25ac46c40218022 0x1b2c2c0857d05c2) (w 0xedc1e78beb04fe 0x77c359890319a6 0xbac391809d063a 0x841b9801b0312))) (q (q (w 0x1de2b586ca8087 0xfc070867b03ed 0x4402181ac818b 0x24040d188d8821f) (w 0x160444d88ab160e 0x23142c3824c8277 0x22ac58388d8833f 0x20c40fe41a39136)) (q (w 0x336c5568057069a 0x224c42b88ad0cba 0xef40a841ad92ce 0x2c1c5948b5905ba) (w 0x2ab40d8805c82a3 0x227432e85c10363 0x258439a815103fb 0x6b43c78285045a))))))) (q (q (q (q (q (q (w 0x16142c38967033e 0x2c1c463419f8346 0x8ba101c897114e 0xa144b081fd160e) (w 0x67c10181ad0f1e 0x259c0d185870b0a 0x8422b8221018a 0x10c08781890276)) (q (w 0x95a087c01b0022 0x7c418a82f50152 0xc7c44f40a98412 0x25ec0d6890105ce) (w 0x16142c385810956 0x441ac80a915d2 0xb1c2c0857d0042 0x10c00d818915d2))) (q (q (w 0x7bc34d4011821e 0x440ff80e300fe 0x1d9c09e8021815a 0x10e1868a73019e) (w 0x9dc054c30f02c1 0xf1416a8a9f019f 0x21c442d8ca9053a 0x4e407f8897110a)) (q (w 0x163415386cb0002 0x1acc03c40ff95f6 0x1e61758903048a 0x29cc36583b701fe) (w 0x4400d80430712 0x2224125887481ff 0x43e44d88c510be 0xb4406680cf0539)))) (q (q (q (w 0x216c65482d5153e 0x1c04000888510e2 0x2164125886e819f 0x4e608789211106) (w 0x2004156899f0409 0x2c43e588768277 0x194c1db813b04c6 0x1b1c36589d1019a)) (q (w 0x58c57d800114e6 0x50c12c8030827b 0x66433d80d303ee 0x4341058acd0276) (w 0xc657d801b0ba2 0x2bec067813d0271 0x6c0088043021e 0x1a940318290819f))) (q (q (w 0xdac00f8a9f0fda 0x21ac06481d718a2 0x2bec44b887f10aa 0x10c008810f019e) (w 0xfb452640638036 0x1c4133824513fa 0xbac193831505ea 0x10c07f8063019f)) (q (w 0x9dc2df81608087 0x21d448f82d50042 0x162444d87d11112 0x2b418685810b16) (w 0x10c0088afb0036 0x231c58c8a5c8043 0x21c416a8031175a 0x43c2c08163110a))))) (q (q (q (q (w 0x10c00d80110042 0xc04018887680c7 0x2bec000886905aa 0x43c2c3858102c6) (w 0x10c00d80110042 0x2c4001803081ff 0x247c14280ff0496 0x161c0b18afb0002)) (q (w 0x8408785810b0a 0x18c021801b0022 0xc430e827481ff 0x214c42882d503ae) (w 0x16040b18afb01fe 0x6c0088021021e 0xdaa018c0630086 0x21ac064806399d2))) (q (q (w 0xc444b887f10aa 0x1e2018c0110042 0xc0864079959a 0x1e41db896b11b2) (w 0x226c462891f050a 0x33c2c0858b0b12 0x10c01080010062 0xe0088afb0036)) (q (w 0x21e41b580bd02c1 0xa7416a8277093e 0xc142c68acf1476 0xc341e283c30b02) (w 0x6c498814f0046 0x86008800315f6 0x1002018c17316cd 0x179431181d5039a)))) (q (q (q (w 0x21a45d2891f0c42 0x2e6c0a3888d0382 0x8411b814d0062 0xc498838915f6) (w 0xc13c80110036 0x28bc3bc40218022 0x1a4c32180cd0b02 0x21e451d8657065e)) (q (w 0x734043403190ea 0x236c2fb8a3503aa 0x12ac317826a8087 0xbbc51d82b3017b) (w 0xedc55f8acb0642 0x141c0188043029e 0x8417580030712 0x24e2021c0110036))) (q (q (w 0x2dd432b83b704aa 0x43627d813081ff 0x232446d80bd0026 0x4400d804301fe) (w 0xe01082eb0006 0x247c13b80a90525 0x2e5c0938a9f019a 0x2204449886d10ae)) (q (w 0x189402a88ab0f82 0x9a414b402195f6 0x17440f486531746 0x22ac0d18b291202) (w 0x1ab401c80e28087 0x2a663f85d10662 0x10c0a783bd1452 0x2bec00d80030042)))))) (q (q (q (q (q (w 0x38c19840438022 0x7a4329826301ff 0x22ac0d18b291202 0xa7439980a2821f) (w 0x11c408240a39256 0xb0c22880e3056e 0x1744356859b17da 0x2a040518c7f024f)) (q (w 0xccc112407780ee 0xa4c43b81ed01d2 0xb741de8901000a 0x1e3c5838b2916b2) (w 0x1614093824d035a 0x403b85810b0e 0x840218afb021e 0x6008801b0006))) (q (q (w 0x84021c2ef0151 0x444d80110006 0x64415f40778036 0xb8c0ae850b017e) (w 0xa9409384fb1396 0x20c417240a98d96 0x1c59780570666 0x19742e0896b1386)) (q (w 0x2a42c08127113a 0xa4c42a886b0f7a 0x24743c782850eea 0x226c03b8897019a) (w 0xc01080011126 0xaea000c01b0022 0x22bc05e83bd029e 0x247c11e87830622)))) (q (q (q (w 0x2ba42c38581019a 0x40088afb058e 0xb9a003c01b0006 0x224c5ba83110e96) (w 0x3342c08007113e 0x400d8ae9058e 0xccc0d240018006 0x1f4430d82a101e6)) (q (w 0xb2c27d81c28007 0xb5448f85890472 0xc363827f14ee 0x7143728a770fa2) (w 0x6c44480490036 0x2a3c0e240038002 0xd4056827f1172 0xe000801b0006))) (q (q (w 0x122003c5810145 0xc00381c5015a 0xe13f83890002 0x261c0c080f31129) (w 0x884001889b182a 0xe00d827f0002 0x71427d810d0349 0x3c01a80ad05d6)) (q (w 0x400d827f0006 0x296422d81d28007 0xfa402d82310d42 0x55c3ae83b304fa) (w 0x75c1b582770b8a 0x4648f82d514ee 0x2a2c45c89eb1189 0xa0a010c035015a))))) (q (q (q (q (w 0x198c19586970c92 0x222416a81d70022 0x226c3e888750042 0x221202bc3890206) (w 0x12402dc8710022 0xe24081858d000e 0x8c02d40778046 0x1aa4097830e80b7)) (q (w 0xb543728333147e 0xbd413080708147 0x1c63b385d1030e 0xa4c058875d0145) (w 0x247c495805b04ee 0xc540388023019a 0xe240818077061a 0x6c000800300ae))) (q (q (w 0x261c10f89d480b7 0x27f41db80a502be 0x1d9c5658abf04ca 0xa6a03bc0971516) (w 0x25e2c08987054e 0x9e32e802713a1 0xc540388897113a 0x16c43f8097061a)) (q (w 0x6c02b80770046 0x15e00183890002 0x15c00780770041 0xe000801b0006) (w 0x24e451a81ab010d 0x1e8c2fb8889101a 0x3cc45e402191b6 0x16044c38a3b0302)))) (q (q (q (w 0x15e0108221016a 0x1e0c05183111119 0x9dc11e82930eba 0x8c066891f1256) (w 0x15c18681c500b7 0x1de00d83890042 0x1dc44f817310fd 0x3c02b830d038a)) (q (w 0xc1c480010036 0x1de3518b8c80af 0x2ec54688bd041a 0x326c18e81c9038a) (w 0x15c01a82eb1516 0x15e001800106fe 0x16340778011113d 0xc4186800f060a))) (q (q (w 0x3c01183890a0e 0x1c16d889e8023 0x9e2043c00f060a 0x4411b808700b6) (w 0x461c4800f1262 0x22f446480771289 0x72405d805b951a 0xbac5458c9b063a)) (q (w 0x15c008803506ea 0xc00081030036 0x4602480008007 0x161de80051201) (w 0x15e44d88ab05a2 0x261c54080070ad5 0x28c45340078b02 0x1ccc4b081511102)))))))) (q (q (q (q (q (q (w 0x9dc14982850eba 0x8c066891f05a2 0x44003822100ef 0x4081862500ae) (w 0x21e00d8003001e 0x25e354808f0249 0x187461f8b1b147e 0x319c43688810b8a)) (q (w 0x8c043805518ae 0x40c001800f0c4a 0x21e008801b0002 0xbe41d781d90675) (w 0x1e3c48e80cd0dca 0x224c43f889716a6 0x8c02b8011010e 0x40c001800f0c4a))) (q (q (w 0x6f2008c01b0002 0x227c449808796a6 0x39419b822100ee 0x2ba42c0830d06b2) (w 0x189401180570022 0x4081801b001e 0xb7402b40118006 0xfa02bc89b1156)) (q (w 0x68c4808653151e 0xd4c43a82b5118a 0x226c45588b900ae 0xd400181030036) (w 0x10a02bc0010022 0x25b44524043856a 0x5440238077914e 0xa14399870712c2)))) (q (q (q (w 0x24ac48f829304ee 0x73419940a3819a 0x229c45289951492 0x28c14980050f82) (w 0x40c003892b123e 0xfa2002c035019a 0x277c28885b702a6 0x247421584f104ee)) (q (w 0x224c44b88950f1e 0x10c06680050f7a 0x400880350006 0x38c5f6400580ae) (w 0x2c4c03f82b50087 0x80c4b688ba8147 0x2a401f80fe8153 0x1dc58389010ca6))) (q (q (w 0x247c13b8707008e 0x40c00383531256 0xd405180cd000a 0x15c00180110002) (w 0x11c1138994800f 0x13c413b84650e0e 0x22543c7891d0856 0x3340038893112e)) (q (w 0x40c02b80050146 0x400880350006 0xc00d82fa800b 0x100c0ed4007800a) (w 0x10ec2208ba30a56 0x2c1c3ba8a1111c2 0x15f46598285161e 0x2ba41ac892b123e))))) (q (q (q (q (w 0x1c62d81eb019a 0x6c0088035000a 0x1e12000c0030002 0xe17883cb048a) (w 0x1646d87a31271 0xf2c1b3846d0f09 0x2d5c0b58bbc800f 0x17542e9804b060a)) (q (w 0xc43d380610b7e 0x51a008c01b0a0e 0x12ac01d893902aa 0xbc41d282530022) (w 0x2adc00380010796 0x94c3d38003000a 0x41e582f1074a 0x1c0c540118036))) (q (q (w 0x6c3d38ab70022 0x192453640078002 0x13cc17283c106ca 0x27e42e0896b1386) (w 0x3446c40118f1e 0xd6c0468a210022 0x217c455888900aa 0x4192801b0fa2)) (q (w 0x161c1e34031800e 0x270c4e882a30077 0x334192800d115a 0x323c0a28174807f) (w 0x1fc023c3670a5e 0x53c1db8001001a 0x1ff4549404b8062 0x15e43688a501c6)))) (q (q (q (w 0x1f44ab833d0481 0x248c109845100ae 0x274202bc0010ba2 0x15c16281f30076) (w 0x15462b886d10ae 0x6c0a780cd0096 0xc40038001064a 0x1ac0ba86768063)) (q (w 0x14bc4e78785088e 0x2dd201dc07f008e 0x644251802b0716 0x332c1ad81651482) (w 0x17dc4558889000a 0x1f4446d885f0f46 0x9a43298166800b 0xd9c0a783b7191e))) (q (q (w 0xc40028001041e 0x12015c01b000e 0x6c0038031031a 0x315c54640058056) (w 0x1464980550057 0x1600d80070062 0x13cc151817706c9 0x17044b58aad13a2)) (q (w 0xa2408d88d90c36 0x2224462835b0dca 0x1e110832510be 0xbc413f810d0389) (w 0x3240cd87168063 0x2eb401f88611176 0x1b1c36589d11742 0x2e3c4634047801a)))))) (q (q (w 0xd6c430404b9392 0x1b1c4e880471742 0x10ec0908ac3001a 0x1c00689670096) (w 0xccc05b404786ce 0x218416b80c90dca 0x2e845d6803f05ce 0x3436386cb13a2)) (w 0x3f819a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139650191581305),(1,129206911983799),(2,9371905355131330224249),(3,319902647589890586523622423829258733297760),(4,17114234932),(5,8301989662268179931186),(6,129208119910569),(7,12215287865),(8,314467901995300690742974054404),(9,8523404684931127222362),(10,98833486134092176031891460),(11,123709286736053),(12,110512261292185),(13,17047494777),(14,140201558532199),(15,30789882634260),(16,76775423630660729765101626),(17,12080054277),(18,8486457106852894957652),(19,4685936918815863906308),(20,9371954896378042433595),(21,837768498012577850),(22,55012803252497520815956116),(23,8818399453978650075290),(24,71032214164120463838535777),(25,6715430084533388771479),(26,905323592807555193),(27,918834941445611673),(28,959377233763803315),(29,71032878364000708432568472),(30,110513066680473),(31,2620626151182760203613723006402207054217805828),(32,245137820477780444346988068868),(33,1040441477233533096),(35,319902647589930201511684650722413071294585),(36,129206911926425),(37,8486457146987082686534),(39,1144040764222718060),(40,1071985919434236073),(41,2089191),(42,1144037462735388731),(44,100617462079641),(45,1053958874459308052),(46,314467903434340400870629720068),(47,17114579143),(49,544982287713116180),(50,127006143865001),(51,382836758209134617),(52,56630956433458),(54,15906717853),(56,1058472918575710298),(57,2089330852929762400798172822880260),(58,267427390867288529160544419844),(60,8670924582230647283864),(61,1040456322788032693),(63,129208053047496),(64,1040444775902650537),(65,959377233763803305),(66,21010959446248168923429959968070213859183738241028),(67,3947986070181522087940),(68,1071986469458436186),(69,2804202359321729925138),(71,245137820477780447095767138308),(72,69825901027375),(73,36270652577777240387076114),(74,1058470721297514677),(75,11053554025611136123797257419643904233062273269764),(76,128658296528990),(77,2089080),(78,8634031092433759412376),(79,13020446739),(80,1925345),(82,13825990843),(83,810731503864209493),(85,15704457325),(86,129206911983797),(87,524942193923226597285644402839),(89,1137446908443930218756545152325084832818602021),(90,1053968765165510747),(92,463917495762722820),(96,579425458335242052158842380316),(98,581901641346622346317993803866),(99,6510305359),(102,8523620431),(103,8670924580580976951386),(104,8634112155027827400856),(105,131407411994782),(106,127005875314841),(107,140203437850836),(108,117106511978569),(109,38219361628164452510464297192015699972),(111,1040432681274597535),(112,581901642121471166356470825050),(113,15638003880),(117,8671010159969147633827),(118,970568566919503684163866918930),(119,7181082665),(120,873797844385079445),(121,127007083274393),(122,69823066997088299727077529),(125,586854308603979466008345903253),(126,8486376073401455673506),(128,15436021862),(130,972886383378456728),(131,17115392661866712007551027287504863236),(132,1035923583082487973),(133,10201530392),(134,6899883994126542921813),(136,815249400095481924),(137,8670929080880995778709),(138,140203169325243),(139,69825901027369),(140,12080578612),(141,8671010156670679965865),(142,14228062292),(143,837769594302906450),(145,382838957366747161),(146,164709294716178710696158907028704004816900),(147,71032915117876167086112858),(148,100067035119783),(150,7969822189595405647962),(153,13422755912),(154,110514274680990),(155,25692219515670119061856277),(159,102814874558554),(160,129208119943351),(164,1008922878455021659),(165,8486331036855291936918),(167,117106511978558),(172,12214796342),(173,1008910782418034864),(179,117106512085089),(180,252231819058225183),(182,1765464386619269166),(183,17046683768),(184,15704457322),(185,4685954926615491706933),(188,983045),(189,8265069187162579533976),(190,15033368672),(191,12483231802),(193,8633886957998994792469),(194,77379517524523429425037468),(197,810740302104961081),(201,11275272232),(202,140751783526506),(203,549709457816878792248725585973),(206,140202833477791),(208,1013428676904542377),(211,140754602959061),(212,1144016572014461048),(215,2089050),(216,3278382425905371711442526642191868156778446852),(217,32342565969713132732825635),(218,819724959223627835),(220,109959216537669),(221,14351949732700034859012),(222,3947986068532053114884),(223,140754602934488),(227,15704457315),(229,53332421484584),(231,17114652897),(238,71939757254708009060720814),(242,94569275629730),(243,17114685665),(247,1044962120230682792),(248,8523404690430362845334),(251,14966702170),(252,11544002650),(253,1008923423043158111),(256,1787979085415464964),(259,855785096552456355),(261,8671010164917218492568),(264,905332938790838430),(267,127007083389097),(268,1769956437951479812),(269,3579078208655760703519),(270,1783467236833591300),(273,76775054542658520934039611),(276,1409114),(282,122059347935322),(283,1053958873588072532),(284,6107603021),(287,9371986438069852921908),(289,1071983720008327337),(290,1058450378587521197),(291,579420015254463722380488933429),(292,837768496938434617),(293,382836208453361689),(295,628944572872226174250895351898),(296,76775460555698269603831977),(299,918833841128571028),(301,129208120107174),(303,140202028212377),(305,1071985919434236070),(310,71335294344902343740719266),(312,4665414776940846151524561719869444),(313,631417128109649593539688104089),(315,213860246470686),(319,129205167005786),(322,217708537167902),(329,215509513912350),(330,1040455772226789415),(331,1058470170266607778),(332,2555858464789129534728652097732638),(335,123707340529833),(340,17114603703),(341,1751936541212688388),(343,130306423586968),(346,117110136447129),(348,8560329682882506670243),(350,76775497467201913903145050),(353,129206240960602),(356,1769950939722170372),(364,14315155336392224448516),(367,1843290),(369,5503410211),(371,1765480878152605755),(374,210473382429295761661194567684),(377,14966579290),(378,1679450),(383,837739357733183543),(384,21103583761460774965706242375823900676),(386,8634085131777171218484),(390,1744986),(392,1486257703202013262),(393,1843365),(394,1286234),(396,1751946989861617668),(401,314467902696358037483384094724),(403,17181794394),(409,1769961388371099652),(410,1081710017871606180567862861203012480730808324),(412,1765463286167887918),(415,8781690619464139595927),(416,15100993717),(417,7181443151),(423,76775312765519014629359669),(430,1765453939111059511),(437,544964695325745172),(450,22971398560786952654913540),(454,1148541614937473177),(460,9445881513948143263904),(464,14499604759432074272772),(474,29319919320730388876435460),(496,69825498669129),(500,213312570884100),(521,8560329705974935371934),(526,127008694321353),(528,3136320331435426938884),(529,22971214034791723016847364),(535,11953868503918762827842),(543,1468216364308684866),(548,130303403532450),(551,69823804943418487947124798),(565,100617059377312),(566,855785095881367712),(570,128651384258671),(572,69826236964943),(575,441402796966076469),(577,1062978718233084067),(597,128658296529007),(599,140202028425417),(603,56630956286002),(610,1144016572014116915),(615,17181794529),(624,918833841732681881),(628,65289410679062857581273236),(635,819753549076562071),(684,7969952763191696465961),(688,13624139883),(717,13020602547),(743,58829979541554),(750,59929088639026),(766,117111478722713),(781,1035951068121260128),(782,382851601817575460),(786,102266796671027),(791,15705358435),(794,9371765728147974070329),(823,274750365541539848),(825,17114587310),(845,15168192699),(846,91882421060840776687517736),(856,101167217156147),(857,116558635663509),(858,117110270763161),(875,4464494904794943995929),(882,46733002711075),(892,7181492294),(909,14966317163),(915,46734411997225),(918,7181344841),(923,53881774465043),(933,3219787),(943,215509111209993),(947,15906726044),(960,1843372),(962,1745068),(967,8523309103),(968,131407344877727),(971,100617462063273),(972,954870333856481429),(974,819750800968704165),(979,12550856858),(980,16040058974),(993,100617461932185),(1002,126455917600820),(1012,1053958869560975444),(1016,15168135349),(1030,7181082669),(1034,12282405012),(1038,1053968771675185248),(1042,1022421581300048022),(1047,140754603040951),(1048,46734747344921),(1049,1153038616017846344),(1055,17181786269),(1056,572010485097390135),(1057,110513200767071),(1063,50033483751449),(1152,69826370822199),(1153,104466155479194),(1157,9445741876521574203550),(1164,9371981917425580884038),(1166,69825498406943),(1168,6510329929),(1176,1053965470187978848),(1178,140754603040943),(1180,7382851626),(1184,53882177364018),(1188,2089196),(1200,3252519),(1202,1144030867007455301),(1203,1884165),(1209,16040058942),(1210,1040432131384615062),(1211,1035937872303890526),(1213,128658296528958),(1216,131405465510039),(1222,252231819259576340),(1243,1153061707239243950),(1249,8523669542),(1253,6107602964),(1255,13825990839),(1256,8523669598),(1257,499930348655099951),(1258,1062978719843999914),(1263,7248453700),(1271,100065961246871),(1272,12550856857),(1280,12818833518),(1281,17114603710),(1294,7181344845),(1295,102816485245076),(1296,265743167897444377),(1297,544969643463712790),(1303,60480388079689),(1306,7248633892),(1309,8523702366),(1311,46734747541533),(1314,140754602025055),(1319,53881573138485),(1320,60480320970825),(1326,495452590436704297),(1342,1040435979809628329),(1343,17114579127),(1349,102816485245081),(1350,876580),(1351,6107603017),(1354,6912884786),(1362,5704851476),(1371,123156108107928),(1374,1071984270166999111),(1378,252230719546728493),(1381,11476992165),(1383,69826371133531),(1387,15772065955),(1388,128657088421972),(1403,1008928922883293336),(1404,69825901371471),(1411,69825901060151),(1413,279255616248537126),(1415,69826169495607),(1417,117110136520857),(1421,5704925261),(1423,3505160627971728752671),(1426,100617462005913),(1430,127008827957397),(1434,110514207645849),(1435,265743168031735830),(1440,360328106927792153),(1444,7181320242),(1446,100617059377302),(1449,382838407678042141),(1450,58829241180201),(1451,69826169806939),(1454,127007083389081),(1460,122060287697049),(1461,122060086370457),(1462,140754603065569),(1471,1076488969238724799),(1476,140754603040975),(1485,1144042960293060660),(1488,1035926878865449012),(1489,15503630499),(1494,1035944471051493460),(1502,59380205002793),(1503,53331682893849),(1505,4021773044826891501588),(1512,4058644014976307970095),(1514,58829375496247),(1518,69825901371483),(1521,12282405028),(1524,1053958868487168084),(1526,1044962119291134120),(1528,1144042962441273470),(1534,17114685653),(1535,463901551501918253),(1547,7821878900598222798888),(1551,97318457376933),(1559,1076487319434092694),(1564,58830784749609),(1567,382836758209134611),(1568,1153061704621752489),(1570,104465886920857),(1572,7859231810341714550933),(1575,139653681233988),(1576,53332622417945),(1577,46734143496233),(1579,837768498012176421),(1587,9371900854832117121108),(1591,9371954898027645567102),(1602,106663500767381),(1605,382851052867067929),(1607,873802793664045225),(1609,8633913994994082898026),(1611,8523251547150365376687),(1617,15101321390),(1619,8265096218106527268922),(1622,1053941280126369860),(1626,77379517601088471179796636),(1629,60480387653673),(1630,104465887043750),(1645,6912663599),(1654,128658297053311),(1658,129208119894194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2174530 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4202bc271114d 0x216c44288c71442 0x1b5c1d782ec8023 0x18616b8b530192) (w 0x2e8444587d50361 0xc04030886080d7 0x2584008806b05ae 0x161c02b878f050a)) (q (w 0x259c1108325007e 0xc40238457001a 0x141b38007019a 0x2212008c01b0002) (w 0x17201fc85b06b6 0xd6c16b88610b82 0xa144b0803f00d6 0x44124878f123a))) (q (q (w 0x259c1108325019a 0xc40238457001a 0x40028367000e 0x75c03340078036) (w 0x217c44488c510ea 0x19c44040118316 0x62c62b8c6710ae 0x11e09f81f88063)) (q (w 0x504023810d0049 0xf2c3d382f1048a 0x1c02a80110062 0x1e00d80050002) (w 0x2314010835b010d 0x1f4446d885f1112 0x305c0b988808023 0xc42010c249115e)))) (q (q (q (w 0x9646487e9159e 0x17644683050621 0x2d4c03081bd10c5 0xa4c3a58023004a) (w 0x8e48e80cd0f1e 0x1ec443182d90621 0x174011803f06b6 0x247414982770e96)) (q (w 0x19406680210f1e 0x8611083250bd6 0x11ac236820704dd 0x1e9c1788ab7074a) (w 0x172012c3670796 0x15c17380230e96 0x2644bd80cd12ce 0x40088021004a))) (q (q (w 0x8e00d8005000e 0x174188835b10c5 0x8c12482e70e96 0x2d401280cd12f6) (w 0x1c00880010042 0x21e2008c01b000a 0x62c0b9818300c6 0x2e6c49c888c8043)) (q (w 0x8dc1d282530042 0x15401883cb05e2 0x1400080070022 0x91402340058036) (w 0x1e1e587a705e2 0x1b240f483b71889 0x35446c861b1386 0x6c4f888ab00aa))))) (q (q (q (q (w 0x12008c0050002 0x9c45640218092 0x8e45387c101aa 0x2d740718abd194d) (w 0xbcc6178c44804f 0x19e40698acf139e 0x174407c80270ca6 0x22b413889d0804f)) (q (w 0x22044538023004e 0x1400889f10f82 0x8e010801b0002 0x20940ee8b3512ed) (w 0x1b2c36383b70ca6 0x9e07c8b4d13a2 0x14ac29e843b0095 0x9a018c0f916d2))) (q (q (w 0x9e06a80310afa 0x2cd400c8b4d0269 0x9c02a401981f2 0x444f880210046) (w 0x8600280010036 0x8e00289f10001 0x28bc45288430d8d 0x12ac01188af0c86)) (q (w 0x84000800501aa 0xac64940238022 0x14000802313e2 0x2dac01840238042) (w 0x3e45a68acf03ee 0x8c02a80d50956 0x8400280010036 0xf2c1d240058022)))) (q (q (q (w 0x863cc80fc8023 0x1ab42eb8a01191d 0x272c114402385d2 0xd7c0118113175a) (w 0x77c00687970176 0x4002881517c6 0x275407584488047 0x307a013c5d11596)) (q (w 0x9c4e7817b192e 0x44a015c35f05d2 0x2f8c40a85771892 0x52c56b80ae807f) (w 0xd7c174803f008f 0x2f8c00d80230056 0x9b2011c001000a 0x12b407885d713e2))) (q (q (w 0x20543cb803703be 0x43e1876717c6 0x9c4e780f4806f 0x1640848b24804f) (w 0x18f40a482c28097 0x3c40f285d700de 0x12b427040579596 0x2b2c02b81e10906)) (q (w 0x1f0c35a8767006e 0x2f8c40a82e90036 0x8e00280230002 0xedc596844f1909) (w 0x29f44ba8081041e 0x16654688ae806f 0x2f8c0ef803701a1 0x8c0008005102a)))))) (q (q (q (q (q (w 0x14ac0a780ae806f 0x2a3436588db0afa 0x8c17481c906be 0x794145815b076e) (w 0x6c0028be3006e 0x5ec229805d8002 0x2f8c00d81e50516 0x1860008037000a)) (q (w 0x8441db8973067d 0x37c65e834501c6 0xd7c03082150572 0x400282e9006e) (w 0x5ec226805c80c3 0x6c0f280fd0516 0x184002835f17c6 0x88a02ec001006e))) (q (q (w 0x33b402c805d036e 0xba4565801100c2 0x2f8c0e48023006e 0x4600d8001000a) (w 0x12a01bc2ad183d 0x2ec02d803d16ba 0x8c5f181c9102a 0x1400080110d6a)) (q (w 0x16006803a8003 0xe12008c31500e1 0x28bc35089d3158a 0x2f42011c4f105aa) (w 0x86c063816d0532 0x8c32582191242 0x1fc27885eb177e 0x186416a87e11182)))) (q (q (q (w 0x31c03940238396 0x94447285c10436 0x1f84110802308ae 0x400d88df05aa) (w 0x7bc2e8869a8047 0x239201dc0e300fe 0xec297820b0ab2 0x2334011887d18de)) (q (w 0x6c00788a3109e 0x8e00088671122 0x10846454059861a 0x23343f089651182) (w 0x112c179841280b7 0x1762e880e10c1a 0x13a030c0c91785 0x233402d806100ba))) (q (q (w 0x9fc4598a2100b2 0x224445182d5001e 0x8c00d800110ce 0x92c18688cc80b3) (w 0x219c011805910fa 0x8e00088911146 0x3cc07683a111c9 0x86c06381030fc2)) (q (w 0x13ec4e588c10186 0x237c02488cd151e 0x6c45182d5001e 0x49202cc0011122) (w 0x23345478239187e 0xdac18481570092 0x16443e805503ae 0x228c16a800f0fc2))))) (q (q (q (q (w 0x40c00088910036 0x1aa458d808e80b3 0x17840dd40638842 0x16da00fc98d003e) (w 0x39c51185b10672 0x2ec274812b031e 0x19241f48219003e 0x23940278bff19b6)) (q (w 0x237c3f0853d01e6 0x22cc5a9837f05aa 0x2d4c03188c1009a 0x3c3f0827f1166) (w 0x16444888a305aa 0x40118049119a 0x32c04b401f8036 0x1c9c1848c3f0c3a))) (q (q (w 0x21f402a81d706d6 0x40c02488cd003e 0xb5400787e10046 0x4448801b1146) (w 0x2efc278842e803f 0x804155821d0ed2 0x173c0e58b490a06 0x1f842838023861a)) (q (w 0x3bc45182d511be 0x28d40e88c4f101a 0x7c474801b0c86 0x13600088671122) (w 0x28fc33783330ebd 0x23343968123037a 0x228c3f08867009a 0x28d40e880ef001e)))) (q (q (q (w 0x224400f88e90c86 0x140c19a404d8002 0x74416a85cf1692 0xc341a18643146a) (w 0x23a446f81030fc2 0x2fc4079804e80ab 0x3bc43e804d00aa 0x3c00f88e90c86)) (q (w 0x4448801b1146 0xc0028c6e803f 0x16000801b003e 0x7441a786a70045) (w 0x3bc4068a8d009e 0x144748c4f0c86 0x219c00f87e10a0e 0x6c00088df1122))) (q (q (w 0x16c08d804e800b 0x1314510836700c2 0x7c00388b318de 0x14466884f06b6) (w 0x6c000889110ce 0x13c10b887c8047 0x23a45f8864301de 0x224400d80050046)) (q (w 0x124002c01f0002 0x21f406a804e8047 0x23a42e18643177a 0x4448801b0046) (w 0x2302011c005003e 0x34472404d8032 0x224402687e10172 0x8c466801f000a))))))) (q (q (q (q (q (q (w 0x27c4637404d8002 0x6c002801f009a 0x6443e404d8002 0x23a462780ef12ca) (w 0x7c0028023009a 0x412002c0011122 0x15e422882570a2a 0x2b5c35682970aee)) (q (w 0xe1200fc37300f6 0x2a34350807504f6 0x7c47485c30c86 0x13c45df87f11166) (w 0x219c0e580831182 0xdcc03d82210fc2 0x13615a80048047 0x23a402ac08300fd))) (q (q (w 0x134011804f0c86 0x4002801b11be 0x13c14a8b0a8047 0xb8c16485dd06ba) (w 0x219c31a88b3017e 0x1ac406386ab05d6 0x2594212831d006a 0x13ec4e5850b0176)) (q (w 0x237c3f08023119a 0xdcc00088a30036 0xd44b24023800a 0x2ec2cd85110f32) (w 0xbd40f182570636 0x23341b98229062a 0x40028023061a 0x27c0458a8c8047)))) (q (q (q (w 0x1360568ba311d2 0xd0c5aa80b30d41 0x33d44748643151a 0x1014214804d1166) (w 0x7bc5df84631682 0x38c278804517da 0xd4c2f580051182 0x6c46f802310fa)) (q (w 0x23a2022c0011146 0x11411f803919ea 0xe6000800505fa 0x219c2fe80431625) (w 0x401180050072 0xeec07480148073 0x2c2c59b84b7087e 0xd4459886705ba))) (q (q (w 0x197c03f80ad08ae 0x30e40fa8a5d11d2 0xe447289190b82 0x21f41a980050fc2) (w 0xc3400088a30046 0xf343ce825a802b 0xe603c8a1f014a 0x86c09b82991975)) (q (w 0x22cc16e85dd05c6 0x31c43e85eb0072 0x233427d88310176 0xe647488a310ce) (w 0x41c32585830769 0xe4472804f19b6 0x20c405f808b151a 0x31c01a842510ce))))) (q (q (q (q (w 0x272c11c88c10a16 0x237c3f08a8f09f6 0x8c43e8353000a 0x400a88cd1146) (w 0x54c21140398036 0x14442db864902d2 0x2d0445982dd13be 0x2fc462984f10022)) (q (w 0x237c3f089651182 0x228c011887d06a6 0x6c0008015119a 0x8c09340438072) (w 0x1402180350072 0x314458f858e808b 0xccc045878d06ba 0x22cc16e8bd50e6e))) (q (q (w 0x287421281cd0026 0x313c2e18a8d0686 0xd4433804511d2 0x1446f87e10086) (w 0x228c011887d06a6 0x6c0008015119a 0x178408840138072 0x224115859b0392)) (q (w 0x297447486530d22 0x170461c81f50c82 0xe400988e5009e 0x21f41a98015119a) (w 0x1400d88a30046 0x27540bd40138002 0x1d9c3c282870516 0x37454688e9012a)))) (q (q (q (w 0x7241af88150d6a 0x1e5c114401597c6 0xba4013802a8047 0x15c010402786be) (w 0x1904114831503c2 0x23a40118027009e 0x5446689cb151a 0x2f8c1af80bb0392)) (q (w 0x6c0008013102a 0x160298001800a 0x1be43ab84590d39 0x178c406820119b6) (w 0x6bc45c86a90366 0x1f4432082210012 0x6fc65a86508027 0x12bc2978577003a))) (q (q (w 0x2364455881d0026 0x1b4373889b11b6 0x454312862f1292 0x4e0008bfd000a) (w 0x1b9c5178a451241 0x141c06d8832802b 0x190400486e7002a 0x40d789671292)) (q (w 0x9cc57b83988037 0x15dc0df86510ce6 0x252403686e70a5e 0x14009801b17fa) (w 0x11fa009c5710002 0x226c46288d90b82 0x6e0008009035e 0x2e2449a8673136d)))))) (q (q (q (q (q (w 0x28ba010c6e7003b 0x231c56c824717d2 0x13ec51f80c08057 0x18bc00481af0056) (w 0x6e000801b0042 0x17c0cb86251281 0x280c2ca83b707a2 0x79c3178009035e)) (q (w 0x14015c0010036 0x8400040138026 0xd6373882e8043 0xd434482cd1881) (w 0xf5c36d84df00a6 0x40098a7f0dce 0x21e400a80848027 0x32b45de81d903a2))) (q (q (w 0x141c31781af0bca 0x259c00d89490c82 0x40048931000a 0xaa004c0130042) (w 0x240e786e7034e 0x401a80098002 0x252403681848027 0x29fc26f86890562)) (q (w 0x1b9c1eb86db0f22 0x4c00080050012 0x1600080090552 0x264a4825f055d) (w 0x19cc2d383d91215 0x1e4428a802c8027 0x1b6402f81bf0a56 0x2ff437380530026)))) (q (q (q (w 0x1e14147828d04be 0x4004835f1292 0x7406b4009800a 0x2600086e70012) (w 0x134c1c680330a55 0x16545b6805f16fe 0x1b9c26781cf1406 0xa340ce831317c6)) (q (w 0x1400089490f02 0x36409940018012 0x40b7817d04a2 0x40432e81668013) (w 0x40b7817d0012 0x4e55281328013 0x42c064884f00ba 0x10200ac001023a))) (q (q (w 0x6e3548b1b147e 0x1a8c18c83e90bc5 0x5fc372801b16a6 0x4cc0dc83e104fe) (w 0x5f40bc801501e6 0x56416a811d02de 0x2400081190002 0x9fc17f4015801e)) (q (w 0x5bc08082d500d2 0x4640ac80150002 0x560008009023a 0x46408580c90025) (w 0x4e0008009023a 0x13f457c891d0645 0x115c00dca9509fe 0x5fc16b81790026))))) (q (q (q (q (w 0x340808bdd000e 0x5f40b78009023a 0x4e0008119002a 0x3e401481f70061) (w 0x2f74003817f0026 0x5f4004800d0202 0x26000816f002a 0x82c009c1170201)) (q (w 0x64c024803b0a5e 0x155200ac00102b2 0x98c094863f090a 0x3dc29340218ba2) (w 0x14f4225802101a6 0xf8427d80a70266 0x4740be80110b02 0x5bc00481a9002a))) (q (q (w 0x5bc0ac80130002 0x4600080090326 0x2400080030351 0x43400340038022) (w 0x40b781a905e2 0x5f40088003023a 0x5f2001c0090002 0x4003c16f16ae)) (q (w 0x40018171061a 0x27bc2b082348013 0x42c427871b03e2 0x408e816f01e6) (w 0x1b942c380928023 0x293c27f84fd1476 0x44080809108f2 0x2ac08c800f02b2)))) (q (q (q (w 0x4745288133038e 0x11d40b8817d0012 0x3e000816f0006 0x940bf82d70035) (w 0x3c10b80190202 0x2944099811902f2 0x5c40be8009023a 0x40b7800308ea)) (q (w 0x3e000809a8013 0x462b880098012 0x4640ac82d50015 0x44080800902e2) (w 0x14d40d0400b8002 0x474005872d0266 0x400481710022 0x2604017811e8017))) (q (q (w 0x164c2cb89ef09ee 0x90c29384fb1946 0x3cc22582df083a 0x1cb409940118a6a) (w 0x5c40e380110027 0x4600580010012 0x5c400882170025 0x472005c00b0002)) (q (w 0x4004800b0ae2 0x47a004c0090142 0x47400b84fb053e 0x1bcc26781c705be) (w 0x2e2b880090002 0x5bc09983e1049d 0x2c0be80090136 0x16043d440118002)))))))) (q (q (q (q (q (w 0x4401e80c500a2 0x2c0be816f001a 0x4600080090136 0x40432e890102b1) (w 0x8c009c16f02fe 0x440808bdd04fe 0x26c005817d02de 0x7a008c0010012)) (q (w 0x152006c2b5001a 0x24008800d007e 0x85c5878158801b 0xf404e817f02e2) (w 0x5bc23a8a2f0266 0x2ac04d800b02fa 0x40048373001a 0x4406880128023))) (q (q (w 0x28bc099803d013a 0x2ac005817d06e6 0x2404d816f08ea 0x4ca008c001001a) (w 0x4e000817d145e 0x4c04187970f09 0x3405584750022 0x404d800b02de)) (q (w 0x3bc0b840098012 0x240c981190006 0x12c02340038002 0x2f8c1af8027007e) (w 0x2e00182e90012 0xedc0ad80371979 0x2f8c00584750d92 0x4004816f0006)))) (q (q (q (w 0x3bc0c9400b801e 0x1408c800902e2 0x5640e38a4e801b 0x7400281190016) (w 0xc0d786e709f6 0x652008c005023a 0x4400186e701de 0x2400281930232)) (q (w 0x20fc07d86c08007 0xc84359890307da 0x17940e48a8b0636 0x2c3c0bf400585d6) (w 0x564001816f000a 0x71c0b880ab0016 0x5f2002c00f0002 0x26c0b7811d021a))) (q (q (w 0x4600182eb0002 0x2a2c0f080570639 0x1afc114831506ea 0xbac0088327019e) (w 0x4600280030012 0x11c4239812d01a5 0x2fb415e808901c6 0xdd435686bf0b36)) (q (w 0xc9c00485d1024e 0x2458381008013 0x210404d816f02b2 0x26c0b7801102fe) (w 0x2c0ac8003000a 0x5c2002c00102fa 0x3c1868001000e 0x2c0da4007800a))))) (q (q (w 0x40b780ad02fe 0xc002800f000e 0x3c000816f03f6 0x2840064003800a) (w 0xc1a080058006 0x5c08e84fb023e 0x1426782df038e 0x15c400080030de6)) (w 0x6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h44 h50 h52 h56 h58 h59 h61 h64 h94 h96 h105 h107 h110 h114 h120 h122 h123 h125 h126 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2174530 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3956,(R u1 Z5 1),(R u1 Z5 1)⟩,Z923,(R u96 (R Z1639 u94 94) 96),(R Z2642 u123 123)⟩,⟨⟨(R u71 Z309 71),Z4049,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1074 6),Z1850,Z2849⟩,⟨Z521,Z1277,(R u57 Z2081 57),Z3323⟩,⟨(R u71 Z723 71),(R u96 Z1419 96),Z2385,Z3668⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3980,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z951,Z1698,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u1 Z370 1),Z4074,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1126 7),(R u6 Z1912 6),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨Z566,(R (R Z1320 u94 94) u122 122),(R u107 Z2214 107),Z3388⟩,⟨(R u96 Z781 96),Z1468,(R u107 Z2421 107),Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4003,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z992,(R Z1772 u43 43),Z2753⟩,⟨⟨Z428,Z4112,Z428,Z428⟩,Z1163,(R u7 Z1967 7),(R u126 (R (R (R Z3206 u94 94) u122 122) u125 125) 126)⟩,⟨Z618,(R Z1370 u123 123),Z2263,Z3491⟩,⟨(R u65 Z832 65),Z1550,(R u57 (R u50 Z2490 50) 57),Z3911⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4026,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1034,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u56 Z2813 56)⟩,⟨⟨Z469,Z4153,Z469,Z469⟩,(R u57 Z1232 57),Z2005,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u70 Z670 70),Z1403,(R u110 Z2306 110),Z3603⟩,⟨Z876,Z1573,(R u50 Z2560 50),Z3937⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3962,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z928,(R u1 Z1649 1),Z2681⟩,⟨⟨(R u71 Z313 71),Z4055,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1093 70),Z1866,(R Z2855 u120 120)⟩,⟨Z532,(R (R Z1291 u58 58) u154 154),Z2126,Z3352⟩,⟨(R u71 Z730 71),Z1428,Z2396,Z3703⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3984,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z972 u148 148),(R u50 Z1705 50),Z2729⟩,⟨⟨(R u1 Z383 1),Z4081,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1132 u151 151),(R u70 Z1935 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z576,Z1333,(R (R u107 Z2221 107) u123 123),Z3422⟩,⟨(R u1 Z795 1),(R (R Z1478 u94 94) u125 125),Z2432,Z3899⟩⟩,⟨⟨⟨Z163,Z4009,Z163,Z163⟩,Z999,Z1778,(R u56 (R u50 Z2765 50) 56)⟩,⟨⟨Z437,Z4118,Z437,Z437⟩,Z1190,(R u7 Z1976 7),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z628 u69 69),(R Z1374 u123 123),Z2267,Z3505⟩,⟨Z845,(R Z1558 u32 32),(R u57 Z2499 57),Z3917⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4032,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1045,Z1831,Z2818⟩,⟨⟨Z477,Z4161,Z477,Z477⟩,(R u121 Z1246 121),(R u56 Z2017 56),Z3296⟩,⟨(R u7 Z691 7),(R u96 Z1407 96),(R u126 (R u110 Z2361 110) 126),Z3632⟩,⟨Z898,Z1579,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3968,(R u65 Z25 65),(R u65 Z25 65)⟩,Z935,(R u65 Z1673 65),(R (R Z2694 u114 114) u120 120)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4062,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1105 u94 94),Z1886,(R u56 Z2863 56)⟩,⟨(R (R Z552 u44 44) u140 140),(R (R Z1295 u58 58) u154 154),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3375⟩,⟨Z743,Z1440,(R u107 Z2409 107),Z3756⟩⟩,⟨⟨⟨Z88,Z3991,Z88,Z88⟩,(R (R Z977 u52 52) u148 148),Z1720,Z2739⟩,⟨⟨(R u65 Z399 65),Z4087,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1146 71),(R u70 Z1944 70),Z3095⟩,⟨Z580,(R (R Z1346 u59 59) u155 155),(R u107 Z2252 107),Z3441⟩,⟨(R u1 Z806 1),Z1487,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3903⟩⟩,⟨⟨⟨Z189,Z4015,Z189,Z189⟩,Z1003,(R u107 Z1786 107),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨Z451,Z4134,Z451,Z451⟩,(R Z1212 u120 120),(R u71 Z1993 71),Z3245⟩,⟨(R u6 Z641 6),Z1379,Z2276,Z3524⟩,⟨(R u50 Z854 50),(R u96 Z1564 96),(R u121 Z2525 121),Z3923⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4037,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1057,Z1839,Z2823⟩,⟨Z501,(R u121 Z1255 121),(R u56 Z2028 56),(R u126 (R u96 Z3303 96) 126)⟩,⟨(R u7 Z700 7),Z1411,(R u126 (R u110 Z2367 110) 126),Z3642⟩,⟨Z903,(R u96 Z1622 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3974,(R u65 Z32 65),(R u65 Z32 65)⟩,Z945,(R Z1687 u105 105),Z2700⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4068,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1118 7),Z1895,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨Z556,(R Z1316 u94 94),(R u110 Z2161 110),Z3382⟩,⟨(R Z763 u32 32),(R (R Z1453 u61 61) u157 157),Z2416,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3997,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z984,(R Z1745 u114 114),(R Z2748 u125 125)⟩,⟨⟨(R Z417 u105 105),Z4105,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1153 71),(R u110 (R u70 Z1951 70) 110),(R (R Z3101 u122 122) u123 123)⟩,⟨(R Z601 u5 5),Z1356,(R u107 Z2256 107),Z3470⟩,⟨(R u65 Z824 65),Z1545,(R u110 Z2464 110),Z3907⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4020,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1022,Z1800,(R u56 Z2809 56)⟩,⟨⟨Z460,Z4141,Z460,Z460⟩,(R u57 Z1225 57),(R u71 Z2000 71),(R (R Z3258 u123 123) u125 125)⟩,⟨(R (R Z656 u46 46) u142 142),Z1390,(R (R (R Z2300 u46 46) u61 61) u173 173),Z3550⟩,⟨(R u50 Z863 50),(R u96 Z1569 96),(R u121 Z2532 121),Z3929⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4043,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1067 6),Z1846,Z2844⟩,⟨(R u107 Z510 107),(R u121 Z1261 121),(R Z2063 u120 120),Z3318⟩,⟨(R u71 Z714 71),Z1415,(R u126 (R u110 Z2374 110) 126),Z3661⟩,⟨Z913,(R u96 (R Z1635 u94 94) 96),Z2627,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3957,(R u1 Z11 1),(R u1 Z11 1)⟩,Z924,Z1640,(R Z2644 u123 123)⟩,⟨⟨(R u71 Z310 71),Z4051,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1077 6),Z1851,Z2850⟩,⟨Z527,Z1280,(R u57 Z2083 57),Z3327⟩,⟨(R u71 Z726 71),(R u96 Z1420 96),Z2386,Z3670⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3981,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z952,(R u50 Z1699 50),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u1 Z373 1),Z4076,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1127 7),(R u6 Z1918 6),(R u57 Z2926 57)⟩,⟨Z568,(R (R Z1321 u94 94) u122 122),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3390⟩,⟨(R u96 Z784 96),Z1471,Z2422,Z3896⟩⟩,⟨⟨⟨Z141,Z4004,Z141,Z141⟩,Z993,(R u107 Z1774 107),(R u56 (R u50 Z2754 50) 56)⟩,⟨⟨Z431,Z4114,Z431,Z431⟩,(R u56 Z1170 56),(R u7 Z1968 7),Z3211⟩,⟨Z622,(R Z1371 u123 123),Z2264,Z3498⟩,⟨(R u65 Z834 65),Z1552,(R u57 (R u50 Z2493 50) 57),Z3912⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4027,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1035,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u56 Z2814 56)⟩,⟨⟨Z472,Z4155,Z472,Z472⟩,(R u57 Z1234 57),Z2011,(R u126 Z3291 126)⟩,⟨(R u110 (R u70 Z674 70) 110),Z1404,(R u110 Z2311 110),Z3608⟩,⟨Z882,Z1575,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3963,(R u65 Z21 65),(R u65 Z21 65)⟩,Z929,(R u1 Z1650 1),Z2682⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4057,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1095 70),Z1869,(R Z2856 u120 120)⟩,⟨Z538,(R (R Z1292 u58 58) u154 154),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3353⟩,⟨(R u71 Z732 71),Z1430,Z2398,Z3750⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3985,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R Z973 u52 52) u148 148),(R u50 Z1707 50),Z2730⟩,⟨⟨(R u1 Z385 1),Z4082,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1139 71),(R u70 Z1938 70),(R u121 Z2943 121)⟩,⟨Z577,Z1339,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3424⟩,⟨(R u1 Z798 1),(R (R Z1479 u94 94) u125 125),Z2435,Z3900⟩⟩,⟨⟨⟨Z164,Z4010,Z164,Z164⟩,Z1000,(R u107 Z1780 107),(R u56 (R u50 Z2766 50) 56)⟩,⟨⟨Z440,Z4120,Z440,Z440⟩,(R u96 Z1191 96),(R u7 Z1977 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z633,Z1375,Z2268,Z3517⟩,⟨Z847,(R u96 Z1561 96),(R u57 Z2502 57),Z3918⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4033,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1048,Z1833,Z2819⟩,⟨⟨Z480,Z4166,Z480,Z480⟩,(R u121 Z1249 121),(R u56 Z2019 56),(R u96 Z3297 96)⟩,⟨(R u7 Z694 7),(R u96 Z1408 96),(R u110 Z2362 110),Z3633⟩,⟨Z899,Z1586,Z2594,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3969,(R u65 Z26 65),(R u65 Z26 65)⟩,Z937,(R u65 Z1676 65),(R (R Z2695 u114 114) u120 120)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4063,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1110,Z1889,(R u56 Z2869 56)⟩,⟨(R (R Z553 u44 44) u140 140),Z1297,(R u110 Z2154 110),Z3376⟩,⟨Z746,Z1442,(R u107 Z2413 107),Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3992,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z978,Z1721,Z2742⟩,⟨⟨(R u65 Z402 65),Z4089,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1148 71),(R u110 (R u70 Z1946 70) 110),Z3098⟩,⟨Z590,(R (R Z1347 u59 59) u155 155),(R u107 Z2253 107),Z3443⟩,⟨(R u1 Z809 1),(R (R Z1505 u32 32) u62 62),(R (R (R Z2459 u46 46) u64 64) u176 176),Z3904⟩⟩,⟨⟨⟨Z190,Z4016,Z190,Z190⟩,Z1004,(R u107 Z1789 107),Z2806⟩,⟨⟨Z453,Z4135,Z453,Z453⟩,Z1216,(R u71 Z1994 71),Z3246⟩,⟨(R u6 Z644 6),Z1384,Z2287,Z3545⟩,⟨Z856,(R u96 Z1565 96),(R u121 Z2528 121),Z3924⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4039,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u6 Z1060 6),Z1841,Z2824⟩,⟨(R u107 Z504 107),(R u121 Z1257 121),Z2033,(R u126 (R u96 Z3306 96) 126)⟩,⟨(R u7 Z701 7),(R u96 Z1412 96),(R u126 (R u110 Z2369 110) 126),Z3644⟩,⟨Z905,(R u96 Z1623 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3977,(R u65 Z33 65),(R u65 Z33 65)⟩,Z947,Z1693,Z2703⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4069,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1120 7),(R Z1900 u69 69),(R (R u56 (R Z2882 u52 52) 56) u184 184)⟩,⟨Z560,(R (R Z1317 u94 94) u122 122),(R (R Z2167 u105 105) u122 122),Z3384⟩,⟨(R u96 Z771 96),(R (R Z1454 u61 61) u157 157),Z2418,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3998,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z986,Z1746,(R Z2750 u125 125)⟩,⟨⟨Z421,Z4107,Z421,Z421⟩,(R u71 Z1155 71),Z1958,(R (R Z3102 u122 122) u123 123)⟩,⟨(R Z602 u5 5),Z1360,(R u107 Z2257 107),Z3472⟩,⟨(R u65 Z826 65),Z1546,(R u110 Z2465 110),Z3908⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4021,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1025 u5 5),Z1812,(R u56 Z2810 56)⟩,⟨⟨Z463,Z4142,Z463,Z463⟩,(R u57 Z1226 57),(R u71 Z2002 71),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u70 Z661 70),Z1391,(R (R (R Z2301 u46 46) u61 61) u173 173),Z3559⟩,⟨Z866,(R u96 Z1570 96),(R Z2537 u114 114),Z3930⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4045,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1069 6),Z1847,Z2845⟩,⟨(R u107 Z513 107),Z1263,(R u57 Z2070 57),Z3319⟩,⟨(R u71 Z717 71),Z1416,(R u110 Z2377 110),Z3663⟩,⟨Z916,(R u96 (R Z1636 u94 94) 96),Z2630,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3958,(R u1 Z15 1),(R u1 Z15 1)⟩,Z925,(R u1 Z1644 1),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z311 71),Z4052,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1086 70),Z1852,(R Z2853 u120 120)⟩,⟨Z528,Z1283,(R Z2086 u43 43),Z3328⟩,⟨(R u71 Z727 71),Z1421,Z2390,Z3689⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3982,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z963,(R u50 Z1701 50),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u1 Z377 1),Z4078,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1129 7),(R u6 Z1921 6),(R u57 Z2927 57)⟩,⟨Z574,Z1322,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3415⟩,⟨Z787,(R (R Z1476 u94 94) u125 125),(R u107 Z2425 107),Z3897⟩⟩,⟨⟨⟨Z161,Z4005,Z161,Z161⟩,Z995,Z1775,(R u50 Z2759 50)⟩,⟨⟨Z433,Z4115,Z433,Z433⟩,(R u56 Z1176 56),(R u7 Z1973 7),Z3231⟩,⟨Z625,(R Z1372 u123 123),Z2265,Z3500⟩,⟨(R u65 Z835 65),Z1553,(R u57 (R u50 Z2496 50) 57),Z3915⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4029,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1037,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u56 Z2815 56)⟩,⟨⟨Z473,Z4157,Z473,Z473⟩,(R u57 Z1235 57),Z2013,(R u126 Z3293 126)⟩,⟨(R u110 (R u70 Z677 70) 110),Z1405,(R (R Z2328 u105 105) u125 125),Z3610⟩,⟨(R Z894 u114 114),Z1576,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3964,(R u65 Z22 65),(R u65 Z22 65)⟩,Z931,(R u1 Z1655 1),Z2683⟩,⟨⟨Z315,Z4058,Z315,Z315⟩,(R u70 Z1099 70),(R Z1874 u5 5),(R Z2857 u120 120)⟩,⟨(R (R Z550 u44 44) u140 140),(R (R Z1293 u58 58) u154 154),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3372⟩,⟨Z735,Z1431,(R Z2404 u43 43),Z3752⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3986,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z975 u52 52) u148 148),(R u50 Z1710 50),Z2733⟩,⟨⟨(R Z391 u137 137),Z4084,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1142 71),(R u110 (R u70 Z1940 70) 110),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨Z578,(R (R Z1344 u59 59) u155 155),(R u107 Z2250 107),Z3425⟩,⟨(R u1 Z800 1),(R Z1480 u125 125),Z2444,Z3901⟩⟩,⟨⟨⟨Z187,Z4013,Z187,Z187⟩,Z1001,(R u107 Z1783 107),(R u126 Z2787 126)⟩,⟨⟨Z443,Z4122,Z443,Z443⟩,(R u96 Z1194 96),(R u7 Z1978 7),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u6 Z635 6),Z1377,Z2269,Z3519⟩,⟨(R u50 Z849 50),(R u96 Z1562 96),(R u57 Z2503 57),Z3921⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4034,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1051 u69 69),Z1835,Z2820⟩,⟨(R Z496 u43 43),(R u121 Z1251 121),(R u56 Z2023 56),(R u96 Z3300 96)⟩,⟨(R u7 Z695 7),Z1409,(R u126 (R u110 Z2363 110) 126),Z3635⟩,⟨Z900,(R u96 Z1620 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3970,(R u65 Z27 65),(R u65 Z27 65)⟩,Z939,(R u65 Z1679 65),(R (R Z2696 u114 114) u120 120)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4065,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1113 7),Z1890,(R u56 Z2875 56)⟩,⟨Z554,Z1303,(R u110 Z2156 110),Z3378⟩,⟨Z752,(R (R Z1450 u61 61) u157 157),(R u107 Z2414 107),Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3993,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z981,(R Z1742 u114 114),Z2745⟩,⟨⟨(R u65 Z405 65),Z4102,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1150 71),(R u110 (R u70 Z1949 70) 110),(R (R Z3099 u122 122) u123 123)⟩,⟨Z596,(R (R Z1348 u59 59) u155 155),(R u107 Z2254 107),Z3446⟩,⟨(R Z814 u145 145),(R (R Z1507 u32 32) u62 62),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3905⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4017,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1013,Z1795,(R u56 Z2807 56)⟩,⟨⟨Z457,Z4137,Z457,Z457⟩,(R u57 Z1220 57),(R u71 Z1997 71),Z3247⟩,⟨(R u6 Z647 6),Z1385,(R (R (R Z2297 u46 46) u61 61) u173 173),Z3546⟩,⟨(R u50 Z858 50),(R u96 Z1566 96),(R u121 Z2529 121),Z3927⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4040,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1063 6),Z1844,Z2832⟩,⟨Z506,(R u121 Z1258 121),Z2042,(R u96 Z3309 96)⟩,⟨(R u7 Z704 7),(R u96 Z1413 96),(R u126 (R u110 Z2371 110) 126),Z3645⟩,⟨Z907,(R u96 Z1633 96),Z2623,Z3948⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3978,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z948,Z1694,Z2712⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4071,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1122 7),(R Z1901 u69 69),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨Z563,(R (R Z1318 u94 94) u122 122),(R u107 Z2201 107),Z3385⟩,⟨(R u96 Z775 96),Z1465,(R u107 Z2419 107),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3999,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z989,Z1752,(R Z2751 u125 125)⟩,⟨⟨Z424,Z4108,Z424,Z424⟩,(R u71 Z1156 71),(R u7 Z1962 7),(R Z3103 u123 123)⟩,⟨Z612,Z1362,(R u107 Z2258 107),Z3488⟩,⟨(R u65 Z828 65),Z1547,Z2486,Z3909⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4023,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1027 u5 5),(R (R (R Z1820 u44 44) u52 52) u164 164),(R u56 Z2811 56)⟩,⟨⟨Z466,Z4144,Z466,Z466⟩,(R u57 Z1229 57),(R u71 Z2003 71),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u70 Z664 70),Z1395,(R (R Z2302 u61 61) u173 173),Z3598⟩,⟨Z872,Z1571,(R u50 Z2547 50),Z3933⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4047,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1071 6),Z1848,Z2846⟩,⟨(R u107 Z516 107),Z1269,(R u57 Z2072 57),Z3320⟩,⟨(R u71 Z720 71),Z1417,Z2382,Z3665⟩,⟨Z919,(R u96 (R Z1637 u94 94) 96),Z2639,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3961,(R u1 Z17 1),(R u1 Z17 1)⟩,Z926,(R u1 Z1647 1),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z312 71),Z4054,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1089 70),Z1860,(R Z2854 u120 120)⟩,⟨Z529,Z1286,Z2117,Z3351⟩,⟨(R u71 Z729 71),Z1425,Z2392,Z3697⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3983,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z965,Z1704,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u1 Z379 1),Z4079,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1130 7),(R u6 Z1924 6),(R u57 Z2928 57)⟩,⟨Z575,Z1327,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3417⟩,⟨Z792,(R (R Z1477 u94 94) u125 125),(R u107 Z2427 107),Z3898⟩⟩,⟨⟨⟨Z162,Z4006,Z162,Z162⟩,Z998,(R u107 Z1777 107),(R u50 Z2760 50)⟩,⟨⟨Z434,Z4117,Z434,Z434⟩,(R Z1184 u32 32),(R u7 Z1974 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z627 u69 69),(R Z1373 u123 123),Z2266,Z3501⟩,⟨(R u65 Z837 65),(R Z1555 u32 32),(R u57 (R u50 Z2497 50) 57),Z3916⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4031,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1039,Z1828,Z2817⟩,⟨⟨Z474,Z4159,Z474,Z474⟩,Z1237,Z2016,(R u126 (R u96 Z3294 96) 126)⟩,⟨Z686,(R u96 Z1406 96),(R u126 (R u110 Z2358 110) 126),Z3613⟩,⟨(R Z896 u114 114),Z1578,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3967,(R u65 Z23 65),(R u65 Z23 65)⟩,Z933,(R u65 Z1670 65),Z2693⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4060,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1102 70),(R Z1875 u5 5),(R u56 Z2862 56)⟩,⟨(R (R Z551 u44 44) u140 140),(R (R Z1294 u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3373⟩,⟨Z739,Z1439,(R Z2408 u43 43),Z3754⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3988,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z976 u52 52) u148 148),Z1715,Z2738⟩,⟨⟨(R u65 Z396 65),Z4085,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1144 71),(R u70 Z1941 70),Z3052⟩,⟨Z579,(R (R Z1345 u59 59) u155 155),(R u107 Z2251 107),Z3427⟩,⟨(R u1 Z804 1),Z1486,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3902⟩⟩,⟨⟨⟨Z188,Z4014,Z188,Z188⟩,Z1002,Z1784,(R u126 Z2788 126)⟩,⟨⟨Z450,Z4132,Z450,Z450⟩,(R u96 Z1200 96),(R u71 Z1988 71),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R u6 Z638 6),Z1378,Z2275,Z3521⟩,⟨(R u50 Z852 50),(R u96 Z1563 96),(R u57 Z2505 57),Z3922⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4036,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1053 u69 69),Z1837,Z2821⟩,⟨(R Z500 u43 43),(R u121 Z1252 121),(R u56 Z2025 56),(R u126 Z3302 126)⟩,⟨(R u7 Z697 7),Z1410,(R u126 (R u110 Z2365 110) 126),Z3641⟩,⟨Z902,(R u96 Z1621 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3973,(R u65 Z31 65),(R u65 Z31 65)⟩,Z942,(R u65 Z1685 65),(R (R Z2699 u114 114) u120 120)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4066,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1116 7),Z1892,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨Z555,Z1309,Z2158,Z3380⟩,⟨(R Z760 u32 32),(R (R Z1451 u61 61) u157 157),(R u107 Z2415 107),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3994,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z982,(R Z1744 u114 114),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z408 65),Z4104,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1152 71),(R u70 Z1950 70),(R (R Z3100 u122 122) u123 123)⟩,⟨Z599,Z1351,(R u107 Z2255 107),Z3469⟩,⟨(R u65 Z821 65),Z1534,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3906⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4018,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1019,Z1799,(R u56 Z2808 56)⟩,⟨⟨Z459,Z4139,Z459,Z459⟩,(R u57 Z1223 57),(R u71 Z1999 71),Z3257⟩,⟨(R u6 Z650 6),Z1389,(R (R (R Z2299 u46 46) u61 61) u173 173),Z3547⟩,⟨(R u50 Z860 50),(R u96 Z1567 96),(R u121 Z2531 121),Z3928⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4042,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1065 6),Z1845,Z2843⟩,⟨(R u107 Z507 107),(R u121 Z1260 121),(R Z2061 u120 120),Z3317⟩,⟨(R u7 Z706 7),(R u96 Z1414 96),(R u126 (R u110 Z2372 110) 126),Z3651⟩,⟨Z911,(R u96 (R Z1634 u94 94) 96),Z2626,Z3949⟩⟩⟩,⟨⟨⟨⟨Z35,Z3979,Z35,Z35⟩,Z950,(R u50 Z1696 50),Z2713⟩,⟨⟨Z368,Z4072,Z368,Z368⟩,(R u7 Z1124 7),(R Z1902 u69 69),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨Z564,(R Z1319 u122 122),(R u107 Z2203 107),Z3386⟩,⟨(R u96 Z777 96),Z1466,(R u107 Z2420 107),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4000,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z990,(R Z1768 u43 43),(R Z2752 u125 125)⟩,⟨⟨Z425,Z4110,Z425,Z425⟩,Z1158,(R u7 Z1965 7),(R u126 (R u110 Z3198 110) 126)⟩,⟨Z616,Z1365,(R u107 Z2259 107),Z3489⟩,⟨(R u65 Z830 65),Z1549,Z2488,Z3910⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4024,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1032,(R (R Z1821 u44 44) u164 164),(R u56 Z2812 56)⟩,⟨⟨Z468,Z4146,Z468,Z468⟩,(R u57 Z1231 57),(R u71 Z2004 71),(R Z3261 u125 125)⟩,⟨(R u110 (R u70 Z668 70) 110),(R u96 Z1402 96),(R u110 Z2304 110),Z3602⟩,⟨Z873,Z1572,(R u50 Z2551 50),Z3934⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4048,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1073 6),Z1849,Z2847⟩,⟨(R u107 Z519 107),Z1271,(R u57 Z2074 57),Z3321⟩,⟨(R u71 Z721 71),(R u96 Z1418 96),Z2384,Z3666⟩,⟨Z921,(R u96 Z1638 96),(R Z2641 u123 123),Z3955⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
