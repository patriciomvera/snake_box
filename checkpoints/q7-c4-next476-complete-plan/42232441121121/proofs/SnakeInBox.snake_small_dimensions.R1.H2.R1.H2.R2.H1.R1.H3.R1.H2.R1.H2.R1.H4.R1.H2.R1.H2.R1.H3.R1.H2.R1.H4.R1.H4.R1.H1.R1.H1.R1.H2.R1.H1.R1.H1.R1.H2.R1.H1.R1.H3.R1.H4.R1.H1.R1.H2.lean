import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2422355 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16107233392) (lf 286725) (lf 286725)) (lf 26940786647049) (lf 7315497035) (lf 68727060930667)) (node (node (lf 1433745) (lf 1523894) (lf 1433745) (lf 1433745)) (lf 3288703017) (lf 14295916739) (lf 132507057660081)) (node (lf 118208171548823) (lf 8389107765) (lf 1810525) (lf 3211535)) (node (lf 14966595743) (lf 56630151028807) (lf 15504007331) (lf 3285391))) (node (node (node (lf 1089541) (lf 14228267092) (lf 1089541) (lf 1089541)) (lf 8560081976655523119240) (lf 15906611405) (lf 132507057873101)) (node (node (lf 1450129) (lf 16644522104) (lf 1450129) (lf 1450129)) (lf 33538661834789) (lf 414377900465750036) (lf 2039929)) (node (lf 17593863929864) (lf 1135011022429847708) (lf 139103053766869) (lf 3211553)) (node (lf 2886000675) (lf 127008023044291) (lf 60480052543526) (lf 12080021509))) (node (node (node (lf 1368199) (lf 98966247473176) (lf 1368199) (lf 1368199)) (lf 837765199746654370) (lf 13893198023) (lf 7584211023)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 103366241058964) (lf 47834259308566) (lf 139104127525053)) (node (lf 120407194837147) (lf 13624713411) (lf 1576312102422495310) (lf 3227955)) (node (lf 88253503491431971867082756) (lf 110514274869385) (lf 132506789404841) (lf 15704342533))) (node (node (node (lf 630813) (lf 117659019165736) (lf 630813) (lf 630813)) (lf 15906218155) (lf 132505178579145) (lf 1076488969238724782)) (node (node (lf 117110136283283) (lf 138554572243056) (lf 117110136283283) (lf 117110136283283)) (lf 136901614280857) (lf 423388948615282762) (lf 3195139)) (node (lf 4093878293) (lf 5167980613) (lf 140752388325584) (lf 3342667)) (node (lf 100617059377319) (lf 12175328519692063703115) (lf 495455339820105770) (lf 1491079)))) (node (node (node (node (lf 548899) (lf 10201735192) (lf 548899) (lf 548899)) (lf 26391030841352) (lf 6241755205) (lf 7315742765)) (node (node (lf 1695879) (lf 14631223386) (lf 1695879) (lf 1695879)) (lf 11216124826914660876304) (lf 14430134419) (lf 9445818464107210014928)) (node (lf 118209782145171) (lf 68723570810909) (lf 68725718605901) (lf 3326223)) (node (lf 999887088878043286) (lf 56630687948871) (lf 7315677253) (lf 3187075))) (node (node (node (lf 565253) (lf 14630920282) (lf 565253) (lf 565253)) (lf 1400875) (lf 6376005711) (lf 139104396091597)) (node (node (lf 1812111379) (lf 119860189937736) (lf 1812111379) (lf 1812111379)) (lf 32988906012708) (lf 121510330671253) (lf 17181909176)) (node (lf 101715094462601) (lf 401441) (lf 14832804045) (lf 3227943)) (node (lf 15235063971) (lf 8486466154191170060422) (lf 128108608643239) (lf 1523717))) (node (node (node (lf 79790579942186610048679940) (lf 116558433779736) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288703019) (lf 16040714439) (lf 13503521126143666995278)) (node (node (lf 46732801122323) (lf 126458467762266) (lf 46732801122323) (lf 46732801122323)) (lf 12349530262) (lf 122609976631447) (lf 1153060608667254972)) (node (lf 120407194820755) (lf 14161600707) (lf 14967038159) (lf 3350935)) (node (lf 99517413531813) (lf 1044949476249747652) (lf 136905372803273) (lf 16912449541))) (node (node (node (lf 1417361) (lf 131952670539816) (lf 1417361) (lf 1417361)) (lf 12684992677) (lf 1728595) (lf 62129789829168)) (node (lf 117110136348821) (lf 1116994424628740248) (lf 122610379350219) (lf 3260675)) (node (lf 10537361557) (lf 112713432342723) (lf 140752388227232) (lf 3342673)) (node (lf 127005338427555) (lf 129206375243971) (lf 130307900334251) (lf 13422878792)))) (node (node (node (node (lf 1597573) (lf 12080783412) (lf 1597573) (lf 1597573)) (lf 128105521160359) (lf 13758980293) (lf 7584194637)) (node (node (lf 927837191354318982) (lf 16912924796) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030833321) (lf 1744981) (lf 9445818464106941382832)) (node (lf 7896026202252887867526) (lf 139100906021045) (lf 12839352759550854397980) (lf 3211543)) (node (lf 10805829789) (lf 98531217821735768159698950) (lf 7248560196) (lf 1106053))) (node (node (node (lf 1613957) (lf 15704662122) (lf 1613957) (lf 1613957)) (lf 129204361732267) (lf 7449731147) (lf 1080994218401956012)) (node (node (lf 3422773267) (lf 138551887888456) (lf 3422773267) (lf 3422773267)) (lf 103916265447589) (lf 117112082825364) (lf 68726792364093)) (node (lf 828750302635278484) (lf 4765294659) (lf 16980353181) (lf 3195179)) (node (lf 1017906985415508131) (lf 44535120453701) (lf 131407143297191) (lf 14227767301))) (node (node (node (lf 6198790635083801870468) (lf 128653061865496) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4094042157) (lf 62127843418185) (lf 132507192058063)) (node (node (lf 46732801187861) (lf 138553095848026) (lf 46732801187861) (lf 46732801187861)) (lf 101717107974313) (lf 999917328870719638) (lf 901214)) (node (lf 981871590655615122) (lf 8338874188302428700867) (lf 1004422578034032798) (lf 3342661)) (node (lf 810742502202318980) (lf 1044949476249747592) (lf 1117024664621465800) (lf 1187975))) (node (node (node (lf 1679493) (lf 109963242962996) (lf 1679493) (lf 1679493)) (lf 11879702699) (lf 5704933395) (lf 141303419363565)) (node (lf 1237015) (lf 12617998506) (lf 122610245066907) (lf 3227913)) (node (lf 12684894365) (lf 918844288368394372) (lf 876643) (lf 3342685)) (node (lf 8486285992611741450374) (lf 129207314800843) (lf 129207851638955) (lf 14362402902)))) (node (node (node (node (lf 1335443) (lf 1523857) (lf 1335443) (lf 1335443)) (lf 128105521160357) (lf 14832771277) (lf 8389501005)) (node (node (lf 401425) (lf 14631256154) (lf 401425) (lf 401425)) (lf 3557187619) (lf 51132995510293) (lf 679987)) (node (lf 18143619751945) (lf 139100905971869) (lf 14832853197) (lf 3195163)) (node (lf 1335331) (lf 127007486189767) (lf 7248314404) (lf 10200743941))) (node (node (node (lf 319495) (lf 16644186232) (lf 319495) (lf 319495)) (lf 102816082649251) (lf 14027448523) (lf 62129856929895)) (node (node (lf 10403111059) (lf 128657088397396) (lf 10403111059) (lf 10403111059)) (lf 846777897163456660) (lf 52232641470535) (lf 68726725247036)) (node (lf 1269787) (lf 5033746499) (lf 1826911) (lf 3244337)) (node (lf 29140078370853) (lf 43985364631560) (lf 1071984270166769830) (lf 14630469637))) (node (node (node (lf 368657) (lf 12215189544) (lf 368657) (lf 368657)) (lf 7315365933) (lf 14027448521) (lf 1080995317913796814)) (node (node (lf 86321931657363) (lf 131957099724906) (lf 86321931657363) (lf 86321931657363)) (lf 136901614297257) (lf 999917328870719638) (lf 17249018097)) (node (lf 6241361947) (lf 46734412128323) (lf 17248805025) (lf 3342663)) (node (lf 1324114368157466630) (lf 50033081278531) (lf 1117024664621220008) (lf 11275395112))) (node (node (node (lf 918828892453732484) (lf 126455917625396) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452267) (lf 6107586627) (lf 141303419363505)) (node (lf 87421443301523) (lf 12550750362) (lf 999920078253867162) (lf 3260685)) (node (lf 14832607389) (lf 1630279) (lf 6913024067) (lf 3244397)) (node (lf 1384489) (lf 1053962173398212802) (lf 1062978719843958954) (lf 15436144742))))) (node (node (node (node (node (lf 548869) (lf 16912449543) (lf 548869) (lf 548869)) (lf 216195324652584968) (lf 5436448837) (lf 62129722712109)) (node (node (lf 1695889) (lf 13423263816) (lf 1695889) (lf 1695889)) (lf 62125695672361) (lf 14295916691) (lf 141303419314385)) (node (lf 118209782161559) (lf 8389107757) (lf 51133398294605) (lf 3244303)) (node (lf 10671579287) (lf 56630687899719) (lf 15772442819) (lf 3309935))) (node (node (node (lf 73733) (lf 14362001425) (lf 73733) (lf 73733)) (lf 8560118005452542083208) (lf 8707854109071898132676) (lf 132507057873069)) (node (node (lf 1712273) (lf 16912957564) (lf 1712273) (lf 1712273)) (lf 33538661834773) (lf 50583239688212) (lf 141303956185273)) (node (lf 88520954929301) (lf 1135011022027194524) (lf 121510733455517) (lf 3195173)) (node (lf 3422871587) (lf 127008023109831) (lf 56631426072614) (lf 12080685108))) (node (node (node (lf 1630343) (lf 12215058456) (lf 1630343) (lf 1630343)) (lf 1053937981860438178) (lf 14966972619) (lf 7449960551)) (node (node (lf 29138736029715) (lf 128657222615126) (lf 29138736029715) (lf 29138736029715)) (lf 846777897163456660) (lf 51682885550102) (lf 140754468831452)) (node (lf 102814874558611) (lf 14161584323) (lf 14967070935) (lf 3277107)) (node (lf 95119098552483) (lf 128107132035271) (lf 136904835915977) (lf 15704563818))) (node (node (node (lf 630829) (lf 119858042454056) (lf 630829) (lf 630829)) (lf 11879686309) (lf 16174948557) (lf 1974385)) (node (node (lf 99516339658901) (lf 138555109113976) (lf 99516339658901) (lf 99516339658901)) (lf 136901614182553) (lf 423388948615282714) (lf 3219847)) (node (lf 6241361941) (lf 5704851525) (lf 122060556337312) (lf 3178833)) (node (lf 127005338443943) (lf 120410416455883) (lf 486447590205374506) (lf 1523719)))) (node (node (node (node (lf 9518817198302440767492) (lf 11274616849) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26391030824968) (lf 7315497029) (lf 68726792478797)) (node (node (lf 1433759) (lf 15436529766) (lf 1433759) (lf 1433759)) (lf 97318524526761) (lf 14698569923) (lf 9445818464107210014896)) (node (lf 118209782210711) (lf 11658900734476825231388) (lf 68725718605853) (lf 3195157)) (node (lf 1318945) (lf 98530627489893313900199942) (lf 7315677221) (lf 3219847))) (node (node (node (lf 1122437) (lf 15435874321) (lf 1122437) (lf 1122437)) (lf 163830185680930) (lf 7449747535) (lf 139104396091565)) (node (node (lf 3422724115) (lf 126457259802696) (lf 3422724115) (lf 3422724115)) (lf 32988906012692) (lf 120960574963908) (lf 16712007864)) (node (lf 101715631349909) (lf 4094042145) (lf 16980353237) (lf 3309863)) (node (lf 11476983971) (lf 8486466157489772093574) (lf 131407277777063) (lf 1523845))) (node (node (node (lf 79791760533807327459983364) (lf 117657945423896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3020251173) (lf 16040845519) (lf 132507192090855)) (node (node (lf 29139004497941) (lf 128657491050586) (lf 29139004497941) (lf 29139004497941)) (lf 101167352037526) (lf 118211661586583) (lf 139104060407996)) (node (lf 120409073901723) (lf 15235342531) (lf 14967038111) (lf 3178821)) (node (lf 774711505958748292) (lf 936859236700815496) (lf 136905372803241) (lf 16912523388))) (node (node (node (lf 1679505) (lf 138549740404776) (lf 1679505) (lf 1679505)) (lf 15906218149) (lf 5839167571) (lf 62129789599792)) (node (lf 6641530511650192507012) (lf 1116994424628641944) (lf 122610379350171) (lf 3350935)) (node (lf 12684861595) (lf 117111478853827) (lf 140752254009504) (lf 3178845)) (node (lf 127005875298467) (lf 129207314784459) (lf 130307900137643) (lf 14227767303)))) (node (node (node (node (lf 1204359) (lf 1490961) (lf 1204359) (lf 1204359)) (lf 128104447402121) (lf 14832738507) (lf 7584194605)) (node (node (lf 1187857) (lf 13423296584) (lf 1187857) (lf 1187857)) (lf 797232803100295312) (lf 51132995625029) (lf 9445818463007429755056)) (node (lf 7896026205551422750854) (lf 139100906021037) (lf 12839492372788972978204) (lf 3227927)) (node (lf 10805829785) (lf 118210990497987) (lf 7248560164) (lf 1187845))) (node (node (node (lf 1105927) (lf 16107044881) (lf 1105927) (lf 1105927)) (lf 102815948431523) (lf 6375989319) (lf 1135037413930401964)) (node (node (lf 10134659219) (lf 117661971955796) (lf 10134659219) (lf 10134659219)) (lf 103916265447573) (lf 990909030104334484) (lf 8389492828)) (node (lf 828746454143238280) (lf 5033730115) (lf 139103053717709) (lf 3309867)) (node (lf 1351717) (lf 44535120437257) (lf 1071984270166999238) (lf 14228168788))) (node (node (node (lf 7379382255801213173892) (lf 131951596797976) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315267629) (lf 12396576851988690042896) (lf 132507192058031)) (node (node (lf 83417800140907063963435012) (lf 128658296356966) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101717107974297) (lf 122060220809366) (lf 141304224751857)) (node (lf 981886983952629915) (lf 1613893) (lf 14967087313) (lf 3162439)) (node (lf 1368103) (lf 1044949476249731208) (lf 1117024664621465768) (lf 10200743943))) (node (node (node (lf 1417373) (lf 116560312827956) (lf 1417373) (lf 1417373)) (lf 11879702695) (lf 6107619411) (lf 132507192107217)) (node (lf 47830433718291) (lf 12617998490) (lf 122610245001371) (lf 3178765)) (node (lf 14832378013) (lf 954873085387358340) (lf 811075) (lf 3318163)) (node (lf 8486322021408760414342) (lf 129207314768067) (lf 1071986469458690250) (lf 14630469639)))) (node (node (node (node (lf 1597587) (lf 13422362641) (lf 1597587) (lf 1597587)) (lf 101716705222793) (lf 15906513101) (lf 8389500973)) (node (node (lf 663569) (lf 15436562534) (lf 663569) (lf 663569)) (lf 3557187603) (lf 50583239802948) (lf 6577340466)) (node (lf 17593863946260) (lf 851282596235411612) (lf 16980353243) (lf 3244315)) (node (lf 2617548835) (lf 127008023060679) (lf 1892455) (lf 10201636888))) (node (node (node (lf 581639) (lf 16912449553) (lf 581639) (lf 581639)) (lf 129204361715875) (lf 14027448519) (lf 7584211051)) (node (node (lf 14161207443) (lf 131955623329876) (lf 14161207443) (lf 14161207443)) (lf 103366442524836) (lf 47834326425623) (lf 141304224653533)) (node (lf 155033018785810) (lf 5570617411) (lf 6376087639) (lf 3309873)) (node (lf 3020234789) (lf 43985364615176) (lf 1071983720075411622) (lf 14630821978))) (node (node (node (lf 630801) (lf 12483625000) (lf 630801) (lf 630801)) (lf 11879686315) (lf 132505178595529) (lf 1080995317913796782)) (node (node (lf 99516071190675) (lf 136355146301546) (lf 99516071190675) (lf 99516071190675)) (lf 136901614297241) (lf 1794139) (lf 141304157634800)) (node (lf 2214830101) (lf 5167947843) (lf 17248788689) (lf 3162443)) (node (lf 96218610196643) (lf 58829979607107) (lf 1925227) (lf 12080021511))) (node (node (node (lf 647185) (lf 128654940913716) (lf 647185) (lf 647185)) (lf 16040452263) (lf 6107586579) (lf 132507191877809)) (node (lf 100615582834835) (lf 1548349) (lf 999920078253801626) (lf 3293453)) (node (lf 8117414157133615939732) (lf 47833655337027) (lf 6913024035) (lf 3309933)) (node (lf 26940786663461) (lf 1679437) (lf 1071985919098699946) (lf 15704342535))))) (node (node (node (node (node (lf 286739) (lf 16912539772) (lf 286739) (lf 286739)) (lf 26391030841380) (lf 6241787981) (lf 8389501035)) (node (node (lf 1302663) (lf 14228570196) (lf 1302663) (lf 1302663)) (lf 7583703085) (lf 14698602707) (lf 141303419314353)) (node (lf 100615985488019) (lf 8389107741) (lf 68725718605909) (lf 3260687)) (node (lf 14966579355) (lf 56630151012419) (lf 15772442787) (lf 3342703))) (node (node (node (lf 172037) (lf 14362484822) (lf 172037) (lf 172037)) (lf 8560118009301034123400) (lf 1695823) (lf 139104127639757)) (node (node (lf 1204243) (lf 116561655005256) (lf 1204243) (lf 1204243)) (lf 29140480991253) (lf 121510330785989) (lf 17181909224)) (node (lf 101715094462613) (lf 499761) (lf 139103053766861) (lf 3227941)) (node (lf 11208532131) (lf 7896134315035445444742) (lf 60480052314150) (lf 1490949))) (node (node (node (lf 1122313) (lf 12483493912) (lf 1122313) (lf 1122313)) (lf 1053944578930204834) (lf 16040714443) (lf 7449960527)) (node (node (lf 46730922074131) (lf 131955757547606) (lf 46730922074131) (lf 46730922074131)) (lf 101717107859607) (lf 423386199232135190) (lf 140754468831420)) (node (lf 120409073885339) (lf 15235326147) (lf 14967070927) (lf 3309875)) (node (lf 99517145063587) (lf 128107132035269) (lf 136904835915945) (lf 16107044869))) (node (node (node (lf 9887797121271134814212) (lf 126455112319016) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12685025453) (lf 16174948553) (lf 62129856946257)) (node (lf 117108525703317) (lf 833265998702641304) (lf 414381199000682522) (lf 3227907)) (node (lf 6241624093) (lf 5704884293) (lf 140752388325536) (lf 3211601)) (node (lf 127005875314855) (lf 129206509478091) (lf 495454789460115498) (lf 1523847)))) (node (node (node (node (lf 1204357) (lf 11275477032) (lf 1204357) (lf 1204357)) (lf 128104447402149) (lf 7315628109) (lf 68726792478765)) (node (node (lf 1695903) (lf 15704965226) (lf 1695903) (lf 1695903)) (lf 132503030849709) (lf 14698569875) (lf 8892402629997261095088)) (node (lf 6715326495144419672198) (lf 103916399665325) (lf 68725718556749) (lf 3227925)) (node (lf 2214830105) (lf 98531217785703672605851654) (lf 6644342821) (lf 1105925))) (node (node (node (lf 1220741) (lf 15436226662) (lf 1220741) (lf 1220741)) (lf 96218878664867) (lf 5302214727) (lf 1135039063399416012)) (node (node (lf 1812127763) (lf 128656283091016) (lf 1812127763) (lf 1812127763)) (lf 29140413874196) (lf 990909030104334484) (lf 140754200363192)) (node (lf 101715094446217) (lf 4026925088) (lf 14832803997) (lf 3326247)) (node (lf 15235080355) (lf 8486466157489704943750) (lf 128108608413863) (lf 13422362629))) (node (node (node (lf 79791760605864921497911300) (lf 119856968712216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094009387) (lf 8781650092566125297862) (lf 132507192090831)) (node (node (lf 46731190542357) (lf 131956025983066) (lf 46731190542357) (lf 46731190542357)) (lf 101167352037526) (lf 122609976533143) (lf 1153060608667254972)) (node (lf 120409073868947) (lf 14161633475) (lf 122610245099727) (lf 3195205)) (node (lf 810740302977712260) (lf 8560226109437932765320) (lf 132506789159081) (lf 1187847))) (node (node (node (lf 1286277) (lf 12215287860) (lf 1286277) (lf 1286277)) (lf 15906349229) (lf 6107603027) (lf 62129655382064)) (node (lf 7822122132367603810436) (lf 1116994424494424216) (lf 121510733439131) (lf 3178761)) (node (lf 14832345243) (lf 117111747289283) (lf 1859683) (lf 3195229)) (node (lf 127005875364007) (lf 120410416439491) (lf 131407411962059) (lf 14228185172)))) (node (node (node (node (lf 1335431) (lf 1491089) (lf 1335431) (lf 1335431)) (lf 128104984289445) (lf 15906480331) (lf 68727060930637)) (node (node (lf 139273) (lf 14228602964) (lf 139273) (lf 139273)) (lf 1080961229026328720) (lf 51132995624981) (lf 811091)) (node (lf 1253401) (lf 139100906021021) (lf 12839492372788570325020) (lf 3277079)) (node (lf 10805813401) (lf 127007083520195) (lf 6577225764) (lf 1089553))) (node (node (node (lf 73735) (lf 16107315312) (lf 73735) (lf 73735)) (lf 129204227498147) (lf 7449731143) (lf 1135039063399170220)) (node (node (lf 10403094675) (lf 119860995244116) (lf 10403094675) (lf 10403094675)) (lf 101716973625493) (lf 120960574849172) (lf 8389492796)) (node (lf 828750302635278472) (lf 5570601027) (lf 139103053717661) (lf 3326251)) (node (lf 2751766563) (lf 43985364631620) (lf 1071984270166999206) (lf 14362001413))) (node (node (node (lf 7379454313395251101828) (lf 138548666662936) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4094009381) (lf 12396716465226540220432) (lf 131407411994831)) (node (node (lf 83418980732527781374738436) (lf 131956831289446) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 136901614297269) (lf 118211594469526) (lf 17249050873)) (node (lf 1286173) (lf 46734143692867) (lf 17248805085) (lf 3211591)) (node (lf 56627600613411) (lf 1663051) (lf 1080992019110232232) (lf 10201653272))) (node (node (node (lf 1679517) (lf 117659824472116) (lf 1679517) (lf 1679517)) (lf 16040468655) (lf 5839151171) (lf 141303419363561)) (node (lf 1252013892092182534) (lf 103366643761306) (lf 120410684874907) (lf 3195149)) (node (lf 12684861589) (lf 954875284410613892) (lf 811043) (lf 3342687)) (node (lf 8486322024707362447494) (lf 981897982156300482) (lf 1071986469458690218) (lf 14630838362)))) (node (node (node (node (lf 1597603) (lf 13422960712) (lf 1597603) (lf 1597603)) (lf 128105521225897) (lf 14832738501) (lf 110016824881924623630434348)) (node (node (lf 1187977) (lf 15704997994) (lf 1187977) (lf 1187977)) (lf 1378130076700524562) (lf 50583239802900) (lf 1859795)) (node (lf 13745371906056) (lf 1135011022429913260) (lf 14832853149) (lf 3277083)) (node (lf 2885984291) (lf 118211393151171) (lf 61029808136231) (lf 11274616837))) (node (node (node (lf 1122439) (lf 16912621692) (lf 1122439) (lf 1122439)) (lf 129205167055019) (lf 14966989007) (lf 7584211047)) (node (node (lf 14161240211) (lf 138552693194836) (lf 14161240211) (lf 14161240211)) (lf 103366442524820) (lf 51682885648454) (lf 141304224653501)) (node (lf 87421711769747) (lf 3615931174303144902723) (lf 6376087631) (lf 3162419)) (node (lf 3557105701) (lf 114912455614661) (lf 136905372803303) (lf 15435874309))) (node (node (node (lf 368645) (lf 109962437656616) (lf 368645) (lf 368645)) (lf 11611234469) (lf 16174948559) (lf 1080995317913600174)) (node (node (lf 117108257235091) (lf 138554169589866) (lf 117108257235091) (lf 117108257235091)) (lf 101716973658265) (lf 52233044189259) (lf 3162371)) (node (lf 4093911069) (lf 5704818755) (lf 17248788641) (lf 3195211)) (node (lf 100616656707747) (lf 12175256455500821782594) (lf 61030211084363) (lf 12080701492))) (node (node (node (lf 148439304372230) (lf 131953475846196) (lf 148439304372230) (lf 148439304372230)) (lf 1071953480082866342) (lf 14430150867) (lf 141303419347177)) (node (lf 118207768879251) (lf 4094074925) (lf 990912328639266970) (lf 3326221)) (node (lf 10805829787) (lf 56629748359235) (lf 15772475619) (lf 3342701)) (node (lf 22542605918217) (lf 5167996997) (lf 1941613) (lf 15704580202))))) (node (node (node (node (node (lf 548883) (lf 10200743953) (lf 548883) (lf 548883)) (lf 22542538801160) (lf 7315529805) (lf 7315742797)) (node (node (lf 1433735) (lf 14362787926) (lf 1433735) (lf 1433735)) (lf 7583703081) (lf 14430134467) (lf 132506789224625)) (node (lf 118208171532435) (lf 68723570810925) (lf 51133398294557) (lf 3293455)) (node (lf 14966579351) (lf 56630687883331) (lf 1053968771877191842) (lf 3252619))) (node (node (node (lf 303109) (lf 14630469649) (lf 303109) (lf 303109)) (lf 8560118009301034107016) (lf 5436465223) (lf 139104127639725)) (node (node (lf 1543675923) (lf 117661166649416) (lf 1543675923) (lf 1543675923)) (lf 33538661720085) (lf 117112149942421) (lf 140754200363192)) (node (lf 101715631349911) (lf 499745) (lf 139103053766813) (lf 3211559)) (node (lf 11476967587) (lf 8486430125394151096454) (lf 128108608643271) (lf 1491077))) (node (node (node (lf 40134926082057) (lf 109961363914776) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 14966972615) (lf 7449927759)) (node (node (lf 46731190509587) (lf 138552827412566) (lf 46731190509587) (lf 46731190509587)) (lf 12349530278) (lf 122609976631495) (lf 140754468700348)) (node (lf 102815008776339) (lf 13624729795) (lf 14967070879) (lf 3309885)) (node (lf 99517413499043) (lf 128106595131529) (lf 128108608430249) (lf 16107217008))) (node (node (node (lf 1286289) (lf 128654135607336) (lf 1286289) (lf 1286289)) (lf 15906250925) (lf 8855378520966094717072) (lf 62129789829200)) (node (lf 117110136316053) (lf 1116994424628740264) (lf 423388398255423514) (lf 3252619)) (node (lf 10805813403) (lf 97926090784102505085681668) (lf 1153043565163184288) (lf 3244369)) (node (lf 100617059360931) (lf 120410282221763) (lf 131407546245323) (lf 13422362631)))) (node (node (node (node (lf 1335429) (lf 12080021521) (lf 1335429) (lf 1335429)) (lf 101716705222823) (lf 14027432139) (lf 8389533805)) (node (node (lf 1695919) (lf 16107618416) (lf 1695919) (lf 1695919)) (lf 132503030849705) (lf 8043744303020015894674) (lf 9445818464107209818288)) (node (lf 7895918115861830975622) (lf 103916399665309) (lf 68725718556701) (lf 3277077)) (node (lf 1297054836503805968) (lf 98531217821735768226848774) (lf 7315431461) (lf 1089543))) (node (node (node (lf 1351813) (lf 15704342545) (lf 1351813) (lf 1351813)) (lf 102816082665643) (lf 6375989323) (lf 1135039063399415980)) (node (node (lf 3422740499) (lf 131954818023496) (lf 3422740499) (lf 3422740499)) (lf 32988905898004) (lf 120960574963860) (lf 2072701)) (node (lf 720660063086346376) (lf 1597507) (lf 16980353229) (lf 3162411)) (node (lf 15235113123) (lf 1646665) (lf 131407143526599) (lf 13422862408))) (node (node (node (lf 110512261243017) (lf 126454038577176) (lf 110512261243017) (lf 110512261243017)) (lf 3288703013) (lf 1712209) (lf 132507192090799)) (node (node (lf 46732801155093) (lf 136354072559706) (lf 46732801155093) (lf 46732801155093)) (lf 12282282134) (lf 122060220809414) (lf 909407)) (node (lf 837756402579759250) (lf 15235375299) (lf 122610245099679) (lf 3227973)) (node (lf 810742502000967812) (lf 1044945627757707400) (lf 136904835670185) (lf 1105937))) (node (node (node (lf 1417349) (lf 12483723316) (lf 1417349) (lf 1417349)) (lf 8707709976289488486564) (lf 5704933443) (lf 132507192107241)) (node (lf 7822230220957683957892) (lf 103916399583387) (lf 122610245066955) (lf 3211529)) (node (lf 10805813397) (lf 117111747322053) (lf 843875) (lf 3277149)) (node (lf 6715398561535624495238) (lf 129206509461699) (lf 131407411765419) (lf 14362001415)))) (node (node (node (node (lf 1597575) (lf 1523729) (lf 1597575) (lf 1597575)) (lf 101716168319113) (lf 14027432133) (lf 68727060930605)) (node (node (lf 270353) (lf 14362820694) (lf 270353) (lf 270353)) (lf 1080961228892078224) (lf 46734814781461) (lf 811059)) (node (lf 13745439023113) (lf 139100905971885) (lf 14832853205) (lf 3162395)) (node (lf 725166411895472272) (lf 118211393167559) (lf 59380205125668) (lf 1187973))) (node (node (node (lf 188423) (lf 16643981329) (lf 188423) (lf 188423)) (lf 129205167038635) (lf 7449862223) (lf 1957999)) (node (node (lf 14161191059) (lf 126458065109076) (lf 14161191059) (lf 14161191059)) (lf 103915996881045) (lf 1761367) (lf 8389361724)) (node (lf 828750302635262088) (lf 6644342851) (lf 9298154428528259072156) (lf 3178801)) (node (lf 3557072931) (lf 40136872591368) (lf 1044962122311188646) (lf 14362386518))) (node (node (node (lf 237585) (lf 98967321215016) (lf 237585) (lf 237585)) (lf 7315234853) (lf 14027448525) (lf 131407411994799)) (node (node (lf 83418980840616371454885892) (lf 138553901154406) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 101717107875993) (lf 122060220711062) (lf 17249050865)) (node (lf 1946378261) (lf 4899512387) (lf 17248805073) (lf 3227975)) (node (lf 1324080283297005574) (lf 58829979623499) (lf 1117020816129196200) (lf 11274616839))) (node (node (node (lf 1679533) (lf 119858847760436) (lf 1679533) (lf 1679533)) (lf 11745452199) (lf 5839151123) (lf 132507192074449)) (node (lf 1252047976952643590) (lf 103366643761306) (lf 999920078253867210) (lf 3244301)) (node (lf 14832345237) (lf 954875284611965060) (lf 7181492323) (lf 3178861)) (node (lf 8486322024707295297670) (lf 1053955576194228418) (lf 1071986469458493610) (lf 15435874311)))) (node (node (node (node (lf 873787397950718084) (lf 14227767313) (lf 873787397950718084) (lf 873787397950718084)) (lf 6789194545579406164104) (lf 15906480325) (lf 139104396091627)) (node (node (lf 1319057) (lf 16107651184) (lf 1319057) (lf 1319057)) (lf 1482805) (lf 46734747664404) (lf 1851602)) (node (lf 17593863946248) (lf 1135011022429913244) (lf 121510733455565) (lf 3178785)) (node (lf 3422855203) (lf 127007486173379) (lf 60480052543558) (lf 11275378728))) (node (node (node (lf 1237127) (lf 92369177608216) (lf 1237127) (lf 1237127)) (lf 129205167022243) (lf 16040730831) (lf 62129856897103)) (node (node (lf 945840594210685075) (lf 119861129461846) (lf 945840594210685075) (lf 945840594210685075)) (lf 101167217803412) (lf 51682885648406) (lf 141304224522429)) (node (lf 102815008792731) (lf 13356277955) (lf 6376054863) (lf 3195187)) (node (lf 3557138469) (lf 128106595147973) (lf 132506789404873) (lf 15436128358))) (node (node (node (lf 368669) (lf 116559507521576) (lf 368669) (lf 368669)) (lf 12684992683) (lf 14027432137) (lf 1080995317645164718)) (node (node (lf 117108525670547) (lf 136355548954736) (lf 117108525670547) (lf 117108525670547)) (lf 136901614280873) (lf 51133398278219) (lf 3187075)) (node (lf 6241394717) (lf 46734412161093) (lf 17248690337) (lf 3244363)) (node (lf 127004935774371) (lf 12175328513094859710530) (lf 495455339820105802) (lf 1490951))) (node (node (node (lf 1302673) (lf 138550545711156) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 14698586323) (lf 132507057856721)) (node (lf 100615985504407) (lf 4094074909) (lf 999919527894007962) (lf 3162383)) (node (lf 10805829783) (lf 47834058006599) (lf 15504007363) (lf 3162479)) (node (lf 26940786663433) (lf 6241755211) (lf 7584194667) (lf 16107044871))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xafa472c0e70961 0x40c26a48e7838a 0x23ae0ef85b691d3 0x23b61a283410be5) (w 0x1c02477c70100f9 0x2c03e86e10f16 0x23ce1cd84ce91e3 0x183c47ac3010d69)) (q (w 0x189c312807891ef 0x1b743c486f291f3 0x23f600588fb80ca 0x161400f48ff81a2) (w 0xfcc2fc49018b06 0x1b7400549038b06 0x241636f80c90dbb 0x1bd603286e30de9))) (q (q (w 0x105403c47018e02 0x241e2fa85fb04da 0x23ea484c31511f1 0x1a7a47dc00b037e) (w 0x53427c490b8afa 0x243e20a86c2921b 0x1e2488c1d30361 0x1792489c41504c2)) (q (w 0x8fc00f49158ae2 0x160400f491787e6 0x246e30288f49233 0x24762b886050bbd) (w 0x247e2b885ff0bc1 0x1d2a490c23f0bf5 0x134a491c75b0f12 0x15cc005492588fa)))) (q (q (q (w 0x243a493c6e30dc2 0x15bc2c9490f8826 0x24ae1b185949253 0x24b61db84270775) (w 0x16f4497c6d90d49 0x24ce16a82ca9263 0x24b601480231259 0x127a49ac47d09a9)) (q (w 0x1e1c3ab493788da 0x24e61cd85b68eaf 0xe2425e84370b3d 0x24f61cd89349277) (w 0x24fe01380250559 0x1b8e37187190275 0x74c07882cf0f49 0x250e3c387289283))) (q (q (w 0x167a4a2c56f0b29 0xb7c35549478702 0x252e16882ca9293 0x253623f851709f1) (w 0x24da4a7c54f09b1 0xb2249bc029004a 0xdb4255495185a2 0x25464a8879c92a7)) (q (w 0x127a4aac2d50591 0x1174347495788d6 0xa4012895692b3 0x80c4a887a092b7) (w 0x9c0128023055e 0x254616c82c88407 0x80a4aec31105e5 0x25040788329064e))))) (q (q (q (q (w 0x190436842038f4a 0x12f421a86d09283 0x2586307892892bf 0x252238cc78b0e31) (w 0x1e2438b49638b9e 0x25961b784aa8e2f 0x1a924b3c39b09ad 0x18ac03c49698b92)) (q (w 0x25b62a184d292d7 0x1b424b7c5390da1 0xb5435449718856 0x25d61bc859e92e7) (w 0x4824bbc5bd0d49 0x252a4bcc0250046 0xe6c2d9497b83ca 0x80e101897892fb))) (q (q (w 0x82a4bcc4490d21 0x1e743e2897f850e 0x1aa435282d90b92 0x16d24c0c0270046) (w 0x18f42d0498383ca 0x15bc2d149858ade 0x26262b7859e930f 0x18a44b5498b8c7a)) (q (w 0xa4013894492d7 0x263e32386d0931b 0x1aaa4c8c14d05f1 0x183c359499385aa) (w 0x265e19f83a6932b 0x127a4ccc2fb05e5 0x26343de499b8d32 0x25b6242896c933b)))) (q (q (q (w 0x1c224cfc301055d 0x1dd4384c07d0dd6 0x25c621489708eeb 0x15dc4d0c3830b3d) (w 0x269622b84229347 0x1aa22d2c1d30b49 0x256c3da49a785c2 0x26ae2be85b29353)) (q (w 0x1f024d6c2e10d4d 0x7ac16549af8c0a 0x26ce31b86d09363 0x135a4dac6510b65) (w 0xb2a4dbc549072e 0x256c3d849b983ba 0x1a4c13a86889377 0x26fe1478690937b))) (q (q (w 0x24aa4e0c5bf0b69 0xe642d949c38d2a 0x271e0238120938b 0x272604f80a30ad1) (w 0xdd24e5c6530d21 0x194c0f749cd883a 0x741d085b30b6e 0x26d61d189b4939f)) (q (w 0x274632981e90b69 0x1b1c362853512d5 0x275623f84f893a7 0xc7618f80730639) (w 0xc7e1a0841106e9 0x1e0a3adc7890eb5 0x1f432487070ee6 0x27661b1859093af)))))) (q (q (q (q (q (w 0x1aca4edc3010d6d 0xe0c25e49dd8c0a 0x1b7636f86dc93bf 0x127236fc60513b1) (w 0x278e23589e1819e 0xb3a379c6f300c9 0x33c4ab49e583ca 0x279e0e985a092af)) (q (w 0xf724f4c6430b41 0x27ae2f285e10802 0x1c0c373872903ad 0x24c47746e780fa) (w 0x1bac3b047298f9a 0x1f2375c73507ba 0x1e2c37047018e02 0x634065811a8dc3))) (q (q (w 0x27b62ff85908e6b 0xd3c34f49ef8ae2 0x31406688fc93e3 0x27ce3e687930126) (w 0x27ca4fac6050d69 0xd942c849f388de 0x23f24fbc5710c0e 0x1b2a4fcc46f08e2)) (q (w 0x1b5c36649fb8bfa 0x27f616988148d9b 0x17f44ffc6d70d85 0x280e29c84f69403) (w 0xeda502c4750db9 0x1642503c35706f6 0x190c2cf4a0986c2 0x28362c3869e9417)))) (q (q (q (w 0x13fa507c5710b25 0x146c3634a1187ee 0x28560f585b69427 0x1a6a50bc1eb0b75) (w 0x11ac24e4a1988d6 0x287616f86a69437 0x53a50fc2d90595 0x18ec3684a21891a)) (q (w 0x28960d4869e9447 0x126a513c46b0935 0xa1c3344a2986c6 0x1f4405d810e9457) (w 0x2f40a84a2d80fe 0x2762517c07f00ce 0x2072518c5710bfe 0x11ac25f4a3386c6))) (q (q (w 0x28de0de82ac946b 0xaba51cc1bd1289 0xbec35b4a3b837a 0xd4c1e58a32947b) (w 0x27425e849b06f2 0x11ac29c85010146 0x2462519c821104a 0x24663e887970afe)) (q (w 0x161a51fc46b13bd 0x14da520c0190036 0x28cc03580670a86 0x29162be85f29487) (w 0x18f431d882d1062 0xbcc360868f106a 0x4e41ea86371032 0x28427184e10da2))))) (q (q (q (q (w 0x290c29c85010146 0x20a4410846d0aaa 0x1662360ca330a86 0x18f43684a3386c6) (w 0x291e06782ac9487 0x29261cd85c307a1 0x2062525c5fd0b21 0x6f42ca4a4d85e6)) (q (w 0x29460de8928949f 0x12c2529ca410d3d 0x39c1754a5586a6 0x40c49a42e785ce) (w 0x24862c28920926b 0x2652360c52b0d81 0x295e360883d0a02 0x18dc2fe85550d1d))) (q (q (w 0x28c05086d10d66 0x1b0441e85390a02 0x4da360ca57106a 0x183c35c4a5781ce) (w 0x296630785908d73 0x284252dc3cb1039 0x1aca508c01b029a 0x11f44794a5d8c02)) (q (w 0x29860ab813a94bf 0x1f2531c3830981 0x7424747038e06 0x17fc5074a658032) (w 0x29a61c1898894cf 0x133a535c46d1451 0xecc1054a6d88fa 0x138c09c8a4c94df)))) (q (q (q (w 0x28bc05c84d294e3 0x19c40c82f302a2 0x11cc5384a2f80fe 0xbec5174a718a76) (w 0x1b0441e85010d6e 0x29d60ef85b494e7 0x29de36c89951069 0x209435b82fb14e1)) (q (w 0x20a441e850114e6 0x1a34325883094e7 0x28c05085fd0c0a 0x29ee097880894f3) (w 0x29ca53ec56f0d35 0x28bc4124a738a56 0x14dc2b486bf14e2 0x1ac280882914e6))) (q (q (w 0x1b04051809f00ce 0xed2538c51b145f 0x24041214a7386c6 0x15f44184a7f835e) (w 0x2a0631e863b105a 0x199a541c5f105f1 0x145c5174a858c1e 0x20b431b8988950f)) (q (w 0x17cc48b85f49513 0x167c32188311202 0x15bc3cb87d11512 0x128a480c379105a) (w 0xd8c30c849b13e6 0xe6c00f881d0332 0x202440c89010742 0x134c26781090206))))))) (q (q (q (q (q (q (w 0x1e5c3e885171042 0x17f451784850d82 0x140435986b704b2 0x1e5c3e88a7e9203) (w 0x205248bc08100d2 0x2094538883d1202 0x27ce28086b29203 0x27c2b4850114ed)) (q (w 0x29de41e86c10146 0x296a53fc56f14b1 0x28c04e83790706 0x2a26143866c94b7) (w 0x1c5253bca7114ed 0x1f407a87050f02 0x1dfe3c4877e9517 0x183c41a85bf14f1))) (q (q (w 0x126c1b1881d0d66 0x140428b882108d6 0x29c441e8901145e 0x12ca546c82d14f3) (w 0x25aa547c02d0062 0xfda548c02d02ea 0x1e2437f4a938682 0x15bc2b888d28dff)) (q (w 0x13ec1a683f6952b 0x11f42574a9789f2 0xb401884b09533 0x2a762e58a1c9537) (w 0x3b254fc56f13b1 0x2a8615f82bb02ea 0x2a8e03a80770635 0x1e2552c4270979)))) (q (q (q (w 0x1e2553c52f0a62 0x1a32554c5350a66 0x2aae1d2843b0892 0x130a50ac5811429) (w 0x243c03c4aad8706 0x2abe27b826d02d6 0x11fc29086c713aa 0x1d403986309563)) (q (w 0x2ad60f582ce9567 0xd9a55bc1e5058d 0x2ae62c985990ae6 0x294a3a9c7890ea5) (w 0x1dc31740bd817a 0x5ac483462d8c5a 0xb32317c2f905e2 0x15bc2d04abb81e2))) (q (q (w 0x2afe23988b4957b 0x19a2560c60f1175 0x121434f4ac38c1e 0x2b1e11f82f0958b) (w 0x1ab2564c6430da1 0x117c2b14acb8b9e 0x2b3e13b82f8959b 0xf4a568c25d05e1)) (q (w 0x6ac1784ad3809e 0x2b5e0d381ce95ab 0x2b6605a816901dd 0x1d3256dc5ff1171) (w 0x8f4178474d8f16 0x1d3e3c3874e95bb 0x1642370c6e10015 0x11cc25e4adf8d2a))))) (q (q (q (q (w 0x1bea571c53b15c3 0x16ea37dc0650ee6 0xc2435b4ae58afa 0x2ba6130824295cf) (w 0x1ada37fc6ff00f9 0x8dc1784aeb82c6 0x1884311807895db 0x2bc623988b295df)) (q (w 0x9f2579c18505e5 0x13c09b4af5845e 0x2be61cd83c895ef 0xf4257dc485099d) (w 0x19542f94afd809e 0xc8a57fc3f10afa 0x96c14a4b0180ee 0xc7e018831e9607))) (q (q (w 0x2b62549c4111525 0xbc0e64ad9805a 0x72e01781ca839b 0xdda0e7c02f039d) (w 0xc41b843778062 0xdd6018837486e3 0x7da0f8c04103e1 0x1040f941f78082)) (q (w 0x74601781d083e7 0x44a14ac0a10529 0x1040f74113807e 0x7d602081f483df) (w 0x43a088c03f0221 0xfc086410f807e 0x926124822a821b 0x142029c03d00a5)))) (q (q (q (w 0x27c0cb4051807a 0xa5e0508296832f 0x3ba149c0a10525 0xb407640ef805a) (w 0x3ae01680ea81db 0x152233c0a308cd 0xc41b94055807a 0xe9e02183a686e7)) (q (w 0xea21d5c0430755 0x10c1d243a98086 0xeb602183ac874b 0x265a4e6c0311399) (w 0x28458149978086 0x2b5e12e8ad69607 0x132069c02501a5 0x26c22a404d8046))) (q (q (w 0x126011804888ab 0x114a025c0230095 0xa41b344538136 0xe3601d838c86cf) (w 0xe421c7c03b071d 0xec1c543918076 0x76601c81d88717 0x3d20ebc03903ad)) (q (w 0xdc07b40f5806e 0x70601381c081ef 0x35206bc02501ad 0x25c0c740d5804a) (w 0xa2604c8288831f 0x2b2a4e8c58113a1 0x18e44d14acb85c6 0x28462468a10960b)))))) (q (q (q (q (q (w 0x273a555c0431555 0x1b9400549cf802e 0x2e374800a8dcb 0x192374c6f900c9) (w 0x1bf403246f78dee 0x1be6382807c80cb 0xa7203ec70700f9 0x1d0414e46fd8e8a)) (q (w 0x1c1e39e829c8e0b 0xa7239ec73f0539 0x1e24397429d8e86 0x1c1e3c487068e5f) (w 0x1c8a385c78b0e15 0x1e2c39847238f16 0x1cfe3c5875c8e63 0x1cf23a0c78b0ed9))) (q (q (w 0x1e1c378473d8f16 0x1c363c3870c8de3 0x1c92389c7870e25 0x1e1c37247258f0e) (w 0x1c163c387048dcb 0x1ba2005c7810015 0x1e0437c46e98f02 0x1f63b9807c8df3)) (q (w 0x192396c7490e59 0xfc00f40658e92 0x226044801e807f 0x7a3a1c78d003d) (w 0xf400f40338066 0x106020801e807b 0x7a021c043003d 0x21c00f4085810a)))) (q (q (q (w 0x1d163e7801e810f 0x7a3a4c7d1003d 0x1f9400f475d8fea 0x1dce3ec801e8edb) (w 0x7a3c0c7f9003d 0x1f7400f47878faa 0x1e2e3f4801e8f13 0x7a3c6c7fd003d)) (q (w 0x1f8400f47cf900a 0x1f563f6801e8fa3 0x7a3ecc7f1003d 0x4c048401f9002) (w 0x5600a80908027 0x24200bc0170121 0xd402640918f22 0x12601a8048809b))) (q (q (w 0x132025c0350095 0x254024404d812a 0x12e04a804a8093 0x142029c02b00a5) (w 0xac02a40518056 0x1e461388b0280ab 0x1d0a3eec02f15ad 0x1e3c01947438042)) (q (w 0xf6015803c8067 0x1d223a2c7950e89 0x1e5c04847498f2e 0x1d763dd875c8123) (w 0x1dca3b6c7ab0ed9 0x1efc3c047738f3e 0x1e1e3cd87868f03 0x1e2a3c4c7a30f11))))) (q (q (q (q (w 0x1f0c3c6478b8f5e 0x1e5e3e587ce8f1b 0x1f523ddc7a70fa1 0x1edc3ec47cb8f66) (w 0x7e3e3801e8f9f 0x24a23e8c57f139d 0x9842fd47d58376 0xfcc1a847d98be6)) (q (w 0x1f962e186aa8fc3 0xfac27483710955 0x72a3f4c47f07e6 0x1fb615f82bd04d2) (w 0xb6c43647f181c2 0x1f6431a47f59082 0x1042dd47f98be6 0x643f847fd8086))) (q (q (w 0x200608482c88fe3 0x12aa402c4830d3d 0x7a4e7c4b102ee 0x15256bc5830b0a) (w 0x15fc2d94055813a 0x2c1e1b783ca9607 0x1a7a584c187021d 0x17ca585c4810b06)) (q (w 0x1a7a586c6750cfa 0xb415f4b0f8b0a 0x181446c4b11805e 0x15c42c84b138c1e) (w 0x164258bc78d162b 0x53a58cca950c0a 0x18e42ef4b1b830a 0x27a62bb89e8963b)))) (q (q (q (w 0x2c7e021803f09a9 0x2c86223844306a1 0x17ca591c5bf0b65 0x2bbc2fa4b2595de) (w 0x7a42dd4b27847e 0x9e413d81b09653 0x2cb6023820a9657 0x2232597c18502a1)) (q (w 0x8fc3174b318c0a 0x2cd611885f69667 0x23ba59bc473097d 0x15bc4604b398e32) (w 0x1d7e372875e9677 0x126a59ec56f116d 0x18243ea4b3f86ca 0x2ce659c813a9683))) (q (q (w 0x5c00980150eb9 0xb6c35448299052 0x2d162e186a49687 0xb225a3c70d0ded) (w 0x11241d24b4981e2 0x2d362bb869a9697 0x7625a7c2870cd5 0x2d4610582090336)) (q (w 0xb225a9c1b90551 0x7544784b558206 0x2d6608184d296af 0x18e45154b5b88fa) (w 0x20ac3fb870096bb 0x1874032877c96bf 0x2d8e23d86e496c3 0x2d9623784710db9)))))))) (q (q (q (q (q (q (q (w 0x125e34a84970b29 0x192c2d94b67855a 0x2dae2818b3e96d3 0x12ba5b6c57307bd) (w 0x2c6a5b7c47f0a42 0x1e448784fd016a 0x2a3c5588b6f02ea 0x1b1c361826d08fe)) (q (w 0x110c5494ab18a42 0x2dce47c86c496e3 0x1b1c3618aaf09f1 0x2dd60de8598955f) (w 0x2dde2b886070bc1 0x1025bcc0470775 0xaaa5bdc0170026 0x8d42fa4b7d81a2))) (q (q (w 0x15c44614b7f8b0a 0x2e0e234869a9703 0xd6623783590935 0x2e1623880c90939) (w 0x128c5b283650de5 0xcdc34d4b87893a 0xd8c4e1849a866f 0x25404c820a9387)) (q (w 0x7ac1d18b7a9713 0x2e361cd84d49717 0x12c1034b8f8206 0x1bdc36e86f103aa) (w 0x2e4606880c90de6 0x1b825c9c1ab0481 0x249a5cac46f08e2 0xd6437049278aea)))) (q (q (q (w 0x2e5e06680c50de6 0x25f25ccc56f1255 0xd8c1db4b9b8b7e 0x2e7e0668120973b) (w 0x2e8643d863b10f9 0x2e8e43e863d10f1 0x1c025d2c57110f5 0x14fc4c74ba786ca)) (q (w 0x2eae21a84bc9753 0x2d624afc53f12bd 0x186c37a4bad890a 0x11dc05684be975f) (w 0x8c101811c815b 0x11dc25f4bb1804a 0x2d1c06a4bb3814e 0x2ed600a8772968f))) (q (q (w 0x2ede28886e90edd 0x2ee645b863d1175 0x4c00b80150f11 0x186c35a4bbb9022) (w 0x2efe30d87d4977b 0x2f064b884350771 0x206a5e1c0c1146d 0x103447e4bc58772)) (q (w 0x3aa5e3c5750ae6 0xb1a5e4c169016a 0x6f41034bcb83ce 0x16ea5e6c0350072) (w 0x11c5e04bcf83da 0x2f460c284fc9783 0x139a5e9c047076d 0x1a7a5eac4e307fe))))) (q (q (q (q (w 0x2f4427b4bd7891a 0xcfc1df837097a3 0x2f6e23584bc97b3 0x2f7614186170cd1) (w 0x12aa5efc4750979 0x3042594be188fa 0x2f961bd8bde97c7 0xed25f3c46d0935)) (q (w 0x2f242594be98706 0x1bd40dd8ab897d7 0x10441b84ab98e9a 0x2fbe2558bed8682) (w 0x2fc62bd81d50b41 0x1aaa5f9c6170d69 0x1a5425e4bf58b7a 0x18445ba4bf78b3e))) (q (q (w 0x24143794bf986ca 0x2fee227856a920b 0x114c5fec0650ed1 0xec01b84c097ff) (w 0x300e29586c69803 0x15aa602c52b1531 0x1b0604f80a30d82 0xc43d9852b0969)) (q (w 0x1b044e44c07805a 0x27260b7856a8d83 0x19aa604c1bd1711 0x29ca605c09b0132) (w 0x219a606c9710866 0x15245bd4c0f93de 0x1d8c2294c118a96 0x288c31e88d29827)))) (q (q (q (w 0x6f45334c158da2 0xd1c22083a4982f 0x15063ba85409833 0x1dd623f8517095d) (w 0x2f6260dc33f06e1 0x307654c84b10a52 0xc6a60fc0471739 0x11ac42f4c2184da)) (q (w 0x1a941e284669847 0x15ac2b2843d082e 0x309636a852b096a 0x472613c60f0cd9) (w 0x33c1554c29819e 0x14ac28b88d09857 0x30be36b86c6985b 0x3aa618ca5f118d))) (q (q (w 0x11b42714c338166 0x30de29e86d0986b 0x26c04a83bb1035 0x30ee1a984aa9873) (w 0x30f626a8447132d 0x30fe01680310969 0x263a620c64b0b69 0x5c01f4c438a7a)) (q (w 0xdbc5f04c45802a 0x30c14d82aa988f 0x312e21988ee9893 0x31362bf85810f19) (w 0x1642627c1830219 0x15bc30786670762 0x14045f043b18c7a 0x314e37a8c4a98a3)))))) (q (q (q (q (q (w 0x1644219840308a5 0x302c33386ff0ec6 0xec401d856f0c1e 0xec631e86d10866) (w 0xb1a629c03b18a5 0xec42cf4c5585aa 0x1a6a1d8c56f0c7a 0x2ef262bc5750532)) (q (w 0x15f45b44bbd860e 0x23ee0db88fa96d3 0x309262cc3fd06cd 0x65a612c17102ea) (w 0x316e2b0856b0302 0x9b461280790836 0x309629586c30d8e 0x2f2427c87e909f9))) (q (q (w 0x1fa623f87750a2e 0x164c62ec6970551 0xc0c2028bfe98bf 0x318635a86b3060a) (w 0x318e182818d0659 0x2ae62298ab90ec9 0x1a74632cc3b0b21 0x6841154c678ada)) (q (w 0x31ae0be856298d3 0xbe2636c151165e 0xbda637c2f304be 0x11942b54c7184c2) (w 0x31d619f83ac98e7 0x13f263bc46507a1 0x107c03c4c79828a 0x1b1c3618313062a)))) (q (q (q (w 0x1b0a63dcab10a42 0xc545548079083e 0xc9c08d4c7d8626 0xc5c18c807898ff) (w 0xe1c1c488f09903 0x1d403986329907 0x321e07382bc990b 0x6fc5074c8985c2)) (q (w 0x323622184fc9917 0x323e1b2835d11f9 0x2d5c2d14c9181a2 0x32562e183a49927) (w 0x127a64bc5b50b76 0x18f43344c998d2a 0x327614382049937 0xa5264fc2e30d51))) (q (q (w 0xbc111822704e6 0x1b72650c06f0056 0xa4a651c5730aea 0x1eda652c5b504e6) (w 0x6f42c94ca7946a 0x32ae1cd87be9953 0x126a507c1bd141d 0x2e6a656c69b0b12)) (q (w 0x12641564caf8c96 0x32ce2c6849e9963 0x1e2a656ccad0d65 0x8f42fa4cb5879a) (w 0x6fc17e82a8996f 0x32ee36b87969973 0x286a4a0c53f1281 0x289a65ec16502c2))))) (q (q (q (q (w 0x127265fc403080a 0x40c6534cc188da 0x13408e4ca781e2 0x33162b8869a9987) (w 0x1aca663c33307b9 0x332e30c8cc98a1a 0x1a6a666c47d1535 0x333e236849f0b1a)) (q (w 0x1484668c47f0965 0x3356018802d19a7 0xac66bc46507a5 0xc1c5f94cd98062) (w 0x3376054813a99b7 0x2dd466fc4090d65 0x33c1b34ce18c32 0x1d2e3a586ed0096))) (q (q (w 0x247a671c6450dfd 0x1b543634ce58c76 0x33a62e582e499cf 0x30aa675c9db0f2d) (w 0x1b846254ced8602 0xb423e84ac99df 0x17143554cf18062 0x33d60bf811299e7)) (q (w 0x289c2cc8bc70b29 0x2f1e3ca878f0042 0x33de29f837f0979 0x17d25bec2ff16f9) (w 0x10cc2cf4cf984ee 0x33f611e82f899f7 0x2d4a67fc1e30b71 0x167425e4b5385fa)))) (q (q (q (w 0x11b4282849c8b3b 0x340e28286b69a03 0x6d42068b950935 0x1bd41b289450b22) (w 0x168c2d0843511de 0x34163ca878f0042 0xb02683c4f30bed 0xc441604d0985f6)) (q (w 0x3436016802f1a17 0x32661b18c9913b1 0x11521aac35511f9 0xeec687c3b7084e) (w 0x68c0cd82a89a23 0xb3c08182ec9a27 0xb3a68ac7a7058e 0xa6c34d4d1783e2))) (q (q (w 0x342788b2e9a33 0x13043db4d1b80da 0xb3c1bc84cb01e2 0x347623487a70b76) (w 0x43a68fc56d0b41 0x40c4b64d218116 0x349615f87a29a47 0x32d2693c46b0981)) (q (w 0x1edc048838308ba 0xde4164810301fe 0x88c14781d30b46 0x3c006802f044e) (w 0x1e9c018802b0022 0x1b543614cb58ade 0xfc432685f29a53 0x1edc2358a629a57))))))) (q (q (q (q (q (q (w 0x1e9c16480f10206 0x34be29d84be9a5b 0x34c623982c901e2 0x1edc3d38cd50eba) (w 0x34ce008800f001a 0x11cc2858cf70e01 0x34d63ca878f0042 0x1e244ed8501187d)) (q (w 0x3c00680111622 0x340078d330f2e 0x14ac6754d338022 0x34cc6788ceb8a02) (w 0x340088b110f12 0x2adc3d34b11801e 0xb1c0e989849a67 0x343d38d330f02))) (q (q (w 0xb1a699c011001e 0x6f4143820503a6 0x343d38d330ee6 0x2412699c011001e) (w 0x103424f8b7d16a6 0x1a5434b85750ae6 0xd8c49589c316ea 0x6f43ca878f0042)) (q (w 0x2d4c0678b909a6f 0x1e543c78021055a 0x94c1054d39837a 0x84067874b1722) (w 0xd940de87950f1e 0xbfc37b474b86ba 0x1b943a582af05fa 0x34e414d82990dba)))) (q (q (q (w 0x29444a2836506ba 0x34dc3c585bf0f02 0x3c010800d037a 0x2e463ca878f0022) (w 0x2d942068b7d0de5 0x8424f84a30d32 0xeda69dc7950f1e 0x1bbc36e804906fa)) (q (w 0x1e3c01086f50de6 0x1bb40244d3d8f2a 0x10341ac83bb0dba 0x33c0688d3d080e) (w 0x95c0db8d3b0192 0xd8c2b785911256 0x17342e087af0f02 0x34cc3e38b910f3e))) (q (q (w 0x2c443d9878f0042 0xd66008800f001a 0x1a6c055819f0e0d 0xd646924495892a) (w 0x11521acc02d005e 0xafc1914b9192e2 0xb4017806f00da 0x34f61bc89869a67)) (q (w 0x6dc3818c490dc9 0x261c495878706fa 0x15bc2d08cb50c8e 0x88c0f287bf03a6) (w 0x33643d78d370f3e 0x1e3c0158021005e 0x2c443d987a70f2a 0x44686878906b2))))) (q (q (q (q (w 0xbec699800f001a 0x1ebc1b18be8996b 0x13025f4c44f08ca 0x1e6a699c3791692) (w 0x6fc69d80cf1a5a 0x15bc4ec892b036e 0x1e7c11181e50f02 0xac01783631a6e)) (q (w 0x3458887b30f4e 0x34b61ac8011001e 0x1e246968cd90f15 0x340178cb50572) (w 0xd640168011001e 0x34cc3d342b98f56 0x2c4658887b308d6 0x18f43c689ab0f7d))) (q (q (w 0x19b45a785ff0c6e 0x3c00683cd089e 0xa1c018802b0022 0x262c65587ce996b) (w 0x1dcc65a83791622 0xd6415c801f1942 0xae6008800f001a 0xae43d78d2d1a49)) (q (w 0x1b7215cc02d005e 0x1e3c010829b0532 0xd5c2b9859486b3 0x28dc34b892a9623) (w 0x11cc6974ca1837a 0x7c413d8cf89957 0x33e61d8801e996b 0x32e18480cb055d)))) (q (q (q (w 0x345a692c0f31905 0x1e9c007808b0216 0x141467887ca9a5b 0x33c617d86b70a02) (w 0x3c68a8acf03e1 0xd643794acf8b36 0x842058d2f86ba 0x26641574d338f2a)) (q (w 0x33343c387b3019e 0xa7c0de8acf05b6 0x343b982b90f4e 0xbca4ccc011001e) (w 0x1d74686879719e2 0x2b3e0068011001e 0x3c56789990f11 0x166c69681510022))) (q (q (w 0x1ada4ccc00d00da 0x174a567c3050a16 0x33c61e583cf08ca 0x28324ccc9990f55) (w 0x4400780910c9e 0x34dc3268a0c9a6f 0x34b42428011001e 0x96417f8d329a5b)) (q (w 0x29444a282af055a 0xd6469c4d37837a 0x1d2e205835d0e96 0x33343d980cf1a6d) (w 0x3c3c387730f12 0x1e3269cc011001a 0x282c048827d047a 0x15a41bc83970d0a)))))) (q (q (q (q (q (w 0x3466c8465099e 0x33662b78011001e 0x18645c880cd17f9 0x27645bc8257023a) (w 0x1ebc1b1892b008e 0x42c696819719b2 0x1b401080f1058a 0x1dcc2b7859b0f2a)) (q (w 0x1e5c1d887c70f0e 0x348c69c87ab1a1a 0x1e9c4cc84850a86 0x44007800d0572) (w 0x12ca5c8c99912da 0x2e443e58cd98a2e 0x3c0068999090a 0x2666018802d0022))) (q (q (w 0x3412547c517151d 0x6345ab82070376 0x8408e812101e6 0xd742b787950f1e) (w 0x33c25c8c46b093e 0xf82678c0310056 0x1cfc2c884010bba 0x2d5c477835d067a)) (q (w 0x13044c3859f01e6 0x24ec3ca878f0042 0x3c00687730ade 0x26643db846b0022) (w 0x1e3c0108d249a5b 0x2ebc4944d398f2a 0xd940fe818d0a26 0x286c24f8b910236)))) (q (q (q (w 0x23bc6418741018a 0x11ac3ca878f0042 0x15bc49d81d51a72 0x44007800d0ee6) (w 0x34b44cc87b708d6 0x8045d38bc6975f 0x1e543c780210502 0x8140da8c82974f)) (q (w 0x47c06680c5174e 0x1e543c780210236 0x44007800d0ee6 0x8125e3c9990f6e) (w 0x341269fc2810376 0x11ac49d8bc7031a 0x26643db856f1a5a 0x136c3c38baf1a7e))) (q (q (w 0x44007800d0ee6 0x2fa465d868e978f 0x2e9c50d87c70a1e 0x17f408b827f050e) (w 0x6d44948207040a 0x18dc5e380f31a72 0x24ec6968baf0b42 0x343b9856f0f0e)) (q (w 0x11ac26d8011001e 0x1d2a5d7c9990f6e 0x6f469b89451256 0x1d2e16987891952) (w 0x1e9c54787b3175e 0x343b9856f0572 0x1e9a547c011001e 0x1dcc2b782b90e96))))) (q (q (q (q (w 0x1d2e008800f001a 0x3341038ba70409 0x3cc6554ba7818a 0x1e543c7802116ae) (w 0x343b9856f1276 0x1edc2398011001e 0x141c37a4bc79332 0x34fc5d38a1b11de)) (q (w 0x1e3c010893b178e 0x26643db84730f2a 0xd942b7874b0f0e 0x343b9894506ba) (w 0x1bd25d3c011001e 0x2e440668b970a06 0x840fe88ef0dfe 0x6d40dd87950f1e))) (q (q (w 0x840628c8283fb 0x1c025c8c7950f1e 0x2e4450d85070a06 0x6d449d81fd130e) (w 0x1d2c3c38ba70376 0x15bc3ca878f0042 0x44007800d0ee6 0x7f64cc87b708e6)) (q (w 0x1f2a3a5c50113b5 0x2a3c3ae81fd1536 0x7f6008800f001a 0x74c547c0f1059d) (w 0x1edc3d389870982 0x2a6e0fe84691332 0x1e2a247cbaf091d 0x2a6c1bc838319e2)))) (q (q (q (w 0x344cc87b70b36 0x123a54dc011001e 0xb6c0fe89990922 0x343d382b91536) (w 0x1d2c3cb41fd8022 0x7f43e58c07187e 0x3454d82d50f12 0xae43d38011001e)) (q (w 0x3c0068cea83fb 0x14ec4ef448f8022 0x30fa54dc4731333 0x7f41688789091e) (w 0x3c00687a70572 0x6fc157448f8022 0x3cc6614b9185fa 0x1bcc37a86dd0dde))) (q (q (w 0x2e5e3ca878f0042 0x1bcc026818d0241 0xd8c1ae83590dda 0x8434c849f06ca) (w 0x144a5d3c0cf0f2a 0xd94374876f199e 0x16425d7c7950042 0x6dc5c38baf1a76)) (q (w 0x15bc3ca878f0042 0x2e445d38b7d19da 0x123c3d981f9019e 0xb443c482d70f0e) (w 0x3c3d382b903fa 0x2e9c156800d0022 0x123c3d980cf1722 0xb5c16887870f12))))))))) (q (q (q (q (q (q (q (q (w 0x3c00681fd03f2 0x7f615c87a70022 0x123e24f8d3b15bd 0x171c3e7839b079d) (w 0xd8c1ae878b172e 0x2df40db848f06ca 0x3c0068ba7055a 0x33c018802b0022)) (q (w 0xae0fe87bf0f3e 0xbfc24f83651a5d 0x8415682af0d32 0x1b5435240318f2a) (w 0x1bcc2878797091f 0x3434c8359093a 0x1e54008800f0042 0xd8c3c585c3055a))) (q (q (w 0xd74008800d001e 0x4540fc82ed06ca 0x7f43df82b9053e 0xd66067802b037a) (w 0x1e7e0de86990559 0xac3cf8359093d 0xae0678b91019e 0xa4c34684651555)) (q (w 0x16f45b485b503da 0x1bc00882ed199a 0xd662be864b0f4e 0xd643cfc5c11305) (w 0x1f1c3c6864b0afa 0x342fe860f0c0a 0x23d43d38011001e 0xa7c0fe87bf0572)))) (q (q (q (w 0xd64603879686b3 0x3c01587cb022a 0x288a015c00d0022 0x60c0a843598a76) (w 0x2e5e0c1810e970f 0x1e8c3d5cd0d0f55 0xc0c35a4ba78056 0x1e5c5e3c61b175f)) (q (w 0x44007800d174e 0x1e2c0e989c0974f 0x3c0068b2d040a 0x119434649c18022) (w 0x7f43df85bf17d3 0x74c68e869e987f 0x30fc3d78047040e 0x1f1c32589c104fe))) (q (q (w 0x15f435a85fd0c1e 0xb443b989f50f1a 0xae43d3802b0f46 0x44007800d0f2e) (w 0x1ada4e0c1fd0f7e 0x11fc3db875d1a6a 0x15f45d3869f08fa 0x3c00689f50f1a)) (q (w 0x1ede0fe87bf0022 0x1adc2878bfd08a9 0x18645d387950042 0x2ff43db87ca97fb) (w 0x163c5bc83b7084e 0xa1c4e082010c32 0xac3d182d10ee6 0x343cb82b90f4e))))) (q (q (q (q (w 0x1e2a3dbc011001e 0x1ad42fe87b7187e 0x9fc14387c70c96 0x27d43c681fd0f7e) (w 0xac3d182d10ee6 0x343cb82b90f4e 0x30fa3dbc011001e 0x1f1c32585bf194a)) (q (w 0xb4403785fd0c1e 0x1e9c15c802b0f46 0x2ff60fe87bf0afa 0x30fe0238d0f16f1) (w 0x1bd43d78ca58eca 0x183c30c858f17fa 0x27043db8c630d6a 0x1e5401089f50f1a))) (q (q (w 0xac3d182d10ee6 0x1e5c5d382b90f4e 0x3424006800f0022 0xac3d1802d005e) (w 0xae01587a30f56 0x15f41798d1b0d3d 0xbe0e98d3e805b 0x329c0688d33059e)) (q (w 0x1a5c3d98ca90b2a 0xc8c15782a919aa 0x1bc036802d05f6 0x6f43b681fd0f7e) (w 0xb4c3c482d70ee6 0x1e9c15c802b0f36 0x14e4008800f001a 0x17cc22183f4805b)))) (q (q (q (w 0xaa434b8ca90bfa 0xbcc36882fb0c6e 0x1c429c802d165e 0x7f43df857d00da) (w 0xb5c3b981bd0eda 0xac3cd82d30f12 0x4400787a70572 0x58c59c402d801a)) (q (w 0xfd427084e7084a 0x1b4431b85f307aa 0x15f43ca878f00e2 0x2ac3ae81fd0f7e) (w 0x32a42fe8699055e 0x1dcc0de82a90d2e 0x1e6c169878905ae 0x343d382b90056))) (q (q (w 0x34ca3d1c011001e 0x301c68a80d1005e 0x16543d1853b0f9e 0xabc15486971952) (w 0x1bc03682fb0646 0x1dcc1698789037a 0xac3cd82db05ae 0x3c3ae87a70572)) (q (w 0x1e5a037c00d0022 0x17cc2fe861f11ea 0x81414387c70c96 0x3fc1fa82cf03a6) (w 0x1bc1798151011a 0x1efc2be806d00e2 0x1dcc0de876d03fa 0x1e6c169878905ae)))))) (q (q (q (q (q (w 0x3c3d382b90056 0x2412036c00d0022 0xab43d982ff06ca 0x15cc66a8b530552) (w 0x16643cb86970aea 0x8400688f50b26 0x1e543c78011001e 0x64c0c44021837a)) (q (w 0x3c3b680ff0296 0xac3cd8011001a 0x195c65b406f8f4e 0x1bc04840718afa) (w 0x842fe8aff00e2 0x7f43df802d00da 0x1e2416b87730eda 0xae4015879b05a6))) (q (q (w 0x34008800f0f4e 0x344699869a8043 0x301c2ca8031092e 0x32a430286090f2e) (w 0x6f401087c30ae2 0xb4c16b87890ee6 0x3415c802b0f36 0x363d38011001e)) (q (w 0x3e16c85cb0d59 0x3282008c10b0591 0xa641564021819e 0x6d447e402b836e) (w 0x472018c1bb005b 0x7ec10085a31a4a 0x81412986f480db 0xb2037cb5711de)))) (q (q (q (w 0x12fa016c9290faa 0xf32048c4c10866 0xb20fec4650b7e 0x1bf2016c03100de) (w 0x168421981a300fa 0xa8c34b80ab0b3e 0x1be35b86d1195a 0xae61b2835d11f5)) (q (w 0xaf416082df0395 0x1d7621488ee892f 0x2b123c7c53b0da1 0x14ac4ff47958afa) (w 0x1e8e31b85ba8f37 0xdc23d3c16b029d 0x3448447ab883e 0x1ece00688f88f5f))) (q (q (w 0x1e23dbc00d120d 0x344894079801a 0x1f0e006896a8f7f 0x2a823e3c00d13a5) (w 0x3457748f9801a 0x18be006862e91f7 0x2aa247ec00d154d 0x343fe4905801a)) (q (w 0x10e00680428ffb 0x102483c00d163d 0x340444041801a 0xfe006803e8113) (w 0x2c92042c00d0109 0x340434909801a 0x244e0068b32810f 0x2dea4b5c00d164d))))) (q (q (q (q (w 0x345c549c1801a 0x2a860068aae93a7 0x2dca553c00d1849 0x346224aa9801a) (w 0x2bbe0068c10955f 0x31f258fc00d1901 0x3463d4b25801a 0x2c9e1988bde801b)) (q (w 0x23e2597c2850e01 0x3aa599c2bf016e 0x4c3c34b7382ea 0x1e1e4048015002e) (w 0x27525bdc0bb1611 0x5425c5c47f191a 0x31725d3c0e101d2 0x201c37d4bdf8b16))) (q (q (w 0x9c2cc4bfd8f32 0x5c3dd4c078052 0x304640a80150026 0x16d2612c6191411) (w 0x31ee2e08c4583c6 0x1b1a63ec4650ac1 0x1f0a640c7b30632 0x323636386c3062a)) (q (w 0x139c27081591671 0x1f0c18986c482b3 0x329e646853111fa 0x10c405481571671) (w 0x113259cc4e1186a 0x53a65dc6510a92 0x59c0a84cc382ce 0x11e623c8b62999b)))) (q (q (q (w 0x2d8e210817900f1 0x333e246848b0f75 0x335616f82e100a1 0x1a5423a84771925) (w 0x324e5fb84bd0c8e 0x1e24a4c5c51291 0xc3c03c4ceb84da 0x33c615d8ced861a)) (q (w 0xafc15d817519d5 0x341611f85f899d7 0x1d62684c01b01d9 0x177a686c38d0e12) (w 0xc441784d0f8bfe 0x7e41c486e69a2b 0x20d42e989851316 0x166c3e680930dae))) (q (q (w 0x53448b85f29a37 0x293440c84f305e2 0x14e42a886d10c6e 0x17f428088310ac6) (w 0x23d44ed89f50646 0x19c04186af0602 0x28c04f807f00d2 0x6dc68d4917853e)) (q (w 0x20741a983d10b2a 0x262c1bc838314b6 0x245c41e86d7106a 0x15bc25b80a3013a) (w 0x16540cd8d1a922f 0x296c40e835307a2 0x26144c583790706 0x28c04e86d7106a))))))) (q (q (q (q (q (q (w 0xd4c52d4d1b8ade 0x6d40ea8595130e 0xd1c2f94a5b8ade 0x34b61d6834b1a3b) (w 0x39c404806d18c5 0x11fc25786f30182 0x16542c883750c32 0x34b41e5835311da)) (q (w 0x19f44068bbf14b6 0x1e4c041806b0b9a 0x1f34051809d0126 0x1b62b7859b096e) (w 0x23b61e88c7507a5 0x28c04e808300da 0x2032036c59b096e 0x324c07881d31296))) (q (q (w 0x20741c18aad0b46 0x190c37f883100da 0x14e42a886d10c6e 0x1fc3c980830ac6) (w 0x1f34051809f0126 0x245c408856f096e 0x346c41e8ba90db6 0xf2a036c8150d42)) (q (w 0xd8c31b881d1a5a 0x127424d806f06a6 0x1814410883108d6 0x28bc35985170bfa) (w 0x27404980830a02 0x166c25b87cd0146 0x1a8468d883d00da 0x165434b82ac80db)))) (q (q (q (w 0x204607384ae80df 0x27c04e89fd026d 0x1d2455a8814922f 0x12bc2418481145a) (w 0x252e25b882d151a 0x32ac0cc8d250979 0x120441487490a76 0x20c234848308fe)) (q (w 0x24c040807f0f26 0x2a1c25749fd8f9a 0x245c404894b13fa 0x1b603686c0922f) (w 0x27c4a5c5390ac5 0x190447749fd8146 0x6d434686e1106a 0x20342c885950bfa))) (q (q (w 0x18dc40a82cf03ca 0x11dc23a80f10da2 0xd4c25e84c30d2a 0x1e4c1e883d306f2) (w 0x28c050809d0126 0x2a344fe882d0f9a 0x6d44784a2d80da 0x11d436885950c82)) (q (w 0x1f3404987930d2a 0x7ac4028748945f 0x1b442be86370b76 0x288c418836b077e) (w 0xb3a52dc5bf106a 0x19046864c758b5a 0xcbc3e680930da2 0x296c5178375097a))))) (q (q (q (q (w 0x205463a83cb06a6 0x28c04e806b01e6 0x203454689fd075e 0x20b42df88350b8e) (w 0x6f40374a2f81e2 0xb4c1e58bbb06a6 0x20403f808318ea 0x4d42e3880d0146)) (q (w 0x27404f812f0182 0x20b45178809102a 0x28be0368a2d01e2 0x1d542ca81b50dc1) (w 0x19041e5838d06a6 0xde434a847708ea 0x28bc26184bf0da2 0x171c2df880d106a))) (q (q (w 0xebc54689fd145a 0x1f34051809d0f26 0x1a7a516c06d105a 0x1ac517c371068a) (w 0x20840368a8d0956 0x27f425f8a3508d2 0x12fe516806d151a 0x29ea52dc5fd0d19)) (q (w 0x11ac24f80c1019e 0x81a53dc09f013a 0x74c0f2880d0062 0x20541dd84050b6e) (w 0x2ecc0978809022e 0xde41bd80c102c6 0xd8c25e849b093e 0x274049879308d6)))) (q (q (q (w 0x31d607887cd013e 0xe94240833f0955 0x208436886370b66 0x20c54689fd18ea) (w 0x1b441684bf096e 0x276263aca2d103a 0x208431b883514b6 0x27f425586d11446)) (q (w 0x15fc4188a8d06e2 0x31d42b6869d0afa 0x20b405180a100d6 0x286516881d00da) (w 0x67c005c00b0539 0x1a6c53d859506f6 0x20842358363097a 0xdc405289fd0956))) (q (q (w 0x1a742bf8919151a 0x1f343c9806b0ada 0x28b440e806d105a 0x203248cc4bf01e2) (w 0x74c0f286f51a7e 0x24c3c982cf11de 0x20541dd84050f9a 0x58c0978809022e)) (q (w 0x33dc24d849f0182 0x27c04e846b06c6 0xca4090411781e2 0x245c02382090182) (w 0x794169880d1012 0x3c416782c903a6 0x207425f81171042 0x2026036882d145a)))))) (q (q (q (q (q (w 0x6f4053829b0559 0x79462b880d0dca 0x205440485bb1776 0x12f4381837906f6) (w 0x1fc3c9808319ee 0x18dc3e680930102 0x246440e84bf0da2 0x20b454689fd145a)) (q (w 0x2f8c015491780da 0x1b840db859506a6 0x1f34049879311de 0x12b45e1880c9233) (w 0xed441a83530b82 0x2eec48c842b0c82 0x1fc04188151012 0x45c41086d10102))) (q (q (w 0x2a344fe8a2d103a 0x11a4036882d0142 0x11d423b86990d2a 0x1b625f89170976) (w 0x1eaa050c0bb0d3d 0xd141b840bb868a 0x12b60a684fc822f 0xdd225dca810da1)) (q (w 0x1b6436044bf868a 0x20d44fe84ba9013 0xaba404ca771012 0x1414359491785f6) (w 0x28b603581169233 0x2d407083231499 0x1a740348067095e 0xb3c40a4a4d8d5e)))) (q (q (q (w 0xf4c26685cd03e2 0x20d452684bf0796 0x160c41687490762 0x204035857d0b0a) (w 0x1b441280a3013a 0x1b42526c8091072 0x1acc2eec4e10bba 0x20c4410846d0a0a)) (q (w 0x296c3028c6694b7 0x1fc04185431052 0x1b441285390102 0x293441888091072) (w 0x13540848814949b 0x16142c183a70e92 0x276430288310afa 0x20c51684ab1042))) (q (q (w 0x1b4412869d0ada 0x293440e88091072 0xc2457582ae8e93 0x28b628486b29013) (w 0x158a526c6050b25 0x1d2452dc09f0146 0x29de0a682f68e93 0xf2a53dca870e91)) (q (w 0x27744188583075a 0x28c04e84b70106 0x126c1b1881d097e 0x2084280846b00d6) (w 0x1d244808a7914f6 0x27630f89fe80d7 0xeb616782110591 0x1ac41e8a7113f9))))) (q (q (q (q (w 0x20761a583a68e93 0x20c661580cf1335 0x266e15f80b311f1 0x1b0436b84bb1069) (w 0x1ae3a4806b107a 0x12ee3688ce30de5 0x1d2603584c90d3d 0x257416080b518d9)) (q (w 0x19e05180670622 0x81403381bd1775 0x79440681cb050e 0x1d2455a82cf03a6) (w 0x205431e8819105a 0x1b441285430da2 0x1fc03480830ac6 0x29c4051809f0102))) (q (q (w 0x1a618889fa80cf 0x1762033c0671069 0x8462dd85b30422 0x13da3a4c2870659) (w 0x32cc523480d87e6 0x28c4a58066902b 0x1b5441c809f14e2 0x199a033c6c10dae)) (q (w 0x296a40cc429086e 0x2ce4368482d9202 0x20a4282846d093a 0x20c41685390a86) (w 0x1f34049808100fe 0x2064128067107a 0x1f3603389951079 0x20e2412c04712fd)))) (q (q (q (w 0x1f3441a86d900da 0x1234486406d8102 0x10de21b8baa8f9b 0x1bd2414c0cf055d) (w 0x143c0498793178e 0x19c41e806d0a1a 0xc0c5f940678e52 0x11ac4af806680db)) (q (w 0x122c34f40678102 0x24e0d582f88103 0x1aaa033c0670d81 0xd7c24d46c185b6) (w 0x1ada394c50d06bf 0x20b618287938a1e 0x20d60338a871041 0x2eda41cc019029d))) (q (q (w 0x1ac34f483d82c6 0x2406033882108fa 0x1544486c47f0d3d 0x1ac03f80831202) (w 0x28c03388210ac6 0x1b0a033c09f106a 0xd1c1d3406b8c3e 0x20e30986f280ff)) (q (w 0xaea04fc1a50395 0x27d42c982fb0366 0x43a051c6050ae2 0x964196482185b6) (w 0x2b7c24d483584a6 0x252e00d80ea9203 0x164a4bfc56f0b21 0x23e24fdc5750336)))))))) (q (q (q (q (q (q (q (w 0xcb24fec019034a 0x7741634a5b8512 0x29e607382c094e3 0xf2a53dc23f0be9) (w 0xc44365497592ea 0x2a1e0d381ca9503 0x2a3607382dd057d 0xb2256fc01b029d)) (q (w 0x640754aeb9336 0x40c16982ca9673 0x2f0e23e869e9757 0x1ff24e0c0151381) (w 0x19c0098017002a 0x2e5e05c8b9697e7 0x220a4e2c9c517e5 0x5c3c04c6d9452))) (q (q (w 0x31d603380150026 0x313a626c57d1899 0x110403f4c4f8172 0x2e4e13b8b9280ff) (w 0x341262cc33318b1 0x16045944d058b0a 0x312e01d8c4a9653 0x31ea3aec09b0eb9)) (q (w 0x15dc5054c7b8ca6 0x34362b88d0e9417 0x2d5a5afc7bd16bd 0xec6414b578072) (w 0xae601382b89907 0x2ae2018c0270061 0x23c32d4ab98136 0x5a403c46598cb2)))) (q (q (q (w 0x1824645465b80ce 0x2c662ed8b189917 0x343e020803f059d 0x134a4e0c0671381) (w 0x9ec4e04d1b8216 0xf4420b83749a4b 0x4c3cb4d2d879e 0x34be0338015002e)) (q (w 0xb6417c81ab03e1 0x34d60ba83229a67 0x2aba69bc1e1058d 0x21f269cc0670026) (w 0x2e40a74d3b93b6 0x350e307889e9a83 0xfda6a2c1bd10b5 0x10c44eb4d478826))) (q (q (w 0x24724ebc6d109c2 0x7b42da4d4987aa 0x35360ef82229a97 0x4ea6a7c2290bc1) (w 0x96c1494d518162 0x35561d8887c9aa7 0x330a6abc4670ac1 0x212661c1830172)) (q (w 0x86c02840f981f2 0x41c042421b80ce 0x337666e84e4820f 0x356622883610769) (w 0x133a6adc64310f5 0x9543804d5d872e 0x27742c98c2502ca 0x357e2b889f50c0a))))) (q (q (q (q (w 0x32ea6b0c16f032d 0x350265dc3a308ba 0x171c49c4d418306 0x358e2e285b49273) (w 0x359600e83ef0485 0x359e220834707e9 0x32060338c810d85 0x5400980170ed9)) (q (w 0x9e41204d6980ce 0x1fb26b5c5f90be6 0x6449982d50166 0x14a429680789267) (w 0x2cc0864d6d80ce 0x11f424480ec9adf 0x35026b8cd6f09a6 0x5c5da4d7382da))) (q (q (w 0x1ecc2fa4bb580ce 0x1c2c3904d7580ce 0x9b413582c28e17 0x33b60338cec9aef) (w 0x119a6bcc6d912d1 0x10662b285690832 0x1b146bdc26b0581 0x2d526bec067163e)) (q (w 0x5ac0a84d7f85ae 0x360e13481ce9b03 0x321a526c5711499 0x11f42584d8582e2) (w 0x148c28f80789b0f 0x10c2dc4d8980ce 0x27040098017002a 0xe642dc4d8b80ce)))) (q (q (q (w 0xaa26c6c5bf0ca2 0x363e0df892904b2 0x1eca3d7c0670f5d 0x19c3db47b380ce) (w 0x1e603380788f6f 0x142029c06700a5 0x19c3df405180ce 0x1f0e03387c28f7f)) (q (w 0x2a423e3c0670f8d 0x19c47d4a9180ce 0x18be033862e91f7 0x241247ec06711f9) (w 0x19c00b490580ce 0x4e0338012802f 0x242200ac0670029 0x19c489490980ce))) (q (q (w 0x25ae033896a9227 0x2ac24e9c06713a5 0x19c5504ab180ce 0x2a9e0338aa69543) (w 0x2aba554c0671551 0x19c5774aaf80ce 0x2c7e0338b1e95df 0x32592c0671649)) (q (w 0x19c646400d80ce 0x329e0338ca6991b 0x33aa678c06719e1 0x19c66a4ceb80ce) (w 0x19e0338b6299ab 0x17e413c864d1769 0x16143b94b638be6 0x4a5b1cb630b06)))))) (q (q (q (q (q (w 0xbc26c8c64d0c9e 0x1b5c6534d938466 0x18146cac8c7194f 0x8a448f85e1118a) (w 0x1f3c11f88c30ae2 0x365e23e84830902 0x21d41798ba70581 0x29344fa81bd05f6)) (q (w 0x1704430847f034e 0x16d42df83a5011a 0x23042dd863b118a 0x6ac11f88c30c86) (w 0x11f424184810f9e 0x23146ca869d0c6e 0x8fc4618d970c76 0x11f424184810f9e))) (q (q (w 0xaec17382c0974f 0x36561a984b485cf 0x18dc368853d0dfd 0x186428585f50de6) (w 0x1adc46185fd0c36 0x1fbc3da89f50d6a 0xbec1784d979046 0x1a7465388c71b2e)) (q (w 0x11f423f88bf174e 0x9b420a86349b2f 0x1a7449085f50f5e 0x23bc39882489b33) (w 0x18ec2f0853d0cd2 0x366e2b885ff1446 0x60c32f8ab5110d 0x5ac0a8808d0116)))) (q (q (q (w 0x366c4618d9905f2 0x2e9c6cb88c505e2 0x11fc45f88230fde 0x120c24087cf0332) (w 0xc4c03c4ba788fa 0xb026ccc3151b2f 0x1a0c2b24d9b81d2 0x71c18b82c08d07)) (q (w 0x11f45d388969b3b 0x367e2e383a4974f 0x1c0211dc23b0029 0x2d2c2db4da18a16) (w 0x18a458f4b4b8b6a 0x369636386c31b47 0x230a6d3c1c50575 0x14cc58f4da98bfe))) (q (q (w 0x368c6d5c6c50d86 0x7740204da38f8e 0xb446754dad858e 0x36c616c86aa9b5f) (w 0xc4c5764db38b9e 0x17ec3ec8b929b6b 0xfac03c4db78d3a 0x27546dcc4f7028a)) (q (w 0x36e427c4dbb88fe 0x1a1433e826e9b73 0x36f628284e48d0b 0x1a326dfc1e50595) (w 0x35b42574dc1851e 0x371621d83a49b87 0x371e2da81ed1389 0x4726e4c047040d))))) (q (q (q (q (w 0x1cc0e54dcb808e 0x23e647c80ed1b9b 0x373e2c0857f007d 0x5c40bc84670ac5) (w 0x374e1688d369ba3 0x13626eac32f07bd 0x1f3a6ebc1ed13a6 0x376600b8013002a)) (q (w 0x10a6edc171032d 0x37761d083a30026 0xbc26efc2d1156d 0x1c9437b4d4f9a9e) (w 0x19443298d388e4b 0x195c32a8d389bc3 0x2e7e0c68b9e9bc7 0x379649e81091b9d))) (q (q (w 0x4ba6f3c3a10b75 0x10a6f4c2d700aa 0x15542554deb8742 0x37be0f082cc9bdb) (w 0x37c625889cf01d5 0x296a6f9c1e1059d 0x18045154df58e76 0x37e607d82ec9bef)) (q (w 0x37ee2c0857f0f75 0xb0a6c3c0e71b0d 0x2e9c4084dfd8392 0x380653688869bff) (w 0x22fa6a6c1c51a99 0x380e513849b08da 0x3816326864f1a71 0x381e25980c10555)))) (q (q (q (w 0x11fc5c58a9309f9 0xc5c31586c49717 0x105c20e856a8c57 0x2036245880c9c13) (w 0x382e46b85051191 0x38360c180b90225 0x158a707c18305f1 0x145c23287751ac2)) (q (w 0x5140ba82f69c23 0x38562028bb69c27 0x11440b28251176d 0x19a433386b50d66) (w 0x1d143a184db0c1e 0x1e2128c6370922 0x27bc43d4e17862a 0xf142b04e1990fa))) (q (q (w 0x38762d681b09c37 0x230a70fcd990d95 0x22ea710c8c513de 0x2372711c8b913de) (w 0x1652712c8e113de 0xb740764e278ae2 0x13da714c2bb0582 0x299c46e4e2b8a8a)) (q (w 0x38be36d85609c5b 0x21f2718c5810d3d 0x283e46c8869141e 0x38ce68286590899) (w 0x22ba71ac9ef11a5 0x12f471bc8d50706 0x38dc5054e39918a 0x38ee46a88d9118a))))))) (q (q (q (q (q (q (w 0x219a71ec2df1b4d 0x165458c887b037a 0x2252720ca951c7f 0x214a721c89708d6) (w 0x391645d887d12ae 0x391e45d846b1189 0x4cc09a816f01dd 0x38945898590826b)) (q (w 0x392e0b4814e9c93 0x2352726c3b1113d 0x17fc4704e359c6a 0x6c2727cb1311ba) (w 0xcfc1b94e518472 0x1dc1904e53877e 0x105c1bb4e5580ea 0x2c4c35a4e57878a))) (q (q (w 0x23744f688e09cb3 0x122c246808693db 0x392e05a8e4a9cb7 0x3976245848d0111) (w 0x1e3472fc9ef003d 0x398e16e82bc9cc3 0x399644e89ef113d 0x399e46e864311ad)) (q (w 0xe92734c0b9021d 0x10a735c3bf067e 0x29b469c8109073a 0x4c483439d89a6) (w 0x21e2736c54d002e 0x35144374d5b9ab6 0x2a4c1a080889a8b 0x1e665d887989cdf)))) (q (q (q (w 0x227a5d8c38317a5 0x2fca738c89b0c7a 0x2ec44284e738cba 0x22b443388d31186) (w 0x12b624684ac9763 0x13da73ac0130886 0x12ba737c7cd1cde 0x11fc27c8e779c96)) (q (w 0x39b62428e6c9cf3 0x39ee2e485c30cbd 0x27b273ecced0581 0x289c46349ed8d66) (w 0x2a542c84e7f917a 0x27b672789ec9d03 0x3a0e2b685bb1529 0x3a1626b8d4109fd))) (q (q (w 0x21a743c2d3057d 0x390c24d4e898362 0xb4415f4e8b912a 0x5dc0bc82c09d1b) (w 0xaec16980ec82f3 0x11ac4634e8f8582 0x147403c4e91917a 0x2234300888e9d27)) (q (w 0x17e41f8865e9d2b 0x2a544f64e978bea 0x3a662e6837093db 0x17e274dc44d002d) (w 0x289c7104e9d846e 0x3a864f788b89d3f 0x2312711ce9f1c45 0x17241b84e459c8a))))) (q (q (q (q (w 0x107428b83749d3f 0x3a962a2844c9d47 0x3a9e46a864311b1 0x3a9c31e863b11a5) (w 0x3aa60de8e269d4f 0x39e4755c08d1525 0x4c0a74ead89ee 0x3ac629089cc9d5f)) (q (w 0x13da759c1bd10fd 0x3ad65f68371083a 0x204427b8eab1c21 0x13dc756831e9c23) (w 0x2c5275bcea31d57 0x4ca75cc88d1662 0x1fc609b87f119ea 0x22743218b1911ad))) (q (q (w 0x27041674cf58da2 0xb3a557c013155e 0x35047578ebb83da 0x26cc13e4ebd89fa) (w 0x6414781e1048a 0x175c27e8b1b1d5e 0x2a4c2a385391d7a 0x3ae445142458a8a)) (q (w 0x1d403b82451d5f 0x3adc751835306e2 0x33d629c8cf4848b 0x3adc12285bf06a6) (w 0x1a7c2d482ce848b 0x3a3410682cc9d6f 0x220475b85d705a2 0x2c6c6a08aa3016a)))) (q (q (q (w 0xdc427e80750d96 0x9147588eab17da 0x13f405e8b1a9d1b 0x3afe0c28e4a9d7b) (w 0x294a5b7cb8b16de 0x13f403a8b1b0b7e 0x3a345b78375063e 0x9161228eb11d56)) (q (w 0x53a746c1bd10b1 0x34e2760c4fb18d6 0xb24163803f03ce 0x1d467a8ec09d87) (w 0xb1c1698b7a99eb 0x27fc67a4ec5859e 0xdcc72b831f0b7e 0x11fc24689cd06ea))) (q (q (w 0x22c2122c353048a 0x33d646388d713be 0x3a406f82ed1d85 0x1d41ba84af01ca) (w 0x3b265bf80849d8f 0x13e473c865b016a 0x17dc5c982ce9d97 0x61458d8d411b22)) (q (w 0x1d403b84f709fa 0x291258dc375063e 0x29165f685d70c96 0x2e4e27b8ebf09f9) (w 0x1a7c0848585007d 0x1db2766c4d51b23 0x3a4070807916fe 0x90406f80868edb)))))) (q (q (q (q (q (w 0x8c46b4424180f2 0x3b3e2fa823b0482 0xb22768c64f1ad1 0x15ac62d81230256) (w 0x3b1c0e680790d0a 0x3b3c18e85850be2 0xdbc1e28ed10eda 0x2c6c2578b9307e2)) (q (w 0x3b2a0e6c245148a 0x151c70d431d8a8e 0x73418e86750d0b 0x291458d836f095e) (w 0xfa0e6c881048a 0xc7616782c71bf2 0x5040a48ec900f1 0x5042a389d48283))) (q (q (w 0x12ba0a4cbd107d6 0x10441b9876d9726 0x3a8c0e68e990b9a 0x161411d85f4839b) (w 0x135405989069637 0x1934342823a920f 0x17cc2fc8b0d1ad6 0xdd41b9831f00ee)) (q (w 0x73434e847f139a 0x3ac404e41cd848a 0x3aba0e6c245039a 0x1d427e8d411d6e) (w 0xd4c4e68375063e 0x111454942458ba6 0x2e2c75f84ae8d0b 0x9147518df99d5a)))) (q (q (q (w 0x171c4f64245839a 0x27b6280841d06e2 0x13da756cea70da1 0xc7c03a85c71d7a) (w 0x223a757c37506e6 0x72415d4ebd8762 0x27b46fc8eae9d8f 0x9160e68353048a)) (q (w 0x39a24f6c6db1c35 0x78416382cf05ae 0x2ca2734caaf1bf3 0x15147398e5b1366) (w 0x174c76085390a8e 0x3ab2757c48d0d3a 0x3abc2e38ec10a72 0x395c18f8e5300ea))) (q (q (w 0x12344e6837506e6 0x9160e6824508fe 0x17e45e8823b1ad5 0x27341ba831f00ee) (w 0x197a757c57d15fe 0x197c0a04ec98116 0x70c0d84ecb8116 0x21fc4ab88549d9f)) (q (w 0x7a768c8c7117a 0x34bc63a801514fe 0x76c0d84a7f8026 0x31d400a8cf89da7) (w 0x223a67cc0131a5e 0x34be368889b0c7a 0x73475189ed1d69 0x17d413b85ba93db))))) (q (q (q (q (w 0x39ac6b4857d0cae 0x27b476ac5430a8a 0x9e42fc4ed7848a 0x8c41204ed98be6) (w 0x3b641f58b1b0bea 0xc7c67c84af1366 0x8c667c8ea31db2 0xc7c27e8df91a5d)) (q (w 0x78469742418a72 0x17c403c828b04fa 0x12bc5c980df0bda 0x1614043824106de) (w 0x17442e98cf90462 0x14e42a285431dae 0x7341228ea313da 0x13e41e28c6a8463))) (q (q (w 0x3a8c11885471d6a 0x8ec22584fa8463 0x151c7604241829e 0x17e46b582410517) (w 0xc7c03a80770be6 0x12344e683751cae 0x914118869d08fe 0x22344f7888e8463)) (q (w 0x17b617587ec848b 0x3adc2ac831b025e 0x350400c86c30d96 0x1dc1e385c7029e) (w 0x15661ba837300ea 0x15642e98e690489 0x2a4c27e8b9316de 0xd4c75585450a86)))) (q (q (q (w 0x15661188eb1039a 0x22024f6c0b3007d 0x174c2a285431cd2 0xc7c75784f709fa) (w 0x15641188eb1039a 0x156476a8e7896df 0x15661188eb116de 0x1564697ce710da1)) (q (w 0x7345b78e790a72 0x13e22acc2311d62 0x2fb41e2854718d6 0x8c4758855917a2) (w 0x2fcc59487fc8ab3 0x3494762888096df 0x1214246869d16de 0x9141688ec297e7))) (q (q (w 0x2a8c5f985d318d7 0x1b2c0e683530a8a 0x1d40a784fb1ca6 0xc7c758848d06ea) (w 0x736118855908fe 0x17cc2fc82411ad5 0x1a741188eb1039a 0x1dc03a831f091a)) (q (w 0x7362ac847f06ea 0x90624f81630935 0x732392c7250381 0x395c18f80750516) (w 0x156423f848d06ea 0x127a0e6c2311d62 0x2cac72d4231819e 0x2fce0f382ce8ab3)))))))))) (q (q (q (q (w 0x219249fc93f0f41 0x94c33347498e92 0x2fcc02042538cd6 0x197a5f9c2cf1382) (w 0x35ae2fa8d251d12 0x13e26fcc3f11c55 0x38ae6fc85471d96 0x35aa73cc2d10575)) (q (w 0x3942574e898476 0x3abe0be85669d57 0x5f433a86770acd 0x5062a389d50282) (w 0x3abe2a38eaf09f5 0x3b060c3818309f5 0x27024a7c485129d 0x2e401f4ecb83ce))) (q (q (w 0x3b562468bf28173 0xb0276bcd610ac9 0x111c1d34edb8182 0x3b7e321889a9dbb) (w 0x27064e08d390599 0xcb276fcedf1139 0x190c4d04ee182be 0xb1c09282ce9dc7)) (q (w 0x12142a184f69dcb 0x3ba607f8d389dcf 0x21ba775c30110dd 0xb840764eed93b6) (w 0x2b0a777c2c10576 0x6a43f64ef1850e 0x6a616a82bf0d3e 0x3bce35182db18b5)))) (q (q (q (w 0x2a4c77ac08d1c95 0x3bde23f8b931716 0x13f42a2848d1d85 0xb247608d4109f6) (w 0x395c4e688811de6 0x7341ba8075063e 0x2f2c4f682c89df3 0x37e467c88811de6)) (q (w 0x1dd4751847f1c56 0x73477c836f078a 0x3be43ba8ea31dee 0x21c5e588809def) (w 0x1a8c2a2854719f2 0x37c0b7856b0ac6 0x3be43ba8ea31dee 0x2e4a77bc1cd078a))) (q (w 0x11fc77b8efb97da 0x3bde77c87751d46 0x11fc77b85c91df5 0x73477c87751d46) (w 0x3bf60f682c69def 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,19949194714727321077596164),(6,1153060607526346949),(7,1153058409979240617),(8,118209849516191),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,1080970574069645424),(16,382846104058011673),(21,3557056532),(22,17115392661866711454090151683187326980),(23,11207548969),(24,188186834760201105790816354310),(25,106663500726279),(30,106663500726409),(31,106663500767378),(32,106663836401810),(33,109414427410578),(36,145138219417609),(37,145140366901257),(38,145140367032329),(40,11275534473),(41,13423018121),(42,13423149193),(50,15089778950057228369924),(51,130306960498860),(52,1139531664554631277),(53,1153060609002922204),(54,8389533741),(55,37386952409108),(56,1062978720179380399),(60,13691617436),(62,222656339247110),(63,126457461932231),(64,15168397507),(65,117269973957713831009583108),(66,106663500832914),(67,106664373272722),(68,113812473921682),(72,47834259382294),(73,102815545712794),(78,139104396075228),(79,94569275646117),(80,15167840403),(81,101167217483883),(86,51682885197843),(92,106663500800151),(93,130307363242181),(94,128658296758419),(101,562979092895604761),(105,10182836931263069331474),(106,10182981046451145187346),(107,10182981059645553156114),(117,810733705035423890),(118,954848893111279762),(119,954862087519248530),(122,152833727062034),(123,152837887811602),(124,873787398823288983),(131,968380583385489559),(134,819742003801809042),(135,963857191877664914),(136,963870386017198226),(137,963870386419851410),(139,124808261599429),(154,64079857652126527008161928),(160,40047780603589298976122318456540905631),(164,4827797864400149716546524886352031),(172,232760233473665074037199601670),(188,121508182917277),(199,158331889221656),(203,88521290514584),(212,9187424405246566531220),(224,10773132750418941878306),(229,94569275629730),(230,74962108728768922662748346),(231,98967590576290),(232,98967590600869),(235,161630893957154),(236,161635054706722),(247,819750800968704162),(248,1035923583082487970),(249,1035927981128999074),(250,1035927981531660455),(251,1035927981531652258),(254,8892371085556134215816),(257,1677910021),(264,614090803816416128958354473145),(269,101716705083529),(280,382851052867067929),(285,1058459173606678686),(288,46734747664413),(290,131957100298308),(292,163830521225250),(296,4848038177392414188726814105280585),(297,62129789599789),(324,1369155862660481064),(325,544759813648946585956085104786),(329,97318457409704),(330,131953275027628),(331,131953275011240),(334,1801468441673351186),(348,210470662604424519479910858758),(371,74961259975859206752632996),(398,74960558977065307268759714),(399,14228742341),(411,45084607799346),(426,115708633899865784369771796588578694283268),(428,62129588363351),(431,414377900465823817),(435,11953868503918762827842),(440,112163609419970),(441,116561655931074),(442,116561924366530),(443,116561924391109),(453,12027664488512367419458),(454,12027736546106405347394),(455,12027736550504854519879),(456,12027736550504854511682),(462,549710365064771960312360616094),(466,963883583378350274),(467,1035941177416278210),(468,1035945575462789314),(469,1035945575865450695),(470,128105386942614),(472,8389533799),(524,9445813951709476094112),(539,61028734484559),(553,1513254010252525640),(554,1513271052884099148),(563,1080978823360118984),(572,14647124667723489001476),(583,16980582632),(586,117571651938242632391893013),(587,9187325324954648723604),(598,990912328102273171),(605,264947580967935595595710906372),(607,124808798503109),(672,3505286745255512768518),(684,8818561601159636050084),(718,4095641106808025268263),(722,91816603738182),(750,4021872144912032161874),(758,74960116246193741512245396),(789,1153060609002479789),(790,138554573168874),(791,1071985919098577066),(812,131957436268774),(813,112161730027669),(833,8892380104301737549984),(834,131407344656581),(860,68727060791356),(864,136904768413849),(870,1139543212715376828),(878,14351864145614343290884),(879,563008783870763081),(880,14499438098204019703812),(881,216055914127378),(882,14647012050793696116740),(883,2877872240926543446022),(884,14794631044877875544068),(885,11031558322930829582402),(888,3252489),(889,14315015698961427202052),(890,14499483139698522718212),(891,14610163604140780027908),(892,220457315991558),(893,14942204997467551956996),(894,1819482840182833170),(895,213860246224902),(896,23576857585758250599497732),(897,217708536922118),(898,1787957642791239698),(899,1751928845772275730),(900,224855362502662),(901,2367765),(902,3252501),(905,3252503),(907,3186971),(908,3219739),(913,3219749),(914,1541591888941272553707278082113540),(916,562996688169050185),(918,3350823),(919,3186987),(920,3219755),(922,29139004497942),(926,1769943244281757714),(927,3219787),(928,3219805),(929,106663500726277),(930,106663500726289),(932,8486258940773044551712),(933,14832082997),(934,3219781),(935,3252549),(937,3187015),(939,3252551),(941,3187019),(942,215510655049734),(943,12212041833064035303428),(950,8117553797862679724218),(953,873790697559441448),(954,14698586260),(959,3187055),(960,1035934577795940454),(963,927837191354384408),(964,873797294629208116),(965,900826588974825544),(966,1053948976305422442),(967,7382720599),(968,16107577515),(969,68725181480989),(970,129208120205527),(971,1135013769598091388),(972,1245189),(973,139104396083413),(975,8892402627248079167657),(977,1040455772025438319),(979,851282594758877330),(981,130305551278274),(983,1139541013624758459),(985,139104127639708),(987,8781708649255677542556),(989,106664843034770),(991,130305752391836),(993,139104396091548),(995,1153060609002741948),(997,954869784503271508),(998,999920078253678739),(999,963876983758012502),(1000,72846340961481333518287016),(1002,59380540481577),(1004,1071985919098699949),(1006,12080996517),(1008,71032730817084561135534275),(1010,136904701452472),(1012,8670956120073295003800),(1014,828761848514101396),(1016,4340963073255496175081492915060872),(1018,1121498024120844312),(1020,76171182144862937689981130),(1022,8781690634857503539346),(1024,118209849516179),(1026,15168348307),(1028,68723033800733),(1030,1058467972988494019),(1032,990909030104211609),(1034,29924050351278912555917332),(1036,62129655504975),(1038,1035952722691031239),(1040,75263528310740760795472018),(1042,508946892819038233),(1044,382838957232390169),(1046,8389304349),(1048,382843355748802585),(1050,7315234848),(1052,837759151493054619),(1054,230284051237417362433218052100),(1138,959382182505652377),(1139,828761848581218452),(1140,968389381894627481),(1141,8560329705973257412771),(1142,70126184003807081819349128),(1143,215509513666566),(1144,23576488605835282576621572),(1145,1040453574143393993),(1146,8389492789),(1147,8389533749),(1148,524942193923181557990164701330),(1149,132507057873052),(1150,16980353196),(1151,115708633757849303062952939926953771712516),(1152,59379802611780),(1153,1062978719374139562),(1154,139103053717676),(1155,7933045816481526595733),(1156,8892402629447102578844),(1157,15772475602),(1158,15168397525),(1159,140754468577483),(1160,1017906985281282087),(1161,1071985919098577059),(1162,60480320782378),(1163,103907405889556),(1164,68726725238869),(1165,8389484597),(1166,68726859587658),(1167,62129789820970),(1168,1071985917487964323),(1169,2711877),(1170,122060220833942),(1171,1769969080590188548),(1172,7248601124),(1173,53881774612516),(1174,5302198277),(1175,16712081640),(1176,16712081639),(1177,9187302806956243468435),(1178,968391031162069145),(1179,6107602949),(1180,8523413693780588830886),(1181,463924643528065103),(1182,1040449725718405270),(1183,12080005125),(1184,7584014415),(1185,3252519),(1186,6912770084),(1187,495452590436900937),(1188,136904701288617),(1189,878300893853974677),(1190,122060489269402),(1191,986406529182982294),(1192,136901479964822),(1193,990909030104408259),(1194,136901480063126),(1195,391859901389250585),(1196,9445818464107209810096),(1197,5839167493),(1198,139100771754138),(1199,5839142991),(1200,68727060881444),(1201,136902688022697),(1202,990909030104408265),(1203,1040453574143320214),(1204,140754200436937),(1205,72846562340430663319314588),(1206,14698602646),(1207,1826926),(1208,663631),(1209,140754199961781),(1210,62871559093858649462595682),(1211,140754200436967),(1212,77380144830929271837483184),(1213,1040432131384615062),(1214,8781695141208057897161),(1215,7248601156),(1216,1153058407294885893),(1217,8781695141208057634985),(1218,7584145446),(1219,6912786470),(1220,7382818886),(1221,7584145478),(1222,843781),(1223,6912983119),(1224,120409073991827),(1225,136904768413877),(1226,8389533788),(1227,1035941177416278213),(1228,463920795237367881),(1229,7822248249101095469207),(1230,1884165),(1231,68723033800724),(1232,495452590436966473),(1233,495454789795766345),(1234,8707854108522142318788),(1235,140754199945369),(1236,14361993221),(1237,1071985919501590726),(1238,1153058409375244441),(1239,128651249950725),(1240,1040432681274597526),(1241,1957982),(1242,8892375605650315206863),(1243,118211393167510),(1244,828762948092846230),(1245,14227791877),(1246,9445818463007429755055),(1247,77380144857964063808151721),(1248,927842690590425246),(1249,50583239729188),(1250,71939646596776409353797790),(1251,328785314934104084),(1252,1153042464845832341),(1253,77380144830941916288123055),(1254,121510263562434),(1255,117112082825373),(1256,1085495069048692899),(1257,69823399079013472785457310),(1258,999920078253891738),(1259,2271892349728392390540471109287942),(1260,59380205264969),(1261,8389361717),(1262,8389484636),(1263,463922444504809545),(1264,414377900465627161),(1265,414379000178581529),(1266,127005875314838),(1267,91816603738210),(1268,7181492262),(1269,817073675336435017756311044138),(1270,106663500767381),(1271,7584178244),(1272,14094524611),(1273,14832083052),(1274,8389484604),(1275,7181344845),(1276,1724210337328127398455371941068804),(1277,7248076835),(1278,7822248249101296885912),(1279,139104396083420),(1280,139104395952237),(1281,990912328639266911),(1282,117571246064808974679588868),(1283,47833655304200),(1284,59380205199433),(1285,7181492294),(1286,1053968770736341154),(1287,8855491096660711178348),(1288,70730351788226115544768659),(1289,140754468692156),(1290,1044962120432017571),(1291,8781690634857772146851),(1292,53881908928562),(1293,50583374045204),(1294,1153058409375244457),(1295,1121496923871953046),(1296,8080624266071344644251),(1297,7584178270),(1298,14094213283),(1299,50583374045252),(1300,50583239802953),(1301,62129789829161),(1302,68726725238861),(1303,115462412763333),(1304,62129588314185),(1305,59379332751396),(1306,51682885672982),(1307,29140413915156),(1308,56629412667433),(1309,32988905938964),(1310,12684599388),(1311,463922444504834121),(1312,128658297348243),(1313,7584145502),(1314,614091105974102074567610114216),(1315,382835108740366361),(1316,9187518998432739565704),(1317,15905603652),(1318,8389484580),(1319,53880633597993),(1320,59380540547113),(1321,128658297208979),(1322,117112082432069),(1323,7859141737248246145160),(1324,68727060840516),(1325,11216124832961974829088),(1326,68727060914268),(1327,1040453574143418569),(1328,155032951627794),(1329,463918595878494230),(1330,981902380739748003),(1331,7584178212),(1332,60480052453449),(1333,50583642480713),(1334,122060220833990),(1335,2988701340650118127652),(1336,101167352062115),(1337,46734613487686),(1338,8781695141208057520291),(1339,986391685037899923),(1340,959370086870974617),(1341,8781713157805590405283),(1342,6912884786),(1343,623994323835438658393579176004),(1344,1139540462862295221),(1345,1058470720626450586),(1346,68727060938832),(1347,94569476980901),(1348,62129655382057),(1349,2877800174535338754054),(1350,959366237774971033),(1351,12282282007),(1352,1139543212782231701),(1353,128656686538949),(1354,15705358435),(1355,70730351792736862132076698),(1356,120960709206164),(1357,56630956449865),(1358,1153058409979224233),(1359,59380540809289),(1360,9445872498505571590354),(1361,112712626946228),(1362,423386199232225359),(1363,9445872513350320693400),(1364,1153060608599883932),(1365,596758434119163686108693807280),(1366,463922444504735766),(1367,113261980008606),(1368,1153060607526346938),(1369,131957302050973),(1370,127005875265686),(1371,127005942538409),(1372,2190708235604606231257382520061956),(1373,101167352037399),(1374,7382818854),(1375,981901272838471763),(1376,1080980467190964308),(1377,68727060938800),(1378,15168397527),(1379,129205234262179),(1380,7181492318),(1381,1153058407294771353),(1382,999920077314269344),(1383,8389353501),(1384,103366643785893),(1385,8560226109437798326425),(1386,103366643736739),(1387,1080993118420090992),(1388,116560313409685),(1389,1053958868621434964),(1390,129205234262191),(1391,878304192523108507),(1392,51683154124870),(1393,6107619398),(1394,1071985919434211494),(1395,68725651185693),(1396,1067481766225600674),(1397,7822248250201748045976),(1398,129205234262189),(1399,1004420926081917090),(1400,963886874597425235),(1401,122608164495519),(1402,8781492448984833564838),(1403,7416419872882147139732),(1404,8560329699926614810820),(1405,122060489285830),(1406,8560226109437932544153),(1407,1062978720179642575),(1408,1135019818724262044),(1409,1071984270166769859),(1410,508965588677877833),(1411,7859249836836194402440),(1412,1004420374849577106),(1413,15772328131),(1414,9482711950605160300746),(1415,15772303523),(1416,4899495972),(1417,131957099831405),(1418,7248633924),(1419,8633950013894020661316),(1420,126452226678852),(1421,8781713157804248031390),(1422,4169450608248899780682),(1423,139101912670389),(1424,8338932739496235008195),(1425,8892402627248079315142),(1426,9445872493556225515707),(1427,51682885541955),(1428,1071983718196175011),(1429,1076484567500882083),(1430,328789163828871193),(1431,279798025736104218375938424836),(1432,128655075287149),(1433,7822369847941442863256),(1434,8781713157803979694253),(1435,51683154124822),(1436,810737553594581141),(1437,126458199302230),(1438,126458065084500),(1439,50583239802957),(1440,58830784667689),(1441,140754199961753),(1442,140754200355017),(1443,1703910586891928834940339568640004),(1444,12349530135),(1445,70126220951341722899071142),(1446,58830784970802),(1447,62129789599785),(1448,1324114368761503752),(1449,29140413947945),(1450,118209849516185),(1451,255039224581425708654194196484),(1452,999917328870596761),(1453,999917329071923353),(1454,508966138702258217),(1455,8485961683954439651356),(1456,2515296122368746694291070814126084),(1457,596758434229790089760484769832),(1458,14351949740946371952644),(1459,382851601616224292),(1460,1085496718383702214),(1461,50033483989069),(1462,12175328524639866028107),(1463,589329282504779927391449628818),(1464,128657827389637),(1465,851279295821291666),(1466,59378191736873),(1467,60480320806954),(1468,360328106927792153),(1469,1004420378809008279),(1470,46732801359901),(1471,1071986469458256035),(1472,128657222557782),(1473,14160773170),(1474,50583239565331),(1475,981870491076845714),(1476,2751758353),(1477,8634067138824910708890),(1478,1040449725517078678),(1479,8523364151435908800665),(1480,3557138452),(1481,8117553796212875280533),(1482,14499523693536048365572),(1483,117658147291287),(1484,56630553681956),(1485,8892402627248079429833),(1486,46734143701000),(1487,46731190542344),(1488,1080992565509873716),(1489,1080990366486618164),(1490,128654940856372),(1491,14295916630),(1492,6912925775),(1493,968374537346662553),(1494,999919528229396633),(1495,8389492781),(1496,579425459516293085672676081732),(1497,51682885148691),(1498,7600842277073078861864),(1499,230284051237417362433687814148),(1500,1080990368634101844),(1501,927840490963058740),(1502,8389042221),(1503,68726389317673),(1504,499942994246705177),(1505,15168364757),(1506,900763910636969992),(1507,1024045),(1508,98966449619093),(1509,101167352111267),(1510,3557105671),(1511,8781690634857772146863),(1512,990912328639266975),(1513,328801260268757017),(1514,423388398255448090),(1515,15168397459),(1516,128106796474565),(1517,51682885673030),(1518,563012083210625065),(1519,59930027982901),(1520,120960709206212),(1521,990909030104334357),(1522,51682885574723),(1523,50583642480708),(1524,8892402629997261037744),(1525,66498779337643690846019736),(1526,13624737989),(1527,990909030104391880),(1528,60480052076579),(1529,7600932357311963512978),(1530,136905372786872),(1531,495452590168531014),(1532,508953492304863273),(1533,140752253616209),(1534,14942547288632491999256),(1535,200569863221943472370722406404),(1536,5839142919),(1537,140754468643004),(1538,139102651064468),(1539,884741),(1540,3557105681),(1541,7584202769),(1542,52232507220041),(1543,1053934679365287976),(1544,113261912899742),(1545,1747441190875791432),(1546,128658296414302),(1547,62129588052009),(1548,117661368910023),(1549,112163609436357),(1550,8597151129380618559636),(1551,382846105198862361),(1552,1067457028019355804),(1553,954855485818429480),(1554,68726054035529),(1555,68727060693040),(1556,382835107062530056),(1557,382838957232504857),(1558,121510330073178),(1559,139104395952316),(1560,76170850031399920573841494),(1561,810733705035440277),(1562,423388948615307290),(1563,7382720591),(1564,13422329873),(1565,120960574963781),(1566,69521462844087434034585750),(1567,101553901260615070033190937),(1568,8892389116999288766630),(1569,6912958543),(1570,8781695141208057569449),(1571,990910129817362633),(1572,32988905807891),(1573,215510654967824),(1574,127008827916394),(1575,100065961246871),(1576,118211795779677),(1577,28714792440726411429412868),(1578,136901480063142),(1579,5503361059),(1580,1459212463790161989),(1581,1153042464845824152),(1582,54429852540964),(1583,59377654865956),(1584,37782916724511538575179780),(1585,68722698199065),(1586,990909030103613538),(1587,124809335447660),(1588,163830185680935),(1589,4868357723081624321814446793179204),(1590,900819987206938706),(1591,12550774938),(1592,1067456478330593434),(1593,1153054010523590816),(1594,1035941175671111782),(1595,1085495067035615368),(1596,8117553796212875288733),(1597,1085494518957334697),(1598,1153054010657964233),(1599,33536782549012),(1600,1153060608600146101),(1601,31133049908319793159733252),(1602,138554371817629),(1603,959370087072440473),(1604,1121513417821560985),(1605,7181082669),(1606,1153060609002799291),(1607,1724175665335251888982071854546948),(1608,14124447072712326717601454937149063172),(1609,255044061059598023755265261572),(1610,75264229494198190269325506),(1611,616566079173800140566827647142),(1612,59379332751380),(1613,62129655570480),(1614,62125158744100),(1615,140754199847065),(1616,382846104058011668),(1617,1751954682080706564),(1618,118478862735219878479077401),(1619,16980517051),(1620,59380205002793),(1621,6107619350),(1622,563000536661114930),(1623,8892389116449197318345),(1624,3431477241615011430436),(1625,445903097857089556),(1626,71335294362929935181734050),(1627,8781713157805590405295),(1628,3557179437),(1629,1085494518219399370),(1630,47834460561437),(1631,47834460725325),(1632,50583642480660),(1633,102265387180183),(1634,7181320242),(1635,12175256455500821782597),(1636,68726725189709),(1637,8389304397),(1638,981873240057274514),(1639,120410684702882),(1640,990912328840544404),(1641,1139531116543770772),(1642,136901614280841),(1643,1085495067035598984),(1644,986405430476963988),(1645,68727060471853),(1646,85232664893613570408022037),(1647,68726725124165),(1648,68724644552745),(1649,1751961285123244038),(1650,7584178218),(1651,139104932823228),(1652,75264524651094624347521176),(1653,1067465274222354596),(1654,112162871140533),(1655,235230068332643761912354488324),(1656,918837140670292132),(1657,136904701313193),(1658,76170813101875824142565458),(1659,47834259382345),(1660,76171182108818195604684958),(1661,495452590437032015),(1662,129205167055002),(1663,8781695141206178521257),(1664,68725584338964),(1665,68725584339004),(1666,1062978718233223331),(1667,71939794188741749480177819),(1668,954870333856481429),(1669,1139513522209980564),(1670,62129789821002),(1671,106664910143634),(1672,12396716462477425541128),(1673,32988905922595),(1674,139100771754154),(1675,8486326528306989777046),(1676,53881573122067),(1677,999917328870596767),(1678,8781713157805590503619),(1679,124801952571430),(1680,963866537726501010),(1681,120410953146521),(1682,131405465313438),(1683,47834460635158),(1684,139104932954332),(1685,8892393622247847977167),(1686,8560244123836442230920),(1687,131956831895646),(1688,101167351423063),(1689,616563659698662768192737566874),(1690,1135011022027194517),(1691,101167352111273),(1692,113261375897751),(1693,1080962875004944476),(1694,13355507750),(1695,3020234790),(1696,102265051635863),(1697,131953878605933),(1698,102266662354981),(1699,1053963822665654466),(1700,111608819728491),(1701,8781695141208057634991),(1702,70126220762172394527023240),(1703,6936818005325497852002),(1704,155034562297883),(1705,97318457401512),(1706,1080962875004870708),(1707,77380107892411725147373768),(1708,62127574949958),(1709,1053968768722395188),(1710,999917328870793417),(1711,37782879817509839736717316),(1712,88521290481813),(1713,9187550532427431878822),(1714,7637866384454172639403),(1715,119860459299015),(1716,113262181335198),(1717,326710289236912357531213850573547314069650),(1718,14832804012),(1719,819742003801809045),(1720,67103315908305618373640341),(1721,121508518387863),(1722,9335124487216131555484),(1723,1067454278904684692),(1724,16712081609),(1725,1067456477927940244),(1726,9445872488607349317780),(1727,118209782292633),(1728,981888633220063378),(1729,103915929772194),(1730,7859141737248313286809),(1731,968391031027835033),(1732,121510733455532),(1733,8781695141206715383966),(1734,1085494517682479270),(1735,56628406009901),(1736,8670938104025115451543),(1737,103366643785891),(1738,120960574455877),(1739,1139522868595875996),(1740,139101912670395),(1741,959370086870974621),(1742,1139510223138218132),(1743,70428452352197786550681769),(1744,2535531484809706314330612072235012),(1745,1153060609002741941),(1746,1153060609002799285),(1747,846777897163497635),(1748,1053959968133062742),(1749,1153060608667197621),(1750,873799495061938322),(1751,8744675525879773077668),(1752,136904768413865),(1753,136902688039081),(1754,139103993028781),(1755,8781708641010212880551),(1756,71032583247640519694049452),(1757,71032583247640519895376044),(1758,4612095892728226332698),(1759,1040432681274646678),(1760,72846562344937562890952873),(1761,117112082628756),(1762,963885232645791938),(1763,71939646596776409353871518),(1764,328785315336847385),(1765,328785314464317460),(1766,92370051023005),(1767,127008827957394),(1768,72543740459100164370964637),(1769,100617462079657),(1770,12175729348854992699467),(1771,571995401465880107155968999574),(1772,963883581633183830),(1773,103914654646424),(1774,8523364145386782736542),(1775,127005875413161),(1776,1085498917339250839),(1777,1076489519061254295),(1778,8523418197381021769911),(1779,8781690634858913095846),(1780,60453117100285434277314708),(1781,1040449724778561682),(1782,1157547714076623044),(1783,828762948495548566),(1784,7859258839086237155474),(1785,100617059377302),(1786,14905473647703885152288),(1787,563012083211132969),(1788,1058466873409683663),(1789,127008828211346),(1790,6936804533563641110676),(1791,990909028157825110),(1792,999916228553654358),(1793,981902372685652036),(1794,1085498917607686295),(1795,66498779337643682792120370),(1796,140751247286432),(1797,9298194960917522522197),(1798,117659959255191),(1799,102815747006615),(1800,40047740006579721605527324475191238837),(1801,986391134141128853),(1802,230284051237439880431824666628),(1803,1139522868595876012),(1804,1080992565509521460),(1805,9445782426513024032965),(1806,70428452406237131842027683),(1807,1139540462862434491),(1808,1080992567791370308),(1809,8855491115355361476676),(1810,1135039063197188164),(1811,7181205540),(1812,64080005230591513344573586),(1813,39881627104115277797644629952857391263),(1814,1135035757280239652),(1815,9298276037813497200848),(1816,15503868067),(1817,39881627091733459110375692582509830307),(1818,1080992568865243204),(1819,8855473093253559672903),(1820,72544035643031935813140562),(1821,8855491124151589601392),(1822,1121499673456353443),(1823,70730646760470013406888004),(1824,8634112153377687183428),(1825,117661972774995),(1826,72543445338203385420972100),(1827,1080981572541087827),(1828,1135039063196975172),(1829,102265185853589),(1830,131953878605927),(1831,138554573144173),(1832,8338770590665444458659),(1833,128107333345477),(1834,138552223965370),(1835,128107333427397),(1836,131957099831356),(1837,120410684645538),(1838,120410684907682),(1839,8855310942778535272516),(1840,8855491104356890198084),(1841,846776247090618516),(1842,131957100331076),(1843,1135035764393869423),(1844,7896134305687583047835),(1845,1049456374747553989),(1846,8228234263402032414878),(1847,579423041886100376784526074018),(1848,131956831895663),(1849,72544183293560019114901662),(1850,67405731997299143102152851),(1851,8117526774614037086363),(1852,846777347407683748),(1853,9187555037125228961966),(1854,918837140468826260),(1855,9298122900026426097732),(1856,128658296373316),(1857,1071985367463542883),(1858,549711574064378561683344801948),(1859,824258248618221716),(1860,326710289236912357531213850570248712077458),(1861,963886880972832836),(1862,100066832850981),(1863,64080005239605309669081234),(1864,1135024768069632083),(1865,121510733381804),(1866,1080992565644206189),(1867,594282554151345461890183970986),(1868,8892380094404589273257),(1869,589326561757584993423820439710),(1870,8707921672961711890605),(1871,9187564044324349452482),(1872,1053958868621230148),(1873,121510733324482),(1874,8781636581767243186374),(1875,131957100691567),(1876,58828435922985),(1877,990909030104015001),(1878,131957100691550),(1879,9445723878067795476639),(1880,1139532216458059970),(1881,1135006070465699877),(1882,8191340772507579359426),(1883,1049465720864694422),(1884,128655075287108),(1885,127005875363990),(1886,131953610170471),(1887,122608030015637),(1888,990912328102043799),(1889,7600932357863397114002),(1890,8228211743205476442278),(1891,846777897163530409),(1892,1080995317645164703),(1893,927842139760779422),(1894,8670938104025383977143),(1895,8338707537522083545251),(1896,76170222797047272945188932),(1897,8338716544721338269859),(1898,66196474077748240894378134),(1899,9445732885813450178709),(1900,1062978719843958959),(1901,103366241058837),(1902,1035950523265114306),(1903,128658297012335),(1904,51131317616669),(1905,481941791554854985),(1906,100616455266453),(1907,120960977658058),(1908,927842140230459543),(1909,102266662002749),(1910,102266662002780),(1911,75263454537274165730443410),(1912,68727060938793),(1913,75264229444655294423949468),(1914,113811936993429),(1915,623993115020407608343157817530),(1916,71335220526406349807435962),(1917,66499000698574775524999317),(1918,127005942538415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2422355,get4 s2422355 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2422355 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dd477b85c31df5 0x73477c847f1d46 0x2240428cf89def 0x11fc3b64ef9810e) (w 0x3b06760810e8edb 0x73477b8eb11a51 0x17cc76c865e839b 0x39ca758cd050112)) (q (w 0x522accb6f0ab2 0x396c1214e519ca2 0x52c2a384fa9def 0x19647528c6a9dff) (w 0xd4c2e98ef91a0a 0x2a047298e57095a 0x31ae0e6831f1dfe 0x127c0dd84950de5))) (q (q (w 0x289c23585950a1e 0x1d143cb87cf0ade 0x2d8c3e587810e86 0x3a9476544959a0a) (w 0x158417786750362 0x3b123a1ceff09f6 0x3b9c3a184f10126 0x3b1675c88908e87)) (q (w 0x3b1474787431a1d 0x79c7624743895a 0x1e5a687c0151ca2 0x1514687878d1632) (w 0x3bfc256874309ee 0x395c24a80751ca6 0x3bfc63583730b9a 0x12b41ba83fb1dce)))) (q (q (q (w 0x73414f831f1502 0xb1c762474386a6 0x27c0d382f10562 0xb4c7604d0f8396) (w 0x3b14765cec3059e 0x161c27b81ad0a8a 0x125468787430d3a 0x3b9c77f8c6b0b9a)) (q (w 0xc7c256829f06a6 0x1dc0e68a8106e6 0x29fa24ac37507f6 0x1d0e0438089010a) (w 0x29fe00a81e71ca1 0x1eea635cac911ad 0x2bfc68280411d96 0xc7c77f8ee7095a))) (q (q (w 0x13c434f4aff839a 0x160400a823905f2 0x386c2a28e611a1f 0x2bfc2df83530db6) (w 0x2a0418f84ad1dfe 0x12561b98495039a 0x16ea57fc1b30b31 0x197417c8ec58356)) (q (w 0x1604046808b0296 0x38d44f3827c9d97 0x33e411c82971d4e 0x341454a86591d4a) (w 0x12b45408eff1df2 0x12542e485cf0b86 0xdcc72b8e5300ee 0x73418f835306ea))))) (q (q (q (q (w 0x540ed8e50852f 0x38d62bb8ee2892b 0x235c46388dd1162 0xa5e4e682969dc7) (w 0x1e417882331df1 0x17441b789cd99da 0x2b22780c0e101d2 0x1e3473787810a72)) (q (w 0x1e417882370466 0x384074836f19da 0x87a781c47f095e 0x76c14782f10566) (w 0x3c160e280150472 0x21c3dd82d11381 0x3ad45e885451e0a 0x3c0c5f685d700a6))) (q (q (w 0x12bc07088111e02 0x8cc73049c188fe 0x33b403c82f1046e 0x384074835306de) (w 0x3942780c47f095e 0x3c0e2c081c503be 0x27bc3c68c4d0be5 0x1e2c3cb801f04a2)) (q (w 0x3ad45e885451e06 0xd4c7808bed0bb2 0x270423f84af01c2 0x9460e682971502) (w 0x3adc3dd85451a1d 0x3ad45e88ee71d82 0x270412885bf17da 0x38440881cd1502)))) (q (q (q (w 0x94614b847f095e 0x27061b785c91399 0x38ec13f8ea70cd1 0x175472781ad043e) (w 0xacc62d86d90d3e 0x5411c82f1056e 0x27360298a811a0a 0x273477c86d918b5)) (q (w 0x2f4477384170a8a 0x27045f683711d6a 0x11fc40881cd1502 0x9443ba80e101d2) (w 0x397c62649c1852e 0x27042de869f1c62 0x9441a9877501c2 0x39f2128c29708fe))) (q (q (w 0x36244e0cced15a2 0xa5c128841d0952 0x8fc17c4251839a 0x125634e8494852f) (w 0x39442b086751d49 0x1a741798ad509e2 0xbbc27d49cd9dfe 0x1a742d5844b0362)) (q (w 0x11341778e1c8b57 0x16ae2d5869d09f6 0x39ca568c63b11c1 0x343e0438089010a) (w 0x3b2c2ac85451c5d 0x3876246869d1a1e 0x7c3b9860f16e9 0x387468287890f2e)))))) (q (q (q (q (q (w 0x395c24681cd06a6 0x7442df8e53063e 0x1dc12883730b8e 0x16aa70ec47f06ea) (w 0x1a7468785590a8a 0x333a2acceff091a 0x15646828041063a 0x171c0e88e1d0d96)) (q (w 0x12340e682510b7e 0x394c18f8e5706e6 0x156623f837500ee 0x8e40ed821504f9) (w 0x3bfc7528cf9092a 0x174c77c8eb10cb2 0x395c246869d039a 0x156423f8e53063e))) (q (q (w 0x1e2452787728b57 0xdcc2e6848d06a6 0xc8c4e64ccf88fe 0x3876759886a939b) (w 0x395c54a89cd199d 0x74403a8e53063e 0x1dc12883730b9a 0x15642d5847f06ea)) (q (w 0x25bc2b049cd839a 0x27342f98b0d0c6e 0xc7c72b869d0b56 0x83413e45ab88fe) (w 0x125400a87dd042a 0x398432c8eff1d4a 0x395c246825106a6 0x73423f8e53063e)))) (q (q (q (w 0x1a7475885590ba6 0x156423f831f091a 0x3aa43c64215839a 0x8522acc7890ee6) (w 0x8560e685ab194e 0x39422d5c5c306e5 0xbcc56a84f11c66 0xc8c179814b0d3a)) (q (w 0x395c24681cd1df2 0x172403a8e53063e 0x9441b985cf03a2 0x8542d5837500ee) (w 0x85610a8d2908fe 0x524e6c2330361 0x16047288b0d83d2 0x7447308545199f))) (q (q (w 0x171c2568bd109ee 0xdd41b9831f00ee 0x8540e6825106a6 0x38ce1a98e6086e7) (w 0x38ee223844b0b75 0x2e2c0a68e311c65 0xdce10a81cd06e6 0x12b471883530ab1)) (q (w 0xdcc2df85c117da 0xdce10a81cd04a2 0xdcc2be82150d3d 0x36e418986ca86e7) (w 0x29122acc215039a 0xbe2522c5bf0b82 0x51403c4e338296 0x394e27b84f90822))))) (q (q (q (q (w 0x12b43c08ac90f19 0x734737853916e2 0x214272fc373042a 0x3914750883113de) (w 0x38667068e19025e 0xc4c54a83531c91 0x3916729823305e2 0xbc411c85450029)) (q (w 0x389472c82fb1c93 0x65c70c4e6186a6 0x383413e821d026a 0x150c00a8e6903b6) (w 0x3be00c80ef0a8a 0x77416382190361 0x174c1a980ee843b 0xbbc17d83c70cb2))) (q (q (w 0x3984189807906de 0x13f40a285d117a2 0xdcc72f8e4516e2 0x1b2c0e6821504a2) (w 0x39145b88bd11cc2 0xdcc0e68e5f042a 0x38fc70e859481df 0xbc41898e0d952a)) (q (w 0x3ad472985cd0466 0x397c10a825106a6 0x38660778373039a 0x9441b983531c19) (w 0x39160a283229c1b 0x85470c8b7109fa 0x3a6403b8251039a 0x397c72480ef1c1a)))) (q (q (q (w 0x73470c8b7117a2 0x190c4334e0d842a 0x356c2ca81bd10ca 0x383270cca950da2) (w 0x3be07781cd194e 0x1e243c08a390ee5 0x244c59580149c1b 0x1f341348e0d0b0a)) (q (w 0xfc41b9835305e2 0x8dc27c814b09ee 0x3bc0e682151b72 0x161477c4e5f84a2) (w 0x52c3e682691ad6 0x397c74c82f1046e 0x156420883f1046e 0x73427b84f91b72))) (q (q (w 0x35ae0778373042a 0x17e272fc187017d 0x17ca730c4fd05de 0x290c00f4e699366) (w 0x397c73a4e738f02 0x8f403c81751ce6 0xa5c29c82f9046e 0xbca72fce6109e6)) (q (w 0x14e47348e7389e6 0x39a66b580ef039a 0x5345b18a4f0f11 0xbc41798af30be2) (w 0x9441a98e690ada 0x17c66b580ef039a 0xfc3ddc2cf0f75 0x3a862568b638082))))))) (q (q (q (q (q (q (w 0x2b1c2f88e990822 0x39d22f8c0ef039a 0x8f42f78e0d0292 0xc7c73084f305f2) (w 0x2a0a0a4c3531cc2 0x52475085ef89e6 0x341427982968293 0x85412881489507)) (q (w 0x3bc6b58a8306e6 0x17da0a4c5f1039a 0x104427e82ef1366 0x8542f881491d32) (w 0x7340778d6b0a72 0x1b2c25687428293 0x2a0c1a98e690bde 0x5240e680ef1ad6))) (q (q (w 0x104472f45f186e6 0x197c2fb47439cc2 0x13f4043808905de 0x17c43a185ef095a) (w 0x7346b58a830292 0x3be0778373042a 0x8545e882cf1821 0x224043803f0082)) (q (w 0x7342e48bed095a 0x734563814981de 0x12b44858ef886e7 0x73456382151ce6) (w 0x39ec5f6437386e6 0xdcc5768db88be3 0xdce10a81cd0d96 0x73410a85ef0d3d)))) (q (q (q (w 0x26ce2be8ef88e87 0x8543a184ad1cc2 0x5241b981cd1506 0x3bc69481cd1506) (w 0x17c44d985f48293 0x104474f83f1010e 0x16146678e888be3 0x3a7c1f881cd0be2)) (q (w 0x52c17782690822 0x13dc27c8db90ab2 0x7341b981490f9a 0x28320a4c0ef042a) (w 0x6bc34f43738b7a 0x2c5a2acc37305e2 0x1e343cb801f0c02 0x17c65b884ad06a6))) (q (q (w 0x2dc45e885591c92 0x39bc6c98e528ab3 0x8540e686cb0ab2 0x17c22acc14901de) (w 0x2c0474f437386e6 0x15645b884fd028a 0x734128821501de 0x38c429c8ead0292)) (q (w 0x854077814906e6 0xdce0778d29039a 0x3b942f8ce591121 0x12bc34f8b73035a) (w 0x10441898e9f063e 0x1f3427b8e6f1ca6 0x5242ac82fb06e6 0x3bc10a81cd04a2))))) (q (q (q (q (w 0x222c321888c81df 0x78413e41498da2 0x3bc1a28080842b 0x2234511888e81df) (w 0xdce139826e84a3 0x1566365836d1b2d 0x1d0e43981bd10bd 0x158a3c6cedf0da1)) (q (w 0x15c446e46838d06 0x22e401088509367 0x2a0e456886710f6 0x2c5e58a8b7510cd) (w 0x21ea5b9cebd1121 0x5a58bcb17162a 0x19725e8c5450a8e 0x28ac4354d6b8896))) (q (q (w 0x383616d8ec09b2f 0x2f42724cea301dd 0xd1407784e91db2 0x145c0774e539c92) (w 0x398631b896e9cbf 0x39245e8828d0d1e 0x147403c85530aaa 0x150c71180ef083a)) (q (w 0x394c077850106a6 0x9dc1b945539cbe 0x22e460b887286e7 0x17241bb4e4990be) (w 0x39a62e183769ca7 0x39be021803f09ad 0x39ce343828d1d35 0x22e273ac45d1d49)))) (q (q (q (w 0x2bd400b4e7b944e 0x13fc0a58e731cea 0x276c43d4e738916 0x2bd61468af49d13) (w 0x31ba74ccced1ddd 0x1adc73f4e9b89da 0xdce1b981f09d3f 0x3a86046817f0831)) (q (w 0x107472f84bf1589 0x390473f4ea381de 0x221451388869d53 0x3acc16982c69d67) (w 0x39cc33a8569032e 0x33b4178825d06e6 0x2f6428083531d52 0x13fc0a5801d1cae))) (q (q (w 0x154c28e80791d3a 0x12fc18f83750916 0x10741bb85cd1d46 0x3a021b9ce5f01de) (w 0xd4c74e83731c9e 0x147403c831f097e 0xdce077841d1cbe 0xd4c1b98e851d15)) (q (w 0x147418f8bd90a02 0x397c1ba848b0aa6 0x23021b9c0ef083a 0xdca33ac8b7144e) (w 0x1aca1b9c0ef0a36 0x147403c8e9d1c9e 0x16fc24584cf1cfe 0xc7c25f837706ea)))))) (q (q (q (q (q (w 0xdcc2a9850106a6 0x397c077841d17b2 0xddc2df8e2286eb 0x253c280851706a6) (w 0x5b46a0801b029e 0x2f64245834109fe 0x1b6c2b44377883a 0xddc52285171cae)) (q (w 0x13fc0b6814f02fa 0x73400d848b0682 0xdcc2a980ef06ea 0x13fa0a7c0ef0a36) (w 0x5b624580170296 0x3bc20e85171cd1 0xc8a077c373029e 0x145c255414f84d2))) (q (q (w 0xd0628c8e92839b 0xd021bac64f196d 0x5343e6837798de 0x154e1ea84f6897f) (w 0x13dc0a283e700f1 0x2916245894f89f2 0x5265bc39306a1 0x350617c827d0296)) (q (w 0x397e4588383118d 0x222a4eacd8913a9 0x39a6368888f0c7a 0x17ae27d85eb05ed) (w 0x39ce23f85171021 0x3a5a73fc1ab1969 0x32d665a8e7f03ce 0x167a472c47f11c9)))) (q (q (q (w 0x3ec01f45798af2 0x12142a184d09cff 0x2342a38a9689a3 0x23544f488d89d03) (w 0x4241c980429d0b 0x10cc375822a9d17 0x9540cd891d0bc2 0x27744fa83310812)) (q (w 0x1b3c30289e91416 0x222c4488e3f149a 0x1bae54a8149111a 0x19f428085391c35) (w 0xd4c1b98ea91c32 0x352427b4e198bae 0x21e26a4c9dd0a02 0x1264157491b9236))) (q (q (w 0x38fc18081bd1d27 0x21ec43388b91d12 0xe5c7614e97952a 0xbb4520834b0216) (w 0x348c34f896d099e 0xf2a74ec4850a86 0xb1c16782ed0252 0x27a450581d306f2)) (q (w 0x175c2328e9d1c32 0x3a5c48d84db0dd6 0x14e423f8d488dd7 0x1bac48d86430da2) (w 0xd4c5f182ae9237 0x38fc18081bd0a02 0x246c43d88671d12 0x1bae54a86eb08fe))))) (q (q (q (q (w 0xcc463483dd1229 0x165430387310e7e 0x32a4219891b9896 0x27a45058e1d1916) (w 0x21ac6358e6710fe 0x1bac41d88d711ba 0x2932375ca9509b6 0x10cc2a04c6b837a)) (q (w 0x38fe368859f1c33 0xd9a74bc3410ac1 0x167c62583310e9a 0x6f448d4e9d8da2) (w 0x322c2198c091952 0x34401581d69237 0x1f44fb86f30e56 0x246c405885f0dfe))) (q (q (w 0x246e21980391916 0x177c2f2860918d1 0x179639e800707ba 0x1cc439f8b950d36) (w 0x312c5f889f71d47 0x246c407885710e6 0xe454a84db131a 0x190c3688a0b0866)) (q (w 0x3bc255491b93d2 0x11fc2908aa10cfa 0x1bac36885391236 0x59c0cb491b8c86) (w 0x245a759c17d1d53 0x148466886cb0182 0x246c653889a9d6b 0x2e5468c491b8dd6)))) (q (q (q (w 0x1b442198c4b16ae 0xd745f8859f0b42 0xb268cc1bd0b2a 0x187402f8d8f0536) (w 0x346432386ff0eee 0x16541ae8ca90816 0x3ad445c802d837a 0x32a40de85fd01de)) (q (w 0x1f04469887b10ce 0x1abc48d882f0ff6 0x1bae54a86630dd6 0x3a7248dce110955) (w 0x207c58c89dd0812 0x179268cc643117a 0x3a8a2f2c73f0e62 0x353c40b4d8f8072))) (q (q (w 0x20ec196860505f6 0x363c47780970132 0x27dc01c829f09b6 0x10cc4c681d50c86) (w 0x12e419d838a9b1f 0x8ac5bb433b8866 0xcec34d85e500c6 0x312c38187310eae)) (q (w 0x2dde21980390bcb 0x136c5bb8d491075 0x363c68c847f0a72 0x2af40ea86d1053e) (w 0x17925bbca0b0c86 0x10cc0ea80390c86 0xb4c0908bfc8bcb 0x342c15d87470182)))))))) (q (q (q (q (q (q (q (w 0x6cc17d830b102e 0x2644098b89065a 0x15c04b805b012a 0x2ddc35785e500b2) (w 0x136c55e86d11416 0x2a541d78643053e 0x10240b28c528617 0x27744fa8a0b04aa)) (q (w 0x21ac2f2ca4d1632 0x1a6a3a3c80b0f3a 0x1d5c0eb833b0346 0x10cc03e87030e56) (w 0xcee3218abd1416 0x1d1c5bbcca710b5 0x175c321830b0da2 0x10bc663430b8dd6))) (q (q (w 0x1d1c11585e28e8f 0x1bec03287330ec2 0x9540da840902ca 0x293458c89dd13ea) (w 0x2ff630287bd1056 0x346628d86d71b49 0x136c5fe8d8f91ae 0x59425d4bfd952a)) (q (w 0x27d40dd84090977 0x20ac5268b1913ba 0x2ff46c787bd0fee 0xc2e375830b10ca) (w 0x314c1b2850d1cf5 0x20bc367859f1c7e 0x2ff645c87c10ff6 0x363e1b286190b21)))) (q (q (q (w 0x2efc26d882d17f9 0x32f435b4bfd9172 0x23bc37a8e118a1e 0x11fc28b891a9c7f) (w 0x237429c886717fa 0x1bac54a85d71a32 0x1c0248dc30b11a6 0x2efc6c78bfd905a)) (q (w 0x263c3e087fb105e 0x2a1a68cc8b911ba 0x5347478a8784ba 0x223468a895d028a) (w 0x2a5468c889d0622 0xdca68cc86711a6 0x732525c3531496 0x39ee52581cd88fe))) (q (q (w 0x1bac185891b1a32 0xc243c9430b952a 0x1e4e1f584228dd7 0x3a7204ec51b0139) (w 0x207c67085950d9e 0x15bc1d788730e86 0x346671f85409237 0x3462747cc09101d)) (q (w 0x2af42cf80390866 0x15bc6c7898d0d9e 0x3a7626d8bbf1a33 0x3a8e01d80390b45) (w 0x22f248dce9d1235 0x3a3c48d887f005a 0x3a8c4c685db0cc6 0x7ec770491b8ade))))) (q (q (q (q (w 0xd9c18289451d3e 0x207c5df898d18a6 0x186466f897e9d3f 0x12dc1c38e9e99bf) (w 0x10cc62585410e9a 0x3a8c3678abd0b3e 0xebc26d881f0ade 0x20343a2474d99be)) (q (w 0xbcc11b814d0682 0x205c17d82f1158e 0x3a7e04c8097065a 0xfac75ac5190845) (w 0x8dc03c4eb78c42 0x1d3674e874c9d97 0xb0274ec40d0b21 0xbcc11b81cb0cb6))) (q (q (w 0x228c67682f1158e 0x3adc74f874d1db3 0x14e41858a4b1236 0x1d362eb84650ade) (w 0xe4c0848b1b1cdd 0x121457d84d3072e 0x1f862c187e09237 0x3a5a58dc0f10235)) (q (w 0x381448d86230cfa 0x246e232896d0216 0x136c702cbc71a31 0x1d34435885f1016) (w 0xd9428686748e9b 0x230429f8e3f116e 0x22dc3de87f71056 0x246c4454675978e)))) (q (q (q (w 0x3ada33ac5390cea 0x235a48dc62101de 0xc2c2eb874d0cea 0x2ff233ac30b013a) (w 0xb443f474d99be 0x263c3a6802d9db2 0x15bc751898d0bb6 0x119448d86631db3)) (q (w 0xb65df802c9dbf 0x246c2ed86631dbe 0x15bc751898d08ca 0x53448187ca9dbf) (w 0x1e45bf8c6f046e 0x23bc37a815511f6 0x2efc368898f0c6e 0x3b7c45e889519be))) (q (q (w 0x3a8c4c684651236 0x5147654edf8ade 0x33b4780c2f305e2 0x19d474f8ede9e07) (w 0x3b6274fc30b0bae 0x3a8c4c685db005a 0x341c637402d8ade 0x55447d8079046e)) (q (w 0x1b4431b88ef0dea 0x225466f8bbf1752 0x198c01688bd1166 0xb62b78ea3131a) (w 0x824235859d0da1 0x25404c881f1046 0x19d474f8543005a 0xc2c2eb84651236)))))) (q (q (q (q (q (w 0x191c5e3874c805b 0x202c3eb879d0da2 0x19d4016886b10be 0x167658f86ca805b) (w 0x19d67808db51c2d 0x2ed2683c4270b3d 0x2740164bb58026 0x3a4c2ca402d8616)) (q (w 0x1adc43c8bdf037a 0x3c0417d8ced0d6a 0x385e46b88b71136 0x27470b84611235) (w 0xc2c2eb802d10ca 0xdbc28f8422805b 0x118631083eb08c2 0x82a48dc0ef0399))) (q (q (w 0x246c0164e178096 0x15ac0b787749d27 0x19f433f88fb1b12 0xc2c0168e930c46) (w 0x160c1f98cb6805b 0xc2e6c48dba82df 0xe2632383890b3d 0x244a47fc29b11fd)) (q (w 0x33b417949138b0a 0x8dc0e4826e996f 0x1e5c70287ca9b77 0xa446dd4e058e8a) (w 0x118c75b4dbb861a 0x3a7e0778f031d27 0x6cc0e1892b0f15 0x28f4137c26f14ee)))) (q (q (q (w 0x29dc4ed887294ef 0x12420383ba9d6f 0x30ac37686f31db3 0x1a645b2890116fa) (w 0x9bc0db849b05f6 0x22f443f892b06c6 0x1f24401883b1162 0x140475b824703f2)) (q (w 0x52137c2371206 0x2af275bc58506ea 0x2dfc0d8863703a6 0x1f3470285850386) (w 0x8dc148890304de 0x9be2b7853909b6 0x2ef466f895f1c7d 0x1d143cb87cb0f9e))) (q (q (w 0x263475182970f12 0x36e40a28469090a 0xd0403c880d0f9a 0x17342b78e9f04de) (w 0x3bc7498539005a 0x126c34a8a7684df 0x1f3e11b89030a02 0x161476781dd1115)) (q (w 0x240c3e787cd0f02 0x235c1b182370522 0x1e023e7c8b71156 0x20343e68145052e) (w 0x9bc3e7834100f2 0x14e401685cd1d26 0xdd40b6426f81de 0xdd62c183f31a56))))) (q (q (q (q (w 0x1b3c2cf89a11c31 0x1e2c3a287cf8ade 0x52c75b87810066 0x145c4a68df90f9a) (w 0x14e41ba85cd09b6 0xce016826f08fe 0xd042f581710acd 0x2a7c45e426f828a)) (q (w 0x17aa1bac8d71162 0x1acc35a850105f6 0xc2c0a283750bfa 0xcc2fe862311f6) (w 0xce29c802d0b9a 0x224c1b18c391a31 0x91c26d889b112a 0xb42e680331146))) (q (q (w 0x39bc07e84d28617 0x1e0602483ba8e8b 0x128c30e80cf1db1 0x2d9448087790dda) (w 0x6dc238846f0dca 0x15bc1b1892b0936 0x235c45888bd10fe 0x39da237c7c91006)) (q (w 0x145c4a6880d0282 0x14e4185847f00ee 0x95c68c41418066 0x15bc2ca897f0617) (w 0x225440b889b06c6 0x11c62e684db1126 0xb2480c2410df5 0x3342238c03308e2)))) (q (q (q (w 0x275427b83eb0cb6 0x228a481c47f1b12 0xcc29c890308e2 0x3a5a019c14101de) (w 0x188c33f867d0a72 0x2e5412040338066 0x5060cd8c531896 0x1792238c6051139)) (q (w 0x22dc45c881f0f62 0x24ac18589d89207 0x136c41788d3115a 0x206c2f288aa8617) (w 0xc2c3028c0713b2 0x18240a0430b9206 0x282c495836313ee 0x22c445e837513d2))) (q (q (w 0x200c41d88d711ba 0xb42e6830b0f92 0x1f3a0a0c033152a 0x22b43fd882f09b6) (w 0x357c455430b91a6 0x190c322882b0fee 0x14e43028d49180e 0xc2e2e6830b08fe)) (q (w 0xb22f2c30d1d8d 0x5060a080330616 0x250c4f581a103ad 0x312c1be87030e7e) (w 0xc2e4f48a0b0866 0x235c46e88b11cce 0x136c0a088031076 0x2a5401685cd03f2))))))) (q (q (q (q (q (q (w 0x188c6dd40338066 0x126c06889f88283 0x186c3a647cf8946 0x18840778e929207) (w 0x224a4fccf0313ab 0x29de4fc802d0b9a 0x1ea43f188170e99 0x15bc4ec861b112a)) (q (w 0x27e4019898f112a 0x240c4ec4a7794ee 0x27e453b889a9207 0x1d324fcc9f91146) (w 0x206c3f387ad177a 0x127a53bc8a510e2 0x95c3a64a9f854a 0xd8c49589d91872))) (q (q (w 0x37d25bfc98d0ade 0x2edc68cc07d02be 0x34ae5de830113b6 0x3a8c5bf881f10e6) (w 0x337c4c78a77131a 0x17340fc866309b6 0x2d944804a778ade 0x103430e87770ef6)) (q (w 0x24ac0df81b708de 0x22f41ba887f06c6 0x1f24401883b1162 0x7e4331856f14ee) (w 0x1ca21bac5db0b9a 0x29ca237cc250d2a 0x19243bbc4350856 0x1b4423786f30efe)))) (q (q (q (w 0x235c43c8bbd0dd6 0x20ac3de88ab116e 0x173433189f906ea 0xdd62ed8033005a) (w 0x23ea3bfc47f0955 0x24061b98bed18f2 0x25441183830771 0x24043bf49f98136)) (q (w 0xb42e6847f0a2e 0x2fb40e6490186ea 0x39ea53bc5171dce 0x24041ba889b0ade) (w 0x22b448188b886eb 0x190c41787fb0f82 0x240654a86d1131e 0x22da481ce670da1))) (q (q (w 0x240445588d30dbe 0x1ad236fc903152a 0x186c2c9890184aa 0x173453b86de9207) (w 0x1b7e1ba8033005a 0x230a53bcac91159 0x57c52d4b7f9592 0x356c744830118f3)) (q (w 0x23bc168873b0dea 0x74c44682cd00fa 0x240c4fc8a0b130e 0xdc66f8bf7131a) (w 0x2dfc1c18aad01e2 0x2a540fc8a77131e 0x277425d89f494ef 0x22ac4698c251206))))) (q (q (q (q (w 0x29dc41587f70f7a 0xdd436f8ee3152a 0x198c01685cd0066 0xdd636b8aa08067) (w 0x1e0204ec09d0065 0xd8c61c44bb8dde 0x1bbe185881f0dbf 0x224c3c0cca70065)) (q (w 0x276253bc02d0b9a 0x280654a88b91402 0x146c500847f06e9 0xdd653b809d0066) (w 0x190c75186ef1591 0x26419646ef89b6 0x2b241858a01812e 0x19f436582fb1d46))) (q (q (w 0x190c377847f1542 0x7e426d8a7706ea 0x1734019851b152a 0x1e0444d809d005a) (w 0x329c29c878c805b 0xb604e8033005a 0x1a6a019c01901d9 0x193c59a409d96ce)) (q (w 0x11ac442430b91f6 0x5ac5c58cd086eb 0x1ac36187c31522 0x13ea33ec5210f8e) (w 0xdca377c4f71442 0x2a4436143739aee 0x23141d888c68f03 0x22ec1d888bc9443)))) (q (q (q (w 0x146422f856094ef 0x253c3e68ef8966b 0x253e0e481c50682 0x12fc179814501d9) (w 0x33b46788e7d05ba 0x2d9e242894f166a 0x286c67681c91db5 0x2dfe28085190682)) (q (w 0x8fc7148e130581 0x1f344068ef9038a 0xbcc0a28e289717 0x2e2c72785930366) (w 0x117c7174b8b8f9a 0x28845bf8b8b19da 0x174436d8a7716ce 0x2d9e2b7802d0ba6))) (q (q (w 0xf0c2688cc309f1 0x134624285650ac2 0xb45bfce4d1145 0x33b47144b6796ce) (w 0x253c27c8b35028a 0x19b24a7c7cd090a 0x257c35a8c61064a 0x1ef441588c108d6)) (q (w 0x134259ac60f116e 0x26542808b35129e 0x174c5b388d511ae 0xb436d85d1075e) (w 0x253e1d88d3a89a3 0x18f44c58e190da1 0x3a8c4a788e11076 0x2d9e25b856f09b6)))))) (q (q (q (q (q (w 0x20ec43f829911fd 0x3a8c2b7894f0d36 0xa41b2835d1436 0x2d9c510846b144e) (w 0x15bc2808341048e 0x253e1e18afa91ff 0x174447f86db0ac2 0x20cc5fe48ff805a)) (q (w 0x26341d88cdf1206 0x33ba57dc56f1d46 0x315c14d86d1070e 0x20ec43f863d1316) (w 0x11ac34d8afb11c2 0x15bc1c48ea3131a 0xb453b88ff1442 0x23dc43c48ff89a2))) (q (q (w 0x23fc57dc8d511ae 0x1d32268c02d09a2 0x18f441988e11206 0xe244c6856f0da2) (w 0x15bc53b8a211d46 0x235459a88d68e9b 0x134429c85430e9a 0x134601685d1075e)) (q (w 0x1d3628b8e1b0399 0x12ac07483c518b5 0x145c23f8e730eea 0x191c66f8d2a91ff) (w 0x1f143ff887d0da2 0x238259ac3b11066 0x136c59a8b679486 0x23fc57d849103f2)))) (q (q (q (w 0x174c268874d0a72 0x134601686db0ba2 0x6c23a6c5850361 0x68c37348ff847e) (w 0x12346d646e78d36 0x1dc42894afb8916 0x16525c5c065166b 0xdcc6c44bf7854a)) (q (w 0x11fc40880e711ca 0x30e66bb8d8886e7 0x1b42661c33b1591 0x1ffc46a88d90676) (w 0x1e4a19dcea71066 0x2c7c35e879388be 0x2bda668c51b1902 0x2bde16e80e3032a))) (q (q (w 0x1ecc0778cd10d95 0x1d433a4cd18a36 0xc6473c88808ceb 0x6cc494889a9a57) (w 0x16742fe86751a56 0x134428d8cd100ea 0x19d601685d30ba2 0x2204714814d05e5)) (q (w 0x2acc2c981b31cf2 0x34ae54a86cb0bfa 0x227429c85531a19 0x22043c682d115f6) (w 0x3a9c19d8d2b0622 0x174c0fc8675152a 0x146c01685d1075e 0x2a54525455389a2))))) (q (q (q (q (w 0x1dd40e680e919a2 0x134401685d10aa6 0x19d628d84d08aa7 0x286a57dc7b30d95) (w 0x231445d83651716 0x5ec2a180c101ca 0x20cc26d81450bd6 0x227c0ca81550f8a)) (q (w 0x17f42c9897f037e 0x21f42b78afb0d96 0x25d22f5c6af11aa 0x25d62b7863d1496) (w 0x25d2668c0751e01 0x34ae31e8667089e 0x34aa6a4c0e50ee9 0xb42e885d3009e))) (q (q (w 0x33446bbc89b1abf 0x17ac57d86cb0bfa 0x19d42a984d1005a 0x1e4c6cc889e8bd7) (w 0x33443d7889e99a3 0x174446a856f1496 0x17ac33a84d1005a 0x36e616b88809b5b)) (q (w 0x9a44c281d3043e 0x36e409b4dbb84ca 0x36ec18d819502ea 0x3bc3c98d991136) (w 0x174c027855309a2 0x17446d685eb0cea 0x1ebc6bb4db9805a 0x17ac2688db90bfa)))) (q (q (q (w 0x99410f45eb9b5a 0x146c3654d7784d2 0x357c19d4dad89a2 0x7e41d785eb152a) (w 0x17f401685d10ba6 0x1d8c3ad8cc69b73 0x100c21484530bbe 0x36ee4f786670da2)) (q (w 0x36b42fe8db911a6 0x2a5419d8ea709b6 0x7e42e883af0bd6 0x22726d6c02d0ba6) (w 0x17fc4ba845f1b32 0xcec02784d11abe 0x7e41d785eb152a 0xb42e88dad0ba6))) (q (q (w 0x234c2ff8dba92eb 0xcec75384db12ea 0x17441d785eb152a 0x17ae01685d303f2) (w 0x343451183d51405 0x14946cc86c492eb 0x3aa44a785628a4b 0x1e4c2a18e2b09f2)) (q (w 0x17ac077848502de 0x5be01685d10cea 0x225c72183890dcd 0x334431e89851816) (w 0x73475186cb1b32 0x19d40b787930ade 0x174c0fc84d101de 0x226a0b7c02d0ba2))))))))) (q (q (q (q (q (q (q (q (w 0x5bc28d87931c3e 0x3bc268802d0ba2 0x1b9e661885082df 0x24423c9ccc31171) (w 0x247c4c287890452 0x25d434e848b091a 0x21ec2ff85930366 0x33bc60a478990fa)) (q (w 0x31243c9883106ba 0x262c4c286e71a26 0x3a9c4c68c0b1d46 0x1e2436582fb0676) (w 0x1b9e75383af039a 0x1d7a19dc3af0675 0x1a6c66383330536 0x10a40db84691a1a))) (q (q (w 0x164c36889750806 0x234c2ff89ef0cce 0x1fdc3de88d510f2 0x2a5475386750dce) (w 0x174426d80ef02de 0x134401685d303f2 0x2ffa0b7c5eb0aa6 0xd941278675884e)) (q (w 0x25fc33486671316 0x34aa373c56f0b26 0x1b9c43981cd078e 0x2e8c3d0880f075e) (w 0x2cd45c243c790fa 0x1b9e1b282b900ca 0x25fc0e681bf1176 0x1f143ff8a4b1252)))) (q (q (q (w 0x15bc35784db1066 0x6fc20186748ebf 0x25fc60586671316 0x19d631e898d1252) (w 0x5541e383af0ebe 0x154c0b785fd0f66 0xf1e01685d109a2 0xcea3afc56f0f11)) (q (w 0x1bfc3b1433b8ade 0x3a8c4c5842708a6 0x19d402b80610cce 0x17f40fc833b0ade) (w 0x146c1e38ea70ebe 0x154c2e983af02de 0xcee01685d109a2 0x164c2c881bf0dcd))) (q (q (w 0x1a5434b8814878f 0x1a7a1e3c0cf078e 0xf1c45b847f18ce 0x20ac2fe86af09b6) (w 0x21e442787bd0fee 0x17ac28d87b302aa 0x134419d816f0aa6 0x331c39f875c878f)) (q (w 0x3434511840312e2 0x3a9c46985910cce 0x1fdc46a83c7152a 0x136c0b785fd0676) (w 0x1ebc363402d805a 0x34320b7c7b30a4e 0x1a645be433b87aa 0x134606482b8878f))))) (q (q (q (q (w 0xab45b2858f093d 0x149e30886f30056 0x1f822a9c0fd007d 0x104c27f45eb8916) (w 0x19d60be8e4a8827 0x1b9e03a84210ddd 0x1aca377ce2d11c1 0x97c190475f9a86)) (q (w 0xfc43ec47898f6e 0x1f662bb8b1c8f27 0x224c44b8b051139 0x39e23f0c89b113e) (w 0x15bc43c48158392 0x253e2048e9c9223 0x13424bac16b00f1 0x35cc27f44d181a2))) (q (q (w 0x190c456498d89ee 0x133c03f898c9407 0x12ba4c6c48512da 0x145c4a686830cea) (w 0x6c086467588fe 0x292e1b18e40929b 0x1a7c164858313d9 0x2c7616a8b0f0352)) (q (w 0x10259acc2310c1 0x24aa5ffc2c7034a 0x2baa611c2bb0366 0x2ffe246848b17fe) (w 0x126c5d4850d17f9 0x1f8c4498363177e 0x225c42d88951c86 0x26342e587a9102e)))) (q (q (q (w 0x1fc24c6c02d0b92 0x26323f8c0e705c2 0x19d644d88a30cea 0x26360d980c1057d) (w 0x19d645186751c99 0x98e13182650581 0x330e21c840f08cd 0x3b22668c62d1235)) (q (w 0x18f44704cef811a 0x22c44638a691a57 0x22ec1b188ae9abf 0x19d444d4d738b22) (w 0x36b651588648ceb 0x25ca6dcc5ff1455 0x3abc3734dbb8daa 0x1b0c58f84150836))) (q (q (w 0xb436a851b1426 0x5c42b246e78cea 0x284c361826d0636 0x19d437386d50a36) (w 0x28ac42b4675805a 0x37d62ff887a8dcf 0x216c4378c171139 0x381617186aa9bf3)) (q (w 0x3b605a816901d9 0x384e36c86750d49 0x22aa70cc17f032d 0x21e4432884f0042) (w 0x38a601088929c37 0x22da715c85b108a 0xb543534e2d94ee 0x38fe726889a9c5f)))))) (q (q (q (q (q (w 0x38fa720c2e10d55 0x2812709c8a31c26 0x3a2c2674a0588ee 0x10543184e3f89a6) (w 0x19d42478e129cdf 0x19e13680668ceb 0x33325bdc4c916f5 0xff4663417d82fa)) (q (w 0x33360478d64998f 0x1dfa3a3c3fd0e8d 0x16144b5477f8a42 0x274e0f689d292d7) (w 0x35726b2c4b71bfd 0x160450b4d5d88fa 0xc2e039830a942f 0x3b52098cde90261))) (q (q (w 0x1dc4e04de98916 0x35f603b8d7c9383 0xe7267cc01719f1 0x1cc137439d88fa) (w 0xa2e77f828a84df 0x2ae2630c09b18c1 0x184c2934ab9980e 0x18ac47e8da48a4f)) (q (w 0x11b46de462b8dae 0x36f62a78e6c9b4b 0x24a2553c6d5154d 0x12726ffc613037e) (w 0x19d44504e1381a2 0x2bf62328afc9143 0x1e2a3e5c0150f95 0x1e2e0098017002a)))) (q (q (q (w 0x5e00980170f95 0x2f627e80bd0f4d 0x1b642e484651379 0x1e9c2fe88f48f4f) (w 0x1f2e4518e4d1146 0x1f2c4deca3f1125 0x113c31e86668f97 0x1b54639856b113e)) (q (w 0xc6c0b889bd0bfa 0x1b5436186c704da 0x225414f87cb0a36 0x151c29c88971ad2) (w 0x1f2e44d88a10a8a 0x7da450c2d71bdd 0x7de113822304e6 0xb545a18bff0179))) (q (q (w 0x243c64086750a8e 0x1b5428d86c7163e 0x1ab466a88ec817b 0x26f42e486d908ca) (w 0x226c44b88a31c9a 0x9cc05e888084e7 0x19d444a85450a72 0x8fc04240bd90de)) (q (w 0x1724355427387e6 0x160c04049bd85b6 0x31ce31b89128103 0x34cc1674d698da2) (w 0xe1c1b34d338592 0x5b61f9816c9bdf 0x1b0a736c5cf1c09 0x29045eb45258a4a))))) (q (q (q (q (w 0x15e61c385789483 0xbda73bcc6f0485 0x365c4704e7b856e 0x3a2e54382f09b2f) (w 0x2b142a6881d09a9 0x2eb62428bad0206 0x3a4e01f80410595 0x2d520b7c16f0a49)) (q (w 0x40c4dc4e9d85b6 0x3a7e13683229373 0x1214267807f09ed 0x3abe13481d09d53) (w 0x21f2627cc4f09fd 0x305c42c4df59bea 0x3ade436888d111e 0x15342a780151b79))) (q (q (w 0x17f435e8d4e9b7b 0xf3c1a28d2c9a9f 0x3b5607682f29d93 0x21fc4708c1710d5) (w 0x351c27c4ed991ba 0x1fc6274d4789fe 0x313e24284cf09a6 0x3a2635986051d11)) (q (w 0x21ea76dc10b1a71 0x3f426a4edf8c0a 0x2a1c0768e7a9dcf 0x3a7416a8aeb0352) (w 0x172c7024e7b890a 0x3c065cc88d69d3b 0x3c0e14781e10449 0x1c02782c1d11655)))) (q (q (q (w 0x3c1e3e087fb105e 0x18d603a80730c69 0x355643c8d5510fd 0x14946cc841b0ac1) (w 0x149636a851b1426 0x3a0462a80750645 0x3b0404282730356 0xbcc07f8341148a)) (q (w 0x34cc17c8c6f097e 0x5b2509c14b0116 0x2120b6c08b011a 0x5b40a584bf052e) (w 0x5b66af88d6810b 0x284c6afcb731115 0xfc5f94f098a4a 0xb6c5cb4f0b852e))) (q (q (w 0x3c3e7618bf31e1b 0x20458784bf1df1 0x2ffc2ea86c09e23 0x3a7c62a82d503ba) (w 0x2b1c0a284f51d62 0x123477c869d052e 0x2ffe29280811e22 0x393c1a789f309ed)) (q (w 0xb3c78682c693e7 0x3be40d781ad05f2 0x294c292816d13e6 0x39624f9c69f17fe) (w 0x1e411982f105f6 0x5147878ea508ae 0x122c1d4848d09f6 0x34cc41082c69d4b))))))) (q (q (q (q (q (q (w 0x208617c82390356 0x208427a84ed1d49 0x122c2468ef9091a 0x3c245ff865913e6) (w 0x222a0b6c52502da 0x5b46af44ed9d7a 0xec4429416d8a4a 0x288446049f3909e)) (q (w 0xdd61ba888697ff 0x2f5c04084f11e15 0x5b42a385450d3e 0x3ac65bd8de89d4b) (w 0x3be275ec6d502dd 0x3a942f78585095a 0x3ab40b680811d7a 0x357a752c16d0a72))) (q (q (w 0x1a92784cea51d7a 0x522785cc9f0baa 0x5b429c8f091d4a 0x3a9427583769d4b) (w 0x2dfc44d416d82da 0x2f63e580bc89d7 0x21a0b6c6a102da 0x1f3411c822f148a)) (q (w 0x65c0b882f28f97 0x1a92522c5671d66 0x5b45bfc6d90b96 0x8840a2814e9d4b) (w 0x9e469282f905e2 0x1982784c08b011e 0xbc2786c08d010a 0x3c4e149825b04ca)))) (q (q (q (w 0x2eea78ac92f02d9 0x2ed43c580170042 0x8442a47878f0e 0x22f4458887f10d6) (w 0x5c51f8c74976b 0x15142a38dd90f16 0x19c56a40178a72 0xb3c522868f03e2)) (q (w 0x3c4c3c3810f08ba 0x12fc36c8b431426 0xddc341478b994e 0x1aa21bbc14b0326) (w 0x3c5436c837705ca 0x3a940b680170f16 0x9be13788fa86ef 0x7400a83a91ce9))) (q (q (w 0x3a7c1788ae90f7e 0x1b64347826f190a 0x1174608426f802e 0x1e2c1bb8f1304de) (w 0x5b46538ea5002e 0xb3c0d681f084df 0xdde5a1869f021e 0x19344418a4b1109)) (q (w 0x3a6c1bb88911822 0x19dc78685610682 0x3c5436c84bf04de 0x5b46538ea5002e) (w 0x9cc34e85f484df 0x1f3477f8e8109f2 0x9ac74c42738296 0x1a3c28c851d0682))))) (q (q (q (q (w 0x1b6425f8f130ac2 0x8dc5088eee86ef 0xbdc28e8341150e 0x3044676814b04e6) (w 0xddc231845d0cfe 0x9bc4b980171e2a 0x9ce0b686d91d4a 0x14746768e8b1d31)) (q (w 0x19dc25f85610a32 0x5c78a826f04e6 0x5e752816d0db2 0x9be48985eb010d) (w 0xa34347806705e1 0x1b642b08341045e 0xbec28086b6845f 0x161c1a782f109ee))) (q (q (w 0xb3c34f827703ce 0x2d0c5da810f1bd2 0x22c0478ea50db2 0x5b465384bf002e) (w 0xbec59886b484e7 0x1f2c13e81f315aa 0xddc2808e8886ef 0x395c13782731122)) (q (w 0x329c25f822f0d0e 0x23c1d58ea502da 0xbe2139cf15002e 0x2d0c1678377972e) (w 0x23ec0a282f88753 0xbe40a6826e8bd7 0x9be11e89d51ca6 0x2a0c4f48e1b116d)))) (q (q (q (w 0x294c58482cf03a6 0x5b436c8b431d62 0x5c045808f1d4a 0x1b64352826f0292) (w 0x5c04783ab02da 0x222a139c2730a72 0xea4441888714d2 0x9cc31b827904f6)) (q (w 0x9ce00b816d0db2 0x22141b18b191761 0x9c42f58ee31106 0xea636c86910d12) (w 0x5140a68a871ddd 0xea22f5c2f305e2 0x33b423186d9135a 0x9bc0a443a98bd6))) (q (q (w 0x118c11785390752 0x23c1d585eb19da 0x9cc4b98017194e 0x8be0b686d91d4a) (w 0x14642b085390291 0x9e41788ced08c6 0x9cc4b9822f0c9e 0x5e0b686d9002e)) (q (w 0x5b62a285470f0d 0x8e41778ef709f9 0x1a8400b80bc845f 0xd041fb822e802f) (w 0x9be2a38a12845f 0x32d472786b51db1 0x6b417d81451d3e 0x7c456a80fb1042)))))) (q (q (q (q (q (w 0x1b5416382c904de 0x9ce6d98b4305b6 0x2f4475880151419 0x14940b785450a8e) (w 0x3a6c34f43a98daa 0x2b541918563035a 0xb3c0a28eb303e2 0x116425f810f1a66)) (q (w 0xea41378cf90a8a 0x2352139cdb304e6 0x3a9c1d4cd1f1b5a 0x396c040869f1c9e) (w 0x2f2c0e980fb1df2 0xb6c36a82c70592 0x117c62d46779686 0x146c36383151b32))) (q (q (w 0x53478746878daa 0x23c11e808105f2 0x74c1d447878116 0x36cc6f482cf0d3e) (w 0x1e1c727808b011e 0xea4520810e8753 0x19dc34387871d4e 0x5c6d982730116)) (q (w 0xea63438d5e84e7 0x1b540b78acb1d6d 0x9cc6af8273002e 0x5be13980170752) (w 0x235c43f8a5110d5 0x5bc4b1801684e7 0xf9c3168eb48753 0x33e4761878706d2)))) (q (q (q (w 0x3ec09185630a8a 0x117c04f899b057e 0x17ac676830d0a32 0xb546dd82c70592) (w 0x5bc6dd826f002e 0x15dc2f0426f8752 0x17ac1888d5e857f 0x35e413783a902de)) (q (w 0x27cc42a4017802e 0x1a8400b80bc82df 0x2f64c488d6802f 0x19d424285251e21) (w 0x3a4a137c0170a86 0x2b1416c8a710696 0x2f673380bc8753 0x1acc139467789da))) (q (q (w 0x1fc27f814d0752 0x140413786771c9e 0x121426783791d52 0x5c2a186750a4a) (w 0xea62428f1084df 0xbc417c82651c89 0x1a7c0d781ad1a82 0xea432c8a530086)) (q (w 0x133c13783970726 0x150c33a8525090a 0x23ec2fb41af802e 0x3acc22e856884df) (w 0x1b645628bad103a 0x133c6bc807f09fe 0x1a7a1d4c543090a 0x49c2b4845d103a))))) (q (q (q (q (w 0x35e435483a9189e 0x121426984cf0db2 0x71c02141278a86 0x13fc676814d1dde) (w 0x1fc28c851d0682 0x19d424284cf1d52 0x39ec6af43a98a86 0x1a7c1a583a912c6)) (q (w 0x133c2928127035e 0x5c2a18675090a 0x49e16c8d36802f 0x22aa0d7cd3912a1) (w 0x49c0d743a99406 0x16d422485b6824f 0x111422085b2835f 0x16dc69285b28ceb))) (q (q (w 0x197416d8d208cef 0x7ac50b8ab5058e 0x2dbc0d58e328d0f 0x38cc6c547878b76) (w 0x1e2e2da81e90356 0x523e5c63b1171 0x1972410c9130cae 0x25462db85b304f6)) (q (w 0x2ad416384451c19 0x22b24d6c1eb142e 0x10c2db49d59466 0x27ce245848d0082) (w 0x285a209c4131421 0x2482501c4450882 0x2c02506c3f10caa 0x16c43464a1180ea)))) (q (q (q (w 0x53420987cc9427 0x5c4f9869e8827 0x1234778877293e7 0x7c3cb86370916) (w 0x1a7c245848d0ffa 0x1dce00b89f30b8a 0x38c400b47978a4a 0x216042882093e7)) (q (w 0x1e5a410c3bd0ac5 0x22b2042c017010a 0x21c2520c8af0c76 0x21f4439887b1462) (w 0x275652689d4948b 0x3c22525c9f30f2d 0x197413a8b2b042e 0x1e2a10bc1df1ac6))) (q (q (w 0x3abc667808b0cba 0x2a4c1e94217842e 0x146422f8ccf0516 0x33b418782b119aa) (w 0x1aac00c8525042e 0x740428951074a 0x292c00b84850f2e 0x9d60d382f0842f)) (q (w 0x197417b81ab0b69 0x9d4667808b0296 0x1e5c0428017042e 0x1a1c35a8890842f) (w 0x14940428e4f0032 0x5c10b85c3074a 0x292c2428797003a 0x3b1417b428b85f6)))))))) (q (q (q (q (q (q (w 0x333c045814b0cba 0x170c1d2828b04ea 0x740428017042e 0x21652584850f2e) (w 0x85e11b86230be9 0x21600b89310109 0x1e4c72e834109ed 0x9d650683f10caa)) (q (w 0xa2e0428e5d0d3d 0xa2a311c3a3099d 0x1f2c45d468793e6 0x21a401088ae8f27) (w 0x17c23cbc8bb10a6 0x7ac3e5cad505f6 0x21413a8525035e 0xd024a8c28b002e))) (q (q (w 0x269403c49f39d36 0xbcc119814509ea 0x11142dd423385e2 0x6c417784fb0882) (w 0x17143e582331d5e 0x2544316801d0b56 0x1a1c4f9852504ea 0x8ce00b80850516)) (q (w 0xb1c4d6843b1de5 0x13ec0a281eb0032 0x254424282331406 0x214145868713e6) (w 0xf8c4d24233802e 0x1f2c67685ea8f97 0x16ac31689f30466 0x9d429289510b8a)))) (q (q (q (w 0xa2c00e8017010a 0x1e5c43e42338d0e 0x1a241338e9684eb 0x1b64328845d0d22) (w 0x5c04282330b7a 0x22625f8088810b 0x104c6e780410f75 0x16042bf869d0112)) (q (w 0x10600b80850afa 0x1a7c72e84f10125 0x21602080171c76 0x16d2044c5550d49) (w 0x1a92049c27704f2 0x39dc17c42338aae 0x5411c82f88517 0x6ac32e8c968473))) (q (q (w 0x8e404582f9052e 0x122c24284f10ee6 0x21402080170d3e 0x122c75e8d0e8827) (w 0x5c2098bd70d3e 0x1e2c64a87868827 0x8e404582970cba 0x747188ac509e2)) (q (w 0x5c0428bd70826 0x112c2d940858082 0x24c40424239888e 0x274400a4085802e) (w 0x104e045828a802b 0xf2401e831f0959 0x3354508403d87a2 0xbcc5b883f707a6))))) (q (q (q (q (w 0xf4021814d095a 0x15fc35286ab0daa 0x2242a2857d0b02 0x5c02080850466) (w 0x9e44c88086807b 0x9dc4c840439ad6 0x10c6c585b9010e 0x150c2a2803d074a)) (q (w 0x15f42c0857f0082 0x7a021c017010a 0x16042bf8c4d1446 0x366448784ac803f) (w 0x17c4043c6d50a36 0x5c042857d05f6 0x14e400f814d05e6 0x2260208017010a))) (q (q (w 0x28444c88c6f045d 0x5340098933010e 0x22400f814d05e6 0x15fc02085390a8a) (w 0x10c2d485c50afa 0x21200fc017010a 0x272a021c0171bf6 0x10c009899104e2)) (q (w 0x16f411986d90a8a 0x4e00b8041003e 0x1354355812900a1 0x10e34e839b1d92) (w 0x194c043c1ed0b71 0x38bc01e816d074a 0x151436c86c1024e 0x2142bf80410a86)))) (q (q (q (w 0x4c00b801f0b7a 0x4c0a584128027 0x5c04285810afa 0x7e17087e48027) (w 0x36c201ec8f90fd9 0xd1c33b40418b8a 0x37dc45140858cea 0x22644f885b113a)) (q (w 0x1dfa094c6571889 0x2ec077400d801a 0x8be16f85e482db 0x17dc5f680bb0bf5) (w 0x3bc35544ad97da 0xb8461c82e111ca 0x12fe23f881101ce 0x319c278c50113b9))) (q (q (w 0x16ae2bf869e8a4b 0x39f4186825d05ed 0x17c618082aa8bd7 0x1a1e46d860511c5) (w 0x1a4643f8ca910d5 0x30823b9cb250d8d 0x724113477f9566 0xb4c16442278522)) (q (w 0x1e2e2f188c28f0f 0x35ea3cbc39506a1 0x331a3ddc59d163e 0x351a3e5cc591246) (w 0x35ea471c441068e 0x13c47648e580ce 0x856147821491db 0x23e616b804f1e05)))))) (q (q (q (q (q (w 0x78c491c04f0441 0x13fe47184fe9267 0xc2a471c9e70441 0x22da274cd8909d2) (w 0x22cc45d88a5160a 0x1b1c3bf86c292a3 0x26462e38cfe8eff 0x224c6a285711255)) (q (w 0x27d445e49a5913a 0x171409449ad9172 0xdc54549e78afa 0x28361b1849e93e7) (w 0x292e0d980c11a15 0x15c41b1892b093e 0x349c3f74a53915e 0x242565c03b006e))) (q (q (w 0x3fc3c3409181ea 0x199c65f8b2e8f0f 0x2b56605895b0cd2 0x180e14286030cd1) (w 0x1fb2121c25d0485 0x6ac0f7425d8b02 0x2c061a383a483df 0x28720bcc1791ddd)) (q (w 0x31845444a1d8b8a 0x2c2630a8cc8960b 0x31f258cc63b1a19 0xa7c7764b6f8dae) (w 0x2ec615c849e975b 0x33c4074826b00f1 0x9c41784bbb857a 0x361409b42718526)))) (q (q (q (w 0x15a25e8c0e905c2 0x15aa5ebc43f0896 0x2eda610c6c30836 0xc2434d86f708f2) (w 0x27744fa894f0542 0x29340db8c8b0ae2 0xa6c06182ac9873 0x7140ee8222988b)) (q (w 0x11b423588be8447 0x2a2c003838c989b 0x1d642358a35097a 0x263424f4a8b8e12) (w 0x313e1b784b4931b 0x322407386bf163e 0x1a9e2e286a698b3 0x1bca033c0671b55))) (q (q (w 0xa6c630c6dd05fe 0x319e34d8c57055e 0x1b14361831311f9 0x1c92642c6d518eb) (w 0x19a44fd824f03f6 0xcc41c5424f9252 0xdf41c088f0992b 0x4d6081813486fb)) (q (w 0x23f21c0cc5d1255 0x20a64bc6c70c4e 0x3b7426a40838c22 0x37c4059801b124a) (w 0xdc265ac47d0962 0x434257801b0a66 0x30f44924cc79ade 0x262c44d4c3d88fa))))) (q (q (q (q (w 0x640e74cc9913e 0x3ae03a807701d6 0x13542678187198d 0x14ac3b941cf88fa) (w 0x31bc69a82f28ee7 0x265c0468d6e998f 0x152c2694997987a 0x2afe6268abe99ab)) (q (w 0x127c67cc3631161 0x18144654cff9a02 0x2cc44484d0d91a2 0x2afc62688b29a1f) (w 0x347e1788880957f 0xf2690c5711119 0x1ff2059c7ed0166 0x15f44898b0b100a))) (q (q (w 0x1b44440888d0c6e 0x34ce21783de8ffb 0x1c0548da5186a 0x34d60558cac986b) (w 0x34c1518ca30d35 0x1bcc374870f1a6a 0x126c12c81610816 0xa8e2368d030d66)) (q (w 0xf4269acba7095d 0x5cc0cb4d398892 0x351e2b085691a83 0x2e345cd81011bc1) (w 0x13340c386769af7 0x3f400a803e9b0b 0x3a46024d8b8202 0x9ec5774da58f86)))) (q (q (w 0xd0c58185b711e6 0xe6c6968ec9003a 0x2b362948acc9a5b 0x87e3ee8791043d) (w 0x36ae03982371ae9 0x12ba6d6c4650795 0x117c5834dd98a56 0x3940ca812e960f)) (w 0x37a6295806a9bc3 0x290a557caaf1821 0x1ebc64b4c118a76 0x192f)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,19949194714727321077596164),(6,140754468692181),(7,1153058409979240617),(8,118209849516191),(9,136903896236219),(10,8892375605648972603550),(11,136904634491092),(15,1121523314298626201),(16,382846104058011673),(21,3557056532),(22,136355080093915),(23,11207548969),(24,188186834760201105790816354310),(25,954852741670437013),(30,64079857656638373778096274),(31,106663500767378),(32,136904701305001),(33,616564265785075222772851482792),(36,145138219417609),(37,145140366901257),(38,145140367032329),(40,11275534473),(41,13423018121),(42,13423149193),(50,15089778950057228369924),(51,9445872497955345768629),(52,1139531664554631277),(53,1153060609002922204),(54,8389533741),(55,37386952409108),(56,1062978720179380399),(60,13691617436),(62,222656339247110),(63,126457461932231),(64,15772377283),(65,14315182367881767813124),(66,8560329705973593170078),(67,8781695141206178586799),(68,9298240005715527008366),(72,10256781563235370467346),(73,1044962122311000235),(78,441399496283668516),(79,94569275646117),(80,15167840403),(81,101167217483883),(86,51682885197843),(89,64079857656638373778096279),(92,106663500800151),(93,130307363242181),(94,1135035764393869382),(101,562979092895604761),(105,10182836931263069331474),(106,10182981046451145187346),(107,10182981059645553156114),(117,923336890731659413),(118,116558635663509),(119,129758010237125),(122,152833727062034),(123,152837887811602),(124,873787398823288983),(131,968380583385489559),(134,819742003801809042),(135,963857191877664914),(136,963870386017198226),(137,963870386419851410),(139,124808261599429),(147,1121509569195221150),(148,8671014676765800259753),(152,7379521876186828554388),(154,532378296750379170376121991304),(160,8892389092256921264297),(164,128658296979550),(167,1135011022027137180),(172,232760233473665074037199601670),(182,1049463522445557957),(183,1135039062928982040),(188,75263786686757732990877842),(190,119857573224594),(199,158331889221656),(203,88521290514584),(212,9187424405246566531220),(215,1044962122311262374),(224,10773132750418941878306),(229,94569275629730),(230,14698586308),(231,626462647500420509607713489048),(232,98967590600869),(235,161630893957154),(236,161635054706722),(247,819750801170038951),(248,1035923583082487970),(249,1035927981128999074),(250,1035927981531660455),(251,574473698252265855907775398024),(254,8892371085556134215816),(257,1677910021),(264,614090803816416128958354473145),(266,8892402600856377442473),(267,8892402629447102455981),(269,101716705083529),(270,8597200652481160618147),(271,72542338389438828110987400),(273,70124486763725866201800840),(275,72846340749793457857699976),(279,1121499123700572329),(280,382851052867067929),(281,136904768741585),(284,1044962122311393487),(285,1058459173606678686),(288,46734747664413),(289,1053937981793280162),(290,131957100298308),(292,163830521225250),(295,18777576772944519518149432830391877636),(296,131957100298334),(297,62129789599789),(302,8523418180336443785364),(305,99517682000020),(311,8892402629445491703964),(312,846779546162528424),(313,9298194940031231033452),(314,72543371497183896128389232),(324,1369155862660481064),(325,1053945128820162714),(329,97318457409704),(330,131953275027628),(331,129205166956698),(334,1801468441673351186),(337,2535529008929885763787269200723972),(348,210470662604424519479910858758),(351,495455339820146730),(371,74961259975859206752632996),(389,1085496716369977517),(398,74960558977065307268759714),(399,14228742341),(411,45084607799346),(413,111608014422123),(416,14832853164),(426,115708633899865784369771796588578694283268),(428,62129588363351),(431,414377900465823817),(435,11953868503918762827842),(440,112163609419970),(441,70428415481231484552388761),(442,117661972742227),(443,963873136004235415),(446,255037713608587094362423345156),(448,382846104527872036),(452,56631426211919),(453,12027664488512367419458),(454,12027736546106405347394),(455,12027736550504854519879),(456,12027736550504854511682),(462,67103316047930951925514398),(466,963883583378350274),(467,1035941177416278210),(468,1053968770064572488),(469,1035945575865450695),(470,128105386942614),(472,8389533799),(483,46734814650397),(521,1053945128014831770),(524,9445813951709476094112),(539,61028734484559),(553,1513254010252525640),(554,1513271052884099148),(560,8892389109851255054537),(563,1080978823360118984),(567,68725181620297),(568,128655343722605),(572,14647124667723489001476),(583,16980582632),(586,63778437885496107359035550),(587,9187325324954648723604),(598,1071985917353828522),(605,14462607681895216250904),(607,1121516718034165913),(616,25692219556204164505796614),(628,72846451605920278902382767),(629,138554573111482),(630,131956831862909),(632,14832083051),(639,8634076146023964139674),(658,1022434221790953579),(659,18777556433574561527267544702977622020),(672,3505286745255512768518),(681,968380583385440407),(684,626468994619286449688080244892),(700,60480052453443),(718,1139540462862434485),(722,91816603738182),(725,15503868099),(750,4021872144912032161874),(754,842274297536159913),(757,7527113854721228750996),(758,74960116246193741512245396),(759,8670992154369147363515),(760,68723033915412),(769,62129789820973),(785,1040453574143393999),(789,16980517045),(790,138554573168874),(791,1071985919098577066),(794,138554573168797),(812,131957436268774),(813,112161730027669),(826,1044962122311262411),(827,8560329705973794521246),(830,1153060609002791125),(833,1085495618200895648),(834,131407344656581),(835,1135043461243666541),(840,9297969753449839820898),(851,1153058409308160169),(860,68727060791356),(864,136904768413849),(870,1139543212715376828),(878,14351864145614343290884),(879,109956867629073),(880,14499438098204019703812),(881,216055914127378),(882,14647012050793696116740),(883,6641584533402626654260),(884,14794631044877875544068),(885,68725181423645),(887,1135039063197188132),(888,3252489),(889,14315015698961427202052),(890,14499483139698522718212),(891,14610163604140780027908),(892,220457315991558),(893,14942204997467551956996),(894,1819482840182833170),(895,213860246224902),(896,23576857585758250599497732),(897,217708536922118),(898,1787957642791239698),(899,1751928845772275730),(900,224855362502662),(901,2367765),(902,3252501),(905,3252503),(907,3186971),(908,3219739),(913,3219749),(914,1541591888941272553707278082113540),(916,562996688169050185),(918,3350823),(919,3186987),(920,3219755),(922,29139004497942),(926,1769943244281757714),(927,3219787),(928,3219805),(929,954862088324022309),(930,8191322758108666937497),(931,1486240109874995269),(932,8486258940773044551712),(933,14832082997),(934,1058439382061842595),(935,3252549),(937,3187015),(939,3252551),(941,3187019),(942,215510655049734),(943,131953878605916),(950,990912328840593594),(953,1153060607123562683),(954,14698586260),(955,61028600242249),(959,77380587588830132409155764),(960,9445872508950931808405),(963,100617461948569),(964,76171108344370893684162716),(965,70730056140361996006146090),(966,128658297012318),(967,7382720599),(968,16107577515),(969,1080992567657357396),(970,129208120205527),(971,69823804956933137469309123),(972,1245189),(973,139104396083413),(975,8892402627248079167657),(977,1040455772025438319),(979,1121528814205739183),(981,130305551278274),(983,1139541013624758459),(985,139104127639708),(987,8781708649255677542556),(989,9335043405377388781716),(991,130305752391836),(993,139104396091548),(995,1153060609002741948),(997,3320792278522405650501),(998,999920078253678739),(999,15287846144530282596244116079808397316),(1000,72846340961481333518287016),(1002,59380540481577),(1004,508966138702258250),(1006,12080996517),(1008,8855491124151589601466),(1010,136904701452472),(1012,8670956120073295003800),(1014,828761848514101396),(1016,616558824954601489610138919048),(1018,1121498024120844312),(1020,76171182144862937689981130),(1022,1040448624125624414),(1024,118209849516179),(1026,15168348307),(1028,68723033800733),(1030,1058467972988494019),(1032,990909030104211609),(1034,846777347407716521),(1036,62129655504975),(1038,1035952722691031239),(1040,8191345271159337296032),(1042,508946892819038233),(1044,382838957232390169),(1046,8389304349),(1048,382843355748802585),(1050,7315234848),(1052,837759151493054619),(1054,230284051237417362433218052100),(1104,824254950418882710),(1137,574457377200217653263771426914),(1138,1067474619869798548),(1139,828761848581218452),(1140,968389381894627481),(1141,8560329705973257412771),(1142,574473699359187614264108327065),(1143,215509513666566),(1144,23576488605835282576621572),(1145,1040453574143393993),(1146,8389492789),(1147,8389533749),(1148,72846340826355751168843929),(1149,132507057873052),(1150,16980353196),(1151,8670987630974753603747),(1152,68726724861989),(1153,8389410861),(1154,139103053717676),(1155,7933045816481526595733),(1156,8892402629447102578844),(1157,15772475602),(1158,15168397525),(1159,140754468577483),(1160,126455917600820),(1161,130857655820451),(1162,60480320782378),(1163,103907405889556),(1164,68726725238869),(1165,129758010237141),(1166,68726859587658),(1167,62129789820970),(1168,1071985917487964323),(1169,70125113921492577663877273),(1170,122060220833942),(1171,1769969080590188548),(1172,7248601124),(1173,53881774612516),(1174,5302198277),(1175,16712081640),(1176,16712081639),(1177,574474001110883039772300050585),(1178,968391031162069145),(1179,6107602949),(1180,8523413693780588830886),(1181,463924643528065103),(1182,1040449725718405270),(1183,12080005125),(1184,7584014415),(1185,3252519),(1186,6912770084),(1187,495452590436900937),(1188,136904701288617),(1189,878300893853974677),(1190,878301993499820183),(1191,6577430605),(1192,72544035643038538788593748),(1193,990909030104408259),(1194,136901480063126),(1195,391859901389250585),(1196,9445818464107209810096),(1197,5839167493),(1198,139100771754138),(1199,5839142991),(1200,68727060881444),(1201,136902688022697),(1202,990909030104408265),(1203,1040453574143320214),(1204,140754200436937),(1205,8892402629444485013660),(1206,14698602646),(1207,1826926),(1208,663631),(1209,140754199961781),(1210,112162871017627),(1211,140754200436967),(1212,77380144830929271837483184),(1213,1040432131384615062),(1214,8781695141208057897161),(1215,7248601156),(1216,1153058407294885893),(1217,8781695141208057634985),(1218,7584145446),(1219,6912786470),(1220,7382818886),(1221,7584145478),(1222,6789217017392416718885),(1223,6912983119),(1224,8781690621113876734121),(1225,136904768413877),(1226,8389533788),(1227,4665486587439456399459201750073493),(1228,463920795237367881),(1229,7822248249101095469207),(1230,1884165),(1231,68723033800724),(1232,495452590436966473),(1233,495454789795766345),(1234,8633977048688206610517),(1235,140754199945369),(1236,14361993221),(1237,1071985919501590726),(1238,1135035763185582140),(1239,128651249950725),(1240,1040432681274597526),(1241,138554169589859),(1242,8892375605650315206863),(1243,118211393167510),(1244,7932928714643200041113),(1245,14227791877),(1246,1121528811856781465),(1247,77380144857964063808151721),(1248,102816485318804),(1249,50583239729188),(1250,71939646596776409353797790),(1251,328785314934104084),(1252,1153042464845832341),(1253,77380144830941916288123055),(1254,8338770589565932830883),(1255,117112082825373),(1256,1085495069048692899),(1257,8523364145387386757278),(1258,8633977015148269445156),(1259,2271892349728392390540471109287942),(1260,59380205264969),(1261,8389361717),(1262,8389484636),(1263,463922444504809545),(1264,414377900465627161),(1265,414379000178581529),(1266,127005875314838),(1267,1121525515335098537),(1268,7181492262),(1269,817073675336435017756311044138),(1270,106663500767381),(1271,7584178244),(1272,14094524611),(1273,351293966618083344),(1274,8389484604),(1275,7181344845),(1276,117654656983057),(1277,7248076835),(1278,7822248249101296885912),(1279,139104396083420),(1280,491537),(1281,1040445327000658083),(1282,14351958748145626693636),(1283,47833655304200),(1284,59380205199433),(1285,7181492294),(1286,46734747705364),(1287,8855491096660711178348),(1288,138552223965364),(1289,596758434119240251700405469351),(1290,1044962120432017571),(1291,1071983718196240547),(1292,53881908928562),(1293,50583374045204),(1294,1153058409308135593),(1295,1121496923871953046),(1296,1135039061854838870),(1297,7584178270),(1298,14094213283),(1299,50583374045252),(1300,50583239802953),(1301,62129789829161),(1302,68726725238861),(1303,115462412763333),(1304,62129588314185),(1305,59379332751396),(1306,51682885672982),(1307,29140413915156),(1308,56629412667433),(1309,32988905938964),(1310,12684599388),(1311,463922444504834121),(1312,1080992566852051016),(1313,7584145502),(1314,8855491114255045263412),(1315,382835108740366361),(1316,9187518998432739565704),(1317,1139513522208940053),(1318,8389484580),(1319,53880633597993),(1320,59380540547113),(1321,5132043901395920478018744649162834),(1322,117112082432069),(1323,7859141737248246145160),(1324,68727060840516),(1325,11216124832961974829088),(1326,68727060914268),(1327,1040453574143418569),(1328,155032951627794),(1329,463918595878494230),(1330,981902380739748003),(1331,7584178212),(1332,60480052453449),(1333,50583642480713),(1334,122060220833990),(1335,2988701340650118127652),(1336,101167352062115),(1337,46734613487686),(1338,8781695141208057520291),(1339,1135039061720621140),(1340,959370086870974617),(1341,8781713157805590405283),(1342,6912884786),(1343,68311909709058663345578142),(1344,1139540462862295221),(1345,70729982767761952366329962),(1346,68727060938832),(1347,11476992165),(1348,62129655382057),(1349,2069038538597128909165370804404230),(1350,959366237774971033),(1351,12282282007),(1352,1139543212782231701),(1353,128656686538949),(1354,15705358435),(1355,70730351792736862132076698),(1356,120960709206164),(1357,56630956449865),(1358,1153058409979224233),(1359,3136315825087020687397),(1360,9445872498505571590354),(1361,112712626946228),(1362,423386199232225359),(1363,1139547611030266008),(1364,1153060608599883932),(1365,596758434119163686108693807280),(1366,463922444504735766),(1367,13825851550),(1368,1153060607526346938),(1369,131957302050973),(1370,127005875265686),(1371,127005942538409),(1372,267420438916577909089035952156),(1373,101167352037399),(1374,7382818854),(1375,119861130461267),(1376,1080980467190964308),(1377,68727060938800),(1378,15168397527),(1379,129205234262179),(1380,7181492318),(1381,14361993223),(1382,999916229023572128),(1383,8389353501),(1384,1135039055815106667),(1385,8560226109437798326425),(1386,279807698323423924252829777926),(1387,1080993118420090992),(1388,116560313409685),(1389,1053958868621434964),(1390,129205234262191),(1391,878304192523108507),(1392,51683154124870),(1393,6107619398),(1394,1071985919434211494),(1395,68725651185693),(1396,1067481766225600674),(1397,7822248250201748045976),(1398,129205234262189),(1399,1004420926081917090),(1400,963886874597425235),(1401,122608164495519),(1402,8892402603055400722598),(1403,905323042246467737),(1404,8560329699926614810820),(1405,1139539913106489500),(1406,8892375589155761365145),(1407,11073847364),(1408,963883583579685063),(1409,1071984270166769859),(1410,37783101313549465609904132),(1411,959379434062266504),(1412,68727060734029),(1413,15772328131),(1414,1040444774828761246),(1415,15772303523),(1416,4899495972),(1417,131957099831405),(1418,7248633924),(1419,1053941280126369860),(1420,7584178250),(1421,83015275585556),(1422,9187537010080792092840),(1423,139101912670389),(1424,8338932739496235008195),(1425,8892402627248079315142),(1426,9445872493556225515707),(1427,51682885541955),(1428,1071983718196175011),(1429,1076484567500882083),(1430,328789163828871193),(1431,279798025736104218375938424836),(1432,128655075287149),(1433,7822369847941442863256),(1434,963886879764799528),(1435,51683154124822),(1436,810737553594581141),(1437,126458199302230),(1438,126458065084500),(1439,50583239802957),(1440,58830784667689),(1441,140754199961753),(1442,140754200355017),(1443,1703910586891928834940339568640004),(1444,12349530135),(1445,70126220951341722899071142),(1446,58830784970802),(1447,62129789599785),(1448,1324114368761503752),(1449,29140413947945),(1450,118209849516185),(1451,255039224581425708654194196484),(1452,999917328870596761),(1453,999917329071923353),(1454,508966138702258217),(1455,8485961683954439651356),(1456,2515296122368746694291070814126084),(1457,13020446866),(1458,14351949740946371952644),(1459,1135039055815041118),(1460,1085496718383702214),(1461,50033483989069),(1462,12175328524639866028107),(1463,1139543211775852745),(1464,128657827389637),(1465,138554572718183),(1466,59378191736873),(1467,139104395526184),(1468,360328106927792153),(1469,122609707712663),(1470,46732801359901),(1471,16712081577),(1472,128657222557782),(1473,14160773170),(1474,50583239565331),(1475,981870491076845714),(1476,2751758353),(1477,307037240588836579333829165060),(1478,1040449725517078678),(1479,8523364151435908800665),(1480,3557138452),(1481,8117553796212875280533),(1482,14499523693536048365572),(1483,117658147291287),(1484,56630553681956),(1485,8892402627248079429833),(1486,46734143701000),(1487,46731190542344),(1488,1080992565509873716),(1489,1080990366486618164),(1490,128654940856372),(1491,14295916630),(1492,6912925775),(1493,968374537346662553),(1494,102262970744885),(1495,8389492781),(1496,1724207854496467083467676778102790),(1497,51682885148691),(1498,76170148956027783652507772),(1499,230284051237417362433687814148),(1500,1080990368634101844),(1501,71636714043979869497786549),(1502,8389042221),(1503,68726389317673),(1504,499942994246705177),(1505,15168364757),(1506,900763910636969992),(1507,1024045),(1508,98966449619093),(1509,101167352111267),(1510,3557105671),(1511,8781690634857772146863),(1512,9187437914944326279304),(1513,328801260268757017),(1514,423388398255448090),(1515,140753529069728),(1516,128106796474565),(1517,51682885673030),(1518,563012083210625065),(1519,59930027982901),(1520,120960709206212),(1521,990909030104334357),(1522,51682885574723),(1523,50583642480708),(1524,8892402629997261037744),(1525,66498779337643690846019736),(1526,13624737989),(1527,990909030104391880),(1528,60480052076579),(1529,7600932357311963512978),(1530,136905372786872),(1531,441390150434840597),(1532,508953492304863273),(1533,140752253616209),(1534,309510702373046252855443374084),(1535,1135039062929490006),(1536,5839142919),(1537,140754468643004),(1538,139102651064468),(1539,884741),(1540,3557105681),(1541,7584202769),(1542,52232507220041),(1543,1053934679365287976),(1544,62129319927895),(1545,1747441190875791432),(1546,128658296414302),(1547,62129588052009),(1548,117661368910023),(1549,112163609436357),(1550,8597151129380618559636),(1551,382846105198862361),(1552,1153060607593390240),(1553,6936804533558607257673),(1554,68726054035529),(1555,68727060693040),(1556,382835107062530056),(1557,382838957232504857),(1558,121510330073178),(1559,139104395952316),(1560,76170850031399920573841494),(1561,810733705035440277),(1562,6693504686254801415542853827993619),(1563,7382720591),(1564,37782879844520442384662532),(1565,120960574963781),(1566,8486470664937690144918),(1567,101553901260615070033190937),(1568,8892389116999288766630),(1569,6912958543),(1570,29139474259987),(1571,990910129817362633),(1572,32988905807891),(1573,215510654967824),(1574,119861129420883),(1575,990909029768831124),(1576,118211795779677),(1577,28714792440726411429412868),(1578,136901480063142),(1579,5503361059),(1580,77682819084254640201965721),(1581,1153042464845824152),(1582,54429852540964),(1583,59377654865956),(1584,12629004750035246486227045735955742724),(1585,68722698199065),(1586,990909030103613538),(1587,133404313961591227047943318064804575363076),(1588,163830185680935),(1589,68726657818665),(1590,900819987206938706),(1591,12550774938),(1592,1067456478330593434),(1593,129205166956655),(1594,140754468831419),(1595,1085495067035615368),(1596,91882494780252081864638493),(1597,1085494518957334697),(1598,1153054010657964233),(1599,33536782549012),(1600,1153060608600146101),(1601,31133049908319793159733252),(1602,139104932954299),(1603,959370087072440473),(1604,1121513417821560985),(1605,7181082669),(1606,1153060609002799291),(1607,1724175665335251888982071854546948),(1608,14124447072712326717601454937149063172),(1609,255044061059598023755265261572),(1610,12027664488512367419461),(1611,1153060608734486715),(1612,59379332751380),(1613,62129655570480),(1614,62125158744100),(1615,140754199847065),(1616,382846104058011668),(1617,1751954682080706564),(1618,118478862735219878479077401),(1619,16980517051),(1620,59380205002793),(1621,6107619350),(1622,563000536661114930),(1623,8892389116449197318345),(1624,3431477241615011430436),(1625,445903097857089556),(1626,69521167687169557600305304),(1627,112162736873626),(1628,3557179437),(1629,1085494518219399370),(1630,47834460561437),(1631,47834460725325),(1632,50583642480660),(1633,131955422748872),(1634,7181320242),(1635,1135009922515419285),(1636,131956831895622),(1637,8389304397),(1638,932356736383549611),(1639,8523323606392395554974),(1640,9298240005718681542869),(1641,1139531116543770772),(1642,118211594150038),(1643,1085495067035598984),(1644,986405430476963988),(1645,68727060471853),(1646,85232664893613570408022037),(1647,8389451853),(1648,68724644552745),(1649,1751961285123244038),(1650,7584178218),(1651,139104932823228),(1652,75264524651094624347521176),(1653,1067465274222354596),(1654,112162871140533),(1655,131957436235935),(1656,918837140670292132),(1657,136904701313193),(1658,76170813101875824142565458),(1659,47834259382345),(1660,1135017065582338117),(1661,495452590437032015),(1662,129205167055002),(1663,9298059783108572102676),(1664,68725584338964),(1665,68725584339004),(1666,1062978718233223331),(1667,495452590436917327),(1668,954870333856481429),(1669,1139513522209980564),(1670,1135035763588440154),(1671,138554170065005),(1672,12396716462477425541128),(1673,32988905922595),(1674,139100771754154),(1675,8486326528306989777046),(1676,2271860156032561458167713217249286),(1677,999917328870596767),(1678,8781713157805590503619),(1679,12617957546),(1680,15704965219),(1681,120410953146521),(1682,131405465313438),(1683,47834460635158),(1684,139104932954332),(1685,1135039055815106663),(1686,70126220901801027553501320),(1687,131956831895646),(1688,101167351423063),(1689,12175328522440708546626),(1690,120960574455894),(1691,101167352111273),(1692,8818588616709818097800),(1693,1080962875004944476),(1694,13355507750),(1695,3020234790),(1696,121506840690840),(1697,131953878605933),(1698,102266662354981),(1699,1153043564357468312),(1700,120410818715801),(1701,8781695141208057634991),(1702,70126220762172394527023240),(1703,77682819030197144914845794),(1704,155034562297883),(1705,97318457401512),(1706,1135039062929211444),(1707,77380107892411725147373768),(1708,62127574949958),(1709,1053968768722395188),(1710,999917329072120009),(1711,138554573111478),(1712,88521290481813),(1713,9187550532427431878822),(1714,990910129817165977),(1715,119860459299015),(1716,129205166956638),(1717,1080995317913739438),(1718,14832804012),(1719,819742003801809045),(1720,67103315908305618373640341),(1721,8855392028460267176034),(1722,9335124487216131555484),(1723,6973698017312745242760),(1724,16712081609),(1725,72846304045475188969119897),(1726,1153060604975882388),(1727,118209782292633),(1728,981888633220063378),(1729,103915929772194),(1730,70126220951346671708127383),(1731,968391031027835033),(1732,121510733455532),(1733,596757225156455090229926371479),(1734,1085494517682479270),(1735,68726054101069),(1736,8670938104025115451543),(1737,103366643785891),(1738,120960574455877),(1739,9298239969427482067052),(1740,139101912670395),(1741,959370086870974621),(1742,1139510223138218132),(1743,70428452352197786550681769),(1744,2535531484809706314330612072235012),(1745,1153060609002741941),(1746,9335137999113787449525),(1747,846777897163497635),(1748,1053959968133062742),(1749,9335124487216131694765),(1750,1085478024404041864),(1751,8744675525879773077668),(1752,136904768413865),(1753,136902688039081),(1754,139103993028781),(1755,8781708641010212880551),(1756,62129789820969),(1757,139104932520117),(1758,122610245099694),(1759,1040432681274646678),(1760,72846562344937562890952873),(1761,117112082628756),(1762,963885232645791938),(1763,71939646596776409353871518),(1764,328785315336847385),(1765,328785314464317460),(1766,92370051023005),(1767,127008827957394),(1768,72543740459100164370964637),(1769,100617462079657),(1770,12175729348854992699467),(1771,571995401465880107155968999574),(1772,139102516822164),(1773,103914654646424),(1774,8523364145386782736542),(1775,127005875413161),(1776,959353042561581192),(1777,1076489519061254295),(1778,8523418197381021769911),(1779,8781690634858913095846),(1780,1153060609002922197),(1781,1040449724778561682),(1782,1157547714076623044),(1783,802216278506893307816316559429),(1785,100617059377302),(1786,1080992565509857332),(1787,563012083211132969),(1788,1053944579467051121),(1790,6936804533563641110676),(1791,62129319616557),(1792,999916228553654358),(1793,981902372685652036),(1794,136904768299161),(1795,66498779337643682792120370),(1796,140751247286432),(1797,9298194960917522522197),(1799,102815747006615),(1800,68725315903517),(1801,414377900465627165),(1802,230284051237439880431824666628),(1803,9740205156482844753944),(1804,88521156264087),(1805,69520614136210963471056981),(1806,1135006073419169829),(1807,1139540462862434491),(1808,1080992567791370308),(1809,8855491115355361476676),(1810,1135039063197188164),(1811,7181205540),(1812,7379535345747312844825),(1813,7379535391383689535541),(1814,1135039062929473620),(1816,15503868067),(1818,58830785011785),(1819,8855473093253559672903),(1820,72544035643031935813140562),(1821,1040455773703495846),(1822,1121499673456353443),(1823,8191322758109136871586),(1824,136904768397465),(1825,117661972774995),(1827,1080981572541087827),(1828,8634031088584394416212),(1829,102265185853589),(1830,131953878605927),(1831,138554573144173),(1832,68311909709049317496742046),(1834,138552223965370),(1836,131957099831356),(1839,9298122893429356421191),(1840,1958111),(1841,846776247090618516),(1842,131957100331076),(1843,1135035764393869423),(1844,131956831862878),(1845,1049456374747553989),(1846,136902687924377),(1847,1080994218401947820),(1848,131956831895663),(1849,120410818912409),(1852,846777347407683748),(1854,918837140468826260),(1855,873798943896707223),(1857,1071985367463542883),(1858,1080992568865325094),(1859,824258248618221716),(1861,103366643744933),(1862,100066832850981),(1863,12079931409),(1864,1135024768069632083),(1865,873799495061880978),(1866,1080992565644206189),(1870,136905372278937),(1871,1135037410910306460),(1872,9445813951709073105047),(1873,6913015815),(1875,131957100691567),(1877,990909030104015001),(1878,131957100691550),(1879,103915929796773),(1881,10805797016),(1884,128655075287108),(1885,127005875363990),(1887,122608030015637),(1888,66499000716590270525923474),(1891,846777897163530409),(1893,1058458075168858268),(1894,8670938104025383977143),(1895,8338707537522083545251),(1896,76170222797047272945188932),(1897,8338716544721338269859),(1898,954866487646158997),(1899,9445732885813450178709),(1900,9298240005715124355196),(1901,968387181864665239),(1903,1053941277240696884),(1904,51131317616669),(1906,100616455266453),(1907,968389381894381715),(1908,927842140230459543),(1909,102266662002749),(1910,102266662002780),(1911,75263454537274165730443410),(1912,68727060938793),(1914,113811936993429),(1917,66499000698574775524999317),(1918,127005942538415),(1919,990912328102273183),(1920,9298194909239335002148),(1922,72241656461039561644245155),(1923,8633553650942625546268),(1925,9445854494003337691289),(1929,102816216891560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2422355 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37c623285cd07a1 0x296a6fdc25b0441 0xce41ef4e0d831a 0x11cc29d8159097a) (w 0x144412b88289c5f 0x20a63b5840d0de6 0x23c264bcc9718e9 0x1aca719c2990536)) (q (w 0x22b2722c50d0c16 0xd242db4e538bfe 0x69c24b4e579696 0x241403c817902ee) (w 0x1b1c21082f104c2 0x125a0bcc3110d8a 0x35f20bbc07302ee 0x5dc03c82f3016a))) (q (q (w 0x1b1436384210032 0x196a0bbc1790622 0x5e625584af083e 0x5da210c7ab0969) (w 0x11741fa41778daa 0x17dc3db868f069e 0x1b1c2988aa8869f 0x219c16c888c892f)) (q (w 0x14ec1ac87fc8a63 0x35f63c788868ffb 0xab272dc46d1331 0x39760de8dd90182) (w 0xac1548161168d 0x3762002c1b7000a 0x3a462d4b4781ce 0x35066a085609ceb)))) (q (q (q (w 0x37c24e4c9c918b5 0xb4c5aa4df1809e 0x229c01088b29cef 0x310273dc84b10c2) (w 0x10145444c418afa 0x337c32486b31d03 0x1c2437a87850c32 0x14ec4684e8991de)) (q (w 0x3a6657784d89d2f 0x3a6e3298651155d 0x3a960f285c11881 0x2332293c1650a4d) (w 0x237a754c8cb14ce 0x122c5b148df8c76 0x6bc32e4eb1891a 0x195c55741af8b6a))) (q (q (w 0x8e433b4eb58caa 0x3ade13581ca8473 0x156e362855b0d95 0x35ac32e8449099d) (w 0x14b425744499656 0x5fc2b146c581d2 0x13546c284ce9ad7 0xe8426785491d7b)) (q (w 0x2cac2da4ec38afe 0xf22595c58103d2 0x3b3a762c39506d6 0x17da6fdc1c31bf6) (w 0x8fc17b45f79ace 0x33406283549d93 0x11b4680849b0e52 0x1fb40e3832086ab))))) (q (q (q (q (w 0x331a190ce87057a 0x3ec1644ad995b2 0x2c2c6b48e931d9f 0x28440be82f29d27) (w 0x235a0becad9026e 0x3bbc17d86b516ce 0x8343fc807502fa 0x17cc0f885fd0426)) (q (w 0x1a7c317834d04ee 0xb2407d8b630b06 0x1b446b48637058e 0x1b0436c8e93002e) (w 0xbca07dc6d91d5a 0x5f603a8a11170e 0x83640687cd16c5 0x5a06fc0df16c5))) (q (q (w 0xa9425042138a46 0x22c41d888aa8f9b 0x68c0eb480d915e 0x37fc309824e95b3) (w 0xb840738132849f 0x1b4c2998c8c96cf 0x10742584b879b32 0x3a4e67682b3095e)) (q (w 0x121c5b14edd8d3a 0x2d41794ee38912 0x3b8c34f858316c6 0xbc4543823f0582) (w 0x3bce74582ba9ddf 0x17d42fd841507e9 0x3be65638ee29def 0x1a742fa84450bf1)))) (q (q (q (w 0x1b841ad86f49e07 0x18fc683866686b7 0x36c62e38db09a0f 0x323a784c17f059d) (w 0x163c62282af02ca 0x149a786c0cf0056 0x3c3424f88310d32 0x2d0a293c0cf0c26)) (q (w 0x1a6463348318daa 0x2e44156840b06ba 0x6f42b78a510b2a 0xa6c17f8c8e98cf) (w 0x2e44156802b055e 0x19343278aae9e1b 0x48405380d68c9b 0x1b6400740a7823e))) (q (q (w 0x742c08b4a81af 0x111c0c38aae9697 0xe946e289789e1f 0x37162e28e0492f3) (w 0x38e07182d30579 0x1b32788c6370f6d 0x318415746cd8a56 0x168a630c02b1722)) (q (w 0x15ee2bd869b0346 0x219a78ac3b110c9 0x5cc6ab4f178c0a 0x1cca6abc41900ea) (w 0x1cce217822b00fa 0xe6c479844b1d79 0x14ec4644f198b86 0x41401f4f1b9182)))))) (q (q (q (q (q (w 0x3a6c4df8aae807f 0x2fe05f8b62820b 0x2124dfc6d30d49 0x38a442d40858afe) (w 0x21d2714c86f112a 0x11b44394e7b9cf6 0x2e1c3e34f1d90ee 0x844414b878da6)) (q (w 0x21b442c88851086 0x14ac3c08dd89e3f 0x19f400b47818f8e 0x19f64df85bd0da6) (w 0x2212790cca71101 0x32345c3850114d6 0x220433e88890da6 0x32364df85c91106))) (q (q (w 0x73c0c38d6f0961 0x21d20e7c4cf09aa 0x1a6423488611cba 0x218c72e88769e47) (w 0x26fc2e58f2308e6 0x368c34c84690cfa 0x2a8c08b4da38da6 0x2e1c3e3c7c70d3e)) (q (w 0x17245a18973196a 0x11a436989bf0b7a 0x217a5c3cc8d1b46 0x22926d1c86308da) (w 0x225272ec8a908da 0x3c965c38f23994e 0x368c34a81bd1256 0x26fc2e48e5d0b96)))) (q (q (q (w 0xf272ec67d170e 0xb545758801144a 0x1b4c5a18e5d1e3a 0x2e1c2e58abf08d2) (w 0x222201ec9bf0cfa 0x19f401e8f2508da 0x28961b18a38807b 0x2ddc5128ca710dd)) (q (w 0x213a512c9bf0b96 0x289443c88650042 0x2d0c4df85bd0b96 0x289631586d3191a) (w 0x17245128ca71125 0x17244494a25937e 0x14ec4444b77937e 0x266444b4b87910e))) (q (q (w 0x16f45bb88991136 0x329c01e867d137e 0x11f43e38cb4807b 0x26fc2e485bd112a) (w 0x323401e8b43144a 0x1b4c4b98ca70da6 0x19f6553803d991a 0x135a369c1df1271)) (q (w 0x1aa23e3c3a3021a 0x351a4ccc6a519d2 0x26fe1d3843b011a 0x15a4512c45d0ba9) (w 0x2a9a0b9c173154f 0x5ce3528173032e 0x1a940b98a250ac1 0x10646ab819682e7))))) (q (q (q (q (w 0x15a42318536944b 0x21aa29bc1970d06 0x21122b4c87f0042 0x1cc0e88a7f1c52) (w 0x1214771869d0a6e 0x135c0858173144a 0xb643528487137e 0x289401e847d0d52)) (q (w 0x26fc26b810b02e6 0x5ce24386a905b2 0x22544518e4d1c35 0x29fe30b8c9a8a6f) (w 0x215c282828706aa 0x21f443b887310e2 0x203c3ed87a110f2 0xfd40be84d686ab))) (q (q (w 0x8fc6828f0300fe 0x17f430088cb00ff 0x2334431863d1456 0x121c4ed85051c16) (w 0x3b8c0cc83550912 0x22e20bec48508fa 0x28ac2fe860100fe 0x22ec45b885f0c7a)) (q (w 0x11f4244848702fa 0x3b8a0bec4851dc6 0x1214244848700fe 0x22f42b488b080ff) (w 0x5f623e853702fa 0x17f4300807f10a1 0x20fc31e82870cd2 0x5f4429884f10aa)))) (q (q (q (w 0x267a0bec47d0a6e 0x3554716816f019e 0xd5478088b086ab 0x87c0d88e2d0366) (w 0x1b540be82d903ba 0x3b8c34e81730db2 0x2ad20b9c05308fa 0x5cc7718a150996)) (q (w 0x2f5c21f8d4082fb 0x42c3518a17144a 0x7ac55a82c70996 0x5cc0be85bd1dc6) (w 0x5f604687c682e7 0x171410fc47d1e3d 0x37440a7435582e6 0x69c0a7cd1f1422))) (q (q (w 0x5f44f382950442 0x37ec247892f0912 0xb940ef869d00a6 0x3b8c0b983550d56) (w 0x24c0a78b2a852b 0x77c6b182950cba 0x24bc24786ab05ca 0x3b8c34e817d06aa)) (q (w 0x357a0a7c1730912 0x5cc0a7892f091e 0x135c750810c82fb 0x172c6af86d5137e) (w 0x53c0b98489090e 0x1b642ea410d82fa 0x43417286a9052b 0x4360b9814f02fa))))))) (q (q (q (q (q (q (w 0x3b8c14b8d81158d 0xb920a7c4850912 0x2ad410f417397e6 0x17540868b7b1dc6) (w 0x1b645f9899882fb 0x2dec244848702fa 0x5f608685490a96 0x8ec11688fd0efd)) (q (w 0x1aa410c81b1092a 0x76c50f8d5f0daa 0x1a740be85c50b96 0x152c5578b7b1dc6) (w 0x357a0bec10d0a92 0x8e4355817305b2 0x15240be892f091e 0x4342638b7b0a96))) (q (q (w 0x43624484870d3a 0x4d20b9ce2b1129 0x4d623e848905b6 0x22420bec9311115) (w 0x4d40be888f11ee 0x4d4436810d00aa 0x22020bec10d00aa 0xd8c4f7888d192e)) (q (w 0x4d423e88851106 0x223c08686d500aa 0x15409a817d007a 0x26e4445417d821a) (w 0x3b8c0be8dc505c6 0x1b54785417d821a 0x26e436a8d5e83b7 0x8667718c9f05c6)))) (q (q (q (w 0x17f474a853900fd 0x166c4408c9b1cd2 0x76c14388910cc6 0x86402a813510b2) (w 0x5f42cd810d0cc6 0x5f6418888e80ff 0x26e402a41db807a 0x43477182db026a)) (q (w 0x86628289da826b 0x221424288891122 0x4340ed886d08fa 0x4a03fc07f026a) (w 0x2ac209ac6d5001a 0xc6a09ac1350daa 0x76e0ba8269056e 0x339a10fc3a11605))) (q (q (w 0xf420a863104da 0xb7c473423b9a52 0x3b044aa888085c7 0x8ec0098581158a) (w 0x16aa11dc135002e 0x5c11d8b630916 0x2acc2ce423b826a 0x16045b1435580ea)) (q (w 0x1b543bf443f8afe 0xf409a80130476 0x122629c82508477 0x39bc5c981a91542) (w 0x123436186c704da 0x8ec009877f143a 0x1b5401e8135002e 0x1b544d3877e8353))))) (q (q (q (q (w 0xf409a80130352 0x15c444e41358a36 0x8ee78c897c8353 0x8ea245c37914d9) (w 0xe6c0218a151dc6 0x2ad211dc5c30087 0x23a44008deb099a 0x3b8a246c2db16b2)) (q (w 0xb6c081848d1362 0x3b9a24ac88f091b 0x295a21fc43f0b4e 0x131e17088110aba) (w 0x223a07ec0fd1b9d 0x4c44f44cb9686 0x1b544704537919a 0x238410c85368ad3))) (q (q (w 0xb1a29bc49102fa 0x120c5b185ab83d6 0x2c4c2be8b0b0d3e 0xc0444782db0d6a) (w 0x132c29b88bb0ad2 0x44c00c87ec8a6f 0x4c0ca81930642 0x30446681370266)) (q (w 0xd8c513849f0a0a 0x125446288bb1c8e 0x132c36a88e1115e 0x7c1708cf300aa) (w 0x32aa089c53710fa 0x12fc5b388cd01e2 0xb8467980550226 0x231429b887d003e)))) (q (q (q (w 0x14d45544113892a 0x241436141378d8e 0xc8609b83130f5e 0x3c0c2fa8bcb0cbd) (w 0x2b5c5b1869f047e 0x5f60be88e0892b 0x3ea1b9c373002d 0xdcc46689a70a76)) (q (w 0x39dc46282db1326 0x44c0be86af113e 0x3bc2fe86b481f7 0x3be1808017039a) (w 0xb6c0898b0b0929 0xdcc6818a7686e7 0x1abc35a85fd1626 0x2334180811311aa))) (q (q (w 0x21f4360811301de 0x5f416d8ecf01f6 0x3a1a077c88f113e 0x131c4d340fb81ce) (w 0x5f602a87f108fa 0x1a5435984930b21 0x2abc32a89c486e7 0x1c7c414818e8927)) (q (w 0xc045fe86ff106a 0x11ac4af44958a1a 0x132e0948492898f 0x2d8a29ac53b110d) (w 0x44229bc8051616 0x59c76440a18142 0x3044463411182e2 0x59e47088d711a2)))))) (q (q (q (q (q (w 0x11b428184030935 0x11b4281835e8807 0x15a60c5856286bf 0x238443588251161) (w 0x21ac6e488b08cbb 0x22ac41288d48eff 0x43a3e3c865109e 0x640a8410f8032)) (q (w 0x6e00d81508033 0x2d8a052c0a516c5 0x120c5b140b5816a 0x2de05b8b6282a3) (w 0x2d8a0a6c14d16c5 0x3745b140db81b6 0x36606c8b6281bb 0x2d8a084c10916c5))) (q (q (w 0x4f45b14147828e 0x50e0a18b62827b 0x542070c0e116c5 0x3b8c71f41518902) (w 0x1fc62958b6e8907 0x241a243c4871d85 0x51c20948019dc6 0x20167718e988827)) (q (w 0x238a414c56f1a0d 0x18c127483f8ade 0x238e7518700849f 0x7ac473c1510d3d) (w 0x29b22d4c5a9120f 0x10ee233843b0a92 0xd6a40ec5a71039 0x249c2c98591036e)))) (q (q (q (w 0x1a5434c809c86b7 0xa6c06482ac813b 0xa8e1518d0092fb 0x14e426687a30da1) (w 0xbf40df8c5e8f47 0x337c380499f8c26 0x2ff24f3cd191363 0x102c3594a1d9c8a)) (q (w 0x127250fc50d144e 0x295e2878a25819a 0x29de2a5810112cd 0x11b42718c350275) (w 0x34b42ab8a6c9543 0x29242e1839b079e 0x2a9e4b18051168a 0x2aa644a8d431231))) (q (q (w 0x2eac5ac81e115dd 0xfa40524ab19dc6 0x184c0dd8a3295af 0x2d8e4a78b3e9657) (w 0x2dbe0db809d18ad 0x119c046843d1dad 0x2dde4188880887b 0x1b645a14b7b9146)) (q (w 0x220441888a31c9a 0x33c48b4b939136 0x35146fc886f092e 0x228c6d986d51b76) (w 0x125e422889f1c9a 0x228c4b985051dd9 0x125c48bc03d0db2 0x1aa416c85d4892f))))) (q (q (q (q (w 0x393445186d5091e 0x226444a8497122e 0x22045c980171136 0x125c5bb867c892f) (w 0x245e44d8e4d1146 0x37c346828d00f1 0x17245f08a99077a 0x23d423085fd09d2)) (q (w 0x153c6de83a70c9a 0x3b3408489250a9a 0x2c3c48b803d1146 0x125c23e8b1d10de) (w 0x36f40858924851b 0x3624484830b0c9a 0x160c1f9876d0426 0x84e24b8917051a))) (q (q (w 0x2f84146c3530b21 0x84c44e860509e2 0xf4451889b0ade 0x245c06b8497122e) (w 0x310c6d042139102 0x23d45df861913b6 0x25cc007886f10b6 0x84c44c88810db2)) (q (w 0x226c3d488170fc6 0x84e48b803d1146 0x1bd428587e91131 0x22744ed8ba911de) (w 0x23d45df86190c0a 0x1a94437885b0b92 0x1f8c4b98b43001e 0xf445187a9102e)))) (q (q (q (w 0x245c44d84970db2 0x84e4408213112e 0x19e09b80671901 0x133a185c0f10989) (w 0xe9e1cd84850a86 0x227c66d894117f9 0x1f8c5a283bd8db2 0x143443787a9102e)) (q (w 0x141444c83a7112e 0x1186109848f1146 0x205c3f183bd0d49 0x123c451886f0f52) (w 0xef624788a30a1a 0x16d431b8de30111 0x16040f580150082 0x220410981090216))) (q (q (w 0x22642a1896d0c46 0x121c03f88a30a0a 0x11841de8897091e 0x23dc5bd40898426) (w 0x17142e1889f02e6 0x84c43780890b7a 0x31424f40898922 0x2de42288030877b)) (q (w 0x58c0238825140e 0x227c40b87e3093e 0x269c42283bd1262 0x124472183630426) (w 0xef642d8089112e 0x14344a08b2b0e01 0xef436a88a30a1e 0x227c3d488170fc6)))))))) (q (q (q (q (q (q (q (w 0x216c44b82131262 0x84c04489491126 0x22743ca8898877b 0x123c45189ef0a0a) (w 0x11861098931113e 0x1b5464089ef1139 0x125e1098931113e 0x188c267881d1589)) (q (w 0x141444c84850a86 0xd8c23084971146 0x2241de88930a02 0x264c44043bd8426) (w 0x84c04483bd0b86 0xef620b843a8113 0x11f45f086c518b6 0x125e58780e088c3))) (q (q (w 0x20c4262c8f71145 0x22041098931113e 0x22433e889489d3 0xb3a274c86f09d2) (w 0x13a426244f193a6 0x84c498889f10de 0x1db623e890a89d3 0x264c16a85a9058d)) (q (w 0x225444084e90b53 0x382044c2130112 0x13a6718869f0afe 0x16aa2d4c5a90425) (w 0x1b5472a479585aa 0x1541348bd100f2 0x37145a180fb1912 0x22023f1c2d50fca)))) (q (q (q (w 0x7c0be45a98b52 0x242636a8b448fd3 0x21bc44f86d50989 0xb6c5a18bf5098b) (w 0x245e2d482131102 0x227c41289091125 0x245c4228213007a 0x2245d688a2904b)) (q (w 0x216c41285a910de 0x22022d4c5a91a8a 0x16a610985a90082 0x2d0a412c9310425) (w 0x16a44378173098a 0x126a0b9c881104a 0x224c1b186950112 0x21ba262c5a9112a))) (q (q (w 0x123c4c988a311ee 0x227c10984c50b86 0x5ca262c881104a 0x296445186d512e6) (w 0x84c4408041098a 0x227c2d4889506c6 0x84c4848893104a 0x224412875e82e7)) (q (w 0x2652044c1731146 0x2e1464841738a0a 0x32c2109ca1b0936 0xa8435a44c58b1a) (w 0x16a62b7869b12c2 0x122412c647128d 0x101c25183bb019e 0x2d9437686f3081a))))) (q (q (q (q (w 0x27640de81bf036e 0xeee1b186950b2a 0x10141ad8b750975 0x37a225dc063081a) (w 0x191c67d49178dae 0x10741b8496d931e 0x2e40c1801a940f 0x2b140c18018958b)) (q (w 0x2dde3028850958b 0x22b25bdc6d9134d 0x181445c4b938c0a 0x2f2e30288c2975b) (w 0x186c41789b111a5 0x186c7834bd78c0a 0xe8c6c54bf38c0a 0x23ac7714bf58742))) (q (q (w 0x3f411c48eb8d3a 0x23ac26a84cf0202 0x40647584d481fb 0xe8c08580150211) (w 0x87c08442398742 0x1414151421f9d36 0x30d62948a988547 0x29aa640c60511a5)) (q (w 0x103c2b14a6b8a0a 0x2ad477f8a9702fe 0x52c637828b0682 0x3a6c1478be88517) (w 0x7946c685bf155e 0x15fc01f82ce8683 0xd040f2879f0b02 0x1cd2207c5fd1626)))) (q (q (q (w 0x14fc4f28bf301e2 0x2ddc4ed840d0da2 0x2adc1688edf05ae 0xb3a207c40f0c6e) (w 0xd042078bcb0216 0xd0658985fd03ca 0xe6c50a8ee309a9 0x87a207cb130b7e)) (q (w 0xe6c50a840f0216 0x31da10fcb130b7e 0x3a6c5818e7f00a2 0x2c4c2df8a150682) (w 0x2c4c2df8c76881f 0xd0420780ff00a2 0x544f68774881f 0x343428b856302fe))) (q (q (w 0x1abc2358473175a 0x14e458984650b7e 0xe5407884c10986 0x2f2c20783790732) (w 0x16c4167417f843e 0x11c40a382f4881f 0x1a34149825b04ca 0xb3c0f685b1155e)) (q (w 0x16fc2fe8465156a 0x2e4c0bf83411626 0x16fc50a841282ff 0x2aba12dc4711626) (w 0x5fc12d8e9b010e 0x21e5898b930b7e 0x14042828eff1a19 0xd4c5498bad144e)))))) (q (q (q (q (q (w 0x119423883c91d8a 0x15fc33b821f1796 0x1abc58983950b7e 0x11c2043cb93010e) (w 0x116c346817f9e26 0xd04043808f0ca2 0x2c4c2fe8b930b7e 0x32ac27f8d0c810f)) (q (w 0x111c4f280f10172 0x194435781e50b72 0x15fc2c0869d1626 0x343210fc08f02fe) (w 0x1e7c0bf425b95c6 0x2c4c328808f043e 0x14e4145889c82ff 0x18143c786d11a1a))) (q (q (w 0x3a6c32986510c6e 0x103a10fc6af1626 0x3a6c10f8bcb0216 0x2ad4771428b9626) (w 0x2f2c2a5810b09b2 0xa2c5898e9b043e 0x17040f285b8843f 0xfb46818d0c8517)) (q (w 0xe7465d832b175a 0x74c5778aaf0412 0x47c2bf85bb179e 0x11c078810b0212) (w 0x285c77188e916ee 0xa2c78b80870d5e 0x2aba195cb13043e 0x3aec1a0c5490a96)))) (q (q (q (w 0x285c771832b09b2 0x56c5f9432b843e 0xee408f840712e2 0x2ddc78b80471b96) (w 0x3c411c81030b82 0x21c58989d3059e 0x335211cc32b06f2 0x8e40858ab51dc6)) (q (w 0x2aac0bf83a48473 0x17043cf828b0afe 0x21c1d78b130bfa 0x5fe11c8bcb043e) (w 0x11cc285895f17e5 0x6f4404421f881a 0xcae4ed840d17e6 0x1a642f88b531079))) (q (q (w 0xcac2638cf7125a 0x276c604840d043e 0x11c7398b768657 0x131c4b883b9175a) (w 0x271c5bb43ed86fe 0x57c0b18bad1ce6 0x34341f68bf3105a 0x87e357840d043e)) (q (w 0x1abc1bf83ed04b5 0xdfe18286b684b7 0x186410f83ed97e6 0x3c5c1958edf04b6) (w 0x8e45e5808702fe 0x87e64080879662 0x2f5a11cc50b15cd 0x2a5410f8ea3135e))))) (q (q (q (q (w 0x1b644b9425b810e 0x118c20e8c5a8657 0x1076517840f80ea 0x3a8c4d7882f1361) (w 0x87c0438a95104a 0x13fe1698c8688e3 0x16c60c68163138d 0x190c30d847113ce)) (q (w 0x2c4c33188250da2 0x2a5410f8ea3135e 0x11c635880871402 0x17c630c850b17e5) (w 0x26c418289e70d6d 0x168c412861b16ae 0x11d423b89f91d46 0x2c4c3318bcb0706))) (q (q (w 0x21c10f8a95135e 0x11c4500854088eb 0x3a8c25b8d2316ee 0x17c468686b11662) (w 0x21c54a8475104a 0x20941f686af043e 0x21c54a821f0c32 0xf841ab833c87db)) (q (w 0x23bc057873f0dc2 0x15ec5058a6315c6 0x300434d8ba913f2 0x26bc30c8bcb0706) (w 0xfb4043821f152a 0x2d642388b7686af 0x34342a085430292 0x1adc5d6850b08fa)))) (q (q (q (w 0x2fcc02b8305105a 0x3a8c1ab84b70c32 0x1abc0438a95104a 0x1ac424d4357843e) (w 0x11c62a58d1a87db 0x4ca23ac5491ab9 0xf4c19f80db1cfe 0x13c111846515fa)) (q (w 0x13dc34283c88be3 0x1b442cf853906f2 0xcb413f868d0c6e 0x142c0af8d0d08fe) (w 0x20b435b8bad0a02 0x87c54a85fd060a 0xd5c5c98b1308ca 0x96a329c0870d5e))) (q (q (w 0x21c54a865312da 0x2b3c12d4653843e 0x194c016896d1a1a 0x87c0438a950d5e) (w 0x34e4330421f8d42 0x1ab434986890436 0x17f436c84650f4e 0x87c34385c9010e)) (q (w 0xd5c5c98b130d5e 0x26f4687421b822a 0x87c343821b16ee 0x1abc58983571726) (w 0xb8447a87f48437 0x38d4443425b822a 0xd4c62843579116 0xd5c329c5910d66))))))) (q (q (q (q (q (q (w 0x15c449785c91106 0xd5e446821b1262 0x2ad2330c57f0211 0x8fc5018aaf1c1e) (w 0x1a7c03881511a0a 0x33c45a46778afa 0xd8c7014685909a 0x1ac64a888b88d0f)) (q (w 0x2ccc05b8dcd1a11 0x30823d3c69f0fda 0x1fd66cc84b50256 0x3bc12d860f1121) (w 0x224424786ab0d82 0x21b212dc48f0d82 0x1234077889111ee 0x49a41ec25b0baa))) (q (q (w 0x357c2388b590a92 0x96c41e85c500fe 0x3c2c21f869e824f 0x1fc12d81270daa) (w 0x49e34e843e80ff 0x357c12dc9b91561 0x269c36a82e10baa 0x3b8a21fc07f1c82)) (q (w 0x20f62be869f1226 0x24b64ca85051111 0x22407788850026 0x1234448843f091a) (w 0x1fc4d386d5087e 0x14a45ec8a6c887f 0x11f44088d870aaa 0x1fc4d38e41087e)))) (q (q (q (w 0x249470c856280ff 0x1a7a21fc47d0d8a 0x105c21f8549103a 0x11f403f8bd90a52) (w 0x23440e8bc2887f 0x207623e86c51ae2 0x35dc0f081dd0739 0x13a42ea49519d8e)) (q (w 0x35b440e847112a2 0x10fc6f684b10956 0x11f403f80530d46 0x207671880e0887f) (w 0x11f429483710962 0x207454c4951890e 0x10fc23e848712a2 0x1b5421f89931abe))) (q (q (w 0x374c77e85d4887f 0x2a646b782d51326 0x15242a58555155e 0x1fc21f84cf09aa) (w 0xdc4258443f88fa 0x13542a58d6f129a 0x1a7a40ec47d099e 0x175440e894d8b4e)) (q (w 0x11844b982df0a52 0x1fc21f86a50d52 0x253465a42df88fa 0x1a9416f847d00fe) (w 0x238467288dc887f 0x10fc4a6899688c3 0x10fe352847d00fe 0xb3a4a6c47d1839))))) (q (q (q (q (w 0xe8c2d68419099a 0xb6423885d51ac2 0x11f403f894d087e 0x10ea20cc6a90d4a) (w 0x2a646b0856b1c12 0x200221dc07f17c2 0x1e8a21fc94b1672 0x14b421f84b1022e)) (q (w 0xb142ea843b0a52 0x1aa416f807f05b2 0x133c2a584d50d4a 0x30d221dc47d0832) (w 0x152c21d881d1ade 0x1fc20c84cf09aa 0xbd4044441988fa 0x10fc03a8a2e8877))) (q (q (w 0xb7c54c8be108fa 0x169c5e145ad80fe 0x335427882e50d56 0x2ce44f68c3d08fa) (w 0x1fc16f837100ea 0x2f842d6833f1532 0x8843c8843a8b4f 0x37742d385c503c6)) (q (w 0x2ce44f68c3d19aa 0xdc403a80eb1422 0x2a645e485ad067e 0x11f403f805317c2) (w 0x3ae16f84190daa 0x29b46198c1b0961 0x1554294852d124a 0x1fc16f841901d6)))) (q (q (q (w 0x354c34640eb88fa 0x190461b40938126 0x10ee48680128833 0x331a2d3c5c71305) (w 0x23622d6c7751792 0x3bc33e45d593ea 0x20042ea88e09003 0x1bfc6718c368bab)) (q (w 0x20761ae85949003 0x325a486c3631629 0x17bc27e49258daa 0x1a7c587820d029a) (w 0x34ac46b420d88fe 0x206040820c8bdf 0x1aaa106c2d50145 0x56c5af494d9236))) (q (q (w 0x142c2848f0692a3 0x232c32086b3178e 0x265e72788d911ba 0x142438049af8c76) (w 0x1ffc3598bc70a16 0x233432288330f8a 0x2b444cb8e4f135e 0x4c0444701932e)) (q (w 0x1c04316891b132f 0x2a0c418888c8e03 0x170c2e287010c76 0x9d24d7c29f1d4e) (w 0x170c2e289af01de 0x22213ac29f1d4e 0x26be5d085c582ee 0x26ba4c6c98d0b29)))))) (q (q (q (q (q (w 0x232a13ac70104ea 0x19f24d7c8cd0c76 0x14ac3b98c030fea 0x22433ec6d50d52) (w 0x135213ac2750e02 0x9d435247018212 0x26f616a888c8feb 0x2b8a3fac6d50fe9)) (q (w 0x160407049e786f2 0x26f435549ed8afe 0x2e824dec2750c76 0x1fd446e89bd11ee) (w 0xc042ea49bd8c76 0x264c44745d5937a 0x17545d0827584ea 0x26f413a45d5937a))) (q (q (w 0x4c68189ae84eb 0x9d45d08301113e 0x9d62ea8793137a 0x26f413a87f511c1) (w 0x16d41d18b0c84eb 0x175634e8ee30b66 0x9723faca070961 0x26f62c0857f01c2)) (q (w 0x239a4fcc0e10579 0x26f616a8795137a 0x1542478c0f311e1 0x5a501c08f0116) (w 0x1da4229400d801a 0x28be50882f0940f 0x17d42fc844507e9 0xc3c7888ac294c7)))) (q (q (q (w 0x3b7407082c09507 0x1e543d34a978b0a 0x28bc531479585aa 0x1a7c5858151047e) (w 0x2a640928c3c8f4f 0x1ecc2ac4a2f97c2 0x120425784ab01ca 0x24e04985f49557)) (q (w 0x2b0e23e8e931ddd 0x1aca573ceb10d3d 0x2bbe1d8860f1c16 0x14ec57ec3b111a1) (w 0x3152581cbff1e36 0xb542418e7713fa 0x2c0c57788910907 0x27f629c8e2d002e))) (q (q (w 0x14ec5108483111d 0x14e44fe88cd11aa 0xb546984483802e 0x5c4668bff111e) (w 0x2a1c34e87b693fb 0x39a416a8aeb163a 0x9d44fe8eef061e 0x3bc04486d10c6e)) (q (w 0x38b457785ee93fb 0x5c24189fd0da2 0x265c5c386d08907 0x7c55385c31326) (w 0x24b444249fd8906 0x120c2e189931122 0xf4c2af8188925b 0x124c18f84f509de))))) (q (q (q (q (w 0x1a7c05081e91b6e 0x16d4496801315ce 0x27f431b82750afa 0x1442e18993168a) (w 0x223c241801f154e 0x7e24185c31326 0x28600e858514c5 0x5760ae81610241)) (q (w 0xb220f4cee308e1 0x2aba18fcefd1dd2 0xb3c55a81ed03d2 0xccc66e41e98206) (w 0x1ba437b871d0dca 0x13be5c18e068907 0xe2c216843309c1 0x13d628084b4885b))) (q (q (w 0x2c7c16080c10945 0x157e0388aae8947 0x382496c2d7172d 0x337425049fd9616) (w 0x2a9e7718b8e9443 0x276a19ac335066d 0x74210433789ea 0x1e46b689648843)) (q (w 0x2b9e2be8cae89eb 0x7544c384350715 0x2b8c4624aef97e2 0x16ec6f182ca961b) (w 0xbec5004b138afa 0x378a5bbc2c11663 0x1b7c40d4b838216 0x26404d8c268dbf)))) (q (q (q (w 0x2e1e10d86b49037 0x2cc415d82d31025 0x25404b8121100e 0x28025bbcb770182) (w 0x2ddc7474a018602 0x2e4e1a98a2696ef 0x2dde5bb81b31711 0x302a5c4c36b0955)) (q (w 0x7246e14bad8c7a 0x349a5e5c0e7151a 0x117c1b483cb06f2 0x4cc03c80f11cfe) (w 0x7240e2804f15ee 0x1b7e36f881e97af 0x208c36f8bd71d0d 0x207c5bb880b04b6))) (q (q (w 0x17f42ce883a97af 0x20cc22f866d1036 0x26404d85f107a6 0x2665bb880b009e) (w 0x171c4198bad16bd 0x286c28080990b9a 0x15c02c849f06a6 0x207c235807b00b6)) (q (w 0x2f5c060825b1046 0x1b7c5bb880b1796 0x2665bb880b1796 0x167654681c502a1) (w 0x36c1a18349079d 0x209a111c04f0446 0x20cc5af802d1822 0x1b7c11185cd0b8e))))))))) (q (q (q (q (q (q (q (q (w 0x16404c859d17ae 0x1a8403d805b00ae 0x2ddc405825b1046 0xde42e38bc4805b) (w 0x7942be85bb1306 0x18ec31e882f1056 0x2ddc40580950136 0x2f2a04ccc0b0c6e)) (q (w 0x2cc415e409b8b3a 0x25404b81210182 0x201c5bb880b05a2 0x2ddc40582d1005a) (w 0x2561308178805b 0x25e163892d059d 0x205c5008ca71075 0x20ca016c02d101e))) (q (q (w 0x1e2016c02d0132 0xb440940998286 0x5e634e8e56805b 0x204a111c0e91cf9) (w 0x104409425b85b2 0x2ddc405802d106e 0x20cc1d8883a8693 0xb43548836879f)) (q (w 0x1b5436c83ce8b3b 0x15c02d834916be 0xb441b805900f6 0x2ddc405825b0b3a) (w 0x2cfa016c02d106e 0x3a5c46340578a1a 0x16e6b387f880b3 0x1ee466803d119d)))) (q (q (q (w 0x51c09f83e900f1 0xb2209fc23f046e 0x1b5400640b38166 0x1edc11f8788801b) (w 0xd2616b89b884b7 0x3a8a1e7c54916b1 0x264c3ef459d8ade 0x1faa36fc8f70fb6)) (q (w 0xb7c3f38789973a 0x23dc36f87db0b86 0x1b6436a87ff1006 0x16743fb80350076) (w 0x2d144bb80ea85bf 0x1e242ce87f705be 0xec16f8b450fce 0xb7e2ce87f7006a))) (q (q (w 0x1e2601a803b1739 0xdc26147f98fd6 0x201e01d82df0fde 0x1fcc0e68353076d) (w 0xd401d88070a76 0xb7e3fc82df0fde 0x200c49886df0ffd 0xb7c3f385c3091e)) (q (w 0x3f216fc59d0fee 0x23ca36fc5c70736 0x1fe61cd85c711d6 0x39dc3e98329023d) (w 0xd401c8209006e 0xdc61442098fbe 0x2f343ed4807806a 0x8263f58acb0412))))) (q (q (q (q (w 0x1f9a405ce9b1b8d 0x1fdc56586df0f12 0x8243eb87eb0b3a 0x203e50a86608f13) (w 0x201c3ed8ddf0fbd 0x8243eb87890fa6 0x8262ce87f70fd6 0x24f41cd880f1271)) (q (w 0x1fdc2e381e50412 0x7343f947898b3a 0x1ffc4f78cab06a6 0x1fdc01b803f1d36) (w 0x1fec4f282090b3a 0x28542dc857d0afe 0x1fdc2e381e50b6e 0x16de3c487ef0b3a))) (q (q (w 0x4743f980c10ee9 0xdc3f5c03b15c6 0x1fee3f78209006a 0x1fec3e982d7063d) (w 0x1fdc3c485b70732 0x48c25a45b78b3a 0x14e43f985170ac6 0x130c5718353089e)) (q (w 0x40c3f783b70772 0x82401a80370076 0x11a466c87f28f13 0xec3f78c0115c6) (w 0x31ec36d47fb8412 0x4246a38aaf0b02 0xe8c08584cd180a 0x113c06087fb0742)))) (q (q (q (w 0xedc1dc811d06a6 0xdc01d87890fa6 0x16743fb8209006a 0x1fee16f85b70fce) (w 0x301425a874b1005 0x3a940bf47ff8412 0x1b6c403c8f502ff 0x145c66985671006)) (q (w 0x130c57185390fe6 0x3040c587ff0fde 0x47408f8353089e 0xdc01d83b70772) (w 0x8242ce87f7006a 0x47e16f85b70fce 0x47c3e982d71b7d 0x1fdc3fd897b0fb6))) (q (q (w 0x2f8c08e42df8b3a 0x11a401a83b706a6 0x82428b80370982 0x16dc3f38ae30fe6) (w 0x1e246df411d8076 0x1fdc08e87d305ae 0x4762db87e70b3a 0x1f4c08f8ddf0fb5)) (q (w 0xb7c08e87ef126a 0x4762ce87f70412 0x81c3ed81b301f5 0x82401c8035179a) (w 0xe43f587d28073 0x1f5c1048035006e 0xe43eb411f823a 0x16ec59486608073)))))) (q (q (q (q (q (w 0x2abc0f686d10c6e 0x297c49e84750a72 0x11c42ce87f70736 0x29541db42df8412) (w 0xb7c3f38dcb0182 0x1fbc5d380390fa6 0xec08e87d7023e 0x1f7c1048035006e)) (q (w 0x37c09e817a806b 0x231c50d88bc806f 0x13542c085528073 0xee6bd839b0fa2) (w 0x4762e3857d0995 0x47e2fd84431ded 0x73409ec40f06e1 0x2a62104c0171ce6))) (q (q (w 0x4f425542df9ada 0x21e04386b2827b 0x1382005c0350015 0x14141c38d8f07be) (w 0x1d845ed856f0a76 0x2ea429d8ac90e12 0x2d5a1dbc02d006a 0xb437943b9805a)) (q (w 0x132e01686f48987 0x1922cec02d0ded 0xb437d4065805a 0x198601686e88b6f) (w 0x1f601a802d00f9 0x1ba601a802d0df1 0x1bce01a802d0e11 0x1bd601680350dfd)))) (q (q (q (w 0x1bde01a802d0e05 0x1be601a802d11dd 0x1b9236ec0350db9 0xd437046e5806a) (w 0x1bee0168bb68dc3 0x2d9237fc035124d 0xd45ca4703806a 0x1e260168c528e13)) (q (w 0x312a3e8c02d1905 0xd43ae47d3805a 0xd401682b88ebb 0xd401680308573) (w 0xb401a8c928063 0x11e601a84788faf 0x56601a802d02b1 0x1f6e01a802d13ad))) (q (q (w 0x1f7e01a802d19c5 0x1f3a3f3c0351945 0x2ff23e7c02d006a 0x15023f5c035005a) (w 0x2e2a2a0c02d006a 0xd426847ef805a 0xb459744d1805a 0xb45b047f3806a)) (q (w 0x1fee01688e28fef 0x27ca3ffc0351409 0xd456a4803805a 0x1c960168724901f) (w 0x204e01680351871 0x205e01680351761 0x206e01a802d191d 0x207e01a802d1515))))) (q (q (q (q (w 0x208e01680351c5d 0x209e01680351c65 0x20ae01a802d1d11 0x20be01680351e19) (w 0xdf601a802d06f9 0x20ce01a802d18cd 0x20de016803518c1 0x20a002c02d0009)) (q (w 0xb42934083805a 0xb41274527806a 0xd40168732849f 0xd40168a1c8e67) (w 0xb401a89b09077 0xb401a835a91c7 0xb401a849486b7 0xb401a8212892b))) (q (q (w 0xd401688008427 0xd401688f09003 0xd401682a291d7 0x23be0168e148547) (w 0x12ee01a802d0975 0xeee01a802d0775 0xb601a802d0905 0x2ffc29d8b031199)) (q (w 0x21dc54d8870806b 0x1bd4261448390ea 0x249e36e84c291e3 0x24b646489df1151) (w 0x130a49ac6e50ded 0x130a49ccbc7105a 0x1d32305c60d0c16 0x237c46d460d847e)))) (q (q (q (w 0x236e10d86b28e9b 0x95446fc1650df5 0x25ee20488de92ef 0xf723a6c2750e99) (w 0xffc26e84cb0006 0x1ad43598165049a 0x1be431e87d9057e 0x20a451186f30ec2)) (q (w 0x9362c285f88007 0x26d474d8d4b155d 0x1f6637a8c1287ff 0x2d2a162c2c5017d) (w 0x5e24c1c15103be 0x5e60a8847d03d6 0x1e5a4c9c73f0df1 0x5e434f47978afe))) (q (q (w 0x1aec75587b29363 0x26e607084ae936b 0x1afc4ebc2dd1bf9 0x269a35fc0e7120a) (w 0x264c1ef49df98b2 0x280611f88e693e7 0x27f21bbc37712a9 0x197442a49fd961e)) (q (w 0x18a631486c88cbb 0x3612364cda50d99 0x297c49e85bf0ca2 0x3e40974a059736) (w 0x250c0eb412f8326 0x3140184a1d8dee 0x295649280888063 0x2222545c3b11199))))))) (q (q (q (q (q (q (w 0x2a2e54588c90082 0x1b6454586d511a1 0x1aa416c88889517 0x9d46dc4a8b9516) (w 0x198c54588631196 0x2b2e32086f8951b 0x22223f1c7e302f9 0x2494546420d841a)) (q (w 0x218a03dc6a100f6 0x232c4688a8b18d6 0xb544444a8d80f6 0x1ec10688d095ab) (w 0x83654688771196 0x1b64466860f0d69 0x2222546c8d1134e 0x1ec15b8a8d15d6))) (q (q (w 0x2a365458ef305f6 0x1aa436c8ef11199 0x161411f87b70c6e 0x3bcc1878a8d0fda) (w 0x83403d88d110c6 0x3c443344a8d9516 0x15f450082f1061e 0x183c1d882871192)) (q (w 0x2a3435486d9119a 0x83403d88d110c6 0x2332546cad51516 0x21dc03d88d111ee) (w 0x192c3454ad5951a 0x25645574aeb8b7a 0x7c416781830c9a 0x8dc11e827115d6)))) (q (q (q (w 0x1b6456382f105e6 0x1ec46888f50bfa 0x2a2c5468877041a 0x33f20c1c88915aa) (w 0x994789832302d6 0x276c5cc86fa83e3 0x22a40de87b902aa 0x232430c861b1af2)) (q (w 0x17f40c181f115d6 0x23dc46686d911ea 0x2a2c4318a8d10ee 0x9c603d88d1041a) (w 0x284562864f1a2d 0x1e411b8c6f069e 0x8340f88aeb04e2 0x1b6444481831422))) (q (q (w 0x23dc46688f50bfa 0x234454688771516 0x96a03dc08900f6 0x17342f840a18b0a) (w 0x276c24a88f48307 0x7c6416846b12be 0x20aa106c7b91271 0x1bd410680631c8a)) (q (w 0x83641687b90da2 0xd4c19b425b8a82 0xabc62e80c10b2a 0x116c1e842718602) (w 0x39fc16543378732 0x1a74257434f85ae 0x116e5d1878e87a3 0x130224ac1eb1dc9))))) (q (q (q (q (w 0x27b425845f181e2 0x4c21d847f02da 0x344493464f8b86 0x5ac56249278192) (w 0x2a2e39886f892b3 0x7ba546c1511215 0xe9c00b41ef84ee 0x3a7c56388e6874f)) (q (w 0x239e33b857d0c6a 0xbe256ac0891db2 0x2d9c5e88a87158a 0x2b5425f87e301f6) (w 0x1b042e185bd00aa 0x69462a44bf9122 0xb6c07380fb0fda 0x304447047e39122))) (q (q (w 0x235c46382950b92 0xb6c3608b5500f6 0xa5625f88911686 0xa5413985fd1299) (w 0x224416d84bf0fc6 0x2ee05d869e84e7 0x22c403f8a69118d 0x38142e585ef1cda)) (q (w 0x9ce1398dc511ae 0xebc0758e5f1311 0x224214ac8d70bde 0x20445144bf9b66) (w 0xb5476c46c18a2e 0x1b04316894d1122 0xa5614a880d097e 0x12fc14a80eb02cd)))) (q (q (q (w 0xde44b78a6c82cf 0x23ac65546c18bde 0x1b0446383890af2 0x21543e4898917e2) (w 0x1ec2b785ef04e6 0x59c43588d7052a 0x59c020889082cf 0x22444de8ad4852b)) (q (w 0x8ca0b3c29502ce 0x8ce52f8a490b86 0x165214ac93102cd 0x107465a46c18fce) (w 0x25a4195827308fa 0x9ce0b386d9052a 0xd4c0e680590fad 0x9cc4638e5f128a))) (q (q (w 0x25a40078e1d10d6 0x59c3e486d90656 0x3e448829511ae 0x15bc4c64167932e) (w 0x1ec2368cf911ae 0xb5400788bd02ce 0x266c4aa42739122 0xa56448800f05aa)) (q (w 0x10414a81b30cb9 0x9ce44882731262 0x21fa14ac1dd0c19 0x33e442a82730462) (w 0x22f40b3807b08da 0x107674e8273801e 0x107472d807f118d 0x3c45e804111ae)))))) (q (q (q (q (q (w 0x9cc0b3807b1162 0x249c650441d9122 0x16545888b2b0aea 0x33e43e488e117f2) (w 0x22c4435800f117a 0x1ab42de8f008fc7 0x224413982db0db2 0x1f8c458800f117a)) (q (w 0x1ab643f841d1c3a 0x1ab63568b7b04e5 0x289c281850711e1 0x1fc46389411656) (w 0x107443586ad11c2 0x33e40b3807b04e6 0x3c45e87c91162 0xd942818a2682cf))) (q (q (w 0x18dc4d5827484e7 0x28440a382f2883b 0x352c1ca805b138a 0x170c2be801f083a) (w 0x17bc13a8db11ad2 0x1e3c44888a30c6e 0x231c03d8167001e 0x4c451405980b2)) (q (w 0x20ca02cc00f00b2 0x37fc5fc835d124e 0x235c62b894500b7 0xe9c03d846d0f92) (w 0x238443588bd00b2 0x59c00f887f1c3a 0x59c007823b001e 0x59c25f889100b2)))) (q (q (q (w 0x3c6bc8166801f 0x173c2e282e4801f 0x16636a86a9091e 0x32120b3c63b1b71) (w 0x227411dca510bfa 0x24240b388d310f6 0xe9e52a80591b76 0x235220ec5fd14a1)) (q (w 0xe9c43e89090476 0x22401e80591b76 0x114c333423b801e 0xf6c1eb86e10eca) (w 0xa6c58c85ff1052 0x19f46d18a7d0532 0x215c43388650112 0x295413a823b10d2))) (q (q (w 0xf402c8dbb1302 0x2424006807b075e 0x3c36a848f0b9e 0x321420e888a801b) (w 0x20c443688590112 0x123c2e7800d134e 0x3600786d51212 0x39245158363181d)) (q (w 0x19f413a88830bfa 0x269c0448925190a 0x3bc36a8831193e 0x24344424059807a) (w 0x1a9a11dc88d1106 0x15c454a88670a62 0x1aa2010c02113b2 0x27bc42943a785b2))))) (q (q (q (q (w 0xd8c01083d790a2 0x32142fe8925007a 0x3c00680590daa 0x36e41d3885c8043) (w 0xf413a88af115a 0x22ec1d38e4880b3 0xf4492867d02ee 0xe9c42b42758daa)) (q (w 0x8443e887b02ce 0x3401e805904ea 0x3c36a892502ee 0x321433e85fd0476) (w 0x224007800d124a 0x272420b843c801b 0xf60548a608043 0x16601480250941))) (q (q (w 0x59e4b18d79003d 0x244a0bbc21b11e9 0x7ce0f981f504f6 0x7a0facdb31abd) (w 0x23dc43a401f92c6 0x4c0b9807a8477 0x141469d82758922 0x35e400f801300f6)) (q (w 0x7e04486af0922 0x257c37c86e309c5 0x1b644cc427b8a76 0x105e4cb807a874f) (w 0x1ea20ec50518d9 0x9d4044443d8432 0x12fe248899684eb 0x11b400f8a2910e1)))) (q (q (q (w 0x14c625f807b0a0a 0x10f629884bf0879 0x229a298c3631105 0x1a1c23688ab076e) (w 0x124400b807b0a0a 0x2221dbc931003e 0x340c46d82fb1dde 0x1ec28286d9153a)) (q (w 0x10f44988491002e 0xb5405943b7876e 0x1ec55f841c8167 0x107600f8491097e) (w 0x32ac25fc4bf00f5 0x107416a82c901e2 0x9d4462441d887a 0x3b8a13ac3b7083a))) (q (q (w 0xbec34f8eef1c7a 0x9d468188db0ebe 0x9d6282843d076e 0x105a20ec3650fb1) (w 0x13b213ac49104ea 0xa1453f4417876e 0x340c17d8c228b8b 0x1abc40682750ada)) (q (w 0x10f416a83b7003e 0x105c248801700f6 0x15f410d8918803f 0x7e25f8275003e) (w 0x16042bf80db04b9 0x9d633a8b0084bb 0xe24270838713e5 0xe1e29d856f0fae)))))))) (q (q (q (q (q (q (q (w 0xede43d80cf10a1 0x130c20bcc430de9 0x22dc3d8885f177e 0x276c21ec5090a16) (w 0x5e00f8017116a 0x38b400b80d71109 0x3bea00bc01f0d5e 0x7343ba847f0102)) (q (w 0x17c41d644bf8a2e 0x1aac25f807b08e6 0x2ffc1c18d5f05b2 0x5dc357880d01d6) (w 0x2dfc0fa801716fe 0x1d2c1e841f58d5e 0x31bc6b642d9816a 0x173c66384ae8b9f))) (q (q (w 0x1a7c16c829f0d5e 0x2240bb8b0b161e 0x3a7c17842d9802e 0x5443d3823f0c6a) (w 0x1abc16c869d08fe 0x5dc0448017053e 0x246c6a488fa85b3 0x23c22e7c6d90d4a)) (q (w 0x263c30c89db0a16 0x221c5df88f50a76 0x1ec0fa88590f4a 0xb6414f83a70b9e) (w 0x28ba0fac01702ee 0xe9c0fa89db0a02 0x5c36c86a9053e 0xbe20fac2d91af2)))) (q (q (q (w 0x45c11b84b11792 0x1a7c09e85291ada 0x4f658586d91686 0x47c29681110ac5) (w 0x8fc47d866f0cfe 0x4f434e81510f4e 0x7d425f80891616 0xb6436c8d790d4a)) (q (w 0x5dc00b829f0d5e 0x4f434e87a68223 0x23dc47a88d50bfa 0x12fc088829f0d5e) (w 0x235200bc01702ee 0x5c044411f91ee 0x23dc6bc88d4802f 0x4444458111002e))) (q (q (w 0x4466b48148802f 0x1bd209ec3491dc5 0x6f41384149898e 0xb6600b800c83eb) (w 0x1d24157864112a1 0x12fe2fe86cb05f6 0x56c0ec89430b39 0x1ef43a482af1a26)) (q (w 0x14b617d86ca82b7 0x2a242068613097d 0x6f40fc85010cd6 0x12fe30788d7050e) (w 0x19b22e7c0c10969 0x12fe46a8287097e 0x17f446b85010a59 0x267c64e815b11ee))))) (q (q (q (q (w 0x14b60fc81bd080a 0x15cc1d984c506cd 0x14b46548b750d2e 0x56c0b280650ea2) (w 0x10144cf8c9d0416 0x1ef446a8287097e 0x1b2a0adc1bd03f2 0x235c6548a950c3e)) (q (w 0x32a2202c2fb0602 0x140420281bd18ba 0x7d445b440582b6 0xa6c2ca81631036) (w 0xaa462e82af0532 0x6f43de83010c36 0x12fc65388d6897f 0x56e202815b1136))) (q (q (w 0x28542438ee30e01 0x130a202c39b0b7e 0x10ac35a86f50606 0x1b4261442b8cca) (w 0x82a25fc6410dea 0x3a02011c023004e 0x8c25f452d8c2a 0x3b8225fc52d050e)) (q (w 0x1d7436845f1860a 0x2f7431acb4f0996 0x17c42968023097e 0x23dc4474023850e) (w 0xb84436892f097f 0x12fa170c48f1122 0x7c006448f8db2 0x23dc089452d910a)))) (q (q (q (w 0x1a9400682d90b7a 0x1b54089c9a710da 0xb8617086aa8b7b 0x44c2de848f1121) (w 0xd4c52c8890891f 0x15bc40884b10d7e 0xb8c447888b02a2 0xb8435185cb19e6)) (q (w 0x44e29680e70226 0x5f42e489df1abd 0xb8429681130fd2 0x44c247886c8227) (w 0x345bf84ec8227 0x21b449884be82fb 0x5f60be800d1292 0x1ec23f84e90ee9))) (q (q (w 0x1f9444382e50ffa 0x44c0be80510466 0x3400f8885111e 0x27b421d888085c3) (w 0x221435582e50eea 0x44c0be800d003e 0xb963fe888885c7 0x3400f888505c6)) (q (w 0xb9444342e3910e 0x1dd43278efa85cb 0xb9423f81cd0a2e 0x223c17188f710da) (w 0xb84006801f110a 0x7c44282e101d6 0x1f5a170c931001a 0x22456188870706)))))) (q (q (q (q (q (w 0x220c35483570f4a 0x14b41d386d912d2 0x222c3578b730226 0x5f60be885905c2) (w 0x14e429d89bf1c01 0x25a4104888902fa 0x44c29683a70db2 0xb8444586af16e6)) (q (w 0x2dcc29683571616 0x34170888b0d5e 0x5f650e89868227 0x77c55780dd025d) (w 0x82602782211266 0x1e2170c1511371 0x12ac257836f01be 0x61c6b540df82a2))) (q (q (w 0x33bc2228d2485c7 0x23c2172c5f90bea 0x34a1abc95f143e 0x199a069c49f0482) (w 0xe9e21b8819154a 0x10ee2878cbd0d71 0x2ebc0a4c1490985 0x10ec62680570f72)) (q (w 0x1c9221dc60f117e 0x90415385750046 0x32644ec82550936 0x1ee439486b506c6) (w 0xfb2153c60f06e6 0x1ee40a443ed8b1e 0xf820a4c6b504ae 0x123e19e89890862)))) (q (q (q (w 0x2324247838504b5 0x22fc61f88a915ce 0x2ac0a480d30dba 0x1c0c1f6849f0d36) (w 0x162c30288cd0e4a 0x1d6c2c786af1a1a 0x1c3c26587650986 0x34e3dc82570cc2)) (q (w 0x28720a4c7370511 0xc54562425b8336 0x96a1c2c2f105f2 0x18f42b785a10712) (w 0x35fc55b88bf1192 0x96e431868505ae 0x238a1f6c94f11bd 0x28ca247c56f12da))) (q (q (w 0xb82153c60f054e 0x232225fc15112a6 0x218a274c3790b46 0x27644bb44ed838a) (w 0x162e30c84ca8a5b 0x236c4fa852d1499 0x30943dc88cb0436 0xf9466680988a5b)) (q (w 0x8f411b813f155e 0x134427788b48133 0x27bc155859306a6 0x4fe46585710bfe) (w 0x29a41f2c96d0a81 0x3b2c53144d18ade 0x16f623b869a89df 0x172e0f68a431191))))) (q (q (q (q (w 0xe1411e89af0da1 0x14e444485cb059e 0xe1644c88cd0682 0xe142e5cca71131) (w 0x15b429688a8870b 0x190c4648bcf080a 0x160c76646439196 0x133426486430d3e)) (q (w 0x14e436888891cc2 0x13261a0838511a2 0xacc16f820d1169 0x23241788647061a) (w 0xb3c16481ed04ee 0x22646e988630992 0x234429c86d11112 0x232a106c341070a))) (q (q (w 0x13544f48a110bee 0x79c46482f11dc6 0xb3c0e981ed04ee 0xd0444488991cc2) (w 0x234443b88f50bfa 0x256417c44c9870a 0x8f410d44cd85e2 0x21dc47a84c9099a)) (q (w 0x23441a08899041a 0x155c346420d870a 0x242c46443858d16 0x2264465863d029e) (w 0x8344668a230da2 0x1faa0a7c5390a96 0x54445a8a1f00da 0x244c464857d0d3e)))) (q (q (q (w 0x250444c88cb0c7a 0x14e43dc8a230da2 0x23340a788bf1cc2 0x132655580dc841b) (w 0x14e4511890b1195 0x3b4685454b919a 0x21da2abc2d312ba 0x6cc2ab85f7837a)) (q (w 0x74c0f782050592 0x28d41bc80f10b76 0x244c0a888b517b6 0x288c44c88cb0c5e) (w 0x398429c8863050e 0x81634e814f117e 0x3c42d983ad1111 0xeb65ed8a3506f2))) (q (q (w 0x16d42dd8e3b1b3d 0x1a740a8848103be 0x190e18888808903 0x81424083ad1169) (w 0x398429c854b0d3a 0x2344466814f117e 0x290c4664205841a 0x81610288c90a72)) (q (w 0x8364898db501bd 0xeb646885cb0409 0xee416682d110c5 0x11dc07885a303a6) (w 0x2ab41c1898f0d2a 0x2f943dc88c9125a 0xc944fa42cd9152 0x250c3c28b510c92))))))) (q (q (q (w 0x11c5e086f70de6 0xeb42cd86d10cc6 0x1922240c539040a 0x109437987850146) (w 0x120442682d3063e 0xb342cd8ddf10c6 0x22a444486d10cc6 0x8141d6814f117e)) (q (w 0x176c10f40a38a72 0x198c37987850c92 0x331c09842cd8b36 0x2abc0c08185030e) (w 0x280c42682cd084a 0x23d444c86d10d5e 0x53c44480a310ee 0x1ec4678205075a))) (w 0x1318a72 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,563012083076915303),(2,207996898146096640123558100996),(5,2435204432950112436228),(6,2039932),(7,16913473660),(8,118209849516191),(9,136903896236219),(10,8892375605648972603550),(11,136904633720885),(12,981874339568910491),(13,981891931754954907),(15,16711131221),(16,77380107883393530171949205),(17,68727060799529),(21,3557056532),(22,125239032658703183213578343874282270113796),(23,11207548969),(24,210472778704242210344397905941),(25,954852741670437013),(26,9298240003518651613279),(27,544757999743645266359600013469),(28,9298122900026426097684),(29,4888635188481680117181805581631641),(30,18924920853),(31,873798943896756375),(32,136904701305001),(33,616564265785021177927317250216),(36,145138219417609),(37,145140366901257),(38,145140367032329),(40,11275534473),(41,13423018121),(42,13423149193),(43,68725181661261),(44,50583239802885),(45,279805581854608288873172975620),(50,1842014031989407748),(51,1153060608600088757),(52,1139531664554631277),(53,1153060609002922204),(54,8389533741),(55,37386952409108),(56,1062978720179380399),(60,13691617436),(61,16711893082),(62,3317838),(63,1121528263040630937),(64,1058466873409708219),(65,1747458785141817348),(66,1044962120767660190),(67,128658363621468),(68,2039994),(72,10256781563235370467346),(73,4888650045274046785122026651254952),(74,8744747599968431595675),(75,963870936913985691),(76,8670884048183659610267),(77,117110136447129),(78,46734814650404),(79,94569275646117),(80,9298230999066229366940),(81,1004422577094303834),(82,13020446739),(83,83418980840618570947960840),(86,51682885197843),(89,75263454514756167862075544),(90,106663500800149),(91,116011497177237),(92,106663500800151),(93,130306222391493),(94,1135035764393869382),(95,7748506298356499398804),(101,562979092895604761),(105,296746995414392253192095310171687434338332),(106,10182981046451145187346),(107,136905372393641),(108,873787398689071253),(109,873797844385079445),(110,959373384130699413),(111,8117526769666771746978),(112,959373385405841557),(113,846777347407585433),(117,1121528263040737480),(118,116558635663509),(119,136905305038960),(122,152833727062034),(123,152837887811602),(124,873787398823288983),(125,959367338091905177),(126,8560329699925943459993),(128,8560329699925943459990),(130,633898146455076178234317283486),(131,968380583385489559),(132,968380584794800279),(134,9187446938639141339288),(135,963859941059395735),(136,1035930730847559774),(137,2039990),(139,124808261599429),(142,1058472919515340958),(143,1080990362795556917),(147,1049465722005807257),(148,8671014676765800259753),(151,7158066371160383324296),(152,8523400184630906404888),(154,139104932937947),(155,1153060608600088764),(158,968389930643693721),(159,579422437348926145634706563122),(160,8892389092256921264297),(161,873801142919995547),(163,873801142920011931),(164,1747458231359602728),(166,986394983572717723),(167,122610177990746),(168,14295916706),(172,3468397758508698255378),(173,1035883995629789225),(174,33537051009032),(179,1135044009523749045),(182,1049463522445557957),(183,1135039062928982040),(185,68727060783189),(187,15704498229),(188,8560329698827304501431),(190,463913647270592546),(191,8892371075658582827117),(193,72845197051661987913998489),(199,158331889221656),(203,88521290514584),(212,15704997987),(215,72544183298066368863518886),(224,10773132750418941878306),(229,94569275629730),(230,14698586308),(231,626462647500465546703565930648),(232,98967590600869),(235,161630893957154),(236,161635054706722),(237,103916332425365),(244,1040449725248495769),(247,100067035119783),(248,4612091390228311744516),(249,8671005645374336860327),(250,117106377400361),(251,574473698252265855907775398024),(254,8892371085556134215816),(257,1677910021),(258,131956362395738),(260,38552297641805727681825399800016961689),(262,626469599635630113207841472699),(264,614090803816416128958354473145),(265,227807264501402405606068076548),(266,8892402600856377442473),(267,8892402629447102455981),(268,68725584338997),(269,15704498285),(270,8597200652481160618147),(271,128651250049133),(273,7859231812540737814685),(275,72846340749793457857699976),(279,1121499123700572329),(280,382851052867067929),(281,9187518998433075110024),(284,68725584076829),(285,963869284693319766),(288,46734747664413),(289,1053937981793280162),(290,131957100298308),(292,163830521225250),(294,1062978718233084067),(295,34156213151704993535066116),(296,131957100298334),(297,62129789599789),(301,4422090235485246770540107316633621),(302,8523418180336443785369),(305,99517682000020),(311,8892402629445491703964),(312,117106377400356),(313,50033618231373),(314,70126220951341723100446919),(317,3394610784962907176978),(324,1369155862660481064),(325,8892402627246200119465),(326,13221331042),(329,97318457409704),(330,8670811988390464225443),(331,129205166956698),(334,1801468441673351186),(337,562999986904825860),(339,8043343428219233280073),(348,3136257270044453732370),(351,495455339820146730),(354,519993456228230582797042139284),(364,16711991349),(367,118211795583124),(368,990909029030469794),(369,120960239001751),(370,72544257098552912827990183),(371,74961259975859206752632996),(389,680095226618593350),(398,74960558977065307268759714),(400,1153060608600088763),(405,136905372393653),(410,4631060530),(411,8892375605649040023688),(413,111608014422123),(416,14967038126),(420,968374536541331609),(423,7158160952250988773529),(426,9335133493865227919517),(427,37782141979277038427799556),(428,62129588363351),(429,118780946512572209063673860),(431,50033483948105),(435,11953868503918762827842),(440,112163609419970),(441,68726725189715),(442,117661972742227),(443,75263528319747961593872536),(446,3800358080991910313988),(447,8389361693),(448,382846104527872036),(450,8892402629997261217968),(451,2150190461443821403691176671125508),(452,56631426211919),(453,12027664488512367419458),(454,12027736546106405347394),(455,12027736550504854519879),(456,12027736550504854511682),(462,67103316047930951925514398),(466,963883583378350274),(467,508966137359908943),(468,1053968770064572488),(469,1035945575865450695),(470,122610177245274),(472,8389533799),(475,8633886957998994792469),(476,31132717844412317950951428),(477,3136320331435426938884),(478,8855405546412485181637),(483,46734814650397),(487,968389382498607257),(488,124809335447700),(491,1080992563630473240),(498,463924644065001558),(502,29622114080326274802614276),(511,72846340961487382174425246),(513,50033483980877),(514,1085494518219350199),(519,1153054009516925080),(521,1053948977983275167),(523,26106191963),(524,7584047183),(526,382850503782498373),(528,8744747599967760441492),(533,37783101327061914027786244),(534,807164714265613851773148651586),(539,61028734484559),(541,8043744255184682565717),(542,69521056804001893512339540),(543,7932991763387843281045),(548,594283460808798664268218400931),(553,1513254010252525640),(554,1513271052884099148),(557,8855473082257034108980),(560,1135039063197188138),(563,1080978823360118984),(567,68725181620297),(568,118211594346655),(570,118211795869897),(572,1787979085415464964),(576,69823694312435910988603417),(577,8043744296420865007668),(579,127558852731075),(580,131957100634294),(581,122060220833863),(582,1121523315238166681),(583,563006581223161860),(585,71032952232065437472768158),(586,1040432130176524437),(587,8670929096825860694165),(593,76472085177449067479474244),(598,1071985917353828522),(605,1886454757971060501856610796322820),(607,990909029768667298),(609,1747438439814627332),(610,3652874208093711802418),(611,5839167567),(612,626468692387831540531013558421),(613,1769956437951479812),(614,119859318177943),(616,495452590235664457),(628,8486484168033144881190),(629,138554573111482),(630,8043595658390567338024),(631,584378731273512067415091404956),(632,8523364145387386683542),(634,959382182841122972),(639,959370087005331609),(658,1022434221790953579),(659,34156176213202841014312964),(662,8634058079940891066441),(664,109963377287237),(666,117659958763611),(667,129207784612002),(672,52232842821710),(681,968380583385440407),(683,76472380352387395576307876),(684,626468994619286449688080244892),(685,139104060317884),(687,8707921675710759395486),(692,122060556337185),(700,60480052453443),(701,56630352330787),(709,14499703851815465615364),(718,1783467236833591300),(722,91816603738182),(723,8781690634857973473449),(724,4612194984565821554741),(725,127005942538403),(726,9298145418578547343512),(728,418874900271570969),(731,1823999633479925764),(734,53881908641811),(738,68727060881453),(741,139104395935834),(743,120960574849045),(746,8781695141207319666846),(750,4021872144912032161874),(754,842274297536159913),(757,7527113854721228750996),(758,74960116246193741512245396),(759,1135039062928752751),(760,68725718253597),(763,981883680853401637),(769,62129789820973),(773,14315236411082597957636),(774,1058448727910678691),(785,1040453574143393999),(788,9445872508950931939516),(789,16980517045),(790,138554573168874),(791,1071985919098577066),(794,34156213030107253974466564),(801,139100905980085),(806,132507192090782),(809,968391026262507618),(812,131957436268774),(813,112161730027669),(814,76171181973689313243660324),(816,1805985234970443780),(827,8707921675711229157559),(833,1085495618200895648),(834,8043735262827290992661),(840,9297969753449839820898),(856,72544183289049822820630612),(864,1751937640858533892),(866,117112082702493),(868,9335137987019025121461),(870,1139543212715319484),(873,8523413693780588830883),(879,1040449724912836761),(880,1769950939722170372),(882,1787965338231652356),(883,6641584533402626654260),(884,3285070),(885,68725181423645),(887,1135039063197188132),(888,3252489),(889,3350606),(890,3186766),(891,3244110),(892,3211342),(893,28110846098317549125206020),(894,1819482840182833170),(895,216060678782980),(897,1751946989861617668),(898,1787957642791239698),(899,1751928845772275730),(900,1769961388371099652),(901,2367765),(902,3252501),(905,3252503),(907,3186971),(908,3219739),(913,3219749),(914,188182603630526434778720468996),(918,3350823),(919,3186987),(920,3219755),(921,427883199239381026),(922,29139004497942),(926,1769943244281757714),(927,3219787),(928,3219805),(929,954862088324022309),(930,8191322758108666937497),(931,1486240109874995269),(934,131957099790447),(935,3252549),(937,3187015),(939,3252551),(941,3187019),(943,131953878605916),(950,129208120172757),(953,1153060607123562683),(955,61028600242249),(959,76169706090024031496732697),(960,1153060609002741970),(963,100617461948569),(964,3505223686612110770180),(965,70730056140361996006146090),(966,128658297012318),(967,7382720599),(968,16107577515),(969,1080992567657357396),(970,616563963369085306789785043096),(971,8523341629039725543619),(972,1245189),(973,139104396083413),(975,8892402627248079167657),(977,8523413698179574841495),(981,130305551278274),(983,1139541013624758459),(985,139104127639708),(987,8781708649255677542556),(989,9335043405377388781716),(991,130305752391836),(993,139104396091548),(995,72544035579963951528329252),(997,3320792278522405650501),(998,27808430166961558038929445),(999,227806659706388154569925607428),(1000,3800421131386693500932),(1001,26307452999),(1002,59380540481577),(1004,44535456038984),(1005,33853834118372088529772626),(1006,12080996517),(1007,26106257515),(1008,8855491124151589601466),(1013,4612068867281768513540),(1014,828761848514101396),(1015,37480131907816965250711556),(1016,1139543211775795401),(1017,4169315483214023983108),(1018,8154420262762396008596),(1019,307042983687591149205452980228),(1020,1040453574143320233),(1021,31133455768237703650574340),(1023,1751948089373245444),(1024,26106224731),(1025,42882564284434),(1026,7932991760090046677142),(1027,8892371075658582827061),(1028,68723033800733),(1029,72846340961487381234901150),(1030,1135039062929375304),(1031,34156213174246084503519260),(1032,990909030104211609),(1033,563008782930976772),(1034,846777347407716521),(1035,25692699171550081423933458),(1036,62129655504975),(1037,25692219515670119061798916),(1038,53881774563364),(1039,30831076779918803411206168),(1040,8191345271159337296032),(1041,99740291237825933419839506),(1042,56631426146377),(1043,351317058375802884),(1044,62129655570511),(1045,309518561423900423273746497540),(1046,8389304349),(1047,3136257270044386557956),(1050,7315234848),(1051,22972025781606256782491652),(1052,837759151493054619),(1053,4612167950321995579396),(1054,1071985919434350779),(1055,70124191552760944001925223),(1104,824254950418882710),(1133,15704498268),(1135,28110846098317550266187780),(1137,4612149932072913567748),(1138,1067474619869798548),(1139,623994324020018699567592038580),(1140,968389381894627481),(1141,26297014565949952021946372),(1142,574473699359187614264108327065),(1143,28110846098320297904275460),(1144,351322555329773572),(1145,1040453574143393993),(1146,8389492789),(1147,8389533749),(1148,72846340826355751168843929),(1149,132507057873052),(1150,16980353196),(1151,8670987630974753603747),(1152,68726724861989),(1153,8389410861),(1154,139103053717676),(1155,1040455773032210599),(1157,15772475602),(1158,59380809244745),(1159,140754468577483),(1160,126455917600820),(1161,130857655820451),(1162,60480320782378),(1163,139104396075221),(1164,68726725238869),(1166,68726859587658),(1167,62129789820970),(1168,1071985917487964323),(1169,70125113921492577663877273),(1171,210472778704296257388619669508),(1172,7248601124),(1173,53881774612516),(1174,69521278309028923471224914),(1176,16712081639),(1178,351317057100464132),(1179,6107602949),(1180,1747465380601364484),(1181,463924643528065103),(1182,1040449725718405270),(1183,12080005125),(1184,7584014415),(1185,3252519),(1186,6912770084),(1187,495452590436900937),(1189,878300893853974677),(1191,6577430605),(1194,136901480063126),(1195,391859901389250585),(1197,5839167493),(1198,139100771754138),(1199,5839142991),(1200,68727060881444),(1202,990909030104408265),(1203,1040453574143320214),(1205,8892402629444485013660),(1206,6913015887),(1207,1826926),(1208,663631),(1209,140754199961781),(1210,112162871017627),(1211,28110846098317550266130436),(1212,633898146454999612642135916720),(1213,28110846098313701975490564),(1214,46732801245203),(1215,7248601156),(1217,70126220897297978353057961),(1218,7584145446),(1219,6912786470),(1220,7382818886),(1221,7584145478),(1223,6912983119),(1224,8781690621113876734121),(1225,2711630),(1226,8389533788),(1230,1884165),(1231,7583735853),(1232,495452590436966473),(1233,495454789795766345),(1234,8633977048688206610517),(1236,14361993221),(1238,1135035763185582140),(1239,1080992568060010586),(1240,8560329705974264299703),(1241,138554169589859),(1242,77682819030223540106969241),(1243,118211393167510),(1245,14227791877),(1246,9187518997331550052520),(1248,102816485318804),(1249,50583239729188),(1251,328785314934104084),(1253,77380144830941916288123055),(1254,8338770589565932830883),(1255,117112082825373),(1256,1085495069048692899),(1257,8523364145387386757278),(1258,8633977015148269445156),(1259,6936791018366443921556),(1260,59380205264969),(1261,8389361717),(1262,8389484636),(1264,414377900465627161),(1265,414379000178581529),(1266,127005875314838),(1267,13355409495),(1268,7181492262),(1269,817073675336435017756311044138),(1270,1040456322788008085),(1271,7584178244),(1272,14094524611),(1274,8389484604),(1275,7181344845),(1276,7859186777094421389474),(1277,7248076835),(1278,1058463024514769045),(1279,139104396083420),(1280,1058470171541725355),(1281,122610177982639),(1282,8892371099301170553033),(1283,1837513183423201352),(1284,59380205199433),(1285,7181492294),(1286,46734747705364),(1287,8855491096660711178348),(1288,138552223965364),(1289,596758434119240251700405469351),(1291,1071983718196240547),(1292,53881908928562),(1293,50583374045204),(1294,42883638157346),(1295,68725315903565),(1296,698225990808495883982532542492),(1297,7584178270),(1298,414377900465430553),(1299,50583374045252),(1300,50583239802953),(1301,62129789829161),(1302,68726725238861),(1304,62129588314185),(1305,59379332751396),(1306,51682885672982),(1307,29140413915156),(1308,56629412667433),(1309,32988905938964),(1310,12684599388),(1311,463922444504834121),(1312,1080992566852051016),(1313,7584145502),(1314,8855491114255045263412),(1315,382835108740366361),(1317,1139513522208940053),(1318,8389484580),(1319,53880633597993),(1321,5132043901395920478018744649162834),(1323,562996688168656921),(1325,11216124832961974829088),(1326,68727060914268),(1327,1040453574143418569),(1330,981902380739748003),(1331,7584178212),(1332,60480052453449),(1333,68725584339017),(1334,122060220833990),(1335,2988701340650118127652),(1336,101167352062115),(1337,46734613487686),(1338,8781695141208057520291),(1339,1040449724912754841),(1340,959370086870974617),(1341,8781713157805590405283),(1344,1139540462862295221),(1345,4766925862884544415831653765488688),(1346,68727060938832),(1347,11476992165),(1348,62129655382057),(1349,2449486),(1350,129208120156322),(1351,12282282007),(1352,1139543212782231701),(1353,128656686538949),(1354,15705358435),(1355,581900432863578635952985645220),(1356,120960709206164),(1357,56630956449865),(1359,3136315825087020687397),(1360,449219582158053862214113016348142544846869),(1361,112712626946228),(1363,8523364146486898344089),(1364,1080980471284736091),(1365,76473229051248967887052953),(1367,13825851550),(1368,7932924209944061034649),(1369,131957302050973),(1370,127005875265686),(1371,127005942538409),(1372,267420438916577909089035952156),(1373,101167352037399),(1374,7382818854),(1376,1080980467190964308),(1379,129205234262179),(1380,7181492318),(1381,26307600495),(1382,999916229023572128),(1383,8389353501),(1384,1135039055815106667),(1385,8560226109437798326425),(1387,1058458625998340115),(1388,161631632162855),(1389,1053958868621434964),(1390,129205234262191),(1391,878304192523108507),(1392,51683154124870),(1393,6107619398),(1394,1071985919434211494),(1395,1085496718316462281),(1396,1067481766225600674),(1398,129205234262189),(1399,98531254715220616708169763),(1400,963886874597425235),(1401,122608164495519),(1402,8892402603055400722598),(1403,905323042246467737),(1404,8560329699926614810820),(1405,1139539913106489500),(1406,1135026960448938074),(1407,11073847364),(1410,37783101313549465609904132),(1411,959379434062266504),(1412,68727060734029),(1413,15772328131),(1414,1080981565830029382),(1415,15772303523),(1416,4899495972),(1417,71032915189935411398230174),(1418,7248633924),(1419,1053941280126369860),(1420,7584178250),(1421,83015275585556),(1422,9187537010080792092840),(1423,139101912670389),(1424,8338932739496235008195),(1425,8892402627248079315142),(1426,9445872493556225515707),(1427,51682885541955),(1430,328789163828871193),(1433,7822369847941442863256),(1434,963886879764799528),(1435,51683154124822),(1436,810737553594581141),(1437,126458199302230),(1438,126458065084500),(1440,58830784667689),(1441,140754199961753),(1443,1139527817807437977),(1444,12349530135),(1446,58830784970802),(1447,62129789599785),(1448,1324114368761503752),(1449,29140413947945),(1452,999917328870596761),(1453,999917329071923353),(1454,508966138702258217),(1455,8485961683954439651356),(1457,53881774686285),(1460,1085496718383702214),(1461,50033483989069),(1462,12175328524639866028107),(1463,5704687651),(1464,128657827389637),(1466,59378191736873),(1468,360328106927792153),(1470,46732801359901),(1471,16712081577),(1472,128657222557782),(1473,8818602140153620652183),(1474,50583239565331),(1475,15704498236),(1476,990909030104375491),(1478,1040449725517078678),(1479,8523364151435908800665),(1480,3557138452),(1481,108308070064213),(1483,117658147291287),(1487,46731190542344),(1488,1080992565509873716),(1489,1080990366486618164),(1490,128654940856372),(1491,14295916630),(1492,6912925775),(1493,968374537346662553),(1497,51682885148691),(1498,76170148956027783652507772),(1500,1080990368634101844),(1501,71636714043979869497786549),(1502,8389042221),(1503,68726389317673),(1505,15168364757),(1507,1024045),(1508,98966449619093),(1511,8781690634857772146863),(1513,328801260268757017),(1514,423388398255448090),(1517,51682885673030),(1519,59930027982901),(1520,120960709206212),(1522,51682885574723),(1523,50583642480708),(1525,66498779337643690846019736),(1526,13624737989),(1527,990909030104391880),(1528,60480052076579),(1530,72846340961481333786484887),(1531,441390150434840597),(1532,508953492304863273),(1533,140752253616209),(1535,1135039062929490006),(1537,140754468643004),(1538,139102651064468),(1539,884741),(1542,52232507220041),(1546,128658296414302),(1547,62129588052009),(1548,117661368910023),(1551,382846105198862361),(1557,382838957232504857),(1558,121510330073178),(1559,139104395952316),(1560,76170850031399920573841494),(1561,810733705035440277),(1565,120960574963781),(1567,101553901260615070033190937),(1568,1085496718383702182),(1569,6912958543),(1570,29139474259987),(1571,990910129817362633),(1572,32988905807891),(1574,119861129420883),(1575,990909029768831124),(1578,136901480063142),(1579,5503361059),(1581,1153042464845824152),(1582,54429852540964),(1583,59377654865956),(1585,68722698199065),(1586,990909030103613538),(1588,163830185680935),(1591,12550774938),(1592,1067456478330593434),(1593,129205166956655),(1594,140754468831419),(1595,1085495067035615368),(1596,91882494780252081864638493),(1597,1085494518957334697),(1598,1153054010657964233),(1599,33536782549012),(1605,7181082669),(1610,12027664488512367419461),(1611,140754468823227),(1612,59379332751380),(1614,62125158744100),(1616,382846104058011668),(1618,118478862735219878479077401),(1619,16980517051),(1620,59380205002793),(1621,6107619350),(1622,563000536661114930),(1625,445903097857089556),(1626,69521167687169557600305304),(1627,112162736873626),(1628,3557179437),(1630,47834460561437),(1631,47834460725325),(1632,50583642480660),(1633,131955422748872),(1634,7181320242),(1636,131956831895622),(1637,8389304397),(1639,8523323606392395554974),(1640,9298240005718681542869),(1643,1085495067035598984),(1646,85232664893613570408022037),(1647,8389451853),(1648,68724644552745),(1653,1067465274222354596),(1654,112162871140533),(1656,918837140670292132),(1658,76170813101875824142565458),(1659,47834259382345),(1660,1135017065582338117),(1662,129205167055002),(1663,9298059783108572102676),(1664,68725584338964),(1665,68725584339004),(1666,1062978718233223331),(1668,954870333856481429),(1669,1139513522209980564),(1672,12396716462477425541128),(1673,32988905922595),(1674,139100771754154),(1678,8781713157805590503619),(1679,12617957546),(1680,15704965219),(1683,47834460635158),(1685,1135039055815106663),(1687,131956831895646),(1689,12175328522440708546626),(1690,120960574455894),(1691,101167352111273),(1694,13355507750),(1695,3020234790),(1697,131953878605933),(1698,102266662354981),(1701,8781695141208057634991),(1702,70126220762172394527023240),(1703,77682819030197144914845794),(1704,155034562297883),(1706,1135039062929211444),(1708,62127574949958),(1709,1053968768722395188),(1711,138554573111478),(1712,88521290481813),(1714,990910129817165977),(1716,129205166956638),(1718,14832804012),(1721,8855392028460267176034),(1722,9335124487216131555484),(1724,16712081609),(1726,117659958886491),(1727,118209782292633),(1729,103915929772194),(1735,68726054101069),(1736,8670938104025115451543),(1737,103366643785891),(1738,120960574455877),(1739,9298239969427482067052),(1740,139101912670395),(1741,959370086870974621),(1742,1139510223138218132),(1747,846777897163497635),(1748,1053959968133062742),(1749,9335124487216131694765),(1750,1085478024404041864),(1751,8744675525879773077668),(1753,136902688039081),(1754,139103993028781),(1756,62129789820969),(1759,1040432681274646678),(1760,72846562344937562890952873),(1770,12175729348854992699467),(1771,571995401465880107155968999574),(1772,139102516822164),(1773,103914654646424),(1774,8523364145386782736542),(1775,127005875413161),(1776,959353042561581192),(1778,8523418197381021769911),(1779,8781690634858913095846),(1782,1157547714076623044),(1783,802216278506893307816316559429),(1784,1085478024403820697),(1785,100617059377302),(1786,1080992565509857332),(1787,563012083211132969),(1789,70126036245185464259338376),(1798,91882494631624497799864345),(1800,68725315903517),(1801,414377900465627165),(1803,9740205156482844753944),(1806,1135006073419169829),(1807,1139540462862434491),(1808,1080992567791370308),(1809,8855491115355361476676),(1810,1135039063197188164),(1811,7181205540),(1813,7379535391383689535541),(1814,1135039062929473620),(1816,15503868067),(1819,8855473093253559672903),(1820,72544035643031935813140562),(1825,117661972774995),(1826,68726658080845),(1827,1080981572541087827),(1829,102265185853589),(1831,138554573144173),(1832,68311909709049317496742046),(1833,1053952271551668296),(1836,131957099831356),(1840,1958111),(1841,846776247090618516),(1842,131957100331076),(1843,1135035764393869423),(1844,131956831862878),(1845,1049456374747553989),(1847,1080994218401947820),(1848,131956831895663),(1850,77379369982109781371060373),(1851,118209782390937),(1852,846777347407683748),(1853,64685353669688806492799062),(1854,918837140468826260),(1855,873798943896707223),(1857,1071985367463542883),(1858,1080992568865325094),(1861,103366643744933),(1862,100066832850981),(1864,1135024768069632083),(1869,132507192058014),(1874,1085496718316200105),(1875,131957100691567),(1876,1080992568059838500),(1878,131957100691550),(1879,103915929796773),(1880,14698569890),(1881,10805797016),(1882,131407411994782),(1883,130303403532450),(1884,128655075287108),(1885,127005875363990),(1886,70126220951342273326072006),(1887,122608030015637),(1890,8560329698827103183043),(1892,1058449279075770522),(1894,8670938104025383977143),(1896,76170222797047272945188932),(1897,8338716544721338269859),(1898,954866487646158997),(1899,9445732885813450178709),(1901,968387181864665239),(1902,8375781180101166047413),(1905,14430134434),(1906,100616455266453),(1909,102266662002749),(1913,846779546632364200),(1914,113811936993429),(1916,1058464124093563067),(1918,127005942538415),(1922,72241656461039561644245155),(1923,8633553650942625546268),(1924,100616455331999),(1927,122608902586519),(1930,1035920281661481000),(1933,1035947775424774239),(1936,16980517046),(1937,139104395886676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2422355 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c4240817f10c5 0x21dc47a82051112 0x4c61d688a90146 0x168c1dc8d131439) (w 0xe0c4c7869508ee 0xc0409888c9125a 0x22a45f280a310ee 0x53c45f85390f72)) (q (w 0xa242f840a3875a 0x1adc66f8bc70a22 0x1ee418081f10263 0xeb4331814f117e) (w 0x318c471417f840a 0x60c4268bc70512 0xeb433187b905a2 0x21dc051820510c6))) (q (q (w 0x1dc403e873b02fe 0x2e24170417f8de6 0x7d443b418182a2 0xc1435b85010302) (w 0x2f1c49c882b116a 0x1b4405187b919be 0x2b2446589130dea 0x22240bf88991cc2)) (q (w 0x5fe29c83ad131e 0x31340c3c82d06ad 0x14920f8c8bf0f72 0x2da459188cb043e) (w 0x7d62df807b119e 0xa2606e80e105d9 0x61414481510589 0x2ad416782c913ca)))) (q (q (q (w 0x7d42238f0f155e 0x22240f888b51d8a 0x119403d8a03178e 0x28c0bf88c90b7e) (w 0x39840a78205075a 0x3c242768e508147 0x7ac22c8899160a 0x15942b089410b02)) (q (w 0x265443b85010302 0x234436d860f11ee 0x297c45f83af0f72 0x53e03d88cd0146) (w 0xda0bfceb305e5 0x1e408e8b0b047e 0x248c0bf8acd0c62 0xbc43c882610fba))) (q (q (w 0x1b2c0f285c70146 0x376a01bcddf0a56 0xdbc22f8f0915a6 0x28c01b8d99159a) (w 0xde44c81e50b8e 0x7ac64e81810bed 0x3abc178417f83a6 0x242c0a888ff047e)) (q (w 0x226460b88cb0afa 0x7c643188cd10ee 0x19a431b820d135d 0x744668a810bfa) (w 0x5fc0f888990302 0x14ac01b8863050e 0x222445a88cd029e 0x27d44bd8b14806f))))) (q (q (q (q (w 0x1ee4465821f11b6 0x31020a7c07b119e 0x2f1c0a7857d120e 0x1fc446885bf1112) (w 0xde01b80a3116a 0x25da0a7cbc7029d 0x236c52689f5129e 0x13ba0bfc7b91196)) (q (w 0x7c61b5836f152e 0xde44c4896d1055 0x14407481f11b5a 0xaec73c82c110c6) (w 0x23442b787b90366 0x13fc2ed80a30fe2 0x24383833483e3 0x7c42ca8367000e))) (q (q (w 0x186426180650ea2 0x21dc1f686b30bfa 0xc1418183011132 0x5fc1d787b905f6) (w 0x234401b88c90ade 0x7c605188b50fe2 0x1c00486fd0669 0x7d6138859506ce)) (q (w 0x21dc55e8c730301 0x296c0fa81bd03f6 0x1bdc03e874f0e76 0x57c2f8896d1132) (w 0x186c30c85010df6 0x5fc0f886b50d6e 0x23241d787b90ade 0x1fc44688663006e)))) (q (q (q (w 0x22620f8c0a3116a 0x7d6136826105e2 0x65c16b81230595 0x54443181dd1e12) (w 0xdbc25584b51456 0x14ac0fa8631159a 0x232c3168ab30c72 0x48e2fe88cd0146)) (q (w 0x196c0ba8ec91131 0x12d41a9897e83bb 0x2e2406f41dd83ba 0x1ecc0ee80df82a2) (w 0x2bf46b685fd0c4a 0x2bf20eec123119a 0x233409181dd0c4e 0x2bec18988988247))) (q (q (w 0x1cc1d888d1185a 0x74426688a083bb 0x12d40d8865f1672 0xdbc3db82e5088a) (w 0x366418a823f1a0a 0x1b2c2c288991502 0x48c0ee8d6d01be 0x233457e88c9119a)) (q (w 0x5fc46841dd9192 0x7d614c8a1c82ff 0x36e417d813f157a 0x226454086cb10ee) (w 0x232c2ff88290c72 0x48c0ee817f0a56 0x22d40f888cd0ade 0xde44480371192)))))) (q (q (q (q (q (w 0x39425a8aab06e1 0x1894754412380ea 0xb4473c8bbb0366 0x1894111417f8622) (w 0x2cb44d781b315f6 0x5fc43182871456 0x2a0427f85fd109a 0x222401b88a90622)) (q (w 0x234465388cd185a 0x2a220bfc899116a 0xa1c5ba81bd14de 0x30c091884c83bb) (w 0xab446586e515f6 0x15c42ba83610b3a 0x164c2cc82ff0d2e 0x267c3dc8c5f1622))) (q (q (w 0x329c46680371152 0x30e45a86cb0bfa 0x7c646589af1a9d 0x2bec14a8151139d) (w 0x22241a9858d03e2 0x17f40ee88631806 0x22a465388cd0d96 0x21dc06181b3006e)) (q (w 0x234445a8c2d02fe 0xa5454641f19132 0x27bc4bf88cb1192 0x218c06181b303e2) (w 0x222436585fd03ba 0x234465388cd185a 0x5fc43b8899116a 0x2a62061c0371152)))) (q (q (q (w 0xde445f8b5b087e 0x15bc31e898b1342 0x233461688890146 0x22a40bf88b5194e) (w 0x22640618315006e 0x8742ec41f191a2 0x242c0a88179047e 0xa6439941fb8afa)) (q (w 0x1b4458c85710bc2 0x232c4d7813f0bfe 0xbec0f888c903f6 0x5fc43b899f0186) (w 0x23446168ca7119a 0xdc03d8889116a 0x133416740c39132 0x22d40a8823f1112))) (q (q (w 0x7ac44c80c3029e 0x222445a890b02a2 0x238a09fc0c3029e 0x20945e387b9060a) (w 0x51c326417f8ade 0x108c2eb836d0d1a 0x1e4098846303f2 0x8dc04c87410e6e)) (q (w 0xbc437c86f504fe 0x5542f88ac705e6 0x1ad428086fb0bfa 0x22d43dc817f0d6e) (w 0x337c5e38899029e 0xdc454856f104a 0x23241d888cd00f6 0x12fc191407b8186))))) (q (q (q (q (w 0x55428086af00f2 0x1adc5e38cdf0df6 0x23243dc807b05f6 0x13420bfc8b50186) (w 0xc340bf8d690d9e 0x1cdc0988a3b10ee 0x58c37c86f50e82 0x1ec17d86b70df6)) (q (w 0x15bc66f88250762 0x53c44c87b91192 0x30c01b88a9178e 0x172c4664037827e) (w 0x1b9414d8b7c80f7 0x127c204835d0986 0x1fba061ca1b1722 0x2342098c4991722))) (q (q (w 0x2fdc24f407b80f6 0x1a6c14d881b027f 0x2f7c5b7814f8e06 0x143c286861b0986) (w 0xdc3dc89db0d6a 0x23220bfc07b0602 0x3b8c26b81eb1a7a 0x2eac5ac810303a6)) (q (w 0x5fc43b88890146 0x7ee4b687ea83e3 0xdc66587b9178e 0x218a102c56f00f6) (w 0x14b40698ea5036a 0x20b40bf892b13b2 0x22a403d80371996 0x22fc10288c9080a)))) (q (q (q (w 0x218a069c889119a 0x31475286ff194a 0x1a542b8849f1196 0x1014454836301a6) (w 0x7c442682051192 0xdc3dc88bf1996 0x34e466888900f6 0x2f1c0bfc4c70fd5)) (q (w 0x81623581f180ae 0x1ec01b87b901a6 0x34e09e8b5880f7 0x6dc0de825b0185) (w 0xe9c62f86f50dee 0x22fc62684910f72 0x20ba09ec03700f6 0x83612080d10b1e))) (q (q (w 0x286c10ec0c11381 0x114a10fc50111fa 0x1bd465f876314d2 0x313431e83a70cce) (w 0x17f401b807b117e 0x3adc0b48d0a8447 0x18dc4d7891315f6 0x23246ef88631456)) (q (w 0x87c36585fd0446 0x22fc331831112ba 0x2264444803700f6 0x132c65f866c843f) (w 0x4f437c8cbd064a 0x31343dc899f074e 0x222401b807b117e 0x24209ec21f10ee))))))) (q (q (q (q (q (q (w 0x1c4437c89e3170a 0x184410684cb0fde 0x31343dc813d133e 0x1abc01b807b117e) (w 0x2342048c21f10ee 0x1ec01b80910876 0x4f673c88888123 0x28cc0d98daf1111)) (q (w 0x28c446585fd0c4a 0x226210fc03700f6 0x128a10fc21f1502 0x140447e852f0392) (w 0x1fe44548363043e 0x87e01b80910146 0x234403d82a7006d 0x28c3fc88a9043e))) (q (q (w 0x2bf403d421f8122 0x1a2111c21f1192 0x6cc0e4859311fa 0x96e11b88fc80d3) (w 0x17f42ff8a811196 0x1a409e428980f6 0x23242b782230622 0xbc2034c899043e)) (q (w 0x1ec31e8a2b0512 0x1a443188990622 0x87e77c890a827b 0x87c46589af1b71) (w 0x244331813d1192 0x218c44c831100f6 0x20b431a413d80d2 0x23242e2863d1612)))) (q (q (q (w 0xdc03d88630f72 0x88c51e821e8447 0x8c44c8a5d1196 0x1ec048813d11a2) (w 0x1fba011c06910c6 0x127c24d80c90976 0x1a61b183bb0462 0x21343428c7f1855)) (q (w 0x24424880f10206 0x4f601b802310ee 0x167a111c99f00d1 0x1a5c14c829b06fa) (w 0x1ee411142898c7a 0x22a403d802310ee 0x1a6450642a7806e 0x21da162cb7d01a2))) (q (q (w 0xb2e03d802311ee 0xdc45482c5054d 0xa9e165802310ee 0x1fe446483e51485) (w 0x28c196828710c6 0xbfc1538091096e 0x8c43b8b7d0d2e 0x13a2166c07b006e)) (q (w 0xb3c4b384d703a6 0xb340c6884d0206 0xdc0518b7d0d2e 0xa9c01188771112) (w 0x169416742cd8122 0x40c18fc4d706f2 0xc7c34b813c8647 0x24403d88890c7a))))) (q (q (q (q (w 0x113c129413d8146 0x140420485630fde 0x133c23489e10462 0x213409e859f06f2) (w 0x28c3dc863d0646 0x1ec01b802310ee 0xb3404882cb1112 0x8c42048130827b)) (q (w 0x40c234884d13c2 0x28c3dc896711e6 0xdc01188770122 0xb3415382cb1112) (w 0x21343428b1a8263 0x4f4191831f0316 0x222409888c90c7a 0x21dc04884910146))) (q (q (w 0x8e03d80370046 0xde3d986bd1b35 0x1b9203dc0f11569 0x1a5465940918536) (w 0x4246eb82ce8147 0x242c2c0857f0826 0x312407b41318d3e 0x3d207bc2ff0e6a)) (q (w 0x244f540f5819e 0x1fda09ec1d70342 0xa6c2de418b8816 0x161453d41a18fa2) (w 0xaa40b0808284a7 0xa9e0de8ca9146e 0x37a165c4c91a69 0x10402140df920a)))) (q (q (q (w 0x10471640438b86 0x35e06b800f003e 0x35c166c6af0019 0x17a40a182f681af) (w 0x2994587431f8b06 0x22ec3c98df68647 0x21ca192c01f1172 0x1b644988973002e)) (q (w 0x217c1928335803e 0x35c166800f003e 0xd8647b8872864b 0x1234021810d1215) (w 0x2a0a021c87305b2 0x15f410f8b33150e 0x217c16a82871216 0x59c03f88bb01ae))) (q (q (w 0xcd400f83250086 0xcd471682cd001e 0x10e166800f003e 0x1fe007801f1c59) (w 0x188447a8ceb10e5 0x85c2f981cb0bfa 0x1a7c1a6807f0c9a 0xb2407f8e7f0b06)) (q (w 0x10c191801f01ae 0xb340078013064a 0x7c1b0407f85b6 0x183c17d86b4821b) (w 0x24c445d810d1de6 0x7c06b82db00fe 0x43203fc2cd001e 0x3c00f88bb0f2a)))))) (q (q (q (q (q (w 0xc9406b857d1262 0x3a086c07f059a 0x35c0594017802e 0x4c19280430646) (w 0x5c439401380fe 0x3c00f810d0026 0x183c329400f859a 0x255413b84cc8027)) (q (w 0x8cc16c8d5518aa 0x36cc23a8051155e 0x11f423880ef01d6 0x103c08b4017801e) (w 0x1b646bc8b43196a 0x5a00fc32b1262 0x1a7c2b6801f0026 0x4e00786af08fa))) (q (q (w 0x8ec3c788e70e99 0x1abc011800f0d42 0x5e00789bd0cc6 0x1d3458e8d6902a1) (w 0xb6478d8a2b1aaa 0x1abc35080171e2a 0xec43318013001e 0x71414a40178c1e)) (q (w 0x305458582e1003f 0x3c6c6aa822f1ada 0xec400b804105b2 0x4c00786af0cc6) (w 0x2ffc2398e38802f 0x36cc0208b7f006a 0x28041bb40418046 0x3ab40078b1d0d3a)))) (q (q (q (w 0x10419580ef006a 0xd600986af002e 0x355443c8d790905 0x1abc00982d9006a) (w 0x17f433b821a806b 0x26f443e88f5001e 0x5c02080351262 0x4e00786af0026)) (q (w 0x364200bcced1775 0x3ab201ac47d1616 0x4c00640419ad2 0x7340b686aa801b) (w 0x3c006847f0d3e 0x1aac2e48cd08027 0x3409a800f0026 0xb6c16a85ac8027))) (q (q (w 0x3409a800f0026 0x4c28b80808027 0x36089800f001a 0x90a007ca8b0455) (w 0x79c1a04013834e 0x3600680888087 0x8203fce53115d 0xb3a010c00d0db6)) (q (w 0x3b741764081835a 0x37cc13b82f1001a 0x51c55782c9059e 0x11f434f8081017e) (w 0x1274066881a8103 0x8f410a40898936 0x35e37987848167 0x2662fa80990be5))))) (q (q (q (q (w 0x21ea075c45f0799 0x2a542f088671952 0x4362e688ec81df 0x16ca089c31f0d3d) (w 0x1fd4170413584ea 0x138a0b3c15101c2 0x1392056c473015a 0x289c3da416d9aa2)) (q (w 0x3b4a0d3c0290f62 0x261c44d41ad838a 0x85600685d2839b 0x1742117c00d0bb1) (w 0x341744233801a 0x90e00686da8477 0xbaa13ac00d05d9 0x341084277801a))) (q (q (w 0xa56006831c8423 0x17b2166c00d05cd 0x424167400d801a 0xb562c081ed0afe) (w 0x8a16cc5cd1aa9 0x13dc01142db89f6 0xb9e0818dbe85c3 0x311a174c5810da5)) (q (w 0xb5c17342eb8a66 0x4a62be812885cf 0x2ac2176c5cd11f1 0x11f4311431d8692) (w 0xc8e2bf8de6863f 0x260a192c5bf066d 0x1dc2f5432b88fa 0xcde0138724866b)))) (q (q (q (w 0x124a1a4c0291035 0xb4c0c1434d8afa 0x80e10188ea8307 0x1e021b0c025124d) (w 0x1b7c01d43678dae 0xdc6014882e8077 0x121adcc0706b5 0x2457740018002)) (q (w 0xdde2c08448800b 0x2a8202ec05d049d 0x94016424f8a0a 0xeb623f8022805b) (w 0x8a1e6c4850045 0xfac01143e59d62 0xfb61f9802287d7 0x8a1f1c3e30045))) (q (q (w 0xfc401143f38a9a 0x103e28b802287e3 0x8a209c5190045 0x1474011443b8a36) (w 0x111e2a18022888b 0x8a224c5450045 0x153c01144598a8e 0xf9e1f3802288c7)) (q (w 0x8a23bc5210045 0x514011414b8296 0x11fe2798022828b 0x8a240c5230045) (w 0x53401144838a3e 0x121627c8022829b 0x54a011c4fd0045 0x136c1fc415389b6)))))))) (q (q (q (q (q (q (q (w 0xfd626d83f487f3 0x6a246c4db14c9 0x136c00c401b89b6 0x124e26d85508033) (w 0xa18fc549063d 0x94c04c40038c02 0x1de03b87ba8133 0x33fa01dcb8f0075)) (q (w 0x1a5c26244a388da 0x5b634c816c8977 0x73a000c2990001 0xddc32c41cf88fa) (w 0x17602f805c86ef 0x34a02dc02900b5 0xeb41b344c58682 0x6543e186c28993))) (q (q (w 0x6542228562899b 0x3740978e9a89a3 0x82413581c30d1a 0x13c2328ec50522) (w 0x15020e1cdf10732 0x8262148cbf0806 0x972201c77f10a9 0x15fc1698e7f1b7e)) (q (w 0x2b6c45d425d8b02 0x136e23c859c8853 0x13a62c0857f01b9 0x2dc45498ef50909) (w 0xb8475f802289db 0x54e0c2815289df 0xfce23183f3155d 0x127a01dc5bf0075)))) (q (q (q (w 0xac261858f0e06 0x118e0678b7d148e 0x24544f583391415 0x13ce37c873f0ae2) (w 0xaf416082d1150d 0xc4468a895d01da 0x22c00982f089ef 0x13e61ea82e08027)) (q (w 0x8a27dced50579 0xe2409e44fd829a 0x6ba288c57713d2 0xf9417041af83ca) (w 0x146621d8a808a2f 0x146e22e84490acd 0x1476209844500f1 0x147e5578e9b179d))) (q (q (w 0xa4a290c5fd0f35 0x1a3c34482650b9a 0x534242426588ca 0x149676d82c88a47) (w 0xb3c26b80431dc5 0x3bf4292404389aa 0x1404660843a89ab 0x145e21d851689af)) (q (w 0x8a087c10f1569 0xfac1704525828a 0xfc422482e08a5b 0x150e28e83e50a5f) (w 0x151603c81450909 0x8a2a3c3f10be5 0x5ec1f280d907da 0x134a06cc1451d92))))) (q (q (q (q (w 0xcda07ec0fd17ea 0x16442cc857504aa 0x15f432a854682f7 0x3b8c24387448a8f) (w 0x53417b45498682 0x160453a454b8b06 0xfb42c185f28a9b 0x153c4b5814c8a9f)) (q (w 0xfac2fc4551828a 0x16142c189f88aef 0x16b66d380e08b4b 0x178c2f0864507b9) (w 0x248403a83f487bb 0xb822d9c01d12d6 0x2fb425943f187e2 0x121448789748b7b))) (q (q (w 0x1b0c363826d05c2 0x170e330876e84db 0xeb457d81690b79 0x1efc17a416988ee) (w 0x5d436542f58046 0x18c403c8905095e 0x17161d684ae8b7b 0x8c24284111bd9)) (q (w 0x10461d685c51792 0x17262b7863f128d 0x10541b68ded05c1 0x146436385ad00f2) (w 0xeb423b83110bca 0x29c40a8447781d2 0x2c2c24b82c08b97 0xaf40e282768ba3)))) (q (q (q (w 0x174e57d80e90582 0x1e22ebc3430f55 0x6c23b45d9897e 0xaf42d682f30026) (w 0x134a23bc2d11cf2 0xe5c04080bf02a6 0x2c2c24b8ecd0212 0x11f44fe8c048103)) (q (w 0xe5e0738c4e82a7 0x1b2c3d5833f039d 0x35940e7c47d0956 0x179629d8250892f) (w 0x179417087bf1a3d 0xeb444382510a72 0x12d2128c8870bca 0x175e0738b470bae))) (q (q (w 0x1b2c315835504a1 0x17944434251892e 0x25604a82f0892f 0x17a61d686cb05e6) (w 0xb84011818515bd 0x2341fb418593e2 0x38424284151072 0x1eac2598ded09de)) (q (w 0x1b1c1d685e9030a 0x616365862b06aa 0x6c0458ae905e1 0x218200dc01d05e6) (w 0x230c46288c116ba 0x3847188ea70f1e 0x11dc00d87ab0966 0x1b2c31583550bfa)))))) (q (q (q (q (q (w 0x22741ac889e8bd3 0x3a9c3c745eb912e 0x17a41178ba702f2 0x18ac1aa85eb08ee) (w 0x2f820bcc251030a 0x1b2c0bc847d0176 0x54405d84b282f3 0x175c57d80e90ba6)) (q (w 0x1f1a05dc1790d96 0x3adc2c289b11252 0xaf40d982d1045e 0x3a42eb80bb0582) (w 0x1b2c30f85fd15f6 0x72400640bb82f2 0x5e616081c70582 0x2ea0c2c69909c9))) (q (q (w 0x17945d340bb8a56 0x3a46c984f5075a 0x14ac65380bb0302 0x85403d84c0845f) (w 0x11a45d383d306f2 0x13d420f841b160e 0x11dc0288d930c62 0x3a45408ca7045e)) (q (w 0x85605d852b0302 0xeb427784ed0955 0x8bc31585ea845f 0x9f210ac52b042a) (w 0x79c11686cb04ce 0x22042388475155e 0x6040e383771b26 0x1e423e852b0d92)))) (q (q (q (w 0x3a405d821505d6 0x18ac31886ca842b 0x60425a8d9d06de 0x2dc4242422d8a56) (w 0x85411642518046 0x39c11642158176 0x2bfa05dc0bb042a 0x19c25a803706a6)) (q (w 0x2bec07486cb0bfa 0x171201bc52b0176 0x190c01b40678a66 0x2340cb8acc8177) (w 0x1af421183f90886 0x12fc1d68c5b003a 0xc5c1b784f508be 0x85658f85330632))) (q (q (w 0x8b61d6822f095d 0xeb41f584ef00cd 0x8be58f85330622 0x54c25583531cc9) (w 0x2c7c299831108fa 0x38c43f04153806e 0x8bc27783e701c2 0x14cc18883ad00ce)) (q (w 0x208a033c037163e 0x1cfc655822f81e6 0x211420c86f9112e 0x19c2f585db113e) (w 0x2c7c1fd831102a6 0xb92033c62b006e 0xacc16381eb0356 0x12d434e862b0c4a))))) (q (q (q (q (w 0xdbc27a8215097e 0x14cc18c831700ce 0x19e05d8037163e 0xb1a05dc19f066d) (w 0x220407d82d3034a 0x14cc0338311097e 0x12ba01bc037163e 0xeb417a80679792)) (q (w 0x3c48f41539566 0x6ae5e48484834b 0x14ac36581531101 0x2fac0114153806e) (w 0x3664208890f164a 0x220410ac3ad0a56 0x54e01b815304cf 0x121213ec2510965))) (q (q (w 0x5145f682b39bda 0x220417ac3ad0a4a 0x54c29586c715f6 0x9120a9c03704ce) (w 0x91623e84ab06a6 0x99e0a9852b092e 0x12ba18bcbc905e5 0x220418b8ac702a2)) (q (w 0xc5e01b82670a56 0x15f44118ad70be5 0x2b2c6b48e690e7e 0x176c3c7853b0c6e) (w 0x223c20c888707f6 0xc5c4408d990f5e 0xaba0a9c26702a6 0x8cc0fb886d1d1a)))) (q (q (q (w 0x5d459c8d831216 0xdc11d81cf05f6 0x301423e80c100a6 0x54e295826702a6) (w 0x54a0e7c47d06cd 0x2f2412841539e42 0x14ac1d684ab1bb2 0x99e01b849703ef)) (q (w 0x2f24440821505e5 0xc5e01b83ad1bb2 0x2bec764807301bd 0xc4c59c80de8633) (w 0x37e5e4831902ea 0x544189c53b1ad1 0x220406f84af1a6a 0xc5c13381530a56))) (q (q (w 0x31c43654267806e 0x220418bcd990b7a 0x220218cc2eb08fa 0x30145e4831901be) (w 0x54c01b852b04ce 0x15ac0b88c2e84cf 0x99c36b846518b6 0xb820a9c52b02a6)) (q (w 0xeb42558bed0912 0x372133c52b092e 0xfac2e283199a0a 0x2e9c58782ca86cf) (w 0x3746ec42cb8a56 0xb2c29d8d6902a2 0x2bec3d98d9906ce 0x48e29581231556))))))) (q (q (q (q (q (q (w 0xeb41b3cbef05c1 0x54c091888086ef 0x111c1bb412384ce 0x14ac122812284cf) (w 0x2fb408b85f8848b 0x2a8c18d825f07cf 0x2bec3d982cb0823 0x2a645f080e5048a)) (q (w 0x14ac01b8123096e 0x1ecc208412382a6 0x3c84091424595f6 0x1b2c13082f08247) (w 0x25946cc82cb8b7a 0xeb2208c1230a56 0x8b2208c411092e 0x14ac208822d8bd6))) (q (q (w 0x25944da8e1e8823 0xc4c5d344438642 0x220422183ad02a2 0x48c0a9852b0822) (w 0x1e46cc8d928627 0x3941b580dd1102 0xc4c54c82eb17c2 0xbae09181530a56)) (q (w 0x1b5c23284cd0ad5 0x14ac0a9812305d6 0x21ec1ac887c8247 0x32ac03d804082a7) (w 0xeb40a88ba70a76 0x1ee0a988748083 0xdec62b820307ad 0x2b8c2398a41086e)))) (q (q (q (w 0x54e710878f1956 0x17ac0a980411875 0x48c29581f700f6 0xbd457d407b806e) (w 0x54e190852b042a 0x44a10ac45b10e9 0x1ecc3d780671d92 0x19e03d80370a56)) (q (w 0x9d4460820f107d 0x18dc164878f059e 0x14c5cb82ef095a 0x44e5f68d051b06) (w 0x10944cf87350ff5 0x231442588c11676 0x3c401f8cab155e 0x8cc0898cfd017e))) (q (q (w 0x2fb46828215133a 0xfec18a84b30ab2 0x14ac03386cb1b32 0x48c03d81531216) (w 0x1cfc41140bf806e 0x1e3c4af8e371596 0xa24460411395c6 0x1a6408988a7118a)) (q (w 0x2ce405285db0556 0xfec05f80c11296 0x1b2c17d8d99062a 0x242c4ce821500ce) (w 0xdc03d81530a56 0x1edc31b878e80cf 0x2e9c11f8ac7062a 0x54c033869d02a2))))) (q (q (q (q (w 0x12ba033c07b006e 0x5a415940bf89de 0x14ac09b80bf17da 0x12cc5f68022817f) (w 0x6aa089c17502d6 0x1b0c1f384b31bda 0x2a8c18d87b304be 0x14ac01b80bf0226)) (q (w 0x224c1c1889a817f 0x1ec05f8ae31216 0x225a03dc067112e 0x285c69740bf8f1e) (w 0x2b8c29d863706f2 0x5445d380bf817e 0x48c033807b075a 0x1ee04a86ca80cf))) (q (q (w 0x25606e81e71dc9 0x2abc03d8d9906da 0xddc01184590892 0x12ac0918bed1bb2) (w 0x1a7a03dc52b00ce 0x1e3c710411389d2 0x2aac18c41379d4e 0x1ec0898137136a)) (q (w 0x2fb41a98dd90ee6 0x1ee29580670956 0x1ec27782450bd5 0x376425580e517da) (w 0x19e033852b006e 0x1ee29d84951d59 0x5445d38041017d 0x1060918067075a)))) (q (q (q (w 0xdbc06f8bc9062d 0x110c16540678956 0xdbc6ec8d9900ce 0x34ba033c52b0956) (w 0x121448580df8a72 0xdc5e4852b03ee 0x14ec69741139bb2 0x44c2f5890b112e)) (q (w 0xdc033822c8227 0x6c209bc0410a56 0x161411a81db05ca 0x4dc4858afb0f66) (w 0x44c07280dd09ea 0x14ac255836b1bb2 0x44e01b804100ce 0x171c0d7808b021d))) (q (q (w 0x1a740f582c704ea 0xdc29d8d691d5a 0x5441d681230082 0x16d2045c113174e) (w 0x12d431b8a17077e 0x3ab40f5807b0f1e 0xb5c55b407b8a76 0x14ec6b4807a821f)) (q (w 0xeb434e81230a56 0x1040458ba702a2 0x2fc09140418226 0x44c5d38151075a) (w 0x13c42c340418082 0x2ce4619843f19fa 0x45c2b180750682 0x19c34f83bd068a)))))) (q (q (q (q (q (w 0x14ac23e84ab08e2 0x34ba033cc051792 0xd4c23e8e651216 0x12ac1de85630a72) (w 0x11c46b080670a56 0x48c0208c0508fa 0x37c269407b806e 0x285a045c47d127a)) (q (w 0xe6c17485811e0a 0x37e41084ce817f 0x42403980bf1a5d 0x37c29c808b1866) (w 0x1ec23a836b155e 0xdc29584ab00ce 0x48c23e84711ac2 0x301201bc041180a))) (q (q (w 0x11c41e78aaf012a 0x11f425588e9067e 0x48c02080370a56 0x30bc548879a806f) (w 0x14ac25980418a56 0x148458a4067806e 0xdc6538917113a 0x19e033835300e7)) (q (w 0x14ec6558b270405 0x2e9c422895f00e6 0x5440cc8469194e 0x1ce01b8067075a) (w 0x5444ff80410841 0x10601b852b00ce 0x1b34047844b04c9 0x6540c987c30926)))) (q (q (q (w 0x14ac3f884650ad6 0x1cc02084c90dae 0x73c01b4041806e 0x94425540378082) (w 0x15440a5864c8083 0x1ce1f5802300cf 0x154a03dc3db0dc1 0x133c26983a11c62)) (q (w 0x23e0a282f28117 0x256003833902b1 0x56205fcc570341 0x5f203dcc5700f6) (w 0x184450440df86f2 0x45e17f80828227 0x1a6a091cc191241 0xa640484137952a))) (q (q (w 0x54e1f285228123 0x145a019cd090066 0x119c21c86311b26 0xcc09585630836) (w 0xd5418886cb006e 0xaec68584890067 0x17f42c981b3092e 0x4ae69083110d96)) (q (w 0x97434f85ab07c9 0x123405b416985a6 0x5a415e869f0036 0x4ac27b82d304ba) (w 0xc4401b86cb06aa 0x22ec1ac88b28037 0x87426b40b79172 0x6c47e843b016e))))) (q (q (q (q (w 0x20640d2401b806e 0x22e20b4ca230c76 0x35cc0b488ad13b2 0x5d62c981bf036e) (w 0x10340ccc20d0fdd 0x95c7108e2308d6 0x10a44958363004e 0x23c20d2c17500fe)) (q (w 0x88a0d5c2c50c06 0x22b446c88b9058a 0x69434b8571127e 0xa9450641a5948a) (w 0x5d434d807f1256 0x32e45be84ca82eb 0x2e0413984c70df2 0x24dc23681750d2e))) (q (q (w 0x2de52281a5016e 0x6962c9892b00fd 0x135c09582d31da9 0x6cc15d8d0b0182) (w 0x6c54a86b1034a 0xdc35780b70622 0x2de31d81aa8037 0x22bc28c85fd1219)) (q (w 0x5d41e387ee8257 0x322c5b789f70f9e 0x23643e283630ae2 0x4ac43e88af1176) (w 0xdc45d88d90d5e 0x11b452988d88257 0x69601b88bb0256 0x23640bac57102e9)))) (q (q (q (w 0x11b40d2887d1176 0x4ae01b88bb0256 0x1dc13580330575 0x146417084150c62) (w 0x6c223843b079a 0x155c15d40338622 0xc442c980778366 0x2b6c44281a58ae2)) (q (w 0x39dc27b41ab806e 0x1fc0d28882835f 0x4ac01b81ab1462 0x6fc0db816880ff) (w 0x21cc2b881ab8b26 0xcec17041cf95b6 0x6c223843b079a 0x2da00dc12b0c76))) (q (q (w 0x291449b8a230a7a 0x5d443840b786be 0x73c00d846d016e 0x6e03f812b006e) (w 0x23f203fc453169d 0x28ca05bc6cb1b26 0x2a0468585fd0366 0x28a450685010182)) (q (w 0x22e4456803308da 0x23c2019c0370036 0x267c111835f0832 0x1abc019887b058a) (w 0x22e409588ad0f82 0xb8200dc0370036 0x111c21d8033879a 0x5d600d889e8257))))))))) (q (q (q (q (q (q (q (q (w 0x5d44498a311129 0x28920bac01b006e 0x5d444e41db8a0e 0x35c324401b8036) (w 0x5146cc8afa81af 0xf34095848507d6 0x145a0bac4470876 0x153c0a941e79242)) (q (w 0x231430e835f088e 0x28fc49585fd04ae 0x35c3bd856f12fe 0x176c1b1877700fa) (w 0x1b3c4898637115e 0x23f445d86af0c6e 0x23c03c41f79b6a 0x1dbc28983fb1b32))) (q (q (w 0x289c3c782410dd2 0x1abc4628e4719ee 0x8c443e42039176 0x83e45d885309ee) (w 0x83c021c1030085 0xd7c22a8a7306f2 0x85645d836308da 0x85410ec5410da1)) (q (w 0x85625b86f30ed2 0x854116cc0d0da1 0x22bc45d83630406 0x6c4478db503ee) (w 0x3b220fbc89f006e 0x366403c8153028a 0x10ec0f383eb07da 0x18ba101c44703cf)))) (q (q (q (w 0x11642248aaf047a 0x2b9210acdab03ce 0x1bfc4ec423383ca 0x114c3f9866c846b) (w 0x9462368b6a848b 0x387a12fc0830489 0x52c16d83eb0bce 0x99632b8655155e)) (q (w 0x15f41328dab03cd 0x84416442b38876 0x2b8c655837901e2 0x221445b857d042a) (w 0x8d2108c8b3112a 0x28341208bb30106 0x3754273423586c6 0x1ebc17981390286))) (q (q (w 0x283209cc5db0f66 0x17cc1ea84e7007a 0x11b4489835f0272 0x207c1178a348273) (w 0x4e4453814384a2 0x20a09cc5db042a 0xd8c4ec846b0482 0x15f44ce88c11156)) (q (w 0x390c11a422f8ada 0x4e444b87a91126 0x1c6439f8211045e 0x19043678acb0dea) (w 0x2aba09cc6370c7a 0x195c32a822f88b2 0x1e3c10888b70566 0x2294459889514d2))))) (q (q (q (q (w 0x20c4074211806e 0x250412086f5046b 0x1fcc0418668858f 0x1b44120853d0dea) (w 0xb2e236893704a2 0xd8c165896f03cd 0x33f455742d79b6a 0x150c0a6845905cb)) (q (w 0x8546da858303ce 0x244c16b88a70f1e 0xd8c23582c683cf 0x15042e488c0858f) (w 0x14e4159899d058e 0xbae1b182cb0da2 0x195c32a822f04c9 0x13dc0718afa84cb))) (q (q (w 0x24450c42ef8622 0x15e437b82ef10e2 0x994455856f1276 0x220c235878f0876) (w 0x79c17587ad114e 0xb1c44941e7806e 0x8440f388970f52 0x22da09cc0370272)) (q (w 0x27620f3c895107a 0xf404184e716da 0x8461288a0d0482 0x36d4101846d126e) (w 0x1c6437a85db06c6 0x242c45542eb8e7e 0x1b3c4898ee305d6 0x18f43208acb03ce)))) (q (q (q (w 0x6c0fb81390c6e 0xf3448542eb806e 0xbd4236821085eb 0x1ea4449889b06c6) (w 0x1c6439f81e705d6 0x19043678acb0dea 0x176c01b86370c7a 0x84600d81f70272)) (q (w 0x15bc07b81130985 0x1c545ac81e71092 0x1b4437486f50a72 0x244c1018ee30832) (w 0x267c45287b1096e 0x36d447e82ef10e6 0x42c4f241e7910a 0x135455781e904ea))) (q (q (w 0x344a0f4c6570caa 0xa9c2658a1d05fe 0xa2408986f90dea 0x22dc59e8825157a) (w 0x44e4cf88a50f62 0x21cc08981e903cd 0x22146da88fd05de 0x15bc4124113806e)) (q (w 0xacc368888b0a82 0x220c1b182cb088e 0xb2c11141e7896e 0x80e43c8363058a) (w 0xd8c2e482cb0439 0xfac0a28078843b 0x111c1e6812b090a 0x874101422391fa)))))) (q (q (q (q (q (w 0x1abc16b81e9133a 0xdc47e82ef096e 0x2445be42039b6a 0x9443b4835d04be) (w 0x1bdc37986f50596 0x80c49b853d10e2 0x23f417782230da2 0x44c01b81e71b6a)) (q (w 0xbd444d41138272 0x224c1b1821d0596 0x12dc1088113112a 0x7dc00d80370272) (w 0x10ec13282148037 0x2a7c49541138afa 0x3be434f41398d36 0xbc20f3c57d0622))) (q (q (w 0x7de1888a8104b6 0x196c1ca836901d5 0x3534179826b01b6 0xb74731804f0576) (w 0xf943cb40eb8b8e 0x221c2f2814d083e 0xbcc0e280791cde 0x3ac76a8d0b02f2)) (q (w 0x2acc18880371bbe 0x5e63b1825e81d7 0x223442c863b1455 0x2a1c15d8557111e) (w 0xc4400d80eb1a2a 0x3302075c0370bfa 0x377c68588850182 0x221a101c0370392)))) (q (q (q (w 0x4b41e588851726 0x2d415d83950aae 0x25744e08a8701da 0xc4401b82031a2a) (w 0x156c28088fd016e 0x6c0758a810a32 0x1dc49440b58622 0x17f418888d5111e)) (q (w 0x3ae48f88b880ef 0x199c076c3a70fb1 0x1e41fd80eb08d6 0x17f468a822904c2) (w 0x221a075cea71566 0x3ac46181a5834a 0xdc2fe83af00ee 0x231203bc0b50036))) (q (q (w 0x36a40d240eb8f1e 0x3a9c075878f1186 0x2d403b8519006e 0xae439c8e0c80ef) (w 0xdc45c880910542 0x214c4ab80cf06ba 0x2864447829b021e 0x283c43e857103f2)) (q (w 0x2d63e288d91176 0x30c06880c906b5 0x2dbc56586f70dea 0x6964cf846b0c82) (w 0x80e4dd87931742 0x5a20e7c1cf1171 0x8465338cc5033e 0x11ac3338cbf01d9))))) (q (q (q (q (w 0xebc076c203039e 0x6ac43a40b5816a 0x2d446188c51702 0x6ae1ae8826816b) (w 0x80e62b8c8b02d1 0xa640df800f057d 0x21f45d48a191252 0x2a5446c88bb11aa)) (q (w 0x1502007c0ed1d4e 0x20a410186d108da 0x231445988c110ea 0x3e753800f1186) (w 0x3a076c35d0121 0x1fba007c3af016a 0x83405ac4c31002 0x18243038c570426))) (q (q (w 0x80e4ad846b11b2 0x184410684c71e0d 0x256c23585ff0c26 0x3c6fa84290406) (w 0x1dc35780370036 0x80c6d488c48407 0x6c01b8077001e 0x2dc77188f2801f)) (q (w 0xc445408c750aaa 0xdc0d7888e80ef 0xd2c2c34203801e 0x72a10ac69f099e) (w 0x4ac57c80190b8e 0x1e4737845f083e 0xc44179826b0026 0x3b8a009c0771566)))) (q (q (q (w 0x29dc4db8b8d199e 0x342c15d8ed5024a 0x222a009c3110026 0x34540d78229057e) (w 0x1d5c3b34019806e 0x20a41b28c9508a6 0x234c2c886671316 0xebc01b80191172)) (q (w 0x3a9c1018a95096e 0xdc00d800f0026 0x155477182148033 0x17f45408c75016e) (w 0xdc18880130032 0xbe2009c01b001e 0x4044c880b904f2 0xba42e38341090e))) (q (q (w 0x5a200cc39b0ff2 0x19a4142807796de 0xab205bc63b0dce 0xd7434b857506c2) (w 0x267c65481bd17f2 0x2dc43d8867162e 0xdc205bca0f039e 0x25f42ca834901a2)) (q (w 0x18242b881bd16de 0xdc2080c8d910d2 0x16ec2ca8127076e 0xd82092c5b91d06) (w 0x165403785750ae6 0x2d3c22783cb06a6 0x74c02281250c6e 0xa1c0de8c9d0416))))))) (q (q (q (q (q (q (w 0x17fc43386130c22 0x2dc2148df50202 0x177a022c39b0032 0x2dbc64585e10e66) (w 0x236445d887d0da2 0x1072092cea7152a 0x49e33389ef12e2 0x1cb43ac412b9d4e)) (q (w 0x20a41ae838b03ae 0x2af40db85911316 0x4ac469887b0b26 0x3a9c54a84b7039e) (w 0xebc09280b703f2 0x6c0078013008a 0x25b450e40b7806e 0x4047428b6f03f2))) (q (q (w 0x2782080ca9511aa 0x184c29384630d32 0x10c42841258c22 0x262c1bc888d024a) (w 0x267408085ff11a6 0x11405b84291bea 0x6c00780370026 0x22040878844801f)) (q (w 0x2a2414281c08027 0x18ec09340438cda 0x225444f889d0bfe 0xd043fc4045875e) (w 0x23ca05bc39b1322 0x3c0224101879a 0x35a007c01b006e 0x223a022c5db0b36)))) (q (q (q (w 0x49e2c981b31cf2 0x14ec13980ad1045 0x231454085190a02 0x21a43ea84ca815b) (w 0x1644093815506ca 0x1cfc05685fd0f66 0x11446a856f0df2 0x10dc18887c50bb6)) (q (w 0x23c57d40ad918a 0x3a047c3110876 0xdc72388bb015a 0x2b4075808e815b) (w 0xa6c07a40ad801e 0x1a6c69387150186 0x68437a86e90dee 0x315c02288d50ade))) (q (q (w 0x30e46284370f8a 0x23542b780bf0b3d 0x21f4061878f0226 0x22ec4628e47015a) (w 0x2b600780370f8a 0x7dc35d82ef1109 0x30e0078c97006e 0x140c2cc8a4b0941)) (q (w 0x11b4603817906ca 0x1ecc0aa86410dea 0x6c1d781f70bfa 0x2b4061800f011e) (w 0x217c3a18c9c8187 0x1cac0ec85a701d7 0x11cc62b807d110a 0x21cc45b857d0226))))) (q (q (q (q (w 0x50a07ac0371166 0x169c44341278a76 0x1bfc40e86e08257 0x4ac43081bd12fa) (w 0x49c3da887518ae 0x44c2368acb0e7e 0x18dc2ed83af0afa 0x20a095c6410c7a)) (q (w 0x11ac0d286f5041a 0x4ac46087bd1746 0x30c07a86410c7a 0x6c31b863d0c82) (w 0x23a061c0ad001e 0x22cc061800f0f1e 0x12e405f40f5806e 0x45c68940bf8da2))) (q (q (w 0x1bd41538a1d13f6 0x22dc05f859e822f 0x21cc3c78113167a 0xdc3d888b301ea) (w 0xbba05fc0c3001e 0x23c6da8d7d11fa 0x23e061800f006e 0x2b64048898510f1)) (q (w 0x199c5a785890d36 0x184120845306ba 0x1bdc3958763046a 0x11ac263807d0dea) (w 0xdc4dd878f0226 0x1f3207ac01b075e 0xd7419e859509ba 0x4ae236869b0122)))) (q (q (q (w 0x132c2c685030941 0x1bfc5be897d0192 0x1d641c7812b0d2e 0x106437c86f30dee) (w 0x267c2cd811308da 0x6f402d89448193 0x2cec55e896d143a 0x1b445b780c91182)) (q (w 0xebc07a88750f6a 0x30c056800f0036 0x289a02dc08f017e 0x3272047c40b081a) (w 0x2b60de8c5703b2 0x140c5ea803d0941 0x1bd438c817906ca 0xf8205fc6411596))) (q (q (w 0xd7419e85910802 0x315c34d81a10122 0x1cfc37b856f08d6 0x1e3c4a080c38df2) (w 0x20c1b2897e81eb 0x44e37c86f50996 0x10a0a1c0371129 0x8242cc85910aea)) (q (w 0x2f6a021c24506ca 0xf9450b83790d9e 0x3c31b88811216 0x20c02141698286) (w 0x49a021c6f50ec6 0x22543208acb0e7e 0xebc01b8169113e 0x166c00785db0036)))))) (q (q (q (q (q (w 0x16c738805b112e 0x1345cf8012824f 0x1842298b4f10b6 0x1bd43768763046a) (w 0x1b4444f87a90a7e 0x4e44b83af112a 0x13656c806100fd 0x1d8c2d0869b0086)) (q (w 0x15bc06187230e56 0x226c37c807d0dea 0x1e3c368894108d6 0xebc01b89bb112a) (w 0xdc009889f112e 0x3c00d81270bb6 0x18c0bc401380b6 0x3a021c6f50226))) (q (q (w 0x3b443e4045808a 0x1f140d7820f0d36 0x35fc02dc56f1176 0x18e45d817508da) (w 0x4543ea818f1069 0x16e3e2805b0996 0xd7424e80c70dc9 0x1402d82410a0e)) (q (w 0x12dc128806310d2 0x22ec0ba846d0f8a 0x1bdc37a871f0eae 0x223c02288d50df2) (w 0x4c007801b075e 0x285c7714045806e 0x16e1cd88f303d2 0x1a6c64a8a3915b1)))) (q (q (q (w 0x23542b78989157a 0x21f44a1875700b6 0x14e444781af0dee 0x12dc00d83af0da2) (w 0x3c009817508da 0x11602280371176 0x2dc0d7827509a9 0x18dc44788d5154e)) (q (w 0x14f4368898f1ad2 0xdc0ba8045084a 0x227c009800f0036 0xd942818a20808b) (w 0x301c12280eb08da 0x17ec2fe815507aa 0x74c0f785f51aea 0x32202dc57d0b76))) (q (q (w 0x1b4443688850f4a 0x12dc1d7805b0c6e 0x1bd43b186f90e32 0x11401b81750832) (w 0x4c00c81e70736 0x23ca00cc01b001e 0x285c5e78ee30682 0x640f4805b8736)) (q (w 0x4c00d857d03ce 0x13434d4019801e 0x2614236804d8086 0x1b3c44588850ade) (w 0x1bd43b186f71286 0xdc734899d0832 0x1634118884e80c7 0x1bfc432897d01a6))))) (q (q (q (q (w 0x1fe43c812b015a 0x26744a18539035e 0xd7425040c388da 0x138c270815707be) (w 0x30c05f80610a0e 0x18f45dc838f08da 0x1be439f84b7075e 0x267420c86f70eae)) (q (w 0x32545278ad8817f 0x21cc2d0898b022e 0x1d5c4a18b3d116e 0x1fa061c99d0dee) (w 0x1d5c4a184b7071e 0x261203fc46d0a72 0x11b403f856f009a 0x2fc36881af0186))) (q (q (w 0x250c37c84b7075e 0x106437a87630dee 0xebc00c8063133a 0x6c01b80450bb6) (w 0x66007801302ea 0x226c026c57d00b5 0x259a02dc6370c7a 0x126a031c04d1706)) (q (w 0x11a43ab8507192a 0x133c2a086f70086 0x226c66483790866 0x22543d4853900c6) (w 0x12dc1d7805b0da2 0x4c0228881006e 0x3e00c801b001e 0x13403186570681)))) (q (q (q (w 0xf3422384ce8027 0x6e6218a1c8033 0x3a021c62b001d 0x1364408045994e) (w 0x16e0a584590909 0x146c2b384590209 0x1b1c36187c302e2 0x1212031c6d70876)) (q (w 0x15c445c407f9d66 0x1b5c21d806a817f 0x31e55186288187 0xa6c263807b0df1) (w 0x21843ce8a190a76 0xdc203dc57108da 0x2dbc2ca835d06c2 0x6f465486090c0e))) (q (q (w 0x1b4203dc57100f6 0x32629d895f01ae 0x1ee236807b1186 0x1e7c2dc857f12f1) (w 0x18c23286730d02 0x170421d86d70d86 0x32a442d406383ca 0x1b0c2fe886f0352)) (q (w 0x18c315843b0dae 0x111c1364063994e 0x1b5c21d8063079a 0x34e1b18c3e80c7) (w 0x225c29d8a8f1469 0x1ec43740eb83ca 0x166c331814301d6 0x1340218063194e)))))))) (q (q (q (q (q (q (w 0x33c506407b801e 0x11b44378893108a 0x101444a89a505ce 0x329c031807b0086) (w 0x136026800f006e 0x5c416d851b07ed 0x30bc00e87c302d6 0x14e413683e513fe)) (q (w 0x10ec31580c70f1a 0x114026800f0dae 0x91c1ae8360803b 0x140447e84d70936) (w 0x11b42838e1280c7 0x31e64584c280f7 0x21bc400807b04a2 0x1312075c99d113a))) (q (q (w 0x3b6460884f05da 0xdc02180eb1129 0x76022801d009a 0x322c2ca807b0691) (w 0x15c466282990536 0x4fa021c1bd08da 0x3c8a022c29b0692 0x205c1574037806e)) (q (w 0x208a026c0cf1892 0x94403140eb815e 0x1b5c437806b18ae 0xdc061846d0c56) (w 0x3e007801d194e 0x84200ec81d104d 0x1bc3d040378c06 0x960148025004e)))) (q (q (q (w 0x1cac6348b410279 0x1f427987310e7e 0x27dc06340638fa6 0x18240dd859280d7) (w 0xa9471340c38ae2 0x1a6c14d8349093e 0x322c2b88b6f0e06 0x6d4495406b80d6)) (q (w 0x9dc27d4005800a 0xd8405182ac818f 0x32e462b85730147 0x1a6a082c69704a2) (w 0x1ec0828c57008a 0x1ec49b806a808b 0x49e09d84e680f7 0x2bc2095cb1511b1))) (q (q (w 0x11ac43a413f88da 0x14e427c414390e6 0xda0b4ca231632 0xde43d8ba11bea) (w 0x247c0ce824b0e65 0x18ec5338b191446 0x215c60f887082e3 0x1bfc2c841759082)) (q (w 0x22544ec88928353 0x22b41db8c98835f 0x12140a58aae8377 0x322c03b41c187e2) (w 0x140424240778bfe 0xf341f981c0839f 0x79e1e68b588383 0x2720f4c46d1699))))) (q (q (q (q (w 0xd2204ecb35037a 0x1a6c52b82990536 0x1ae03581ba83ef 0x39ec261895f0de9) (w 0x1e6404e8bbd00ae 0x2760078bb50dd6 0x2f1c101c4c71075 0x21ec4398875041b)) (q (w 0x83e007879910fe 0x3b4426381ab0d35 0x1e6446389b31d22 0x26b2108c177001e) (w 0x84410ac8bd0602 0x7c2107c00f041e 0x21fc43988750286 0xb22108c00f0f32))) (q (q (w 0xe540f5834d007e 0x16fc5918c411a96 0x27401fc64b0afa 0x13204ecea504ea) (w 0x274108404d8602 0x2c44372409d841e 0x186445282990b3a 0xfc0658c450552)) (q (w 0x1d0c1808bc711ea 0x84404e8849117a 0x1e641078ea504ea 0x3c448403f801e) (w 0x127c25d81f6813b 0x7de067802b0e06 0x132107c03f10d9 0x27442186eb06ea)))) (q (q (q (w 0xfc442820f007e 0x86c5d289d8807f 0x422026c00f10fe 0x1d4c4028391065e) (w 0x1d8c5728bcf142e 0x2de461f8379084e 0x15f4325885702ea 0xd8c237804d1d4a)) (q (w 0x21fc439884110e2 0x101425b859b0cc6 0x4c20bac00f007e 0x127c2518469088e) (w 0x215467c80cf1146 0x7dc2614131801e 0x391446d879903ef 0x1ad418383090376))) (q (q (w 0x243442341bb8436 0x4c410d81bb10a2 0x7ac3064131880a 0x242c10b8ee303a2) (w 0x6ee325857d1d4a 0x10140988ea51c56 0x22e40dd88948263 0x4c43d888bd1026)) (q (w 0x4c6007803f02ea 0x21c4080c4470201 0x21fc10d804d1232 0x4c4436404d801e) (w 0xf34479806a82eb 0x1ad41848919088e 0xfc04e821b0f4a 0x1a7a035c1750262)))))) (q (q (q (q (w 0x15f40678d01079a 0x5d4098809d1086 0x54a01fc03f00d6 0x852035c2e107da) (w 0xfc4424175801e 0x1e84106403f8262 0x21d4007887f10f6 0x3a6c2ea404d809a)) (q (w 0xee53b85bf0076 0x1fbc24c81651475 0x182414c82130b2a 0x10c6548cc50c0e) (w 0x3c3e4886b1c3a 0x3c08788908263 0x23744d98e910262 0x3c026803f118e))) (q (q (w 0x4c40bb804c8263 0x111c1e6808a8263 0x3c4358043041f 0x111c1e684d28087) (w 0x10c17388908423 0xa8a021c00f11ba 0x5dc02142158f4a 0x10e01f804d0262)) (q (w 0x7ac026c3e51215 0x132098c5bf1882 0x151c2a783a5142e 0xbec06c8eea809b) (w 0x17f447d86b5032a 0x21c45148501009a 0x3c43f864b0262 0x1e8408a82a310da)))) (w 0x50e0a1800f10fe 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,3099395307094896042008),(1,68727060914279),(2,98531254769271510093078563),(5,2435204432950112436228),(6,6715430086732680462484),(7,253),(8,118209849516191),(9,1058472920455127223),(10,8892375605648972603550),(11,8744716069821694279861),(12,14430027866),(13,463920792082898978),(14,29621818878360856819957764),(15,8670811988391269572771),(16,76171182063778900997243029),(17,990907380299677786),(18,1474565),(21,3557056532),(22,15287967853845603419626262679966097426),(23,11207548969),(24,210472778704242210344397905941),(25,999920077985366106),(26,1058464124227739799),(27,8855491096657019945012),(28,9298122900026426097684),(29,1085494518219350169),(30,18924920853),(31,1085494518017851544),(32,8634067135526174146650),(33,8892384612848630136917),(34,409874300838256684),(36,145138219417609),(37,145140366901257),(38,589330793994208437791870083162),(40,11275534473),(41,13423018121),(42,13423149193),(43,68725181661261),(44,50583239802885),(45,990907379293085786),(46,508967237944975399),(49,2231330006703546662819622233366567),(50,1842014031989407748),(51,8892393622245230207066),(52,307036333709990921774846672900),(53,71032583247635570348015706),(54,8389533741),(55,37386952409108),(56,1062978720179380399),(57,596758434229871177646676074586),(59,62129588314165),(60,13691617436),(61,58829979689013),(62,3317838),(63,8191345276104589115482),(64,319901152228742116419236840023526500139099),(65,1747458785141817348),(66,1044962120767660190),(67,128658363621468),(68,227806659927640986616747671556),(69,1040453574143393945),(71,59929222881357),(72,1787965339506991108),(73,4888650045274046785122026651254952),(74,3468397758508698230851),(75,963870936913985691),(76,8781713157805590405275),(77,117110136447129),(78,1491068),(79,94569275646117),(80,9298230999066229366940),(81,245137820256374471219661340706),(82,13020446739),(83,83418980840618570947960840),(86,10847194478179705593897),(89,72846562340409222574235817),(90,37480648430161828000268292),(91,1071983719337238697),(92,106663500800151),(93,22971509263769393049149468),(94,1135035764393869382),(95,128657088340052),(97,7181017129),(99,64080005257620259075326104),(100,4132548110152641470546),(101,562979092895604761),(105,101553901301149116282511385),(106,10182981046451145187346),(107,504464188275212366),(108,581898316321025566623774482522),(109,873797844385079445),(110,959373384130699413),(111,896272955930378274),(112,959373385405841557),(113,846777347407585433),(117,817072465820270046575325503511),(118,596756619586596502957550387224),(119,70730646760470012400336938),(122,279807698249709006652011094020),(123,1252047978965999641),(124,873787398823288983),(125,959367338091905177),(126,596757225156486620376194162841),(128,127008023060570),(130,445906396593668149),(131,968380583385489559),(132,968380584794800279),(134,596756620066324459212292563097),(135,127005875314841),(136,1035930730847559774),(137,34155954816241310586077188),(139,34155770317261632606363652),(142,1058472919515340958),(143,1080990362795556917),(145,71939757200665364160536739),(146,4169455099750543204356),(147,85232738680589865246228498),(148,1058473471284469929),(149,1080992560946446404),(151,7158066371160383324296),(152,8892389116447519334490),(154,71939646596776410226450632),(155,128658296160306),(156,3615944689500274851893),(158,6693923111197559127540556498272295),(159,117661971996755),(160,8892389092256921264297),(161,4888642616121878944970959993086004),(162,102814874558554),(163,873801142920011931),(164,1747458231359602728),(165,102815008776282),(166,873801142919979098),(167,963146972382791619788711100420),(168,14295916706),(169,8191345267310241005658),(172,3468397758508698255378),(173,1035883995629789225),(174,33537051009032),(179,959376684813295778),(180,990907374326603866),(182,10404378038770650734620),(183,1135039062928982040),(184,925803),(185,68727060783189),(186,128657088217141),(187,15704498229),(188,117269973818102245513986052),(189,32643801340972504824741916),(190,463913647270592546),(191,4612077878329313951748),(192,990909029500231842),(193,8892235967670567379097),(194,414381198463623194),(195,4612077878329716604932),(197,307042983687591145357162283012),(199,158331889221656),(203,88521290514584),(204,20605244947597045336423109457470652420),(208,31133455808767352121868292),(210,34156250067734231922417668),(211,117661972004869),(212,1769974031748055044),(213,3136297811238267019268),(214,8338743569067948712099),(215,954873084648456290),(221,72846451641945775238734004),(224,8670960624771561537626),(225,596757225156446080280483405977),(229,94569275629730),(230,126456320016422),(231,999914576332693594),(232,98967590600869),(235,161630893957154),(236,161635054706722),(237,409874300838060057),(238,508966136420147241),(243,999917327058411610),(244,481941791085076530),(247,100067035119783),(248,562997787882045444),(249,8671005645374336860327),(250,351309911415914535),(251,2535531482996243694349582847909892),(253,37782732333635843704324100),(254,8892371085556134215816),(257,4612167951421976969220),(258,68725315903492),(260,52232507236429),(262,563008783132565508),(263,127008022667354),(264,14429634650),(265,227807264501402405606068076548),(266,819723857765769240),(267,8892402629447102455981),(268,68725584338997),(269,15704498285),(271,1058472920455020731),(275,72846340749793457857699976),(278,60478844428361),(279,122609372348506),(281,8781708652005060698281),(284,68725584076829),(285,101717040857240),(288,46734747664413),(289,17249042672),(292,163830521225250),(294,1062978718233084067),(295,54836374775153059352304210917168742421),(296,6107603021),(297,1071986469458370723),(302,1040456320774742169),(305,99517682000020),(307,990910129817321562),(311,8892402629445491703964),(312,117106377400356),(314,101716906541208),(315,101717040758936),(317,3394610784962907176978),(318,70730277974230418609832026),(325,8892402627246200119465),(326,13221331042),(329,97318457409704),(330,7158160958298436976802),(331,129205166956698),(334,1801468441673351186),(337,562999986904825860),(339,117269973908161592201388036),(354,46734143561757),(355,4169459604451830079492),(358,7859159752197920850084),(362,1040456322922242223),(364,76170923854398413952327732),(365,999920077112557658),(367,118211795583124),(368,999920077649821786),(369,120960239001751),(370,1058459174680379546),(371,1040449723704877209),(372,1040449724912836771),(389,680095226618593350),(398,968374537346687129),(399,127008023158991),(401,1071983719337189542),(402,1085494517682479240),(405,8560329698827304501417),(410,842272647731691668),(411,22971509232241996432949276),(416,14967038126),(420,3136257265096450080786),(423,7158160952250988773529),(427,37782141979277038427799556),(428,62129588363351),(429,14499627259835474739218),(432,25692477869176789232009237),(435,8191345277757145284698),(441,68726725189715),(443,999920077851131994),(446,3800358080991910313988),(447,8389361693),(448,382846104527872036),(450,8892402629997261217968),(451,2150190461443821403691176671125508),(452,56631426211919),(454,12027736546106405347394),(459,8117526771866264838297),(462,67103316047930951925514398),(468,1053968770064572488),(469,1035945575865450695),(470,14295916634),(472,8389533799),(476,31132717844412317950951428),(477,3136320331435426938884),(486,14430134362),(488,124809335447700),(494,817073070873525210441589473322),(497,113813212455002),(498,14161297498),(499,8707921660866949849258),(501,129206375243866),(506,927853687049044059),(508,1053955576127045723),(511,72846340961487382174425246),(513,76169706090039430430900260),(514,1085494518219350199),(519,14832803930),(521,14832738394),(523,26106191963),(524,7584047183),(533,37783101327061914027786244),(534,807164714265613851773148651586),(542,69521056804001893512339540),(546,14832345178),(547,14967038042),(548,14966972506),(556,14966579290),(560,1135039063197188138),(567,68725181620297),(568,118211594346655),(570,118211795869897),(572,1787979085415464964),(575,122609170866266),(576,121510330343514),(577,121510330736730),(578,999920077649428570),(579,127558852731075),(581,122060220833863),(583,563006581223161860),(585,1004420378473513051),(593,1135017063367745556),(607,990909029768667298),(609,1747438439814627332),(611,5839167567),(613,1769956437951479812),(616,999913477022883930),(618,1040449725248503991),(621,27506124898046812728033284),(629,138554573111482),(633,4058765638007119265834),(634,959382182841122972),(636,999920077648904267),(638,66498668621149352527937626),(639,959370087005331609),(648,817129286034858294684882231336),(654,14832468058),(655,72846304045470240361341086),(658,8117513259417175564378),(662,8670969634721139105882),(663,1058466872805679194),(664,109963377287237),(666,117659958763611),(667,129207784612002),(672,52232842821710),(673,1058459723429593178),(674,67103500501872435883507802),(675,1062978720179544154),(676,8560329699924332789913),(677,71032767570948473843105882),(678,1071984270166532259),(679,1071986469458436186),(687,8707921675710759395486),(692,122060556337185),(699,8707921672961913077850),(701,56630352330787),(709,14499703851815465615364),(718,1783467236833591300),(722,8670992148869508694197),(723,8781690634857973473449),(724,4612194984565821554741),(725,127005942538403),(726,64382458077957500022628501),(728,418874900271570969),(729,72846562340419668203036763),(731,1823999633479925764),(737,1571798054347177988),(741,959382731456176297),(743,120960574849045),(744,8670929096825458040996),(748,8117526758670178992284),(750,4021872144912032161874),(757,1080992567792189531),(759,1135039062928752751),(760,68725718253597),(769,62129789820973),(773,14315236411082597957636),(774,1058448727910678691),(806,132507192090782),(814,76171181973689313243660324),(816,1805985234970443780),(833,1085495618200895648),(840,9297969753449839820898),(864,1751937640858533892),(866,117112082702493),(880,1769950939722170372),(882,1787965338231652356),(884,3285070),(885,68725181423645),(887,1135039063197188132),(888,3252489),(889,3350606),(890,3186766),(891,3244110),(892,3211342),(893,28110846098317549125206020),(895,216060678782980),(897,1751946989861617668),(898,1787957642791239698),(900,1769961388371099652),(901,2367765),(902,3252501),(905,3252503),(907,3186971),(908,3219739),(919,3186987),(920,3219755),(921,427883199239381026),(922,29139004497942),(926,1769943244281757714),(927,3219787),(928,3219805),(929,954862088324022309),(931,1486240109874995269),(935,3252549),(939,3252551),(941,3187019),(943,131953878605916),(950,129208120172757),(963,100617461948569),(964,3505223686612110770180),(965,70730056140361996006146090),(967,7382720599),(972,1245189),(975,8892402627248079167657),(977,8523413698179574841495),(981,130305551278274),(997,3320792278522405650501),(999,227806659706388154569925607428),(1000,3800421131386693500932),(1001,26307452999),(1002,59380540481577),(1005,33853834118372088529772626),(1007,26106257515),(1013,4612068867281768513540),(1014,828761848514101396),(1019,307042983687591149205452980228),(1023,1751948089373245444),(1024,26106224731),(1025,42882564284434),(1027,8892371075658582827061),(1028,68723033800733),(1029,72846340961487381234901150),(1030,1135039062929375304),(1032,990909030104211609),(1033,563008782930976772),(1034,846777347407716521),(1041,99740291237825933419839506),(1042,56631426146377),(1043,351317058375802884),(1046,8389304349),(1050,7315234848),(1051,22972025781606256782491652),(1133,15704498268),(1135,28110846098317550266187780),(1137,4612149932072913567748),(1138,1067474619869798548),(1143,28110846098320297904275460),(1144,351322555329773572),(1146,8389492789),(1147,8389533749),(1149,132507057873052),(1151,8670987630974753603747),(1152,68726724861989),(1153,8389410861),(1157,15772475602),(1158,59380809244745),(1160,126455917600820),(1162,60480320782378),(1164,68726725238869),(1166,68726859587658),(1168,1071985917487964323),(1172,7248601124),(1173,53881774612516),(1178,351317057100464132),(1182,1040449725718405270),(1184,7584014415),(1185,3252519),(1186,6912770084),(1191,6577430605),(1199,5839142991),(1200,68727060881444),(1206,6913015887),(1208,663631),(1214,46732801245203),(1215,7248601156),(1218,7584145446),(1219,6912786470),(1220,7382818886),(1221,7584145478),(1224,8781690621113876734121),(1225,2711630),(1226,8389533788),(1230,1884165),(1231,7583735853),(1233,495454789795766345),(1236,14361993221),(1241,138554169589859),(1245,14227791877),(1248,102816485318804),(1249,50583239729188),(1251,328785314934104084),(1253,77380144830941916288123055),(1254,8338770589565932830883),(1256,1085495069048692899),(1257,8523364145387386757278),(1258,8633977015148269445156),(1259,6936791018366443921556),(1260,59380205264969),(1261,8389361717),(1262,8389484636),(1267,13355409495),(1268,7181492262),(1270,1040456322788008085),(1271,7584178244),(1274,8389484604),(1275,7181344845),(1282,8892371099301170553033),(1283,1837513183423201352),(1286,46734747705364),(1288,138552223965364),(1289,596758434119240251700405469351),(1291,1071983718196240547),(1293,50583374045204),(1294,42883638157346),(1295,68725315903565),(1296,698225990808495883982532542492),(1297,7584178270),(1299,50583374045252),(1300,50583239802953),(1301,62129789829161),(1302,68726725238861),(1305,59379332751396),(1306,51682885672982),(1307,29140413915156),(1309,32988905938964),(1318,8389484580),(1323,562996688168656921),(1325,11216124832961974829088),(1333,68725584339017),(1334,122060220833990),(1340,959370086870974617),(1346,68727060938832),(1347,11476992165),(1348,62129655382057),(1351,12282282007),(1354,15705358435),(1356,120960709206164),(1357,56630956449865),(1364,1080980471284736091),(1367,13825851550),(1370,127005875265686),(1372,267420438916577909089035952156),(1373,101167352037399),(1374,7382818854),(1376,1080980467190964308),(1379,129205234262179),(1380,7181492318),(1381,26307600495),(1383,8389353501),(1384,1135039055815106667),(1388,161631632162855),(1390,129205234262191),(1392,51683154124870),(1393,6107619398),(1394,1071985919434211494),(1395,1085496718316462281),(1398,129205234262189),(1401,122608164495519),(1402,8892402603055400722598),(1403,905323042246467737),(1407,11073847364),(1410,37783101313549465609904132),(1413,15772328131),(1414,1080981565830029382),(1415,15772303523),(1416,4899495972),(1417,71032915189935411398230174),(1418,7248633924),(1420,7584178250),(1424,8338932739496235008195),(1425,8892402627248079315142),(1430,328789163828871193),(1435,51683154124822),(1438,126458065084500),(1440,58830784667689),(1444,12349530135),(1446,58830784970802),(1448,1324114368761503752),(1449,29140413947945),(1452,999917328870596761),(1455,8485961683954439651356),(1457,53881774686285),(1460,1085496718383702214),(1463,5704687651),(1466,59378191736873),(1468,360328106927792153),(1475,15704498236),(1480,3557138452),(1483,117658147291287),(1487,46731190542344),(1490,128654940856372),(1491,14295916630),(1492,6912925775),(1493,968374537346662553),(1502,8389042221),(1503,68726389317673),(1505,15168364757),(1507,1024045),(1513,328801260268757017),(1519,59930027982901),(1523,50583642480708),(1526,13624737989),(1528,60480052076579),(1533,140752253616209),(1535,1135039062929490006),(1539,884741),(1547,62129588052009),(1548,117661368910023),(1557,382838957232504857),(1560,76170850031399920573841494),(1565,120960574963781),(1567,101553901260615070033190937),(1569,6912958543),(1570,29139474259987),(1572,32988905807891),(1579,5503361059),(1581,1153042464845824152),(1582,54429852540964),(1586,990909030103613538),(1588,163830185680935),(1591,12550774938),(1595,1085495067035615368),(1596,91882494780252081864638493),(1597,1085494518957334697),(1598,1153054010657964233),(1610,12027664488512367419461),(1612,59379332751380),(1614,62125158744100),(1616,382846104058011668),(1620,59380205002793),(1621,6107619350),(1622,563000536661114930),(1627,112162736873626),(1628,3557179437),(1630,47834460561437),(1631,47834460725325),(1633,131955422748872),(1634,7181320242),(1639,8523323606392395554974),(1643,1085495067035598984),(1646,85232664893613570408022037),(1647,8389451853),(1648,68724644552745),(1654,112162871140533),(1656,918837140670292132),(1658,76170813101875824142565458),(1659,47834259382345),(1660,1135017065582338117),(1662,129205167055002),(1664,68725584338964),(1665,68725584339004),(1666,1062978718233223331),(1672,12396716462477425541128),(1678,8781713157805590503619),(1683,47834460635158),(1685,1135039055815106663),(1689,12175328522440708546626),(1690,120960574455894),(1691,101167352111273),(1695,3020234790),(1697,131953878605933),(1698,102266662354981),(1702,70126220762172394527023240),(1706,1135039062929211444),(1708,62127574949958),(1709,1053968768722395188),(1711,138554573111478),(1712,88521290481813),(1714,990910129817165977),(1716,129205166956638),(1718,14832804012),(1735,68726054101069),(1736,8670938104025115451543),(1738,120960574455877),(1739,9298239969427482067052),(1760,72846562344937562890952873),(1774,8523364145386782736542),(1775,127005875413161),(1776,959353042561581192),(1778,8523418197381021769911),(1782,1157547714076623044),(1783,802216278506893307816316559429),(1784,1085478024403820697),(1789,70126036245185464259338376),(1800,68725315903517),(1803,9740205156482844753944),(1806,1135006073419169829),(1810,1135039063197188164),(1814,1135039062929473620),(1816,15503868067),(1825,117661972774995),(1829,102265185853589),(1831,138554573144173),(1836,131957099831356),(1843,1135035764393869423),(1844,131956831862878),(1845,1049456374747553989),(1850,77379369982109781371060373),(1851,118209782390937),(1854,918837140468826260),(1861,103366643744933),(1864,1135024768069632083),(1869,132507192058014),(1874,1085496718316200105),(1875,131957100691567),(1878,131957100691550),(1881,10805797016),(1882,131407411994782),(1884,128655075287108),(1885,127005875363990),(1886,70126220951342273326072006),(1890,8560329698827103183043),(1892,1058449279075770522),(1896,76170222797047272945188932),(1899,9445732885813450178709),(1905,14430134434),(1909,102266662002749),(1924,100616455331999),(1927,122608902586519)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2422355 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111c1e68b5910d9 0xfc08a82a30286 0x3c43f87a10086 0x4c44f38b228287) (w 0x1fda10ec64b0afa 0x3445ef808f04b2 0x22c4650892b1466 0x3a944358e1d043a)) (q (w 0x3c3e485db0cc6 0x50c02188c71122 0x86409840d1801e 0x5fe50f817e8433) (w 0x88e3d28bbd110e 0x3440a180430432 0x224c6a28a328433 0x65422282fb01b2))) (q (q (w 0x1342fe88fb0d6a 0x26a432581150546 0x864021803f1d4a 0x88c0a140d981a2) (w 0xd82068c0d901a2 0x2c4462e840d04b2 0x32845ba892b1386 0x366007886b1c3a)) (q (w 0x1704094854d0a91 0x2dbc06c41958c96 0x36600788b119f2 0x224c6a28eeb0701) (w 0x86601d81950376 0x86408a8215041d 0xec021819501b2 0x10e0a1803f01a2)))) (q (q (q (w 0x25f426183490d81 0x2dbc5de86eb19c2 0x87444240d1837a 0x1ffc67b86f48287) (w 0x338440480010986 0x2ef43d8885f0e86 0x65600788bd10e6 0x2292107cea51109)) (q (w 0x83c08a8143032a 0x22cc0dd88848287 0xfc0ba88950286 0x24a201fc04310e6) (w 0x3844471861b1202 0x21fc3d088751752 0x2efc4714043801e 0x25b43d0885714ae))) (q (q (w 0x2104488887f10f2 0x9543c44143801e 0x1ad4368859f0a1e 0x86c6ad88db1252) (w 0x21fc66f89110f42 0x2ea0bac00f10f2 0x2ee2ca897f04ae 0xde44c3857b1439)) (q (w 0x295c05d83530792 0xb6434d896d19be 0x244443f814303f2 0x3c420846510f2) (w 0x8441c98d908177 0x50e234846d0032 0x238a05dc1750176 0x186c0bac96d105a))))) (q (q (q (q (w 0x40c10885050d66 0x24443d0887f0176 0x10c436800f10f2 0x1faa021c03f10f2) (w 0x25fc30c82570f42 0x3c43f887106c6 0x21c448888251256 0x10e01f804310f2)) (q (w 0x1a6c76883890355 0x3a4446b88c70ade 0x130a05dc00f0f92 0x2ef43758d8f029e) (w 0x32b40fb884e829f 0x1a5434b856f00ae 0x2ef43758b6f029e 0x2ee05d8195933a))) (q (q (w 0x23741bc807b0031 0x187203dc00f017a 0x2b646548a3b04b2 0x1c9c3aa8c95130e) (w 0xd7404886e10ef2 0x1a6c5b1849f0536 0x2dbc2b780cf0f92 0x1ec2ed8143001e)) (q (w 0x15bc25b83af12da 0x198c42a800f11ae 0x27203dc195001e 0xfc05d807b032a) (w 0x387400e407b8086 0x76007856f0f92 0x740fc80df1be1 0x2dbc34d83890177)))) (q (q (q (w 0x231c748807b0086 0x3c01f88d70ade 0x37e0bf88c0819f 0x2ef406f856f029d) (w 0x53a06fcb6f133a 0x37c067414396de 0x2ea067c043007e 0x224205dc56f12da)) (q (w 0x1a6c236844703ce 0x3c2b78b6f0176 0x222a05dc00f11ae 0x12dc08a886501da) (w 0x3b62b7817481bf 0x26745de80d101be 0x1ec06780bb007e 0x12203dc03f0086))) (q (q (w 0x1f3c68881651856 0x1c0c03086ed0ec6 0x6fc09c86990776 0x12649581bd036e) (w 0x22c467c88d70ade 0x2ee00786630f92 0x28342378bbd06c1 0x12434a85750ae6)) (q (w 0x1263de88ab06c6 0x1242b7899d0285 0xfc021807b0176 0x1fc2b140438cc6) (w 0xf3422384650093 0x51447d806680f7 0x32a05dc48500ff 0x13040be8803037a)))))) (q (q (q (q (q (w 0x315c14d87d111c6 0x32e4b68bbd0d36 0xc2435b81630555 0x2ef4065869911c6) (w 0x19c0e740cb92da 0x23ec22383cd0d6e 0x238c0aa82390612 0x204c45c896d177a)) (q (w 0x22dc06588b3112a 0x3c3d88873117a 0xfe01f8043167a 0x15d42b980570145) (w 0x50a021c6970d2a 0x10e5de8043004a 0x21f2051c46b06ad 0x2b1c1f24037806e))) (q (q (w 0xbec01b80cb9216 0x141435a837310de 0xfc43e860f132a 0x84a01bc00f10fe) (w 0x231c74880450332 0x1160078b6f0f92 0x11400982e701b1 0x1f24092861110aa)) (q (w 0x3c01f88e1133e 0x1bcc1048a06808b 0x131c16386d10cce 0x3c3e488c7034a) (w 0xeec0828068819f 0x4c45882c513b2 0x267c3e48045019e 0xfc470807711ba)))) (q (q (q (w 0x3c01b8891001e 0x7201bc0370086 0x150408b801b03f2 0x1dc2b7896d01ea) (w 0x238446b86d1157a 0x35544ce8b6f0bde 0x3b446a401b801e 0x267400d88f7177a)) (q (w 0xfc01b800f1aaa 0x22f447b88ba8037 0x3c01f801b10e6 0x2b2c4b88a848037) (w 0x33dc06b401d8df2 0x1bea01bc4730f1e 0x5942c9894f04aa 0x11942df8092807f))) (q (q (w 0x116325857d0087 0x11c4557807110dd 0xdc43a8ba7063e 0x21f42cd804510e2) (w 0x1de1d6890a80d3 0x17f410d860500d2 0x1a6007887f0036 0x21d4239895f0df1)) (q (w 0x1f7c3c74093880a 0x16cc43d40cf806e 0x7b44008323052a 0xc7c2388e9b155e) (w 0x21c40678875174e 0x142426584c30126 0x2f1c43e87a10b36 0x3c0b2887f1dd6))))) (q (q (q (q (w 0xfc2b6869e8127 0x1acc35a8093075a 0x21fc00d849100d2 0x178a034c00f0f42) (w 0x67434d83dd09be 0xcdc3ad8009033e 0x27d44a781650986 0x2e9410d88db149a)) (q (w 0x1a40fc8ea510f6 0x21f43d0887f178e 0x8a41784069801e 0x82c1d98ab88127) (w 0x95414185990cda 0x59420c850911e2 0x33e4ca860f0d6a 0x3465e388ef1511))) (q (q (w 0x14245e384cb0039 0x35e00787a110fe 0x3bac0b480cb10f5 0xbec0b280d7075a) (w 0x183c4ca85010d6a 0x3c43f801b00d2 0x1ad40b280d080d3 0x24f40838e9a81a3)) (q (w 0x3c3c1e88c7a81af 0x1e42688de101ca 0x70c6f883d306de 0x119420785c1009e) (w 0x1a6034886c81b3 0xaba06fc5c30a29 0x335a072c16302ca 0x39406f40ed8b7e)))) (q (q (q (w 0x130a06fc00f0f92 0x1f243fb80f59002 0x14f449a4105801e 0xa640c284e30666) (w 0x165405581570d32 0xbfc5ef8a3b0552 0x3c3e480df020a 0x2b9468e829481bf)) (q (w 0x74c306857d0c96 0x182469f81d111ba 0x3c43585fd048e 0x1c6c05486e4824b) (w 0x15d42b98cdd09ca 0x10042ca806f0d2a 0x1be030840b081a 0x37c00781251121))) (q (q (w 0x21ac70e88a300de 0x6c24887c911c2 0x139a037c00f00d2 0x28ec154803d0d32) (w 0x11cc430403d837a 0x9d409d84d509ce 0x296c0c781151892 0x1b44218803d10b2)) (q (w 0xc0437c84250a7a 0x130c39d87210e2e 0x8e401285b70996 0x1a403786190c36) (w 0x85c6b684b4807b 0x28dc32580c11146 0x15b434b89b306a6 0x21ac70e86910b32))))))) (q (q (q (q (q (q (w 0xf4034801b11c2 0x36542cb406f801e 0x2e446b68c5d0182 0x1ba054c247037e) (w 0xf6034803d11ea 0xa6c0c7870b01a9 0xa045a982af065a 0x237202fc05f0372)) (q (w 0x224439b8ea51002 0x41417f815f14b6 0x1be00788e103f2 0x182446e8ea51121) (w 0x17743ed40d5801e 0x2da092c4730a76 0x119476282e901ae 0x103403740b78b82))) (q (q (w 0x11c416a8ddc80df 0x2244145879f0a9a 0x3c2e086d10c6e 0x102c20383b481af) (w 0x21540788735020a 0x133c07e84d306f2 0x2dc45880d70a72 0x1bc09288c7174e)) (q (w 0x23842e0859b01aa 0xf4034801b001e 0xb3c1bc830a80df 0x18dc44881e50516) (w 0x3c239853b0f1e 0x2a617e80a881ab 0x77c4d9860d1145 0x3114052869b0366)))) (q (q (q (w 0x1be41ad829b08f6 0x215407887350152 0x14e429e80fd09a6 0x3c2e0848701ae) (w 0x238406a88c7174e 0x1a400d806f001e 0x11cc064406f807a 0x49a064c8c50153)) (q (w 0x192423980a50862 0x1b4444088871ad2 0x19843c1871d0a6a 0x86c30c8ea50b6e) (w 0x119476288f50b36 0x2962e08bbd0472 0x201c4418037110d 0x12440128813014a))) (q (q (w 0x134a012c59b0036 0x15346ee8341020e 0x121c3258b690252 0x11f40bb80a58b82) (w 0x2c32012c01b004a 0x2abc368810b086a 0x794212853d059e 0x223c03884cb0df2)) (q (w 0x23d472c85fd0c32 0x8e43e2889f0602 0xf40348025177a 0x39437d402580de) (w 0x4b42d580dc807b 0x3b1407684b500a2 0x10a037c5bf08ca 0x16542b689b30c96))))) (q (q (q (q (w 0x1be007806f06a6 0x304156829b106d 0x16543038353096a 0x1f2400d89b311ba) (w 0x3c70e88b11622 0x94c117815281ab 0x192c2a3854f00e2 0x6c03780d481af)) (q (w 0x224400785fd1c3a 0x6c20785fd01ae 0x1be00780691146 0x1a5c1a985cf146d) (w 0x1bc348859901ab 0x103c034886b1c3a 0x86a037c00f0036 0x23d400d83ad1216))) (q (q (w 0xdda037c06900de 0x1ba06ec447081e 0x186401e406f804a 0xc0447a86b70c36) (w 0x23843e28869037a 0x1a400d849100de 0x13f2037c00f004a 0xa2c2a6857f1832)) (q (w 0x2244072c5c10f3e 0x3c45140fd801e 0x15340a68040820b 0xeb4207805b1d36) (w 0x3a942e084651d8a 0x3f2083c09d0083 0x16c74d810701ba 0x41400d83ad081e)))) (q (q (q (w 0x12206ec02500de 0x2202024c40f075a 0x3bac5c380fd9d4a 0x8941e08dec820f) (w 0x26444e580410476 0x112455781e3051e 0x170406c84650092 0xeb4207805b1d36)) (q (w 0x99c07240418036 0xeb4207805b1d36 0x23ec09a852481b3 0x5dc2be80d7014a) (w 0x41c02d8e9b0082 0x6c1d68069081e 0x1bc01280dd0b82 0x1be2a3855e8083))) (q (q (w 0x396444f85fd00b6 0x941d6840f0d6a 0x238403483010036 0x2b2012c041001e) (w 0x311437f82a70d32 0x1be437889430096 0xa1c37b820b0dea 0x166c3e4886b1c3a)) (q (w 0x9420c83af00d2 0x9403488f7001e 0xd6429c8c308083 0x2242052c00f1446) (w 0x3c3c786370b4e 0xc7c1cd8ebc815b 0x2b44638ba701af 0x9405288dd0afa)))))) (q (q (q (q (q (w 0x3c02085c70036 0x29623e80d68083 0x9403488f70081 0x250c00081d88083) (w 0x77464e86f70c22 0x387432e8115133e 0x166c00d849110d6 0x94331841900d2)) (q (w 0x600780411162 0x2b6007817111b9 0x18dc44883790465 0x11cc29d878f097a) (w 0x356426540d7801e 0x3ad42dd80f706f2 0x794173847110aa 0x231c2be87c91122))) (q (q (w 0x1c4c06b8ba7001e 0x2b44cf86f70df2 0x1a400d88b10002 0x3c01280410832) (w 0x10630a8a2c8003 0x2b601288f700d1 0x3545ba40018002 0x3c435801b0d22)) (q (w 0x16c46e806f0bfa 0x1a443588a3182e 0x42078025075a 0x2c62034c00f0036) (w 0x198c46e8e250f96 0x16c08e40d5801e 0x231c4a080d5020a 0xeb424888b10202)))) (q (q (q (w 0x6c000840f004a 0x1d1a06ac00f00d2 0x2c64511842f1326 0x3c33188dd1c4a) (w 0x306404b802281af 0x3ad444881e515ca 0xeb425b810500b6 0x3c1d7840f01ae)) (q (w 0x231c2238366812f 0x25c007840f075a 0x6c03480d5075e 0x605680250002) (w 0x17fc0d080df0a81 0x23743688bf11682 0x25b43e48e67017a 0x235c4a2840b0ade))) (q (q (w 0x4641054025801e 0xa0441a8b9100be 0x1bcc3be861d05fa 0x25b443f84910cc6) (w 0x38744a2840b0ade 0x3c2ed88d710d6 0xcc4413811680bf 0x23842f78989130a)) (q (w 0x25144b6802500be 0x1f2400d84910d22 0x15bc70e886b10fe 0x96007800111ae) (w 0x7543ea87331239 0x356c55e86d101de 0x443c887b10ae 0x204c433405f8436))))) (q (q (q (q (w 0x86c54a8ca90f3a 0x400d849100be 0x31bc03c405f804a 0xeb4033807300d3) (w 0x23ec35b85010a16 0x1e844718155060a 0x21bc4b68857177e 0x8441fa826e80cf)) (q (w 0xd45858a1102d6 0x2abc67e823d05e2 0x3c23884750c9a 0x105c56784c2812f) (w 0x24440338878815b 0x94000801b1aaa 0x276a02fc00f00be 0x17c2033c86502b6))) (q (q (w 0x276c47186f50292 0x202424740d5977a 0x198c5de80d5037a 0x2674033856f12da) (w 0x2b401e40678002 0x337c43481bd13b6 0x1244033811f0762 0x45de899d0036)) (q (w 0x1442012c02500be 0x25b437b89430f1e 0xf453688c6807b 0xde429c87d30e7e) (w 0x399c46e80bd0da2 0x5f201ec00f11ae 0x62a02fc56f0342 0xaa4494859502c2)))) (q (q (q (w 0xa640db802b1972 0xae007856f0f92 0x17e2b7896d00bd 0x5f41be80971161) (w 0x1a6c082829b1122 0x21fc3e486f708f2 0x19e007856f12da 0x103c22380bb0209)) (q (w 0x17c4638ba700ce 0x21fc3e486630056 0x45a015c00f0bb6 0xac470898503ea) (w 0x7e400d896d007a 0x15bc43f87c9004a 0xae007800111ae 0x4ec37c83d909cd))) (q (q (w 0x2d7c14d80910a7a 0x9c40db84790d36 0x1674265830117be 0x186411c86610e3a) (w 0x6c5de87bd11ea 0x1a201ec00110f2 0x1bec03f807302aa 0x1864280803d075a)) (q (w 0x276c44d88d30bfa 0x12444fa8bbd11ea 0x21e418087bd0036 0x1ada01ec02b0002) (w 0x1f4182873b18f2 0x17e2b7896d091e 0x7e4033c56f1206 0x193405940698cc6)))))))) (q (q (q (q (q (q (q (w 0xf44ce80688123 0xf601580250002 0x6dc0b284db11bd 0x16a44b086b5129e) (w 0x15bc5de860f132a 0x35544ce811f00ce 0x940fc802b007a 0x3c000801b0922)) (q (w 0x120c31080728003 0x9630d858a8037 0x18ca015c00f10d5 0x3c463403d801e) (w 0x1ce00788b080d3 0x238204bc00f11ad 0x3c45e40b3801e 0x35600788548177))) (q (q (w 0x90a06ec00f11b9 0x3c3e440df801e 0x3be0078e4e81cb 0x399a07bc00f19e9) (w 0x3c7164107801e 0x45e0078d2a8217 0x365a08cc00f1abd 0x3c377411d801e)) (q (w 0x49600789b2823f 0x3a42093c00f17fd 0x3c67c4129801e 0x4d600784a2825b) (w 0x5ba09cc00f1019 0x3c2f7413b801e 0x5160078ad08287 0xe20a4c00f08c1)))) (q (q (q (w 0x3c05e4039801e 0x28600780a0817b 0x13aa010c00f0041 0x3c201414f801e) (w 0x29b42208920801f 0x2441a0839d155e 0x24623e84710c9a 0x16c03f852f05c9)) (q (w 0xeb40adc40f02af 0x2abc1cf8b1282c3 0x182c51684c282d3 0x23044f488c282d7) (w 0x41c4d180dc82df 0x5c604b807300d2 0x622086c4650219 0x2abc22c819301fe))) (q (q (w 0x140427c40ff99fa 0x15a20bac6b30bbe 0x2a6c03941778a72 0x28820bec09700d2) (w 0x1be420584010e32 0xf34296417f815a 0x16c2978aae830b 0xf342238b588317)) (q (w 0x64e69b818a831f 0x10620c804111e1 0x2de20cacd33049d 0x185422886b30812) (w 0x1ad412a8b2c8333 0x23c20d0c6170506 0x1ada0ccc9410332 0x11c0cc815d0b62))))) (q (q (q (q (w 0x6142a2415d8342 0x6161e684470a3a 0x19a0ccc29f0001 0x53c44d87a90cc6) (w 0x68673b8000829f 0x111c2388e4b0909 0x6ae0fc814e834b 0x7240e28d6d0bb1)) (q (w 0x6ac08241b78002 0x103c0d28d348357 0x2b20d2c47d096e 0x226c42d8cdf177e) (w 0x22040d281ab133a 0x1fac44a41a5820a 0x240c4ce8cdf034a 0x41444d856f12da))) (q (q (w 0x6060c08000834b 0x7fc2ca8def0399 0x211409089c70402 0x58c2f8815f1022) (w 0x1d3c18286b70a02 0x2b437b848f075a 0x337c0d28897029e 0x15bc4b68903133a)) (q (w 0x2252090c0010922 0x48444b8e43030e 0x6942b7899d1206 0x1ec2090c1051136) (w 0x3acc2b3414f9352 0x22544868892830f 0x6ae1518848834b 0x22ea0dcc1e90175)))) (q (q (q (w 0x28120ddc7c50546 0x16ac3f641bd9bca 0x408780e705a6 0x70e6ef8000837f) (w 0x316c2b581910925 0x2ad20c8c46518fa 0x16fc0c0801505c6 0x16bc346401588ca)) (q (w 0x12a413188e50d3e 0xc9400a8d6d094a 0x6fc02880ed18ee 0x40e184650b7e) (w 0x7262828894837f 0x72435985fd0085 0x70c2be864b0262 0x83444b4043837e))) (q (q (w 0x10c44e814f112a 0x10e09081bf080a 0x6c414882610709 0x6dc27a81df1d36) (w 0x1b140c0845913da 0xeb42078049095e 0x423285bf0136 0x3a6c6e08aae8093)) (q (w 0x16fc2a681808263 0x10e02188808363 0x35b414989d10301 0x407385bf04c6) (w 0x35b41cb8078837f 0x36c09741c98002 0x353419283950262 0x16fc16e804f1be2)))))) (q (q (q (q (q (w 0xf206dc00108ca 0x13c11383d3083e 0xf6000846505ba 0x4aa097cde51785) (w 0x2274255835313de 0x1d7c280890b0436 0x4ae0218121075a 0x4c62cd860f0191)) (q (w 0x4ac00985db0086 0x3c245fd41cd8242 0x73e31b8eb50cce 0x39ac1e18e750969) (w 0x73c2da8ae50732 0x1ad417d84ff0192 0x166c2ed8013039a 0x6040f5858101be))) (q (q (w 0x10c3af85010256 0x17aa009c0010242 0x4840958013025e 0x40409040138086) (w 0x4be0218d428257 0xd5a0e6c043113d 0x225444b8e4300da 0x73435986b502ca)) (q (w 0x4c095812f180e 0x4c0218aa880db 0x16ea009c88100da 0x3f4090404383de) (w 0x3f603b812080db 0x4ae1e6890b0241 0x192c09580130099 0x17d460c80430242)))) (q (q (q (w 0x4c325857d0be6 0x10e095812100da 0x28cc2b980311089 0x216c071846f1932) (w 0x5544498895035e 0x1ad4440800105f6 0x3f402185fd11f6 0x1582018c01300da)) (q (w 0xf3422382e11986 0x7c2021c50101be 0x53c44a88971c86 0x1d7c090804300ee) (w 0x22ca018c0310026 0x33a021c8a5006e 0x183c603404d8f52 0x38e3b6812080db))) (q (q (w 0x38c4498a6b1129 0x225a071c0310026 0x4842cd8893006e 0xc407186630bb6) (w 0x8425540e38026 0x423e8d651532 0x22bc01b88c48043 0x4840e18880806f)) (q (w 0x3f4026885a81fb 0x842ed859b006e 0x1d7c2808505112a 0x4c07180310242) (w 0xde2b8803e8063 0x1acc60386b5113a 0x13624880310436 0x5aa01bc491006d))))) (q (q (q (q (w 0x1ad444e88010606 0x86c359850b180e 0x2272026c04d0062 0x4c026821b034a) (w 0xfa009c1050062 0x8ba018c99d167a 0x2a6c452404d8892 0x53c15188b71166)) (q (w 0x36c47d803c81c7 0xf600085c115ee 0x104c22483e305b5 0x126c01482a281b7) (w 0x4164dd82a281fb 0x217a036c06d0f89 0x1fc1794121819e 0x15da097c0130257))) (q (q (w 0x3b242c28ced0c42 0x7c000416b847e 0x403f816a803f 0x7c2a180fe82d7) (w 0x3fe000814100fe 0x22b4455819f1699 0x240c4ec8373066e 0x2a540188d8f0b26)) (q (w 0x86c35a88db02ca 0x60c07f810f0332 0x4009809b03f2 0x1fc06d810c81ff) (w 0x2bdc03c803d030a 0x173416e804f044e 0xa341e940db8002 0x2a542e6804f08ca)))) (q (q (q (w 0x111c019404f807a 0x36c10d804e8067 0xfac65b404f8026 0x5ac28e83e50046) (w 0x8e000814100fe 0x36e60380bf007d 0x1ad40b2853102f5 0x36c086c1990a1a)) (q (w 0x7e435a88db034b 0x4c011821b0136 0x13e07f804f0002 0x407fc1830139) (w 0x63c08781708307 0x60c04e80130046 0x11b407e404f809e 0x5c603388b681fb))) (q (q (w 0x198c08a899d0546 0x404d803d03f2 0x43c071403d809e 0x404d8115063a) (w 0x404d888481c7 0x60c28280fc8307 0x13c01e811501c6 0x38e00080ff007b)) (q (w 0x43c034853b01ed 0x26c05d846d063a 0xf4071809d0002 0x53419a403d809e) (w 0xdac03c8e7d038e 0x204425884810906 0x13e00080e7075a 0x16fc12e87871015))))))) (q (q (q (q (q (q (w 0x3de182848e81c7 0x1fb417d816b170d 0x39c00982d309fe 0xdc44640ff8002) (w 0xf940ab4037980e 0x38c000415782d6 0x17f4022821a81c7 0x7ec46040458d66)) (q (w 0x349c247838c82d7 0x2c057816b098e 0xd742ce819f0eae 0xdcc2c88903026e) (w 0x86c54a899d0b26 0x59406d850d0332 0x14040ab821b0d6a 0xbec097400b8026))) (q (q (w 0x2c097c6b711b6 0xebc0c780e30017 0x222a09bc013009e 0x22144a7890303f6) (w 0x4c2808157152a 0xbec095416b933a 0x5ac095c6b711b6 0x80c443416b8026)) (q (w 0x36c5e38183911a 0x55c10d86b50436 0x6be0a780130a02 0x13c0b5803b008a) (w 0xee01e81370026 0x13fc134830f0391 0x10f2027c00101f6 0xc0c07b41378a0a)))) (q (q (q (w 0x69c15186b7116e 0x6840d3c115026e 0xf400980e3009e 0x14ec08841c98076) (w 0x44600981811a6a 0x35b446d830d15d9 0x4c08881cd8a02 0x3a2c73e41118002)) (q (w 0x4073839719da 0x51c07c8188839f 0x71c74d855d0aaa 0x239473e868d0d26) (w 0x3b140e78d6d0a52 0x119400985bf037e 0x44400080e7007a 0x40e4803b01ce))) (q (q (w 0xc14247888a81f3 0x1acc4ce86b704b2 0x14144424111826e 0x3e40888045028f) (w 0xee01e803b0392 0x2a5435a89d90061 0x4c28081570436 0x22b2005c12f0016)) (q (w 0x30464c88a70406 0x27540d982550586 0x1ad406d800105f6 0x4bc28081570436) (w 0x3fc018c14f0026 0xb4c01e803b031e 0x86c2cc40458002 0xd4c5f6841f049a))))) (q (q (q (q (w 0x9a46768d6d096a 0x13fc3f681b3150e 0xb4c00980e701f6 0x39dc02140f98002) (w 0x166c5e384c31002 0x142c28481370f62 0x3fe00080f90a0a 0x407c8e77034d)) (q (w 0x277410f80428223 0x3f435b82fb010e 0x4c07f81110b36 0x198c02280f9022a) (w 0x2042021c03b007a 0x116000840f075a 0xd0c3d58d051d71 0x12d40a8835317da))) (q (q (w 0x407380131022 0x21c0e68000810f 0x21e01d80430026 0xd1c1d18ccf0171) (w 0x64242805b09a6 0x6bc22383cd0066 0x36c0b589d50366 0x14040ab821b0d6a)) (q (w 0x66009812b0026 0x3f405cc0f7116d 0xbca07ec99d022a 0x3f42be864b0132) (w 0x236c17d85fd04b2 0x640a386b70d66 0x21c01d80430026 0x4c027809c8033)))) (q (q (q (w 0x32ac034403b8032 0xb4c09980f10206 0x11404e80438002 0xf4073803b00aa) (w 0x13ca01dc0010032 0x41c1968bf10492 0x55c0b2815f01ba 0x1cc400985010a26)) (q (w 0x21e04b86f90e82 0xee4382819f040d 0xe451380ab06ba 0x66403480bb01ca) (w 0x32ac05788028073 0x1bb40258039010e 0x1bd437b8b630d36 0x4a4034856f12be))) (q (q (w 0x45407181a1012e 0x2d201cc3af0176 0x55c06e89f70186 0x21e07280130a02) (w 0xf401580390139 0x21a01cc0190076 0x63c0948a290482 0x30402140878176)) (q (w 0x1cc0968087026a 0xe402a809d0176 0xf400c802b0076 0xe628e81568033) (w 0x1644458c4302fd 0x340c12c846d0a0a 0x201dc82d1232 0xb4c000403d85ba)))))) (q (q (q (q (q (w 0x15616880008087 0x202cc1c50001 0xad40004087838e 0x2d615880008133) (w 0x2071c2b70001 0xc3400040fd861e 0x40e15e800081ff 0x2088c2c10001)) (q (w 0x39c000412b8576 0x3a6074800081cf 0xa72097c7ed0001 0x66439e41338332) (w 0x5466788000829f 0x20afcced0001 0xb34000416b9756 0x6264e0800082ff))) (q (q (w 0x20a0c1410001 0x66419b41a78f0e 0x5e00b8000835f 0x2053c199014d) (w 0x3ec00041bf8d8a 0x386070800081f7 0x20e2c4ff0001 0x2054000409b8136)) (q (w 0x360068000838f 0x20e4c9d70001 0x12fc00041cd93da 0x74653c8000839f) (w 0x20b3c1670001 0x16b400041ad835a 0x7662d2800083ab 0x20eec5d10001)))) (q (q (q (w 0x6640bd40818102 0x6063800082f7 0x3ba063c5850a95 0xb7a037c5fd00de) (w 0x62600980e70312 0x61411b80ff05e1 0x18320f1c0ef0333 0x63c08c4087810e)) (q (w 0x111c1e6808b0032 0x45430781ba8117 0x63e0c4808b0032 0x22c0c481a1028d) (w 0x64a045c18f0d66 0x7220c4c01f07ca 0x147450d815f0182 0x49c0c485010826))) (q (q (w 0xf404580190026 0x4540828126807b 0x41600c8ac10116 0x26c56080ef007a) (w 0x6408c403d8032 0x186c471403d807a 0x185c1ab418991aa 0x11ac263882d0312)) (q (w 0x114093810b1376 0x4ba0c4c08b0032 0x18dc1298e690086 0x41429d80e70da2) (w 0x17f40458013024e 0x62401e801901de 0x4c02780f8807b 0x6408a81ba809f))))) (q (q (q (q (w 0x11ac181835681f3 0xf4082c6b5197a 0x63e0cf81ae8313 0x640458189024d) (w 0x626093810b1376 0x1ad417d8aff03a1 0x1acc28084b506a6 0xf6073803d0327)) (q (w 0xf404580190311 0x22dc00188b8807b 0x6260e1803c8007 0x6ee3078019111e) (w 0x7260c480451109 0x4120e8c08b110d 0x7240e881e79376 0x6ee0c480450376))) (q (q (w 0x22ec3e281051189 0x416022808b0032 0x1ec442f80d10d65 0x34608281bb008a) (w 0x143c515842b1511 0x1ed443089950a1a 0x6ec02281e70116 0x1bc068c0d1020a)) (q (w 0x4c01e81a70032 0x34201ec019111e 0x13a01ec03d0c1e 0x3e4447804f8136) (w 0x346307803d0032 0x3e404581731165 0x482045c03d009e 0x22c48c89bb0312)))) (q (q (q (w 0xf402780f901a2 0x3440738192809f 0x246402788848117 0xf601e80d10116) (w 0x5ac31b878f00d1 0x26c097809f0142 0x71407f80fd008a 0x10c01e80e701f6)) (q (w 0x2b6455e404f8026 0x43c34d8143012e 0x250c04182410b12 0x4a426386f70dea) (w 0x3940fc81a100d2 0x3bc02780bb0166 0x385a045c03d0032 0x20c12083630b1e))) (q (q (w 0x131c37b86f50de2 0xa1c0d080690252 0x39408a808b0056 0x3bc02780bb0166) (w 0x75a045c03d0032 0x25c55e89290336 0x22c01e80190286 0x34dc0b4834e8137)) (q (w 0x7c04d81e5034e 0x26e021801303f2 0x28a464c81630a25 0x45c65f8b510096) (w 0xac08e82871512 0x1bc44a1876f0136 0x257c06b86f70dd2 0x1a402280bb0252))))))))) (q (q (q (q (q (q (q (w 0x6405981150342 0x164a00cc03d0116 0x3ec02781b3024a 0x28d2022c03d0116) (w 0x14ec02280bb1692 0xf400c81a100d2 0x6601e809d0086 0x19a01ec0230025)) (q (w 0xf4021c8d50f8a 0x772022c21b03f2 0xb7c0db812b0132 0x1e407482de8097) (w 0x12ac5f68d04809f 0x17f428084f5039e 0x22e03a847d0436 0x22c35b82fb0095))) (q (q (w 0x11f40a0804f00ea 0x2302025c0130436 0x12c033804f8152 0x86c2ed81f9133a) (w 0x183c0fc8043008a 0x11661d817a8087 0x2a54359850118c9 0x4c56e81c08097)) (q (w 0x1d635a82fb0a02 0x7e403a85090089 0x140435a816508fa 0x10c02580430d66) (w 0x2674033404588fa 0x7e4331803d009e 0x159a025c5db008a 0x23459084571ac2)))) (q (q (q (w 0xdb41f483510756 0x60407481d500f2 0x7c0e3810303b2 0x6400980550b96) (w 0x1ad428082fb0232 0x10c02580df0d66 0x11cc0b7404b808a 0x66c0cf869b007e)) (q (w 0x253c4818593035e 0x1acc4ce86b502ca 0x7e40258a950922 0x1e2a021c0450086) (w 0x67434d847309be 0x164c48181af033e 0x5b2022c50b0a12 0xbec081404b87be))) (q (q (w 0x5c46808d030182 0x10c0fc8055133a 0x222a033c03d0cc6 0x68c3ab842d0b46) (w 0x28a4656858906ba 0x31420580890b3a 0xa8c6808be7105a 0x11b468186b304b2)) (q (w 0x19c4ce81710a0a 0x10c0fc8663007a 0x78c3594067896e 0x15469b81c10a02) (w 0x96420588f080eb 0x340c3598be714ae 0x109403a850508da 0x1540088d37155e))))) (q (q (q (q (w 0x4ec021810b0026 0x1d600c8067133a 0x1aa044c1e30025 0x8f422380c7035a) (w 0x1acc17d85010382 0x4c1e680890d6a 0x1d401d80670113 0xee02180670216)) (q (w 0x1c7412784330095 0x242bd8cad0ec2 0x102c01680650cc2 0xc0c24d86b3018a) (w 0x340c02781ab105a 0x267409f85051a02 0x198c0b880230032 0x26742ed81f90026))) (q (q (w 0x2aea004c0430076 0x14e40c58a3503c2 0xf9402a850100d6 0x1faa011c013003e) (w 0x1adc047825912be 0x42c235899d0d66 0x14140118118805b 0x24093810b005a)) (q (w 0x1a6a004c0430076 0x15c4818593031e 0x5c4011c16506e6 0x7e4359899d0d6a) (w 0x2454a821b0086 0x396401186b2805b 0x2a5401686630006 0x10c0fc80090436)))) (q (q (q (w 0x337419981948007 0x19433087610e3a 0xa468086b30816 0x1adc24d83050606) (w 0x236a004c46d0a0a 0xf9a011c21b008a 0x73c0c08079046e 0xb623e815a8053)) (q (w 0xbec1788a8702fd 0xee00180130d6e 0x2c3c0408b0b02cd 0xbc2021c47d0032) (w 0xa4306823f01c6 0xec2808a990956 0x6fc47d804303e6 0x4c001847d005a))) (q (q (w 0xbdc54381dc8053 0xeb400d807f02be 0x14245e380ac8037 0x176c331804f133a) (w 0x4c01480030036 0x1adc12c80f6805b 0x13c4ce802d0d66 0xc00d85db0cc6)) (q (w 0x5a00dc0130052 0x8dc17b40178c42 0x1fc0c2802981fe 0x2405c402d8026) (w 0x4dc35986b704b2 0x176c001899d005a 0xa428e402d8036 0x4c014c07f02ae)))))) (q (q (q (q (q (w 0x337c09b8386808b 0x1ec445b885f1166 0xb4022813f0012 0x6e2ed80030036) (w 0x13d2016c1990025 0x271c178813901fe 0x17c0aa818d02c6 0x337c5e383b10df6)) (q (w 0x124400c813b0026 0xdfc2614045875a 0x1bd466f8bc7008a 0x103c0c5823d1752) (w 0x49c00983ad133a 0x2c12022c01b005a 0x2194307894102ba 0x49c4ce804511aa))) (q (q (w 0xc01680190276 0x267410240458036 0xb409380450216 0x21c27a402d8036) (w 0xec28080210302 0x11f40df804303e6 0x6c001802d0026 0x184284827a8007)) (q (w 0x2540ac873f07be 0x2b8c4af80f30df2 0x49c2398cab0a76 0x6c09d85db0006) (w 0x42a001c02d0032 0x6c01680030012 0x267401f40038bb6 0x86c24886b30d6a)))) (q (q (q (w 0x5d200dc003152a 0x36c4ec88ad0752 0x1ad454a844700f6 0x641e686b30a02) (w 0xb6001821b0036 0x2e016801b0015 0x6e247880111a5 0x142c18180270986)) (q (w 0x1acc35a85930a12 0x2c0018a950436 0x247400e88d88017 0x3a9c756801b0e8e) (w 0x253c26584c30eb6 0x5944ce89030b22 0x2a540058e590d66 0x2b02001c0030436))) (q (q (w 0x584009400b8012 0x3a9405488868037 0x1db42ed86630b36 0x16ca00ec01b0006) (w 0x85c6b68181064a 0x285a013c57d0c96 0x1db42be85370246 0x3841f48150805b)) (q (w 0x17cc129800d0396 0x5c00c82770026 0x144013802d04ee 0x85c00c801b003a) (w 0x4c001857d0c96 0x5e0048884801b 0x342ed8ea5007a 0x85c01c401d8006))))) (q (q (q (q (w 0xc009857d0c96 0x163c1948b2c804f 0x1d943868c3f014e 0x186402380250b3a) (w 0x1c3419380a6804b 0x1acc35a85090b3a 0x22940238acf004a 0x2a45e388b315ce)) (q (w 0x9c00481ab10be 0x176c006801d0f32 0x198c001859b0032 0x1ad401b86b2801b) (w 0x86c009804901b2 0x108a00ec003001a 0x3a427a8079094e 0xfe408889cd0ce2))) (q (q (w 0x77c2c082fb0322 0x60435a865100b2 0x3b1435985010362 0x6400980b708ca) (w 0x19ec2b040258b82 0x8841a08d6d0cf2 0x16042a689d11bf6 0x6fc0b381b703be)) (q (w 0x9e2e0832b090e 0x130c40080a91185 0x142c284802d8606 0x9c35a8c0711b6) (w 0x6400e802500a6 0x86c33180030b36 0x53413e401d801a 0x1a7c71881cd0afe)))) (q (q (q (w 0xc0098025875a 0x9e10d86b30a02 0x2bfc0bf4037801a 0xc941a980150073) (w 0x1404028800301da 0x7435a82fb0d66 0x56006821b0032 0x1a0c0b387a31569)) (q (w 0xffc0cb83a113a6 0xc7c00c84710a3e 0x2a640e6847d037e 0x12ac1a980390077) (w 0xbec280800308fa 0x86c00e86b30d6a 0x14240168015001a 0x301c35a8165006e))) (q (q (w 0x198c001859b0d66 0x60a00ac00d0436 0x86c35a8c070606 0x36c08081c3003b) (w 0x5446d821b0d6a 0x54a016c00d0006 0x16c0428e9b0a9a 0x17041e684470066)) (q (w 0x43402a8030806f 0x7e406d802d006e 0x1ad446d85010026 0x3410d8003002a) (w 0x219c06988ac805b 0x674115403190a2 0x275401885710bc6 0x40401983d50032))))))) (q (q (q (q (q (q (w 0x132c3b285010cc6 0xb418184c30e5e 0x1ad406d850d02ca 0xc00a8c0711b6) (w 0x230a016c00d0436 0x24c1ee40318146 0xc42b88b1506ba 0x130c3ad801305f6)) (q (w 0x59460386b50606 0x86c35a88db0a1a 0x5446d86b501b6 0xb6016800d0436) (w 0x141418180f51171 0x236c0b2802d0a12 0x86c00a86b5180e 0x1dc001400d801a))) (q (q (w 0x340988002802b 0x1542e5890a805b 0xde18180408063 0x142c03686b5111e) (w 0x3401680310d66 0x54001876d0bb6 0x223c0678858805b 0xbc2018c00d00da)) (q (w 0x7ac2d5860d016a 0x4c2be8537047e 0x5401680310073 0x9c00ac4910006) (w 0x7341e280a4804f 0x8425581bf18b6 0x37c35985011532 0x86c00680030032)))) (q (q (q (w 0x322010c47d002a 0xc0c26180411002 0x3964285850900da 0x34001859b0d66) (w 0x8401380150436 0x860e18002802b 0x542ed80170111 0x69200bc021001a)) (q (w 0x3472c821b0202 0x51c001801511b6 0x54010801711b6 0x77c47f401783f2) (w 0x62a010c57d00b2 0x147403540278a02 0xbec1788af3046e 0x1bc03880270d6e))) (q (q (w 0x841f2800d0bfa 0x17ea016c0130006 0x62c11e82f308fe 0x14040358af31d6a) (w 0xb435a86b305f6 0xc010857d07ca 0x2b3c01b40218026 0x84005888f0d6a)) (q (w 0x540e1806d0bb6 0x36a005c003001a 0x5c0e1821b003a 0x340058e5911b6) (w 0x2fa00ec003002a 0x236c00e80230a0a 0x540fc80170016 0xf9401386b68017))))) (q (q (q (q (w 0x52c179829705f6 0xc2fe806f00e2 0xbec06540178026 0x4c00180170d6a) (w 0x48445d4017801a 0x176c00b8009003b 0x2c006801500da 0x121406f81868013)) (q (w 0x40422380331986 0x5e2808019079a 0x8675980df0ac9 0x2e5c0108ebb0099) (w 0x4c280801905e6 0x2c0098001002e 0x236c0068e5905f6 0x6400180150012))) (q (q (w 0x4282801c8003 0x1b4005800911b6 0x272000c00d002a 0x602001c0130122) (w 0x1a40be853b1ad2 0x4c0a08d6d0006 0x10c04e40038036 0x2512004c47d037e)) (q (w 0x208c0ac81b507fa 0x32ac34d80af0266 0x2403484730a76 0x1ba439f80030056) (w 0x25c2b7896d0df2 0xe00d80010bb6 0xc004c0390139 0x25b403140038002)))) (q (q (q (w 0x41c3688abd017a 0x25c001812501ba 0x122c05e400b8002 0x1b4429c853b00d2) (w 0xc0058001020e 0x4c20780248017 0x272006c00b0006 0x7b457a40158386)) (q (w 0xec74d8aaf1ada 0x11f400981bd08e2 0x4005809d063e 0x6d41d7800e802f) (w 0x53c3ac838d03a6 0x2bc3798095059e 0x257c37c809d01e2 0x14ec59b8ae1198a))) (q (q (w 0xac00b806908e6 0x166c00180dd002a 0x64000800d0016 0x2e01a82ce8007) (w 0x103c02d8ed7095d 0x14ec00c8013075a 0x31a40a4800b00d2 0x74c02e85390e62)) (q (w 0x2614368809d0fa6 0x2cc0a180df1316 0x2e0018001012e 0x472004c0010012) (w 0x3740778145002a 0x2c00080030012 0x31404181a88007 0x39409681350482)))))) (q (q (q (q (q (w 0x2ec236801901aa 0x1cca004c0010006 0xfbc084400b833a 0xde422e84d9089a) (w 0x3b8c4c3864d155e 0x7c56c80110682 0x7e400980551a6e 0x3e0758caa801b)) (q (w 0x5da006c00d0139 0x46c273850108ca 0x2c41ef849d026a 0x11b400380ab015e) (w 0x340158005029e 0x1d643b0800f00d2 0x1bcc37c869b0e56 0x176c2b7896d00fa))) (q (q (w 0x4c014825108da 0xc05d801901aa 0x5404b40058002 0x132a003c001000a) (w 0xde43b285bb005e 0x1c0158bd3187e 0x2b9c039812d0482 0x25c034857d0c96)) (q (w 0x11b412880050152 0x39400986630052 0xc05d801901aa 0x46a002c5db0002) (w 0x44c0c680cd151e 0x25b40e9805d013a 0x25c0a1856f130a 0xcb2003c0b301ca)))) (q (q (q (w 0x5e2006c18d197a 0x2a2465f85131452 0x1bd43b5800d0106 0x6640348129098e) (w 0x39400a802b050e 0x2ec00280070166 0x400c80d50006 0x141c24e40078026)) (q (w 0xebc0ed8178801f 0x94437a86f90012 0x2cc003846d0832 0x6406a80e5000a) (w 0x1600080030176 0x41c56c81b90279 0x2f43e9873f13d2 0x374564807d0e56))) (q (q (w 0x14092809712da 0x1272003c0010006 0x334279891509ba 0x2fc43c48c690e12) (w 0x1f4c39880070186 0x41c4f4896d1592 0x4940728097017a 0x35400280dd13ee)) (q (w 0x400180bb0032 0x1c0008014800f 0x17f450982ce8013 0x2741a9859303fa) (w 0x34120827f0402 0x40423280690252 0x46c03980f10b7e 0x2e7c0c680cd008e))))) (q (q (q (w 0x49400180bb01aa 0x40158007000a 0x3600c800900a2 0x274034840500e5) (w 0x1bd4368853f045a 0x2ec00280dd0fbe 0x1e00380010006 0x334006846d001d)) (q (w 0xac06180070986 0x3744fb80e50012 0x2ec00c80d5000a 0x2a001c0010006) (w 0x52458c8a230c06 0xc059811f028a 0x800501ba 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h31 h32 h44 h48 h50 h52 h58 h59 h61 h63 h64 h89 h108 h112 h114 h122 h123 h125 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u95 := (R u31 Z1534 31)
  have u29 := (R u63 (R u32 (R u31 Z1538 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1541 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1543 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1544 31) 32) 63)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2422355 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3972,(R u1 Z6 1),(R u1 Z6 1)⟩,Z963,(R u6 Z1915 6),Z2755⟩,⟨⟨(R u71 Z302 71),(R (R Z4063 u27 27) u29 29),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u32 Z1174 32),(R u121 Z2098 121),Z2901⟩,⟨Z507,(R u32 Z1494 32),Z2329,Z3384⟩,⟨(R u71 Z721 71),Z1752,(R u121 Z2529 121),Z3823⟩⟩,⟨⟨⟨Z35,Z3994,Z35,Z35⟩,Z1000,(R u70 Z1951 70),Z2782⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4087 u29 29),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1274,(R (R Z2142 u58 58) u170 170),Z3052⟩,⟨(R (R (R Z553 u28 28) u44 44) u140 140),(R Z1531 u96 96),Z2361,Z3470⟩,⟨(R u1 Z804 1),Z1786,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4016,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1051 u69 69),(R u71 Z1997 71),(R u63 Z2814 63)⟩,⟨⟨Z421,Z4126,Z421,Z421⟩,(R (R Z1320 u89 89) u122 122),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3204⟩,⟨Z610,(R u65 Z1673 65),(R (R Z2404 u15 15) u48 48),Z3557⟩,⟨Z866,Z1829,Z2680,Z3929⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4038,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1093 70),Z2049,(R Z2858 u127 127)⟩,⟨⟨Z457,Z4163,Z457,Z457⟩,Z1417,(R (R Z2297 u61 61) u173 173),Z3319⟩,⟨(R u6 Z650 6),(R u50 Z1705 50),(R u112 (R Z2482 u108 108) 112),Z3670⟩,⟨Z929,(R Z1876 u5 5),(R (R Z2722 u61 61) u181 181),(R Z3950 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3980,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R (R Z976 u28 28) u52 52) u148 148),(R u6 Z1923 6),(R u50 Z2760 50)⟩,⟨⟨(R u71 Z310 71),(R Z4068 u27 27),(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1186 u23 23),(R u121 Z2106 121),Z2906⟩,⟨Z516,Z1500,Z2337,Z3390⟩,⟨(R Z735 u95 95),Z1763,(R u50 Z2547 50),Z3866⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3998,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1004,(R u7 Z1967 7),Z2793⟩,⟨⟨(R u1 Z373 1),Z4104,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),Z2161,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨Z561,(R u32 (R u31 Z1595 31) 32),(R u112 Z2366 112),Z3501⟩,⟨(R u65 Z828 65),Z1796,Z2624,(R Z3911 u29 29)⟩⟩,⟨⟨⟨Z162,Z4021,Z162,Z162⟩,(R u6 Z1060 6),(R u71 Z2003 71),(R Z2829 u23 23)⟩,⟨⟨Z431,Z4134,Z431,Z431⟩,(R (R (R Z1371 u89 89) u95 95) u123 123),Z2209,(R Z3208 u125 125)⟩,⟨Z619,(R u65 Z1681 65),(R u112 Z2413 112),Z3613⟩,⟨Z882,(R Z1846 u108 108),Z2690,Z3935⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4044,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1100 70),Z2064,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z466,(R Z1424 u96 96),Z2304,Z3323⟩,⟨(R u70 Z664 70),Z1720,(R u112 (R Z2486 u108 108) 112),Z3696⟩,⟨Z937,Z1884,Z2733,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3984,(R u65 Z23 65),(R u65 Z23 65)⟩,Z986,(R u70 Z1938 70),(R u50 Z2765 50)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4075 u27 27),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1202,Z2117,Z2910⟩,⟨Z524,Z1514,(R Z2351 u48 48),Z3424⟩,⟨(R u112 Z769 112),Z1772,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3898⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4006,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1034,(R u7 Z1974 7),(R Z2802 u114 114)⟩,⟨⟨(R u1 Z385 1),Z4111,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1306,(R (R Z2167 u108 108) u122 122),Z3178⟩,⟨(R Z576 u108 108),(R u1 Z1644 1),(R u112 Z2371 112),Z3519⟩,⟨(R Z840 u89 89),Z1800,Z2639,Z3917⟩⟩,⟨⟨⟨Z188,Z4027,Z188,Z188⟩,(R u6 Z1071 6),Z2023,Z2838⟩,⟨⟨Z440,Z4138,Z440,Z440⟩,Z1403,(R Z2218 u108 108),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R Z628 u69 69),Z1687,(R Z2434 u127 127),Z3641⟩,⟨(R Z897 u114 114),(R Z1850 u108 108),(R Z2694 u114 114),Z3942⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4051,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1139 71),(R u57 Z2074 57),Z2887⟩,⟨Z474,(R (R (R Z1476 u89 89) u95 95) u125 125),Z2315,Z3353⟩,⟨(R u70 Z673 70),(R Z1742 u114 114),(R u57 (R u50 Z2493 50) 57),Z3749⟩,⟨Z947,Z1892,Z2745,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3988 u29 29),(R u65 Z31 65),(R u65 Z31 65)⟩,Z992,(R u70 Z1946 70),(R u50 Z2770 50)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4081 u29 29),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1225 57),Z2135,(R u57 Z2928 57)⟩,⟨Z538,Z1526,(R u112 Z2357 112),Z3443⟩,⟨Z792,Z1778,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3903⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4010,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1041,(R u71 Z1988 71),Z2807⟩,⟨⟨(R u65 Z405 65),Z4118,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1316 u89 89),Z2181,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z580,(R u1 Z1653 1),Z2382,Z3547⟩,⟨Z856,(R (R (R Z1824 u44 44) u52 52) u164 164),(R Z2645 u123 123),Z3921⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4033 u27 27),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1077 6),(R u112 Z2042 112),(R Z2853 u127 127)⟩,⟨⟨Z448,Z4158,Z448,Z448⟩,Z1410,(R Z2222 u123 123),(R u112 Z3307 112)⟩,⟨(R u6 Z642 6),Z1698,(R u112 Z2471 112),Z3651⟩,⟨(R (R Z924 u23 23) u27 27),Z1863,(R Z2699 u114 114),Z3946⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4057,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1152 71),(R u57 Z2081 57),Z2894⟩,⟨Z501,(R (R (R Z1480 u89 89) u95 95) u125 125),(R Z2325 u125 125),Z3376⟩,⟨(R u70 Z679 70),Z1746,(R u57 Z2502 57),Z3813⟩,⟨Z951,(R Z1904 u69 69),(R Z2751 u125 125),Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3975,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z972 u28 28) u148 148),(R u6 Z1918 6),Z2757⟩,⟨⟨(R u71 Z303 71),(R Z4065 u27 27),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1176,(R u121 Z2100 121),Z2902⟩,⟨Z510,(R u32 Z1496 32),Z2334,Z3385⟩,⟨(R u71 Z723 71),Z1754,(R u121 Z2531 121),Z3824⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3995,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1001,Z1952,Z2783⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4088 u29 29),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1275,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3096⟩,⟨Z554,(R Z1533 u96 96),Z2362,Z3489⟩,⟨(R u1 Z806 1),Z1789,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4017 u27 27),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1053 u69 69),(R u71 Z1999 71),(R u63 Z2817 63)⟩,⟨⟨Z424,Z4127,Z424,Z424⟩,(R Z1321 u122 122),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3205 u122 122) u125 125)⟩,⟨Z612,(R u65 Z1675 65),(R u112 Z2409 112),Z3559⟩,⟨Z872,Z1831,Z2681,Z3930⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4039,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1095 70),(R u112 Z2051 112),Z2859⟩,⟨⟨Z459,Z4165,Z459,Z459⟩,Z1421,(R (R Z2299 u61 61) u173 173),Z3320⟩,⟨(R u6 Z651 6),(R u50 Z1707 50),(R u112 (R Z2483 u108 108) 112),Z3689⟩,⟨Z931,Z1880,(R (R Z2725 u61 61) u181 181),(R Z3951 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3981,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R Z977 u28 28) u52 52) u148 148),(R u6 Z1924 6),Z2761⟩,⟨⟨(R u71 Z311 71),(R Z4071 u27 27),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1190,(R u121 Z2107 121),Z2907⟩,⟨Z519,(R Z1506 u29 29),Z2339,Z3413⟩,⟨Z739,Z1768,(R u50 Z2548 50),Z3868⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4003,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R (R Z1025 u5 5) u23 23) u29 29),(R u7 Z1968 7),Z2794⟩,⟨⟨(R u1 Z376 1),Z4107,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),(R (R Z2164 u108 108) u122 122),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨Z565,(R u32 Z1601 32),(R u112 Z2367 112),Z3505⟩,⟨(R u65 Z830 65),Z1797,Z2627,(R Z3912 u29 29)⟩⟩,⟨⟨⟨Z163,Z4022,Z163,Z163⟩,(R u6 Z1063 6),(R u71 Z2004 71),Z2833⟩,⟨⟨Z433,Z4135,Z433,Z433⟩,(R (R Z1372 u89 89) u123 123),Z2211,(R (R Z3209 u122 122) u125 125)⟩,⟨Z622,(R u65 Z1682 65),(R u112 Z2415 112),Z3632⟩,⟨(R Z894 u114 114),(R Z1847 u108 108),Z2691,Z3936⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4046,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1102 70),(R u57 Z2067 57),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z468,(R Z1426 u96 96),Z2306,Z3328⟩,⟨(R u70 Z667 70),Z1721,(R u112 (R Z2487 u108 108) 112),Z3742⟩,⟨Z939,Z1886,Z2736,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3985 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,Z987,(R u70 Z1940 70),(R u50 Z2766 50)⟩,⟨⟨Z315,(R Z4078 u29 29),Z315,Z315⟩,(R Z1210 u96 96),Z2122,Z2911⟩,⟨Z526,Z1516,(R Z2353 u48 48),Z3425⟩,⟨(R u112 Z772 112),Z1774,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3900⟩⟩,⟨⟨⟨Z88,Z4007,Z88,Z88⟩,Z1035,(R u7 Z1976 7),(R Z2804 u114 114)⟩,⟨⟨(R u65 Z396 65),Z4113,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1307,(R Z2168 u122 122),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z577 u108 108),(R u1 Z1647 1),Z2372,Z3524⟩,⟨Z845,Z1812,(R Z2641 u123 123),Z3918⟩⟩,⟨⟨⟨Z189,Z4028,Z189,Z189⟩,(R u6 Z1073 6),(R Z2033 u48 48),Z2839⟩,⟨⟨Z442,Z4153,Z442,Z442⟩,Z1404,(R (R Z2219 u108 108) u123 123),Z3301⟩,⟨(R Z630 u69 69),Z1693,(R u112 Z2463 112),Z3642⟩,⟨Z898,(R Z1851 u108 108),(R Z2695 u114 114),Z3943⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4052,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1142 71),(R u57 Z2076 57),Z2888⟩,⟨Z478,(R (R (R Z1477 u89 89) u95 95) u125 125),Z2317,Z3372⟩,⟨(R u70 Z674 70),(R Z1743 u114 114),(R u57 (R u50 Z2496 50) 57),Z3756⟩,⟨Z948,Z1895,(R Z2747 u125 125),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3991,(R u65 Z32 65),(R u65 Z32 65)⟩,Z994,(R u70 Z1947 70),(R u50 Z2771 50)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4084 u29 29),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1226 57),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R (R (R Z550 u28 28) u44 44) u140 140),(R Z1528 u96 96),(R u112 Z2358 112),Z3445⟩,⟨(R u1 Z795 1),Z1780,Z2594,Z3904⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4011,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1043,(R u71 Z1991 71),(R u63 Z2808 63)⟩,⟨⟨(R u65 Z409 65),Z4119,(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R Z1317 u89 89) u122 122),Z2185,Z3198⟩,⟨(R (R (R Z601 u5 5) u15 15) u29 29),(R u1 Z1655 1),(R u63 Z2394 63),Z3550⟩,⟨(R u50 Z858 50),(R (R (R Z1825 u44 44) u52 52) u164 164),(R Z2646 u123 123),Z3922⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4034 u29 29),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1086 70),Z2043,(R Z2854 u127 127)⟩,⟨⟨Z450,Z4159,Z450,Z450⟩,Z1411,Z2276,(R (R Z3312 u96 96) u127 127)⟩,⟨(R u6 Z644 6),(R u50 Z1699 50),(R u112 Z2475 112),Z3661⟩,⟨Z925,Z1869,Z2700,Z3947⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4058,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1155 71),(R u57 Z2083 57),Z2895⟩,⟨Z503,Z1481,(R Z2326 u125 125),Z3378⟩,⟨Z682,Z1748,(R u57 Z2503 57),Z3816⟩,⟨Z952,Z1905,(R Z2752 u125 125),Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3976,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z973 u28 28) u52 52) u148 148),(R u6 Z1920 6),(R u50 Z2758 50)⟩,⟨⟨(R u71 Z308 71),(R Z4066 u27 27),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u32 Z1178 32),(R u121 Z2102 121),Z2903⟩,⟨Z512,(R u32 Z1497 32),Z2335,Z3386⟩,⟨(R u71 Z727 71),Z1758,(R u121 Z2532 121),Z3825⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3996,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1002,Z1958,Z2787⟩,⟨⟨Z368,Z4102,Z368,Z368⟩,Z1277,Z2148,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨Z556,(R u32 (R u31 Z1589 31) 32),Z2363,Z3491⟩,⟨(R u65 Z821 65),Z1794,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3909 u27 27)⟩⟩,⟨⟨⟨Z141,(R Z4018 u29 29),Z141,Z141⟩,(R Z1055 u69 69),(R u71 Z2000 71),(R u63 Z2820 63)⟩,⟨⟨Z425,Z4128,Z425,Z425⟩,Z1356,(R (R Z2196 u59 59) u171 171),(R (R Z3206 u122 122) u125 125)⟩,⟨Z616,(R u65 Z1676 65),(R u112 Z2410 112),Z3560⟩,⟨Z873,Z1837,Z2682,Z3931⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4042,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1097 70),(R u112 Z2054 112),Z2862⟩,⟨Z460,(R Z1422 u96 96),(R (R Z2301 u61 61) u173 173),Z3321⟩,⟨(R u6 Z653 6),(R u50 Z1710 50),(R u112 (R Z2484 u108 108) 112),Z3690⟩,⟨Z933,Z1881,(R (R Z2726 u61 61) u181 181),(R Z3952 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3982,(R u65 Z21 65),(R u65 Z21 65)⟩,Z981,(R u6 Z1925 6),Z2762⟩,⟨⟨(R u71 Z312 71),(R Z4072 u27 27),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1193,(R u121 Z2109 121),Z2908⟩,⟨Z521,Z1512,Z2346,Z3415⟩,⟨(R u32 Z751 32),Z1769,(R u50 Z2551 50),Z3896⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4004,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1031,(R u7 Z1971 7),(R Z2800 u114 114)⟩,⟨⟨(R u1 Z379 1),Z4108,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),(R Z2165 u108 108),(R (R Z3103 u108 108) u123 123)⟩,⟨Z567,(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),(R u112 Z2368 112),Z3506⟩,⟨(R u65 Z834 65),Z1798,Z2630,Z3915⟩⟩,⟨⟨⟨Z164,Z4023,Z164,Z164⟩,(R u6 Z1065 6),Z2005,Z2835⟩,⟨⟨Z434,Z4136,Z434,Z434⟩,(R (R Z1373 u95 95) u123 123),Z2214,(R Z3210 u122 122)⟩,⟨Z625,(R u65 Z1684 65),Z2419,Z3633⟩,⟨(R Z895 u114 114),Z1848,Z2692,Z3940⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4048 u27 27),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1103 70),(R u57 Z2070 57),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z469,(R Z1427 u96 96),Z2309,Z3351⟩,⟨(R u70 Z668 70),Z1724,Z2488,Z3743⟩,⟨Z942,Z1889,Z2738,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3986 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,Z990,(R u70 Z1941 70),Z2767⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4079 u29 29),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1213 u96 96),Z2124,(R u57 Z2926 57)⟩,⟨Z527,Z1517,(R Z2355 u48 48),Z3427⟩,⟨(R u112 Z778 112),Z1775,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4008,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1037,(R u7 Z1977 7),(R Z2805 u114 114)⟩,⟨⟨(R u65 Z399 65),Z4114,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1309,(R (R Z2169 u108 108) u122 122),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z578 u108 108),(R u1 Z1649 1),Z2374,Z3525⟩,⟨(R u50 Z849 50),(R (R (R Z1820 u44 44) u52 52) u164 164),(R Z2642 u123 123),Z3919⟩⟩,⟨⟨⟨Z190,Z4030,Z190,Z190⟩,(R u6 Z1074 6),(R Z2035 u48 48),Z2844⟩,⟨⟨Z443,Z4154,Z443,Z443⟩,Z1405,(R (R Z2220 u108 108) u123 123),(R u112 Z3302 112)⟩,⟨Z633,Z1695,(R u112 Z2464 112),Z3644⟩,⟨Z902,Z1852,(R Z2696 u114 114),Z3944⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4053,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1146 71),(R u57 Z2078 57),Z2890⟩,⟨(R (R Z495 u15 15) u27 27),(R (R Z1478 u95 95) u125 125),Z2320,Z3373⟩,⟨(R u70 Z676 70),(R Z1744 u114 114),(R u57 (R u50 Z2497 50) 57),Z3757⟩,⟨Z949,(R Z1900 u69 69),(R Z2748 u125 125),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3992,(R u65 Z33 65),(R u65 Z33 65)⟩,Z995,(R u70 Z1949 70),Z2777⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4085 u29 29),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1237 u27 27) u29 29),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2942 121)⟩,⟨(R (R (R Z551 u28 28) u44 44) u140 140),(R Z1529 u96 96),(R u112 Z2359 112),Z3446⟩,⟨(R u1 Z798 1),Z1783,Z2613,Z3905⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4012,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1045,(R u71 Z1993 71),(R u63 Z2811 63)⟩,⟨⟨(R u65 Z412 65),Z4121,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R Z1318 u89 89) u122 122),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3199⟩,⟨Z607,(R Z1661 u161 161),(R u63 Z2396 63),Z3553⟩,⟨(R u50 Z860 50),Z1826,Z2678,Z3927⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4036,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1089 70),(R u112 Z2045 112),(R Z2856 u127 127)⟩,⟨⟨Z451,Z4160,Z451,Z451⟩,Z1415,Z2278,Z3317⟩,⟨(R u6 Z647 6),(R u50 Z1701 50),(R u112 Z2477 112),Z3663⟩,⟨Z926,(R Z1874 u5 5),Z2703,Z3948⟩⟩,⟨⟨⟨(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23),Z4059,(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23),(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23)⟩,(R Z1158 u95 95),(R u121 Z2093 121),Z2896⟩,⟨Z504,(R u32 Z1492 32),(R Z2327 u125 125),Z3380⟩,⟨(R u71 Z714 71),Z1749,(R u121 Z2525 121),Z3817⟩,⟨Z954,(R u6 Z1912 6),Z2753,Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3979,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R (R Z975 u28 28) u52 52) u148 148),(R u6 Z1921 6),(R u50 Z2759 50)⟩,⟨⟨(R u71 Z309 71),(R Z4067 u27 27),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u32 Z1181 32),(R u121 Z2104 121),Z2904⟩,⟨Z513,Z1499,Z2336,Z3388⟩,⟨(R u71 Z730 71),Z1760,(R Z2537 u114 114),Z3854⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3997,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1003,(R u7 Z1965 7),Z2788⟩,⟨⟨(R u1 Z370 1),Z4103,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1286,Z2152,(R (R Z3100 u122 122) u123 123)⟩,⟨Z559,(R u32 (R u31 Z1590 31) 32),Z2365,Z3500⟩,⟨(R u65 Z824 65),Z1795,Z2623,(R Z3910 u27 27)⟩⟩,⟨⟨⟨Z161,Z4020,Z161,Z161⟩,Z1057,(R u71 Z2002 71),(R u63 Z2823 63)⟩,⟨⟨Z428,Z4130,Z428,Z428⟩,(R (R (R Z1370 u89 89) u95 95) u123 123),Z2207,(R (R Z3207 u122 122) u125 125)⟩,⟨Z618,(R u65 Z1679 65),(R u112 Z2412 112),Z3603⟩,⟨Z876,Z1841,Z2683,Z3932⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4043,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1099 70),Z2060,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z463,(R Z1423 u96 96),(R (R Z2302 u61 61) u173 173),Z3322⟩,⟨(R u70 Z661 70),Z1715,(R u112 Z2485 112),Z3691⟩,⟨Z935,Z1883,Z2729,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3983,(R u65 Z22 65),(R u65 Z22 65)⟩,Z982,(R u70 Z1935 70),(R u50 Z2764 50)⟩,⟨⟨(R u71 Z313 71),(R Z4073 u27 27),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1196,Z2112,Z2909⟩,⟨Z522,Z1513,Z2348,Z3417⟩,⟨(R (R Z761 u15 15) u48 48),Z1771,(R u50 Z2560 50),Z3897⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4005,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1032,(R u7 Z1973 7),(R Z2801 u114 114)⟩,⟨⟨(R u1 Z382 1),Z4109,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),(R (R Z2166 u108 108) u122 122),Z3158⟩,⟨(R Z575 u108 108),Z1640,(R u112 Z2369 112),Z3517⟩,⟨(R u65 Z837 65),Z1799,Z2632,Z3916⟩⟩,⟨⟨⟨Z187,Z4026,Z187,Z187⟩,(R u6 Z1069 6),Z2011,Z2836⟩,⟨⟨Z437,Z4137,Z437,Z437⟩,(R (R (R Z1374 u89 89) u95 95) u123 123),(R (R Z2217 u108 108) u123 123),(R u63 (R u31 Z3231 31) 63)⟩,⟨(R Z627 u69 69),(R u65 Z1685 65),Z2421,Z3635⟩,⟨(R Z896 u114 114),(R Z1849 u108 108),Z2693,Z3941⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4049 u29 29),(R u70 Z275 70),(R u70 Z275 70)⟩,Z1105,(R u57 Z2072 57),Z2886⟩,⟨Z472,Z1462,Z2313,Z3352⟩,⟨(R u70 Z670 70),Z1730,(R u57 (R u50 Z2490 50) 57),Z3746⟩,⟨Z945,Z1890,Z2742,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3987 u29 29),(R u65 Z27 65),(R u65 Z27 65)⟩,Z991,(R u70 Z1944 70),Z2768⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4080 u29 29),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1215 u96 96),Z2126,(R u57 Z2927 57)⟩,⟨Z529,Z1525,(R u112 Z2356 112),Z3441⟩,⟨(R Z786 u96 96),Z1777,(R (R (R u50 Z2566 50) u58 58) u178 178),Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4009,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1039,(R u7 Z1978 7),Z2806⟩,⟨⟨(R u65 Z403 65),Z4117,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1312,Z2170,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z579 u108 108),(R u1 Z1650 1),Z2380,Z3545⟩,⟨(R u50 Z854 50),(R (R (R Z1823 u44 44) u52 52) u164 164),(R Z2644 u123 123),Z3920⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4032,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1076 6),(R u112 Z2039 112),Z2845⟩,⟨⟨Z446,Z4156,Z446,Z446⟩,Z1409,(R (R Z2221 u108 108) u123 123),(R u112 Z3304 112)⟩,⟨(R u6 Z638 6),(R u50 Z1696 50),(R u112 Z2469 112),Z3645⟩,⟨(R (R Z919 u23 23) u27 27),Z1860,(R Z2697 u114 114),Z3945⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4054,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1148 71),(R u57 Z2080 57),Z2891⟩,⟨(R (R Z500 u15 15) u27 27),(R (R Z1479 u89 89) u125 125),(R Z2323 u125 125),Z3375⟩,⟨(R u70 Z677 70),(R Z1745 u114 114),(R u57 Z2499 57),Z3810⟩,⟨Z950,(R Z1901 u69 69),(R Z2750 u125 125),Z3967⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3993,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z998,(R u70 Z1950 70),Z2781⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4086 u29 29),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1269,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨(R (R (R Z552 u28 28) u44 44) u140 140),(R Z1530 u96 96),Z2360,Z3469⟩,⟨(R u1 Z800 1),Z1784,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4015,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1048,(R u71 Z1994 71),Z2812⟩,⟨⟨(R Z417 u89 89),Z4123,(R Z417 u89 89),(R Z417 u89 89)⟩,(R (R Z1319 u89 89) u122 122),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3200⟩,⟨Z609,(R u65 Z1670 65),(R u63 Z2399 63),Z3555⟩,⟨(R u50 Z863 50),Z1828,Z2679,Z3928⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4037,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1091 70),(R u112 Z2048 112),(R Z2857 u127 127)⟩,⟨⟨Z454,Z4162,Z454,Z454⟩,Z1416,Z2281,Z3318⟩,⟨(R u6 Z648 6),Z1704,(R u112 Z2481 112),Z3665⟩,⟨Z928,(R Z1875 u5 5),(R (R Z2721 u61 61) u181 181),(R Z3949 u27 27)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4061,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1163,(R u121 Z2096 121),Z2897⟩,⟨Z506,(R u32 Z1493 32),(R Z2328 u125 125),Z3382⟩,⟨(R u71 Z717 71),Z1751,(R u121 Z2528 121),Z3818⟩,⟨Z957,(R u6 Z1914 6),(R u50 Z2754 50),Z3971⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
