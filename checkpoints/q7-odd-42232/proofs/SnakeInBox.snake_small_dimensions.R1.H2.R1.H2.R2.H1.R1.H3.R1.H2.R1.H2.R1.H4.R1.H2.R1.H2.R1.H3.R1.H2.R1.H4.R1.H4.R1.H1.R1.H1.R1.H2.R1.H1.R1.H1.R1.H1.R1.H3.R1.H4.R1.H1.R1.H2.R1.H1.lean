import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2190742 : Store4 := (node (node (node (node (node (lf 548883) (lf 12282388643) (lf 8389369947) (lf 3211535)) (node (lf 10404368998033204142098) (lf 855787295844221098) (lf 15504007331) (lf 3490139)) (node (lf 2885984291) (lf 5033746499) (lf 1135039063399415980) (lf 131951596797976)) (node (lf 129205167055019) (lf 7449747535) (lf 16980582645) (lf 138554572243056))) (node (node (lf 1433759) (lf 11437260579666835947558) (lf 1135030266232520908) (lf 3457321)) (node (lf 2214830101) (lf 139100906021037) (lf 128108608413863) (lf 3424615)) (node (lf 11275640994) (lf 6912794691) (lf 69826438291535) (lf 1490998)) (node (lf 12684992677) (lf 8781650092566125297862) (lf 2072701) (lf 12684992677))) (node (node (lf 172051) (lf 8120639529) (lf 69825364451407) (lf 3178809)) (node (lf 2214846487) (lf 12819325103) (lf 1630362445917274154) (lf 3506547)) (node (lf 127005875314855) (lf 129206375243971) (lf 140203773485231) (lf 138550948364346)) (node (lf 16040468655) (lf 22817767444) (lf 210015244632158) (lf 16040468655))) (node (node (lf 100615985504407) (lf 34638710399003) (lf 53332690051153) (lf 3342667)) (node (lf 12819095703) (lf 12819341497) (lf 7315742797) (lf 3506557)) (node (lf 6789194545579406164104) (lf 7315628109) (lf 132507057856689) (lf 126458870415456)) (node (lf 11879686313) (lf 122610379350171) (lf 3227907) (lf 11879686313)))) (node (node (node (lf 1597603) (lf 4094058533) (lf 6510321693) (lf 3326223)) (node (lf 120407060603027) (lf 855786745484361882) (lf 7315431461) (lf 3408225)) (node (lf 12013854883) (lf 13624729795) (lf 1957999) (lf 100066832859176)) (node (lf 1417261) (lf 7449731143) (lf 25233924152) (lf 139654889193596))) (node (node (lf 1543675923) (lf 855785096552530070) (lf 1135030266232406172) (lf 3211569)) (node (lf 10805813403) (lf 1135011022429847708) (lf 1071983720075411622) (lf 3457387)) (node (lf 30239321546787) (lf 13826056386) (lf 140203907735787) (lf 128655075131446)) (node (lf 1433647) (lf 1513262256791076940) (lf 1711436585126035516) (lf 1433647))) (node (node (lf 237589) (lf 12416639145) (lf 123710025195727) (lf 3522875)) (node (lf 4228112411) (lf 12819292319) (lf 130307900334251) (lf 3408249)) (node (lf 127005875364007) (lf 129207314800843) (lf 9372026984762366017710) (lf 1884262)) (node (lf 12819226791) (lf 22952001606) (lf 1720444884026638398) (lf 12819226791))) (node (node (lf 100066162565266) (lf 34638576115739) (lf 123710025179297) (lf 3391829)) (node (lf 1318945) (lf 12819243169) (lf 7584194637) (lf 3408255)) (node (lf 1400875) (lf 15906480331) (lf 8892402629997261095088) (lf 138553498501216)) (node (lf 1080961229026328744) (lf 122610245066907) (lf 3449251) (lf 1080961229026328744)))) (node (node (node (lf 1376393) (lf 1387139474911428628) (lf 105181121531399715726917660) (lf 3277079)) (node (lf 120409073901723) (lf 8389107771) (lf 195720318058532) (lf 3375461)) (node (lf 2751766563) (lf 5167947843) (lf 69826572574823) (lf 123156577386536)) (node (lf 4094009381) (lf 14966989007) (lf 136905641238745) (lf 4094009381))) (node (node (lf 10134659219) (lf 1515577) (lf 69825498701915) (lf 3473717)) (node (lf 10805813397) (lf 69823216705591) (lf 136905372803241) (lf 3408241)) (node (lf 56628540153895) (lf 58829979623499) (lf 132507192058063) (lf 139650191573046)) (node (lf 4228243499) (lf 132506252353741) (lf 139104127525053) (lf 4228243499))) (node (node (lf 1237015) (lf 136901614297257) (lf 140202833862815) (lf 3277119)) (node (lf 6375858207) (lf 105015911309487) (lf 1071986469458690218) (lf 3506553)) (node (lf 26940786663461) (lf 5436448843) (lf 1974385) (lf 2064508)) (node (lf 1450033) (lf 15034163352) (lf 17114579134) (lf 1450033))) (node (node (lf 119307817394313) (lf 105016045559963) (lf 123709622460577) (lf 3359063)) (node (lf 10805829785) (lf 855787295642878112) (lf 139104396091627) (lf 92369177608216)) (node (lf 10994520702001000833058) (lf 14832738501) (lf 3031090) (lf 136354877866086)) (node (lf 417827) (lf 999920078253867162) (lf 3383707) (lf 417827)))) (node (node (node (lf 1679517) (lf 34638441930775) (lf 139103053766861) (lf 3244315)) (node (lf 1286173) (lf 11658900734477227884572) (lf 196819494158374) (lf 3506533)) (node (lf 3020234789) (lf 1614018) (lf 69826572574767) (lf 136350717116456)) (node (lf 15906218155) (lf 16040714443) (lf 136905574121656) (lf 15906218155))) (node (node (lf 14161240211) (lf 31339772715033) (lf 6510338079) (lf 3408183)) (node (lf 14832345237) (lf 69823216672799) (lf 136355549880488) (lf 3359091)) (node (lf 100616656707747) (lf 12175328513094859710530) (lf 140203773485287) (lf 126456320278586)) (node (lf 7449600047) (lf 14698569923) (lf 139104060407996) (lf 7449600047))) (node (node (lf 3691175955) (lf 16711622809) (lf 1008928926708908190) (lf 3227975)) (node (lf 14966595743) (lf 140200551866527) (lf 1941613) (lf 3391869)) (node (lf 128104984289447) (lf 6241787981) (lf 132507192107185) (lf 131956025983066)) (node (lf 132503030849709) (lf 1558297154291458122) (lf 3162371) (lf 132503030849709))) (node (node (lf 1269787) (lf 105015911276715) (lf 1013431976446263456) (lf 3490135)) (node (lf 15100813469) (lf 104465954111648) (lf 139104127639725) (lf 119856968712216)) (node (lf 129204227498147) (lf 1695823) (lf 1859795) (lf 136355146301546)) (node (lf 3691405331) (lf 1810525) (lf 3244301) (lf 3691405331))))) (node (node (node (node (lf 141841429446674) (lf 12282388627) (lf 6241869853) (lf 3244303)) (node (lf 102815008792731) (lf 855787295844221082) (lf 15772442819) (lf 3342685)) (node (lf 11208532131) (lf 13356277955) (lf 1080994218401956012) (lf 136349643374616)) (node (lf 129205167022243) (lf 5302214727) (lf 16913465589) (lf 139654083887216))) (node (node (lf 1695903) (lf 11437260579666835947542) (lf 1008927827197264028) (lf 3522857)) (node (lf 4093911069) (lf 139100906021021) (lf 1071984270166999238) (lf 3457383)) (node (lf 11544076450) (lf 6912860231) (lf 69826438291503) (lf 119858981978166)) (node (lf 15906218149) (lf 1712209) (lf 208915598770268) (lf 15906218149))) (node (node (lf 1946361877) (lf 8120639513) (lf 69825364451359) (lf 3359035)) (node (lf 4228128799) (lf 12819325087) (lf 1630363545428901930) (lf 3539315)) (node (lf 100617059360931) (lf 129207314784459) (lf 140203773452495) (lf 139650460008506)) (node (lf 11745452199) (lf 22817570836) (lf 210015244632126) (lf 11745452199))) (node (node (lf 86871620378770) (lf 33539064487979) (lf 1585320401457348688) (lf 3178833)) (node (lf 14966579351) (lf 12819341489) (lf 7315742765) (lf 3539325)) (node (lf 8560118005452542083208) (lf 14027432139) (lf 132506789224625) (lf 128657893703776)) (node (lf 132503030833321) (lf 121510733439179) (lf 3326211) (lf 132503030833321)))) (node (node (node (lf 13020446866) (lf 3422855189) (lf 68725987057693) (lf 3162391)) (node (lf 120409073885339) (lf 1548349) (lf 23891640388) (lf 3440993)) (node (lf 12013887651) (lf 14161633475) (lf 62129856929895) (lf 102265856147496)) (node (lf 3288703013) (lf 7449862223) (lf 25233924152) (lf 3288703013))) (node (node (lf 1812111379) (lf 828762948696850582) (lf 1826911) (lf 3375413)) (node (lf 10537361557) (lf 1564735) (lf 136905372803303) (lf 3285391)) (node (lf 56627600613411) (lf 15436669122) (lf 132507192090831) (lf 131953610063926)) (node (lf 3288719399) (lf 1513271052884099148) (lf 1711436585126035516) (lf 3288719399))) (node (node (lf 86321931657363) (lf 12416639129) (lf 140202833862875) (lf 3178813)) (node (lf 6375596059) (lf 17114325175) (lf 130307900137643) (lf 3424633)) (node (lf 819750800968704162) (lf 129207314768067) (lf 8855513644349823500462) (lf 1917034)) (node (lf 16040452263) (lf 22952001558) (lf 140203773386943) (lf 16040452263))) (node (node (lf 1253401) (lf 11584834534455804051498) (lf 123710025113761) (lf 3424597)) (node (lf 53328528793625) (lf 12685090993) (lf 7584194605) (lf 3441023)) (node (lf 58827831877675) (lf 14027432133) (lf 1085498367919390896) (lf 139653010145376)) (node (lf 1466419) (lf 122610245001371) (lf 3482023) (lf 1466419)))) (node (node (node (lf 630829) (lf 1387141673934684180) (lf 123709890977997) (lf 3326231)) (node (lf 120409073868947) (lf 68723570860077) (lf 1892455) (lf 3391845)) (node (lf 3020202019) (lf 565315) (lf 62129856897103) (lf 126455112319016)) (node (lf 7315365933) (lf 16040730831) (lf 136905641238713) (lf 7315365933))) (node (node (lf 10403094675) (lf 3825655849) (lf 53332690034719) (lf 3506485)) (node (lf 12684894365) (lf 69823216705583) (lf 136355549880550) (lf 3441009)) (node (lf 56628003266595) (lf 58829979639883) (lf 132507192058031) (lf 1523770)) (node (lf 7449468971) (lf 123159329751244) (lf 139104597410012) (lf 7449468971))) (node (node (lf 1677910035) (lf 136901614297241) (lf 140202699612367) (lf 3350935)) (node (lf 10805829787) (lf 105015911309471) (lf 1071986469458493610) (lf 3187075)) (node (lf 10920724719606218145828) (lf 5167996997) (lf 1657386792662171728) (lf 2080894)) (node (lf 1369121227842879528) (lf 16644776088) (lf 140203706269886) (lf 1369121227842879528))) (node (node (lf 6789122479188201341064) (lf 103916399648939) (lf 1013431976714764496) (lf 3408215)) (node (lf 15100813471) (lf 104466222612656) (lf 132507057873101) (lf 100065759117336)) (node (lf 102816082665643) (lf 15906480325) (lf 2007267) (lf 138553901154406)) (node (lf 417811) (lf 999920078253801626) (lf 3178761) (lf 417811)))) (node (node (node (lf 1679533) (lf 31339772698647) (lf 139103053766813) (lf 3178785)) (node (lf 2214830107) (lf 12685107373) (lf 128108608643239) (lf 3539301)) (node (lf 335909) (lf 13691822274) (lf 69826438324327) (lf 138549740404776)) (node (lf 11879686309) (lf 14966972615) (lf 136905573990584) (lf 11879686309))) (node (node (lf 7748434236364146507923) (lf 66524279136297) (lf 69825498701903) (lf 3424567)) (node (lf 14832607389) (lf 11732412989545260630046) (lf 1925227) (lf 3391859)) (node (lf 127004935774371) (lf 120410416455883) (lf 131407411994831) (lf 128655343566906)) (node (lf 11879702699) (lf 14698569875) (lf 1139544861982818492) (lf 11879702699))) (node (node (lf 3691241495) (lf 136901614182553) (lf 1144037465621479582) (lf 3342663)) (node (lf 10671579287) (lf 140200551833775) (lf 7584194667) (lf 3416479)) (node (lf 128105521160357) (lf 7315529805) (lf 132507192074449) (lf 136354072559706)) (node (lf 11879702697) (lf 1558297154291458074) (lf 3187075) (lf 11879702697))) (node (node (lf 50031738724379) (lf 105015911276699) (lf 1013430876934635680) (lf 3359067)) (node (lf 15100813465) (lf 103366442483872) (lf 139104396091597) (lf 123155503644696)) (node (lf 129205167038635) (lf 5436465227) (lf 1859763) (lf 138554169589866)) (node (lf 3959840803) (lf 6510321755) (lf 3260685) (lf 3959840803))))) (node (node (node (node (lf 1335443) (lf 12550824099) (lf 6510321741) (lf 3260687)) (node (lf 120407194837147) (lf 855787295844155546) (lf 15772442787) (lf 3318163)) (node (lf 11476967587) (lf 13624713411) (lf 1135037413930401964) (lf 138548666662936)) (node (lf 837765199746654370) (lf 7449731147) (lf 2039929) (lf 138555109113976))) (node (node (lf 1695919) (lf 11437233557518980268054) (lf 1135030266232520860) (lf 3195179)) (node (lf 4093878293) (lf 16980091053) (lf 1071984270166999206) (lf 3359083)) (node (lf 11544101029) (lf 1468229558850871362) (lf 110620845065368920025317422) (lf 123157516910646)) (node (lf 15906349229) (lf 62128917192783) (lf 208915598770236) (lf 15906349229))) (node (node (lf 1946361877) (lf 66524279021593) (lf 8523604047) (lf 3391803)) (node (lf 6375612447) (lf 17114325179) (lf 131407546245323) (lf 3252619)) (node (lf 127005338427555) (lf 120410416439491) (lf 140203773452463) (lf 1785946)) (node (lf 12819226795) (lf 186923151294484) (lf 210015244501054) (lf 12819226795))) (node (node (lf 100065759912082) (lf 33539064487963) (lf 1585320401457348640) (lf 3342673)) (node (lf 14966841503) (lf 12819341473) (lf 68726792478765) (lf 3359103)) (node (lf 8560118009301034123400) (lf 13758980293) (lf 1085498367919587536) (lf 131956428636256)) (node (lf 16174686381) (lf 121510733439131) (lf 3350935) (lf 16174686381)))) (node (node (node (lf 17716936713) (lf 1387141674337452068) (lf 8389369933) (lf 3211543)) (node (lf 102815008776339) (lf 4094124077) (lf 23891640356) (lf 3490145)) (node (lf 8338730055520019054755) (lf 8338874188302428700867) (lf 69826572574827) (lf 1376296)) (node (lf 4094042157) (lf 14027448523) (lf 25233924152) (lf 4094042157))) (node (node (lf 1812127763) (lf 855785096552431766) (lf 6510338139) (lf 3391797)) (node (lf 12684861595) (lf 34638576148527) (lf 132506789404841) (lf 3309935)) (node (lf 30239724216359) (lf 15436726471) (lf 132507192090799) (lf 136351656640566)) (node (lf 4228259887) (lf 123709085573325) (lf 139104664527069) (lf 4228259887))) (node (node (lf 10470203538) (lf 16711622839) (lf 123710025195679) (lf 3277117)) (node (lf 4228112407) (lf 17114325167) (lf 131407411765419) (lf 3449251)) (node (lf 1035923583082487970) (lf 1053955576194228418) (lf 9372026984762365821102) (lf 1966192)) (node (lf 16040583343) (lf 22951804950) (lf 17114710238) (lf 16040583343))) (node (node (lf 18143619768341) (lf 11584834534455804051482) (lf 123709890961617) (lf 3473749)) (node (lf 53328528777241) (lf 12685090977) (lf 8389501005) (lf 3473791)) (node (lf 58827831894059) (lf 14832771277) (lf 1085498367650955440) (lf 128658296356966)) (node (lf 450611) (lf 120410684874907) (lf 3514795) (lf 450611)))) (node (node (node (lf 147339658756124) (lf 1387141674337337364) (lf 139103322218715) (lf 3162395)) (node (lf 837756402579759250) (lf 8389107757) (lf 196819964190790) (lf 3424613)) (node (lf 303139) (lf 630853) (lf 62129856897071) (lf 128654135607336)) (node (lf 11879686315) (lf 13893198023) (lf 136904835801273) (lf 11879686315))) (node (node (lf 10403111059) (lf 3825655833) (lf 6510338127) (lf 3522869)) (node (lf 14832378013) (lf 69823216705567) (lf 131957033582760) (lf 3457393)) (node (lf 56628540137507) (lf 58829979607107) (lf 140203907735759) (lf 119859250413626)) (node (lf 4228243495) (lf 131955422773452) (lf 139104597409980) (lf 4228243495))) (node (node (lf 30238650343447) (lf 12416524441) (lf 140202699612319) (lf 3547567)) (node (lf 10805829783) (lf 140200551866551) (lf 1062978719843958954) (lf 3219847)) (node (lf 10920724719606218129416) (lf 7315497035) (lf 1657386792662171696) (lf 123159932829786)) (node (lf 1369155862660497452) (lf 1794139) (lf 140203706269886) (lf 1369155862660497452))) (node (node (lf 7969822190145161576584) (lf 103916399648923) (lf 1013431976714764448) (lf 3424599)) (node (lf 10805813401) (lf 104466222612640) (lf 132507057873069) (lf 102264782405656)) (node (lf 129204361732267) (lf 15906611405) (lf 2007251) (lf 139653412798566)) (node (lf 3959873587) (lf 990912328639266970) (lf 3178765) (lf 3959873587)))) (node (node (node (lf 13691617436) (lf 34638307680295) (lf 139103322218701) (lf 3277089)) (node (lf 1946378261) (lf 12685107357) (lf 131407277777095) (lf 3359079)) (node (lf 368677) (lf 1671365) (lf 69826438324303) (lf 139649252048936)) (node (lf 12685025453) (lf 16040714439) (lf 1121530463204868280) (lf 12685025453))) (node (node (lf 1220629) (lf 66524279136281) (lf 69825498701855) (lf 3506487)) (node (lf 8117414157133615939732) (lf 11732696719070832476190) (lf 1630363545496281162) (lf 3424627)) (node (lf 100617059377319) (lf 129206509478091) (lf 131407411994799) (lf 131953878499386)) (node (lf 11879702695) (lf 6241689621) (lf 2089087) (lf 11879702695))) (node (node (lf 10256632915856673923090) (lf 1531963) (lf 1144037465621381278) (lf 3162443)) (node (lf 12819095707) (lf 140200551833759) (lf 68727060930667) (lf 3441021)) (node (lf 128105521225897) (lf 6241755205) (lf 132507192074417) (lf 138553095848026)) (node (lf 132503030849705) (lf 1558296054712582170) (lf 3195139) (lf 132503030849705))) (node (node (lf 50031738707987) (lf 105015911211163) (lf 15772475619) (lf 3391835)) (node (lf 1008894837821505688) (lf 4765294659) (lf 139104396091565) (lf 126454038577176)) (node (lf 102816082649251) (lf 5436465223) (lf 1728691) (lf 139653681234026)) (node (lf 3959840787) (lf 68725987057755) (lf 3326221) (lf 3959840787))))) (node (node (node (node (lf 1597587) (lf 12550824083) (lf 8389402717) (lf 3293455)) (node (lf 102814874558611) (lf 846779546229620890) (lf 1053968771877191842) (lf 3375457)) (node (lf 11476983971) (lf 15235326147) (lf 1135039063399170220) (lf 139648178307096)) (node (lf 1053937981860438178) (lf 6375989319) (lf 3080313) (lf 139654620758136))) (node (node (lf 13825851550) (lf 855785096552530086) (lf 1135028616763637916) (lf 3178801)) (node (lf 6241624093) (lf 16980091037) (lf 1044962122311188646) (lf 3391851)) (node (lf 1368103) (lf 127007486173379) (lf 132507192090855) (lf 126456051843126)) (node (lf 8707709976289488486564) (lf 62128917192781) (lf 208915598639164) (lf 8707709976289488486564))) (node (node (lf 204821) (lf 11511308765289750265880) (lf 8523603999) (lf 3440955)) (node (lf 2080595991) (lf 12819292335) (lf 131407546245291) (lf 3375481)) (node (lf 127005875298467) (lf 129206509461699) (lf 9372026984762366017742) (lf 1835104)) (node (lf 16040452267) (lf 186923151294484) (lf 1720444884026638398) (lf 16040452267))) (node (node (lf 100066162573463) (lf 34638576115755) (lf 123710025212121) (lf 3375445)) (node (lf 8191210140627843104918) (lf 12819308721) (lf 8389533805) (lf 3383707)) (node (lf 8560118009301034107016) (lf 14832738507) (lf 1085498367919587504) (lf 136354475212896)) (node (lf 16174686377) (lf 121510733373595) (lf 3416479) (lf 16174686377)))) (node (node (node (lf 1245321) (lf 1387141674337452052) (lf 8389369885) (lf 3227927)) (node (lf 120407194820755) (lf 4094124061) (lf 23891312676) (lf 3514795)) (node (lf 1351717) (lf 1613893) (lf 62129856929839) (lf 119858042454056)) (node (lf 7315267629) (lf 14027448519) (lf 25233924152) (lf 7315267629))) (node (node (lf 3422773267) (lf 855784546461073558) (lf 53332690034767) (lf 3424565)) (node (lf 14832345243) (lf 34638576148511) (lf 136904835915945) (lf 3375473)) (node (lf 56628003282983) (lf 1663051) (lf 140203907735783) (lf 138550679928886)) (node (lf 7449485359) (lf 132506252353743) (lf 139104664527037) (lf 7449485359))) (node (node (lf 10470228117) (lf 101717107875993) (lf 140202833862863) (lf 3162431)) (node (lf 6375596055) (lf 17114325151) (lf 1071986469458690250) (lf 3473785)) (node (lf 1384489) (lf 1679437) (lf 9372022478413690945710) (lf 2031736)) (node (lf 8781505959783715651750) (lf 136904298930329) (lf 17114710206) (lf 8781505959783715651750))) (node (node (lf 119307817394327) (lf 105016045559979) (lf 123709890896033) (lf 3490133)) (node (lf 1297054836638056472) (lf 12416589985) (lf 8389500973) (lf 3506559)) (node (lf 58827831861283) (lf 15906513101) (lf 1085497268139327664) (lf 131956831289446)) (node (lf 483379) (lf 999920078253867210) (lf 3547567) (lf 483379)))) (node (node (node (lf 1417373) (lf 1499191) (lf 123709890977949) (lf 3195163)) (node (lf 981871590655615122) (lf 8389107741) (lf 196819964190758) (lf 3457381)) (node (lf 3020234789) (lf 13691822274) (lf 69826572574799) (lf 131952670539816)) (node (lf 12684992683) (lf 14966972619) (lf 136905574121688) (lf 12684992683))) (node (node (lf 12013756563) (lf 8120639543) (lf 8523620447) (lf 3359031)) (node (lf 12684861589) (lf 69823216672815) (lf 136355080093864) (lf 3482023)) (node (lf 56628540203047) (lf 12175256455500821782594) (lf 140203907735727) (lf 123157785346106)) (node (lf 7449468967) (lf 131956429430990) (lf 139104597278908) (lf 7449468967))) (node (node (lf 3691192343) (lf 16711622825) (lf 1144037465621479630) (lf 3211591)) (node (lf 12819112095) (lf 140200551866543) (lf 1071985919098699946) (lf 3375485)) (node (lf 97318121824421) (lf 5436448837) (lf 132507192107241) (lf 128657491050586)) (node (lf 11879702701) (lf 52233044189259) (lf 140203706269886) (lf 11879702701))) (node (node (lf 7969822190145161560200) (lf 103916399583387) (lf 1013431976714698912) (lf 3473751)) (node (lf 123705863938201) (lf 104466222547104) (lf 139104127639757) (lf 1245208)) (node (lf 102815948431523) (lf 8707854109071898132676) (lf 2007219) (lf 131957099724906)) (node (lf 3691405347) (lf 999919527894007962) (lf 3195149) (lf 3691405347)))) (node (node (node (lf 148439304618014) (lf 34638307680279) (lf 139103322218653) (lf 3408169)) (node (lf 6241361947) (lf 16980091067) (lf 131407277777063) (lf 3408231)) (node (lf 95119098552483) (lf 1630279) (lf 69826438324271) (lf 102266795671606)) (node (lf 15906250925) (lf 16040845519) (lf 136904768684216) (lf 15906250925))) (node (node (lf 1677893651) (lf 3825541145) (lf 8523604059) (lf 3522871)) (node (lf 1302559) (lf 12819325111) (lf 1630363545496281130) (lf 3473779)) (node (lf 127005338443943) (lf 120410282221763) (lf 140203773485263) (lf 136351925076026)) (node (lf 12819243183) (lf 22817767492) (lf 69826438225983) (lf 12819243183))) (node (node (lf 100615582834835) (lf 34638710399019) (lf 1843297) (lf 3195211)) (node (lf 14966579355) (lf 9371806279240076607646) (lf 8389501035) (lf 3473789)) (node (lf 128104984289417) (lf 7315497029) (lf 132507057856721) (lf 139652607492186)) (node (lf 16174686383) (lf 1558297154224209946) (lf 3219847) (lf 16174686383))) (node (node (lf 10404224882845128286226) (lf 102816351084699) (lf 15504007363) (lf 3440987)) (node (lf 1335331) (lf 5033730115) (lf 1135039063399416012) (lf 128653061865496)) (node (lf 129204361715875) (lf 6376005711) (lf 134155586912434) (lf 136355548954736)) (node (lf 12550856883) (lf 6241869901) (lf 3162383) (lf 12550856883))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e2e1838305099d 0x162435c86e70d8d 0x17a436e478d8ae2 0x7a3c8c5a30f1f) (w 0x1b5430047938c02 0x1e56001801f0bba 0xc3209ac135026e 0xac42e14797868a)) (q (w 0x13e427b801c8f33 0x17c436385868f37 0x18de37386368f3b 0x542ec86d30be9) (w 0x13523d0c0030f3f 0xa3d1c4830696 0x142c24b45d98bb2 0x17de2ef85f68f4b))) (q (q (w 0x180630087a7802a 0x135c0d283690039 0xa8c3cd47a989a2 0x1eb620c801c8f57) (w 0x1e7e001811d0f3d 0xa3d7c5f10ccd 0x15dc2da47b18bba 0x1ece26385cb0506)) (q (w 0x8823d7c7af0ce1 0x15c11147b58262 0x1ee62f586968f6f 0x24c1f847bb8916) (w 0x1efe35b86a28f7b 0x4d602d80590269 0x1a4c3e0c6db0d91 0x1f1629a85cc8f87)))) (q (q (q (w 0x16ca3e3c1730509 0x15dc14047c986d2 0xda41fa47cb8b6e 0xda40cc801c8f9b) (w 0x1f460e680268f9f 0x12f2352c6e70d49 0x149c26b47d389be 0x4ec25784a68fab)) (q (w 0x1f6626d84be8faf 0x1f423edc18309ad 0xd9c3e447d1873a 0x1f761e7859a8f93) (w 0x8323efc6e70d39 0x165a3f0c1ef0522 0x1f0431647e38956 0x15c23f2c58d0f83))) (q (q (w 0x18ac3f3c5f10d72 0x196636286588fd3 0x1fae33a86cd0dd5 0xc8c1e4838b0929) (w 0x1fbe126859a8fdb 0x1fc62f886c70b1d 0x1662321c5f10c85 0x1fd62c087f3849a)) (q (w 0x1b242f38693091d 0x1fe61fe85a68fef 0x1fee36586cd0d65 0x1b1c3fec6e70dc9) (w 0x18c2400c5c30fff 0x1b6c33448038f72 0x201e3478632900b 0x1a5e34b86b70cd9))))) (q (q (q (q (w 0x162a404c5ed0cdd 0xa9400e480b8ffe 0x179c364858a901b 0x17bc31a480f8cd2) (w 0x20461a583f68c6b 0x1712409c7e50419 0x179c34f48158862 0x206636d86d8902f)) (q (w 0x14bc2e7481b8d92 0x207e12b8598903b 0x17ac3104821895e 0x17c435785548bd7) (w 0x7fc11446218dca 0x20960f382f89047 0x209e1e483890b81 0x1232414c29f0505))) (q (q (w 0x7fc414482b89ce 0x185e36a86169053 0x20b61fc828b0b6d 0x20be2e2838b0b85) (w 0x1b2a30ac6d30c29 0x13f400e48318bd2 0x20d636d86929067 0x18b241bc80b0b81)) (q (w 0x1b442c5462d8db6 0x192c14c45ed8bda 0x20ee1c085c09073 0x1a1a0e4c1c9004d) (w 0x1e74372483d8ffa 0x20fe2a185cc8f3b 0xa0a420c4370b89 0x1292421c1ff05aa)))) (q (q (q (w 0xafc41148458282 0x211e28884969047 0x15c2424c5110929 0x212e2f886b903de) (w 0x18ba426c78f0cd5 0x13ec419484f8f1e 0x214e3fe869090a3 0x188a42ac5210b81)) (q (w 0x24c14445ef8bde 0x215e27385a28c47 0x182242cc29104d9 0xbc22f2c01f0bca) (w 0xdfc41d460983b6 0x182c369861a9077 0x216e27385a48c17 0x19421d6c3ad06ed))) (q (q (w 0xaec328c6050d56 0x1f7c348485d803e 0x2186373867090bf 0x19d2431c7af0791) (w 0x1fac1e448658d9a 0x17c4372884090cf 0x21ae36e85a290d3 0x1b22436c7fd0dad)) (q (w 0x10b4232486f900a 0x21ce418858690e3 0x161a43ac79d0b89 0x21e62f388778d92) (w 0x161a43dc3c30cd2 0x79c179487d8f86 0x2d41ba883290ff 0x220628485c09067)))))) (q (q (q (q (q (w 0x1752441c2cb0ba1 0x1b5a2eac2cd0a6e 0xe342b648858fce 0x106c3d648878732) (w 0x35407082f68f5b 0x16d415287ac81ab 0xa9c2db48898b66 0x13ec3d6801d1117)) (q (w 0x15b2446c88909fa 0x107c282488f8a66 0x89a448c375003a 0x51425248938492) (w 0xa9c40648958a66 0x225e0a08164901b 0xc6e18283650635 0x84232ec6d30cb9))) (q (q (w 0x2266023811b047e 0x226e19a83310f41 0x149430386850d59 0x1a5c1df4525803e) (w 0x1a1643c86d88c0f 0x1e4434a46ad8b46 0x11c10748798916 0x227e40483c0913b)) (q (w 0x1762450c4df0b45 0x21f424545d98bb6 0x228e02383c08bb7 0x162a3c8c7910d95) (w 0x1aec2b848a58486 0x22a62f381ef114f 0x22b62c388ab8d92 0x1b1a2fac5f50029)))) (q (q (q (w 0xb2c2e748af8fce 0x22ce02383c29163 0x7a45ac043041d 0xc4c3d846018c02) (w 0x1b542ee45df8bbe 0x1ec626d848a8bbb 0x169245bc1f50ae1 0xc5424548b989be)) (q (w 0x4c424c44e189c2 0x22f628d84969177 0x16a43c7c78f0d29 0x23060a88554917f) (w 0x1434461c4370b81 0x1e3e3c788b8918b 0x1252463c84d0b51 0x1a4424648c98a36))) (q (q (w 0x1b9637285f11197 0x1232466c34d07ed 0x162c36485e70d26 0x143437285c08d27) (w 0x233e20a85b68dcb 0x1232468c1470951 0x19ac1e048d390fa 0x136c37245e98bd2)) (q (w 0x23561dd80948dcb 0x18aa46bc50d0b81 0x10b423148d990c2 0x237628488c291b7) (w 0xf2a46cc8d9041d 0x199c02b85f10ce2 0x17b62f6867891bf 0x228a470c0570795))))) (q (q (q (q (w 0x19c633885f10cce 0x1232471c80f0781 0x218436348e589b2 0x1ebe3d783ca91cf) (w 0x852474c11b0421 0x218c1e048eb8236 0x84444f863290c7 0x179c33488a28c67)) (q (w 0x1aea334c5870d92 0x121a44fc6730db6 0x18f2243c005000e 0xf42476c6790d1e) (w 0x1ae445b48ef80e6 0x162c35cc6c70be2 0x23ce050846491e3 0x1bac350c6cd0d41))) (q (q (w 0x18ee366863a91eb 0x15c424b88170d75 0x205e09884968d77 0x170247bc0470421) (w 0x46c246479d8f3a 0x121e243857e91f3 0x1a223edc4850fb5 0x11942d388fb9032)) (q (w 0x23fe288879c91fb 0x1702480c7910b11 0x21b42d3490390da 0x1abe37386ae90db) (w 0x168a3c8c4e70f21 0x168a2f3c5e70db2 0x17c634e85f10dae 0x1b66267857b0505)))) (q (q (q (w 0xbe2482c2910b4d 0x136c2464907849a 0x1c04988cc9213 0x242e26e85a2919b) (w 0x1e72346c68f0d19 0x20f4232490d8a36 0x1aac30e80ee907b 0x1252487c01f0c0a)) (q (w 0xf2433b86b70d46 0x1e463c885868d47 0x882301c603003d 0x88a488c223026a) (w 0x219c2e048ed91da 0x203e40783be9227 0x201e3378807041d 0x21be2c3886f077d))) (q (q (w 0x129235ac6b70d69 0x95c25a49158276 0x24663ff85c0922f 0x19da3f8c7f10d39) (w 0xd4141491b8f7e 0x247e28484d0923b 0x18fa490c0370129 0x28c232463f8caa)) (q (w 0x139c2f888488147 0x1a5636686948be3 0x19aa424c1ff0afd 0x7fc117466b8d9a) (w 0xa4436e85a89247 0x249e03683c0924b 0x832494c4eb0919 0x1aac308492b83de))))))) (q (q (q (q (q (q (w 0x184600f805d0c0a 0x24b62b8889f0791 0x122a497c0b710a1 0xd3242fc49510be) (w 0x200c1064931860a 0x1eee3dd86be9007 0x23822ffc6d30bfd 0xd3244fc8b7113e)) (q (w 0xc2e1f883f30616 0x200e08d880311f1 0x15aa45bc29f0b6d 0x1eec2b8493386da) (w 0x7bc0f6871e8f77 0x207e258881e926b 0x173a49bc2cd0b9d 0x1b0249cc53705ae))) (q (q (w 0x19be33785710d1e 0x1b6c453493b877e 0x24f60f5857e914f 0x8a249fc36f0765) (w 0x724a0c2c900c2 0x17124a1c41d083e 0x169a4a2c2b9088e 0x1b74345840b0146)) (q (w 0x6400b85028147 0x25260a3822e928f 0x252e0fa82b104d9 0x121a4a6c141044d) (w 0x6c28040398072 0x2b43d4448789fe 0x8b227fc2890502 0x56417c450180a2)))) (q (q (q (w 0x1a76357869c82b3 0x1abe079809101cd 0x1ea606980a901f9 0xa0248ec2071239) (w 0x10c43ce494f8306 0x254e28d85c092a3 0x145400f86510579 0xff42d142bd8a26)) (q (w 0x42408382808a27 0xcc055804c8ca3 0x1b3433a83ca8067 0x19d614f85b48157) (w 0x74c00a85f70c51 0x17762ee800283a7 0xbe22fbc0f905ed 0xdbc2b6462981b2))) (q (q (w 0x11c42b749558ace 0x256626e85a492af 0x17124adc43f0791 0x257e15c895d887a) (w 0x25860dc81b70441 0x102e20582970b4d 0x61a4b1c44b0ba1 0x17fc00f49658332)) (q (w 0x259e0bd82808bff 0x25a627984f50039 0x20ce2da88330b6d 0xa0a4b5c3b108ed) (w 0x2bc141496d81be 0x25c605482f492df 0x18ba353c6db0d4d 0x1ff446b462f8d9a))))) (q (q (q (q (w 0x108a4bac6c712e7 0x1adc3544977816a 0x1ade11a87b68d53 0xd2423e853b099d) (w 0x25ee2c0867492f3 0x25f61cf83910ad9 0xf4a4bfc4f10b69 0x260623b847301f6)) (q (w 0x1bac4c1c43f0b89 0x1b2e2c486cb0d9a 0xbea4c2c29f119d 0x261e14f88339066) (w 0x25324c4c34907dd 0xd94498498b83fe 0x1f5e24087d686cb 0x22523eac47d0fa9))) (q (q (w 0x92c4a048958902 0x250610089489263 0x23324a4c5810b65 0xdc01c48cd8776) (w 0xe628882bc806f 0xa15ec5e10005 0x17ec00a40038bc6 0x178e2fc80148bc3)) (q (w 0x7a00ac5fd0029 0x1afc2b8401f8c0a 0x17ee35e85708bf3 0x15c22fec6c10ae1) (w 0x1a3c33c45718d86 0x19e634786808c0b 0x19ea324c6550c91 0x1b6c32246558dce)))) (q (q (q (w 0x19ee36d867c8c8b 0x193a2fdc6cd0bf5 0x1b54312464f8da6 0x197e36a865e8c4b) (w 0xaf2307c6c50c1d 0x1aac2f042bd8d8a 0x7e355801e8bc3 0xa309c6530c25)) (q (w 0x194c00a40038ca6 0x194e15f8828802b 0x135a08cc1190919 0xc3233ec4cf0332) (w 0x46c3f046818696 0x133c33e85068d1f 0x1af600c80948d57 0x139c347884f0b49))) (q (q (w 0x65426846bf8522 0x1b0e0f4819f0d83 0x18a362c47f0945 0x8c22b46cd81c6) (w 0x8422e445788b6 0x1dd445d873088b7 0xac42e246d38e3a 0x139c26f87768dab)) (q (w 0x1b9e26f848a8db7 0x1ca23f0c0df0129 0x20a636a872b11ae 0x22ee24584df0ef9) (w 0x263626b867d0309 0x133a4c7c025072e 0x25a4268499192d2 0x1b543c349938306)))))) (q (q (q (q (q (w 0x12a24cac72d0e7e 0x72c0864997828a 0x36407e4999838e 0x267626f87289337) (w 0x8f611e823b0de1 0x8f438482450de5 0xe9c1d28600847b 0x267e0c184fe848b)) (q (w 0x26863b383fd0eb5 0x8824d1c17509a5 0x10b43af49a583ea 0x10fc3aa49a78ed6) (w 0xf6a4d3c9a7086e 0x8dc384426184c2 0x22ac2c549a98482 0x26b645785869357))) (q (q (w 0x6e44d7c6170f25 0xac063807f06f6 0x171423184650142 0xf041ed83d90796) (w 0x19ec43087fd0d1a 0x1b2436386d1100a 0x1cd41fd858712a2 0x1cd6456837b8e6e)) (q (w 0x26c614587e91255 0x7bc23280e905ea 0x19ec130892a9367 0x26cc34586890c5e) (w 0x19ac33f42618b8a 0x26c05083db0782 0x20ec00f861d01de 0x7e1fd846308ca)))) (q (q (q (w 0x8fc00f85fb0d15 0x171415a82b304c2 0x26e0f783fb0236 0x26c130c5fb0dd5) (w 0x1c643ad873f03de 0x1d0a39ac7350ece 0x26d63c389b3915a 0x26aa4dbc3fb0781)) (q (w 0x26d44d387350462 0xdee4da89a706f6 0x1c0c319c0470c65 0x265404d82310496) (w 0x1cfc0f783fb0236 0x1d6c39f81ef04c2 0x26d41bd87670e32 0x1e3204dc5d1134e))) (q (q (w 0x1c0e0f7837b8482 0xefa39ac1f5114d 0x26d62028995862a 0x3bc30ec5e10c39) (w 0xd44023828d1373 0xf641e0892b00f6 0x19fc404863507b6 0x7bc2fd85fd0ae2)) (q (w 0x182c02e43518236 0x30403d807d01de 0xf6c2fd867e80f7 0xd44119823f00f6) (w 0xf2c23184650182 0xfec45486730d12 0xfe44ca407d83de 0xa3415e85b70bc6))))) (q (q (q (q (w 0x24ac02480410516 0x16ca1a8c1ef0422 0x1f24186837306e2 0x16dc4bb82f486e7) (w 0x80c0058373101a 0x8a42bd857d0402 0xc7c0288725049a 0x1ba41e483cb0daa)) (q (w 0x1da42c088a90ce6 0xdce4d3807d0ed6 0x166a2f1c2010299 0x7c126806b07a2) (w 0x1b5406082b30e12 0x1ba41e584650b8a 0x1c441fd86730d12 0x1c7438d8581114e))) (q (q (w 0x7bc4d3874506e6 0x16dc153879a803f 0x94c2cc43738b66 0x7c415e86188c17) (w 0x31c453807f0c33 0x26bc03f40c78796 0x174400f873292ef 0x7bc130401f8136)) (q (w 0x1dac03e871c8137 0x17124d7c09b0b8a 0x269c4d7875f0136 0x26be12085888ebf) (w 0x84a3afc75f0e65 0x13641458491077a 0x12461fc85b30b6e 0x8cc110812906a1)))) (q (q (q (w 0xb2c18089bb8e4a 0x1ee431a849107b2 0x17e42b888090cf2 0x18e433983c90bfa) (w 0x160408d81ef1152 0x26f615587690e22 0x26f64de807d0e19 0xd44094863f0441)) (q (w 0xb2c18987230466 0x199c3158491077e 0x16043f385710d22 0x1d7408d81ef0253) (w 0xd4615589bd0e1e 0x1c444dec7030ecd 0xf6c11b807a937f 0x11942c488a50796))) (q (q (w 0x1a1c36386050cf2 0x1f438c87e70bfa 0x1d6a03dc1ef07f6 0x1ec03ec70f0e06) (w 0x26ea03dc351137e 0x12441df82cb0626 0x1f9c34886670c56 0x22a42c0811b0c72)) (q (w 0x7bc15587690e22 0x1d7408d812886a3 0xaac1a8842d0e1e 0x10b44df412983de) (w 0x1ee03d812900fa 0x1f633d80c707b5 0xaac3af807b0e65 0x20342da401f803e)))))))) (q (q (q (q (q (q (q (w 0x144114407b8f36 0x4a6129859a818f 0xd4615a82b30c01 0x7e22b825d003d) (w 0xca2248c8e10e55 0x11c4db4687873a 0x26de05d84228ebf 0x1c824ddc65d0be9)) (q (w 0x4c445e49bf849a 0xa3408b820c917b 0x4bc09587949383 0x270e0f2856a8257) (w 0x123c3c9835f0f4d 0x271625587f286bf 0x1e9a4e0c1ef1381 0x128a4e3c409080a))) (q (q (w 0xffc4ca49c98a4e 0x26563cd85b487ff 0xdcc20c841b00f5 0x46c3f2892a80f7) (w 0x9c06a803a8fcb 0x6540ba81790016 0x13441f383490696 0x15cc2d687ad099e)) (q (w 0xd7a0bac5770aea 0xd7e08d88f90a46 0xbda040c02b0101 0x12410749cb81b2) (w 0x17024e6c1ef051e 0x1ec38a49cf8136 0x274e02483c093a3 0x14344e849d58812)))) (q (q (q (w 0x16044e7888d0e2e 0x12140bc84d093a3 0x274621b89d093af 0x1bca4ecc41b1115) (w 0x13424edc259049a 0x160444449dd88fa 0x27863f3869093bf 0x46c4f1c9df11ca)) (q (w 0x118a4e8c1ef13a2 0xc441df49e59076 0x279e02088e28623 0x17d44e38315078d) (w 0x1c624f4c5ff0f26 0x13c43bf49eb9356 0x16e428f85190ef2 0x24ac4e3828b0f26))) (q (q (w 0x54a4f6c3f91382 0xfc20d7c1af036e 0x26c42041b780f2 0x1743d783be93df) (w 0x17d40208047062a 0x27344e0821113da 0x180c30787e903de 0x10dc2e081ef0bfe)) (q (w 0xbca307c11b0136 0x5d40f2804f0496 0x20342dc841b0f5a 0x13c423e84cf0686) (w 0x1dc43bf8779111a 0x183c42a85170a3a 0x26c21b85c10a12 0xad415882b30e5a))))) (q (q (q (q (w 0x27ac4d589ef0556 0x14343bc417593a2 0x2234444877f0f36 0x229c339460f93b2) (w 0x8a402887af8796 0x9842e0860f0aee 0x1cb40f782ab086e 0x2744119824113de)) (q (w 0x1c620bac1750462 0x27440ba860f915a 0x46c3f388ca82eb 0x27ae44484d913a3) (w 0xf024f6c5810e3a 0x7bc4f64807900e 0x27b638e87030f0e 0x27b24f7c7e90421))) (q (q (w 0x6120bac01f02ea 0x5d43a849ed820e 0x1d94286876282eb 0x46c4f189bc93e3) (w 0x5d43b4871103de 0x10dc1e5401f803e 0x123c0fd85de82eb 0x1b41e545df8fce)) (q (w 0x17d418885dc93c7 0x2792188c5ff0f26 0xc4618889e58876 0x270410781110082) (w 0x7bc148892b139a 0x18bc33582b3056a 0x1a3436b87fd0dba 0x27ce20389050dc2)))) (q (q (q (w 0x186c154809901dd 0xbd417c85ff033a 0x170423180e90702 0x8c411f843708ca) (w 0x1b843fe868d13e6 0x97420389050dae 0xacc15a82ab0b42 0x241230dc9bd0703)) (q (w 0x1c4438c84070d0a 0x18bc347461b8c36 0x45408e8310937b 0x273410780410ffa) (w 0xacc15a81ef1256 0x190445182468623 0xc442c289e50bfe 0x18bc3fe868d0702))) (q (q (w 0x1b7436b86e10cd6 0xad41488407120a 0x2152123c2b30562 0x209a188c44510ce) (w 0x22144824381888a 0x17e2320c1ef088b 0x91c3a348278f7e 0xf02123c01f0c36)) (q (w 0x204107461b8082 0x1b5a040c1ef139a 0x219e203890510d2 0xa443b382410fc9) (w 0x18542fa47e58e22 0x2414136840d0102 0x206432289cd1382 0x20637586e90c5e)))))) (q (q (q (q (q (w 0x17d2322c1ef1109 0x1694206840f09de 0x20bc2ff8645120a 0x21a60f782610522) (w 0x6cc13589bd0c8d 0x170a4dec1ef0522 0x7bc14889bd0102 0x9c1c785648103)) (q (w 0x15dc2d2893109b2 0x128c32485990dc6 0x1d84135847d0956 0x148c0d987650ec6) (w 0xa4428485190a3e 0x170a0d9c1a903de 0x1c9437d81b304c2 0x2041188233047e))) (q (q (w 0x1c441ea81ef10d2 0x9842e240818fca 0x91c4338081088e 0x1112040c1ef003e) (w 0x7c040876b080e 0xb41e5408183de 0x44608887a0805b 0x1192014c0290795)) (q (w 0x101c32041b393c6 0x111228fc01f048f 0x7c28f87550802 0xeca00fc08103de) (w 0x13bc2d2408186c6 0x46228fc293088b 0xacc3c9464189de 0x18b447447e5856a)))) (q (q (q (w 0xa3c45a48678d92 0x219c4d7428f83de 0x21a606f83f490cf 0x22d610084850afd) (w 0x1872474c9af0f09 0x118c06080ef074e 0x80c2bf40ef88ca 0x21a41f743a78776)) (q (w 0x21a63f083f48c3b 0x8fc14789c10f4d 0x216e148885a851f 0x2272427c84f041d) (w 0x23ec2d149af847e 0x6cc1e048fb88c6 0x26f633588650d1a 0x211c27388c10919))) (q (q (w 0x19ac49383ca9183 0x12e4251492790ca 0xd241a183b49383 0x22ae45588e893c7) (w 0x1dfa474c47d1381 0x177c3f249c18e06 0x145c08d82110082 0x18b43fe85c50b82)) (q (w 0x162436486c7106a 0x19922efc1ef0482 0x14342e149f3802a 0x27de152894293eb) (w 0x24b24cac373132a 0x14443b888e9063e 0x9840f785c10a12 0x1b942ef81ef0ef2))))) (q (q (q (q (w 0x14642e145df8236 0x278c1f742b38566 0x154a372c3730aea 0x143426d85f90d6a) (w 0x26041d186e50ef2 0x10ac21f875b082a 0x7bc00f85df0e06 0x235a2efc9c11156)) (q (w 0x1c0e3d886e590a6 0x22ae1b9841f1329 0x1db22efc5df0c1d 0x183e2e088d70a22) (w 0x1d2a474c5811155 0x96437f498191ae 0x8cc111859b00ae 0x1fbc0f787290562))) (q (q (w 0x242608d8908932b 0x26564748581132a 0xf3c48488990dfd 0x1a54317863b132a) (w 0x7bc47489810dd6 0x177c00f874d0ea2 0xc241ca83289133 0x11cc1b7880c91d3)) (q (w 0x1c8c20a88890b6e 0x22ac46787569303 0x1e64286811b1362 0x2604130843f03de) (w 0x1d5e21581ef087e 0x1ca44c0c9e11211 0x1fbc3ab49959156 0x1fbc4ca82330b02)))) (q (q (q (w 0x1d2a3abc58103de 0x1a943ec49959156 0x2424495869104be 0x1a9628685c30236) (w 0x1a9437586951211 0x18c43dc89088d4b 0x1be2318c9950d4a 0x10fc318823f13d6)) (q (w 0x1d5c1e7858103de 0xfe41e046318e9a 0x226431887508d4b 0x177e38685df003e) (w 0xf62318c6490dc5 0x216a324c6d70caa 0x46c41546e38c8a 0x1d3442d86dd0d2a))) (q (q (w 0x1f0410746f98bbe 0x1c5a107c047114a 0x177e2ef86f90dc6 0x2152371c5270949) (w 0x3ec03b47578882 0x22662bd898c8f83 0x24ae0a0825102c5 0x26361c380d10f25)) (q (w 0x11fc4cac4810015 0xa4420088069363 0x211c34e85549383 0x144427381b5035a) (w 0x1a763d3898c835b 0xd740d580a703a5 0x168c2d285550322 0x123424588471182))))))) (q (q (q (q (q (q (w 0x1a5435088190d6a 0x139c37586e90dda 0x10dc1d448c18a22 0xea24c6c38706ae) (w 0x1b7c2d1835908c2 0x198c4c6848b0f72 0x34427385530bfe 0x17041c385c3035a)) (q (w 0x17ea0d6c5111182 0x206424685a50412 0x6b435986b10d2a 0x19941d441ad89ce) (w 0x64400a883b08c2 0x12342d28553014e 0xd7441a88190d66 0x217c2f8869f0d42))) (q (q (w 0x23042e081ad092a 0x229a0d6c4e70a22 0xa54222435983e2 0x111623e89c88753) (w 0x72230c1150f3d 0xfc41fb80bb06ce 0x15dc33a45f18aea 0x19d616a82808ccb)) (q (w 0x1ac62a987fb0b11 0x89411080cd0071 0x1a443ef8637092e 0xe60f688f90262) (w 0x1ace14181970511 0x122a3cfc8a70c71 0x1e523fdc6dd0d2a 0x12623cac3210646)))) (q (q (q (w 0x14121e6c3cd1236 0x123242fc019002e 0x181447048c1823a 0x14ec44c463d8c7a) (w 0x19c633888e09237 0x263618a83130f41 0x17424e4c5770b31 0x14e42e749e1858a)) (q (w 0x17f440488a293c7 0x27e627884ce93d7 0x236602388d911c1 0x16923e0c3cf0f81) (w 0x10ac1e549fb8dba 0x27fe22787c493fb 0x280607280df0509 0x229a349c11b0d25))) (q (q (w 0x1a4a501c6c903d6 0xb2c40e46938482 0x84424483c6940b 0x280e501858a878f) (w 0x8b2503c18109a1 0x1692504c13d058e 0xb144b14a0b8522 0x73e0ed81ce941b)) (q (w 0x1702139c2730309 0xf02507c5170876 0x83a508c0a7014a 0xad44ae420f8486) (w 0x25760e081e8856b 0x2702509c29f0501 0x11442e849c1808e 0x13341444a15859e))))) (q (q (q (q (w 0x1e4250bc09107ee 0x16c1e54791880e 0x1f7612c87dc9433 0xcda50dc1ed0f19) (w 0x287e1c28a1d85fe 0x23c231ec43f0c79 0x178432648f1846e 0x1e414145e18532)) (q (w 0x10c42e283db0556 0x288611b8a1a8c9b 0x15615c80550445 0x1fa511c1ed114d) (w 0xd742d14a258056 0x88c06785c4944f 0x52c25440cf8572 0x28ae0a584a49453))) (q (q (w 0x237a516c407077d 0xaf246fc8a3087e 0x12bc2ce4a2f8626 0x28ce0e385ce9463) (w 0xa2251ac1170221 0x134251bc18105ae 0x6041444a398386 0x28f620083c09477)) (q (w 0x229a51fc4010b4d 0xb542eb4a4183e6 0x30c06285c49487 0x14fc22985d6818b) (w 0xfbc1cf84ce948b 0x24ae257892a948f 0x29261a4852b099d 0xf2a525c5810b31)))) (q (q (q (w 0xb542e74a4d885a 0x294621f83ca949f 0x28e2529c51b0b85 0x85251cc14d0396) (w 0x1732021c2970086 0x10b41e44a558896 0x296621f88d694af 0x133a52dc0db00c5)) (q (w 0x14f45034a5d8a4e 0x12c42cf4a5f88fa 0x298e124822c94c3 0x45608a81f10421) (w 0x262e12482bf1315 0x6be09781af092d 0x1e4c0a9818f0f4d 0x464088418f8256))) (q (q (w 0x6bc0c74111891a 0x1182088ca350222 0x118a08cc3150626 0x14e4254418f886e) (w 0x7b4409446188fa 0x2d407e4813846e 0x2c605882f6946b 0x25248cc43f1231)) (q (w 0x65c1394a65815a 0x299e21f85c084e7 0xa1201cc2330071 0xf22534c0bb015e) (w 0xbf41e44a6b8bda 0x29b60f6892c85fb 0x1742537c545126d 0x193c2fa4a71859e)))))) (q (q (q (q (q (w 0xaee14882950576 0x12b4327c13f0949 0x16cc151885094e7 0x27c4bb4a758b6e) (w 0x27e1ef83d90192 0x250c42882a10b69 0x25a20fca75083e 0x2ec00e49778152)) (q (w 0x8c2a64a7786ea 0x276a53cc1cd05be 0x81c00549db9146 0x60c26a4a7b840a) (w 0x29fe26d84bc94fb 0x1dc03a803100d1 0x2a06328814a8063 0xc5a401c2331005))) (q (q (w 0x24c1fa4317860e 0x2a16203890a9507 0x21e2543c4010b45 0x139c43c4a8989ba) (w 0x27ce4f983aa90f3 0x2a2e2bd82490451 0xa1a546c4df0919 0x1fdc2c34a8f8126)) (q (w 0x2a4627885b28fef 0x2202549c4db11a5 0x82445348818ffa 0x2a5e1a583ee952b) (w 0xdfe1bf838b0aa5 0xe021c5c3bb0f79 0x25321c0c8610ffa 0xadc2e147bd8492)))) (q (q (q (w 0xee42bf4a998a32 0x8a42f1822c9537 0x1676129859c8bc7 0x19ca54ec40f0b4d) (w 0x3341e545e78bce 0x2ac3754a9f8b8a 0x2a8618a886e8157 0x10dc20385e70791)) (q (w 0x2a8e43685c28bcf 0x125a35bc1ed0d6d 0x2a9629185c3036a 0xca2553c2cb1125) (w 0xc241944aa98012 0x18ac31b89a49557 0x2abe16285ce955b 0x139c01c4ab18a52))) (q (q (w 0x161c4738a4c8073 0x2ace002804c91cf 0x134255ac139044d 0x4240a54ab78306) (w 0x2ae621d88548213 0x26f636e89bd0dc1 0x2aee0ff82d5044d 0x1e2221ac4350791)) (q (w 0xd452d4abd82ea 0x42e085827294b7 0x19d2139c1c313d9 0x924504467583fe) (w 0x28262428a7c93db 0x29ca4cbc481132d 0xe7c4c74a738a66 0x236611a88d8931f))))) (q (q (q (q (w 0x7a4e0c1ef1381 0x16f437c4a7d8b7a 0xaee14b82ba8df3 0x108621080190849) (w 0x10962a380250a91 0x2362271c4e31181 0x16f42ef454783da 0x53e0a786f88a93)) (q (w 0x1f422efc1cb004d 0x16043a846f981c2 0x394166802691b3 0x3ec23c4abf889e) (w 0x2b0e0e6854a9583 0xbd2562c25905e5 0xb3c0134ac784b2 0x17340e6853f1593))) (q (q (w 0x15042e74acb8ba2 0x2b3e29f85cc959b 0x2b3249bc541126d 0x18fc4884acd85b6) (w 0x24b42b883230642 0x73429a8ac895a3 0x41c0a64ad38b9a 0x2b5e1288ad58512)) (q (w 0x15dc2b9818109fd 0x2bc1b8842895b3 0x2b6e18d83f707de 0x1d5620384010ea9) (w 0x1cf256ec0350129 0x5c2144adf89ce 0xfbc057809495c3 0x1a3c384409587ee)))) (q (q (q (w 0x2b9608d870a95c7 0x1c2c39c80390e3d 0x22142d14ae78e7a 0x2bae1b3834c95d3) (w 0x2bb61a4834b0651 0x1492577c24d044d 0x17041ec81b9070a 0x2bc63fe86550b8a)) (q (w 0x1294251839b0391 0x2282579c0e50ae6 0x1ba42e449039206 0x4f44494af5914e) (w 0x38c072822895ef 0x16442394af98aee 0x15dc2ba8a1695f7 0x2bf60698476942f))) (q (q (w 0x23b615881f511d9 0x23ea040c38d0101 0x15b42b383a309b2 0xc8c27789f291f7) (w 0x169c0c78315014a 0xefc1e083c90b46 0x19ac43288190d1a 0x10dc37586e90dde)) (q (w 0x38401d418f880e 0x27ce40685b889df 0x16b62d689c31285 0x289257fc1e505f5) (w 0x32e1ee83d90196 0x11da1eec0dd07e1 0xaac4c14a258152 0xf7607283dc9603))))))))) (q (q (q (q (q (q (q (q (w 0x175a56ec0db15b9 0x1c0314b038a8a 0x840128329160b 0x2c2625784a4960f) (w 0x7420b808507e1 0xd1c0c34b0b8686 0x95c5304b0d8012 0x12140e2818494c3)) (q (w 0x39a587c4cf09a6 0x71c0c240e780ca 0x20e20c2c4d5099e 0x3340c680a50bfe) (w 0x54c10682110712 0x12641108225035e 0x18dc2f78635092e 0x123c348869b0fbe))) (q (q (w 0x6be11981310236 0x1292112c0e512d9 0xe2611584a70df2 0x228224cc79b09a1) (w 0x6e448745ef880e 0x19a44f285c5018a 0x101c461840b08ca 0x1ff43648819086e)) (q (w 0x161c368868d0d8e 0x11e41b683b48d37 0x4c43b046f988ea 0x177c11748398e4a) (w 0x1154013496d8b9e 0x6840914b1188a6 0x5ec045801c9627 0x9a58ac2810506)))) (q (q (q (w 0x7258bc52b0a5a 0x7258cc2a30542 0x173a58dc29d0536 0x5fc0134b1d8a8a) (w 0x17ec13184be82ff 0x98e37586e90d4e 0x1a1e2528687094d 0x259a58fc5810afd)) (q (w 0xd0c00e49678542 0xfc41f7808b1643 0x2c960a0822a9647 0x24e42e78535004d) (w 0x2ca616785ce964f 0x72595c24b1045 0xbcc17a81e1016a 0x13c40c34b2d84ae))) (q (q (w 0xa0c0dd820503d2 0x67c00e80af14d2 0x105404b4a6986ea 0xa043d480d3040e) (w 0x96400e8199050a 0x29a417b82f3016a 0x6f40f44a6986ea 0x2c2e2268b0a965f)) (q (w 0xca2598c01100e9 0x20642894b33871e 0x6161a58184966b 0x2cde2988533004d) (w 0x2ce629e853b004d 0x1ef259dc1bf0ad5 0xafc14143898712 0x2c961248b24967b))))) (q (q (q (q (w 0xb7616e80610459 0x2a59fc5370b9d 0x18c41364b418402 0x243a318c2911416) (w 0x92c07e40a18142 0xafc04882f305ee 0xa9420d84150ca6 0xb1c17c4b438f5a)) (q (w 0xab41578792968b 0xabe1dc8a96855b 0x125a54bc2070511 0x36c14447f18fe2) (w 0xd0c4c84b4781c2 0x101c5444b49803a 0x1e24381877a9513 0x160c2bf4b4b8f02))) (q (q (w 0x2d3e14f85ba969b 0x122a5a8c0090631 0x1a4c3bf4b5390a6 0x10dc3b34b558e2e) (w 0x2d66203886e96af 0x2a263bc8a890ecd 0x1ffe2c387ff1189 0x2312544ca890efd)) (q (w 0x1da426d848b10a6 0x214e3c087890ef6 0x1d925adc4810afd 0x1cc25aec783086e) (w 0xe638e87750072 0x6b45afc4370ec1 0x1e2421b876896c3 0x1cbc0f681ae96c7)))) (q (q (q (w 0x183a0d7c7730e36 0x1b6c3a6875316a6 0x1e245ac876a8c1f 0x1f0c45d4b598f0e) (w 0x1f0e3c387890b0e 0x2d963bc86e70f09 0x123c373811b0e29 0x17125b4c69516cf)) (q (w 0x2dae3a98b690dd6 0x1c425b6c45307e5 0x1ec43bd48399072 0x21660f7885896df) (w 0x1e025b8c6db0915 0x2dc65b88b6f96de 0x6b439e4b73906a 0x39406e83f296eb))) (q (q (w 0x17142c4878696ef 0x1a443dc87fd0d9e 0x7340e284d096f3 0x1a443ef87a496f7) (w 0x1e0c39888bb0262 0x1c743c487750efa 0x2dfe160802696fb 0x1e025c0c27107e9)) (q (w 0x2e0e36d877b09b6 0x2dc6375869516e1 0x5f40864b858b8a 0x2e261b5856a970f) (w 0x1af25c5c36b0639 0x1af618c831d000e 0x16925c6c8bb0f11 0x2e143a946db8db6)))))) (q (q (q (q (q (w 0x2e3e1dd800a970b 0x2a243c24b918772 0x161c5b986c89513 0x1ec43c14b739512) (w 0x21f63c3887d0efa 0x2e4e3bc87b10efd 0x1d9a5cac6bd07e9 0x161c3bc87850bde)) (q (w 0x1bac37488311032 0x10ac22487c30b8a 0x114c5c883ee972f 0x2e6e1dc83189733) (w 0x2ddc35e831b07ea 0x15d42d94b9d8636 0x20c42c48b64973f 0x2de45c685c50dd6))) (q (q (w 0x2de61608b9c96cb 0x9a5c6c1310f49 0x2e8618d8b771732 0xfbc5d1c3b90015) (w 0x9a5d2c31b0716 0xaac1878ba5172e 0x2e5e5d0831b16ee 0x10ac15f8b6b035d)) (q (w 0x12ac18c83b907de 0xc6c155830f0962 0x2de45cb8ba104ba 0xfba5b5cb51173a) (w 0x28a25cbc31b1736 0x10ac5c24a29895e 0xc3c5d08b6b172e 0x2dae5bc8b510556)))) (q (q (q (w 0x16cc2dc85751701 0x2dae18d8b9d16d6 0x1dca5bcc36b0765 0x1a4a5c0c77b0a36) (w 0x1d0439f870b09be 0x18a5cbc01f0e76 0x9422e4b9b806a 0x2e8647086f4973b)) (q (w 0x2e963be84dd0f05 0x2e9e39d84dd0e79 0x1c625d4c8f51191 0x53e39f8787029e) (w 0x2a0a318c1ef0c61 0x9c1cb8a838776 0x7344d18b0e9757 0xc5c00d8b0e9347))) (q (q (w 0x2e441f7898f073e 0xc6c5bb89a3004e 0x9a18bcb6b16a2 0x13524c4c3bb1312) (w 0xfbc1f9857904fa 0x7343c5800a9347 0x15e413e83f48f17 0x9a5d6c4cf09a6)) (q (w 0x268c3c58bad073e 0x2d4418d8b771506 0x1e0a18bc31716d6 0xdc418e40398072) (w 0xb7a18bc31706e3 0x73459d42df804a 0xb7e01182de8f17 0x168a337c1ef0cdd))))) (q (q (q (q (w 0x724d1c905174e 0x1adc3824a83882e 0x8140904b3b8e5e 0x2dae0bd84d496a3) (w 0x181e303886f1725 0x2e4e0e281bf034d 0x1dda5d3c4490741 0x1db25d6c76f0a36)) (q (w 0x2eb65d685110a1a 0x14dc5d7c1df0ad5 0x26764ce848a9763 0x267415886e70e75) (w 0x1d04158872e933b 0x2ed60a4822e9767 0x2ecc36488351339 0x1b524cecb650b12))) (q (q (w 0x1e1439684df16a6 0x1e325b2c73f0ef2 0x134211dc1f50476 0x17020bfc48502fe) (w 0x2d4e43e8bad16a6 0x1caa5dbc1db05e5 0x176c5444bb9835a 0xc3c18d83ef0896)) (q (w 0x15dc5da431b9706 0x8bc1278b9a8bb7 0x93e013813d044e 0x1cf2544c2031681) (w 0x47c0864b41920a 0x2e6e4598704821b 0x2ed626781c709a9 0x1caa5ddc4070ec1)))) (q (q (q (w 0x1c7a381c7290e06 0x265c0054ba19742 0x9543d44bbd804e 0x2c25dfc2f305ee) (w 0x26645c840b1816e 0x1e943b04bc18afa 0x50c1174bc38ec6 0x2b44b841438afa)) (q (w 0x9c0a1800a92e3 0x2f1647086fe8287 0xd925e3c8e10df9 0xd961f883f508a6) (w 0x2f261a4844907dd 0x1cda5e5c0ad1241 0x75c0d34bcd886e 0x291e1a48a4683af))) (q (q (w 0x57617a815d05ed 0xfca5e7c8d70e79 0xfca57ec44d15fa 0x2d5c3c34bd181b6) (w 0x2f460718bd097a7 0x2f563a084070e6d 0x2a0a7c587029d 0x152439d4bd7806a)) (q (w 0x2f6e2a4873c97b3 0x1cea0a1c3bb0285 0x1d8a414c829179e 0x1d825e7c77b145a) (w 0x2f3c28d8773145a 0x1b1c40287fd0b82 0x161c3a74bdd8d92 0x158c17c4bdd97ba))))))) (q (q (q (q (q (q (w 0x2f8641388bc97bf 0x2f8e125899b1105 0x15f41fa861d1241 0x2eee5dd87729243) (w 0x2f963c084070ec9 0x183a5f3c149044d 0x1d4c3a8874d16c2 0x116e012845a8c1f)) (q (w 0x9a5b0cbd100c5 0x2a943004b87970e 0x2fa61f4828897a3 0xa223c7c78f0dcd) (w 0x1a4c38d4beb8306 0x2fbe08d871a97db 0x9a5f8c2050015 0x8142408b87028a))) (q (q (w 0xe6c1cf84a8970f 0x235c286862097e7 0x1ca408d88128c43 0x2fba5fac7790e2a) (w 0x20d43fb848b09be 0x1eea5f7c5870d92 0x1cb43c281ed09be 0xa543004bef97de)) (q (w 0x2fe6048828897ef 0x10ac2248bdd16b1 0x2f7614f85b896b3 0x2fee3bc878f0f09) (w 0x2dca5fecbad0b81 0x1e3c3c44b738892 0x14243ce4bff8efa 0x8145f5479d8ad6)))) (q (q (q (w 0x253e102894e97d7 0x300639485470dfd 0x1a5440c86db16dd 0x2eb42e086eb0dd2) (w 0x1fec36d4b6f97fe 0x1cac33887008ff7 0x2ed40134c0397ca 0x291e1dc861d148e)) (q (w 0x1d3a0adc15b05e5 0x69c00e836b0f3a 0x9d413f87c302b6 0x9fe25b81dd061e) (w 0x5cc0e38b890039 0x1e741b58b1a9713 0xa041458bfb17fe 0x12dc0ee827f1712))) (q (q (w 0xfd40458317061e 0xc141838a470772 0x10ac22480270632 0xc6418283b90c3a) (w 0xe441cf856a84ff 0x9c0ee8bbe97ff 0xc3c25b831716b2 0x2d661878b58980b)) (q (w 0x9c5bc81dd0f39 0x30141458bfb16b2 0x10ac18784b70f86 0xfd430e8307148e) (w 0x9fc18c83050772 0x7fc0848bf283bb 0x9c5ff81950502 0x7645c481a68213))))) (q (q (q (q (w 0x2fca084c3070212 0x9fe00480270296 0x14cc2b581bd0951 0xdac2c1884904fe) (w 0xc1c1818109003a 0x2fd2084c0090242 0xc3c2c1884917de 0x42414583070772)) (q (w 0xc1c523808b062e 0xc141dc83f50c3a 0x4260ee84ad0632 0x10ac1878b8316a5) (w 0xc641828307148e 0x5cc0eb41dd8212 0x75a13fc29b03af 0x2efc224802702b6))) (q (q (w 0x1b94245415b83c2 0xa021b5c7790efe 0x56c0b981d716a2 0xe044a28bf682b7) (w 0x20643fe85a51422 0x161c36486c7100a 0x1c0c1b58b4b1706 0xd3c25c898b0f86)) (q (w 0x2e0c18b815b003a 0x2dcc01381a90856 0x2d320adc30f0116 0xc1c1dc815b04ea) (w 0xfd430e810903ba 0xc141838a470772 0x2de45d841098632 0x112c30e8453004e)))) (q (q (q (w 0xc641dc83050212 0x291c1dc81090636 0x42618c8305060e 0x426084829f0b72) (w 0x56e0e181c70951 0x53c5ed897517b1 0x1f0c4ce8b64829f 0x79c17882310492)) (q (w 0x77c01341d7896e 0x2e5a0eec44905ee 0x10ac0ee81d7095a 0x2a430e8a65061e) (w 0xee41fa80070fc2 0x4241828307148e 0x21f20ebc3170632 0x10ac187815d029e))) (q (q (w 0x1c3f080a914ca 0x291c30e831703ae 0xee41fa8109060e 0x9a0a7c319060a) (w 0xee4182861d1762 0x112c2298b790632 0xee418d415d829e 0xc14523814f02ba)) (q (w 0x16e20a7c319060e 0x53c1fa861d14ca 0xc141dc80070212 0xc141dc83ef0632) (w 0x9d40ee41098632 0x2e2c23d85910afe 0xee41fa844d060e 0x2da45cd414f860a)))))) (q (q (q (q (q (w 0x1d4c2e086eb0cd6 0x77c07d856b0a12 0x10ac187814f08d6 0x258c1838bb50962) (w 0x9c0848305062e 0x53e18c844d0892 0xc141dc844d1729 0x4244a48319029e)) (q (w 0x114c49c8026829f 0x146c2f7876082bb 0x2d9c34c8809179e 0x2da436e86eb0b82) (w 0x6bc0ff8aee83af 0x1174012814d03ae 0xc3c3a9825d0856 0x5742588009062e))) (q (q (w 0xc1c52383b90c3a 0x4242558319060a 0x53e0848949029e 0x21a20aec9710fc1) (w 0xc140a7831d0032 0x53e18c80070772 0x1eea0d7c1df05ed 0x2e0c2bf81eb061e)) (q (w 0x6ec17941d7860e 0x235c3c041dd8502 0x1ff436f86db0ef6 0xa2c24586910f72) (w 0x75c2bb859303ba 0x75e5c1842b061e 0x22ec3dc893d0bf1 0x164c0ee431b8f12)))) (q (q (q (w 0x1b6c145831b0aee 0x1e2445d87b90dbe 0x53c183830f03ae 0x291c18b810912c6) (w 0x18742248027060e 0x75e18c83b9060a 0xc6e39585470e01 0x2df41878b7117f9)) (q (w 0xc0c004830f1452 0xa2c3fd4303860e 0xc7400d81870502 0xc0c0ff8b8310a6) (w 0x183a181c009061e 0x9c1cf8303095e 0x1d8a181c42b061e 0x101c392436b880e))) (q (q (w 0xc5c5ce83028b07 0x53c1838a470212 0xc6418283b90c3a 0x1e3c3a5430383ae) (w 0x12d45df828b0ea2 0x173c0138b1d0382 0xc5c187830308a6 0x18740a78307148e)) (q (w 0xc6418283b907ea 0x113401341d783ae 0x15322c8c4490607 0x7c39945ef873e) (w 0x97c35387d88c1f 0x1ccc3a58b850dd2 0x2eb45fe874d16de 0x164430784af0ea6))))) (q (q (q (q (w 0x11ea12fc42b061e 0x1f840ae80a90b2a 0xee40038b8b07ea 0x94010845d060a) (w 0x291c084831704be 0x53c18c8305060e 0x6418e414f83ae 0x75c0a783650fc2)) (q (w 0xc1c52383b9000e 0x25241f78319060a 0xc641dc83050212 0x53e58d82848213) (w 0x1f1a084c3710211 0xebc5d3415d8542 0x15f41f286b283af 0x65e0cb85b484bf))) (q (q (w 0xee4013809107ed 0x1dc44648778860b 0xc3e00d8ae0860f 0x75218bc345004d) (w 0x6ba0eac5ff0c4e 0x14b456c41af8582 0x2a0a2cacb7b06cb 0x14b450346278826)) (q (w 0x1c0e2be82888dcb 0x1e3e15585091001 0x17c62bb85f10505 0x17c23cec81912b1) (w 0x10a22f8c5770d66 0xfdc31380bb06ce 0x24c1c586b30506 0x22c19f801c8f77)))) (q (q (q (w 0x1f0e1dc83f107de 0x2a3a3e3c0e5004d 0xd141fb47e1840e 0x114c3e2427b84f6) (w 0x1fee5d5838a868b 0x20063a884070e8d 0xa02429c1ff1679 0x2d820ccc29b0332)) (q (w 0x21a611782270496 0xa1a43ecbad0b85 0x2c8c1f9857d0996 0x24f658d88529177) (w 0x9ac2e18169123d 0xfc2135c6470dd6 0x8dc390491f8112 0x282c26c826a92c7))) (q (q (w 0x1b2440c88310522 0x25d602f800a84d7 0xc2e011844d0615 0x98e37482630f39) (w 0x22e23cec11b1519 0x20d440c8a8d152a 0x14841af499d90ee 0xd74053869c86bf)) (q (w 0x23245528a530322 0x2a3437388a11172 0x20d440c87bf0ffa 0x1a7636486cf0d8e) (w 0x29c1c189bb1439 0x22e43e9835d0322 0x1a544818a8d0dce 0x1ba435388190dd6)))))))) (q (q (q (q (q (q (q (w 0x13b424543838b82 0x28442d347d3862a 0x111c3c987a7081e 0xa5c54e4387870e) (w 0x103e3d68b22852f 0x20142df83870929 0x1b3c3df8aa51032 0x20d43e986c70ffa)) (q (w 0x289c24543878d92 0x232640c883509da 0x13cc1a1841306ed 0x26ee0bd801c9207) (w 0x125a1b0c3610915 0x1a02097c12f0a46 0x42448145238906 0xd442e2468189e6))) (q (q (w 0x7c39b435190aa 0xc541ad848a940f 0x3142ff86630756 0x12521adc46508c6) (w 0x1eea1d5c5210646 0x8144cf4521840e 0x23d41834663890a 0x1de428d83830b82)) (q (w 0x7945a143078ee2 0x15d41f848f58f5a 0x240a4cfca750116 0x47c00549038762) (w 0x2c6c513c1a70fc2 0x5ec0f187a314a7 0x1e3c26847a39206 0x161c005818317d6)))) (q (q (q (w 0xe2c591808b0af2 0x1e8c313801d055e 0x424481842b096e 0x5ec00d8a528f1f) (w 0x1e8e18781e3055e 0xc12529c08b07ed 0x120c1a58a490dca 0x2a0e3f08bf08dcb)) (q (w 0x2a3e04580bb050e 0xfdc54ac0930015 0x282426a8579153b 0x1b9454784290686) (w 0x13bc0134a8f8856 0x2c277c2070f76 0x2e404583f70692 0x10a41a18a9c8f77))) (q (q (w 0x60c0c08b8f0f76 0x1eee21586e5151e 0xfb42e182ab0511 0x15e426884d50a12) (w 0x60c5c74a8f8afa 0x1b943dd8b23151e 0x161c3d186c70ffa 0x1e3e25b842b0f1e)) (q (w 0x2822205c40b17a1 0x2cc23b47a38686 0x22c31388bb0167 0xfe414588ba8f77) (w 0x1d4426c85a30b4a 0x22c2c386c91032 0x10ac3c784f512d2 0x95407d82fa8f1f))))) (q (q (q (q (w 0x11bc58b856a9177 0x24d4453446f81e6 0xa2c17d8249151f 0x11bc0f183f90b4e) (w 0x3cc013446f83c6 0x161c23786c8953b 0x1e3c25b87510d0a 0x47c0bc81a688df)) (q (w 0x27b449a87e6823f 0x2b7404780270d0b 0x2b661dd83f11792 0x156c2968a9d08ed) (w 0x2c24289d71492 0x1b1c56c842b055e 0x12dc2c380170856 0x432237c46f0f1e))) (q (q (w 0x1e642c18a890272 0x142414585a717aa 0x12140bc89d7023e 0x1a144c4410d83c6) (w 0xeec1f88add011e 0xabc00b810d0016 0x1ff43648819061e 0x2d8c25b85870d8e)) (q (w 0x4363c7842b08de 0x1cda0bcc40b0e71 0x24140bc440b920a 0x13b4205843b087a) (w 0x14b40bf41798b46 0x11dc07b83d282ff 0xeec48f40f788e6 0x24241818487a7)))) (q (q (q (w 0x29240bf8026830b 0x224590417f890a 0x2261dd83f107de 0xe1c05f882f0bfd) (w 0x2324552817f0bea 0x206439c800b0752 0x1ff436787bf0d92 0x264363884b0d8e)) (q (w 0x240c313801d07a6 0x5fe0c281090856 0x169c2d1819302f1 0xea41c3826a82f3) (w 0x1b2440c876103de 0x2240058485080e 0x5fc0bc83f917aa 0x1b1c40c87bf0ffa))) (q (q (w 0x61421586c90d9e 0x1d442c3878f021a 0x3de31380f68113 0x20643a888010b45) (w 0x10ac07b85870d92 0x25a427a855f09b2 0x1a743a440898112 0x2242c387510e96)) (q (w 0xd6c3a340898e9e 0xec434040f79002 0x2c540ff8720821b 0x17d42ff8b1b0572) (w 0x206446483a9052e 0x2a9442a85c50556 0x1b3c36387bf0ffa 0x5e608685870d92)))))) (q (q (q (q (q (w 0x1a34552885501ed 0x1b4441a87bf0ffa 0x161c36486cf0d8e 0x3de3a8855102f2) (w 0x1ff428f829706a1 0x1b2436388191192 0x1d020bcc7330b0e 0x3dc3a48179115a)) (q (w 0x3de3a780890e92 0x2ad20bccb1b1629 0xe0c5d4417f8402 0x9ae3a5851b0b82) (w 0x1d44135899d0ed9 0x9ae1ea808901ee 0x3dc13583070f09 0x289a044c3d50112))) (q (q (w 0x103c15081e302f6 0x1cca07bc4f10dca 0x10ac07b86c71096 0x34c01340f78b0e) (w 0xf8c0cb84d483c7 0x1eb407b85790aea 0x10dc3a3419789e2 0xa860f7873684d7)) (q (w 0x13c40cb8b9f01ed 0x105408689f281ef 0x15cc52483b2832f 0x12da183c88d1386) (w 0xc1a07bc08901ee 0x10543d6841909e2 0x65c5ab43078a12 0x3de04484f101ee)))) (q (q (q (w 0x1b1c3fe83070b81 0x82c43d41978b0e 0x133c1b1880c860f 0x79c2b985b90ad6) (w 0x1ff42e08509111a 0x13c40cb85870d8e 0x1d3c07b8089096e 0x65e4a9874a81ef)) (q (w 0x1ff43a4836384d6 0xe0e20a85870d8e 0xe0c4cf885117b9 0x1cca044c08901ee) (w 0x2260448383915a 0x1b1c3fe81970e91 0x3dc04485870856 0xb0417b40898e9e))) (q (q (w 0x155c1d040f79636 0xfbc46a83f2832f 0xcec0cb8376870f 0x105451283f0832f) (w 0x7160e2828287a7 0x16e42af83d310a1 0x7b45f043d3882a 0x103e07289ca87c7)) (q (w 0x2ce2af80b310a1 0x1fc2237c205050d 0x15d41e944b7824e 0x288c39843d3919e) (w 0x157e2b985948a3f 0xa0a044c0890ea5 0x165614f82c1177e 0x1d92208c6830821))))) (q (q (q (q (w 0x2242594681835a 0x1a0e33487008113 0x186a342c17b0fc1 0x5608c80150822) (w 0x104624681190915 0xf2a34ec0410231 0x4cc24b40ef81de 0x125c0d585548267)) (q (w 0x6ae3df86b50a2a 0x174a291c3b90a45 0xa222e9c2cf08aa 0x291a372c4d10af6) (w 0x2a3c7c4830696 0x20be16b87f18cc6 0x11da42ac25505f1 0x2326225841701f2))) (q (q (w 0x173a1dec3bd091d 0x235629b82db85b6 0x13021b5c36b0ef5 0x5a432e84bf143e) (w 0x29c0c882810bea 0x137c546835d0516 0x130645086e71172 0x1d0232ec2d5164d)) (q (w 0x2b242e846e79096 0x2cfa45cc5d51143 0x11540138903859a 0x22445cc3451172) (w 0x1d0435c872e8113 0x247e4b48a488d73 0x200e0fa82911005 0x20d440c86a70981)))) (q (q (q (w 0x26261b383f68983 0x2c290c3bb0a41 0x215c5a0499d85b2 0x272e0f082f0933f) (w 0x175a4ebc2cd1591 0xfe435645d781ba 0x1cd439546ad9706 0x35c0708074943f)) (q (w 0x289e1908134944b 0xe1a523c3490d55 0x73456440a98152 0x22604484b29493) (w 0x268a259c3490cf9 0xfba4d1c7511002 0x152a54ec6271616 0xd82552c0230042))) (q (q (w 0x2b0c2e8436186ba 0xfca55ac3ef0732 0x105455a4ac98732 0x2b245614ab58b9a) (w 0xeec46785d114ca 0x17345528ab50aea 0xe641a64ab5882a 0x2b662038ae89593)) (q (w 0x174a34ec0490d39 0x275c2e845d3954a 0x146c3a94ae1868a 0xb24013451b8e96) (w 0x105c0264b15858e 0x1d403b847500be 0x12c400880fb079e 0x3845ef4475849a))))))) (q (q (q (q (q (q (w 0xf3c03a84790062 0x12c4008825901f6 0x24141de82129643 0x18ac0f782910236) (w 0x1c3442586910dae 0xef639980890962 0x2c82094c3cf0251 0xef43a8447588ea)) (q (w 0x2c9e0d6874c877b 0xe1a59ecb750e85 0x6c1a18413153a 0x2c9c3a94a9d8032) (w 0x2d36033803a9697 0x2d4e5d6850b0ef9 0x1d425abc1e905f1 0xdd42834b4b9696))) (q (q (w 0x2d2e1de8b4a96b3 0x2ba25b0c8a30e09 0x14443c44b65926a 0x220c5a54b678f02) (w 0x17ec36e89a296d3 0x17ec49249a39596 0xe4c464838707f2 0x24d44d188a10732)) (q (w 0x174416782cd16d2 0x2d2c2e6874d09ce 0xef63a88733077a 0x96437c80230061) (w 0x1bca464c3cf01f6 0x1d22492c233047e 0x8cc39343bd877a 0x1afe38986bf1106)))) (q (q (q (w 0x25224d1cb77070d 0x183c1e984150166 0x2ce1de8089096a 0x22405984b10e99) (w 0xf4e2c0807a8167 0x273a5a5c01f0e71 0x2d4c3a9873304d6 0xef42a8858100f6)) (q (w 0x2ce05987490112 0xef42c0888d0969 0x2bf41c3426b8112 0x276440687c906de) (w 0x25241b7c8cf082a 0x16040598387882a 0x268a059c089077a 0x268e2e88949128e))) (q (q (w 0x2232477c8ef0b35 0x1aec3a4488d8b02 0xbec0388161024e 0x1eb42d881e10346) (w 0x2b0c1e883991346 0x95c03d89350b36 0x14242c0888313be 0x2cc1de85d10b9a)) (q (w 0x1ee044826b0962 0x2ce20a836f0b65 0x2241de858100f6 0x226019807280f7) (w 0x1c6c5b1823315a1 0x1e245d989350e5e 0x2b9431986f484d7 0x15ba1b7c935003e))))) (q (q (q (q (w 0x2d417d43bd86da 0xdd41de46bb8176 0xef435d8428877b 0x268e12c836e8d77) (w 0x2b0e35d81e70c1d 0x8c412b824d1345 0x268e1fc807b1586 0xaac3908931049d)) (q (w 0x221c321826d1296 0xa4448281e70dae 0x1ccc03c801f03de 0x93e2bb87510ea6) (w 0xbe432182ab04d9 0xa4448281e70dae 0x2d22136c01f03de 0x142417c897103ca))) (q (q (w 0x254c2e082ab0e76 0x9b421b818f0b8a 0x9b603c85730aa2 0x1d0c38381ef13d5) (w 0x2d82136c7a904da 0x93c13687410cde 0xfc41f788010b32 0x1ec4d185990aea)) (q (w 0x23ec37488dc849f 0x2d7c0f781e7114e 0x1dcc3ba8bbb1696 0x93e03d824f0e72) (w 0x17ec36e88010815 0x93e12787690542 0x9ae135840706dd 0x20e434782b11559)))) (q (q (q (w 0x1cdc3b587110e4a 0x9645a5826b0ed2 0x93c1188257049a 0x9ae0d0801c849f) (w 0x139c136c1ef15b1 0xdbe59e8b270f06 0xa4411a8047109d 0x24d439587011682)) (q (w 0xdbe127836e8817 0x2d9c3c48b63139d 0xdbe127836f0e82 0x1dbc273826d0e71) (w 0x9b61b7824f0ee6 0x1da43b086810ed5 0x93e127826d06df 0x93a136c3451141))) (q (q (w 0xe64524466f95c2 0x190c42c807907ee 0x15d42e882ab0b9a 0x2f92340c07b0b32) (w 0x1b5c2d385a509ce 0x93c33782910d02 0x2b7c56c87368d03 0x220c49a866f0d02)) (q (w 0xa4444e4681849e 0x2b8c4d281310de2 0x1b74317863b0d7e 0x2b9c49a840b10ae) (w 0x139c40187108263 0x4c45f284070b06 0x8c412b825915ce 0xaac441866f0d02)))))) (q (q (q (q (q (w 0x4c63a8824f0ba2 0x48c17d81a312ad 0x5940b381031626 0x122410941a383ce) (w 0x1b5c31588b31416 0xa440f787e70cce 0xf3c109c6f7008e 0x1ccc098807b0b3e)) (q (w 0x18e43db87208263 0xa3c386424f914e 0x1f4c57187ed055a 0x18ac339869f049e) (w 0x1f9c45386f70d22 0x96449a87490e66 0x4c4118824d04ae 0xf3c12c859e8263))) (q (q (w 0x4c60988750849f 0x1672147c25b0b3d 0xf3c14742ad879e 0x102e3cc8724851f) (w 0x16642cec25907a1 0x1ec31dc5970c57 0xe1a03dc1310b02 0x1ee098807b0b02)) (q (w 0x1c9a098c3690a05 0x2d742484387978e 0x4dc24b44918e02 0x176428a81328cdf) (w 0x4ce3d385f50f26 0x25da2ecc1a514ed 0x9d45e5468181a6 0x1afe1a98a1c8d1f)))) (q (q (q (w 0xca23a0c0251619 0x15e45e047b78736 0x200624289928fa7 0x270a401c48111a1) (w 0x124c5a9484f89fa 0x20be2a0882e90af 0x50a44ec3fb11b5 0x16c453441438772)) (q (w 0x77616081dc8b63 0xc42459cb21049d 0x5c3dd43118646 0x16560ed85948f77) (w 0x215a277c09309dd 0x16c44bd48578aa2 0x98e26e82628b63 0x274a460c4eb1181))) (q (q (w 0x26d446087a7138e 0x236e28889ce91a3 0x24b246ec07b0e9d 0x91c3a348fb8642) (w 0x151c416867092a7 0x255e4a98750905b 0x1c424bbc733111a 0x23844d7872513da)) (q (w 0x14412386fb004e 0x15c433986350796 0x264e0f78291114e 0x1cbc1e5824d0a01) (w 0x177c453889f0ce6 0x264c4eb87050b9e 0xdc532450183de 0xda43e9803787ea))))) (q (q (q (q (w 0x203415285d9024a 0x70417c82f704ae 0xf4c2c082cd0b9e 0x266c013899393be) (w 0x10ac280858113b2 0x1d42280c45508a6 0x25643b1499b848e 0x1f9c2e786d70a82)) (q (w 0x1da40138291059a 0x25660f7899b0eca 0x584087884b1195 0x76c2e780710bbe) (w 0x277c26c82cd1326 0x9c12c85810b36 0x9644ac8a4b096a 0x25dc22984550a02))) (q (q (w 0x2ff43a940718e66 0xf4c2fd86eb0856 0x1c44bb81ef12ae 0x159a038c8dd0e66) (w 0x18a20b0c56d127e 0x79c4be845d01ca 0x68c530450184ae 0xb1c05841a384ae)) (q (w 0x17c013804d03be 0x44018807700ea 0x3ec12c83cf0962 0x84e10980b1849e) (w 0x103427383510f05 0x241414b8a0b0752 0x1f9c45386d70dd2 0x112c215821303de)))) (q (q (q (w 0x1c43a8844d0892 0x49c0e7421391ba 0x211c38681690556 0x9c4c087d90b92) (w 0x1aa4374874b0ea6 0x17e445388570f7e 0xf4c44684250e9a 0x113421581ef0426)) (q (w 0x2374038844b0892 0xcda038c7490e66 0x1d3a0e7ca7f09c2 0x80c031421380e2) (w 0xd4609a87a4866f 0x10360f58aef1269 0x1cba212c3cf0061 0x7b457448579772))) (q (q (w 0x294c48f48cb880e 0x82c24648dd8692 0x1a7634e820c923f 0xd6a49fc4831535) (w 0x1f9c15b868b0d22 0x10dc18881ed0bf6 0x2b5c11743119082 0x16d21adc1ff0452)) (q (w 0x106420d8b1910a2 0xc3c5ac495794ea 0x2d6413e84d292b3 0x2e445cc83f7061e) (w 0x29141a4853f0fb6 0xd2c26b427d88a6 0x15040c0882f0906 0x25de1a58304905f)))))))))) (q (q (q (q (q (w 0x2fac0108455133a 0x24c51b49938122 0x264a417c82f040e 0x9f4417802705b2) (w 0x20d440288d084fb 0x10240768464905f 0x23460f685fa81db 0x264e22a82d90ba1)) (q (w 0x17d4006811702a9 0xc8424a400d8be6 0x5560ff8226822f 0xa1224ac6b3030d) (w 0x2e3437845f387ce 0x2d643e6499b978a 0x2eb42e345078a0e 0x7dc51747cd886e))) (q (q (w 0x19ac2fd83bf03f2 0x7e61268aba83ef 0x2ff22cec59d0b2d 0x1b742d18ba5086e) (w 0xf04333866b0ffa 0x6e415d499d880e 0x11944618841018a 0x206434586eb0b4e)) (q (w 0x10dc0ba867310ca 0x231c45149a3880e 0x17c48e87070516 0x208c15f817f0016) (w 0x10e414a8132918f 0xf2c4ea861b0b56 0x1f7c43088090dbe 0x23e434886990f72)))) (q (q (q (w 0xc8419188c70e3a 0x1dd43c184e7079a 0x144093834f1346 0x208c0aa893f02f2) (w 0x85c15f81ff049a 0xf361e9836f080e 0x6b40c7c18f0621 0x2b62188c4071772)) (q (w 0x1dbc39381ed09ce 0xf343a983118622 0xdbc3a885850426 0xd3c4d143cd87a6) (w 0x934411817900a2 0xdbc1888217057e 0xf342bb875307a6 0xf4c2c282130ea2))) (q (q (w 0x161410983d304fa 0x10dc41e87cc84fb 0xbec15580e90623 0x22dc1fc829f05e6) (w 0x266c248434f8b02 0x2194350892713b6 0x1f3418886eb0cd6 0xc4612c8257086e)) (q (w 0xc443758865070d 0x9642d882ab0f9a 0xfe421b834f04ae 0x9f43a98581116e) (w 0x277c3d6819f1686 0x16042c28213116e 0x1a5448f43118e8e 0x267420385a30dba))))) (q (q (q (w 0x2e0c1b7875115b2 0x16c2188c27d0622 0xa7c45b8419165a 0x1c821a7c2c50b02) (w 0x1d1c5c187511196 0x114c2ef81f9069e 0xb142e885d30b9e 0x1614109827d0622)) (q (w 0x2c02f83d083f3 0x93411487ef127e 0xafc0bc84f30f46 0x9f62c2821303fe) (w 0x2c5c2588501142d 0x9f42b98b491472 0x6400d84f30f46 0x7fc126815502f2))) (w 0x662c28213057e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,224854557343762),(6,960730933800263903054664007704),(10,6896326303388851145446116116701212),(12,628948804481633306214187884727),(15,139653010489403),(20,188022796754963),(22,188022796804115),(24,65288783480752204265234568),(25,1269909),(27,40546200524806105686418821323448336542),(28,628946083992472078805246124090),(33,11363757330147246841881),(42,93696436745360302324047897),(56,1121522765750812792),(61,1121522765952409786),(62,8458611584122769138611236817305618),(64,15034097867),(68,6789122480287914311816),(74,67103463608383188885553298),(77,3137595),(79,7017946483096804039786753329315858),(80,2877899259225504415765),(81,1891580569482674205),(84,549711876443371380334719647899),(85,25703464982),(88,9187564039926436839577),(89,9335151503316069605562),(98,210015244001311),(99,855785096552529943),(101,856739739850376759401481732117),(103,115463853326510728799469599),(106,103365905473687),(115,549702808134476043133176184978),(118,1585320401456832537),(119,7140254965627992685189982752833560),(123,918837140133372064),(132,129758010237125),(133,103915862737067),(134,8892389117548641870029),(136,3992318001811002084079546990054010034137038866),(138,169328549060628),(139,196819964190787),(140,37935634415634),(143,71335294173751263377039523),(148,1121530462734835865),(149,31132717844412317951049746),(151,1612358492499599401),(152,1080994218401947820),(153,59485244978699422901676454855594704914),(154,3800380596242677555223),(161,66196474077746041871122582),(167,918838790138970266),(170,855786745887121574),(172,8597038523444263968928),(173,1040455772025512107),(174,9334908288042316177562),(176,8892402627797700952240),(186,188025011970070),(188,8670956115124821647538),(191,855785096552456355),(194,8707921669112951423148),(199,38388006963242693309464631),(203,40047719724170117953834380880804102340),(204,1067457577842262189),(209,9187564043776002695304),(213,1914091971288031279),(214,69827377897575),(215,1085470876840091808),(217,106398090135934631783112725),(219,999920078253867035),(226,6936818042713390014618),(228,113262516822174),(231,7343113789570425462046987337187394),(233,2804125800877313556508),(234,4132421980222996709406),(235,72846562295390820097409222),(238,846779546632339631),(241,113261375922331),(251,231473840619575),(252,1121528264047460571),(263,66524480421913),(265,126458535559288),(274,1004406083547447455),(285,66524413354025),(286,819747501359702073),(290,34155733437280435375947804),(291,8389402683),(295,136904768757913),(303,8154447284909244899501),(304,3137586),(305,14130768972544727670843),(309,112162870960284),(310,1148550411030585518),(313,102266125508775),(317,549711573879897606298606723251),(319,1062952328142102692),(327,1121523865664954521),(331,25502392349),(336,123157785346099),(342,9187577554574884921497),(343,1058467972988494019),(345,1720444884227678255),(346,1720444883153936415),(349,37781736051816680814657566),(350,218257487577106),(365,140203705950383),(366,9408668240539762811033),(367,1144028117624897718),(382,188022797148227),(385,1013432526403387566),(386,67103463590368790980288686),(387,66525017301029),(389,70730462473201304254800026),(391,138553499295917),(395,986399931912011934),(397,8855256894083166879804),(411,824257148703932567),(418,140203907571919),(424,886399224230803535522804719639),(428,3416099),(429,616563659809352239834249511062),(431,881451695461604599521620508700),(432,23891517517),(433,1720503715549405287),(434,9039990092833245061295),(437,1135035763991068765),(440,1810629),(441,139104597401820),(445,8120582185),(447,1657386792527847503),(448,27717001295),(449,1523833),(451,12618608874397388030046),(452,574474002033256276653447127206),(453,999920078253678739),(467,1099002568590680211),(468,25502392365),(469,196821105041487),(470,71334925383002021839847620),(478,1085495068377850032),(483,102770058352535825610588180),(489,139104932946139),(494,990912328639176863),(497,572015983460802601),(511,22817759309),(517,115460680734267066616119355),(518,1121500773303500851),(519,122608164405407),(520,195720317730834),(527,1139544862318403771),(528,138553499295962),(530,616562148430694262019672187016),(538,188022998556742),(546,1085496718383702214),(555,139653010940122),(557,139653010940079),(560,1148547113099509926),(567,846779545692692634),(570,75264524651116617264750745),(579,138554573168874),(586,579413369261873683508621492378),(588,9335124487216131555484),(601,8781708649257691111597),(603,752167665607172152),(608,126037527299844096335372378),(624,23891632205),(625,23891632173),(631,5111716931694100839933007115747475),(639,71939757254703061325463722),(640,76775977109572728529871017),(643,76171182140350540895584410),(649,1711436585126076507),(653,139653681111143),(655,229265221533822),(656,9298158932676165722259),(657,1058466322244468931),(658,33854018603831621241389086),(675,51681073487897),(676,131952670662715),(687,9039990093386020774063),(696,3538994),(705,1008906380478488630),(712,123710025195694),(714,9335061410429848117417),(718,1121530463204933817),(726,76473598080719780161757392),(728,9335174019113035456680),(745,9408920470160737525919),(746,140203907596463),(747,1148548761762652315),(748,15906611389),(749,9039945032097489870998),(750,216058464321554),(751,131405465313438),(752,4575134837390646280220),(753,69520245219352135603650710),(754,224855362748446),(755,572025879401340998),(756,28253585428),(757,3481897),(758,23019331640),(759,9372026984762365960366),(760,9039904515644231999642),(761,66801232121947737264971946),(762,213310356422684),(763,1013414382380908701),(764,3473458),(765,3448882),(766,3506226),(767,213860246470686),(768,2878034374362090684444),(769,217708537167902),(770,3514711),(771,1117024664687444036),(772,7010609525906390458528),(773,1121530463204597913),(775,139653010636968),(776,23576045938027306682605586),(777,3350807),(778,3186971),(779,3219739),(780,155585324933138),(781,22817767443),(782,990912328639266975),(784,4685981960860928294960),(785,8080529691030267969683),(786,3219755),(787,123709890977964),(788,1004407182857732255),(789,1121530463204933849),(790,3416373),(791,3449141),(792,563009331210444826),(793,414361955399401497),(794,3547445),(795,3383607),(797,136905574121696),(798,1400689309207945241),(799,3547447),(800,195721458720809),(801,3383611),(802,3121211),(804,1715923141249425482),(806,7748737179928536990979777939341403),(807,8781695141208057569449),(808,855787295844130979),(809,139100771770522),(810,3383643),(812,3252551),(814,1148550408681480350),(815,3219787),(817,1071985916682657955),(818,139104060137651),(820,8120926233),(821,3449173),(823,1612349146650828847),(824,51683220971545),(826,1148521271623344298),(828,3514715),(829,3416411),(830,1071985919098699949),(832,119857573224594),(833,1080947481573720156),(834,8670956106328527184019),(835,1044962122311155878),(838,3514721),(839,103915862605979),(841,8121057321),(842,3449189),(843,2924885),(845,69827377963105),(846,11363505130768479698965),(849,60480052510790),(850,22818824212),(851,3416427),(852,3481963),(853,76171182144862937689981130),(854,9298240005717875466361),(855,68010268694084402667577494),(856,4464621033075992297528),(857,855786745484386458),(858,3481969),(859,170428463505433),(860,1697995610467516540),(861,76171219011323439695200432),(862,108314378879131),(863,1486237360290619461),(864,8781713157805590323373),(865,72544330885527005354639528),(866,1071984270166769859),(869,572023679236948024),(870,122605748281490),(873,108208232837426736717086790),(874,1720444882952609847),(876,589330793994077820207731531930),(877,1711499815500619836),(881,8892389116999288766630),(882,71939794188723605390835866),(883,227066064093308),(892,8855450587357031022752),(897,950363987530563738),(922,27984879671),(928,932356736383549611),(938,123159933067357),(939,1720444883556851791),(943,186923487027225),(965,1085497266528575663),(966,8120631346),(967,1062978719441445059),(968,68727597834337),(969,215509513912350),(970,3800349060048760324114),(971,68312389428000567644946627),(972,1720444884026351671),(973,139104127639708),(974,195721459228713),(975,2547762),(976,2804202360970796040210),(978,1612350796187099174),(979,216059135492124),(980,123156108107928),(981,1139541013624758459),(982,139103053766828),(983,6308642838),(984,195720653922372),(985,5172640918833043056620468260135066),(986,93695551328666912121307177),(987,14966907074),(988,3481957),(989,586854611315207362463256764573),(990,1040435979809603753),(991,3481959),(992,9187491959788853690504),(993,8191345281054673428652),(994,140203907596495),(995,122609372487854),(996,139104597156043),(997,9335043397681277264042),(999,130305752391836),(1000,131404995747998),(1001,1076480721626194084),(1002,1085496718316355754),(1003,1121523314097201315),(1004,1630365194897940522),(1005,1071985917487964323),(1006,136905574064281),(1007,3383655),(1008,986391685037899923),(1009,1121530463808970968),(1010,1765480878152605755),(1011,3383346),(1012,2531378),(1013,3137879),(1014,196835533447247),(1015,136905573990583),(1016,8781708631663558746258),(1017,136905574121655),(1018,139104932921527),(1019,8120729636),(1020,1711436584387829820),(1021,8117553783566612283539),(1022,3383679),(1023,572023680713711713),(1024,8892402629444485013660),(1025,1071983718196240547),(1026,3416405),(1027,414364154825424916),(1029,25703686200),(1030,16980213949),(1031,66526628053048),(1032,8670969634171383210138),(1033,66524480462884),(1034,1720444883154198590),(1035,1612349146650828841),(1036,3416445),(1037,3121529),(1038,140203907670206),(1039,136905574195369),(1040,136905574113449),(1041,102816686727318),(1042,1085471976150343840),(1043,2940978),(1044,115461271264297046370148446),(1045,195721459277860),(1046,1139544852452007961),(1047,229274549100641),(1048,3449209),(1049,9335151512109880639664),(1050,3416421),(1051,572023680512278584),(1052,8486511180289757937703),(1053,210015244394575),(1055,140203236507855),(1056,210015244525630),(1057,1148521271623344282),(1058,8781695141208057634985),(1059,1612358493171146790),(1060,1099002567986733239),(1061,3383355),(1062,3121493),(1063,1139543212849496237),(1064,139104396091548),(1065,103366643867802),(1066,855780697566347417),(1067,9298239977124264730678),(1068,1414199006632304666),(1069,208915598811195),(1070,2877975834164675854366),(1071,138554371817629),(1072,3383639),(1073,51683221094420),(1074,3449175),(1075,544966344593186836),(1076,544759813427531612228049748114),(1077,230905831325788),(1078,210564866080828),(1079,8120926276),(1080,1585320401323122720),(1081,3448953),(1082,69827109306430),(1083,3407993),(1084,68727060791364),(1085,8120729620),(1086,14094393464882962882622),(1087,1085471976418902185),(1088,227065191194718),(1089,17114579127),(1090,3121202),(1091,1085495067438309552),(1092,139104597410011),(1093,139104597278877),(1094,139104932995291),(1095,8892375605649106927791),(1096,1067481769648562348),(1097,855784546461098150),(1098,1085495069048692899),(1099,70126220762173494508462216),(1100,71939757146614470708412578),(1101,32342123319906909152313362),(1102,193520556793936),(1103,51681006379033),(1104,140202632396974),(1105,22817767449),(1106,25233924121),(1107,3416114),(1108,3416123),(1109,139104597401825),(1110,991291),(1111,3088434),(1112,17114710199),(1113,9187564039927510778009),(1114,1099007515789025443),(1115,139104597278907),(1116,17114734811),(1117,1013413282063917209),(1118,13208440772759499759657),(1119,1607853793696514108),(1120,23891681325),(1121,210015244632161),(1122,1720444884228071521),(1124,75264487721598020874346632),(1126,70730351788226115544768659),(1127,1139544861244612796),(1128,3448887),(1129,8121057316),(1130,140203907276975),(1131,1720444884228071518),(1132,16712114300),(1133,572019281996005435),(1134,596758131666383892810003243195),(1135,572007736318287897),(1136,188022797033497),(1137,66526627954708),(1138,23892697124),(1139,66526963785750),(1140,1663175),(1141,1387141674337378324),(1142,12655038424156780027926),(1143,616567892304085964603733999752),(1144,8120655927),(1145,12986944728738600034325),(1146,9335137990317962649783),(1147,1387139474911428633),(1149,56631157612594),(1150,4612122919274463854624),(1151,572023680713678942),(1152,563016481123303480),(1153,17114734767),(1154,208915598639163),(1155,1121500773102256288),(1156,195720653922345),(1157,1711436585461702748),(1158,572023680311025758),(1159,2877899259225504448536),(1160,767553957074780194301421215794),(1161,69826371108934),(1162,8781695141208057520291),(1163,1121528264248836281),(1164,207266465562715),(1165,581901641568073349944506171554),(1168,8117553791813754970268),(1169,855786745819873430),(1170,100065759141929),(1172,195720653414436),(1173,9187518980837935972488),(1174,6308806706),(1175,1139543212782231701),(1176,100617260621977),(1177,8892402629996522873008),(1178,12483739699),(1179,17114685615),(1180,140203907309743),(1181,6174572594),(1182,112162736890010),(1184,1040435979809480854),(1185,139103322218668),(1186,210015244181535),(1187,131957302050973),(1188,139104932954332),(1189,11585127268431583174682),(1190,8523251547150365376681),(1191,1058450378654703779),(1192,572023680512303195),(1193,15033409595),(1194,1085498367650930864),(1195,1139544862318354619),(1196,1135039063399334109),(1197,188025011920966),(1198,1080995314088116392),(1199,1720444883153903647),(1200,11437481256048577101871),(1201,12214804537),(1202,1067481766225600674),(1203,9335110951675620638893),(1204,132507057873052),(1205,8892344075504718553248),(1206,77076621914775524683792534),(1207,8154316667875466035357),(1208,104465953955995),(1209,1860056472676556894),(1210,873798943896707223),(1211,71032583243129772234465454),(1212,1062978720179642575),(1213,139104932954299),(1214,1085495068512084144),(1215,1139544862318485692),(1216,62129588027433),(1217,210015244476478),(1218,1139544861244612795),(1219,9335151512109813530800),(1220,8191349784655307579546),(1221,127006143865001),(1222,310772565826306066),(1223,8670987650768714547362),(1224,8892402629447102578844),(1225,140202430914719),(1226,127008828309650),(1227,1071983718196175011),(1228,8818561578617231671459),(1231,1711499812279394396),(1232,9150593986731625611357),(1233,4686035998007062085654),(1235,139653010899039),(1236,100066833408057),(1237,8120655928),(1238,991282),(1239,1387141673934725145),(1240,15504007314),(1241,139650460008569),(1242,22817808461),(1243,1008927827197264061),(1244,2804103275731411501080),(1245,1058458075168858268),(1246,1715924790651093017),(1247,16711622710),(1248,562999985160257561),(1249,1085498367919390893),(1250,1121530463808970935),(1252,136904768422067),(1253,7010609525906256240800),(1254,169328750559261),(1256,7248166953),(1257,22817767453),(1258,22817808413),(1259,17114448063),(1260,139104597270685),(1261,1531360774919520310),(1262,1071986469458731178),(1263,139104932954331),(1264,17114579131),(1265,140203505017022),(1266,14094897809208430526543),(1267,66526627954707),(1268,841828546043083506961709498388),(1269,6174425113),(1270,100617059377302),(1271,30789681315860),(1272,8855491120847215517792),(1273,139104060408012),(1274,1720444884228071486),(1275,139103322218685),(1276,9335137999664885547210),(1277,230905831325756),(1278,22953058326),(1279,140203907621071),(1280,1004406083547381919),(1281,12013477944),(1282,140203907670199),(1283,1144037463138041952),(1284,1062978718233223331),(1285,208915598770235),(1286,140202833830075),(1287,1720444884227989583),(1288,22817513501),(1289,1139515171880190122),(1290,17114603679),(1292,188022797033503),(1293,8120631351),(1295,1878132998223560763),(1296,991287),(1297,3416119),(1298,7969853728537095381128),(1299,3800380598991456624663),(1300,5050909321196418182810300444950690),(1301,589329584920792334980951113890),(1302,186925366124612),(1304,9187577554024525136041),(1305,140200484659371),(1306,1008927823371681944),(1308,71335294362929935181734050),(1309,8670825501388973662362),(1310,186925366075412),(1311,208915598630972),(1312,3416083),(1313,1148548761762881719),(1315,623994324130717185557332091084),(1318,188022998654998),(1319,140203705983159),(1320,188025011920918),(1322,140203706294491),(1323,188022998655046),(1324,1720444884228071515),(1325,10403119255),(1326,8892393622248183578826),(1327,1062978720179380399),(1328,136905372663977),(1329,855784545857093782),(1331,210015244632155),(1333,66526762287160),(1334,6308806711),(1335,17114652847),(1336,17114579103),(1337,1085494518957334697),(1340,76775645059173299799933110),(1341,13020651699),(1342,123156577640507),(1343,1630365194897940554),(1344,57430913249739798144680103),(1345,8080547705979137319082),(1346,1711436585461702753),(1347,208915598770267),(1348,13020618931),(1349,1022421581300048022),(1350,195721459228708),(1351,27985920182),(1352,1139544862318485724),(1353,66528037658660),(1354,986394983572717723),(1355,855786744947359891),(1356,1720444884227645487),(1358,71032693937112161206247610),(1359,1720563082667474975),(1360,8120926285),(1361,4686036005154961473596),(1362,1080995317913796767),(1363,1148518522240180390),(1364,13826056355),(1365,13826089159),(1367,17114710203),(1368,140203907702971),(1369,10940022933),(1370,5172640919135237649581518840619194),(1371,8781713157805590405283),(1372,1720444883556900943),(1373,1148520721666203814),(1374,12618716999269472804886),(1375,140202833862847),(1376,1013431976446263449),(1378,1121500773437800601),(1379,1121500773437669529),(1380,1076488967493869762),(1381,17114685662),(1382,140203504623791),(1383,140203504943311),(1384,3800452651637759467570),(1385,140203907596479),(1386,569509848947590641309227212954),(1388,68726725287986),(1389,9298167941526634250437),(1390,102265051635863),(1396,68726725247026),(1397,1053963822665654466),(1398,129207314768071),(1400,8376949636931952490052127688450078),(1401,9039976580387847266495),(1402,572017632124321842),(1403,855784546461147305),(1404,1103504516601798815),(1405,75264672225069206941171920),(1407,1085470876638748832),(1408,210019539738715),(1409,1148544913472209071),(1410,107212988154007),(1411,109413152260247),(1412,9187550532427431878822),(1413,71032693923596414051778719),(1415,71939794188730202729169068),(1416,140202699612334),(1417,12684927138),(1418,13825990839),(1419,132507192090782),(1420,139101912670395),(1421,13691756731),(1422,140203236245679),(1423,1139547610090717362),(1425,71032583247640519694049452),(1426,1040432131183288470),(1427,131949919182951),(1428,17114710175),(1429,102816619372694),(1430,9187473956387943841961),(1431,1080961228892078247),(1432,7969822194543677874326),(1433,14027382978),(1434,1878069771338784859),(1435,132507192058014),(1436,131407411994782),(1437,11438116332871779057726),(1439,140203907334319),(1442,828762948562706592),(1443,842270998262964375),(1446,519989829192404724739403317395),(1447,1139544861982818491),(1448,102816351060133),(1450,1117024660258422892),(1451,72542559768383760603873440),(1452,1135039063399309484),(1453,1099005316765728931),(1454,1144046261780742239),(1457,1144052858850607199),(1458,837769594638532700),(1461,8707921672961711890605),(1462,9408830389920309264538),(1467,990912328102305951),(1471,113262516986014),(1472,9298212981914779746415),(1473,138554573144173),(1475,8523323606392395554974),(1480,14698569890),(1481,8707723493685574607012),(1488,12618410716013783662650),(1489,120410684539026),(1495,1085498367919390895),(1497,9297996782744386895935),(1499,855787295642869929),(1501,1135033564967780445),(1502,71939609590682877617750162),(1505,108207494967686874387972134),(1510,1008908579635978298),(1513,1144050659827318879),(1514,1135030263882686522),(1515,106663500800151),(1516,8855491099959246184554),(1517,1080966176425631856),(1518,139104060407995),(1521,9408848385625510125724),(1522,1135039062526001245),(1523,8523251547150365376687),(1524,67405695067783848804106410),(1525,1058450378587398298),(1526,1134999473396588652),(1529,1040455773703495846),(1532,8080529691030267969695),(1534,14094393464882962882654),(1536,8633895965198249607228),(1537,76171182081783400881848414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2190742,get4 s2190742 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2190742 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101c390818f0ea5 0x22340c7c7510aa2 0x75213ec1f90032 0x54c11083ab0572) (w 0x8cc097c12f0c82 0x207c38888390236 0x187c31c869f0d22 0x1c940f688a70fce)) (q (w 0x154413e876b0ed2 0x54e0fc8019111a 0x210410c89610a49 0x5d44f288c312be) (w 0x18e433986890dd2 0x2eec39381ed114e 0x15ba0eac7610eea 0x2c8c00d84f50766))) (q (q (w 0x95c28086bb11ba 0x86644681e70962 0x12ec00c818f03a9 0x9f60fc8551111a) (w 0x18e434f87b9025d 0x8cc45385f90c3e 0x1c4441c81ed0236 0x9f43b587690e4a)) (q (w 0x54c2b985750432 0x223425d801903aa 0x161410981f90aa2 0x19dc3df84968033) (w 0x22343c48abd1702 0x1440aa81270032 0x7fc15f824d0452 0x4be0fc85850426)))) (q (q (q (w 0x268c33988051369 0x4bc3a9815382ea 0x9341148051042e 0x161410981ff057e) (w 0x63c3a3412f8e8e 0x4be0fc888d025e 0x54c4ed82bf018d 0x7ac0f6866b0e4e)) (q (w 0x137c2d18ad90dba 0x1dd43b687731776 0x84c00c812f0ec2 0x660fc888d0b0a) (w 0x240c1a28993004d 0x7e42c282130032 0x31e2ba85988033 0x141a097c5f316d5))) (q (q (w 0x6840924153834a 0x63e05b804e82eb 0x75639484db0e55 0x7e61fb8aeb07e1) (w 0x169c2d284df06d5 0x7160e282868433 0x9f62c085b1116d 0xc140c38367029d)) (q (w 0x8c01080910016 0xc4611a88f68573 0x1cc436981ed104d 0xa940988036869f) (w 0x278403d40378b6e 0x84011897680f7 0x14845f5800a86df 0x1c9a1d5c36f0122))))) (q (q (q (q (w 0x2c8a1d9c73110ae 0x6b438043cd8c4e 0x2c9c3a444918dfa 0x15be3a887530a4b) (w 0x9a2d5c019130a 0x11a417c8155037a 0x16c63f782bf049a 0x109612c80fb0849)) (q (w 0xbe22f9c257176d 0xc425ac4b502be 0x93c12c80fb079e 0x16142d580708063) (w 0x5cc3e1800a8b57 0x1c1a320c38b02fa 0xfc233bc7310a8e 0x1f0a344c6410e06))) (q (q (w 0xeac2a746998c4e 0x1eec4b4454f8046 0x1b4e19581d68d43 0x25943e78009004e) (w 0x198c291800a8e07 0x1dd652d82888a47 0xc740458a970a45 0x148a279c4f312d2)) (q (w 0x13cc18e86e50126 0x3a279c181021a 0x68e25881a3051e 0x9c1d786a10ac9) (w 0x1b4a291c5910756 0x1414369c7c30676 0x15b42b281e50c4e 0x1943578027075e)))) (q (q (q (w 0x1fcc2c885210a46 0x141600c841f049e 0x208c1138a5b15a9 0x148e0ff824d0252) (w 0x164446e83ab004d 0x4340bc857b0afa 0x22cc2268424821b 0x3e40cb801c8dcb)) (q (w 0x189c3e184770656 0x65e1d789c30212 0x1b4e00d84130da5 0x1c843a583e30e19) (w 0xc7c1a783e38e92 0x814005831703ae 0x1c0c3698b1b0502 0x1abc013819710be))) (q (q (w 0x1b942c8852100ca 0x442828523021a 0x16ac00c841f0346 0x11dc177859880cb) (w 0x1d4a086c1e50c4e 0x9c29581d787c6 0x68c29185910a9e 0x16ac00c841f00ca)) (q (w 0x3dc238859680cb 0xbbe0ef89550ada 0x16c4411852100c5 0x13cc0eb434f849a) (w 0x107c1a7832d05de 0x68c01280210162 0xbbe2d580650032 0xd3c177852d03ad)))))) (q (q (q (q (q (w 0x9401080b10346 0x16ac00c841f00ca 0xba4313847680cb 0xebc224856d03ca) (w 0x14ac35081970163 0x9c2c883af03ae 0xb0c15f82c10346 0x1c42d5801900ca)) (q (w 0x81c31140658b0a 0xbbe22683aa832f 0x9820c7c18f0389 0x2a0c0e2426183da) (w 0xd3e06b8478865b 0x2c8a1f1c1bb0501 0x2a8a238c01b0826 0x12c414744f38a12))) (q (q (w 0x17c452d8228851f 0x146c3a445058aee 0x11d425a80768a37 0xcc12780fb079e) (w 0xafc00c85f10a0a 0x3ec52d4033849a 0x70c0de828905f2 0x164401940778aee)) (q (w 0x934411815500ee 0x15ba019c019057e 0x6403285810346 0x1d44292803880ef) (w 0x194019858100ee 0x11c40bc403984ba 0x9a0bcc5770aea 0x13d40bc855f0586)))) (q (q (q (w 0xe40eb88dd079a 0x15d42b9801900ee 0x75a01cc0650066 0xa2c14085f30302) (w 0x9c01884910a8e 0xc63a883b30ea6 0x68c013836503ad 0x2dfc2c085770062)) (q (w 0xe42158449089a 0x1c403280190066 0x112c03d40318b0a 0x129a018c0310032) (w 0x128a019c4a5073a 0x2a01cc399072a 0x128a032c3290fae 0x4ba038c4a70bbe))) (q (q (w 0x1eb420d879b02f6 0x2fe203bc4191632 0x1ee2548bbd020e 0x5140838bf9004d) (w 0x27c43b5412f894a 0x75e2a68a2882f3 0xd96018838b1361 0x2ef41cec53d004d)) (q (w 0x198a23ac3290767 0xddc135439d873a 0x1f4c04583ed0502 0x1ec2a686890c82) (w 0x29ec00583190afe 0x4fc253426b8062 0x72c2a644b5895e 0x9a282c4a70946))))) (q (q (q (q (w 0x14961d5852394be 0xe2c29d82af0fe1 0xee418b83ee8a5b 0x256218bc0250046) (w 0x22da2a7c97900ee 0xabc23a455f8b02 0xfc4048838b0062 0x2d44243827e8b57)) (q (w 0xc2414d84b50502 0x12d6320855f0f86 0x179e3b185e70ef5 0x2e1c00d80650249) (w 0x9c25a800b069a 0xfbc1f880910b56 0xc225ac38b0062 0xe2c1d583b908ea))) (q (q (w 0x9aa23ac4b50abe 0x15d41c583b70652 0x11d424384b50772 0x2a04254426b8abe) (w 0xe5440184af1636 0x941cc80390676 0x1d34462874a876f 0x1b5c23ac7fd0e8e)) (q (w 0x1d441458219096b 0xe4c1c784a88433 0xa040bb801d06ee 0x1d4c18c82190ca2) (w 0x22c2af848714f6 0xc5c00583b707e6 0xe2c1b2826b0a5a 0x208413e426b8062)))) (q (q (q (w 0x256429143658b02 0x9ac01883650756 0x1d4425a85a2876f 0x9ac5c183f90ea6) (w 0xede1db803106ca 0x1e5a25ac9b10061 0x2c56d8523864e 0x14b625a80311722)) (q (w 0x19442d5c2190ea5 0x2b1451a45f386ca 0x12bc0f485ab05ee 0x153c29685f30066) (w 0xc3c1db8023004a 0xd9429084b504d6 0x16044ab426b8062 0x22c5c88810876f))) (q (q (w 0x148429289690016 0x1c4184800a896b 0x14961f783f10122 0x9c0ef853302c1) (w 0xee4292830f0572 0xc425584b50016 0x39a15cc3b70a42 0x1fcc2cc825905da)) (q (w 0x9c04885f10506 0x12ac15c8205112a 0x39e1db85210062 0xdd417580c707dd) (w 0x194458d85650ada 0x128c193838f0016 0x39c29880330072 0x148401884ab1362))))))) (q (q (q (q (q (q (w 0x2c7a063c26b076e 0x1532073c3bb040e 0x1f44252426b839a 0x2dfa0e4c0710392) (w 0xbb606382b98586 0x2a25ac9891199 0x2e440738b1f04f6 0xfdc049852c81cf)) (q (w 0x31c1768b9101ce 0x9ee1ca8a2881cf 0xafc07383990072 0xbb401280c70062) (w 0xe560bb828681cf 0x81420c87ad1632 0x2c7c2af83e50a5b 0x1f6a2a7c0e7040a))) (q (q (w 0x10dc0bc45f18a76 0x1b5c3fe85c30b8a 0x2e0c3a987510b46 0x17c61a485f08be7) (w 0x160c28682610b85 0x17cc3a88be506d6 0xc42f885838ea6 0xaac073854f057e)) (q (w 0x25ea2a7c2ed018e 0x9458c87e112ca 0xfdc1c5836708fa 0x120423f800b0126) (w 0xbb42a785790062 0x61c05d87e08c47 0x188c18784298852 0x24c1c583f706ce)))) (q (q (q (w 0x11fc240847d0016 0xbb4012854f0af2 0xb0c0e442ed8062 0xbb406380310956) (w 0xa1c04483d08a9f 0xba417382e30b3e 0x2ccc00880690ada 0x128c09d8147020e)) (q (w 0x153c01185310066 0x39c0028009040a 0xc417684ab018e 0x24c25a838a80d3) (w 0x9419d84288113 0xe2c04483f7061e 0x120423e89b10126 0xbb41db80690af2))) (q (q (w 0x16044c240698062 0x9c29e86aa818f 0x11e2073c00b0696 0x13bc06b804f079e) (w 0x841b782ef0016 0xb9e1e68017018e 0x1a1401385d914bd 0xed417380e70716)) (q (w 0x1a40638471079a 0xe72073cb910062 0x39c06382c30756 0xca41d9803100d2) (w 0xc407380050012 0xb9e286874a81cf 0x2cb409042e98e9a 0x724243827f1636))))) (q (q (q (q (w 0x104c31383050042 0x22400585250612 0x31c0188b910a0a 0xa12176c0e700d2) (w 0x189c0eb81731726 0x121c1fb83f10612 0x2c2578121018e 0x9c048893d0112)) (q (w 0x1a6400d827f0536 0x12bc04481210016 0x39c01882ed090e 0x75e5c88069018e) (w 0xa6e12b800f02c9 0xa040d0824f024a 0x8140e4812f0382 0x9c0a2817d170e))) (q (q (w 0x4be00481f90122 0x7720a2ca8d0e95 0x164c092c1250342 0x9c5c3812f095e) (w 0xc45ad81f90122 0x814004806901ce 0x9ac140412f83ae 0x81408181050952)) (q (w 0xb0c2a6807a8207 0x81400480050042 0x2e1c0ba810280f7 0x15d4410832900f6) (w 0x39c0eb8009025e 0x13d426840e78062 0x1a64194410382f6 0x12ac29384450206)))) (q (q (q (w 0x4162bb85968207 0x5cc0e4846d0502 0x12ac01081d9111e 0xb0c06a86ae825f) (w 0x2c6c0f2812f004e 0x2c29286990826 0x40c2558b910112 0x356018806901ce)) (q (w 0x41c14382e10511 0x15d42cc8329094e 0x2254013809103f2 0x40c06a8009040a) (w 0x1a401880e70956 0x39e31383ee81ab 0xd2429d84b31722 0xc7418641038be2))) (q (q (w 0x104c049800b064e 0xc401c83ef07ee 0xe6413d412f9722 0x24c29083f7057e) (w 0x121c08485230016 0x940638b91025e 0xc403480d50206 0xfbc1c68afa825f)) (q (w 0x68645186f682e7 0x1d4443581d78cd6 0x93c1f783f903b3 0x31c0818b830072) (w 0x7e6034803101aa 0xa0415f842503b1 0x104c3138b1b02ee 0x8145c1802307f2)))))) (q (q (q (q (q (w 0x35408180c7025e 0x7e4257801100d2 0x2d6c0fc81730062 0x81406a80690062) (w 0xeb400e4173825e 0xa0c0bb808b07da 0xeb20ecc2050502 0x97c31341f98676)) (q (w 0x7e458d81d884bf 0x2c6c1ca41d984be 0x814209862707ca 0x69c087814484bf) (w 0x11dc07c801d02ee 0x154c2aa83a303a2 0x1bac37686950d6a 0x1d4c1738b1b0b86))) (q (q (w 0x121c5c187510e9a 0x764155825f03f2 0x240b98319090e 0x35408180c7025e) (w 0x43207cc03100d2 0x67c31383ef0aea 0xebc01c856d0aca 0x35407c84ab0a62)) (q (w 0x2d3206ac0690062 0x105c00888c9009e 0x24c290838b057e 0x3e606380230016) (w 0x208407c80891361 0x11fc2bd85790ae6 0xc406a847d0902 0x2c429040f980d2)))) (q (q (q (w 0x2a058c00b0a62 0x3e425580b10112 0x15e423f848108fa 0xc403480c701aa) (w 0x70c0e384a480d3 0x7040de84a48113 0x31e24a82888163 0xfac1a581530659)) (q (w 0x297c29e818109ae 0x3e6194899681ab 0x9c0be8289039a 0xe6c1cf84a28207) (w 0x1b5c4b9874a821b 0x19dc18d87510db6 0xfd413a857f0bb6 0x10ac1458b1b0826))) (q (q (w 0x65c034824f0d9a 0x412087c0310112 0x43c17b828108d2 0x1c4005845d0612) (w 0x9c04481970162 0xc4034810d0392 0xa040328174820b 0x4140048205170e)) (q (w 0x7240138089032e 0x1960188069021a 0x224032857d17d1 0xc408680270392) (w 0xcfc0a7406580d2 0xb040ad830d07d6 0x19dc3108c008113 0x77417c828b03a2))))) (q (q (q (q (w 0x21a42c984250e9a 0x12bc008842b0afe 0x9c16080651706 0x41601880690892) (w 0x7443a586210ea5 0x41434782f70e9a 0x22c00e837708d6 0x224250830907ea)) (q (w 0x4245c1842b000e 0x9c1608065090e 0x189c01880690892 0xca40ad81968113) (w 0xb0413f80890016 0x121c0348449004e 0xc403284af0242 0x416291845c8113))) (q (q (w 0x8645f988530295 0x24c3a9845d08b6 0x1a404481050016 0x1942438109095e) (w 0x4945c340898062 0x160a082c205004e 0x1d4c10c8a810556 0x945f98449028e)) (q (w 0x8145ad8593020a 0x19425780690112 0x16ac14340658062 0x40c5f98449020e) (w 0xee41dd83e90016 0x1a401880650afa 0xe6c514810c80cb 0xf8401385ef0a5a)))) (q (q (q (w 0xd942af82bf0582 0x196034803100ca 0xf4c22480d5004d 0x43422e40898062) (w 0x93413b82f2820b 0x135c3618507057e 0xe7c4bc84b30296 0x3542578bf3072e)) (q (w 0x41406a802707a6 0x1a403283d30112 0x17c401340898062 0x1a401880d50112) (w 0x2e42044c06507a6 0x15f401884490206 0x117206ac3e90772 0xeec06a800b0be2))) (q (q (w 0xc403280890772 0x6540c3406580d2 0x16ac50082f70113 0xd9406c844d0042) (w 0xc4034806501ca 0x24194807a81ab 0x19401880d50046 0x356489875280f7)) (q (w 0x40e1268af91091 0x1872082c86d0b81 0x43e1a5830d06e2 0xfe43a881050ea5) (w 0x894266828b0c3a 0x43c0058207032e 0xd9421584a30a12 0x24403d8beb0062)))))))) (q (q (q (q (q (q (q (w 0x486034806501ca 0x2d64267850901a9 0xca4184861d061e 0x8c2158121063e) (w 0xc40728365089a 0x356034806500f6 0x15fc359859316ad 0xc3c5ac84ce8243)) (q (w 0xd2c087861d093a 0x12bc09082070016 0x364226802101aa 0x1ec5f5803106ca) (w 0x1a403280e50122 0x39403d8beb1722 0x19603480650122 0x223c4aa846b01ed))) (q (q (w 0x434181853303be 0x194255810d08ba 0x1f8a03dc03100d2 0x31c2bb80d58c56) (w 0x240a584a50a4e 0x81c06340f78956 0x129a087c0210016 0x81414481070652)) (q (w 0x40c07b810d021e 0x24407284ab0a02 0x1ec0108069089a 0x28aa07bc03100ca) (w 0x40c07b852717d6 0x140407280910042 0x113401880650956 0x35207bc06900f6)))) (q (q (q (w 0x1ec22680f70aea 0x1a401880650956 0x9c0c7803a80cb 0x109403389b10126) (w 0x11242d888210022 0x15ec2bc857300d2 0x1f8201dc03100ca 0x17cc4ef829f12ca)) (q (w 0x1fec06383f90556 0x1a422d800b0126 0x11f4240847f0af6 0x19e018803b00ca) (w 0x1942b9803b0c75 0xee01880670956 0xec04880e5021d 0x19423f848108fa))) (q (q (w 0x2c7201dc03100d2 0x114c013406585ae 0xc416289e1163a 0x19e01d89930076) (w 0x129c3e889c91299 0x12bc0a082511612 0xe4184807080d3 0x504128838880f7)) (q (w 0x1c6194807081ab 0xfda07bc53d0c9d 0x29c2081c10d0072 0x9342f1410f88aa) (w 0x114c41f41218596 0x4be52d822e824b 0x2d6a0a2c49b0455 0xc2436241538402))))) (q (q (q (q (w 0x1de426f878482b7 0x11fc291802682e7 0x63e1668b0282fb 0x65e2c384c10d91) (w 0x118a0d3caa50bad 0x9120e8c35d06ae 0x4f455340eb81d6 0x1eb41f0815c827b)) (q (w 0x1d8c484871082bb 0x7ac117872483b3 0xc844538127026a 0x1443b08bc30646) (w 0x4d4491872c83f3 0xf2c3d28051024e 0xc8419186730d3e 0xd4209ac50b0d46))) (q (q (w 0x81639c871f0fda 0x1e54275811311a5 0xc8402d80590266 0x1fb451387a480b3) (w 0x81e35c85868227 0x243a10cc84b0e6d 0x1f2a122c0c100da 0xb3414f815d1466)) (q (w 0x1ce4190820482bb 0xbda102c8611096 0x27645f180370bb2 0x7042bb822d1112) (w 0xb6c4b681430bbe 0x574166845508a6 0xdc0ae8204806f 0xf020a1ca6f00a2)))) (q (q (q (w 0x26d402c840911e6 0x1d8c3b687290fda 0x201436787bf0286 0x1b4434683c90d92) (w 0x21841e58051006e 0x10ac0d485870d8e 0x287c39e405994de 0x57401b80590287)) (q (w 0x1b1c43083cb00a2 0x10ac53785870d92 0x1dcc089872e806f 0x164093892280b3) (w 0x7e454287730f4a 0x86202cc0511032 0x16440c86e7150a 0x1efc43083cb0792))) (q (q (w 0x161c36486cf0d8e 0xc8c06080a080b3 0xf2c1e4846500da 0x2014430868d0782) (w 0x161c36486c70da2 0x1643b1876d06d6 0xf2c122846480b3 0x1a3405183c10fda)) (q (w 0x20c440287bf10c2 0x1b2436786c70da2 0x2f943c0876f0b0e 0x10ac01b80590eca) (w 0x2cfc53782cd0352 0x206409a4037859a 0x1e143b3877f150a 0x84c0ae88b90ef2)))))) (q (q (q (q (q (w 0x10ac53780370ee2 0x29bc0184037859a 0x3043084037806e 0xde49b803680b3) (w 0x1b623e84af01ed 0x2c42050c2370f19 0xc2404a4037806e 0x27540e940958772)) (q (w 0x13842aa81510316 0x201441a8a9309b6 0x161c36786b50d92 0x44e16685d081ef) (w 0x10e450c4135806e 0x120409d803282a3 0x62e48a8b9082bb 0x6a639b87350e49))) (q (q (w 0x74e4da869709c1 0x7e62e8883f13ad 0x20bc3c94205806e 0x1e943648151026e) (w 0x1b1c43087bf0fda 0x10d209bc5870d9e 0x10e430142198646 0xc940e783c90a1e)) (q (w 0xc15e86570cc2 0x7f40fd83130bba 0x20d43b688a70f62 0xe3b087390d4e) (w 0x4dc0ea81ab01ed 0x154428587a50352 0x161c36787bf0d92 0x45c11b891081ef)))) (q (q (q (w 0x1cec0fa85cd0a12 0xaac441872913c2 0xf5400180f70ba2 0x1b1c43086370d92) (w 0x1b3c3df802706f2 0x174c4f082130b0e 0x81401b88830aa2 0x50c43b4003826a)) (q (w 0x2784109800304da 0x4d401b82051106 0x3de51087248007 0x228209bc2a11359) (w 0xc5678037026a 0x14543374003806e 0x18b434e83be806f 0x2d640c24135900a))) (q (q (w 0x20fc0134143861e 0x6a60fa8ae8830b 0x44a0e7c0f110a9 0xa0fdc0030896) (w 0x1f241854205941a 0xf7406e8b770aea 0xc22585d1082a 0x7ec09280268427)) (q (w 0x9c446742458426 0xe641f78b6d0aea 0x112c2e8841514aa 0x27fc013425f8006) (w 0x9141028ab504d7 0x84c0fd80030896 0x81444182068427 0x81e10980030896))))) (q (q (q (q (w 0x9a109c2d50ba1 0xc0fd8245942a 0x2db4054847683f7 0xe6401180030896) (w 0xd1435680a98726 0x7ec10385a10b9a 0x81e10280030896 0x17ea054c0a90b99)) (q (w 0x43c013426d83ea 0x112c12f8ab4821f 0x2a212fc1250006 0x1cfc0fa8ae907f2) (w 0x1374001844b040a 0x1de42a8825f0f0a 0x81c396820703f6 0x2a6001844b1106))) (q (q (w 0x81c05483450efd 0x24dc12240a983f6 0x159a0fdc0a90006 0x7ea102c4f50d82) (w 0x2a4001844b159e 0x4940c7810e8153 0x2a4001844b0062 0xf2c10f87e68007)) (q (w 0x2a63fe85c510c2 0x88a087ca210e55 0x29fa061c0c30182 0xfc10841258a1a) (w 0x1d7201fc24303e6 0x1d920fdc75507f6 0xf02103c759149a 0xdd421141fb83f6)))) (q (q (q (w 0x1164001845c843f 0x58c0f08122848b 0x4192416382ca 0x196c1e583c90c22) (w 0x38c12240018bca 0x97e01c834c82cb 0x11f4138c4af01a9 0x15dc2b9827084eb)) (q (w 0x9ee257859884ef 0x1d543ae83fb0ed1 0xaf651e875084ff 0xeec005813b0d0d) (w 0x1c8a160c5790772 0x10dc21687310006 0xb861c8831685b7 0x1e22022c0450781))) (q (q (w 0x5ec24c42e7880e 0xb2c11642ed802e 0xc0e1fd863285df 0xce2182c79b0b75) (w 0x10fc04f83c90602 0x7460e883be813f 0x83405281930bc1 0x136c3a5420d8422)) (q (w 0xc2e27385128613 0xc5e3fe86550c99 0x9f218cca670e61 0x113c567431b858a) (w 0xc7650a8937004e 0x171212ac2551049 0x135a193c5c10372 0x1fac528432d84e6))))))) (q (q (q (q (q (q (w 0x6540f4433b9306 0xd3623e8990868b 0xbd21a8c47d0dc5 0x12b41a84357901a) (w 0x14343bf435d8282 0x9c03d891a86cb 0x29e4252436b88fa 0xdbe17d82f502ae)) (q (w 0xdde06b82df0391 0x55c25280330a99 0xdbc1bb82f303b6 0x1d1c218875282af) (w 0x14e4196846083b7 0x60c237432d88fa 0xdde1dc881086df 0xe26543884d1479))) (q (q (w 0x7ee33581fb0e8d 0xc421c5c05f0451 0x2344390431183da 0x1bac2e28752871b) (w 0xb1415f89a7071a 0xdd414f8b2d0556 0xe56033842112f6 0xe7637981ed0bf9)) (q (w 0x28021d1c6710df5 0x144453343ab8f66 0x1d440d68748875b 0xb4451d41ad8e9a) (w 0xed612488228767 0xede268839909a9 0x26321e6c6490b45 0x122401f8215014e)))) (q (q (q (w 0x21ec0238243022a 0x1b24316804709d6 0x2c2c30e40a7914a 0x24240868687bb) (w 0xe6c071802687c3 0xfa6228802687cb 0xbd417d81bf03d1 0xfae1cf8244837f)) (q (w 0x113c1f443ed954a 0x25244db85b487d3 0x104e072824487ef 0x15c11c88ed11c1) (w 0x16dc10f85b48473 0x11940758462843f 0x14d40b285e281d7 0x9a20bc8b10a5e))) (q (q (w 0x28542e7844f0382 0x220a210c2cb1106 0x77c5a2442387d2 0x11dc57c85b28853) (w 0xd5c20e83b109f6 0x2bfa1abc0fb0592 0x26c385441d854a 0x10ac15582bf0b8a)) (q (w 0xa7c456870a886b 0x113c38e843505ea 0xd5c01383af08ee 0xaea21ac0fb0852) (w 0x260c19383550192 0xf6c1ec85a70b46 0x21cc33f86dd0dd6 0x113c387871d0802))))) (q (q (q (q (w 0xebc23b842b0892 0x2cc215dc71b01f6 0x2cac154435581f6 0x4403980b70897) (w 0x18417a82f9033a 0x10d415d80270592 0x112a05bc0fb0852 0xbe405d82bb833a)) (q (w 0xb24030835705ea 0xd5e37880b701f6 0x1bc407d82bb05f1 0x13cc2b542bb8176) (w 0xaac16582e30e3a 0xfe414585d90576 0xd5c01383af016e 0x1c6c37880fb0852))) (q (q (w 0x1b5c3fe89828577 0x1c2c31389050e1e 0xb2c15f81e50e3a 0xaec17a82fb0556) (w 0x3ec05b83f90e36 0x10744a142bb8de2 0xb2c19d871c883b 0x14d4521433b8556)) (q (w 0x29441e5871d0856 0x28fc15486dd10ca 0xcec17a828b0176 0x107438d86270e1e) (w 0x1c7427989c28177 0xc14585d90556 0x79421382fb05f2 0x14405d801b002e)))) (q (q (q (w 0xd5c01383af0576 0x107438d83f90852 0x6e37880fb016e 0xafc38e85490e15) (w 0x55438540b78596 0x1c7205dc0b70a92 0x257459780bb0b9e 0xbe417a80b7033a)) (q (w 0x3ec00d80b70177 0xf8c0f4401b8de2 0x65414042a983fe 0xaa60ff82f10552) (w 0x26a412182370035 0xaa4385401b8462 0x169c48280e90516 0x1b7434583fd08ca))) (q (q (w 0xaa41c5868081d3 0xfac2e742a98ca6 0xbc644189310577 0x7c385829f0551) (w 0x21cc074871b05e2 0x1c44387842d016e 0x91407880ba81d3 0x2dc44185cf073e)) (q (w 0x3a40ff870b003e 0x1c443c887168177 0x1e3c00540e98036 0xbc63cd82a9929e) (w 0x1c7438b87ff0e29 0x1eb4178433b8006 0x22c049833b12ce 0x3a438d829f0ca6)))))) (q (q (q (q (q (w 0xc00f870b03fe 0x26a411880b70176 0x6c38882430de2 0x1c7434d87108127) (w 0x26a404988f50e36 0x6c001801f0e16 0xc9c02c8464816f 0xe04346861b0796)) (q (w 0x1b8433588650ffa 0x101c2d386dd0dae 0xa2c14f871b086e 0x7c3858243046e) (w 0x6c38880030e3a 0x89c0a3818680b3 0x65c38a40bb97ce 0x7fc42889690e36))) (q (q (w 0x243438940e9857e 0x15a20cbc0030e3a 0x2e8c0be810905c2 0x5dc0138b370016) (w 0x65c5f380bb03ca 0x24407482a90e2a 0x16442982810116 0x10dc1ea8093016e)) (q (w 0x1c2c15f823103fe 0xc38e89a9003e 0xafc1c5801b0e22 0xc00f870b03fe) (w 0x90c37889a90462 0x14447340598036 0x1bc402c870f1656 0x6c38889a90486)))) (q (q (q (w 0x220c59f841680b3 0x164385801f0596 0x6c4d482310126 0x16646a84228037) (w 0x24e0e581bd0acd 0x16042cc82eb0779 0x16042d985b5101a 0x46c31986f6816f)) (q (w 0x2ec4f586f08177 0x3a60f787428177 0x166427e88910b39 0x42605b84f10b02) (w 0x5de01382450ba9 0x2cfc0bec3e90ba1 0x6f60f7870a832f 0x2dc42881091115))) (q (q (w 0x8e437f40b78b02 0x426394873b0e2a 0x1c3408d83030e8d 0x96433381a08473) (w 0x16cc17c83f90fce 0x9142ab855d01b2 0x17442e78197073e 0x1c4a0cbc0b70b02)) (q (w 0x2b442718601025a 0x199c3a589cd136a 0x1f9c39986350f72 0x4b60f685710bf2) (w 0x4b2154c4f1161d 0x884111883900b6 0x8cc386412d83da 0xe5c42782a9025a))))) (q (q (q (q (w 0x14d43e289ff0722 0xaac167802706f2 0xc6c48181ed032e 0x1e7c05b84ab0962) (w 0x288c31c412d83da 0x8c412c80ba832f 0x25ec1fc8561130e 0x2dc25885810abe)) (q (w 0x8cc3da87488177 0x1cca110c1ed0e1a 0x882111c7530562 0x2ec11181970962) (w 0x2dc25581ed025a 0x1d1411c86f68177 0x24d417c823104b2 0x28542ae85d101b2))) (q (q (w 0xc6c4468b29059e 0x1c82096c0b70962 0x1f1421580bb8176 0x4b6481812d004e) (w 0x164090853502c9 0x240c09688831162 0x16605b84ab0962 0x9c03082c90bc5)) (q (w 0x10a4037822c825b 0x17220cbc1cd0396 0x1bc17c82ab0156 0xf42f440ab80a2) (w 0xb942e488ef0dd6 0x1d4c05585e30556 0x16d42d983f9032e 0x4428485570aba)))) (q (q (q (w 0x269c255824d0962 0x2dc1e8888d00b2 0x24ca055c5810fde 0x16d42d983f705c6) (w 0xbea0cbc88d0b02 0x442c088ef125e 0x2dc2b0824d0962 0x1fbc1e8885101ea)) (q (w 0x2ebc2f141cb8b02 0x16cc1fb819706da 0x12ac25885810396 0x2ac126888d016e) (w 0x534206892c8397 0xe8418f832b0012 0xbe440685630f92 0x1604258827d05ea))) (q (q (w 0x93421480b70956 0x158440682fa8443 0x9c110819709f6 0x72c03780610852) (w 0x269c22b83d10156 0x16043f78059016e 0x20ca030c88d049a 0x2ae27d8561101a)) (q (w 0x65e37b875f0e89 0x16d42d989f700c1 0x93405b85810156 0x22344d380ba80c3) (w 0xd52055c05900c2 0x10941e788b301c6 0x2dc258801104b2 0x1c8205dc0ab00c2))))))))) (q (q (q (q (q (q (q (q (w 0x1c3421f8109117a 0x2ec3a987450e92 0x22ac49a88a70d3e 0x16403080ab083e) (w 0x2dc25584b10b02 0x136c3b24059911a 0x150401340618ec6 0x15e413840ab8a7e)) (q (w 0x35c37c40b78afa 0xa8c01a80968177 0x25b40e386750512 0x173c1cf8aa50a96) (w 0x4260ff82d50426 0x20fc0c782d9004d 0x96c13d418f8ba2 0x844d8807a8397))) (q (q (w 0x1ee1cc854d1592 0x1ec0ad899504bd 0x140c0d285b680f7 0x277c02c858106d2) (w 0x1e0c4c0871c82b7 0x266407c41a58efa 0xee405985910892 0xee4005860f0afe)) (q (w 0x16dc49081750afe 0x26c44ef8821128e 0xc01d858102b6 0x1c82059c0590062) (w 0x3e62fd86471296 0x126c07c824d0455 0x56c3f980f882b7 0x9340a287f281f3)))) (q (q (q (w 0x24d407c8732828b 0x2b742bf8753028a 0x1f241fa892100f2 0x251c2db828b101a) (w 0xc01d858113be 0x2cc1dd80590062 0xc01d860e8167 0x105401885810396)) (q (w 0x35c51a40f98166 0x1c2a06bc2fb05e6 0x69400f8bd91302 0x56e4f58700828b) (w 0x24d40ad89350289 0x67c41080d7049a 0xec2c089df101a 0xfe402c80310006))) (q (q (w 0x2cc20c84150f5a 0x102c39b40b381f2 0x1ff406bc43702f2 0x3e65b185a50dae) (w 0x1b6c382889f0e5d 0x1ba443288191742 0x2e0c07c88290dd6 0x1e2417381a881f3)) (q (w 0x3e43b587430e62 0xcfc03d40f99706 0x70414d407b8006 0x57409d84a50a9a) (w 0x2c0018031095e 0x27aa0a2c0311362 0x3e414886f517aa 0x9dc51840f9926a))))) (q (q (q (q (w 0xf443a880f904a2 0x2cc00180310076 0x8c010854c81f3 0x12bc0018069108a) (w 0xfca034c0311362 0x8c29183710d7a 0xc01d85910a9a 0x12bc03d83b91362)) (q (w 0x2c414d415b8062 0x26c4257815b027e 0x56e018814501f2 0x12bc0abcb1302ad) (w 0x39e0f080e682bb 0x3c1dc815d02ce 0xec09f859104ae 0x1a44d8815b1612))) (q (q (w 0x1ec00180f90012 0x1a601884af028a 0xfc401c808f00e1 0xeec00384af01ce) (w 0x141201cc1e10c4e 0xc01c810d0f6e 0x20842b984af000e 0xc4257859f07a2)) (q (w 0x35201cc25700d2 0x59a038c4af0406 0x3c2b9827702ae 0xe412b84af1042) (w 0x1401880030076 0x66c091403980d2 0xf42034c92b112e 0xe601c8a610346)))) (q (q (q (w 0x78c01380dd04a9 0xfbc1f88a73110e 0x1aec28082c10ae6 0x96c001881f03ce) (w 0x1ee01884af049e 0x1434047c2630f31 0x179c5748be517aa 0x141449a8721063e)) (q (w 0x1d4c3a88b83108a 0x37601080230a9a 0x1cdc3b2808f0ec5 0x24d43908ad902f2) (w 0x129c04a8686811f 0x1c6257814100e2 0x1d4c3a88b83011d 0xcc22e8070811f))) (q (q (w 0xec047814101ba 0xc425780030166 0x26c402f8b248067 0xec04780330af6) (w 0xc4257824f0006 0xce059803900f6 0x1a201cc2db0e49 0x58a01dc4af04a2)) (q (w 0x3940e4405f87c2 0x128c0838a2880d3 0x14e449b846109ae 0x7b44e8407188fa) (w 0x114422785de80f7 0x2aec16a85d10b9e 0x2560018758811f 0x37615b89610b8d)))))) (q (q (q (q (q (w 0x39e23e867d0659 0x117c216809516b9 0x2d40cf801c812b 0x3e61ba82f505e6) (w 0x48e14f88b70b6a 0x1a0427b80770f1d 0x5fc01a800b030e 0x7409185731046)) (q (w 0xbd44b88345032a 0x194c14f81dd05e6 0x1cac01ac2bf1426 0x7ac0f781ed0e7a) (w 0x48e31383dc80ef 0x4fe1d388b50015 0x17442e7854107d1 0xf2c02b86f6828b))) (q (q (w 0x18f438240578e42 0x55e3ae872f1676 0x18a0adcacd0845 0x1404b4063800a) (w 0x25e0038096800b 0x2a003c0070099 0x234005404b8096 0x2e043800a809b)) (q (w 0xeca043c3d30165 0x149c1a6408d83fe 0x39e29c80e68167 0xdaa0aec0df034d) (w 0xc08440098012 0x58e33383c08213 0x19a40bac0a70d25 0x7cc0208210832b)))) (q (q (q (w 0x67e1ac898c8337 0x31621e80c508c9 0x28649a80a10e3d 0x26b20d2c3611541) (w 0x92c17c41a7926a 0x26f418541a981f6 0x58a0e4c42d0802 0x38403141638fce)) (q (w 0x38623e813e80c7 0xea09fc3970825 0x3541568201001e 0x1e3206ac4af04ee) (w 0x3ec12a41e3926a 0xd4410282728407 0x33a108c5270ae6 0xa5a110c23703da))) (q (q (w 0x25a111c5871036 0x1204bcbd701b6 0x1d2a04bc09701b6 0x111c54f422d89be) (w 0x173c1f58882846f 0x94648c858e8473 0x9563fe8861046d 0x173212dc935115d)) (q (w 0x19c399425f87d2 0x24e41f489e084c7 0x55615f815484e3 0xfa213dc5490e65) (w 0x5f2032c18f00ca 0x24e40be429b963a 0x15c547867282fb 0xfa423481c1120e))))) (q (q (q (q (w 0xf3c2e785d10856 0x7fc3ba896c8383 0x228c20087448553 0x20143028003073a) (w 0x1c82156c0570ce6 0xe743e5828b0a8e 0x15c30282ad0ea2 0x71c15485d10856)) (q (w 0x2a941f4844f08ce 0x1942e7817d0ba2 0x1961e781450382 0x1adc37b4145858a) (w 0x1c8403282ab0c72 0x1c840fa88a7079e 0x19416581450e66 0xfa4167818480cb))) (q (q (w 0x71c1544145859a 0x94c22883e9089e 0xb5404782130b9e 0xb34167826a811f) (w 0x173c55f85cc82fb 0xa441408732830b 0x14dc48b41c18516 0x166c2cb818507d2)) (q (w 0x245c2cb426b80ca 0x9a154c0650b36 0xaa429a855b069e 0x165c13585d1039a) (w 0x2ea135c18500ca 0x220c5b240bb8046 0x8b423983f913c2 0x2ec013853f0726)))) (q (q (q (w 0x1942e881cd02fa 0x5f613588d9030a 0x7b4399808f0e41 0x7044fd85fb03de) (w 0x172c2a081c7045a 0x15dc46c817d07d2 0x9a047c18504d6 0x150c14d83e90176)) (q (w 0x194047852f0a8a 0x10b40d94065830a 0x145c2208836811f 0x84429384d08177) (w 0x16043f7417d8ae6 0x1b7434a879c830b 0x142c3a541b38616 0xf6a0e0c74d0e92))) (q (q (w 0x22c43a941cd8caa 0x1ec39042118a12 0x1ee3a6870d0612 0xba40e084af0422) (w 0x173c57985cc8423 0x7043a9863b04d7 0x70617485090422 0x1d4a108c26b1041)) (q (w 0x7060e0806505d2 0xa0416982d1004d 0xd4c18983388553 0x3243c9865f10f2) (w 0x17042e283270a2e 0x139c2d186d70ffa 0x1eac2db42ad87b6 0x290408c42b78b66))))))) (q (q (q (q (q (q (w 0x1b2441a848b091a 0x1daa08cc7870b0e 0x161c364880513aa 0x1cc208cc1190f0e) (w 0x2a2411442c19442 0xe9421784628593 0x1c4ba82c8859b 0x11f406a4007809e)) (q (w 0x356257824e809f 0x285458b893704bd 0x1c2411a86f084bf 0x4340344235924a) (w 0x2c4554814a80d3 0x159c25284a3075e 0x51414d40b18aca 0x11f459c84a8821b))) (q (q (w 0xa6e4b88096828b 0x72164c43117f9 0xa7c4bf42db8016 0x2064185874485c3) (w 0xb8e1e486730e8e 0x84625785390421 0x3ba0d0c27f0341 0x1d1c02485a7052a)) (q (w 0xf043a8806b0e9a 0x219440c868d0342 0x1bac37486ef0cd6 0x6864d3827f0b82) (w 0x26c3cc80390b81 0x16040d080670e66 0x1d44171874c8137 0x22a439941a180ce)))) (q (q (q (w 0x1424251831f0342 0x9dc23e84af0136 0x6862c082110ea6 0xc7c0d086730791) (w 0x9dc04d85090946 0x11f425782110ea6 0xddc08183288343 0x19c399863100f2)) (q (w 0x16fc4d38b5d09ce 0x128c0d0842b16c6 0x11f4257809b0a12 0x16042ba82110ea6) (w 0x2aac355409b84ee 0x40e23e84a3148e 0x78417d8b1302cd 0x14ec01380f30246))) (q (q (w 0x17c09d8a9d0206 0x1c8446f86f680bf 0x1d44079c7450802 0x9dc2c0875300ce) (w 0x12bc04d824f0422 0x3cc5d981568207 0x3cc2c8805e81e7 0x15d43a9806d0206)) (q (w 0x3c10882770b02 0x12bc12b809b049e 0x5841c7856c80bf 0x149c22281e70346) (w 0x1d3a02fc4af00be 0xd0400e409b80b2 0x60c0bd804d0106 0x197c26f833881e7))))) (q (q (q (q (w 0x8b4289410385fe 0x195446b82ac8247 0xf342d186d70ffa 0xd120abc40109ce) (w 0x18c11341618376 0x22fc54640638456 0x59e3c2877902e6 0x58617c81610511)) (q (w 0x2f4c21680030eb5 0xd943bc41a18ece 0x84611685a28377 0x941248b150c11) (w 0x27740e081ba844f 0x197c3c941bb8a12 0x91408980268457 0x1d1421687468227))) (q (q (w 0x8ae115833884ef 0x9a031c20100c5 0xa4c3d342018852 0xe5c1cd80e684ff) (w 0xa4e4a3821e81cf 0x91601280210489 0x4fe2e7813f099d 0x197407180df06b5)) (q (w 0xea156c2d511aa 0x1e4a01dc0b702a6 0x3ec56341538a2e 0xafc14d885285cb) (w 0x16d214dc24d1046 0x36c03a42938526 0x90443340d381a6 0x73e16781ce85cf)))) (q (q (q (w 0x1d12174cad30ba1 0x10b43a982eb8006 0x6ea178c763086e 0x6ee4ac830f04e6) (w 0x269c21581b710b1 0x1243d041b78b7a 0x2b404b42fb8082 0x25604a87648607)) (q (w 0xaba187c6250f25 0xcc00f41438286 0x269c13185bd134e 0x29f439942638b7a) (w 0x6dc284818a855f 0x1ba423e82b10f32 0x1d4c03387331152 0x2b2c4d38019095e))) (q (q (w 0x2dc070418b8856 0x6ec25240b780be 0xe43cc818b0a12 0x12bc36b8643016e) (w 0x16840a182af10b6 0x25400c847d0b0a 0x19c39988a90dd2 0x10ac5658753134e)) (q (w 0x38602f881e8073 0x1ccc01c818b803e 0x2b2c4d3801900ce 0xe613180198856) (w 0x98c3a9842b05d1 0x191448541b78032 0xbc404a80030eaa 0x1d4c4f087330032)))))) (q (q (q (q (q (w 0x6621581b70072 0x24071806914c5 0x11f4027806d0286 0x504257835d04ea) (w 0x19c0188033016e 0xe602682828013 0x1f72026c28b0535 0x110c3c9404f8b02)) (q (w 0x7f413385dd0b92 0x1e4c2218af480d3 0x100c022406d8fca 0x1f9c333806d0f4e) (w 0x5b40b7816b00d2 0x12fc19983350662 0x17e437486a9097a 0x1d2c18481ef114e))) (q (q (w 0x22ac0e087530e9a 0x21c3a280590b02 0x1ccc02786f700ca 0xfe446f40698ea2) (w 0x13c2c086f7116e 0x1943a980670e8a 0xa7c14d404f8e42 0x1a4027806d80ce)) (q (w 0x9ac2cb404f8ea2 0x8242d440698a5e 0x1f9c3dc86dd1056 0x139c333866d0cd6) (w 0x2de0fb8602812b 0x2064108818b133d 0xc43a384070dd2 0x1b520a1c0670e66)))) (q (q (q (w 0x50c39087530032 0x1d320a1c0670e66 0x5ae3a9843102ae 0x2040a5810709a5) (w 0x149c1a885650126 0x168c10884d901c2 0xe3436e40818956 0x101c0b580810127)) (q (w 0x2063a381430e8a 0xc9c3a48ab9016d 0x101c3a9895f0862 0xa2c36c40b78e8e) (w 0x169c197807909b2 0x1b741ec83db0b46 0x101c28d80b70cfe 0x170428485c50556))) (q (q (w 0x1d1c21886d50e66 0x20439082610ea6 0x1fa040c1430e8a 0x1bda015c02b013a) (w 0xe1442e407f808e 0xc9c1ec83db0192 0x1b5c3fe86550b8a 0xa6c1458a3f020a)) (q (w 0x1ccc0338745042e 0x1ccc03387450862 0x1d1c3a9840712a6 0xab410940818102) (w 0x174457c82ba813b 0xb2c12687ef016f 0x169a070c0810193 0x1d3404e87330c8a))))) (q (q (q (q (w 0x2760408747080e 0x184430681030355 0xf641a980c100ba 0xefc1e582190052) (w 0x19ac43281fb0caa 0x23f436e86df0dae 0x101c2d0809d147e 0x20400187450e8e)) (q (w 0x1d240358019042e 0x183413f8732813b 0x30403c805d1086 0xf641ed846506a6) (w 0xefc50883cb0052 0x21940fd86550d1a 0x1b7436b86e10cd6 0x1d143a384070b42))) (q (q (w 0x6410b80810006 0xc2c04e828b00d6 0x20400187450e8e 0x77c03781208207) (w 0x40c3a682f503ce 0x27414582cb05e6 0xf44070808104a6 0xf44064406f81c2)) (q (w 0x220c040409d8102 0x182c24f82dc8193 0x94c2e583eb016e 0x27406485cf01c3) (w 0x204165808100de 0x1c41168ae880df 0x1c841cd839703ea 0x101c55781130e66)))) (q (q (q (w 0x172c072806f0e8e 0x9b436e40718102 0x1ccc56582110e42 0x1d1c2038071031e) (w 0x2b62038c06f0102 0x7b42518539045a 0xc1718721063e 0x12bc4f1807a813b)) (q (w 0x6440e874d013a 0x1bc04087470ae6 0x6744ae40c980e2 0x39612c82f905ea) (w 0x72c2e883eb01b2 0x32403880810b9e 0x9642cc40c98aa2 0x32440e874c8207))) (q (q (w 0x1bda038c0710102 0x16842558c030392 0x20400187450e8e 0x326038801900de) (w 0x165c60185730139 0x1d1c2d083d100d2 0x64038806f0102 0x275408840698192)) (q (w 0x199c18a81510336 0x19cc34f87b90c6a 0x1f9c49d83230c3e 0x46c45385f90ae2) (w 0x1c60f688fb14da 0x2abc162862907d5 0x300c49a81e705d2 0x95c2d0809513d6)))))))) (q (q (q (q (q (q (w 0x1d7c00c806f080e 0xc3a286f70e8e 0x4ac24b40958102 0x86401687090642) (w 0xfac05f88e110c6 0x1ccc55789e10a12 0xf6c04a82351382 0x1f7c4308655070e)) (q (w 0x101c023875f0cce 0x20400187450e8e 0x1bdc03780690032 0x1c61198070812b) (w 0x73c174897d02ed 0x1c438684b103ce 0x1d1c20387490e42 0x1bc03480190102))) (q (q (w 0xaa034c0950e9a 0x3042fd82470c32 0x29341ed846505fa 0x1a341e08a2d0c36) (w 0x1b8433588650caa 0x101c18586dd0dae 0x1d143a3801900d2 0x55a00cc0810006)) (q (w 0x46c1884069887e 0x1d4c034874c80df 0x1a600c80650e8a 0x1c639985490ea5) (w 0xce018805f0065 0x8141398aed0fa9 0x11f42938351088a 0x22141168a0a80bf)))) (q (q (q (w 0x12ac399893500be 0x2c202fc03100ce 0x205a040c4ab0a4e 0x20204ac74906be) (w 0x254386408188fa 0x1a443df863f019e 0x1f9c2fc85710dd6 0xa5c39081ed0bf6)) (q (w 0x13640c98081012b 0x1d4c1088a87147e 0x17c3a2840100ca 0x8d404980190346) (w 0x1a202fc0190346 0x1d4c2a4873300ce 0x1a602f801900ca 0x17c03488210359))) (q (q (w 0x6403287530b42 0x4a402fc0190fba 0x13439940698032 0x1b74026c905147e) (w 0x100402382bd0cd6 0x2401d87450922 0x6403287530b42 0x26034800f00be)) (q (w 0x1d3403f84e70711 0x9ea007c0690e8a 0x1d4c004800f00ce 0xc2004c01900ca) (w 0x26004805f138a 0x3e3a284010099 0x1a400781d70db9 0x243a2840100be))))) (q (q (q (q (w 0x18bc4d7870c8013 0x19c399829103de 0x8b4255817c8077 0x216c5058bdb09b2) (w 0x2400c80650ea6 0xc603387330062 0x1bdc018803b0db9 0x10c14a898c8063)) (q (w 0xf1408a82150336 0x46c37b8047047e 0xee335862f0e1a 0x1fa447b84891275) (w 0xcbc52e80948087 0x46c30a89ef0196 0x7b402186f10bea 0x1d3400782350e42))) (q (q (w 0x84426c84e709da 0xa5c1d48905150e 0x100401d867f0dba 0x1943a980310e8a) (w 0x3e00485730032 0x139c00c81a30e99 0xcc3a2807f0712 0x354007c009001e)) (q (w 0x1d4c14781ad0032 0x6400785a100ca 0x64032856e8063 0xa7400340338b42) (w 0xafc17287c1028e 0x1d4c129827b02aa 0xc4008801900ca 0x582003c033001e)))) (q (q (q (w 0x3ec12c8a2501a6 0x15dc0328071084a 0x4400c83cf0012 0x1e003800f0062) (w 0x2e41868ab312e9 0x11ec1cb839b06e2 0x8c1d784251582 0x3ec12c80750f82)) (q (w 0x8042124023879e 0x2b02019c25901f6 0x289407182f90ac6 0x96403a80230066) (w 0x1c1e7824f01f6 0x15d400780310022 0x1e00c80090ae6 0x22ea004c0470dfd))) (q (q (w 0x1364349400f83ce 0x1b1c3fe80c48023 0x173200cc6d10d1a 0x13c42948023827e) (w 0x134c13785b48063 0x1f1401883970ae6 0xb5c013853509e2 0x1c027403185b2)) (q (w 0xee0c080268067 0x1a3400c89e510b9 0x1c3a840438da2 0x17e1818280809b) (w 0x9c19e874105b5 0x1960c0817b01e6 0xa22034c96b13e5 0x7fc15480718606)))))) (q (q (q (q (w 0x33406883ca80eb 0xbbc071823880ff 0x24e0a080818596 0xeaa002c0ad0009) (w 0x27842e783eb01be 0x199204ac29f058a 0xfac112840f0ab2 0xa7c16285d10b9e)) (q (w 0x14a401885ce813b 0x2b62428ab68063 0xa1a036c06d0099 0x2e24184c90016) (w 0x1942058c96f043d 0x9a038c10700e2 0x157a05cc2d905ae 0x1eac3cd836f015e))) (q (q (w 0x15ec00540c192f6 0xae41a384d68017 0x2c53d827d04f2 0xadc1ca80c10f56) (w 0x2e2005c79b0b02 0x142457a40b98a7e 0x7ac03389a70ea6 0x131c14280b90556)) (q (w 0x160415b80af0f56 0x65a005c00b0f36 0xe8c2e286eb0cd6 0xaac39081bf04b2) (w 0x19c0368753134e 0x2c414384c7155e 0x2d405780670016 0x1eac27c879b07f2)))) (q (q (q (w 0x160415b839500b2 0x2e019804d12f6 0x19c005829f0525 0x1d4402c8581009e) (w 0xc3c0b8400b800e 0x136410801e8067 0x1c840c2804f07a1 0x178a033c0070ea2)) (q (w 0x91404080f102b2 0x19c070823902ca 0x1fd444185cf073e 0x13c39089bf0596) (w 0x58a033c0070ea2 0x3940af8073007a 0xfac0b280f105f2 0x1642e785d1073e))) (w 0x21c3a2874707f6 0x40c005873303ea 0x1d442c0804f04b2 0x1ec067000e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,846781817947939477393187782680),(1,2089179),(2,981888633555632283),(3,2039933),(4,128653061865493),(5,2039995),(6,960730933800263903054664007704),(7,1085491217872265369),(8,15905792041),(10,6896326303388851145446116116701212),(12,1697926885017354271),(13,92367097372712),(15,139653010489403),(17,9408911464061330014432),(20,188022796754963),(21,1270046982769172501),(22,188022796804115),(24,9408979020804519624891),(25,23576193511987594215571486),(26,9335133468024288764082),(27,1612350795918270511),(28,58639912860837070832418975),(29,1058459174680486046),(30,140204444205209),(31,1387175208099717139),(33,7748813913771533134155704107974702),(34,186923150975001),(37,873787398689071253),(38,9372067519907590045755),(39,16711950460),(42,93696436745360302324047897),(43,188028703408222),(44,16980582641),(47,65893467774016297914032279),(48,1080992568462647392),(49,828762947891519640),(50,8670884048183659610267),(51,17114800182),(52,76473450484242045321576608),(55,169328482000921),(56,65893467774016297712771223),(58,65894058083342404176658583),(59,1139542659469017139),(61,131957100298408),(62,8458611584122769138611236817305618),(63,22951747615),(67,16980582619),(68,1053939631262097570),(70,1058448729051619482),(71,106398090135933532204376085),(73,77077544405123588127383721),(74,1148557008972808379),(75,119857237680279),(77,16980516984),(78,1148557009375461563),(79,3858494480456976601921934945988250538143498258),(80,102266796187706),(81,1891580569482674205),(83,544997684634427417),(84,227057674731575),(85,140203773485214),(86,1071986469458370723),(89,1085496718316355740),(91,9408942982658631598263),(93,4686017992405652463672),(97,11437233557518980227103),(99,70729171052474814881349786),(107,7748509414679078337140328626118751),(110,945879886450947027661186547759),(115,9408897950512863371450),(116,139650460008499),(117,7139687984254186013068631975624729),(118,1585320401456832537),(119,7140254965627992685189982752833560),(123,123157517115488),(124,1067474620473901240),(129,136905574121625),(132,77078356133926475786576055),(133,103915862737067),(134,17114652897),(135,131953610137712),(137,140202766614686),(138,169328549060628),(139,196819964190787),(140,1144050659827368044),(143,71335294173751263377039523),(145,1711496509650640987),(146,1630372891680661578),(149,31132717844412317951049746),(150,69520835515162494309302425),(151,7010587004609114628248),(152,1080994218401947820),(153,59485244978699422901676454855594704914),(154,15384998921628591472661),(155,123157785550944),(158,1148518522240229545),(162,1058472919313989790),(167,918838790138970266),(169,14462819373070820950046),(170,102816686727334),(173,140203504967863),(174,9408920470160737034395),(178,123160269275287),(179,76171477274690487620960292),(185,1135043461243666541),(186,544997683560259609),(188,9372026982012914884704),(191,855785096552456355),(202,66528037117977),(204,1067457577842262189),(207,1878038980717674514),(208,136354475212895),(210,23891746893),(211,12483739769),(212,1013414382045364377),(215,1085470876840091808),(217,4612194984015663161385),(222,102265856090152),(226,846779546229661850),(230,1860038329325281306),(232,12988039105097453240397),(233,7181443149),(234,1080992565644075062),(236,13135135745950582972512),(237,139653009891419),(238,846779546632339631),(241,102266796187704),(252,17114652894),(257,1085491218006483097),(259,12618653933487835185174),(262,762608544921934816372234534948),(263,66524480421913),(265,140202632241335),(268,188023401357391),(272,14094708658025691275295),(273,8389599261),(275,846777347005030560),(277,32039412254177979615526942),(283,210029673177119),(284,1148541063033970846),(285,66524413354025),(286,819747501359702073),(296,572023680512254008),(298,27717001247),(301,25301565622),(303,140203907703009),(312,140203907621051),(315,15034171487),(336,123157785346099),(345,1720444884227678255),(346,1720444883153936415),(348,13825990843),(352,139650191573113),(356,115461271264321231934726235),(358,12987016787981905911887),(367,1144028117624897718),(368,1139544862318485691),(371,66523809259540),(373,2089050),(374,9335124487216131694765),(381,342309858516942869),(382,188022797148227),(386,9335151508813493272732),(387,66525017301029),(395,1022595298863129988764430729307),(396,14094456486682390388790),(398,17114685665),(403,210015244501039),(411,824257148703932567),(428,3416099),(433,1720503715549405287),(439,1058449279075770522),(441,139104597401820),(445,8120582185),(447,1657386792527847503),(448,27717001295),(449,1523833),(468,25502392365),(470,1720444884228038747),(474,102816619503766),(475,1062978719843999914),(483,102770058352535825610588180),(498,122608902586519),(500,140202833862830),(502,8855513644349823647967),(511,22817759309),(520,195720317730834),(527,1139544862318403771),(528,140202833535153),(529,140202833535150),(560,1148547113099509926),(570,1860118603204657279),(603,752167665607172152),(625,23891632173),(639,71939757254703061325463722),(649,1711436585126076507),(655,229265221533822),(676,131952670662715),(714,9335061410429848117417),(726,76473598080719780161757392),(748,15906611389),(749,9039945032097489870998),(752,4575134837390646280220),(757,3481897),(758,23019331640),(762,213310356422684),(763,1013414382380908701),(766,3506226),(767,213860246470686),(769,217708537167902),(771,1117024664687444036),(775,139653010636968),(777,3350807),(779,3219739),(781,22817767443),(790,3416373),(795,3383607),(808,855787295844130979),(809,139100771770522),(812,3252551),(815,3219787),(820,8120926233),(828,3514715),(829,3416411),(833,1080947481573720156),(838,3514721),(850,22818824212),(851,3416427),(856,4464621033075992297528),(858,3481969),(863,1486237360290619461),(869,572023679236948024),(939,1720444883556851791),(943,186923487027225),(965,1085497266528575663),(966,8120631346),(969,215509513912350),(973,139104127639708),(978,1612350796187099174),(980,123156108107928),(983,6308642838),(984,195720653922372),(990,1040435979809603753),(991,3481959),(995,122609372487854),(1004,1630365194897940522),(1005,1071985917487964323),(1010,1765480878152605755),(1011,3383346),(1014,196835533447247),(1019,8120729636),(1020,1711436584387829820),(1022,3383679),(1024,8892402629444485013660),(1026,3416405),(1027,414364154825424916),(1029,25703686200),(1030,16980213949),(1031,66526628053048),(1033,66524480462884),(1034,1720444883154198590),(1036,3416445),(1038,140203907670206),(1044,115461271264297046370148446),(1046,1139544852452007961),(1050,3416421),(1053,210015244394575),(1057,1148521271623344282),(1059,1612358493171146790),(1061,3383355),(1064,139104396091548),(1070,2877975834164675854366),(1072,3383639),(1074,3449175),(1079,8120926276),(1080,1585320401323122720),(1082,69827109306430),(1086,14094393464882962882622),(1087,1085471976418902185),(1088,227065191194718),(1089,17114579127),(1093,139104597278877),(1097,855784546461098150),(1100,71939757146614470708412578),(1101,32342123319906909152313362),(1102,193520556793936),(1106,25233924121),(1107,3416114),(1108,3416123),(1109,139104597401825),(1110,991291),(1112,17114710199),(1115,139104597278907),(1120,23891681325),(1131,1720444884228071518),(1133,572019281996005435),(1137,66526627954708),(1138,23892697124),(1140,1663175),(1141,1387141674337378324),(1144,8120655927),(1147,1387139474911428633),(1149,56631157612594),(1151,572023680713678942),(1152,563016481123303480),(1157,1711436585461702748),(1159,2877899259225504448536),(1172,195720653414436),(1178,12483739699),(1181,6174572594),(1184,1040435979809480854),(1185,139103322218668),(1186,210015244181535),(1191,1058450378654703779),(1192,572023680512303195),(1197,188025011920966),(1201,12214804537),(1203,9335110951675620638893),(1206,77076621914775524683792534),(1217,210015244476478),(1221,127006143865001),(1222,310772565826306066),(1223,8670987650768714547362),(1232,9150593986731625611357),(1237,8120655928),(1238,991282),(1241,139650460008569),(1242,22817808461),(1244,2804103275731411501080),(1245,1058458075168858268),(1253,7010609525906256240800),(1254,169328750559261),(1257,22817767453),(1258,22817808413),(1265,140203505017022),(1267,66526627954707),(1268,841828546043083506961709498388),(1270,100617059377302),(1273,139104060408012),(1274,1720444884228071486),(1275,139103322218685),(1276,9335137999664885547210),(1278,22953058326),(1281,12013477944),(1282,140203907670199),(1283,1144037463138041952),(1284,1062978718233223331),(1287,1720444884227989583),(1288,22817513501),(1289,1139515171880190122),(1290,17114603679),(1293,8120631351),(1296,991287),(1297,3416119),(1308,71335294362929935181734050),(1313,1148548761762881719),(1318,188022998654998),(1319,140203705983159),(1320,188025011920918),(1323,188022998655046),(1324,1720444884228071515),(1325,10403119255),(1327,1062978720179380399),(1329,855784545857093782),(1333,66526762287160),(1335,17114652847),(1341,13020651699),(1348,13020618931),(1349,1022421581300048022),(1352,1139544862318485724),(1354,986394983572717723),(1356,1720444884227645487),(1363,1148518522240180390),(1368,140203907702971),(1373,1148520721666203814),(1382,140203504623791),(1384,3800452651637759467570),(1400,8376949636931952490052127688450078),(1403,855784546461147305),(1408,210019539738715),(1410,107212988154007),(1411,109413152260247),(1415,71939794188730202729169068),(1418,13825990839),(1419,132507192090782),(1420,139101912670395),(1421,13691756731),(1426,1040432131183288470),(1428,17114710175),(1434,1878069771338784859),(1439,140203907334319),(1443,842270998262964375),(1447,1139544861982818491),(1450,1117024660258422892),(1461,8707921672961711890605),(1473,138554573144173),(1480,14698569890),(1510,1008908579635978298),(1517,1080966176425631856),(1518,139104060407995),(1526,1134999473396588652),(1534,14094393464882962882654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2190742 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xdc3d2822b07b1 0x86c34f8679062a 0x17f4568893b00b6 0x23ec1fd87af114e) (w 0x1643a687470e92 0x1ccc03381f50e8a 0xaac04382770016 0xf4167811306f2)) (q (w 0x16e0038751009e 0x12bc0fc80e700f5 0xf4167811300b6 0x1604027800b0206) (w 0x85c003875100b2 0x9dc416403d80ce 0x1d4402780870b02 0xf437b8067000e))) (q (q (w 0xf42c0804c807b 0x1ccc003804f0ea2 0x236c3a4404d8016 0xf43a981db009a) (w 0x164043874d0e8a 0x1ccc0038751009e 0x8c425b40078016 0x14243c28229045e)) (q (w 0x29ec01c400b800e 0xa0400282888073 0x28c017889a800b 0xf6c1ec84e5114e) (w 0x19cc432867b166a 0x26840d087670796 0x1c00187450ef2 0x14d406d8026805f)))) (q (q (q (w 0x242c14582071086 0xf602880030b4e 0x1d8c01e83d70985 0xc3a283cb149a) (w 0x1a9c430850900a2 0x162c36486c71032 0x8c407f8051005e 0xc16a80711576)) (q (w 0x2d1c002402f83fe 0x61c00b8096807b 0x48c3b04017818e 0x20643df84970ee6) (w 0x1362c486c90d9e 0x1de438c81b30ecd 0x1dca027c0070f0a 0x5c02f400b8016))) (q (q (w 0x71c03a4017818e 0x7fc0018a4f12da 0x86010802505aa 0xb5411783b50299) (w 0x59a012c02103fe 0x1344d087190236 0x290c13885090016 0x1414580df02ba)) (q (w 0x41c32881390512 0x49c0018745004a 0xb541148231045e 0x1b5a002c00703fe) (w 0x290c289842b039a 0x9c429787671342 0x2e00380030e8a 0xc3a283e9009d))))) (q (q (q (q (w 0x5cc005877f0282 0x250406380790f0a 0x7fc16a822f0292 0x2e1098007000a) (w 0x2d540ec851317d9 0x2e0c001874507d2 0x16243648819106a 0x2c11482310282)) (q (w 0x7fc16a822f0292 0x28141098007000a 0x27f41094005800a 0x8c42c486c710c2) (w 0xc00b80711576 0x1402882d503fe 0x2e01080070f0a 0xf40b4802f1161))) (q (q (w 0xc0058021002e 0x1413882d503fe 0x2a9c211804e8017 0x1c400587450efe) (w 0xb540028021002e 0x96003800303fe 0x1b241fe883503b1 0x2a9c21185891202)) (q (w 0x2a9c5aa80030e8a 0x8c40058b83004a 0x8400b80711576 0x7fc00182d5000a) (w 0x224c5f64025800e 0x5c03880250f0a 0xc0058b830042 0x1c00282d503fe)))) (q (q (q (w 0x2e003874e800b 0x20643fc8265114d 0x1cba00bc67b07b6 0x161c36480171446) (w 0x1d141fe80030e8a 0x5e29488b10006 0x5a010c8f10e5d 0xc3a28021085a)) (q (w 0x22c405085291162 0x23c439b40038a52 0x14a445880030e4a 0x2c3a001cab104be) (w 0x8a00bc5cf06ce 0x13c412f85290ae6 0xa9400b880c8043 0x13c40108a910b6a))) (q (q (w 0x5e12f85290062 0x1c00b80030e9d 0x5e00384b88007 0x181a010c0070e31) (w 0x1c08c4023800e 0x961f98744800f 0x82017c3ef0e89 0x258c005401b8036)) (q (w 0xc60c180648043 0x27201ec5d901f1 0xb1c57b404d84e2 0xd60ff8034809f) (w 0x8e202cc24b0259 0x4d4403405b8596 0x194c4f1800480bf 0xa2408381c3029a)))))) (q (q (q (q (q (w 0xb141da81ff045e 0x1965c88744800b 0x1d12033c3430e89 0xd243a2406d8696) (w 0x1ce20a874480e3 0x1d1203ac4490e89 0x10643a24079889a 0x206048874480f7)) (q (w 0x1d12043c08b0e89 0xf9c3a24085810a 0x24620d87448117 0x1d1204bca950e89) (w 0xfd43a2409d87e2 0x17401683da8143 0xdf4192865b0c26 0x1162048044805b))) (q (q (w 0x16d42d9807b1019 0x28e040828280bb 0x222058c07b0039 0x5540ee82f30ca2) (w 0x16ea044c2bf0502 0x24405840b59632 0xce0d880328163 0x298a05cc065005d)) (q (w 0x36c11740c18282 0x31e04b809c818b 0x6a05cc0730171 0x21c050401b8482) (w 0x1e2c3e380688193 0x21444fb83b105be 0x1a640682a7053e 0x133a065c067005d)))) (q (q (q (w 0x1b405040cf80e2 0xdbc05e80650096 0x12e07a8091010e 0x1ff41c089450f25) (w 0x34e03985b8817b 0x35626780670039 0x33e23e853b019d 0xe206dc51902a5)) (q (w 0x19c15c80271636 0x2b4267807100da 0x178201cca5f08fa 0x9a056c409080a) (w 0x15dc29d82b90146 0xa7c5a7803914be 0xae4045814e8073 0xa1a045c17b16d6))) (q (q (w 0x28e2bd8483012e 0x28e05183b70115 0x133a034c0690405 0x25a070c06d0906) (w 0x38604380e11002 0x2172071c071005d 0x1b1c28e81b904aa 0x4e403140e590ea)) (q (w 0x14e029809e80c7 0x1f6204fc26907bd 0x20458b40338066 0x19c05080e181c2) (w 0x4ec00b84a28143 0x1cf200bc4610a72 0x19406340e79096 0xdfc0688032818f))))) (q (q (q (q (w 0xce46b89f50a1a 0xdba05cc7db0171 0x7406380d1810e 0x2e4033806d1632) (w 0xb4427f40b980e6 0x1e403a80270302 0x31e17681ff0172 0x2d206ac79b01a9)) (q (w 0x27403384c50aea 0x14ec0138081004a 0xbb405c40258a7a 0x2d6039847d004a) (w 0xffc00080530795 0x1d22029c4bb018e 0x14c39940b988fa 0x36c32f87210172))) (q (q (w 0x142428885170b7e 0x2184364867b100a 0x9a029c5870d8e 0x14f429d802500f2) (w 0x135c0368a7a804b 0xa8c0438181038a 0x1d417680d5004e 0x1cc05a802500f2)) (q (w 0x138c019402588fa 0x1a9c1ac86b50ffa 0x1b2436786c7106a 0x2e61ac8032816b) (w 0x27a03ac075004d 0x1e404e409f8602 0x272063c0730102 0x16bc04381c500ea)))) (q (q (q (w 0x15d4063807310a2 0xc4c17d4075883e 0x250c35283bf0312 0x100c4e940c787f2) (w 0xffc27185f481ab 0x3544c640f181aa 0x20d440284e3091e 0x1e3436481f103e6)) (q (w 0x31a079c11b0b1a 0x1d8a07ac35907fe 0x1ad436486a70172 0x2e636387fd0d9e) (w 0x20d43d886bf0249 0x7bc42e40f98d4e 0x170c4d6821d036a 0x1b1c3fe843d0876))) (q (q (w 0x161c36787bf108e 0x32e03d80ca81ff 0x19ec1e0802b07b5 0xf0c10587f68057) (w 0xd6445381f3131a 0x40e41a84e3100a 0x742015c8050055 0x1ec4dd4105880a)) (q (w 0x24406441118122 0x5ec013801d00e2 0xa0c143806505a6 0x2340ff8b1906de) (w 0x2845048064811b 0x384046807b00ce 0xbfc115406789e2 0xefc1ec83270eae))))))) (q (q (q (q (q (q (w 0x1ff4578868d020a 0x1b4400c88050cf6 0x23621886c90d8e 0xbf401640a187f6) (w 0x295c526889d011e 0xfec1df83c1085a 0x7cc0ea8410805b 0x354047c8a703da)) (q (w 0x201406a8102820b 0x10cc06184648227 0x466511872a8187 0xaac01781990261) (w 0x1d2c46b89f50856 0xa7c2ba85770b72 0x163436387fd116e 0x16343648119034e))) (q (q (w 0x2a4394402f8042 0x1ff40178a59087e 0x163436481190d8e 0x78a017c7530042) (w 0x2a2090c021004a 0x14640294123887e 0x1ff418c86cb046e 0x28842c686c710c2)) (q (w 0x4840d3802104ba 0x1b2428f802f021e 0x1e6a017c0210b1a 0x32c04e89f3010a) (w 0x20c3cd405380f2 0xa7c16185b90506 0x20e0108a1a80f3 0x1ca40ea88a90169)))) (q (q (q (w 0x842c580830d92 0x162c09186c68107 0x22ac2ba8052810b 0x276024819e80a7) (w 0x1b240248041033d 0x6242c688e3101e 0x8401783f91286 0x16e441a88e4805f)) (q (w 0x1c5c14f86c90236 0x7bc124873d0b1a 0x1cc020c78d00ee 0x2d626d80b48093) (w 0x262c2dc80110e29 0x7bc05a873b053e 0x162c0178011935a 0xbc02480730243))) (q (q (w 0x2c541f280e28093 0x2c943de804f028a 0x1ccc2a4804f8282 0x9402985750aee) (w 0x1cc01780491156 0x460088586804b 0x12601780730e9a 0x15d42bb804f0035)) (q (w 0x12403988ab00a6 0x1a0a012c02f004a 0xfe43c680770496 0x62404e40418082) (w 0x1b2447189e70046 0x4842c583f91286 0x1e6a020c02f0082 0x16e42ed81e90bee))))) (q (q (q (q (w 0x2c9414f82bf12ce 0x1cf2024c8ab0aee 0x294402880491152 0x12636486c710c2) (w 0x1b24024880501e9 0x27c3c640498b1a 0x21743018659064a 0x1b2c11b895b064e)) (q (w 0x1ff433d80bb087e 0x162c36486c710c2 0x21743de8548809f 0x8dc4c183270556) (w 0x122028c217087e 0x10410b8493009e 0x31a020c025005e 0x8c4028359062a))) (q (q (w 0x442c383f90d92 0x1ef2008c02f0e9a 0x1b1c3fe801b1602 0x4445585770b0e) (w 0x1d4c01780250082 0x1b2404181188023 0x4ba011c0210b1a 0x7fc01a81270496)) (q (w 0x1cec42382bf0ca6 0x1b2445480b50eda 0x1d342c386cf0f7e 0x8e3a980110046) (w 0x123404c811d0029 0x34c26c879b0916 0x22a40d28733053e 0x201441a845f0b42)))) (q (q (q (w 0x2141d68726802b 0x1b2436387fd002a 0x5608780210b1a 0x9240c0814d025d) (w 0xd4509894f0496 0xe0c14f82bf0ca6 0x4400a88ab0aee 0xea008c7530046)) (q (w 0x259c509894300f2 0x5645585770572 0x284a011c0d71051 0x1c42658a7b0572) (w 0x16ec18280c900da 0x47c0514025853e 0x1e6c00e817b03c2 0xbe14f809100f6))) (q (q (w 0x9418280d100c9 0x1c40134025853e 0x1e6c2ca80790192 0xbc01285770aea) (w 0xa7c012c02f0b72 0x170430b80da805f 0x10c400c808d0056 0x1ff436480f707f6)) (q (w 0x94010858b0d8e 0x12ec008825d053e 0x1ce428880fe804b 0x940d340358e7a) (w 0x18427180b8804b 0x1b2441a87650ec6 0x64405680ea8077 0x37410788f701da)))))) (q (q (q (q (q (w 0x235c39486ff03da 0x27a2020c0210b42 0x3b42e081910a3a 0x11c107805511ee) (w 0x1ddc38081ed01ba 0x10dc01080410e56 0x18b4402825d0076 0x1b1c31b87fd0d92)) (q (w 0x842c586d10d1a 0x9401180250022 0x842c586c70ffa 0x1bc38840238022) (w 0x2632012c7250df6 0x45401f848f1252 0x1c24023811b01da 0x94054823d0de6))) (q (q (w 0x1b1c364862d106a 0x8c2c386d10d1a 0x1bc380403b8022 0x18b401d872b0e2e) (w 0xee01185870d92 0x1b2431684370049 0xec00880230b0e 0x960ba83c08047)) (q (w 0x293201dc3fb062d 0xc9c42e803f819a 0x1c94020c431102a 0x1ff443080bb1442) (w 0xbc12e85890d8e 0x32024c0210022 0x192c14c818d0026 0xb9c2ff8813014a)))) (q (q (q (w 0x16840f682210236 0x2a6431b86cf0bd6 0x362c486c70ffa 0x20ec35884e90419) (w 0x7b408d800d0a2e 0x1ac2d087250e22 0x1ff4364862d04ba 0x12a006c5890d8e)) (q (w 0x22c00e4013853e 0x11f401c80cf00f6 0x2ec02040398f36 0x162436388610ffa) (w 0x144407f88fe8083 0x10400980390e4e 0x8c008800d1442 0x36010804904ba))) (q (q (w 0x1f6424681010065 0x1d8c0bc806109c6 0x288405a87288027 0x3412e80210b12) (w 0x8e0898728801b 0x360d3800d021d 0x2172019c9cd0205 0x2a245828327017e)) (q (w 0x85c3de80c1179a 0x10f442e40398556 0x1ce442388ff036a 0xe650782170072) (w 0x3044748b071131 0x142415584a90f7a 0x262c0a085c10b8a 0x10dc124806308fa))))) (q (q (q (q (w 0x7fc01d802e8083 0x22b401c4049853e 0x1ff436787bf0b8a 0x27a201cc5870d8e) (w 0x2734023820f051a 0x22b401a404b83de 0x1ff402480410072 0x343a385870d8e)) (q (w 0x65438840398022 0x11c01240418df6 0x32a012c70b0dea 0x7424184cf073e) (w 0x25c03280270f36 0xec00ec081010e 0x259c50981810062 0xafc32981ff129e))) (q (q (w 0x7c0208025053e 0x2014363800d0072 0x9600885870d92 0x1bec00982430065) (w 0x1a9c31688350ec6 0x1ff436786b50d92 0x1cea009c5870d8e 0x40c37f4033816a)) (q (w 0x18b440289cd0096 0xad450782b30d92 0xe62c386c70ffa 0x90c37f80f101f1) (w 0x1e4c2ff865f0072 0x283c01982b3056a 0x1b2440288351316 0xce2c386c70ffa)))) (q (q (q (w 0x89c4e5817f030d 0x194c0ff87a91426 0xee124829f057e 0xec5fe80390069) (w 0x9400680130066 0x442c386c70ffa 0x3e412186fe8073 0xe439987e50cbe)) (q (w 0xb2401d8a0f10fa 0x1ff4364800d0066 0x9400985870d8e 0x24a405640338022) (w 0x1c54475811b0782 0x20142d080b50012 0x1b2431688350036 0x940098033003e))) (q (q (w 0x72004c0110b0e 0x259c50981810062 0xafc32981ff129e 0x1443b04013853e) (w 0x23fc3fe88610702 0x4c2c3843f0d8e 0x4409b801103fe 0x218401f401d801a)) (q (w 0x145c43a86c710ba 0x254421885870a32 0x9610b825d0026 0x21d4193807f0001) (w 0x1ac10b8493179a 0x1b1c3fe8a0f10c2 0xd447f40338b0e 0x7401280330e72)))))))) (q (q (q (q (q (q (w 0x96008800d0012 0x283c21b88ff0001 0x1ff443082b3056a 0x1ac10b85870d8e) (w 0x24006801d004a 0x161c23a86c68003 0x284a000c0010022 0x1dc4d64009857e)) (q (w 0x92403b87e6803b 0x1c0445286c7001a 0x1d7c00940258002 0x201402281028067) (w 0xcc3bb88a50d92 0x1b24402802517b6 0x1c043b2800d114a 0x72012c0110002))) (q (q (w 0x400680250496 0x11c05383c68003 0x7600082c0801b 0x1a012c9d50205) (w 0x1e0c00980e9001a 0x1d7c3168243003a 0x1c1c45286c9100a 0x3600880010ed6)) (q (w 0x1e3be84db000d 0x40088783001a 0x10b446080ee801b 0xce03580d507f6) (w 0x3bc18984390265 0x1b3c3df861b10de 0x26d44ea86d10d1a 0x1b2441a88c1100a)))) (q (q (q (w 0x161c36388610432 0xcc00989b2806b 0x201441a801d001a 0x1a3436388610d92) (w 0x443b585870da2 0x1e0c00380010f06 0x263a000c0010022 0x2ca4013839b002e)) (q (w 0x43429c847d012a 0x8a003c1f914de 0x1c2c586c91442 0x1e010800105d6) (w 0x26e401b828d0e71 0x27540618871121e 0x361fd82cd0ebe 0x17c00680350e4d))) (q (q (w 0x20143af83fb07fe 0x841758095126a 0x20144ea808e801b 0x1b443468835001a) (w 0x1b3c3df86c70c6e 0x3dc01085890d92 0x2014082400d8002 0xbac2c686c9106a)) (q (w 0x4006831d0042 0x220a003c10f000e 0x2032006c2490126 0xbd408584d506ce) (w 0x36401e82291516 0x2b34055837302ca 0x2dc44185cf073e 0x341f682490596))))) (q (q (q (q (w 0x3644182cb0b9e 0x4f44f681a9066d 0x342118421142a 0x3600080070596) (w 0x85c175802d03b1 0x9c05f89e30926 0xb2c2e7839f14de 0x201441a80071106)) (q (w 0x1b1c43086c90cf6 0x4342c686d10d1a 0x39c000800d0036 0x37c2c680050d8e) (w 0x434537802702ca 0x173c1cf800d0036 0x400388830596 0x1bf41fd8668800b))) (q (q (w 0x280c11740118ec2 0x4400d8497024e 0x1642c686cf0f7e 0xbac0ad8acd02ca) (w 0x173c1cf85090036 0x400388830596 0x1cca009c00d000a 0x1400981091356)) (q (w 0x4006801b000e 0x2144058888a8003 0x222002c05d09fa 0x28407b4007853e) (w 0x2a006c0210b1a 0x1a400740138002 0xafc43f400f81f6 0x2c1c18249053e)))) (q (q (q (w 0x69c00540178026 0x34017801d802e 0x12ec00b800b0aa2 0x14ac2d6400d8026) (w 0x96c00a8bdd075e 0x2c00688ab0b1a 0x5c009802109e2 0x8e5108726801b)) (q (w 0x162c36387fd06c5 0x3400580170042 0x1b1c44084a2801b 0x10dc535858b063e) (w 0xb63c6800a804f 0x5c39281ed0042 0x15cc0108027005f 0x340028023095a))) (q (q (w 0x36009800b002e 0xac02186170179 0x202c36486c7064e 0xfec2c586cb0032) (w 0x9740178019887e 0x2c010800d003a 0x1d4069400d802e 0x8e20f8577053e)) (q (w 0x10fc01085ed00ad 0x34007801d0046 0x4c2de800b002e 0x3e02681e2801b) (w 0x1d4c02689350059 0x5c009800d0042 0xbdc0f280b0801b 0x92c42880fd17ba)))))) (q (q (q (q (q (w 0x194c00380870102 0x142bb829f057e 0x34033860e802f 0x6200ec0130006) (w 0x66006801f0036 0x9e3a9800d140e 0x2cc58b8a390189 0xc42b980af13f2)) (q (w 0x241708bdd129e 0xa7c15f865303fe 0xc278801d004e 0xe0058013001a) (w 0x3417580170c1d 0x94200bc0030026 0x1cec00d858f01ca 0x76006842d003e))) (q (q (w 0x7e38882a106f5 0x3400f801d0ea5 0x125c3f6812a803b 0x21840de81f3022e) (w 0x1b3c36388a70f7e 0x1642c680110d92 0x142429a801b017e 0x2cfc458805b103a)) (q (w 0x85c006801d0596 0x5c001800b0026 0x41c0f281868023 0x1ea411781af05ee) (w 0x24003824b14b6 0xa7c15f865303fe 0xe00980030022 0x2600c800781ee)))) (q (q (q (w 0x2844014825d00f9 0x9c402886105fa 0x1b1c407805f11c6 0x163c0f683fb0d92) (w 0x8421680090e62 0x8400780070006 0x1232003c0010006 0x10dc0544009841a)) (q (w 0x2014012400f8e52 0x1b1c007858b0d92 0xc07b80210b16 0x20d43168008801f) (w 0x46c11d81d30d92 0x1c743be81ed0b1a 0x168407b800f0e62 0xbac0018021001a))) (q (q (w 0x4441434003800e 0x15dc14f80e117ba 0xc30784f1000a 0x4006800705d6) (w 0x6c07940018016 0x1c32001c74b001a 0x6a001c003001a 0x8c1c14005801a)) (q (w 0xe00580010006 0xbb2003c9ab0135 0x2f7400a89430a56 0x26455857309e2) (w 0x400480070e65 0x4c04d80050006 0x263418387f68003 0xea411189ad03e6))))) (w 0xd642c386c91032 0x1d42001c5870d92 0x580030002 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h32 h36 h42 h43 h44 h49 h50 h52 h58 h59 h61 h64 h90 h96 h100 h107 h114 h123 h125 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u49 := negOk (f:=f) (i:=49) (fun eq => h49 ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s2190742 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z1257 121),(R u42 Z2335 42),Z3384⟩,⟨(R Z602 u5 5),(R Z1476 u125 125),(R u121 Z2529 121),Z3739⟩,⟨(R u1 Z798 1),(R u1 Z1653 1),(R Z2801 u114 114),Z4028⟩,⟨Z1045,(R u7 Z1968 7),(R u121 Z2973 121),Z4163⟩⟩,⟨⟨(R u71 Z311 71),(R Z1344 u59 59),(R Z2376 u106 106),Z3512⟩,⟨(R u6 Z644 6),Z1516,Z2630,Z3787⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R u43 Z1760 43),Z2823,(R (R Z4065 u36 36) u100 100)⟩,⟨(R u70 Z1100 70),Z2005,Z3158,(R u70 Z1100 70)⟩⟩,⟨⟨(R u42 (R u26 Z431 26) 42),(R u26 Z1390 26),Z2396,Z3581⟩,⟨(R u7 Z691 7),(R u96 Z1562 96),(R (R Z2725 u49 49) u61 61),Z3840⟩,⟨Z933,Z1884,Z2847,Z4088⟩,⟨(R u71 Z1146 71),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 Z1146 71)⟩⟩,⟨⟨Z506,Z1431,Z2437,Z3670⟩,⟨(R u71 Z729 71),(R u96 Z1614 96),(R u50 Z2759 50),Z3878⟩,⟨Z998,(R u6 Z1925 6),Z2898,Z4141⟩,⟨(R u96 Z1200 96),Z2306,Z3321,(R u96 Z1200 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u26 Z1274 26),(R u42 Z2342 42),Z3390⟩,⟨Z613,(R Z1480 u125 125),(R u50 Z2560 50),Z3759⟩,⟨(R u65 Z832 65),(R u65 Z1679 65),Z2806,Z4033⟩,⟨Z1057,(R u7 Z1977 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4167⟩⟩,⟨⟨(R u1 Z370 1),(R Z1371 u123 123),(R Z2381 u106 106),Z3546⟩,⟨(R u70 Z661 70),(R Z1532 u90 90),(R Z2646 u123 123),Z3806⟩,⟨Z900,(R (R (R Z1794 u67 67) u100 100) u107 107),Z2834,Z4072⟩,⟨Z1110,(R (R Z2033 u8 8) u36 36),(R (R Z3183 u58 58) u61 61),Z1110⟩⟩,⟨⟨(R u42 (R u26 Z440 26) 42),(R u96 Z1406 96),Z2410,Z3596⟩,⟨(R u7 Z700 7),(R u96 Z1566 96),Z2733,Z3859⟩,⟨Z942,Z1892,Z2854,(R (R Z4107 u36 36) u100 100)⟩,⟨(R u71 Z1153 71),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),(R (R Z3237 u59 59) u61 61),(R u71 Z1153 71)⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z1440,Z2468,Z3708⟩,⟨Z739,(R u96 Z1621 96),(R u50 Z2765 50),Z3882⟩,⟨Z1004,(R u70 Z1941 70),Z2908,Z4145⟩,⟨(R Z1212 u72 72),Z2315,Z3333,(R Z1212 u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R u26 Z1293 26) u58 58),Z2353,Z3427⟩,⟨Z622,(R u26 Z1488 26),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3775⟩,⟨(R u26 Z847 26),(R u42 Z1698 42),Z2811,Z4040⟩,⟨(R u6 Z1074 6),(R u71 Z1993 71),Z3092,(R u6 Z1074 6)⟩⟩,⟨⟨(R u65 Z396 65),Z1375,Z2385,Z3568⟩,⟨(R u70 Z670 70),Z1547,Z2691,Z3827⟩,⟨Z907,Z1860,Z2838,Z4076⟩,⟨(R u7 Z1124 7),Z2051,Z3204,(R u7 Z1124 7)⟩⟩,⟨⟨Z474,Z1410,Z2418,Z3610⟩,⟨(R u7 Z706 7),Z1571,(R Z2748 u125 125),Z3863⟩,⟨Z952,(R u6 Z1909 6),Z2859,(R (R Z4111 u36 36) u100 100)⟩,⟨Z1163,(R (R (R Z2271 u100 100) u106 106) u107 107),(R (R (R Z3260 u123 123) u125 125) u128 128),Z1163⟩⟩,⟨⟨Z571,Z1457,Z2479,Z3716⟩,⟨(R u96 Z771 96),(R u96 Z1634 96),Z2781,Z4015⟩,⟨(R Z1025 u5 5),(R u70 Z1949 70),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u61 61),Z4155⟩,⟨(R u57 (R u26 Z1225 26) 57),(R Z2325 u125 125),Z3341,(R u57 (R u26 Z1225 26) 57)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1328,Z2363,Z3445⟩,⟨Z633,(R Z1505 u32 32),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3782⟩,⟨(R u50 Z858 50),(R (R (R (R Z1743 u66 66) u100 100) u106 106) u114 114),Z2815,Z4045⟩,⟨(R u70 Z1093 70),(R u71 Z2000 71),(R (R Z3100 u123 123) u128 128),(R u70 Z1093 70)⟩⟩,⟨⟨(R u65 Z412 65),Z1383,(R u43 Z2389 43),Z3574⟩,⟨(R u70 Z677 70),Z1553,(R (R Z2699 u100 100) u114 114),Z3833⟩,⟨Z926,(R Z1875 u5 5),Z2843,Z4084⟩,⟨(R u7 Z1130 7),(R u121 Z2107 121),(R (R Z3208 u125 125) u128 128),(R u7 Z1130 7)⟩⟩,⟨⟨(R u43 Z490 43),(R u96 Z1420 96),(R Z2430 u107 107),Z3645⟩,⟨(R u71 Z721 71),Z1576,Z2753,Z3874⟩,⟨Z984,(R u6 Z1920 6),Z2889,Z4136⟩,⟨Z1193,(R (R Z2297 u41 41) u61 61),Z3317,Z1193⟩⟩,⟨⟨Z580,Z1465,(R Z2486 u128 128),Z3722⟩,⟨(R u96 Z781 96),(R (R u96 Z1638 96) u128 128),Z2788,Z4023⟩,⟨Z1037,Z1958,(R u121 Z2942 121),Z4159⟩,⟨(R u57 Z1232 57),Z2329,Z3375,(R u57 Z1232 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u121 Z1258 121),(R u42 Z2336 42),Z3385⟩,⟨Z609,(R Z1477 u125 125),(R u121 Z2531 121),Z3749⟩,⟨(R u65 Z821 65),(R u65 Z1670 65),(R Z2802 u114 114),Z4029⟩,⟨Z1048,(R u7 Z1971 7),(R (R (R Z2998 u90 90) u106 106) u114 114),Z4164⟩⟩,⟨⟨(R u71 Z312 71),(R Z1345 u59 59),(R Z2377 u106 106),Z3515⟩,⟨(R u6 Z647 6),Z1517,(R Z2641 u123 123),Z3789⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R u43 Z1763 43),Z2824,Z4068⟩,⟨(R u70 Z1102 70),Z2011,(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 Z1102 70)⟩⟩,⟨⟨(R u26 Z433 26),(R u26 Z1391 26),Z2398,Z3589⟩,⟨(R u7 Z694 7),(R u96 Z1563 96),(R (R Z2726 u49 49) u61 61),Z3841⟩,⟨Z935,Z1886,Z2849,Z4089⟩,⟨(R u71 Z1148 71),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 Z1148 71)⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z1433,(R (R Z2456 u44 44) u64 64),Z3689⟩,⟨(R u71 Z730 71),(R u96 Z1615 96),(R u50 Z2760 50),Z3879⟩,⟨Z1001,(R u70 Z1935 70),Z2904,Z4142⟩,⟨Z1202,Z2307,Z3327,Z1202⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u26 Z1277 26),Z2345,Z3422⟩,⟨Z616,Z1481,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3760⟩,⟨(R u65 Z835 65),(R u65 Z1684 65),Z2807,Z4034⟩,⟨(R u6 Z1069 6),(R u7 Z1978 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u6 Z1069 6)⟩⟩,⟨⟨(R u1 Z373 1),(R Z1372 u123 123),Z2382,Z3563⟩,⟨(R u70 Z664 70),Z1534,Z2678,Z3823⟩,⟨Z902,(R (R (R Z1796 u67 67) u100 100) u107 107),Z2835,Z4073⟩,⟨(R u7 Z1116 7),(R (R Z2034 u8 8) u36 36),(R (R Z3184 u58 58) u64 64),(R u7 Z1116 7)⟩⟩,⟨⟨Z448,(R u96 Z1407 96),Z2411,Z3598⟩,⟨(R u7 Z701 7),(R u96 Z1567 96),Z2736,Z3860⟩,⟨(R Z945 u67 67),Z1895,Z2855,(R (R Z4108 u36 36) u100 100)⟩,⟨(R u71 Z1155 71),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3257,(R u71 Z1155 71)⟩⟩,⟨⟨Z527,(R Z1450 u61 61),Z2470,Z3710⟩,⟨Z746,(R u96 Z1624 96),(R u50 Z2766 50),Z3883⟩,⟨Z1013,(R u70 Z1944 70),(R Z2909 u128 128),Z4146⟩,⟨Z1216,Z2317,Z3335,Z1216⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R u26 Z1294 26) u58 58),Z2357,Z3430⟩,⟨Z625,Z1490,Z2594,Z3776⟩,⟨(R u50 Z852 50),(R u50 (R u42 Z1701 42) 50),Z2812,Z4042⟩,⟨(R u6 Z1077 6),(R u71 Z1994 71),Z3093,(R u6 Z1077 6)⟩⟩,⟨⟨(R u65 Z399 65),(R u26 Z1377 26),Z2386,Z3569⟩,⟨(R u70 Z673 70),Z1549,(R (R Z2694 u100 100) u114 114),Z3828⟩,⟨Z911,Z1866,Z2839,(R (R Z4078 u36 36) u100 100)⟩,⟨(R u7 Z1126 7),(R (R Z2059 u72 72) u100 100),(R (R Z3205 u125 125) u128 128),(R u7 Z1126 7)⟩⟩,⟨⟨(R u43 Z478 43),Z1411,Z2422,Z3613⟩,⟨(R u71 Z714 71),Z1572,(R Z2750 u125 125),Z3866⟩,⟨(R Z973 u52 52),(R u6 Z1912 6),(R (R Z2880 u52 52) u64 64),(R (R Z4112 u36 36) u100 100)⟩,⟨(R (R Z1184 u8 8) u32 32),(R (R (R Z2273 u100 100) u106 106) u107 107),(R (R Z3261 u125 125) u128 128),(R (R Z1184 u8 8) u32 32)⟩⟩,⟨⟨Z574,Z1459,(R Z2482 u128 128),Z3718⟩,⟨(R u96 Z775 96),(R (R u96 Z1635 96) u128 128),Z2782,Z4017⟩,⟨Z1032,(R u70 Z1950 70),(R u121 Z2932 121),Z4156⟩,⟨(R u57 (R u26 Z1226 26) 57),(R Z2326 u125 125),Z3351,(R u57 (R u26 Z1226 26) 57)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1330,Z2365,Z3469⟩,⟨(R u6 Z635 6),(R u96 Z1509 96),Z2624,Z3783⟩,⟨(R u50 (R u26 Z860 26) 50),(R (R (R Z1744 u66 66) u106 106) u114 114),Z2817,Z4046⟩,⟨(R u70 Z1095 70),(R u71 Z2002 71),(R (R Z3101 u123 123) u128 128),(R u70 Z1095 70)⟩⟩,⟨⟨Z417,Z1384,Z2390,Z3575⟩,⟨(R u70 Z679 70),(R Z1555 u32 32),Z2700,Z3835⟩,⟨Z928,Z1880,Z2844,Z4085⟩,⟨(R u71 Z1139 71),(R u121 Z2109 121),(R Z3209 u125 125),(R u71 Z1139 71)⟩⟩,⟨⟨(R u43 Z493 43),Z1421,(R Z2431 u107 107),Z3651⟩,⟨(R u71 Z723 71),Z1578,(R u50 Z2754 50),Z3875⟩,⟨Z992,(R u6 Z1921 6),Z2891,Z4137⟩,⟨(R u96 Z1194 96),(R (R Z2299 u41 41) u61 61),Z3318,(R u96 Z1194 96)⟩⟩,⟨⟨Z590,Z1466,(R Z2487 u128 128),Z3733⟩,⟨(R u96 Z784 96),(R (R u96 Z1639 96) u128 128),Z2793,Z4024⟩,⟨Z1039,(R u7 Z1962 7),(R u121 Z2943 121),Z4160⟩,⟨(R u57 Z1234 57),(R u42 Z2330 42),Z3376,(R u57 Z1234 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z1260 121),(R u42 Z2340 42),Z3386⟩,⟨Z610,(R Z1478 u125 125),(R u121 Z2532 121),Z3756⟩,⟨(R u65 Z824 65),(R u65 Z1673 65),(R Z2804 u114 114),Z4030⟩,⟨(R Z1051 u69 69),(R u7 Z1974 7),Z3052,Z4165⟩⟩,⟨⟨(R u71 Z313 71),(R Z1346 u59 59),(R Z2378 u106 106),Z3519⟩,⟨(R u6 Z650 6),(R u96 Z1522 96),(R Z2642 u123 123),Z3801⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R (R Z1769 u3 3) u36 36),Z2829,Z4069⟩,⟨(R u70 Z1103 70),Z2019,(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 Z1103 70)⟩⟩,⟨⟨(R u42 Z434 42),Z1395,(R u43 Z2399 43),Z3591⟩,⟨(R u7 Z695 7),(R u96 Z1564 96),Z2729,Z3854⟩,⟨Z937,Z1889,Z2850,(R (R Z4104 u36 36) u100 100)⟩,⟨(R u71 Z1150 71),(R (R u42 (R Z2142 u41 41) 42) u58 58),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 Z1150 71)⟩⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z1434,(R (R Z2458 u44 44) u64 64),Z3696⟩,⟨(R u71 Z732 71),(R u96 Z1616 96),Z2762,Z3880⟩,⟨Z1002,(R u70 Z1938 70),(R Z2906 u128 128),Z4143⟩,⟨(R u96 Z1204 96),Z2309,Z3328,(R u96 Z1204 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R u26 Z1291 26) u58 58),(R u42 Z2346 42),Z3424⟩,⟨Z618,(R u26 Z1486 26),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3762⟩,⟨Z840,Z1687,Z2808,(R (R Z4036 u36 36) u100 100)⟩,⟨(R u6 Z1071 6),(R u71 Z1988 71),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u6 Z1071 6)⟩⟩,⟨⟨(R u1 Z379 1),(R Z1373 u123 123),(R u43 Z2383 43),Z3564⟩,⟨(R u70 Z667 70),Z1545,Z2680,Z3824⟩,⟨Z903,(R (R (R Z1797 u67 67) u100 100) u107 107),Z2836,Z4074⟩,⟨(R u7 Z1118 7),Z2039,Z3201,(R u7 Z1118 7)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),(R u96 Z1408 96),Z2412,Z3602⟩,⟨(R u7 Z703 7),(R u96 Z1569 96),Z2742,Z3861⟩,⟨(R Z947 u67 67),(R Z1901 u69 69),Z2856,(R (R Z4109 u36 36) u100 100)⟩,⟨(R u71 Z1156 71),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u71 Z1156 71)⟩⟩,⟨⟨Z528,(R Z1451 u61 61),Z2472,Z3712⟩,⟨Z752,(R u96 Z1625 96),(R u50 Z2770 50),Z3884⟩,⟨Z1019,(R u70 Z1946 70),(R Z2910 u128 128),Z4153⟩,⟨(R u57 (R u26 Z1220 26) 57),Z2320,Z3337,(R u57 (R u26 Z1220 26) 57)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u26 Z1295 26) u58 58),Z2358,Z3441⟩,⟨(R Z627 u69 69),(R u26 Z1499 26),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3778⟩,⟨(R u50 (R u26 Z854 26) 50),(R u50 (R u42 Z1710 42) 50),Z2813,Z4043⟩,⟨(R u70 Z1086 70),(R u71 Z1997 71),Z3098,(R u70 Z1086 70)⟩⟩,⟨⟨(R u65 Z405 65),(R u26 Z1378 26),(R u43 Z2387 43),Z3570⟩,⟨(R u70 Z674 70),Z1550,(R (R Z2696 u100 100) u114 114),Z3829⟩,⟨Z913,Z1869,Z2840,Z4081⟩,⟨(R u7 Z1127 7),(R (R Z2060 u72 72) u100 100),(R (R Z3206 u125 125) u128 128),(R u7 Z1127 7)⟩⟩,⟨⟨Z480,(R u96 Z1418 96),Z2424,Z3620⟩,⟨(R u71 Z717 71),Z1573,(R Z2751 u125 125),Z3868⟩,⟨(R Z977 u52 52),(R u6 Z1915 6),(R (R Z2881 u52 52) u64 64),Z4132⟩,⟨(R (R Z1187 u8 8) u32 32),Z2276,(R (R Z3262 u123 123) u128 128),(R (R Z1187 u8 8) u32 32)⟩⟩,⟨⟨Z578,Z1460,(R Z2484 u128 128),Z3719⟩,⟨(R u96 Z777 96),(R (R u96 Z1636 96) u128 128),Z2783,Z4018⟩,⟨Z1034,(R u70 Z1951 70),(R u121 Z2933 121),Z4157⟩,⟨(R u57 Z1229 57),(R Z2327 u125 125),Z3372,(R u57 Z1229 57)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1333,Z2369,Z3472⟩,⟨(R u6 Z638 6),(R u96 Z1510 96),Z2626,Z3784⟩,⟨(R u50 (R u26 Z863 26) 50),(R (R (R (R Z1745 u66 66) u100 100) u106 106) u114 114),Z2820,Z4047⟩,⟨(R u70 Z1097 70),(R u71 Z2003 71),(R Z3102 u123 123),(R u70 Z1097 70)⟩⟩,⟨⟨Z421,Z1385,Z2392,Z3578⟩,⟨Z682,(R Z1558 u32 32),(R (R Z2721 u49 49) u61 61),Z3837⟩,⟨Z929,Z1881,Z2845,Z4086⟩,⟨(R u71 Z1142 71),(R u42 Z2135 42),Z3211,(R u71 Z1142 71)⟩⟩,⟨⟨(R Z495 u3 3),Z1428,(R Z2433 u107 107),Z3661⟩,⟨(R u71 Z726 71),Z1579,Z2755,Z3876⟩,⟨Z995,(R u6 Z1923 6),Z2892,Z4138⟩,⟨Z1196,(R (R Z2301 u41 41) u61 61),Z3319,Z1196⟩⟩,⟨⟨Z599,Z1468,(R u121 Z2525 121),Z3735⟩,⟨(R Z787 u72 72),(R u1 Z1644 1),Z2794,Z4026⟩,⟨Z1041,(R u7 Z1965 7),(R u121 Z2944 121),Z4161⟩,⟨(R u57 Z1235 57),Z2332,Z3380,(R u57 Z1235 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z1261 121),(R u42 Z2341 42),Z3388⟩,⟨Z612,(R Z1479 u125 125),(R Z2537 u114 114),Z3758⟩,⟨(R u65 Z830 65),(R u65 Z1676 65),(R Z2805 u114 114),Z4031⟩,⟨(R Z1053 u69 69),(R u7 Z1976 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4166⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1370 u123 123),(R Z2380 u106 106),Z3545⟩,⟨(R u6 Z653 6),(R u96 Z1523 96),(R Z2644 u123 123),Z3803⟩,⟨Z898,Z1784,Z2833,Z4071⟩,⟨Z1105,Z2025,(R (R (R Z3181 u58 58) u61 61) u64 64),Z1105⟩⟩,⟨⟨(R u42 (R u26 Z437 26) 42),(R Z1400 u32 32),(R u43 Z2401 43),Z3593⟩,⟨(R u7 Z697 7),(R u96 Z1565 96),Z2730,Z3858⟩,⟨Z939,Z1890,Z2853,(R (R Z4105 u36 36) u100 100)⟩,⟨(R u71 Z1152 71),(R (R (R u42 Z2143 42) u44 44) u58 58),(R (R Z3236 u59 59) u64 64),(R u71 Z1152 71)⟩⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z1439,Z2462,Z3707⟩,⟨Z735,(R u96 Z1618 96),(R u50 Z2764 50),Z3881⟩,⟨Z1003,(R u70 Z1940 70),(R Z2907 u128 128),Z4144⟩,⟨(R u96 Z1207 96),Z2311,Z3331,(R u96 Z1207 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R u26 Z1292 26) u58 58),(R u42 Z2348 42),Z3425⟩,⟨Z619,(R u26 Z1487 26),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3763⟩,⟨Z845,Z1693,Z2810,Z4039⟩,⟨(R u6 Z1073 6),(R u71 Z1991 71),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u6 Z1073 6)⟩⟩,⟨⟨(R u1 Z385 1),(R Z1374 u123 123),Z2384,Z3566⟩,⟨(R u70 Z668 70),Z1546,Z2682,Z3826⟩,⟨Z905,Z1852,Z2837,Z4075⟩,⟨(R u7 Z1120 7),Z2045,Z3202,(R u7 Z1120 7)⟩⟩,⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),Z1409,Z2416,Z3606⟩,⟨(R u7 Z704 7),(R u96 Z1570 96),(R Z2747 u125 125),Z3862⟩,⟨Z951,Z1905,Z2858,(R (R Z4110 u36 36) u100 100)⟩,⟨Z1158,Z2268,(R (R (R Z3259 u123 123) u125 125) u128 128),Z1158⟩⟩,⟨⟨Z560,Z1456,Z2476,Z3713⟩,⟨(R (R Z760 u8 8) u32 32),(R u96 Z1630 96),(R u50 Z2771 50),Z3885⟩,⟨Z1022,(R u70 Z1947 70),(R Z2911 u128 128),Z4154⟩,⟨(R u57 (R u26 Z1223 26) 57),(R Z2323 u125 125),Z3339,(R u57 (R u26 Z1223 26) 57)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1322,Z2359,Z3443⟩,⟨(R Z628 u69 69),(R u26 Z1500 26),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3780⟩,⟨(R u26 Z856 26),(R (R (R Z1742 u66 66) u100 100) u114 114),Z2814,Z4044⟩,⟨(R u70 Z1091 70),(R u71 Z1999 71),(R (R Z3099 u123 123) u128 128),(R u70 Z1091 70)⟩⟩,⟨⟨(R u65 Z411 65),(R u26 Z1379 26),(R u43 Z2388 43),Z3572⟩,⟨(R u70 Z676 70),Z1552,(R (R Z2697 u100 100) u114 114),Z3830⟩,⟨Z916,(R Z1874 u5 5),Z2841,Z4082⟩,⟨(R u7 Z1129 7),(R (R Z2062 u72 72) u100 100),(R (R Z3207 u125 125) u128 128),(R u7 Z1129 7)⟩⟩,⟨⟨(R u43 Z484 43),(R u96 Z1419 96),(R Z2429 u107 107),Z3644⟩,⟨(R u71 Z720 71),Z1575,(R Z2752 u125 125),Z3873⟩,⟨Z978,(R u6 Z1918 6),Z2886,Z4135⟩,⟨(R u96 Z1191 96),Z2278,(R (R Z3263 u123 123) u125 125),(R u96 Z1191 96)⟩⟩,⟨⟨Z579,Z1462,(R Z2485 u128 128),Z3721⟩,⟨Z778,(R (R u96 Z1637 96) u128 128),Z2787,(R (R Z4020 u36 36) u100 100)⟩,⟨Z1035,Z1952,(R u121 Z2934 121),Z4158⟩,⟨(R u57 Z1231 57),(R Z2328 u125 125),Z3373,(R u57 Z1231 57)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1334,Z2371,Z3509⟩,⟨(R u6 Z642 6),(R u96 Z1511 96),Z2627,Z3786⟩,⟨Z872,Z1746,Z2821,Z4063⟩,⟨(R u70 Z1099 70),(R u71 Z2004 71),(R (R Z3103 u123 123) u128 128),(R u70 Z1099 70)⟩⟩,⟨⟨(R u26 Z424 26),(R u26 Z1389 26),(R u43 Z2394 43),Z3579⟩,⟨Z686,(R u96 Z1561 96),(R (R Z2722 u49 49) u61 61),Z3839⟩,⟨Z931,Z1883,Z2846,Z4087⟩,⟨(R u71 Z1144 71),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3231,(R u71 Z1144 71)⟩⟩,⟨⟨Z503,Z1430,Z2435,Z3663⟩,⟨(R u71 Z727 71),Z1586,(R u50 Z2758 50),Z3877⟩,⟨Z996,(R u6 Z1924 6),Z2897,Z4139⟩,⟨(R u96 Z1198 96),(R (R Z2302 u41 41) u61 61),Z3320,(R u96 Z1198 96)⟩⟩,⟨⟨(R Z601 u5 5),Z1471,(R u121 Z2528 121),Z3737⟩,⟨Z792,(R u1 Z1647 1),(R Z2800 u114 114),Z4027⟩,⟨Z1043,(R u7 Z1967 7),(R (R (R u121 Z2945 121) u123 123) u125 125),Z4162⟩,⟨(R u121 Z1255 121),(R u42 Z2334 42),Z3382,(R u121 Z1255 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
