import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s2457215 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 109961363914776) (lf 548883) (lf 548883)) (lf 129204361715875) (lf 14832738501) (lf 25233924152)) (node (lf 1695903) (lf 12685041813) (lf 122610379350227) (lf 3244315)) (node (lf 50031738740763) (lf 16980091037) (lf 811043) (lf 3375461)) (node (lf 11476967587) (lf 4899528771) (lf 13429788191944845393964) (lf 14630821978))) (node (node (node (lf 565253) (lf 138549740404776) (lf 565253) (lf 565253)) (lf 15906218155) (lf 14966989007) (lf 1139544861982818492)) (node (lf 3422740499) (lf 11437233557518980268054) (lf 139103322218653) (lf 3522871)) (node (lf 2214830101) (lf 12819292319) (lf 1603340847549022244) (lf 3285391)) (node (lf 774711505958748292) (lf 1477220814650114056) (lf 13503516619794991923246) (lf 10201653272))) (node (node (node (lf 79791760533807327459983364) (lf 136351925076026) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819226795) (lf 14027448521) (lf 3187075)) (node (lf 1237015) (lf 34638710399003) (lf 8523603999) (lf 3408201)) (node (lf 2080595991) (lf 12752224416) (lf 1071984270166769830) (lf 3187075)) (node (lf 100617059360931) (lf 8560262142083443769480) (lf 140203773452495) (lf 16644104312))) (node (node (node (lf 1417373) (lf 126458870415456) (lf 1417373) (lf 1417373)) (lf 1450153) (lf 22952001558) (lf 3244301)) (node (lf 1253401) (lf 1548349) (lf 193520556703776) (lf 3359063)) (node (lf 53328528793625) (lf 15235375299) (lf 13355938164705535475786) (lf 1089543)) (node (lf 10920724719606218129416) (lf 129207314768067) (lf 129757943038128) (lf 14630920282)))) (node (node (node (node (lf 1597573) (lf 128653061865496) (lf 1597573) (lf 1597573)) (lf 1053937981860438178) (lf 1695823) (lf 16712106200)) (node (lf 139273) (lf 134153036513428) (lf 122610245066907) (lf 3277089)) (node (lf 120407194837147) (lf 69823216705591) (lf 7181459491) (lf 3359079)) (node (lf 15235080355) (lf 6912794691) (lf 139104127639757) (lf 15436128358))) (node (node (node (lf 1613957) (lf 119858981978166) (lf 1613957) (lf 1613957)) (lf 15906349229) (lf 16040714443) (lf 210015244632126)) (node (lf 10403111059) (lf 104465887019174) (lf 1826911) (lf 3391803)) (node (lf 10537361557) (lf 140200551866551) (lf 1612349146651181126) (lf 3359091)) (node (lf 30239724216359) (lf 119311039013063) (lf 16040943823) (lf 12214919222))) (node (node (node (lf 7379454313395251101828) (lf 123158724870216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040583343) (lf 15101206733) (lf 3260675)) (node (lf 2080579607) (lf 11584834534455804051498) (lf 140202833862863) (lf 3162443)) (node (lf 6375858207) (lf 1597507) (lf 15638257833) (lf 3416479)) (node (lf 6715398561535624495238) (lf 58829979607107) (lf 16040960177) (lf 17046757502))) (node (node (node (lf 253969) (lf 139653010145376) (lf 253969) (lf 253969)) (lf 3691405331) (lf 123709622395033) (lf 3162383)) (node (lf 10330428900450345582600) (lf 1548475) (lf 123709890896033) (lf 3490135)) (node (lf 123705863954589) (lf 5167947843) (lf 129207851638955) (lf 1187973)) (node (lf 1044928033423917192) (lf 5167996997) (lf 2007251) (lf 15436226662)))) (node (node (node (node (lf 1335443) (lf 100066832859176) (lf 1335443) (lf 1335443)) (lf 7315234859) (lf 5302214727) (lf 208915598770236)) (node (lf 1187977) (lf 1499191) (lf 990912328639266970) (lf 3227941)) (node (lf 120409073901723) (lf 69823216672799) (lf 15772442819) (lf 3506535)) (node (lf 1351717) (lf 127007083520195) (lf 1135037413930401964) (lf 16644087928))) (node (node (node (lf 319495) (lf 136351656640566) (lf 319495) (lf 319495)) (lf 7449485359) (lf 8781650092566125297862) (lf 140203773386943)) (node (lf 1677893651) (lf 855784546461073558) (lf 6510338079) (lf 3277119)) (node (lf 12684894365) (lf 140200551833759) (lf 131407277777123) (lf 3506547)) (node (lf 56628540203047) (lf 128107132035269) (lf 16040911023) (lf 13422878792))) (node (node (node (lf 237573) (lf 138551887888456) (lf 237573) (lf 237573)) (lf 11879702701) (lf 14698569875) (lf 3449251)) (node (lf 84022336846697872777953286) (lf 105016045559963) (lf 1008928926708908190) (lf 3178833)) (node (lf 14966595743) (lf 11880144576919061954627) (lf 16712016073) (lf 3359103)) (node (lf 1384489) (lf 113813212455107) (lf 15906709713) (lf 11275477032))) (node (node (node (lf 9961593105864873607174) (lf 139653412798566) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1532083) (lf 123159866572952) (lf 3293455)) (node (lf 119307817394325) (lf 12685107357) (lf 1013431976714764448) (lf 3440987)) (node (lf 123705863938201) (lf 598085) (lf 1062978719843958954) (lf 11275378728)) (node (lf 58827831877675) (lf 7315497029) (lf 1728691) (lf 16644186232)))) (node (node (node (node (lf 1089541) (lf 123156577386536) (lf 1089541) (lf 1089541)) (lf 7315365933) (lf 7449731143) (lf 139104597410012)) (node (lf 1543675923) (lf 30239992635415) (lf 123709890977949) (lf 3359031)) (node (lf 981886983952629915) (lf 12819325103) (lf 7315431461) (lf 3457387)) (node (lf 95119098552483) (lf 1035937878814244998) (lf 69826438324303) (lf 17046741118))) (node (node (node (lf 1368199) (lf 119859250413626) (lf 1368199) (lf 1368199)) (lf 11879702699) (lf 12396576851988690042896) (lf 140203706269886)) (node (lf 10268876947) (lf 66524279021593) (lf 8523604059) (lf 3457347)) (node (lf 1302559) (lf 12819243169) (lf 131407143297191) (lf 3424633)) (node (lf 127004935774371) (lf 8560262142083443769540) (lf 131407411994831) (lf 15436144742))) (node (node (node (lf 1417361) (lf 128657491050586) (lf 1417361) (lf 1417361)) (lf 1450159) (lf 22817570836) (lf 3178761)) (node (lf 100615985488019) (lf 855787295844221082) (lf 193520556818512) (lf 3391829)) (node (lf 12819095703) (lf 15235326147) (lf 1117020816129196200) (lf 3473791)) (node (lf 89462576903014139050622984) (lf 129206375243971) (lf 130857723297968) (lf 12483436602))) (node (node (node (lf 1302663) (lf 138555109113976) (lf 1302663) (lf 1302663)) (lf 12282388643) (lf 190221820584010) (lf 3277077)) (node (lf 972865490711134344) (lf 2072765) (lf 1859683) (lf 3408225)) (node (lf 2617548835) (lf 109964384813188) (lf 7315742797) (lf 12483338298)) (node (lf 129204361732267) (lf 15906480331) (lf 2072821) (lf 17046839422))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 119856968712216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167055019) (lf 15906480325) (lf 25233924152)) (node (lf 1695919) (lf 12684927125) (lf 122610379350219) (lf 3277083)) (node (lf 50031738707987) (lf 1564735) (lf 7181492323) (lf 3391845)) (node (lf 15235063971) (lf 5302198343) (lf 16980484331) (lf 15033171973))) (node (node (node (lf 1122437) (lf 139649252048936) (lf 1122437) (lf 1122437)) (lf 15906250925) (lf 16040730831) (lf 2089087)) (node (lf 10134659219) (lf 11437260579666835849238) (lf 1008927827197264028) (lf 3178809)) (node (lf 4093911069) (lf 17114325175) (lf 195720318058532) (lf 3309935)) (node (lf 1368103) (lf 1477224663142154248) (lf 13503584176538449985582) (lf 11274616839))) (node (node (node (lf 110512261243017) (lf 138550948364346) (lf 110512261243017) (lf 110512261243017)) (lf 16040452267) (lf 15101206735) (lf 3195139)) (node (lf 30238247673875) (lf 33539064487963) (lf 123710025195727) (lf 3424585)) (node (lf 4228112411) (lf 104466222547104) (lf 1071983720075411622) (lf 3219847)) (node (lf 127005338427555) (lf 8560262142083443753096) (lf 140203773452463) (lf 16912449543))) (node (node (node (lf 1679517) (lf 128657893703776) (lf 1679517) (lf 1679517)) (lf 1466419) (lf 22951804950) (lf 3260685)) (node (lf 18143619768341) (lf 68723570860077) (lf 123710025212121) (lf 3408215)) (node (lf 53328528777241) (lf 8338874188302428700867) (lf 13355938164705535475754) (lf 139269)) (node (lf 97318121824421) (lf 981897982156300482) (lf 811059) (lf 15033171985)))) (node (node (node (node (lf 1204359) (lf 136349643374616) (lf 1204359) (lf 1204359)) (lf 1053944579064430763) (lf 5436465223) (lf 16712007896)) (node (lf 270353) (lf 134152365310100) (lf 999920078253867210) (lf 3293473)) (node (lf 120407060603027) (lf 69823216705583) (lf 15772475619) (lf 3408231)) (node (lf 12013887651) (lf 6912860231) (lf 139104127639725) (lf 15704342533))) (node (node (node (lf 1105927) (lf 123157516910646) (lf 1105927) (lf 1105927)) (lf 8707709976289488486564) (lf 14966972615) (lf 210015244501054)) (node (lf 12013756563) (lf 104465887019158) (lf 6510338139) (lf 3440955)) (node (lf 12684861595) (lf 140200551866543) (lf 1612349146651181094) (lf 3391859)) (node (lf 56628003282983) (lf 128107132035271) (lf 16040943791) (lf 12482723847))) (node (node (node (lf 237585) (lf 126457259802696) (lf 237585) (lf 237585)) (lf 8781505959783715651750) (lf 15101206729) (lf 3326211)) (node (lf 3691192343) (lf 11584834534455804051482) (lf 140202833862815) (lf 3195211)) (node (lf 10805829787) (lf 4765294659) (lf 136904835915977) (lf 3441021)) (node (lf 8486285992611741450374) (lf 12175256455500821782594) (lf 16040927441) (lf 10200743953))) (node (node (node (lf 385041) (lf 128658296356966) (lf 385041) (lf 385041)) (lf 3959840803) (lf 136904298930329) (lf 3211535)) (node (lf 88520954929301) (lf 12685107357) (lf 123709622460577) (lf 3539287)) (node (lf 10805829785) (lf 565315) (lf 1071986469458690250) (lf 10200743941)) (node (lf 1044931881915957384) (lf 7315497035) (lf 2007219) (lf 15704342545)))) (node (node (node (node (lf 1597587) (lf 102265856147496) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 6375989323) (lf 25502392380)) (node (lf 1319057) (lf 31339772698647) (lf 999919527894007962) (lf 3227943)) (node (lf 120409073868947) (lf 11732412989545260630046) (lf 15772442787) (lf 3359083)) (node (lf 2751766563) (lf 127007486189767) (lf 1957999) (lf 16912449541))) (node (node (node (lf 581639) (lf 138550679928886) (lf 581639) (lf 581639)) (lf 4228243495) (lf 1712209) (lf 17114710238)) (node (lf 1946329107) (lf 31339772715033) (lf 69825498701903) (lf 3309887)) (node (lf 14832378013) (lf 9371806279240076607646) (lf 131407277777095) (lf 3252619)) (node (lf 88859811120685952352403462) (lf 128107668906181) (lf 17114718415) (lf 14630838362))) (node (node (node (lf 630813) (lf 139651399532616) (lf 630813) (lf 630813)) (lf 11879702701) (lf 119860928987282) (lf 3482023)) (node (lf 87421443301523) (lf 105015911276715) (lf 1144037465621381278) (lf 3211601)) (node (lf 10671579287) (lf 13356277955) (lf 16712016041) (lf 3383707)) (node (lf 31338833174565) (lf 120410416455883) (lf 15906709681) (lf 12214255633))) (node (node (node (lf 1302673) (lf 136355146301546) (lf 1302673) (lf 1302673)) (lf 1466531) (lf 136354476007576) (lf 3326223)) (node (lf 720660063086346376) (lf 16980091067) (lf 1013431976714698912) (lf 3490139)) (node (lf 15100813469) (lf 630853) (lf 1071985919098699946) (lf 12214255621)) (node (lf 58827831894059) (lf 14027432139) (lf 134155586912434) (lf 16912449553)))) (node (node (node (node (lf 73733) (lf 126455112319016) (lf 73733) (lf 73733)) (lf 11879686315) (lf 7449862223) (lf 139104597409980)) (node (lf 1812111379) (lf 34638307581975) (lf 139103053766861) (lf 3408183)) (node (lf 1286173) (lf 12819325087) (lf 195720318304324) (lf 3195245)) (node (lf 11342749859) (lf 1035941177349128326) (lf 69826438324271) (lf 1187847))) (node (node (node (lf 1630343) (lf 123157785346106) (lf 1630343) (lf 1630343)) (lf 11879702695) (lf 12396644407632502292496) (lf 140203706269886)) (node (lf 10537312403) (lf 1405154423445192728) (lf 69825364451407) (lf 3162439)) (node (lf 2214846487) (lf 12685025441) (lf 1071984270166999238) (lf 3449251)) (node (lf 100617059377319) (lf 7969930299079227113608) (lf 131407411994799) (lf 15704342535))) (node (node (node (lf 1679505) (lf 136354072559706) (lf 1679505) (lf 1679505)) (lf 11879686313) (lf 22817570836) (lf 3227913)) (node (lf 711652314142883974) (lf 855787295844155546) (lf 193520556818464) (lf 3424597)) (node (lf 14966579351) (lf 13624729795) (lf 1925227) (lf 3506559)) (node (lf 10920724719606218145828) (lf 129207314784459) (lf 1071986469257216176) (lf 13422362641))) (node (node (node (lf 1433735) (lf 139654620758136) (lf 1433735) (lf 1433735)) (lf 12282388627) (lf 190221820583962) (lf 3277079)) (node (lf 972865490711117960) (lf 16980091053) (lf 843875) (lf 3440993)) (node (lf 3422871587) (lf 112163408068740) (lf 7315742765) (lf 13422362629)) (node (lf 129204227498147) (lf 14027432133) (lf 2039929) (lf 92369177608216))))) (node (node (node (node (node (lf 1204357) (lf 123155503644696) (lf 1204357) (lf 1204357)) (lf 129205167022243) (lf 15906611405) (lf 25233924152)) (node (lf 927837191354318982) (lf 103366039732372) (lf 122610379350171) (lf 3178785)) (node (lf 10404224882845128286226) (lf 34638576148527) (lf 6913024067) (lf 3424613)) (node (lf 11476983971) (lf 56630151028807) (lf 15906726093) (lf 15033475168))) (node (node (node (lf 1220741) (lf 102266795671606) (lf 1220741) (lf 1220741)) (lf 12684992677) (lf 13893198023) (lf 69826438225983)) (node (lf 10403094675) (lf 11437260579116744491030) (lf 1135028616763637916) (lf 3211577)) (node (lf 4093878293) (lf 17114325167) (lf 1892455) (lf 3342703)) (node (lf 30239321546787) (lf 1477224663142137864) (lf 16040943847) (lf 11275395112))) (node (node (node (lf 6198790635083801870468) (lf 139650460008506) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819226791) (lf 123709085556937) (lf 3219847)) (node (lf 1677910035) (lf 34638576115755) (lf 140202833862875) (lf 3457353)) (node (lf 4228112407) (lf 12752126112) (lf 16712016103) (lf 3375485)) (node (lf 127005875298467) (lf 1663051) (lf 9372022478413690945710) (lf 16912539772))) (node (node (node (lf 1679533) (lf 136354475212896) (lf 1679533) (lf 1679533)) (lf 3959873587) (lf 188022797156374) (lf 3293453)) (node (lf 10330428896601853558792) (lf 68723570860061) (lf 123710025179297) (lf 3424599)) (node (lf 10625473221738958618640) (lf 1613893) (lf 13355938164155175485482) (lf 1187845)) (node (lf 792726454291169416) (lf 1053955576194228418) (lf 24831082546) (lf 15033573472)))) (node (node (node (node (lf 1335431) (lf 138548666662936) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 6376005711) (lf 2072701)) (node (lf 401425) (lf 1098981675118133396) (lf 999920078253867162) (lf 3457315)) (node (lf 120409073885339) (lf 69823216705567) (lf 15504007363) (lf 3424615)) (node (lf 15235113123) (lf 98531217785703672605851654) (lf 16980484301) (lf 15704563818))) (node (node (node (lf 73735) (lf 126456051843126) (lf 73735) (lf 73735)) (lf 1433647) (lf 16040714439) (lf 1720444884026638398)) (node (lf 7748434236364146507923) (lf 100617260679318) (lf 69825498701915) (lf 3277117)) (node (lf 14832345243) (lf 140200551866527) (lf 1612345298024710182) (lf 3424627)) (node (lf 56628540153895) (lf 114912455614601) (lf 17114718439) (lf 12483354682))) (node (node (node (lf 368657) (lf 128656283091016) (lf 368657) (lf 368657)) (lf 1450033) (lf 8265082710607389065360) (lf 3350935)) (node (lf 3691175955) (lf 11584825526706189451290) (lf 140202699612367) (lf 3244363)) (node (lf 10805829783) (lf 5033730115) (lf 136904835915945) (lf 3473789)) (node (lf 8486322024707362447494) (lf 12175328513094859710530) (lf 16040927409) (lf 10201735192))) (node (node (node (lf 647185) (lf 136354877866086) (lf 647185) (lf 647185)) (lf 3959840787) (lf 136903761928345) (lf 3244303)) (node (lf 119307280507029) (lf 16980091067) (lf 1013431976714764496) (lf 3359067)) (node (lf 15100813471) (lf 5167980613) (lf 1071986469458690218) (lf 10201636888)) (node (lf 1044931881915941000) (lf 5436448837) (lf 1859795) (lf 15704662122)))) (node (node (node (node (lf 1597603) (lf 109962437656616) (lf 1597603) (lf 1597603)) (lf 4094009381) (lf 7449731147) (lf 208915598770236)) (node (lf 1450129) (lf 34638307680295) (lf 123709890977997) (lf 3457321)) (node (lf 837756402579759250) (lf 11732696719070832476190) (lf 1053968771877191842) (lf 3391851)) (node (lf 3020234789) (lf 127007486173379) (lf 69826438324327) (lf 16912523388))) (node (node (node (lf 1122439) (lf 139650191573046) (lf 1122439) (lf 1122439)) (lf 7449468967) (lf 53331750412361) (lf 17114710206)) (node (lf 1946361877) (lf 66524279136297) (lf 69825498701855) (lf 3350935)) (node (lf 14832345237) (lf 12819341489) (lf 131407277777063) (lf 3375481)) (node (lf 96218610196643) (lf 128106595131529) (lf 17114718383) (lf 15033491552))) (node (node (node (lf 9887797121271134814212) (lf 123159932829786) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879702697) (lf 2785348) (lf 3514795)) (node (lf 100615582834835) (lf 105015911211163) (lf 1144036915530023070) (lf 3342673)) (node (lf 12819095707) (lf 13624713411) (lf 15638012073) (lf 3408255)) (node (lf 31338833174537) (lf 129206509478091) (lf 15638077617) (lf 12215001142))) (node (node (node (lf 1433745) (lf 138554169589866) (lf 1433745) (lf 1433745)) (lf 1466515) (lf 136354006106264) (lf 3178773)) (node (lf 972865490711134356) (lf 1548461) (lf 1013431976446263456) (lf 3318163)) (node (lf 15100813465) (lf 112713432342723) (lf 1941613) (lf 12214902838)) (node (lf 58827831861283) (lf 13758980293) (lf 16980582645) (lf 16912621692)))) (node (node (node (node (lf 172037) (lf 128654135607336) (lf 172037) (lf 172037)) (lf 11611234469) (lf 14027448523) (lf 139104597278908)) (node (lf 3422724115) (lf 11437260579666835947558) (lf 139103053766813) (lf 3473719)) (node (lf 1946378261) (lf 17114325179) (lf 195720318304292) (lf 3162479)) (node (lf 11611185315) (lf 1646665) (lf 69826438291535) (lf 1105937))) (node (node (node (lf 40134926082057) (lf 126456320278586) (lf 40134926082057) (lf 40134926082057)) (lf 12819243183) (lf 114912858317001) (lf 140203706269886)) (node (lf 10537345173) (lf 1531963) (lf 69825364451359) (lf 3342663)) (node (lf 4228128799) (lf 104466222547104) (lf 1071984270166999206) (lf 3473785)) (node (lf 127005338443943) (lf 8560226109437932765320) (lf 140203773485263) (lf 15704580202))) (node (node (node (lf 1286277) (lf 138553095848026) (lf 1286277) (lf 1286277)) (lf 11879686313) (lf 6375923735) (lf 3178765)) (node (lf 819742003801809030) (lf 846779546229620890) (lf 1585320401457250336) (lf 3473749)) (node (lf 14966841503) (lf 15235342531) (lf 61030211084363) (lf 57349)) (node (lf 10920724715757726105608) (lf 129206509461699) (lf 130857723101360) (lf 13422960712))) (node (node (node (lf 1695879) (lf 139654889193596) (lf 1695879) (lf 1695879)) (lf 12550824099) (lf 190221619118106) (lf 3490073)) (node (lf 1269787) (lf 16980091037) (lf 876643) (lf 3490145)) (node (lf 87650737709102135901454371) (lf 112163609419908) (lf 8389501005) (lf 13422862408)) (node (lf 129205167038635) (lf 14832771277) (lf 3080313) (lf 100065759117336))))) (node (node (node (node (node (lf 1335429) (lf 126454038577176) (lf 1335429) (lf 1335429)) (lf 837765199746654370) (lf 8707854109071898132676) (lf 16712106216)) (node (lf 1187857) (lf 134153036513444) (lf 121510733439179) (lf 3211553)) (node (lf 102815008792731) (lf 34638576148511) (lf 6913024035) (lf 3457381)) (node (lf 12013854883) (lf 6912811079) (lf 15906726061) (lf 15435874309))) (node (node (node (lf 1351813) (lf 109963377180726) (lf 1351813) (lf 1351813)) (lf 15906218149) (lf 14966972619) (lf 210015244632158)) (node (lf 14161191059) (lf 105015642742935) (lf 1135030266232406172) (lf 3309881)) (node (lf 10805813403) (lf 17114325151) (lf 61029808136231) (lf 3482023)) (node (lf 56627600613411) (lf 128106595147973) (lf 17114718443) (lf 12214255623))) (node (node (node (lf 7379382255801213173892) (lf 119860189937736) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452263) (lf 14027432137) (lf 3227907)) (node (lf 30238650343447) (lf 34638576115739) (lf 123710025195679) (lf 3490121)) (node (lf 6375596055) (lf 12617908384) (lf 15638257865) (lf 3391869)) (node (lf 127005875364007) (lf 58829979623499) (lf 16040960233) (lf 17046683655))) (node (node (node (lf 918828892453732484) (lf 138553498501216) (lf 918828892453732484) (lf 918828892453732484)) (lf 3691405347) (lf 136904298930377) (lf 3326221)) (node (lf 10330428900450345598984) (lf 1423171021246398492) (lf 123710025113761) (lf 3473751)) (node (lf 10625756950164884652048) (lf 4899512387) (lf 131407411962059) (lf 1089553)) (node (lf 1044931881915957412) (lf 1679437) (lf 2007267) (lf 15435874321)))) (node (node (node (node (lf 1597575) (lf 139648178307096) (lf 1597575) (lf 1597575)) (lf 3288703019) (lf 7449747535) (lf 25502392428)) (node (lf 663569) (lf 134153036398740) (lf 999920078253801626) (lf 3195173)) (node (lf 120407194820755) (lf 69823216672815) (lf 15504007331) (lf 3457383)) (node (lf 8338730055520019054755) (lf 113812943986883) (lf 16980484269) (lf 16643981317))) (node (node (node (lf 188423) (lf 128655075131446) (lf 188423) (lf 188423)) (lf 4228259887) (lf 16040845519) (lf 1720444884026638398)) (node (lf 1220629) (lf 104465886920854) (lf 8523620447) (lf 3309885)) (node (lf 10805813397) (lf 140200551833775) (lf 1612349146650951718) (lf 3473779)) (node (lf 56628540137507) (lf 128107668906183) (lf 16040911055) (lf 13422362631))) (node (node (node (lf 630801) (lf 136352864600136) (lf 630801) (lf 630801)) (lf 1369121227842879504) (lf 14698569923) (lf 3416479)) (node (lf 3691241495) (lf 105016045559979) (lf 140202699612319) (lf 3342667)) (node (lf 12819112095) (lf 5033746499) (lf 128108608430249) (lf 3506557)) (node (lf 8486322024707295297670) (lf 12175328519692063703115) (lf 16040730801) (lf 11274616849))) (node (node (node (lf 647199) (lf 138553901154406) (lf 647199) (lf 647199)) (lf 1499315) (lf 136354476007624) (lf 3260687)) (node (lf 119307817394327) (lf 12685107373) (lf 8302034753247350751392) (lf 3391835)) (node (lf 10805813401) (lf 5167980613) (lf 1071986469458493610) (lf 11274616837)) (node (lf 1400875) (lf 7315529805) (lf 1859763) (lf 16643981329)))) (node (node (node (node (lf 873787397950718084) (lf 119858042454056) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234853) (lf 6375989319) (lf 139104127525053)) (node (lf 1712273) (lf 34638307680279) (lf 139103322218715) (lf 3178801)) (node (lf 981871590655615122) (lf 12819325111) (lf 7315677253) (lf 3441003)) (node (lf 10773096719422698307588) (lf 927851487757353094) (lf 61030076833839) (lf 17046683653))) (node (node (node (lf 1237127) (lf 109963645616186) (lf 1237127) (lf 1237127)) (lf 7449600047) (lf 53331750395977) (lf 17114579134)) (node (lf 10182728842672787832836) (lf 66524279136281) (lf 6376087631) (lf 3547567)) (node (lf 14832607389) (lf 12819341473) (lf 131407143526599) (lf 3408249)) (node (lf 100616656707747) (lf 128107668971721) (lf 140203773485287) (lf 15435874311))) (node (node (node (lf 1286289) (lf 126458467762266) (lf 1286289) (lf 1286289)) (lf 11879702697) (lf 2785300) (lf 3383707)) (node (lf 100615985504407) (lf 855787295844221098) (lf 1843297) (lf 3375445)) (node (lf 14966579355) (lf 14161584323) (lf 136904835670185) (lf 3441023)) (node (lf 31338833158153) (lf 120410282221763) (lf 130857723298000) (lf 12482723857))) (node (node (node (lf 1695889) (lf 139653681234026) (lf 1695889) (lf 1695889)) (lf 12550856883) (lf 1794139) (lf 3195157)) (node (lf 972861642219094152) (lf 1548445) (lf 1013430876934635680) (lf 3375457)) (node (lf 8264866511433774596240) (lf 918844288368394372) (lf 8389501035) (lf 12482723845)) (node (lf 102816082665643) (lf 14832738507) (lf 2040053) (lf 17046683665)))) (node (node (node (node (lf 303109) (lf 136350717116456) (lf 303109) (lf 303109)) (lf 12684992683) (lf 14027448519) (lf 139104060407996)) (node (lf 1812127763) (lf 11437260579666835947542) (lf 139103322218701) (lf 3506487)) (node (lf 4093878299) (lf 12819292335) (lf 195719646969892) (lf 3244399)) (node (lf 11611218085) (lf 1477224663142154308) (lf 69826438291503) (lf 1187975))) (node (node (node (lf 79790579942186610048679940) (lf 128655343566906) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11745452199) (lf 14027448525) (lf 3162371)) (node (lf 702645114753925252) (lf 34638710399027) (lf 8523604047) (lf 3375433)) (node (lf 6375612447) (lf 12752224432) (lf 1044962122311188646) (lf 3506553)) (node (lf 127005875314855) (lf 8560262138234951729288) (lf 140203773485231) (lf 16643981319))) (node (node (node (lf 1679493) (lf 139652607492186) (lf 1679493) (lf 1679493)) (lf 1450157) (lf 22952001606) (lf 3195149)) (node (lf 819742003734659206) (lf 855786745484361882) (lf 1585320401457250336) (lf 3490133)) (node (lf 1318945) (lf 14161633475) (lf 61030211084331) (lf 1105925)) (node (lf 10920724719606218145800) (lf 129207314800843) (lf 130857454665904) (lf 14630469649))) (node (node (lf 1433759) (lf 12550824083) (lf 1558297154224209946) (lf 3162395)) (node (lf 50031738724379) (lf 16980091053) (lf 811075) (lf 3514795)) (node (lf 11208532131) (lf 1630279) (lf 8389500973) (lf 14630469637)) (node (lf 102816082649251) (lf 15906513101) (lf 25233924152) (lf 102264782405656))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15aa43fc1bf0a7d 0x1cd2440c35906aa 0x17942ff87290ea6 0x2216328874a9107) (w 0x19ac03848878c1e 0x190c3a1866a9113 0x6c4445c00300e2 0xdc442441af835e)) (q (w 0x223e1848628911b 0xb6243fc5ef10fd 0x122a448c27105d2 0x19a449c3df099a) (w 0x14a22c4c58b0b12 0x162e32b83870e12 0x195c44ac7350bf9 0x1a6244cc6e1112f))) (q (q (w 0x226e39a86998ea6 0x18fa44ec603053a 0x227e00186d10e82 0x15431f87410cb9) (w 0xf842b848a18006 0x18fc00148a38a22 0x154322865e8c7f 0x19a335c66b0cbf)) (q (w 0x15b42b9822907f2 0x229e24d8066914b 0x17ca454c6570dad 0x22a437048ab8a16) (w 0x22be2308457115b 0x1c1a458c0cb053d 0x22d628d88b38ca6 0xb6245bc36b0a35)))) (q (q (q (w 0x44c24648b98636 0x22f605784569177 0x6ba45fc7270e1d 0x1cda460c0cf019a) (w 0x18ca461c7030e92 0xfe430c48c58b66 0x232627e8564918f 0x212465c50f002d)) (q (w 0x1d4c38948cd8492 0x13f42bb85608e27 0x23462fb85f2919f 0x15ca469c5a50ae5) (w 0x10b446648d5840a 0x190c27f8002919b 0xfdc46346458c8a 0x235e2358608918f))) (q (q (w 0x147a46cc4fb0a39 0x100403348db86e2 0x237e3a9870891bb 0x23862fc82f90c35) (w 0xd1a471c26f0559 0x16b42ef48e585f2 0x12dc1c5845e91cf 0x23a639d8756896f)) (q (w 0x106c29448eb8dca 0x1812476c38b08be 0x195436348ef8e7a 0x151c2d685408d8f) (w 0x195c39a860491e3 0x23d613185e491e7 0x1cf2349c7330d25 0x13ec28f48f78e4e))))) (q (q (q (q (w 0x23ee1c2852891f3 0x1cd247ec8c30c05 0x1d4247fc52911be 0x240e39a89018ea6) (w 0x1b72482c7490db1 0x1164483c7070e4e 0x242e32a86de9213 0x19a486c9030c01)) (q (w 0x1cdc300490f85f6 0x244e36c864f1223 0x1c248ac26103d5 0x9841a349178b3e) (w 0x18a420d89169233 0x1cd432b87510c56 0x245e3b1875d0c02 0xaaa47bc8f70d29))) (q (q (w 0x12b4315491b84de 0x247e327870a923b 0x1162490c31d1121 0x184a491c021003a) (w 0x1d1a492c64f0e8e 0x184c39b89278e92 0x18d2495c6051253 0x1534303492d8b5a)) (q (w 0x24c63298694925f 0x1dba499c2770555 0x9841a241d983b2 0x24de17c8340926b) (w 0x24e622f84190c4d 0xb6249dc6d71245 0x106c314493d84e2 0x1d0433f493f8c56)))) (q (q (q (w 0x250632887388cff 0x19f2474c8e90c51 0x163c03349438dfe 0x251e3a48702928b) (w 0x243431349498d82 0x195439f86009297 0x253e2fb8608929b 0x1bea207c40f0c4d)) (q (w 0x91404249518ca2 0x25560df88e292a7 0x18a444bc8970ea1 0x25662e0863292af) (w 0x14f24adc4af0c55 0xc5c499495d837e 0xa2c17b80be92bf 0x13ec2964961850e))) (q (q (w 0x14a24b2c38712c7 0xc8c48d496789f6 0x25ae2c6894492d3 0x25b6010801f11f1) (w 0x17f439b864f0e06 0x242446d47038f0e 0x195c380851e92df 0x25ce31489718ea2)) (q (w 0x189a4bac9010e01 0xbe430e49778b3a 0x1b643a486f892f3 0x25f64b6878692f7) (w 0xe824bfc1130925 0x11ea4c0c62b08ba 0x1d4c35f49838956 0xc0c4ad49858e12)))))) (q (q (q (q (q (w 0x246c1918797130f 0x193c36089809313 0x8400d89230db2 0x246c19187970606) (w 0x26243c184670ef6 0x24ec32b894f0ea2 0x24ee06080cb0ee6 0x1936038864d0ce5)) (q (w 0xa1a339c2610679 0xaaa4c0c27105d2 0x9bc48b89898606 0x103e206840e922f) (w 0x14a2381c1bf0e05 0x2636281898b870e 0x1e1c11881bf03b1 0x1904334891700e2))) (q (q (w 0x68c25f81670d0a 0xab4315862912b6 0x1d74137891b0606 0x1443b1801f0036) (w 0x1a5439a86570ea2 0x3a4300873d0ca6 0x180439f86550cfa 0x1e5a028c01d0036)) (q (w 0x324060805112d2 0x32c3b9893b0f1e 0x19bc39086b080a3 0x238a074c0710626) (w 0x14415c876f0e06 0x24ec3c780cb0ee6 0x15144be40518182 0x195646f870083b3)))) (q (q (q (w 0x117a33ec7530dc1 0x1cec3724695915a 0x1c0e475845e8d63 0x1d7632b875112b5) (w 0x14b23b1c5a70c65 0x1d1246fc6570e12 0x24ee30789179202 0x117a4c7c5f70c0d)) (q (w 0xab24c8c6570dc2 0x1c1c28f49938346 0x1cda4cac6dd0ca6 0x15dc3c54997920a) (w 0x266e184895a9333 0x17f24cec4ab09b5 0x1b14329899f8e7a 0x1b1639386c49343))) (q (q (w 0x18aa4d1c9410bf9 0x269e25789a5912e 0x193c4d4c7370bf9 0x11644d6c6d91357) (w 0x26b64d68922935f 0xcfa4d8c8c30bf9 0x10144a249b384c2 0x164c31349458266)) (q (w 0x26de2a3853c936b 0xa224dcc3930a75 0x11a427a49bb85f2 0x26fe1918636937b) (w 0x18ee19285b50c75 0x270632b87290bc9 0x10742ef49c38e8a 0x127445349c58852))))) (q (q (q (q (w 0x186430d82fb114f 0x272617e861c938f 0x163c2c688a700ce 0x16442f049c7938e) (w 0x272e02c805b012e 0x16424e6c40106f5 0x273e20280670942 0x243a463c8c707c5)) (q (w 0xb841a3490f85fa 0x274e0bf828a93a3 0x27561aa83f506f5 0x2282364c7410d91) (w 0x3fc08183c9078e 0x7c40fa847b08f2 0x231c243861893af 0x1c8a243c5f306be))) (q (q (w 0x1c42d086710dea 0x231e48384548e47 0x1d1a4ecc3710a36 0x277630789db9356) (w 0x146c4efc8870e09 0x15dc4f1c37113c3 0xc8c1a249e589fa 0x27a6485845693cf)) (q (w 0x27a439f49eb8e9e 0x27b64f387d493d3 0x1d1c4f7c5770c1d 0x27ce39b89f18c9e) (w 0xe1c22f49f58bfa 0x1fb44fa87f493ef 0xc0c170834293f3 0x18fe320863e93f7)))) (q (q (q (w 0x1fc2320c9090a35 0x146a4fcc9f90bee 0x122c3f049fd86e2 0x153c15c87d093ff) (w 0x280e4fe87dc9403 0x1fc2502c8870e71 0x12b44ff4a078bfa 0x17e44fc49ff8952)) (q (w 0x282639585e493f3 0x1cd232ec65d00a9 0x13f44414a0b9382 0x283e27e8a0a941b) (w 0x239e04b809511cd 0x14b2508c5c70c3d 0xc8c31a4a13870e 0x285e1b887dc942b))) (q (q (w 0xf2a2c5c58b0e69 0x15962b2856307d6 0x1c250cc0cb08c5 0x1d0c321466b8cd6) (w 0x286e17082868c87 0x239a50ec2650bc9 0x2d44504a1f8a8a 0x1e6c3b280870162)) (q (w 0x288e2bb86109443 0x15d42f04a258fea 0xa2a513c097012a 0xdcc28d4a29815e) (w 0x5a515c4fd0af2 0x6b42964a2d84ea 0x6445148456945f 0x1fd2514c4fd11ea))))))) (q (q (q (q (q (q (w 0x27e45144a3185f2 0x28a639586d90fda 0x289617c8a250fd9 0x28ce1b383810741) (w 0x14aa1b7c36f0a35 0x26ac5144a358b2a 0x28de13782869357 0x7b2442c8850e09)) (q (w 0x28e604a80910aa6 0x14ac19181ad0fa9 0x1fa42ee85930b8a 0x25c04a807700ea) (w 0x193c38587ed09fa 0x16442a287d11452 0x1641a3834505f2 0x28e404a809300b6))) (q (q (w 0x28a60c889ab0fe2 0x181a51cc4af0c4d 0x27e44d587f11452 0x22a645487289357) (w 0x14a2442c8851445 0x28ee1c38a298b2a 0x289251ec7010a39 0x147438286510e96)) (q (w 0x26ac17087ed09fa 0x28942bb8a30944b 0x186c3fa4a258fda 0x28942ba87ed0aee) (w 0x1c1c28e4a2593f2 0x2bc22b86dd0ca6 0x28fe24b861c9463 0x13f44d58a251461)))) (q (q (q (w 0x71429f4a258fda 0x29060e285429463 0x28ee2a28a3b0fd1 0x13f4521c9b10a39) (w 0x291e4f5860e948b 0x2bc4f4c9e90bf9 0x292e4d888da9493 0x14a425485930c65)) (q (w 0x13f4370870908be 0x1772526c3870fda 0x15d451385450b8a 0x25c04a807700ea) (w 0x29462288114949f 0x17ca529c5930a51 0x12ac26c4a558306 0x29661b8845494af))) (q (q (w 0x29343f44a5b8fba 0x195c2a885450fba 0x236c3ee4a4d8e02 0x1fb427e8a4d0aa2) (w 0x1b7452c4a4d9356 0x236a329c7070ca6 0x119c3ee8371118e 0x147432a8a3a8e0f)) (q (w 0x1fe42a88a4f0fba 0x26ac3f684fd149a 0x177c2c98a389477 0x147438086570ea2) (w 0x13f404b8095144e 0x1fe43f68a3b1356 0x1d4438387e48ea3 0x1c1e4d587ed09fa))))) (q (q (q (q (w 0xd5c1ac88f50be5 0xe1c3ee83bd06f6 0x1fa42c9852906fe 0x16c3b488e70bbe) (w 0x27e404b80950122 0x195c39487090e0e 0x28ec513851d0e02 0xd5e3f684fd1356)) (q (w 0x15b4241836107c5 0xd8603b805b0ade 0x62c0c684870ad5 0xd84167818b840e) (w 0x18d4319861b0c32 0x1dc03a80590bea 0x1640c58360890f 0x62e30c807700ea))) (q (q (w 0x11841b0c94d0dd1 0x1d4606584608e53 0x16c02b82f90949 0x244c22b44818902) (w 0x254049834691eb 0x26ae33e8734929b 0x2532457c0af115d 0x30445744818902)) (q (w 0x1e7c07d80da915f 0x2536049809100e6 0xeec1cd8a010c05 0x24403b879f0786) (w 0x3543e68a17012e 0xeee1b2894d0026 0x11541dd80fb01b9 0x1b8432b86d70e6a)))) (q (q (q (w 0x244039879f08c2 0x1fc206ec0c10126 0x12a445780dd129e 0x195c37b84da81bb) (w 0x1a5422b43bb8dc2 0x22be17086128d2b 0x23d24a6c9510e71 0x24407c4951815e)) (q (w 0xadc4f649f98126 0x1f524f6c0950126 0x1b843a88a0192d2 0x27b430087350cae) (w 0x1cc26989f90f9a 0x1fc406e84a900ee 0x184c3fa40dd929e 0x1d1c1a382e105f2))) (q (q (w 0x25404987370c9e 0x253c32bc7f10bfa 0x143446544e389c6 0xef2370c79f0ed2) (w 0x16c3b4839b06f6 0x25c04880770f3e 0xd741ac83bc9197 0x27e604b80911196)) (q (w 0x22b622f88ad08a9 0x1caa50bc38706e2 0x2874513c6e30e92 0xc743ea87d908c2) (w 0x239c29886350646 0x1b8451280ad0182 0x14c62f984f91156 0x145600880130a29)))))) (q (q (q (q (q (w 0x1cc3cf89e701bd 0x145407980950126 0x1b860498091144a 0x18c418e86170315) (w 0x11cc3708345068e 0x37404a80930bf6 0x185c243418b89c6 0x28ec1a283470c62)) (q (w 0x1f744fc818b0fe2 0x12a404a8093142e 0x121425485310fd2 0x1cc03b84e309a2) (w 0x1a7a0c5c4810be6 0x81a243c6e90dfe 0x16431a857305a6 0x28b202cc5ef00ea))) (q (q (w 0x1f741d783b306c6 0x1642db87e9142e 0x17bc3cf87691476 0xd1a02cc2730c0e) (w 0x24c04880f30502 0x9bc13a80df012a 0x1e7c0c5805908e6 0x120c06e84810952)) (q (w 0x1cc03b84e309a2 0x131425240598bf2 0x16c02b8059094e 0x16427184d280b3) (w 0x239202cc07700e6 0x15aa039c0950126 0x242c22a40758a16 0x1cec38640778eb6)))) (q (q (q (w 0x247c39540dd8eae 0x6b42f2852b0317 0x12060d6852a85a7 0x146a271c94d0bf9) (w 0x1b6452c45318aea 0x1d5c31346178c9e 0x189a328c70d0ca2 0xdfc529469f912e)) (q (w 0x1cae18186348dc3 0x2352455c27705ad 0x249c37c48d58a26 0x17fa472c4db0c26) (w 0x245c313491f940a 0x27e648b8612929b 0x1fa2512c5750bb9 0x183a516c54709f6))) (q (q (w 0x1772327c64f0e8e 0x1bda526c7ed0b4e 0x2544e546f78cfa 0x15ac2f782d89397) (w 0x294e0608460949f 0x279e04a809313cd 0x1bf252ec0c108c9 0x165434f46fd8dfe)) (q (w 0x298613785f294bf 0x592531c5930bb9 0x1c433787210d12 0x27b64f6860494cb) (w 0x1c3e393870f0a51 0xe1c533c45f0dce 0x16c03984a494d3 0x23fc2fe4a6b80ae))))) (q (q (q (q (w 0xe1c23148ff870e 0x19b6336807094db 0x1cda14dc29b0a5d 0x29c62fe8a6f8c2e) (w 0x114e008801508a5 0x259a539c487053d 0x244c22a4a75870e 0x265e4cb84549227)) (q (w 0xc0c1544a778bfa 0x29ee2c9862894f3 0x15dc2ed85a50fd9 0x29f604b80950aea) (w 0x16542ee85830fd9 0x29fe04b80950b26 0x1c22540c9030c4d 0x22fc37348f391e6))) (q (q (w 0x2a162d686329507 0x116a543c371073d 0x16dc3194a8986e2 0x1a8635b86a09517) (w 0x136a35bc2e11255 0x1cec3614a8d8246 0x1c3e38787588d87 0x1ba437f875b0c4d)) (q (w 0x239e4738706951f 0x272a382c73b0e09 0xe8a51dca3b00e6 0x221c36d4a9188ba) (w 0x2a4e1b8888788aa 0x177a36dc73b0db5 0x151404b80950b4a 0x15143034a3b9476)))) (q (q (q (w 0x1f442a985de952b 0x14a41d08593007a 0x1d4c3a487090d82 0xdc422a86d70db2) (w 0xe1c04b809509f6 0x11ac23387cd0fba 0x15c02d84a709ea 0x1fa402c80970126)) (q (w 0x38c22b40579476 0x15e03980568db3 0x1152384c0c108c5 0x1c8433d4995932a) (w 0x34603880d10cde 0x1c7233dc37f0e11 0x151c53e47098e82 0x1d243ee87470c1e))) (q (q (w 0x17f453b873706e2 0x1cc3fa80570fe2 0x1794513845e8e3b 0x14a432a851a9477) (w 0x2a5e1aa83e48cab 0x19a245ac8b50e5d 0x62c29446698e82 0x1d420c5c3870bca)) (q (w 0x21aa513ca1d144e 0xf9254cc4fb09fa 0xd7e246848f06be 0x187254dc7c10109) (w 0x22d42f24a9d85da 0x181a54fc371116b 0xc9431a4aa18aa6 0x95c2da85de9547)))))))) (q (q (q (q (q (q (q (w 0x16d41958634954b 0x179437f8730954f 0xdc436fc4550dbe 0x254e01c89529553) (w 0x28724a4c9490741 0x2822454c4551152 0x13ec4ec4a098e92 0x2aae1ff844c943b)) (q (w 0x2ab619080d70555 0x127e24f84a100cd 0xe5c20f842d0bb5 0x1c36474870c883f) (w 0x18aa474c50f1461 0x184a518c3110982 0x2abe3a586fb151a 0xe1c2fe89ab08c9))) (q (q (w 0x2ace0e282b09563 0x1aea55ac1bf0551 0x4ac45246bb8e82 0xaba3a0c2df05ae) (w 0x14aa452c1a30182 0x112c2ef4ab789f6 0x2aee13882d69573 0x1a7a55ec20505ad)) (q (w 0x16543134abf895a 0xb6c13e82089583 0x16dc31e42db85b2 0x1d243a386108c7b) (w 0x245e48b86108e8f 0x2602475c8eb0ea1 0x61416b4ac38bee 0x10c0794ac5830e)))) (q (q (q (w 0x155c236860a958f 0x1cec37284609593 0x2b2e176861a8dcb 0x177a321c6430005) (w 0x117a1ffc5d907fe 0x1bd43324acd8972 0x12d4315466580aa 0xa72568c311159f)) (q (w 0x18da569c237046a 0x131431b4ad58952 0x2b66110820895af 0x186a334c66900e1) (w 0x161c0334adb8bf2 0x251430e4add8b0a 0x55c16c49458c36 0x1d1e3a3873695bf))) (q (q (w 0x1c52570c1270681 0x10c07d47158e92 0x1d1e3a3860095c7 0x178238cc7270e31) (w 0x186a572c5d90846 0x5d423a4ae78b06 0x18aa574c4f309da 0x1cec3ab8aeb8972)) (q (w 0x2bb62ff87398e72 0x3e2577c3df0915 0x9dc55a4af18086 0x66c0cf820895e7) (w 0x275601489d495eb 0x68254bc3f5152d 0xa41be41a1804e 0xdde014837686fb))))) (q (q (q (q (w 0x72a1bdc02906f5 0xe40e741cb8072 0x37e01b80de839f 0x7320e4c0390391) (w 0xdc06d41cd8072 0x233601d88cc81b7 0x11a0bbc09302ed 0xd40224047806a)) (q (w 0x2fe01280be808b 0x122226c0970899 0xa41bc4049806a 0xe6601d839886f3) (w 0xe6a1cbc03b072d 0xa44e6439b8076 0x273604b8aaa8053 0x10e205bc01d016d))) (q (q (w 0x23c21d4439811e 0xfe00d803e8877 0xe3200dc01b0081 0xc40d940418066) (w 0x65e00f81968367 0x5920b3c08b02cd 0x142c46941658116 0x93e046824e871b)) (q (w 0x2aca469c5f71541 0x17e44bc4aab84f2 0x274e13c89d29567 0x107a57bc5f50c31) (w 0x24c4a2441f8076 0x6be01881ae928b 0x1952460c02f1181 0x191c001465589f6)))) (q (q (q (w 0x192632480028c8f 0x152001c64b0005 0x198402a464b8cc6 0x15633380548cc3) (w 0x1c2331c66f00e1 0x1a340be40718ce2 0xd4635c835082fb 0x1792333c72f0bc9)) (q (w 0x1cc42f2466f8e5a 0x5f6393817c8bcb 0x1ba21a8c72706a1 0x1bfc37946718dfe) (w 0x1ae63a986ec8d1b 0x1bba354c7490d51 0x1cec33746e98e92 0x19de3a186768cdf))) (q (q (w 0x1b2a347c7430d1d 0x1d0c38d46cb8e86 0x196e399865a8ddb 0x191a348c7330d21) (w 0x1c8432446478e66 0x192e390864a8c93 0x1a2a331c7210cc5 0x1bd4038468b8dea)) (q (w 0xe35a800280e3 0x5a02ac6b500a9 0x1f400b4037806e 0x1ad63af801680fb) (w 0x5a015c02b002d 0xe400b4035806a 0xee01d80168073 0x5a03cc079002d)))))) (q (q (q (q (q (w 0x1e7400b407b80f6 0x1bce3cf80168ddf 0x5a37ac7b3002d 0x1e9400b46ff8f5a) (w 0x1c863dc80168e37 0x5a393c7a1002d 0x1ef400b472d8f62 0x1cc63e480168e5f)) (q (w 0x5a399c7c1002d 0x1f1400b473b8f6a 0x5e3d480168e87 0x212005c00b0109) (w 0x3c042400d801a 0xfe016803e801f 0xfa00dc02d0035 0x22400d403f8112))) (q (q (w 0x11e01180468037 0x122022c0230089 0x6435a40498046 0xae3b0802a8033) (w 0x1bba01ac0230069 0x1da437940858ece 0x1bbe3c086f48d6b 0x1c6a379c7790dfd)) (q (w 0x1e2439046f58ee2 0x1c6e3b687268dff 0x1cba390c77d0e59 0x1e6439847278f1a) (w 0x1cbe3c887328e5b 0x1d0a398c7850e75 0x1dd400b47338f2a 0x1cee0ca88d8802f)))) (q (q (q (w 0x1d0e2b582210ae5 0x6823a4c3e106c5 0x8961458289044a 0x150a3a9c4fb1411) (w 0xa3a3afc03b0072 0x4523b0c027004a 0x86c2b6476780c6 0x200c06588288ed3)) (q (w 0x12604880488f03 0xa2414782730341 0x1e26286853a8f0b 0x1e3603e807909a5) (w 0x1e4628982730be5 0x1e5601380250515 0x146a3cec3090c55 0x1e86393879f89fa))) (q (q (w 0x2a643d2c5770a35 0x1eb63cf88768f53 0x21da3d8c1570229 0x1eb63d687b38aee) (w 0xe6a3dac5031469 0x1e743fe47b98856 0x151c29d47bd8ffe 0x15cc3a182068f83)) (q (w 0x15aa3e2c083084e 0x2b742b647c995ba 0x70c2a14a35840a 0xae401e81e08387) (w 0x2bee2bb882e95f3 0x2bf615b82b50ff5 0x2bf440882b90ff9 0x2bfe102874095fb))))) (q (q (q (q (w 0xa72580c1f90add 0x12ac42f4b0384ca 0x12e442a4b0590d2 0x1bc2582cb05095e) (w 0x2c1e23d84570db6 0x1cda584c68502c9 0xdcc22a4b0b8ea6 0x10400186bc961b)) (q (w 0x1a22208c0330822 0x1d52344c1650c96 0x2c3e3ce86bd9412 0x1622588c2790395) (w 0xbf630c861d05fa 0x158a589c57b0e75 0x2c5635c871313ae 0x3c005800d0ddd))) (q (q (w 0x243c30d47e18fc2 0x22c26f4b178b12 0x40c4504b19811e 0x1af613286bc9637) (w 0x19aa58ec4fd1411 0xe5a58fc30d0616 0xc2414f4b21885a 0x2c962818a689647)) (q (w 0x2c9e39f86fd09b1 0x1ed2594c97b08a9 0x5e40d94b2b835a 0x13620bcc1e103be) (w 0x10cc26c41b3886e 0x6ac0d3888a965b 0x2cc612f85dc965f 0x2cce3f387b70cd5)))) (q (q (q (w 0x1e7259ac30d0c55 0x1152481c5ff1206 0x2ce61b88b378db6 0x18a259dc5a50a75) (w 0x162430d4b3d8b36 0x126c24e8b16967f 0xf41d24b1785fa 0xe25a1c4371683)) (q (w 0xd0a5a2c00f0016 0x7ec2b64b4782a2 0xdc42914b498a26 0x2d3659c87569697) (w 0x13625a7c54b0c0d 0xda422a4b51881e 0x8c411a81da86d3 0x2d4e27e88728463))) (q (q (w 0x786044808d03c1 0x1182507ca0f0bf9 0x28f25aac4af1132 0x6141034a3d9382) (w 0x2d66257846096af 0x190a322c5010c89 0x236a1b4c65d06d2 0xdc41d04b5b89f6)) (q (w 0x1974059864296bb 0x23d422a837306d6 0xe7a059c6691112 0x22225afc37106fe) (w 0x2d421b4c66906d2 0x1c0c4bb4b518966 0x12fc49c4703897e 0x2d862a8860a9273))))))) (q (q (q (q (q (q (w 0x136a5b1c8bf0ccd 0x11825b2c149027a 0x264230409f813e 0x2da62ca886c96cf) (w 0x2dae32f8b511111 0x1bd25b6c00d0e5d 0x8bc0ef46f5801a 0x19a40908b0896df)) (q (w 0x2dc61f9844c9613 0x184244ec1ad1139 0x19aa5b9c2e30afe 0x13645a882e307de) (w 0xc2c18686130c1e 0x9945914b758c56 0x2dde2bf873a9647 0x2de6186830b1111))) (q (q (w 0xb8c30882110591 0xdfc1d187da8423 0x17fc44d8b0296f7 0x7041544b7d835a) (w 0x2e060ab849096ff 0x22c25c1c0ff08f5 0x2e042454b858612 0x2e1e3d884909703)) (q (w 0x16741c2870f12ed 0x1c3e1c0845e870b 0xfd61aa83f506ed 0x69e28381a70a55) (w 0x11825c4c52708bd 0x1b6635886db0db2 0x1bec55781b30cb9 0x2dfe13c8b7e9717)))) (q (q (q (w 0x39a5c6c2e50c25 0x15436a4a919522 0x2e462818a08971f 0x118a00dc6590035) (w 0x13d25c9c033005e 0x127a5cac093012e 0x2cfe17e8b3f05f6 0x24c04b805909ed)) (q (w 0xdb41cf4059972a 0xbf42508b3e86db 0xd6c212839685fb 0x222432289c0872f) (w 0x128601e8b5c873f 0x1d5c164855f0c51 0x1ac423142c98d56 0x1aae25c885c8abf))) (q (q (w 0x13da59fc17501f5 0xe943ed4b5d8892 0x14f25cac08f0112 0x12ec4bb4b978b4a) (w 0x3400780369733 0x105c0a488889737 0x14342878726973b 0x2cee2858b3a973f)) (q (w 0x1cc253cc1a314f1 0x2e863f2800d0016 0x2b62565c5eb1595 0x2b6649e82dd0482) (w 0x2e8e16c821f05bd 0x1a6a5d2c12d05b9 0x112c27b4ba79412 0x2eae1a9839a9753))))) (q (q (q (q (w 0x186417f830111b9 0xe2c44548dd8c36 0x26141d14bad8712 0x2ebe541852c930b) (w 0x1842c84bb188c6 0x334323459180c6 0x2ece0d685050542 0x17ac5dac2f90ec1)) (q (w 0x2ee60af84da976f 0x1d825ddc5eb12f1 0x270c3094bbd8bd6 0x142a586ff09f6) (w 0x1d2a5dfc009000e 0x2efc3be86131672 0x98c5de82e10c0e 0x1c0048bbb0e66))) (q (q (w 0x228259cc5eb000a 0x18da5ddc37306d6 0x18342534bbd863a 0x17659c805d00be) (w 0x2402e8bb70e65 0x2cfa02ec005000e 0x234c3b8405f88d6 0x253c235871b0566)) (q (w 0x2402e826f0eea 0x1e623b8c005000e 0xc0c18484a90c6e 0x1a6433e829f0ea2) (w 0x32c138877904c6 0x29623bac26f0eea 0x119c3be87750dae 0x1dc402e85eb0c12)))) (q (q (q (w 0x1dc402f876c8ee3 0x8e02e80250046 0x15d4126843314c5 0x146c0ef83a50a56) (w 0x251c49886c5117e 0x6b4581869b0d3a 0x24944d4405d89f6 0xb8417c873300bf)) (q (w 0x8c39785eb0ec2 0x8e0048007000a 0x24b234ec4a908c1 0x145c22a47618646) (w 0x249c30789051412 0x1dc628188828edb 0x18a23bac2030ad9 0xaba3bcc30f15a6))) (q (q (w 0x2b5a3bec1bb063e 0x49422b4799863a 0x2b4e1f6845494c7 0xb5a567c30d159d) (w 0x8c3ca4ad785d2 0x2ce626586368f2b 0x2ce25dbc3871431 0x1ab41734b39864e)) (q (w 0x33c23046ad8c96 0x2ed62fc8bb4977f 0x17a5e0c6a10541 0xd341e54bc385c2) (w 0x17dc5e1872e8797 0xa140048007000a 0x8c01280270f2a 0x962be860e8047)))))) (q (q (q (q (q (w 0x140118bb50e65 0xb62002c009000e 0x18ac23d830301fa 0x26ac2314007895a) (w 0x18aa011c6010013 0x9e188829f028e 0x23d23cac5990cd1 0x12ac3a84bb5816a)) (q (w 0x2e763218b9c978b 0x27da5e3c36b0c8d 0xe0c22f49ab9356 0x105c2944383897e) (w 0x2f2e0de85409793 0x11525e6c36b08a9 0x2f4634d8bcf920a 0x1036270840d0871))) (q (q (w 0x28225e9c40b0875 0x91c0e54bd584d2 0x2f6612281ca97af 0x4f609e813f0c55) (w 0x122c09fc42f0ad5 0xf7c2d4856a97b7 0x2f7e255846097bb 0x294a4c4c0c11311)) (q (w 0x196401f4a538952 0x2f86207843a8cb3 0x11825f1c4430bad 0x16543144be58972) (w 0xab419080da97cf 0x4542464be98552 0x2fb611d834497d7 0x18aa5f7c4bf12ed)))) (q (q (q (w 0xe1c2504bf1897a 0x2fce26286328943 0x2fd61c384ab08bd 0x36a5fbc54912b9) (w 0x154c3054bf982a6 0x2ff62338b6097f7 0x2bca5ffc323055d 0x64c4504af3862e)) (q (w 0x14aa601c1951803 0x3002602c1ab0462 0x118239dc8d90e76 0xef2600c463082e) (w 0x2e72603c44b0a8e 0x14ac1a5817b0466 0x27431386290a52 0x12bc26c4b9d8bc6))) (q (q (w 0xbf600282fc9813 0xa22605c1350c39 0xc0618085f9026a 0x303628585b70a85) (w 0x17e417c8945068d 0x302c3c24945800a 0x302e00285f912d6 0x186a607c1a1050d)) (q (w 0x2514130825f1816 0x1ad62fc86b505f2 0x2fa4a2c2651419 0x24044cd4c0b826a) (w 0x452608c5fd0e6a 0x282c2fe4c138256 0x305e25c8626982b 0x162260cc4fb1381))))) (q (q (q (q (w 0x140334589800a 0x229e00288a680cf 0x243a4e3c005138d 0x144b5490f800a) (w 0x273e00289ce92d7 0x2b724b0c00512c1 0x143a04add800a 0x127e002849e8e83)) (q (w 0xea3afc0050ebd 0x1401c403b800a 0x1f6002807c8073 0x1e201bc005006d) (w 0x143e44079800a 0x1e36002878c8f93 0x2bfa03dc00500f5 0x1451a4aff800a))) (q (q (w 0x2d160028b44946b 0x2e6a58bc005162d 0x1446e4b9b800a 0x23761a5845e800b) (w 0x306e14580a712c1 0xa7c0d680cb100d 0x17c45f44c1d853a 0x3c005871a97d3)) (q (w 0x148a38dc7cd001a 0xa12291c021003e 0x1782142c28f0bd6 0x3c00b428f84c2) (w 0x307e3ea800d0016 0x18da610c5c31545 0xe4429f4c23864e 0x10d4091866a984b)))) (q (q (q (w 0x309e0d984d909b6 0xdba614c25f067d 0x9ac504436f8afa 0x1a0c3238645020a) (w 0x8dc331866d1112 0x10540a1809b023a 0x1ba423c847b0c56 0x101409b80668c8b)) (q (w 0x9f413f80168cc7 0xbbc17880668d07 0x30b610285709857 0xaaa617c013017d) (w 0x20fa5ecc2ad17b2 0x30c641288451656 0xcf2619c2610bb1 0x61409381a103c6))) (q (q (w 0xa1415482d705b2 0x224261ac061062e 0x30d618b8c350252 0x2eae1e08bab0785) (w 0x37a61bc5750bb5 0x30e607d80f90146 0x246a61dc3031235 0x18ac1818c3d8182)) (q (w 0x310656281c8987f 0x22c2621c6e30ea1 0x2d8a622ca090d36 0x179c3044c4784ca) (w 0x15d42bb8a4c9893 0x1952526c097012a 0x44c2484c4b870e 0x27fe2f689fe989b))))))))) (q (q (q (q (q (q (q (q (w 0x1f52627c35906f5 0x1b8c4f3c75113ce 0x232c1ae83bc98a3 0x142c2a288e69197) (w 0x12a453448e79892 0x15c04b809309e6 0x1f944ff8a1698a7 0x169c2b387f918a6)) (q (w 0x1fa402b84f90b26 0x278c3fa456791ce 0x159c2ee85750b06 0xd5c27c8097012a) (w 0x154446543579892 0x16c62783570fba 0xd5e47380970122 0x4842b3cb8f0871))) (q (q (w 0x239e4d585fc9197 0x183a4d5c57513b9 0x22f411249ff8aea 0x176a5c7c5ef0bce) (w 0x1f742aa83bd0dc2 0x147c2ba836511b6 0x22f414581911486 0x25c04a8091171e)) (q (w 0x144c2f785e709f2 0x22fc39b8905128e 0x142c3f485fd0e7a 0x14725c7c3570fe2) (w 0x1fb43828c498aee 0x6443098b8f0e96 0x13e4144828b05c2 0x1fc23f6c5ef0bce)))) (q (q (q (w 0x1fb4057835713d2 0x1fb608982dc86af 0x2e3e2fe88c30a3d 0x1fd2629c5830c31) (w 0xd5e1ab8c5580e6 0x136a1aec35d0735 0x28c4b04c5782c2 0x125c5354c598516)) (q (w 0x316e2fc861894d7 0x2aca4dac9011369 0xf842454a6b94d6 0x1404510845898bb) (w 0x114445d4c5f89fe 0x19f448089389177 0x32426084609273 0x164c5ce8a0898c3))) (q (q (w 0x1fa42f085dd145a 0x1154307871d0aea 0x241449388bf08ae 0x21c3b287370e7a) (w 0x1c763cd8097012a 0x281a516c30314f5 0x11d453587f50e3a 0x184a38ec05900ae)) (q (w 0x1c743aa892713a2 0x29ac3fa80950126 0x151459d87068e3b 0x119c3ee89f70fd2) (w 0x250422f837f140e 0x12a402c87570d62 0x25c049871d09e6 0x264435f47078c46))))) (q (q (q (q (w 0x1f443f484a1070e 0x119c2a985450fba 0x281450349918f9a 0x17742ef85751322) (w 0x12a438386270b26 0x254049871d09e6 0x16453587f5012e 0x1fe44f387cc8e0f)) (q (w 0x1c7639a867d0e0e 0x264606080cb1401 0x86451082670ed9 0x115c309860f07e2) (w 0x19f44c884630696 0x24143e684550e6a 0x1c7425489bf0faa 0x1c1c3fc8737124e))) (q (q (w 0x314238eca6b0fea 0x13cc3ee84a90c2e 0x25c049805708ce 0x1c1c3fc80590f9a) (w 0x26444f687f09323 0x1c1c3fc87cd0e3a 0xf142ba856a8e0f 0xaba38ec4790c1e)) (q (w 0x296a4c8c2ab1622 0x2746383805908d2 0x279e315814508c1 0x17f439b890513a1) (w 0x1c1c02c846b0fe2 0x1c1e008811480b3 0x1d5a4e8c4b913ed 0x5fc0d049ed8dca)))) (q (q (q (w 0x28162a28a7c9403 0x1382510c26f0551 0xdcc53b4a5b87de 0x15444f187dc94d7) (w 0x1fd42ee85df0aea 0x25c04a859314fe 0x27e43144a7d89f6 0xd1c18182e113f3)) (q (w 0x29f404a8093068a 0x1b645844a7d98aa 0x136c5a88b65046e 0x12bc4ad8a3908ae) (w 0x1d3c36d89010dfa 0x2814307874b0e8a 0x29f43f480730fea 0x1643f2879b010e))) (q (q (w 0x29f606e862c940b 0x2dd2503ca05140d 0x249c37e8b8d095e 0x1d9450387370e7e) (w 0x1643f2879b010e 0x1f6603987f50fb2 0xcf402c89870fc9 0x25404987d905d2)) (q (w 0x24e50287f1112e 0x167c3148233156d 0x26de2d689b68fb3 0x24ba502ca090dc5) (w 0xadc3e887f10bee 0x68c4db492f8566 0x26de04987f906ae 0x1fe4503c3230551)))))) (q (q (q (q (q (w 0x29fe13781a30126 0x1fe2584caf70fe9 0xc52588c0930b5a 0x84c107809b059a) (w 0x9a457c80e5053e 0x190c35981950186 0x58c44480710cbe 0x1e6c043876502c2)) (q (w 0x1cdc354803d0126 0x1cd434c873d1262 0x1f94301873f1286 0x30c44540e580b2) (w 0x1e6c0438765018e 0x21c07280e6810f 0xe8421a843706ce 0x1cfc36289430746))) (q (q (w 0x6a401e86030e7a 0x15143e887f1034a 0x150c29e837f0a92 0x1f740d183571622) (w 0x24bc02c87e5136e 0x317a043ca7f0faa 0x6544fe83711686 0x241449886c503ba)) (q (w 0x23f430187370e7a 0x15d43e882b9007a 0x2542ef85dd0a92 0x1643f28087012e) (w 0x1fe450f87f10b5a 0xdec1e140878126 0x16c29d839108e6 0x1641ab80970122)))) (q (q (q (w 0x16e2fb8b4e80b3 0x892048c0870fba 0x16b402c40c384de 0x1f7404987f901c2) (w 0x258202cc091010e 0x151c02c409182fe 0x24202cc0870fba 0x29344ee40878022)) (q (w 0x24604987f90fe2 0x2542ef85a71395 0x25604987f9012e 0x293404a85511405) (w 0x24c3fc87f50122 0x1cc02c87e909f6 0x24618e863480b3 0x29343fc40958b4e))) (q (q (w 0x277c02c40978126 0x16603987f5012e 0x116c039c0af0509 0x3961b880c78322) (w 0x5862fc82f30c41 0x2c220eec1810341 0x195c02b8575012e 0x287450f87e880af)) (q (w 0x1f344a7846d0fba 0x24c3fc865700b2 0x13ec4f1405780ae 0x24e0c381c880b3) (w 0x2f6204bc4b312ed 0x9bc4b08c590022 0x83e25684d8830f 0x84e17080af0511))))) (q (q (q (q (w 0xa82166c3091605 0x345a2431584ca 0xd9e02b895286af 0x2c007800d0ebd) (w 0x2a45fc43c380ae 0x10de4dc83c2886b 0x34005800f0dfd 0xd941dc447380ae)) (q (w 0x195e2858b9e8c43 0x30b23afc23f16ad 0x143c0e147658a26 0x1e6e2818a288387) (w 0x10423e2c42f0f89 0x1e1c5994411869e 0x1f460458a648f9b 0x2cba3eac5f70511))) (q (q (w 0xcc5d647dd8062 0x1fa600f8c028fcb 0xd5a3d4c55b0f51 0x1fc6123835780ae) (w 0x7b23fac04303d5 0xd941df47f98086 0x23360ac88cc91fb 0xefc1e083fb06f5)) (q (w 0x1cca4a9c39b125f 0x15c006800f0016 0x26e60ba84f4936f 0x18ca4e5c327136d) (w 0x16fc55149e38b7a 0x179c10187409407 0x129a3a0c0570bd6 0x124c245812d0802)))) (q (q (q (w 0x13ec28d4a1f93aa 0x15c0058b9a9453 0x29960548114949b 0x45253fc061094d) (w 0x17a4249848b025a 0x270e4e1860e9547 0x1e92584c3711895 0x105439147a589fa)) (q (w 0x18ac3138479046e 0x1952588c9010d72 0xd9a32ac3870b2a 0x179c29e853b0856) (w 0x25344f74b2f82ba 0x28243aa862e929b 0x7a25a1c3091667 0x13f44f04b458372))) (q (q (w 0x1b6426d49e18aee 0x2e6e0dd82a896af 0x139c0b98add0bb9 0x5741554b9d80ae) (w 0xa925cfc5eb02b6 0x29ca152c30904ca 0x2dc2539c30904ca 0x15fc2b3441d883a)) (q (w 0x30241b981250716 0x115c22f860f0c26 0x1ac449386fd08aa 0x1d5c3aa875b0db6) (w 0x1d2a5b8c4af142e 0x9945054bad966e 0x17725fcc6031417 0x15542f0425384a6))))))) (q (q (q (q (q (q (w 0x30b61328a089807 0x2c2c2fe4c4b9352 0x283e1328a0e9617 0xb723fac5550fe9) (w 0x49c2794c51821a 0x151c22585d698ab 0x318e27d89fc98bf 0x1232532c15314c9)) (q (w 0xf8a632c5e90932 0x197a1adc42506b6 0x183c4448ad30432 0x167c26c8aaf0c26) (w 0x12bc51c8ad117de 0x81a5f7c7570df6 0x31a62898c678482 0x169c3e4856f0c6a))) (q (q (w 0x31a42b74c6b80ae 0x3c3794c698ad6 0x31b602b800d0016 0x15c42b58243040d) (w 0x18b406e8ab698df 0x18b612381c881bb 0x31c62f7853f0f12 0x14f256fc15d15bd)) (q (w 0x15c156853f119a 0x15c00786f4919b 0x15c2c4856c8deb 0x2dc33b868698e7) (w 0x2d9c09080e302ca 0x1e12090c45709b6 0x15c6154677817a 0x20ac0d688609857)))) (q (q (q (w 0x18d43f882b098eb 0x13342678a9a98ef 0x3c5b64a9b80ae 0x13f46244b6d80ae) (w 0x3401d85409893 0x15c1ab800b001e 0x2174575887c98f3 0x31f61c9854098f7)) (q (w 0x1ab263fc5470b5e 0x15c2c44c818432 0x19e02b80668b13 0x112023c057008d) (w 0x15c453404580ae 0x271e02b89c6914f 0x25aa487c057121d 0x15c4e7496b80ae))) (q (q (w 0x2b7602b8adc939f 0x3a24fc057093d 0x15c005400f80ae 0x3602b800c8017) (w 0x2bfa3e4c0570f91 0x15c51a4aff80ae 0x2c5e02b8b16946b 0xbf2002c0570009)) (q (w 0x15c33142fd80ae 0x16a42d5800a80af 0x18a449f87228cc7 0x32161c38a3a9907) (w 0x13ca643c3250019 0x32644c3370c62 0x2c8429f42018402 0x16344874b218a7a))))) (q (q (q (q (w 0x165432887b48b1b 0x82e10f820a8ca3 0x2ca61b88b2914ad 0x19a645c7430ebd) (w 0x1234245810d07b6 0xbdc17a8066991b 0x32460df82ac991f 0x2932649c0bd0511)) (q (w 0x325655386350b66 0x2c92004c0090bf9 0xc9c31a4b258b2a 0xdb6569836c992f) (w 0x81a3cac59b0f29 0x6362b7856b031a 0x2f4569c1a10509 0x26ee2fc89ba9933))) (q (q (w 0x326e2e085c31499 0x10de29e81c7086d 0x2fc64ec0610341 0x143401b4c9f92c2) (w 0x2f4c1d24ca18a1e 0xbdc0bb4bd38742 0x32962d987f09947 0x31ba653c26f1569)) (q (w 0x16b431c4ca987c2 0x1a4634886609957 0x32b62d785b11499 0x16ee2dd85b91499) (w 0x9bc18f8a4d0559 0x1cb2657c32106ce 0x1872658c00b001e 0x233455a458d8b1a)))) (q (q (q (w 0x32d60df85491967 0x15aa65bc31705b1 0x35c1574cb987c2 0x170463e43318662) (w 0x32ee12a81e498fb 0x21fe2a7839110fd 0x41265ec5b50c69 0x3fc58d4cbf8cfe)) (q (w 0x33060cf82849637 0x330e2f385ef0515 0x26f2662c26d1381 0x66c5a249bd8896) (w 0x19c6478c92968b 0xbfc2c78ada9927 0x9842a481ea85ff 0x332618f8344998f))) (q (q (w 0x332e1fd840109ed 0x14aa658c00d1961 0x3172666c1ab0b2e 0x23cc55b4c5d889e) (w 0x54c05480de91e7 0x31466158c50999f 0x9c42b6858515ba 0x19c1ed87c899a3)) (q (w 0x335610c866a99a7 0x2b443ec8cd78afa 0x24043078613127e 0x1cf439a8927117e) (w 0x21401585fd0e6e 0x26dc5d08b6d0032 0x32c460f84730016 0x6be0d7829c99b3)))))) (q (q (q (q (q (w 0xde41fd83a70861 0x2fc1424cdb86f6 0x337e27e8b8e99bb 0xb72670cb710c55) (w 0x12bc4324ce385d2 0x73618b81cc99cb 0x219a673c4af10c1 0x21ca674c87d095e)) (q (w 0x1c144a085fd0f52 0x2602675c62b0eae 0x21ea52ac27d14aa 0x2e3c43c4ced971e) (w 0x6440b08ced19d6 0x29542f381cd031e 0x122c16a84a9099a 0x9f404183030922))) (q (q (w 0x336a0e6c7651532 0x33b252ac4cd0b66 0x164c4c0819112e6 0x1d9454c830319b6) (w 0x151c2aa81cd0bd2 0x275452a836506f2 0x6046714973802a 0x17a44b984891302)) (q (w 0xde42a38555039a 0x9f400a836513aa 0x25ce2fe886c839b 0xde24c0ca7710f5) (w 0x540e68cdb8aa2 0x2da65b48872839b 0x21f42fe88c30f59 0x25d43d44ce390f6)))) (q (q (q (w 0x21cc436887917ce 0x271c4c089a512eb 0x10bc2f685e919a6 0x295424784910952) (w 0x275418183650a8e 0xdec032806306f2 0x33b6266848e99d7 0xdec031811519d5)) (q (w 0x7340408011002a 0x12442f4860899d7 0x18c1d9811519d6 0x441bd89d506f2) (w 0x7360e68081002a 0x2062675cc8f050d 0x140c2954c7598ea 0x21c4509885299df))) (q (q (w 0x33c609481149427 0x90424885f1031d 0x440068367022a 0x5740aa848e99e7) (w 0xde2679ccf319eb 0x25d443d4cf7802a 0x64467ccb8f12eb 0x2a6467c4cfb9532)) (q (w 0x33e630c81910606 0x33e24b8c9710c55 0x12442f481c3129e 0x454124856b190e) (w 0x18c6798011001a 0xd941bd89d519ea 0x33dc1d383b3002a 0x9042b641c3839a))))) (q (q (q (q (w 0x2e1c2454c878492 0x17b41bd89d500c6 0x70e00a80110386 0x444679c3190019) (w 0x337c43d4cf7891e 0xb442484cdf90ee 0x33dc0ae8cf299f3 0x70e0e181cd13aa)) (q (w 0xde20e6c97119bd 0x26921d3c3a706a6 0xfec2ee49718952 0xec41fd837c99bf) (w 0xdf4009876699e7 0x1eb443e4cf786f2 0x92467985dc99fb 0x2946784cff847a))) (q (q (w 0x34060c881e499e3 0x17f443989ef10f1 0x1d5c3aa8941124e 0x340e2548ce30c56) (w 0x3c005876706f5 0x150c46387a88ecf 0x26dc2f686310e4e 0x123c007800b06ce)) (q (w 0x1f2676cced0922 0x122c682c44f08a2 0x1d9c6764d07899a 0x33b64ea8d0706ca) (w 0x114401b80390559 0x275424885f1089e 0x155c2fb80c29a13 0x1d9c682848b1a06)))) (q (q (q (w 0xccc6848cf719e2 0xe9c181836519da 0x1862061c9d519ea 0x341c3b384910bd2) (w 0x26ea676c9d519ea 0x34246788cf784de 0x33fc0618ced0666 0x30e4ea8cf50386)) (q (w 0x15445b64ced8632 0x1e84459873d0bfa 0x26dc1bc87270aee 0xd94683800f0016) (w 0x1ea23d0c9d519ea 0x1c9c2a385fd1186 0x113c1bc87330e5e 0x27541b288bb0916))) (q (q (w 0x1e8418183651a06 0x1940d08ac28f43 0x15442a98cff86fa 0x70c0618ced0f42) (w 0x187c2f48cf88f43 0x275406187a10c32 0xec41fd844c8187 0x21d42ca886e8f43)) (q (w 0x7360c881cc99db 0xa2a32ac5770ca9 0x1d443ff4cf984de 0x9bc62c82ac9a0f) (w 0x20f461888129a13 0x21bc59588209863 0x3132685c8751066 0x26943964c4d88a2)))))))) (q (q (q (q (q (q (q (w 0x2c046344d0d8e5e 0x1946374d0f8492 0x3c248837b0bda 0x31a2688c9d50ece) (w 0x1f142178c4f00ca 0x343c6888d050916 0x19a689c9d519ea 0x70c6894d159662)) (q (w 0x2bbc0054d138186 0xb542b84aef88a2 0x345e245848f0bda 0x3466124888100f5) (w 0x15bc2f682d50921 0x15446864d1b8ad6 0x10bc00784a906f2 0x345c68c8d1b0c62))) (q (q (w 0xc0c4ea8cf5189a 0x30e68980c30386 0x70e09681550229 0x5742668325001d) (w 0x4c0e1844f0926 0x343653b887899eb 0x4c0e1844f0925 0x344e06189d50052)) (q (w 0x345e11e82490bb9 0x340a68cc2651169 0xd9467a8d130aa2 0xdf401489d50606) (w 0x265267ac0c30802 0x2a64487822b0322 0xd9c120823d0a86 0x229c31884cd001e)))) (q (q (q (w 0x7341154d1b82ba 0x8f41208303121e 0x92412285431532 0x29820e6c8a70952) (w 0x113c0e683330bf2 0x18220e6cd1b02ba 0x33d424981cd0bea 0x4c22783b30386)) (q (w 0xe9c0148c4f06fa 0x30c200836513aa 0x15dc4d8879e8387 0x3c006800b0e4e) (w 0xe9e4db8a9b039b 0x2912530c0830665 0x323c1444a458aee 0x543e2800e99eb))) (q (q (w 0x5742008029189e 0x30c68984831a1e 0x9bc67541c38386 0x29860408a6099d7) (w 0x343e09a81370519 0x2272689c49900cd 0xa4061489d856a 0x13342d984309a37)) (q (w 0x3476195832d001e 0x3a681c3031a05 0x340c64388810b52 0x34741ac836502ba) (w 0x346c1aa835319e6 0x10c40074d038386 0x33ec1158d170b9a 0xb5416880671146))))) (q (q (q (q (w 0x287c24984990222 0x113c18183651a06 0xd541a98cf31a3a 0xdf42a381c31a36) (w 0x271a0e1c0c30802 0x70e0e182d18bf2 0x10c216ac1fd0ae1 0x15441be43538986)) (q (w 0x30c681c40119f7 0x17f443940c38386 0x346e00581148387 0xe9e26684cf074d) (w 0x16d468ec2590bb9 0x13343b384909a3f 0x18dc65e89d5099e 0xe9a3b3c0c30052))) (q (q (w 0x18dc0148619197a 0x30c1b287670bd2 0x20c41848974874f 0x100424547679082) (w 0x1e7a1bbc3f506ee 0x20fa4bac82f15f6 0x165444747a58f4a 0x210c43788751066)) (q (w 0x342c61689749a43 0x1cf44a388bf1862 0x13b2618c5fd0e6e 0x23ba685c3b30762) (w 0x33f440788b3056e 0x30c2477c87b106a 0x342a618c7671532 0xdde1bb8a1f0052)))) (q (q (q (w 0x1e964ba83090f49 0x33f642183091065 0x240469087a50c55 0x342e39b8735128e) (w 0x17fa690c7670bfa 0x1d9e3b38d0b15fa 0x72c15748ef91de 0x55c00884d30106)) (q (w 0x124403187b114ca 0x342e014837b13aa 0x1ec453280a501ed 0xdec4ea80630922) (w 0xd9425488ef0052 0xed42a385551a16 0xe9c06183790766 0x16c468e48ef86ee))) (q (q (w 0x17743f882ae9a17 0x18c5328d1b04b2 0x130c54b837b0922 0x20d254bc029098e) (w 0x211443e87b31a32 0x5d461c4d239532 0x155454b8d230ece 0xecc1da83b10a8e)) (q (w 0x12a447784c706f2 0xe9c061836506ee 0xed64ea848a86ef 0x17ca3b3c15719e1) (w 0x151c28a80ab0bf2 0x275424880630f62 0xa41da837906f6 0x246c61840ab86ee)))))) (q (q (q (q (q (w 0xdde2478a6519c6 0x21cc43c85770c81 0xaa44e980af135e 0x29321daca990f1a) (w 0xaac15480370382 0xed426384c30383 0xed46908d22876b 0x271c03183770952)) (q (w 0xde44ea85470aaa 0x17c4228802906f6 0xd941d380ab0bd2 0x2d2403c40ab8186) (w 0xe9e061863686ef 0xfd42ac85a500e9 0xed6257894a80eb 0x424087837700cd))) (q (q (w 0x144c68e82068213 0x2754032856b0ade 0x8042b6420786f6 0xec410343778a26) (w 0x344203ac0ab00ea 0x1d42d585a9001a 0x15541bc40758156 0x27545c0407580ea)) (q (w 0x258203ac02900ea 0x604100834502d6 0x15c463785cd0b52 0xdec4ea80650ad6) (w 0x17b42f485f108a2 0x1d605580c300ea 0x2ae2df81f90ad9 0x20b2100c16f15c5)))) (q (q (q (w 0x15c2103c83d0f3a 0xda1d8c56b0486 0x341c41243f58146 0x20d43a8880e8a2b) (w 0x23be06687e48f1b 0x65a4b0c2651061 0x2c643f146918d22 0x2a5e1328a3a94cb)) (q (w 0x20b2618ca7716d9 0x2b82678c82713ee 0x169c31c412b8256 0xe9e26783a695c3) (w 0x20ea683c751100d 0xf7c09f4d11895e 0xdc01c82ae827f 0x7e4128822a9a43))) (q (q (w 0x2f6e1ef8bda84a3 0x284a691cce510f5 0x2a401b4a13917e 0xd5c52682ae8153) (w 0x21cc592884e9a4b 0x349e4cb89730bfa 0x199a2c5c5950b15 0x9940d685031426)) (q (w 0x21dc4388823106a 0x140c5b14a13908a 0x21b441882651656 0x34a64208873103e) (w 0x1d2695c0d71499 0x60c112407599b6 0x336e1378cf90be6 0xaa2696c46b129d))))) (q (q (q (q (w 0x2bc4d74d2f838e 0x444263848e9a63 0x34d63ec866a9a67 0x2ea4174817519b9) (w 0x31341bd837900c6 0x2b5a66ec07513aa 0x337413881a10302 0x1d41bc80c30aaa)) (q (w 0x30c266ec37b00ca 0x30c603d807d00f2 0xe9c00681ff15ad 0x3134618827114aa) (w 0x30c03a89d506ca 0x16545b88a38874f 0x1fbc43c887310ca 0x7c4cb85fd12e6))) (q (q (w 0x1d9454c8ce3132a 0x5841b28c4d1862 0x221644287a8803f 0x275466e83a7003d) (w 0x15441bc854700ea 0x140c2c5401f86f2 0x21bc43a88510bfa 0xde203ac87910fa)) (q (w 0x7e014801f0766 0xa6215842f0a85 0xde62548d271301 0x3a1d3c27d1579) (w 0x113c5c08bdb0762 0x90c66f80668b17 0x10bc2ee424383ee 0xd941bc49738842)))) (q (q (q (w 0x86c4b9800e86f3 0x19c61582d703ee 0x30c138837906ea 0x2e041ac858b021a) (w 0x7c1aa844f0922 0x9dc049802886f3 0x3c4b9821b05ae 0x90a049c0150412)) (q (w 0xd6416b80930472 0xde42a4827105d2 0x12440868b810186 0xd541ac858b089e) (w 0x1c245c54093803e 0x1e8468f42438b42 0x13145c084cd001e 0x7c22783550126))) (q (q (w 0x2e0460983408127 0x124400987b1024e 0x7c0498355089e 0x64467540938186) (w 0x162e2bb883e86f3 0x122a384c4fd10e9 0x7c1aa844f0126 0x154400a8cfe8127)) (q (w 0x1ec600f80930aa6 0x15441be8063170d 0x113c1aa80930f62 0xd0a049c01f0026) (w 0x8e419f47b184b2 0x9c4174823985ae 0xe1c2578a9694ab 0x214443788671066))))))) (q (q (q (q (q (q (w 0x24c2454a979086 0x24e00f844f06aa 0x12a44c080770c4d 0xec42c9800f099e) (w 0x120c1b28881027e 0x1de00f83590126 0x1ea409fc9970385 0xdf446385470387)) (q (w 0x100403b83651a1a 0x17ac4e343558126 0x64451b43b19746 0x265469485f9121e) (w 0x2a641d88a7710f6 0xd941be85470aaa 0x3c2da82528763 0x7c26684cf0f42))) (q (q (w 0x24c1aa8497114e 0x100406183b0803f 0xd544538077090a 0x1200fc01f0126) (w 0x340c00f40058bf2 0x110c1a9401f8126 0x343446381c280ef 0x126403382d506ca)) (q (w 0xdec227801f143e 0x24c2008c4f13aa 0x4540a584f48187 0xdf41d98cf30186) (w 0x12644ea84930026 0xdec227801f143e 0x100467d80930802 0xdf2002c0050126)))) (q (q (q (w 0x24c20080050a8e 0x3c0888492803f 0x323c1154093889e 0x45608988908187) (w 0x24f416e82410411 0x70e25787308297 0x299a129c06514fd 0x1a5c12742d58b2a)) (q (w 0x167c334424f8cd2 0xdee18c87b086ab 0x1dd21bec4951a25 0x9dc34143b18b56) (w 0x1a0e0058b6c8767 0xdf427983b709e1 0x4341eb8066876f 0x1a5e227848d0916))) (q (q (w 0x1772398c27f0fd9 0x16cc2ee443f887e 0x1e861c388508eeb 0x1fb616c84850c6d) (w 0x92a440c4cd1189 0x32da125c5b504b2 0xad441248c784ee 0xc0c45249d59026)) (q (w 0x29fe260862e914b 0xe841d183ed0875 0x2af60d58b6e8877 0x10ee32686d50875) (w 0x29b2085c10b0919 0x14a214dc3870536 0x2f41424a6d8a0a 0x2dbe06a803696db))))) (q (q (q (q (w 0x20fa5b6cb6d15f9 0x19a5c3c83d0b2a 0x32bc1554b8b8892 0x304e657833e97b7) (w 0x11242ea8443191e 0x31360ba89bc9863 0xb143ee834f1191 0x1acc504831304da)) (q (w 0x6b40d5803100e2 0x16540a484170e2a 0x24043da879b17ce 0x25b439e8735117e) (w 0x26a454c85fd128e 0xb144fa87f2858b 0x2082162c2d114be 0xb1616282d113ea))) (q (q (w 0x21ba1a7c4130795 0x17f439b89f105a2 0x15f428d42c5858a 0x298c30948c986e6) (w 0x1304444865f14bf 0x313a65bc93f189f 0x18942948417882e 0x32dc3c587bb0fd6)) (q (w 0x1e2c3dd87eb1192 0x251c5bb8927120a 0x207439e88bf0fb2 0x1cdc39a890110ea) (w 0x21ac54c82d10bfa 0x32043094cdd858a 0x337e3078aaf16ea 0x1f94359826b0625)))) (q (q (q (w 0x28422f829700e2 0x1c62308883028a 0x25dc31586270b3e 0xc4e3f587bb0f16) (w 0x2ea41a08495191d 0xae4404846902ea 0x232466f88630626 0x251c493867d0dfa)) (q (w 0x1cdc39a873f1282 0xc0c3c587bb0fd6 0x1cd448088750c56 0x8740ee43138bfa) (w 0x2a6416883128d67 0x12189c81d10d6 0x137a002c3650a62 0x1b544448439027a))) (q (q (w 0xc4a02ac0550cbe 0xb162ac82c519ba 0x105a189c4691371 0x189455b85290062) (w 0x1f644b68927120a 0x1cd4480873d117e 0x13ec39b89471192 0x249c4828c4e882f)) (q (w 0x1cf445f87d912da 0x105c49f84fb1192 0x240439b894716ee 0xc429645318e6a) (w 0x22fc29886d58066 0x92298c4fb0e7a 0x12542034cdd924e 0x33ce2c283db19c7)))))) (q (q (q (q (q (w 0xb5c67dc1fd00cd 0x323c1378317186a 0x19c0b983b699ff 0xedc2c38b30876f) (w 0x344e2c98d038896 0x2ddc25484170c52 0x1cdc39a8901128e 0x17342d48c129a4f)) (q (w 0x6b43e98c8f1a06 0x304e046808903be 0x304c15c83130f95 0x33cc69343138896) (w 0xdcc6864c138896 0x6ac2cf8ab69a4f 0x34a60b683468357 0x17342d485ab136e))) (q (q (w 0xc4c6098c8f1a06 0x251c498800519e6 0x12a416287370e7a 0x17f42ac844b09f6) (w 0x22c27087e28627 0x14443a44c13811e 0x32de20b8cb68e93 0x14c269bc12309c1)) (q (w 0x33a439f86fd1826 0x304e21c84e08a63 0x2dac30986d10246 0x34e625984b50cd2) (w 0xc4e2fe83130a61 0x164c10684170c51 0x146798d03076e 0x1cdc39a89471202)))) (q (q (q (w 0x112c3e784fb0952 0x15fc69c420d8bfa 0x240437e860f0fb2 0x1cfc4938cdd117e) (w 0x17f439b873d0e6a 0x1f3c410820d1032 0xe74189876f0f46 0x33ca106c2c50ab2)) (q (w 0xd0a189c585003e 0x11cc181816d115e 0x17342d485ab0c52 0x112c1898d030b26) (w 0x1cd44808737124e 0x29da298c4a9082f 0x8cc0ed4d398a32 0x76e1188629045e))) (q (q (w 0x21bc2fe853119cd 0xb441628559041a 0xb5c0868cfa841b 0x8be615827105b2) (w 0x2340ef8b891295 0x19f439e89310112 0x18aa118c5ff0e6a 0x24044bb807180e2)) (q (w 0x251c4b687350cfa 0x6ac27d86d50e6e 0x14c62ff873d117e 0x14c25c4cadd1a29) (w 0x189a118c20d0462 0x17f439a89011a26 0x1c6a298c44b0626 0x2ea41a2846904b2))))) (q (q (q (q (w 0xc0c5c4849902e6 0x112c313862b0b26 0x14c426384c3112e 0x112c18982310572) (w 0x8c610682c50ab2 0x20ec298cb8d163d 0x25b436a807099f7 0x251c45f89010cfa)) (q (w 0x1cf439a859d0b3e 0x8342ff894b0e6e 0x9ac3f24d1389f6 0x20ec50481450142) (w 0x337c117846108be 0x19f4493894119ba 0x251c4b6873f0dfa 0x6ac27d86d50e6e))) (q (q (w 0x18ac181873d117e 0x10e268ac7351202 0x19a426f8d3b8da2 0xd046938acf02be) (w 0x20cc67f8c8f1086 0x1bf41ce8d1510ce 0x6ac27d86d50e7e 0xc0c4bb873d117e)) (q (w 0x156439a89010c56 0x344c15a8231058a 0x286c3094d15841a 0x1ccc06a891a9437) (w 0x68450d8833101a 0x179c2f785130a22 0x3454031806519a6 0x189c31585930606)))) (q (q (q (w 0x1cdc39a89271202 0xae415a820d058a 0x2992399c5fd1a26 0x834118873309c6) (w 0x240433e80708463 0x252c39a859d0b3e 0x1f3c3d1876f0bfe 0x9646928afc80e3)) (q (w 0x130c5d4834508d2 0x340c24c8173098e 0x18ac2c983031712 0x225c22583130c4e) (w 0x152038c4fb00e2 0x183c3ec89770afe 0x337445f89010dfa 0x1cfc4a08aaf124e))) (q (q (w 0x17f439b873d0e6a 0x1f3c41080711032 0xe74118876f0f46 0x1c610682c50ab2) (w 0x8c61ed8447080d 0x10e41b983ef0a35 0x136409e86690da2 0x2c37a440789b6)) (q (w 0x1c616880708e67 0x189c23985931a39 0x105c48084c70986 0x27ea3d1c44b0e6a) (w 0x171c3158611173a 0x249c48085750ba6 0x1cdc39a84170f46 0x8dc02a44178bfa)))))))))) (q (q (q (q (q (w 0x18ac5a8857d0afe 0x1bf4557860f0c4e 0x1cfc4a089271202 0x17f443087370e6a) (w 0x1edc3f3839d082e 0x1c4168886f0f0e 0x1561628559041a 0x1c62be89df1191)) (q (w 0x8363b281130e5d 0x16a42d58d290d05 0x323c1db8d0304be 0x3472162c44b0626) (w 0x131c26186830b56 0x3382162c44b058a 0x21e43f7878f0606 0x2f7400743b790ca))) (q (q (w 0x83408882030a22 0x8bc44882d707b6 0x9c41748d23076e 0x2ddc2bf89de841b) (w 0x15641628d22876f 0x10e426c441780aa 0x1c1437e84068f47 0x167c298874b0e9e)) (q (w 0x1efc3c786270c56 0x13ec43280710fde 0x1e3c1ce8b7112ee 0x105c43283b70fde) (w 0x1564162820d1082 0x15443c886d103e 0x16741c58528841b 0x144c13e8afe858b)))) (q (q (q (w 0x1cbc2888cb8882f 0x27c438549df882e 0x29e45f349fb9656 0x27c438587550f6a) (w 0x21cc4fd883104de 0x27ee43c881f10da 0x21cc50dc5951299 0x8344fd4a7990da)) (q (w 0x340a106c2d100aa 0xd1a57fcd230952 0x33860b98cb985ee 0x1b4c26e89770871) (w 0x1d3c32f89010dfa 0x183c03883b70e8a 0x219465c815f09f6 0x161408d8aff19c2))) (q (q (w 0x1e3c2ac839d15ba 0x15d440f886d0fde 0x21e410685c70ba6 0xb4402a89fb00aa) (w 0x7f40cf822a80ab 0x33ca106c2ef04ba 0x5cc48c45c78892 0x171c1068c2b00ce)) (q (w 0x292c39049fb803e 0x8ac39881910332 0x27ec02a4aff9856 0x19427d8afe9973) (w 0x29644254aff83fa 0x94c12e8c5d15fe 0x9c4628806695ff 0xc0c53d856e98a3))))) (q (q (q (w 0x9c462882d707b6 0x33ce2f38bdc99c3 0xc0c18d8cd90512 0x8bc67f811b026a) (w 0x46e174827100ce 0xd401c8d011495 0x11444bf4cd98e42 0x80c08d83db19b2)) (q (w 0x24041748ce1040a 0x1cdc4828aff0e6a 0x15542548cb90bfa 0x15413084fb00aa) (w 0x2f741d880928237 0x15c2049c51107c2 0x70a4bfcc5107b6 0x32342f6897f040a))) (q (q (w 0x2bfc049811b1176 0x32e42fe8737120a 0x339c02a85550952 0xf6c3b2411b9972) (w 0x21bc63188508387 0x251c49389ff0ecb 0x46c2ba85fd0e6e 0x79208dc0550aaa)) (q (w 0x346a4bfc0350072 0x294087828d19e6 0x5b448c428d84ea 0x124c1ef800b15ff) (w 0x7e44bf8451051a 0x12a4457822b03f6 0x31460cf825d00c2 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725355524),(2,13135131245652913725538),(3,945890769034245238156711174235),(4,8120746006),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,873798394140835894),(12,106663500726277),(13,213310087823369),(15,129758010237125),(17,66525151559702),(18,25502392397),(19,115463853326510728799469599),(20,1040455773703495846),(21,106663500726279),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(31,145138219417609),(32,12027736546106405347394),(34,11275534473),(35,13423018121),(36,13423149193),(40,1677910021),(42,76775940180054684244181119),(43,130306960498860),(44,68726725337161),(45,16711999689),(46,2089268948975884314643706140762120),(47,8389599292),(51,13691617436),(56,8389410893),(57,12617809941),(58,76776087821563468092866684),(59,8781663609412321362118),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,106663500726289),(67,1098976176821788824),(72,17114710203),(73,8707921670763829551291),(74,17114685627),(75,1720444883556900943),(79,188022796804115),(84,106663500800151),(85,9408902456311715061933),(89,462804125168079169436267784033268838481924),(91,1243008891927830546),(95,85772108734610),(97,8707782033883526414500),(99,186929593745445),(104,1582161660512826952449269436645382),(109,86871620378770),(110,4685968447312394436646),(111,100066162565266),(114,186929593786405),(116,193137688850243785514731831302),(132,589330793994154389098380648603),(133,8191345281055679815827),(138,120409275457683),(141,345768760504160187681278946158383316541535),(144,106398091230310990635843607),(149,12751970459),(158,210015244001311),(159,136355146186820),(165,70729097265498519908925594),(176,139104060407995),(178,1297054836638056472),(179,1297089471455674396),(187,1008894837821505688),(188,6004321182253668927820097734909960),(190,128451984121095870547787811),(195,9003047036501145976984),(197,495452590436851762),(198,71939794188730202393526444),(203,1315075283132653602),(208,94569275629730),(211,1612349146650714147),(213,1612358492499599401),(215,3456755715068729765043245875887660757487321092),(217,1585320401457225801),(224,62266837902638548264403090),(225,8707921669113622519971),(228,819750800968704162),(229,1035923583082487970),(230,70729761289727380026236996),(231,1035927981531652258),(236,195729781760005),(237,115463336817676664395079716),(238,94569476980901),(240,1333096278779002897),(256,7969898756286897660052),(259,115460902113240587350884446),(261,1053946229137195179),(262,1062978717226475689),(263,1585336894333083728),(264,114859537981652103437107245),(265,134152364466197),(274,1098976176888889492),(279,1058466322647072955),(280,71335294317890093100638404),(284,855787295844221103),(289,38365811927614095019679869106975299755115028807684),(293,1148522370329559206),(295,23575861470594266571079686),(296,8707921652069178908836),(297,138553499295917),(322,12617810068),(326,39216992784186439976702895784889376915),(327,129757943038121),(333,108211478923908317228556343),(338,11437553315291882373142),(354,1612358492500017231),(356,1039908020416364322709259640882),(358,11437553315291949621286),(360,2072795),(361,4058747620857481674793),(362,4685954936513781022790),(365,70729171056983362311127194),(382,139104597401825),(383,2072749),(384,139103053430941),(393,8671019177066423255245),(394,11437247068867953737750),(408,1148518521434792089),(423,12175278980096028401733),(424,15680173856103229587523),(425,71939388288306286689861830),(426,963155738054439716355922067462),(427,113261375971486),(429,119860459299015),(430,126459072594119),(431,70730351792736862132076698),(432,23019331640),(435,113262516822174),(436,462796979918535004008360628671263985942532),(438,1531404198380904518),(439,1603350193397932105),(443,8781713157804248031390),(444,134154110296101),(445,103366643802272),(446,123709890977964),(449,188025011822665),(450,4685936919366223913033),(454,129208120066218),(459,13624737991),(460,126457260597442),(461,126457663250626),(463,8376828300067538385168630506635268),(467,1058450378654703779),(472,1062978719843836079),(473,106665178718262),(474,572023680512303160),(475,68726389317673),(477,188572754493472),(481,8781690634858308944030),(485,12175256455500821782597),(506,106663500767381),(511,130857454641328),(515,4259926953498452359626823824827566690375172102),(518,106397868775006295950950432),(519,210015244394575),(520,30830375736082308503060484),(523,1071985916682657955),(526,123159329726664),(527,8707908147868977348784),(538,10403119255),(539,71939646596776409353871518),(540,1513254010252525640),(541,54500295131644212956895430670263844870),(543,1071986467579470000),(550,1008921229322191048),(553,14631461027),(569,1035941175671111782),(576,13208364209366475661353),(579,2810167),(591,139103322218668),(592,1477237307525636121),(603,188023401308239),(625,2891897),(650,12618410716013783662650),(657,23891640325),(664,517250301749753892078314201717470373396484),(687,28253405206),(690,7343049350197241128486661276581930),(691,200569863221943472370722406404),(708,139104127639708),(709,1053944575775580218),(710,139104597418204),(712,138554371817629),(733,1076489519061254295),(739,1058469622188712132),(754,28723396658),(779,3416137),(784,8560262142083443769413),(790,1076460377775333538),(797,17114579119),(798,1148547113099706558),(799,14351864145614343290884),(800,59380205125652),(801,14499438098204019703812),(802,567654461237064957555437865859968378388484),(803,14647012050793696116740),(804,14794586003383372529668),(805,14794631044877875544068),(806,15089787958356128956422),(807,27985420396),(808,572015983461122086),(809,2924617),(810,4686036003506432319556),(811,127008827916394),(812,213307940339721),(813,3252489),(814,14315015698961427202052),(815,14499483139698522718212),(816,14610163604140780027908),(817,131407411396755),(818,14942204997467551956996),(819,28454961202),(820,14351918195407746891782),(821,1582216129875072045039775274549252),(822,14610172612439680614406),(823,28253634610),(824,3514711),(825,104466222489760),(827,9002857879269482406041),(829,22952861847),(830,3383639),(831,3186971),(833,1117005968963780728),(836,188180185373013794954013704196),(837,3318049),(838,3514715),(839,3219749),(840,188180185631299740482142339076),(841,3252519),(842,6308806676),(843,8191345281054673428652),(844,3383607),(846,22953058326),(847,69827109437534),(848,3547447),(852,3416379),(853,1135026961388634207),(854,22971841336687916407193604),(856,3449175),(857,11476992165),(858,139101241360530),(859,103912238424120),(860,3383643),(861,3187015),(862,210563053871159),(865,3449161),(866,3481929),(867,3514697),(868,3187019),(869,3219787),(874,196819494387719),(876,231453506150425),(877,3449173),(879,6577225778),(880,1612420071593664610),(882,28253601814),(884,3416411),(886,3219821),(887,981891382267494490),(889,873800593164091450),(890,7600842277073078861864),(891,2892119),(894,3514721),(895,1035934577795940454),(897,69825901224006),(898,3449189),(899,837759151493054619),(900,138554169589859),(902,197370860912702),(903,188022797180995),(905,3383659),(906,3416427),(908,3481963),(909,927837191354384408),(910,940939010721994323598328447067),(912,900826588974825544),(913,274854729019061305799199555590),(915,1053948976305422442),(916,66526762172438),(917,17114710079),(918,1144020968852832382),(919,1116999371088609400),(920,986391685037899923),(921,927837192025522216),(924,207266465407038),(925,484580037162635844347011856612615077806084),(928,9039976582034362949807),(929,1071985919098699949),(931,563016481123041336),(932,8670956118423893475523),(936,188022797033497),(937,27985240114),(942,227057674756158),(943,102266125508775),(944,17114652855),(945,17114685662),(946,13135216814044558098540),(947,122608030015637),(948,8781713157805590323373),(950,27985420338),(952,544994385696587826),(954,1148547661311893680),(956,115463853326510728799469615),(958,100617059377302),(960,981884784526180375),(962,1098981674715512980),(964,1071984270166769859),(966,12618716960788445118558),(968,134156190892195),(970,117572721930475793989894150),(972,140202833830075),(973,1612358492768493638),(974,1720444882952609847),(975,195720318378052),(976,1135017065582485575),(977,106397868775005746329387080),(978,881484036994646731914408919103),(980,1603407919570575428),(982,13135225823437870047300),(984,104466222538912),(985,1144042956669296749),(986,1612358492768493606),(988,126458804101314),(990,115459278781731209726378008),(992,1071983720075436230),(994,8670987650768714547362),(996,1071985919098699932),(998,569483248557709473859642834972),(1000,23575750731575332442406918),(1002,136901815582868),(1004,1720571878760570927),(1006,2089281327771039405301756061679620),(1008,981897980142665818),(1010,255037108223340089959562477572),(1012,188186834760201105790816354310),(1014,77077175447705974126108850),(1016,131405465313438),(1018,905320293467472025),(1020,8560194570494699405465),(1087,8523301092793580413097),(1088,17114554575),(1089,66527030607922),(1090,1035896640953155644),(1091,8389492804),(1092,14462598659850004201478),(1093,1582191371073917402547305542893572),(1094,123158724870213),(1095,1720444884026351671),(1096,12752216218),(1097,9408897944465281007823),(1098,3375225),(1099,3137657),(1100,2809977),(1101,3088695),(1102,4464575970687882510377),(1103,12433402761948549922820),(1104,1541626551262151142884897198227460),(1105,1062978719374139562),(1106,100609542119447),(1107,139103053766828),(1108,53880633647159),(1109,855787295844262058),(1110,6308806724),(1111,25502916733),(1112,11437260579666835947545),(1113,3481957),(1114,59380205125682),(1115,195720318304323),(1116,846779546229530778),(1117,999920078253678739),(1118,2785429),(1119,3481959),(1120,255039224581488759049312927748),(1121,3088741),(1122,17114579151),(1123,103366643867802),(1124,195721459155021),(1125,1643068319514160925663707067973636),(1126,70126220951329077374369958),(1127,1630371791967707210),(1128,136904365981874),(1129,2039977),(1130,1071985917487964323),(1131,136905574064281),(1132,195720318345252),(1133,195719647010852),(1134,188022797148227),(1135,1860043277530087462),(1136,2072812),(1137,12282282134),(1138,563003286043983904),(1139,66527366463561),(1140,1044962120432017571),(1141,210562785402905),(1142,1612476690000003151),(1143,2089263993286127850960416537706500),(1144,1148544912062988454),(1145,544996034964029478),(1146,8120631316),(1147,3088681),(1148,195719982514212),(1149,13208364209366475857993),(1150,8560262138234951237701),(1151,544996034964373577),(1152,3383679),(1153,4686017981958144327735),(1154,3416405),(1155,2924885),(1156,23958421524),(1157,3514709),(1158,25703686200),(1159,16980213949),(1160,27918278712),(1161,8120729656),(1162,127554691580040),(1163,210564866211900),(1164,12617851040),(1165,12752183446),(1166,1720444883154198590),(1167,68727597793336),(1168,17114292378),(1169,2785285),(1170,27985420348),(1171,3416445),(1172,25301065788),(1173,68727597400120),(1174,17114652862),(1175,8560262138234951712904),(1176,3481897),(1177,104466155495574),(1178,12752068768),(1179,16980099232),(1180,27717001295),(1181,25703719020),(1182,104466222637210),(1183,210015244378174),(1184,3449209),(1185,3514649),(1186,544994382743797815),(1187,3416421),(1188,1607825203843858440),(1189,572023680512278584),(1190,572025879535640670),(1191,2040024),(1192,10000212024),(1193,70126184012813181226860680),(1194,127005875314838),(1195,69827109437502),(1196,140203236507855),(1197,210015244525630),(1198,8781695141208057634985),(1199,12550856854),(1200,1116992771199557683),(1201,196819494158374),(1202,196819494182950),(1203,196819964190790),(1204,17114259606),(1205,16980484252),(1206,23891599365),(1207,441392900220420116),(1208,122604070314046),(1209,129757339050160),(1210,13135135722857952739382),(1211,1720444883556876367),(1212,16980541660),(1213,2892117),(1214,23892639749),(1215,7158129427053462962322),(1216,139654620758084),(1217,190222021910554),(1218,1616836251590639624),(1219,210019539738721),(1220,100617259835415),(1221,1612349146651181129),(1222,1612349146919657545),(1223,2040040),(1224,8486358058452586397846),(1225,100617260548135),(1226,6577225764),(1227,3088452),(1228,128651249950725),(1229,1720444883153936439),(1230,193520556793888),(1231,3473529),(1232,2695289),(1233,3448953),(1234,69827109306430),(1235,69827109331006),(1236,3407993),(1237,15905824889),(1238,991237),(1239,8120729620),(1240,2924665),(1241,12752224425),(1242,227065191194718),(1243,1135020367473262716),(1244,1013431976446263449),(1245,16980000916),(1246,1013431975439237273),(1247,17114579127),(1248,27716763698),(1249,68726725296178),(1250,127557242020016),(1251,16980541659),(1252,139104597278877),(1253,9408974497960485568636),(1254,1067476271016558792),(1255,1067481769648562348),(1256,1540300898462031945),(1257,1098978925600858260),(1258,6863008542919232012345),(1259,7017978670444999372165796690182148),(1260,7248560201),(1261,3121273),(1262,8389599340),(1263,5030626912499608419520319648317560),(1264,8389484612),(1265,140203504943311),(1266,8389484617),(1267,1720563082667474975),(1268,991252),(1269,3121172),(1270,25703464982),(1271,25502392427),(1272,27985420395),(1273,25301065835),(1274,8389599339),(1275,188023401332809),(1276,572025879535271996),(1277,71335294376440187730747561),(1278,195720318304329),(1279,25503309949),(1280,94569275646117),(1281,17114685615),(1282,23019143218),(1283,140200014921894),(1284,27985199154),(1285,207264518987831),(1286,66527634587698),(1287,66527634612279),(1288,1139542113002422460),(1289,628944270603823731554139832446),(1290,17114710199),(1291,6912983113),(1292,188021186420761),(1293,572025879334281310),(1294,7248601161),(1295,9298167941526634250437),(1296,12752183462),(1297,208915598762044),(1298,130855843790957),(1299,441404444488687641),(1300,195720318345284),(1301,23891632205),(1302,210022761488511),(1303,13208332681418425950249),(1304,210015244181535),(1305,180324806451208),(1306,8781708649255543267484),(1307,134153036554404),(1308,210015244632161),(1309,53882378567730),(1310,59380204978212),(1311,1139544861244612796),(1312,8781690634857772146851),(1313,66527702040612),(1314,68727597785124),(1315,8389492756),(1316,1220729),(1317,66527030747172),(1318,113261375897751),(1319,589330793994077820207731531930),(1320,8080624266071344644251),(1321,22953058455),(1322,12752216239),(1323,193520556793936),(1324,2785353),(1325,1585326998728319008),(1326,188026622558278),(1327,208930027315229),(1328,1144028117624897718),(1329,22817513501),(1330,193529079644177),(1331,495452590437023814),(1332,495452590437023817),(1333,991309),(1334,1612349146650951747),(1335,3088457),(1336,991305),(1337,12655038424156780027926),(1338,196819964190793),(1339,991300),(1340,74962034928231246575108190),(1341,210022760964158),(1342,1616862092597116990),(1343,1720444884026376223),(1344,207266465562718),(1345,2941271),(1346,17114652894),(1347,180325276262470),(1348,22817611796),(1349,140203505017054),(1350,1585320401457094685),(1351,188574767890526),(1352,6653323625134687735701439630221320),(1353,8389492809),(1354,16712106215),(1355,5111736740245517655579473298292834),(1356,15705358435),(1357,9408956492909703970936),(1358,139104597278907),(1359,59380205166642),(1360,16712106153),(1361,74054897792164145543757970),(1362,1148545462288375977),(1363,17114292399),(1364,6577266738),(1365,1040435979809480854),(1366,100617260621977),(1367,1891580569482674205),(1368,544992186069491734),(1369,2072796),(1370,1040435979809603753),(1371,196819964190758),(1372,1071984269764141232),(1373,104466222637226),(1374,89464310964519309100261384),(1375,572023680512303195),(1376,1720444883825385566),(1377,16711639204),(1378,855787295844130979),(1379,7416352313939464470676),(1380,136902687924377),(1381,139104060137651),(1382,188025011920966),(1383,1720444883153936415),(1384,1720444883153903647),(1385,846771299221258388),(1386,17114316895),(1387,104466155454634),(1388,71637488735172820901052570),(1389,16980476092),(1390,15906726044),(1391,1004406083547447455),(1392,140203504943294),(1393,7969898756287098986644),(1394,129757943029936),(1395,139104597401788),(1396,9150598492536652300488),(1397,210015244476478),(1398,572023679236948024),(1399,71032583247640517277892755),(1400,7969898756287098986646),(1401,127006143865001),(1402,1053937981793312933),(1403,139104932954332),(1404,89464975092337560468619289),(1405,1053942376752324662),(1406,819747501359702073),(1407,123707675975839),(1408,8781713157803979694253),(1409,11437260581316170539046),(1410,139653010899039),(1411,51683153625108),(1412,60480388128841),(1413,8121016370),(1414,2785357),(1415,4685914399166714798130),(1416,8376949635118416150647143802208262),(1417,1603340298128564265),(1418,562164749229097570219685734293766425067524),(1419,139104597401819),(1420,193520556818449),(1421,15121510078609214046209153087049875460),(1422,27985272882),(1423,21103076649220553042591711637287256068),(1424,8560329705973391835302),(1425,11437553315291949621270),(1426,572015983461122121),(1427,207264452165712),(1428,53332421509193),(1429,13208440772759499759657),(1430,193528073035870),(1431,9039976580387847266495),(1432,130857723101357),(1433,4685968444563615367218),(1434,1720444882952609823),(1435,3448900),(1436,17114603679),(1437,129208187412678),(1438,1720444883825049647),(1439,1013428673683030152),(1440,12101424440460393652249),(1441,38387453497865136886964274),(1442,1044962118485696648),(1443,1004407183126167711),(1444,1071986469458256035),(1445,195720318099492),(1446,3137609),(1447,136905574113481),(1448,1720568580225638479),(1449,136355146301539),(1450,69827109330966),(1451,1896208963679797273),(1452,188025011970070),(1453,195719982555172),(1454,1013430876934611104),(1455,180333262274633),(1456,16711876809),(1457,24092885042),(1458,193520556564511),(1459,188022796754963),(1460,9150639029325103300719),(1461,4259921471595435716387762557654132832283443204),(1462,56826228893425309376782393),(1463,873798943896707223),(1464,115759333264102050484060164),(1465,208915598368813),(1466,4259959620605676836568078430114822400486981636),(1467,1603350193733214249),(1468,118479416146543790858043398),(1469,12101964941685715771400),(1470,36573806351877332951031849),(1471,104465886994595),(1472,990912328639266975),(1473,1558297154224087069),(1474,93696436758871651297673241),(1475,8634112156673470488634),(1476,1071985917890756764),(1477,123709085286556),(1478,208915598368797),(1479,66527030706212),(1480,229255355883570),(1481,2801671),(1482,180333329285137),(1483,1058473471284887718),(1484,1720444883556851791),(1485,855784546461147305),(1486,8781708648708203479201),(1487,134705141178527),(1488,8265069193209423577184),(1489,855786745484386458),(1490,8154307660125851435165),(1491,20871659570),(1492,1013430876934578336),(1493,70126184012814281074090120),(1494,3121220),(1495,1544791303614152742),(1496,463924642386853910),(1497,540419908344620263700805299741670827409412),(1498,66524211814425),(1499,1540287702308937753),(1500,193524851810398),(1501,170849024859902946555495235588),(1502,17114579131),(1503,188022797033503),(1504,15975132599651529965590),(1505,12684599417),(1506,1540284404982013977),(1507,14647025561592578228228),(1508,13208364209366475989071),(1509,8781695141206178521257),(1510,2785347),(1511,3416132),(1512,2547780),(1513,101561870344128554710106120),(1514,229254751510547),(1515,1076486766054400162),(1516,8486326530506013032598),(1517,113261980041366),(1518,1062978719844098255),(1519,188022998654998),(1520,14094825751614325399628),(1521,1071986469257355471),(1522,188025011920918),(1523,1720444883825385534),(1524,950360137830432914),(1525,549711876443407409131537268882),(1526,104465350058144),(1527,571737521653310141916711031168371102105604),(1528,1720444882751307807),(1529,140203706294491),(1530,1540287703919845449),(1531,1071983720075288745),(1532,544989434941472823),(1533,16711876777),(1534,16711950537),(1535,140200014823574),(1536,22951878678),(1537,1062963874759049385),(1538,886454532439454422123831173156),(1539,8523409182484178960520),(1540,193522570109008),(1541,121506236637330),(1542,1148547113099509926),(1543,9002857882568285814946),(1544,572023679639576631),(1545,106397868774996950102114336),(1546,8120975410),(1547,210015244632155),(1548,27716804658),(1549,1098994319501852824),(1550,767592343199653063989620260905),(1551,927841590474686518),(1552,17114652847),(1553,17114579103),(1554,8560329705973458952358),(1555,479133691420857509088199139048465979457540),(1556,12752224429),(1557,13691756731),(1558,229254751543351),(1559,107212853936277),(1560,128108205842615),(1561,130857723297961),(1562,846779546565230749),(1563,1071984268623085677),(1564,7969813182946242404488),(1565,12282150975),(1566,12752183319),(1567,1720475671493066775),(1568,57430913249739798144680103),(1569,228704727261209),(1570,3615841092413986062361),(1571,197368914337847),(1572,195721459228708),(1573,66527030632503),(1574,123709957939353),(1575,4237604392843860842720276924237252856045944836),(1576,517268414712625515554247834722071020019807),(1577,139104597401820),(1578,8302034753246813462683),(1579,1585320401456848921),(1580,1098976176620372119),(1581,16980476124),(1582,1058467972988494019),(1583,1071986469190246601),(1584,188025011429401),(1586,9039918028094327464090),(1587,860289794953273506),(1588,71939794188730202729169068),(1589,77077728922092376386011292),(1590,927843789497942074),(1591,71335294344902343740719266),(1592,574474001000288147571924598946),(1593,9335124487216131555484),(1594,8486511180289757937703),(1595,77076621914775524683792534),(1596,8781695141206715383966),(1597,14094456525172545388606),(1598,9408884439712907468966),(1599,127007486189734),(1600,32946032764349313848573956),(1601,7748194937405214223364851924860934),(1602,463924643997753394),(1603,1062978719843868847),(1604,77077839557530719450816701),(1605,71939757254709658328064167),(1606,71032583247640519694049452),(1607,1671357),(1608,1040432131183288470),(1609,1098990471211221145),(1610,1148522371134767255),(1611,17114710175),(1612,6936750483220548788377),(1613,1148549312122437783),(1614,92370051023005),(1615,73751042794076428299313298),(1616,127008827957394),(1617,1008910231185637528),(1618,140203772928158),(1619,127006345191593),(1620,584378731273516566066379456674),(1621,140203236507838),(1622,131407142961303),(1623,13825990839),(1624,1144027566728003710),(1625,70126220951324678992240806),(1626,1040455771018903721),(1627,285881051103767200344321759656910419965829625048776708),(1629,788222854663798920),(1630,17114316975),(1631,14351828114618972332050),(1632,103365704229012),(1633,15235055764),(1634,227055728287763),(1635,127004935766152),(1636,100617126535328),(1637,1013428677173092512),(1638,13208350698567593484329),(1639,12215083159),(1640,8781708649257690947754),(1641,8781708649257690824860),(1642,18112313658703887385969942125837598724),(1643,20771398409923192490702219710784651268),(1645,1098993770081616020),(1646,27985420365),(1647,4683676506293555576133214714017653887080644612),(1649,71334925378498971968291012),(1650,1117015861414002783),(1651,1035951068121186399),(1652,1144052858850607199),(1653,134154110296228),(1654,9298212981914779746415),(1655,1612349146919657510),(1656,12618608884295005880374),(1658,134154110255252),(1659,16980041876),(1660,134152700854420),(1661,34713161823262364756279577654550581541261222658052),(1662,9297996782744386895935),(1663,129206308004023),(1666,120410684907682),(1667,12618608857901358104631),(1668,1098978925533757592),(1669,129757875929263),(1670,138555109113924),(1671,1098999817059991709),(1672,1008908579635978298),(1675,129756332286127),(1676,486442640389660727),(1679,140203571937455),(1680,873802793596764306),(1681,1144050659827318879),(1682,927845989125308574),(1685,927842140230459543),(1686,16711950489),(1687,1040435979809603759),(1688,10000212036),(1689,8302025745497400500383),(1690,4259929638372363518329334689455885696635027460),(1691,1585320400517570589),(1692,8121065509),(1693,1747441190875791432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457215,get4 s2457215 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457215 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a631ca7110a1 0x14440fc8bdd15fe 0x9744578c510456 0x155408d8c63033e) (w 0xd1a08dc9db00aa 0x198c2ee4c5182ea 0x2fa331c16d09d2 0x3144128828515de)) (q (w 0x1840328c8f15fe 0x8aa128c19f04ba 0x22bc4bf819903f6 0x7e40614199833e) (w 0x1144246810f15de 0x974032819f0332 0x249c1298c5d00aa 0x46c67485fd0e6e))) (q (q (w 0x1b843e440c38952 0x43e28883e106c6 0x31441428663017d 0x16ac1bb411b9232) (w 0x28a410b8c4e8333 0x33743ec84bf171e 0x21400c837109f6 0x251c37f802b0e42)) (q (w 0x22fc39b8927120a 0x7e639a89010e7a 0x319423a80bd0515 0xddc0b4810909e2) (w 0x317400f85c70aaa 0x144c5ee82730336 0x13cc0b884748213 0x4242e5816989da)))) (q (q (q (w 0x19c2aa81f90213 0xdf462e801f0b8e 0x114408541718952 0xdf403381710217) (w 0x5c600f84a90b8e 0x7e600a85111951 0x236a039c19100e5 0x13ec1b880c7818e)) (q (w 0x24144a388611092 0x249c30982e1095e 0x155406181710e6e 0x66400640c380aa) (w 0x17f20b8c51317ba 0x1542aa8c630186 0x4262aa81088187 0x318a0b4c37d02d1))) (q (q (w 0x17f439b89270c1e 0x30c2ba80550aaa 0x27f410b8cb68187 0x21ac42687d91496) (w 0x24143f587bb0f16 0x240439e88bf124e 0x1cdc4a388c90e6a 0x15542fe8c6313e6)) (q (w 0x30e0618a9900aa 0x262a0ccc9b10ec9 0x22bc08d41fb8b26 0x424085872e8237) (w 0x18a2084c5c700ce 0x2e34298865d06aa 0x832085c4b3096a 0x27ec691420d8b0e))))) (q (q (q (q (w 0x162115c0550186 0x213c436822b0aea 0x30c43c80550aaa 0x161c0b48adc8457) (w 0x46c12841698ba2 0x2eb40cf825d00c2 0x155442783710952 0x30c43c8d2300aa)) (q (w 0x7c1be81088237 0x2d345d6810a8213 0x13ec03880590afe 0x7e4084410b86e2) (w 0x42c43284a90236 0x213c43c822b1082 0x1efc3f7886d0aaa 0x5a406180550f1e))) (q (q (w 0x1e3c254810b10ca 0x213c43687ef0f7e 0x210443c80550aaa 0x2c22084c0c30456) (w 0x165443c810b8aee 0x213c084886d10e6 0x30e02a85550186 0x8bc2e384071091)) (q (w 0x1f644bb862b0606 0x22fc48086fd000a 0x1cf439a873f128e 0x1f6c3d784fb0e6e) (w 0x15406185550bfa 0xba42f382868213 0xc0c117806319a6 0x2404313862b0b26)))) (q (q (q (w 0x292c2fe81910e6a 0x42427d820d04e2 0x212a084c0c300aa 0x1542aa810914e2) (w 0x240437e8cde8213 0x1cfc4a08071124e 0x17f442487370e6a 0x46e3ed87af0ef6)) (q (w 0xcfa0b4c4490625 0xc0c106c261191e 0x8ae0b488970c56 0x30c02a85550236) (w 0x8ac02a411b89f6 0x337c67d422b8186 0x251c27d89fd0afe 0x9463158cdd124e))) (q (q (w 0x942189cb730a61 0x1bf44b686d514ca 0x25044a388bf1202 0x1cdc39e87350e7e) (w 0x46c1c2822b0bfa 0x46e08480c309f6 0x184a115c1690419 0xc341158861184e)) (q (w 0x189c3158303046e 0x249c48086fd16e6 0x17f439b87350e7e 0x1edc3c3884b107a) (w 0x1542aa811b0fce 0x160208dc1090186 0x8ac37688670366 0x1bf4315830316f2)))))) (q (q (q (q (q (w 0x85c39a873f1202 0x13ec1c28a4b0bfa 0x21bc42881991086 0x42408d87c30fe6) (w 0x156c06180550aaa 0xc0c08a89de8213 0x456313862b0b26 0x46e3ab86b113ed)) (q (w 0x251c28d8575022a 0x155442784fb06e2 0x66637189f6822b 0x4562aa884f022a) (w 0x1efc3c785310c55 0x23245b9811b0fde 0x213c1c28947124e 0x66427d88410aaa))) (q (q (w 0x21e42aa884f022a 0x30c02a810910da 0x2241c383a28213 0x286c4264115811e) (w 0xc0c157882e8237 0x18ac38788c10346 0x25b408a879b12c6 0x1b1445f89010cfa)) (q (w 0x1cdc39e8735128e 0xe1c55885fd0182 0x46e54c811b070a 0x1d408d89f510d5) (w 0x1542aa80c30212 0x15453c887880ab 0x138202ac0c30212 0x212203ac08f0116)))) (q (q (q (w 0xb4402a40c3895e 0x4266728a1680ab 0x2fa08dc19f03c9 0x16ac58041998022) (w 0x3c5d0422b95ba 0x122c528848e84a3 0x9642d58b9c861b 0x125c62a848c86ab)) (q (w 0xb6612082d886ef 0x187c2e8837712d5 0x5745a34377892e 0x12ce13e82dc880f) (w 0x5c2270c7b313b9 0xb740aa810d15ba 0x1cb4102827d074e 0xdda0aac8bb18ba))) (q (q (w 0x23d21bbca3f0bd2 0x1e5c3fb86ad024a 0x23243098531857a 0x208c5bb892709f6) (w 0x21c42fe8737128e 0x44c049872c8b03 0x33fc46383a7080a 0x21ea049c2e9062e)) (q (w 0x24aa1d3c0550b02 0x214c02c857f0a62 0x251c46483a70aaa 0x17f439b887109f6) (w 0x292a1d3c05510f6 0x208c2aa885301ca 0x24c41a83a7056a 0x241449389ef10ee))))) (q (q (q (q (w 0x13ec43d85fd0e6e 0x154174887d10e2 0x24c0aa84e08127 0xba402a887d10f6) (w 0x3962c281c28127 0x1db20aaccc50c7d 0x2e3c1b5815504d6 0x183c39a87c71a72)) (q (w 0x1e5c3fb82e30cba 0x21c427d89471192 0x17f439b8927171a 0x1cdc493861310f6) (w 0x21f40e1c87b0bfa 0x24e02a8093108a 0x24a1d3c1550cb9 0x5bc4b5409385a2))) (q (q (w 0x2952270c61f068e 0x131c65885318632 0x160602a80930986 0x6b4151813b0241) (w 0x24f441a8303056a 0x48617484a9118e 0x2b7408781710e59 0x484244810d0226)) (q (w 0x241413882e915be 0x1a6439e88bf0e6e 0x1cfc37e87350cfa 0x27bc26d88770bfa) (w 0x251c49386fd000a 0x21ec2fe87370e7e 0x12a402a887109f6 0x21f42c088690126)))) (q (q (q (w 0x2112002c0551046 0x15443e80050386 0x21ec4738870800b 0x155442980930952) (w 0x161688055000a 0x2c5a02ac1b51975 0xf5c1cd40938bf2 0x6140e7410f87a6)) (q (w 0x7f43984121847e 0x6d4451872c836b 0x169c5f941b583fa 0x343a1ebc0050387) (w 0x12262f785130342 0x12222c0c3db18d5 0x121444844898bce 0x129a242c31d0c72))) (q (q (w 0x5c22e3c2530b02 0x120c31c8c67064e 0x2464244856d0ad6 0x12142e381370266) (w 0x1404985a704a6 0x133c246409387ae 0x4de228828d0016 0x144466180b912fd)) (q (w 0xf8409b897e851b 0x15b42b580ab043e 0x67c12e828d17ba 0x12055c5a71692) (w 0x2e8209bcc670c6a 0x18cc19284a909b2 0x1d22146cc970c6a 0x1cfc37e828d089e))))))) (q (q (q (q (q (q (w 0x10cc22083ab0bfa 0x141eb85a71712 0x7c04985590462 0x179c2f78286851b) (w 0xeac09b856c8757 0x25403085a70342 0x15641188c8f051a 0x4de002801f0126)) (q (w 0x8c619384cf0c71 0x2462146c58100cd 0xa3417a80ab02ee 0x2ae2d38231012a) (w 0x18c2268d051125 0x155413085dd0156 0x24c1188171026e 0x24e1eb80050b4e))) (q (q (w 0x2ae23989f70e41 0x307a09bc31d045d 0x1bd4636847316fa 0x2db418183250016) (w 0x8c450a86351102 0xc94125417185ee 0x7742b983df001a 0x5c450081a10306)) (q (w 0x4de09b85a70462 0x12a4005800f0155 0xa140cd86331102 0x246419f812f064a) (w 0x8c417b81370aaa 0x16142fe87350cfa 0x24c2e98add0b0e 0x13ca049c0050b4e)))) (q (q (q (w 0xcbc31a40ab82e6 0x27dc41b41378b6a 0xdc46864171907a 0x27020bbc9ef10a2) (w 0x4fa0c1c52d0532 0x31da09fc84d06e2 0x1f6a0eec329192a 0x1202117c7e7022a)) (q (w 0x9dc0ee42318b26 0x15fc13583a683bb 0x183c1b58b8d0eda 0x21d422a883f1192) (w 0x251c3f587bb0f16 0x2932125c927120a 0x285444084cf0b6a 0x20cc146c9bf12d2))) (q (q (w 0x27d442189c104ca 0x1cd40498a990496 0x92e00285fd0e6e 0x92a14cc3251979) (w 0x8c4417432f85a2 0x1362118c9bf0c72 0x8c425484db1196 0x1554476881d16ee)) (q (w 0x4fc464845706e2 0x1e2c43a886308aa 0x251c54c886b0fd6 0x1cf445f8737120a) (w 0x1cfc37e87350cfa 0x15540bb413f8bfa 0x1d4c13380b282ef 0x285441982b5019e))))) (q (q (q (q (w 0x2c4c66685b511da 0x21bc41089b708c2 0x29944f787930f86 0x18dc25484cd099e) (w 0x24c54c813f02ee 0x1cdc4938905128e 0x1cd433e873d117e 0xc742fe873f0dfa)) (q (w 0x18d2049c005065e 0xbb42f587ed1422 0xcbc18e8093138e 0x282c4194093800a) (w 0x112464440b39086 0x125c48786330c6e 0x92a09fc4c506ee 0x24c262813f177a))) (q (q (w 0x22043414093800a 0x18dc65e8a9a827f 0x8c656e8bdc82ef 0x24c1938325027d) (w 0x24c0028177000a 0x18c202830c8127 0x5de12d833c827f 0xa12125c3251395)) (q (w 0x35c48d432f8336 0x307c1328c1886ef 0x1d0a1d3cc6d08e6 0x87445143ab87be) (w 0xf5e4588808843b 0x1a0a1f2c42907c9 0xa82241c325064e 0x28ba242c0cb0566)))) (q (q (q (w 0x323a244c26516c6 0xdc468c44978892 0x1606425882d0aee 0x3c390810b0e4d) (w 0x92c239800d0016 0x1604437410b864e 0x160654c883d10d6 0x220431b85510215)) (q (w 0x24c31985b50b26 0x12541e9830c8217 0x214a186c08100c6 0x33aa2e3c84d0b2a) (w 0xdc44ca81910bee 0x298454c85510b8e 0xdc43d645cb8126 0x22fc4a387590c52))) (q (q (w 0x187e54c898b0e16 0x214c31489f10ea9 0x15442e5861f109a 0x172e18680930606) (w 0x251c2fb837911b5 0x2144676898d0e16 0x15442e5887d10ea 0xc340498a611532)) (q (w 0x17dc67a43798216 0x22d43208263015e 0x212c437857706e2 0x2a642a8837910d6) (w 0x20ba186c30d0126 0x16541c3881d0912 0x262a1bcc5c7170e 0x311c59545cb8e1a)))))) (q (q (q (q (q (w 0x20544268837104e 0x284c1bc85cb0c3f 0x32bc2c085cb9532 0x154c085830d0606) (w 0x1e92186c0930aa2 0x262c385894706e2 0x284c1bc861f19fa 0x28221bcca990b96)) (q (w 0x1b8c15485cb84c6 0x30f45d884630346 0x198e1c38a990c3f 0x17dc0d18d2d1a11) (w 0x1c2c62487b50322 0x1b864e08b910e02 0x316450082f51851 0xaac15485f71a5a))) (q (q (w 0x213442986e104c6 0x187a331ca990cc6 0xde43318851070e 0x274c11243799532) (w 0x98c05782a90bee 0xdc42bb88b50c82 0x21ac425886f0b02 0x15441868a9906f2)) (q (w 0xc3608580930aa6 0xde622a89070f59 0x218c2c0c4af142d 0xde61b883790caa) (w 0x214c2e380c31299 0x1721bcc379109a 0x17601e83090566 0x42c186855106f1)))) (q (q (q (w 0x33a4534461f8126 0x187c43e885119da 0x42c0498a990aa2 0x2794437410b861a) (w 0x1544085886b1096 0x14441fa410b8126 0x9bc66d85f317b2 0x702186c5f70f22)) (q (w 0x10c20e0c26f195e 0xf7c2d48bdd0ba2 0x113c55683990382 0xc3423885ed08a2) (w 0x154c2a8860904de 0xe1c24443998bee 0x1604244c8191056 0x1e722e8c55309f6))) (q (q (w 0x2124061882716e2 0x15442e8877b0fb6 0x20dc2c0883a8187 0x42c1cc80c28ba3) (w 0x30e04985510ba2 0x2fa430fc17f0071 0x34b4228844f0c83 0x19562fb830d19d6)) (q (w 0xa1c057819112dd 0x31a331c3710512 0x98c4e087010dae 0x13ec063c3710cc6) (w 0x30e40ac83408dc3 0x3e60ba846b01f2 0xa9202ec37100b9 0x32c13281ad174e))))) (q (q (q (q (w 0x1b844008815104e 0x17dc647865501f2 0x154c152c4fb0092 0x1956049855102d2) (w 0x1b862fb8c8f018d 0x15440b48655106e 0x61a32ac4fb0126 0x11ac228844f0c82)) (q (w 0x19062fb894f061a 0x30e08586550185 0x42c2a88399152d 0x195606184fb0126) (w 0x154c32a81690549 0x24c2a888430216 0x22a441a40c38186 0xdc427d88450732))) (q (q (w 0x1d8c061855110a6 0x1b82152c0930216 0x214c152816909f6 0x42c3b180c30aa2) (w 0x240410340c38126 0x339c22a86d70732 0x212c3b1887106e2 0x30c08580930aa2)) (q (w 0xacc5e88c1c854b 0x34b441e8265100e 0xa94320882d0612 0x21c42a9881b107a) (w 0x212c1b8810b0ec6 0x30e04980c30aa2 0x42e0c880af19f1 0x892152c37110a5)))) (q (q (q (w 0x2614294439987ea 0x195612281ce8c83 0xbfc453858d15ed 0x2d64431458d8bea) (w 0x24c2c680c28ddb 0x1bfe2fa8b168deb 0x12221d2c6c50749 0x122641d884909f6)) (q (w 0x1c3620283fd0bc1 0x160641a8581104d 0xa22396c4fb1551 0x2fa397c263117a) (w 0x263a052c0a50252 0xfdc5f540bf8dea 0x3c55183e500c6 0x18dc19385e90016))) (q (q (w 0x13ac1a243e59102 0x73c12382450bbe 0x9840f581ed02fe 0x1cc6235860a8deb) (w 0x2f62310c37f0c41 0x341c416474381da 0x1d4e2578ac08e93 0x1d9644084830c6d)) (q (w 0xf2a02bc22900ad 0xfa41a7422987d2 0xf2e2898a34869f 0x29021f4c26f1869) (w 0x96c08d47a58a1e 0x8ae030822a8237 0x33323f3c01518e1 0x9c456c47ed8a06)))))))) (q (q (q (q (q (q (q (w 0x19de03086769127 0x52a451c5f70449 0xc6411c414b84e2 0x93e046824e8473) (w 0x336a381c38b0e05 0x148c39d48a78bee 0x1cee4918bee8a47 0x2dd200ec01d0c89)) (q (w 0x3340d746459632 0xd6a0d7c29f019e 0x9042b98c8707f2 0x5741b385430786) (w 0x131428584c90c6a 0x25e2120c5b70c66 0xd6e2fc82ff093e 0x19da178c2f107d1))) (q (q (w 0x141c5d943e985ee 0x19de38c866687f3 0x1c82454c3891475 0x1c86005800f001a) (w 0x31b2460c46d16c1 0x232e26684cf0532 0x24f62ef89cd0bb1 0xc9431a85bf1531)) (q (w 0x1bfe37f8a98929b 0x1334267894d08e5 0x29341ab88e2929b 0x2da4b7c13712db) (w 0x22bc39749798cea 0x25fe48289271412 0x1c844c2c2651909 0x25bc14c8551183e)))) (q (q (q (w 0x133c26684a91196 0x1c2c51748cb817e 0x232e465860692df 0x8c618685ed0461) (w 0x1e3426d80e30f79 0x240437e845708c2 0x1d143a786db0d62 0x2012186c6130e96)) (q (w 0xc36186882b144e 0x1e3630980af13d5 0xc34460804901e6 0xc3613080bf0952) (w 0x2a5c51388c11019 0xc343dec87d1066 0xd1417080bf0952 0x56c0a8891b0682))) (q (q (w 0x232c2c680bf02ba 0x8bc39d885282a3 0x1b1c3a28033070e 0x270451d866f1216) (w 0x12242c082650bca 0x12a44c785530aa2 0x12a43de88cb017e 0xc362c680bf1196)) (q (w 0x2144244cced14d1 0xfa4118837910fa 0x1824550855108e2 0x544269830d0c0e) (w 0x232c2c680bf0952 0xc362a8860682a3 0x232c0a888450ba2 0xa6423941518bee))))) (q (q (q (q (w 0x81a1bcc4cd099e 0x160641e882d0d7a 0x2214269823110d5 0xdc41f48aad05c2) (w 0x15444258471018e 0x21bc55086070c12 0x21c42c0826f0b1a 0x12a42fb815106f2)) (q (w 0x8c627d8151817e 0x1d545ac8c3f040d 0x2534438876d0dc6 0x1bfc118886110de) (w 0x2fc25481510bc6 0x7a411d81ce82a3 0x120c65e423183da 0x5443b288811536))) (q (q (w 0xde61328b0e8477 0x24144938b0d0625 0x302403884388627 0x19a436883130df2) (w 0x189c567862b0b3e 0x1fbc3c7810916e2 0x1c638188650f7e 0x1d5c084c6db08ad)) (q (w 0x1c416888788627 0x21ec4208d2310da 0x21b427d81510476 0x11ac61c407182a2) (w 0x20d427d898482a3 0x2b742ee423b90a6 0x11242c9897505a3 0x1b84534894700c6)))) (q (q (q (w 0x9644fb83710dc6 0xde44198c1f104e 0x323c1a3443989f6 0x12a421c823a8907) (w 0x2ff42c684c5098e 0xffa11dc0bf0986 0xd541a38c8f02d2 0x34920b4c2590b56)) (q (w 0x32bc15484e517da 0x8ec1aac60904de 0x8ee05f84c70986 0x21c40b48a990b01) (w 0x1314254823b08e6 0x2fc26384c306aa 0xd5606788ee8477 0x1d7221cc4fb06f1))) (q (q (w 0x300402044e58606 0x58e0b184da8b03 0xaa22e8c38914d9 0x2e8c10446bd84ee) (w 0x16ac1018cd08dff 0xb740728c2a8e77 0x33442d4800d0222 0x9c428982050e76)) (q (w 0x1cee134864681cb 0x11541348267178d 0x18aa3aec6db0cde 0x372189c4af0626) (w 0x13ec33140dd8606 0x1ef62a8898e8ecb 0xb5c2c384e50369 0x115c35981a10dae)))))) (q (q (q (q (q (w 0x2bc56180e51542 0x17dc13882e90512 0x139657a86b2836b 0x23043b2831310a5) (w 0xb7416b80a50606 0x14c456181b509ca 0x9c41748289015e 0x6d62fb85fb00e2)) (q (w 0x68442480650dc1 0x17dc0728aa10f7a 0x1b862fd80711586 0x29458488c11091) (w 0x218c16e85950aee 0x219c27d86e109ca 0x2b0c2c681b510d2 0x9c417482890a62))) (q (q (w 0x6d62fb85fb00e2 0xc0c37c8bb90681 0x339c22b8313120a 0x2bc0da886110e2) (w 0x1c413882e90512 0xb5a0dac5f70bf6 0x6d418e88d30d66 0x1c41388ac305d2)) (q (w 0x328c19f41b58bf6 0xd644974531868a 0x91416b4359877e 0xb6416e4245847e) (w 0x1b865ad886e85b3 0x95e12b81bb03d5 0x1e2c3dd87eb0cd5 0x96418f85308cd7)))) (q (q (q (w 0x1d965de80be8a63 0x542097c12f068d 0x1a5c03d415182ea 0x7fe45d81ff03ee) (w 0x2fea34bc9170c55 0x5d405246f58dea 0x221617488910682 0x1cc407c85530091)) (q (w 0x1acc2a986f481f3 0x3e402380a505ba 0xba41448885062e 0x3e60da82711586) (w 0x13ec0b48b8714d1 0x20f4422883718da 0x12a426184c70476 0x2fe0da80f9017e))) (q (q (w 0xb7207cc5030ac5 0x2ff405f4169814a 0x164c4fc40bf836a 0x1bd62a987308477) (w 0x2fa2e3c5c71095 0x13143b247318bee 0x14fa398c731036a 0x1f9a29ec53d085a)) (q (w 0xec29f47658722 0x10943d247e78072 0x161c2b648858852 0x15144c748bb83fa) (w 0xb7a477c7311197 0x44444842df8dfe 0x82610d82088dff 0x892485c5ad18f1))))) (q (q (q (q (w 0x6fc6594917993e 0x25d62678c22929b 0x2642485c5451215 0x15d468b498b8646) (w 0x1334267800e9363 0x21cc2bb88789397 0x274e0b5833c939b 0x7b24efc3270785)) (q (w 0x22a20f6c25d033e 0x2594428425d8a0a 0xfb61f684d89153 0x202a4b2c54f1795) (w 0x2cc2fe49eb944e 0x4ec07187d08167 0x1c7e323871e93f3 0x11824fdc2650ed9))) (q (q (w 0x19f4283845f06aa 0xd5639b87351412 0x136426d840b13f1 0x115c22f84611726) (w 0x241433e86fd155e 0x1cdc39a873f1282 0x34601780d093f3 0x2846005800d0d69)) (q (w 0x284e26784cd1396 0x23c439083710399 0xd5c6068a13136e 0x344e5800b0076) (w 0xa6454d84cd099e 0x1bf459683bc839b 0x29dc39f872106ca 0xd404985fd142e)))) (q (q (q (w 0x11cc006800b0076 0x9442548a9b039a 0x133c26682991396 0x7344858730839b) (w 0x73626684cf0532 0x12c45df42998c76 0x21d428180b286cb 0x12c61b8884e8167)) (q (w 0x22266c371135d 0x28aa004c033005e 0x2842267cb0d120e 0xf943194907801e) (w 0xa640e68bbd138e 0x179c287822487cb 0x28460e68a849397 0xc74509c1cd0c6d))) (q (q (w 0x2ce059886e9437 0x27c44178265107d 0x2a642fe87371412 0x1fe40bf81ce93e3) (w 0xf944f880b29453 0x7344df8a111436 0x286c54280708167 0x722059c1cd0166)) (q (w 0x142c4ef4185830a 0xa640e6863d0b6e 0x99458543e58166 0xc9c1d388948b6f) (w 0x286c14c83e51426 0xa641918ae08533 0x278a14cc0b3039a 0xa660598299039a))))))) (q (q (q (q (q (q (w 0x286c14c8a8b00e1 0x118a059c1cd0166 0x157c3a541cd8ce2 0x2cc262863a8533) (w 0xf963cc80b2874f 0x3c005800d0e4d 0x157e1948636898b 0x2ce46368a0f183d)) (q (w 0xa3405983a707ca 0xa3459c84c4851b 0xa3644083a70166 0xa341d389750d05) (w 0x3e60f780f8851b 0x1762146c8810519 0x2ca1d3c5870ed2 0x2ce477828d0386))) (q (q (w 0x22820e1c21d03f1 0x13d20fcc09d024a 0x2b1a10ec423085e 0x37a146c0d302d6) (w 0x18f61cd83e58026 0x7a2393c4030bc1 0x7a606f819b036e 0x1fc06f4769806e)) (q (w 0x1e6613a826f039e 0x73c041807f0c79 0x29341c787688c7b 0x18f455680d50376) (w 0x7ac3fc817f0f32 0x19a3ccc04304c2 0xfec440cc8f1982 0x2b8c1e083bf02de)))) (q (q (q (w 0xd9c19e48958086 0x20c03f825503d6 0xcf415381ce9143 0x73a153c8a103d6) (w 0x9842ed81eb048e 0x1e640cd83bd0806 0x10c06a8555088e 0x111c3cc83bc92eb)) (q (w 0xdc1ba80430aaa 0xa9c647819b12ea 0x15543fa87f902fe 0x1e66077804304c2) (w 0x34c03c8ca11849 0xd1a4bacc7d149a 0x22844ba89df83c6 0x153c0218b4501de))) (q (q (w 0x100c2ed49e38f32 0x10f4507c3bd13e3 0x28465268c9b0726 0x2844193815b1955) (w 0x28462a781eb037a 0x284412a81e312e9 0x10c5a289e3191e 0x1fe24bac7990a9e)) (q (w 0x1e642a7897504c2 0x6f4199834492eb 0x153c174826103d6 0x179c4ef853c93c7) (w 0xa144508289149a 0x9d414680d513c6 0x2d140778375006e 0x1e644ba854f0086))))) (q (q (q (q (w 0x10f41de428d81da 0x14fa4bac3930a7b 0x328419e839103c6 0x2934069815900f2) (w 0x2d1407782851142 0x3b43cc854f0086 0xe4422383bc867b 0x7aa450c0d300f2)) (q (w 0x25d24efc1bd04aa 0x1e642a78043051a 0x179c2f78cf493c7 0x120c14281e30a7e) (w 0x29341c989e3191e 0x153c4ef80ed01de 0x22824f1c0430f32 0x20419e8c8f051a))) (q (q (w 0x1e642a78b4513c6 0x5dc033428d8086 0xf041df83fb191e 0x1e45718391017a) (w 0xa34069815902d6 0x34e2a78043168a 0x108c1ac895d01bd 0xe4c44a83c10172)) (q (w 0x153c4ef80d3149a 0xa9a069c28d0086 0xdd4647806704b6 0x95c06f417787ea) (w 0x5dc1df838f149a 0x2f407581e907ea 0x34c14680430172 0x66c0dd863c82ef)))) (q (q (q (w 0x10c12a87f903d6 0x6ee146889501a6 0x4406a81cf1229 0x6ec526838f0ed2) (w 0xa340218177112a 0xa0c339417781a6 0x35c02181590462 0x5dc0b58ae301a6)) (q (w 0x544a941bb851a 0x10c0bb80810376 0xa1a069c0d3051a 0x21ea0bbc2f90bf2) (w 0x155406941bb8bfa 0x7a605e820081a7 0x1fe2100c4050945 0x96e0cf825b0aaa))) (q (q (w 0xa3626880b309a5 0x1560cd80550019 0xf040bf838f0071 0x98422081eb0ff2) (w 0x3dc05c85550086 0x19a153c0d30086 0x2eac118819f088e 0xec1c8800f0efa)) (q (w 0x7a4153816b00aa 0x2bc402180f70172 0x19a07bc55501a6 0x2eac1df83fb03da) (w 0x3c49742318aaa 0x5ac021854f13be 0x3dc15380d315e2 0x7a415380f70462)))))) (q (q (q (q (q (w 0xdd401c40f78086 0x98422387f5077a 0x10c0f680670086 0x1554021805503d3) (w 0x1fc42238a0e80ab 0x220412a855503d6 0x10c02a80b90016 0x10c51481ea80ab)) (q (w 0xa0c19089d28463 0x155413087f90462 0x10c0b580f300fe 0x5bc563425581a6) (w 0xef20b7c0d3017a 0x1554130843d0e4e 0x95402a80431102 0xa0c1a3405582de))) (q (q (w 0x3c42aa82610ff2 0x1a5202ac0f700aa 0x8c2078c9e91a46 0x9840788969154a) (w 0x1541bf83af0752 0x3dc234846d01a6 0x3c613087f480ab 0x2b1c142833b0ff1)) (q (w 0x91c1ff425581a6 0x220419b891b0462 0x78c0698ac702de 0x91e02a80af04aa) (w 0x2bc12a81e3067e 0xe3c29e41e380aa 0xe41ba81e306ce 0x5ac0b788810086)))) (q (q (q (w 0x34c02a80af158e 0x10c12a819b122a 0x217201cc055015e 0x155401c41e3933a) (w 0x23642c98c368073 0x136c43042a7956e 0x251c45f86fd054e 0x17f439b873d0e7e)) (q (w 0x10b409f85da854f 0x287c1de839b021e 0x44c03882a70952 0x8c2038c4470026) (w 0x1c408c895f048a 0x91c14485e9015a 0x64413087f50346 0xe413a855504aa))) (q (q (w 0x2204563815f02d6 0x34c0218055015e 0xe607b816f08d2 0x138414783fd0945) (w 0x9842aa89c712d6 0xbe40b780f708d2 0x27c201cc0390bf2 0x15622389750b5e)) (q (w 0x2e40f483910c3d 0x1541ab816b01e6 0x19c1308cc70ff2 0x153c4ef8b4504b6) (w 0x10c069816f0072 0x1560ad828c8073 0x2532038c10b08b1 0x23f2056c50b0a9a))))) (q (q (q (q (w 0x142450440d386fe 0x42e33e8bf481ef 0xbf2087cbf510bd 0x47c64041198bea) (w 0x4fe307861307d6 0x21620b7c37110a1 0x21f20f4c85d0aee 0x2bec41942318f66)) (q (w 0x1f9c0dc8b20848b 0x6e62f6844f08a2 0x28e11280a3122d 0x95648d824782fe) (w 0x12ac41a80b31051 0x104c1e6425b895e 0x404d847d08f6 0x2dc04e876c8003))) (q (q (w 0x4941f8864b0cf2 0x184c30784550432 0x1fda04ec927120a 0x2852147c7df0166) (w 0x2cc41488590b4e 0x180c4618c48854f 0xcf6316853e866f 0x115a00ec01d0c4d)) (q (w 0x2d4466b4359816a 0x1bf4557860f0c26 0x1cdc39f8941124e 0x18ac568830f0bfa) (w 0x21400c802b112e 0xe3e005800d001e 0x24521cdc4ab142d 0x2fc37743a98aa6)))) (q (q (q (w 0x258c388867113a2 0x3c006800b070e 0x1c8423981ad1962 0x17dc465898f0aa2) (w 0xea4399896d183e 0x3c006800b006a 0x54412843bd86ae 0x32c338871b17ea)) (q (w 0xe1c4b18bb10e22 0x1f842a8872109f6 0x242c23981ad0166 0x1ccc4b68c1f077a) (w 0x3400580350752 0x5464c78357001e 0x2a3a1d4c969002d 0x7aa1decbe50972))) (q (q (w 0x34005803506ae 0x1448a43bf801e 0x34005803506ae 0x160a88623001e) (w 0x1f841e0c89913a1 0x5443418473000a 0x9841df40058e42 0x160028549077f)) (q (w 0xd4130855503d5 0x34007800b06ae 0x155455c4005800a 0xa0c07941eb84c2) (w 0x28621fac17518a2 0xfd438d82b706c2 0x1c84239838703ca 0x9841df85550a92))))))))) (q (q (q (q (q (q (q (q (w 0x3c006800b006a 0x2ffc60f81510d06 0x146588a4d06ae 0x145fa8250800b) (w 0x1cd433e80b30fc2 0x1f845e28250806b 0x1cd433e8c1f0166 0xd401c8720877f)) (q (w 0x2ffc00283bf0e36 0x24f201aca4d06ae 0x98447885490b5a 0x2c01d803508e6) (w 0xd5c002800d001e 0xd60a886830bfa 0x2d4401dc7d109b5 0x2c4c38d20877f))) (q (q (w 0xd4658800f001a 0x307a1fac00504a2 0x1cd448083f5071e 0x32c435a89b70bfa) (w 0x9440a88683006a 0x3c006800b000a 0x94401a8cb1095e 0x255c3414005800a)) (q (w 0xecc158403582a2 0xad45ff801684a3 0x18fc00d8abc8563 0xa6c06580cd0fca) (w 0x14bc0d3867d1262 0xa8414e81450a0a 0x1cf445f852b0bc6 0x1cd434c81ad056a)))) (q (q (q (w 0x282c1fc866c8037 0xc1c132867d096e 0x1a640d68b03060a 0x185214dc2b50e6a) (w 0x11541b5851903f2 0xac0c984571192 0x249c48280850032 0x251c002873316ee)) (q (w 0x13ec48389b71412 0x7e6007800d0016 0x10641a5871f0b45 0x9a41338c0512c6) (w 0x13ec15a81ad0902 0x7e462488f90752 0xac5268931117e 0x188c00287330032))) (q (q (w 0x241c4db8a09128e 0x2c0a8868309f6 0x1a0c4cf800f001a 0x2c15841f982a2) (w 0x2934007800d06ae 0x1439981510d06 0x180c0fc8736853b 0x7e60a88683053a)) (q (w 0x94600b831704a1 0x340058a4d06ae 0x189400d82b1801e 0x17f404280190056) (w 0x1439981f91962 0x3c00581510d06 0xa5c1aa401b801a 0x21400c82b50e52))))) (q (q (q (q (w 0x167c006800f0016 0x1cd4480801b0c4e 0x1a0c00287330bfa 0x9440fc8cb102a2) (w 0x3c0058a4d06ae 0x51c3f2401b801a 0x178c13482670306 0xad40d6889d0546)) (q (w 0xd4315859f0562 0x22fc04280190036 0x1cd434c89010e7a 0x1ccc0fc8cb10bfa) (w 0x2c0a88683000a 0xb3200cc00d001e 0x5a00dc2b5035a 0x64379801b0382))) (q (q (w 0x2c2fe87350d32 0x544341800f001a 0x7e465880050e66 0x361f68454800b) (w 0x11cc1e189ef0cad 0x17f439b8927000a 0x5443418907136e 0x27d4341400b8016)) (q (w 0x11cc2d284c502a2 0x241c4db800b000a 0x3e4bd8a588017 0x1e48086b9000d) (w 0x5e14486b302d1 0x19411084a302c1 0xbcc16e814b00c2 0xdc4400401984e2)))) (q (q (q (w 0x1fbc56487da8057 0xb5201ac7cb0f9e 0x8dc31540858972 0xd2c22c414b8c4e) (w 0x142c5cb41618c86 0x60e1c987c082d3 0x109c0148c8b0719 0x142c2d78a8b012a)) (q (w 0x2de453f88888383 0x13c4225847483f3 0x16bc005422189e6 0x15240b442378b62) (w 0xc6c1a14251837e 0x11242eb42b19856 0xfcc2b542d58b0a 0x169428585850bb6))) (q (q (w 0xc1e1528454860b 0xd2e2fe8737120a 0x249c1aac60f10f9 0x1ec00543578e6e) (w 0x329a03cc07900fa 0x113c03c407b995e 0xadc41a407d88a2 0x1014559438d901e)) (q (w 0xa1c05d822700ce 0x2aca1c7c2751376 0x4cc48c43a99816 0xea455984051102) (w 0x17e417c838f05f2 0x46e1b3811a871f 0x25ac48c813309c1 0xe3e1c782f904c2)))))) (q (q (q (q (q (w 0x306a1d4c31b0015 0x6821d9c5e90be2 0xc940024227844e 0x1e7441d4005864e) (w 0xc2c31443c39056 0x81425943ed8b3e 0x115c109861287eb 0x1bec37c86db124e)) (q (w 0x15b421485708427 0x9945d38b0287f3 0x104e13882dc87f7 0x108e2d485ab0015) (w 0x331c03d8393008d 0x32b4650854101aa 0x25546538159119a 0x179203dc1bf0a92))) (q (q (w 0x56c00540d5839a 0x9fc03c41cd8856 0x10a6265800a84ff 0xa32215c4871789) (w 0x1324214442d885e 0x2ee05d80788853 0x9d6139827500f1 0x163c2e9812f0f09)) (q (w 0xa32097c2f912d6 0x29cc3a8443d82ba 0x186a223c0cb0566 0xb2a100c61d0402) (w 0xcf429d42cb81fe 0x28240bd852c867b 0x11a427b417b8a0e 0x10a44df444f82ea)))) (q (q (q (w 0x11ce12c8cc888a3 0x18d2240c23b0bb9 0x15dc40e4487885a 0x13161f4896a8967) (w 0x134612c83250689 0x14c209bc13708a1 0x36401b445180fe 0x3661938342806f)) (q (w 0x134e005828d0c75 0x1712270c4290c6d 0x215a278c08100fe 0x200c41c882900ba) (w 0x17642f8847102e 0x2b6a27bc4230bb9 0x253a097c2f9025e 0xc844c8450588e2))) (q (q (w 0x18ba283c00b01ae 0x4ba284c30313da 0x4be4c785530bea 0x14ae1c38baf13ed) (w 0x87e12f821f080d 0x14be26f86f70ea1 0xf5e404842b07ad 0x20aa215c4fd06f1)) (q (w 0x27422b425b84b6 0xc741a0409d920a 0x28c40a5803a8a63 0x240449c86f9155e) (w 0x12bc36b89050db6 0x21628180848077 0x14f62818b9112dd 0x6cc26d82e30d11))))) (q (q (q (q (w 0x1bf4557861306ca 0x1cfc4a089270cfa 0x153625587370e6a 0x1cd44fc89010295) (w 0xab40c48bd88a9f 0x25444dd41898bde 0x1a1435d80408b47 0x136446e81650816)) (q (w 0x10622f845509b6 0xe3e17c838f15b5 0xcfc099822300cd 0x186c099c4050682) (w 0x9fa111c2ed153a 0x111c406427d84fa 0x21f442188331042 0x18d42df842884ff))) (q (q (w 0x32c400440b8c6e 0x1d24678846113ee 0x16f419381508b57 0x54650186330c6e) (w 0x49e098812707e9 0x4c642e84ab10cd 0x36a06fc01101bd 0x4408b40db8022)) (q (w 0x4e00981168023 0x1e208bc27b00f1 0x44c03c40a7814e 0x1e605c80788227) (w 0x21fc05cc279022d 0x2fe05980be822f 0xe6213dc2651709 0x13ec295439984ea)))) (q (q (q (w 0x16fe0b684f28a57 0x281a2e9c5f91085 0x17c650a8aad194a 0x183c2be8a631901) (w 0x249c3bb87d70c26 0x174c2fe8737120a 0x17f453788368ba7 0x187625a8c568beb)) (q (w 0x187e25a813d09b5 0x174e2e985f71081 0x183a316ccdd1a69 0x1cdc493891307e2) (w 0x71401b463d8c02 0x195e191833e8c97 0x195c49a814d1945 0x195e130832312d2))) (q (q (w 0x12a43b184b91089 0x115c36b86b908f6 0x20fc6408125023e 0x184c30789ef0afa) (w 0xf32339c7770fae 0x11e4000810500de 0x11e41a6857708f6 0x86432e86c90cfe)) (q (w 0x115430783f10fae 0x1ddc22b8613024a 0x1be2fc82fc8003 0x285a000c0011085) (w 0x19fe41b82fd8972 0x1a0e41c88451182 0x19f43b184a902e1 0x11542bb86d7107e))))))) (q (q (q (q (q (q (w 0x20dc1b8883d143a 0x5c63de812f1086 0x1cc40b886831079 0x58c30e81048d07) (w 0x2f5437e868108f6 0x1d543ad875d0dd2 0x19ca0b1c4ad0eae 0x4bc3ae88430e96)) (q (w 0x2b445cc814b0cda 0x1ddc3eb87ab02c6 0x20ec256883d09f6 0x58c5fe867e82c7) (w 0x5c442286830ffe 0x58e41e87311072 0x26540c88aa1030d 0x13ec186883706e2))) (q (q (w 0x174c4128683107a 0x32421d416382c6 0x1b043718463096e 0xeec5fa4171870e) (w 0x1fb40b843bb8956 0x18760ac80da82e3 0x714339c2a911c6 0x232c0b1467f84de)) (q (w 0x10f6213843c82c7 0x24d2341c0e10139 0x1ce42fe468582ea 0x1ad62a48c328d2b) (w 0xaa2364c59d11f5 0x16745e446ef919a 0x347c21446f392ee 0x36238dc9b90def)))) (q (q (q (w 0x54c00940d982da 0x54c00840a98152 0xc5c4af88910152 0x16b404840a985e2) (w 0x151c22085d682a7 0x1c7e15a8a0c85e3 0x15242a28821139a 0x175c2108a848e43)) (q (w 0x99439087278b5a 0x15d4191824b048a 0x92e0a9884310ea 0x18d238fc2650e3d) (w 0x281a125c5ad0496 0x2c94295887d0346 0x157423c472184c6 0x18ba399c3030c5e))) (q (q (w 0x190c23f8b790aba 0x7145b783491636 0x8c439982ab0552 0x9ac13684090496) (w 0x2a455688430016 0x5d4239872110de 0xad415c8245101a 0x1ba43ab873f0c06)) (q (w 0x1f0c37186b10ce2 0x15ec2bc87930fe6 0x11dc410826310ea 0x10a431c40a990a2) (w 0x5cc12f80668693 0x11fe6478341067e 0xacc2aec5771011 0xacc40647218966))))) (q (q (q (q (w 0x2ec2390c7211042 0x21bc3848733870e 0x263c2a888511196 0x246c0608a210346) (w 0x208440682b9139a 0x2f6239cc721048a 0x194675819d0146 0x238a0cec8cb04de)) (q (w 0x61c0d08a0101b6 0x67619080db833a 0x27342fb88cb0e72 0x914410880d0572) (w 0x2a5406d47398e42 0x1ccc42640db8642 0x68c060857710d6 0x2a6406d8a211236))) (q (q (w 0x17dc3038a950aa2 0x157425982b9139a 0x36e39082450e72 0xe6e696839b10c5) (w 0x1c866968131142d 0x232c428886f017e 0xe8205fc5f71182 0x251c36388f903ae)) (q (w 0x1b82363c70b0e22 0x22a40e981d51292 0x21441c3816f0d8e 0x1b1e41081d590de) (w 0x2f4a388c9a710cd 0x1b141368a33113e 0x116436b86dd1382 0x64c0eb8285015e)))) (q (q (q (w 0x280414241d78322 0x5bc0eb899488b3 0x135c22185dd066a 0xc5c65788430e22) (w 0x20843c987c30606 0x21441378aad046e 0x1b8c0548a0883af 0x10c40f484a917ca)) (q (w 0x110c23f83d100ee 0x219a03bc9cd0e12 0xe544e6807716aa 0x2c06081c516de) (w 0x75c697891b0552 0x21d42bc87090aea 0x9bc5568237139a 0x1de06d80bf0d8e))) (q (q (w 0x1b1c03b824b10f9 0x347c273805480ef 0x1fc44db863909a2 0x75e2d986348153) (w 0x25a455682a90152 0x36c13785750646 0x7a425c86508153 0xbc42eb809310de)) (q (w 0x92e22088750aea 0x31341e8cce90d3d 0x14222bcc593085e 0x68c0f482a90972) (w 0x175c1258ced0126 0x9bc2ba857905e2 0x110411880bf139a 0x12e44c986508497)))))) (q (q (q (q (q (w 0x175c437809303d2 0x9bc43a857505e2 0x14262208231017e 0x313443388970ea5) (w 0x20411b842f10de 0x36c060824a8af3 0x1422125c0770152 0x2fc4e688750af2)) (q (w 0x1dc06d824b0462 0x9bc5ed40778152 0x33b40ba83d08497 0x35c4db8d2f08e6) (w 0x8c403b8caf0496 0x2fc4e6826f0152 0x232c0ea407781b6 0x91415a89cd1182))) (q (q (w 0x1de41080db00ee 0x228a054c5771099 0x17ca05fc26f0e86 0x229a0c4c26f0312) (w 0x2fc229818901da 0x232c30488d7036a 0xba406340bf8bee 0x17dc554826502c6)) (q (w 0x2a454c80bf048a 0x1dc06d88c11196 0x3b626089e6817f 0x15fc3f5862d10d5) (w 0x11a45d441898aee 0x2494531818883ab 0x26b4004893901da 0x241445f89010cfa)))) (q (q (q (w 0x17f439b873d0e6a 0x1dc05f89cd0462 0x3ac12f845887a3 0x26fa075c341067e) (w 0xc8c0ba8635085a 0x14262bb886288b3 0x116423981d70539 0x9bc55683d10646)) (q (w 0x2fc4e682b5048a 0x75e06d80770966 0x2bc189888d135d 0x3ee024846f01f6) (w 0x97c221837d15d1 0x10fa07dc34701f6 0x142214ecc8f066a 0x7a425480fb02ea))) (q (q (w 0x2404575862b12b6 0x8c418185fd0e6a 0x32bc14e82f10646 0x9141378aad046e) (w 0x12cc05f89cd056a 0x15d40eb80db00ee 0xaa45e180ea81f7 0x36c07d826f1236)) (q (w 0x2fc4e682b5048a 0x2aa03bc0770966 0x2cc405fc06706fa 0x12bc28440db99c6) (w 0x2cc41e980be81d7 0x2fe22183530986 0x3ee2bb857f0cd5 0x15dc2bf878b0485))))) (q (q (q (q (w 0x250407d81451562 0x2404313814b0c56 0x6cc5a886010e6a 0x240437e8a65155e) (w 0x180439a873f1282 0x2d420ebc0eb0a12 0x9842ed424389c6 0x3ec4d18aae8627)) (q (w 0x90c27181b316ca 0x3ac284862b0296 0x99c07b41b3912e 0x2c12c85d881ef) (w 0xc9c6554243846e 0x8dc5f18242866b 0xf462bb886a86a7 0x10fe2ec8ae50b89))) (q (q (w 0x5341f9847509dd 0x2aac699835f01ae 0x4445d182df06fa 0xeb42ed414d84ee) (w 0x8dc11e825712ca 0x2ad464881590016 0x6fc63f81170a8e 0xbc400541178aea)) (q (w 0x15d411b8541038e 0xdd423f423d8a8e 0x23bc4e64277980e 0x2a041de860103d2) (w 0x16b4118827701d6 0xdc02287890b26 0x23a411e80d702b2 0x183408b80770a8e)))) (q (q (q (w 0x192c15440d78182 0x15d465780b90486 0x35c1c883930a8e 0x2a405c8bdb01af) (w 0x240461d86288173 0x45c03b86050e6a 0x8c44e6859301ae 0xe442a387890b5a)) (q (w 0x2a405c88cb0c1a 0x35e2d782f08173 0x2e62ba80a90172 0xddc2ae803d02f1) (w 0xa442598077049e 0x17f439e89310272 0xc2c181860d139a 0xc2c3368693194e))) (q (q (w 0x12a425f814d107e 0x189c284830303d2 0x240451c8629182e 0x1eec3f585fd0e6a) (w 0x14944e685770afe 0x16bc2c980b9073a 0x8c411b81390b62 0x45e465860d0b5a)) (q (w 0x15020a6c14b01f5 0x28520bcc549037e 0x2d7c05f41bf822e 0x9bc2ba8aad0016) (w 0x157401e8a90847b 0x1b4c0b38be1047a 0x1e2c2bf865f0d0e 0x135c116806b0afa)))))))) (q (q (q (q (q (q (w 0x250c39e86c503ae 0x52c25c81e90e7e 0x183430087351202 0x143420f41678aee) (w 0x15245fb826102f2 0x109400f80da847b 0x2c1a980bf0886 0x9bc5da855d155a)) (q (w 0x52c25484b903d2 0x17fc0eb87351202 0x8b446589cd02ce 0x1dc25981bf0462) (w 0x2e41ce8117047a 0x24aa0b3c60d0aea 0x17fc39b890514c6 0x45c11e860d00ee))) (q (q (w 0x3ec2ba80b9073a 0x1cd40b3857d1272 0x6fc11880770bfe 0xe7408b823d0c1a) (w 0x3b20b3c5750172 0x59c39a89010cfa 0x1dc46589cd0bfe 0x45c0df8231047a)) (q (w 0x15d430680b9073a 0x112423f81d68173 0x2a42ba81d71a16 0x18342a480770a8e) (w 0x59e3dd8c82822f 0x14240dfcb270bfd 0x1124647834283af 0x12a421981d709ce)))) (q (q (q (w 0x1dc2ba8cab1a3e 0x75e12c860d0a92 0x18340eb81170461 0x12c2bb8166822f) (w 0x18ac2be84b501f6 0xb240b341d7927e 0x9c07d804b05ca 0x1a6449f858b04ca)) (q (w 0x17fc39a89411202 0xc0c18c83250462 0x14942be822d022e 0x152403b80b9048a) (w 0x51c23d41178c1a 0x1cd43748699053e 0x17fc08082650e6e 0x4e419980b303d2))) (q (q (w 0x162c181860d048a 0x19ac17282ca847b 0xc9c0f4800b0812 0xc0c2be860d0166) (w 0x320c118424f8afe 0x8f458181a9049e 0x9942bb87bb0fd6 0x2e412285250b16)) (q (w 0x1a6448087370d52 0x1dc08b85ff0e6a 0xc0c2a484b30c1a 0xba46988284847b) (w 0x93e0ed81910a32 0x183405c8a310489 0x1fac127816684ef 0x9dc39e89310a4a))))) (q (q (q (q (w 0x8f40a982310606 0x1dc2ff87351202 0x8f62a484b30c1a 0x110c05f842501b5) (w 0x36e2bb823c817f 0x183411ec4b903d1 0x24ac08f847a84ef 0x18ac18880fb0553)) (q (w 0xd2411882770296 0x1ba405c82450afa 0x17fc39a89010e6e 0x36c2a48077022e) (w 0x16bc204860d03d2 0x15f4568814c84ef 0x1d444cc854c829b 0x8c40a9858b0593))) (q (q (w 0x2e41228aaf029a 0x1cd433e89011282 0x1bf40f480750812 0x151c05485ff0e7e) (w 0x1424306854900ee 0x32ac11842cb84ee 0x142416584a9095a 0x18340f480db04ee)) (q (w 0x994127858a84ef 0xb841a0424f8ef2 0x12b4284816d1256 0x1dc2548cab0462) (w 0x18340f480db0a92 0xb2e08b82770016 0x3ec2078419150d 0x15f40a5894b0552)))) (q (q (q (w 0x1cf436287370dd2 0x2a42ff87351202 0x7a42a480770a8e 0x9dc00581390c1a) (w 0xb2213bc2cb022e 0xd242c585091632 0x9dc11885ad02a6 0x2e412281e90596)) (q (w 0x1cfc37e87350cfa 0x151c05481170bfe 0x36c2a4860d00ee 0x162c06d86fe84ef) (w 0x17fc39a89010f3a 0x2e4122854900ee 0x9dc30680b30462 0x2c20487228593))) (q (q (w 0x14943dd87eb0592 0x1cf44988699049e 0x240431583111296 0x1dc08b85ff0e6a) (w 0x2cc11885490966 0x183405c824504ee 0x1bfc2c542c98aee 0x149409c81670612)) (q (w 0x2cc118824f01b6 0x1cd4480869904ee 0x1dc2ff873d1262 0x2e412285490966) (w 0x36e2bb87eb0c1a 0x8dc00580bf01d5 0x8c416484a901b6 0x45c13b80b3003e)))))) (q (q (q (q (q (w 0x19a00fc60d0aea 0x7dc0ff85db07fa 0x2fe005828d04b2 0x36e30681b30461) (w 0x31fc22083131881 0x2fc04180db0152 0xba444882d7021a 0xd4c11b80b904e2)) (q (w 0x2fe0598575003e 0x36c075c2f10151 0x8dc05f83190016 0x2cc2ba801f06a6) (w 0x14246088244817f 0x75a06dc60d0462 0x180439a86990ef2 0x99418485090a4a))) (q (q (w 0x183405c82450b16 0x2fc06d858a822f 0x7c1a980b90166 0x1c9c12140bf8aea) (w 0x1fd400780a881b7 0x1dc15b81bd0aba 0x83c37d89410c02 0x91412c85db0866)) (q (w 0x8c405f81e90172 0xd4c284860d01b6 0x3e11b8575003e 0x3c00581b301d5) (w 0x8dc1a980db0462 0x3e00f85750c1a 0x1bf45578b510299 0x1cd439f89411202)))) (q (q (q (w 0x9142fe80bf895a 0x2e0206dc60d0172 0x107422683fd0372 0x9842ae85db0072) (w 0x9142ba8077056e 0x20400f860d0172 0xc6c37f40eb801e 0x180439a8901022e)) (q (w 0x7a426b800f01d6 0x6fa06dc60d01b6 0x175c25480770866 0x36c11883351866) (w 0x3c00f85750c1a 0x3ae265833481b7 0x162c615810705b5 0x93c64183030612))) (q (q (w 0x240434c80eb0462 0x17fc39e87351262 0x15dc03387bb0fd6 0x12cc03b844904be) (w 0x142461985d70bb2 0x914292857501b6 0x1fc00f860d0172 0xac206dc00f0272)) (q (w 0x3ae0b685cf0892 0x115c25d812501f5 0x97c309837d03d2 0xc3c07584f30bc2) (w 0x189c314858b0952 0x24144938901111e 0x15d430687370e6a 0x5b42c981390afa))))) (w 0x1d7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,940939014485206653836429320250),(1,15089733908562725355524),(2,140201558532199),(3,124828527693253172456595547),(4,991239),(5,13825851550),(6,1585453992321466445),(7,8634116644879800934509),(8,981874339568910491),(9,981891931754954907),(11,73751411814535092577280152),(12,76473192175777967219425434),(13,93696437038120666986373161),(14,8458710629299623767830211793649670),(15,8634125692211230089325),(17,66525151559702),(18,25502392397),(19,115463853326510728799469599),(20,1040455773703495846),(21,109961363890200),(26,540471540387610641),(27,873798943896756375),(28,13490266265),(29,103065612158145142796255238),(31,145138219417609),(32,58492969240450805180602988836692394008),(34,11275534473),(35,13423018121),(36,13423149193),(40,1677910021),(42,123160269275287),(43,15906611389),(44,68726725337161),(45,16711999689),(46,5152301557639432267005426790498394),(47,8389599292),(51,13691617436),(55,16980467937),(56,1531358026006036517),(57,12616769557),(58,23623114769),(59,1135035760232996921),(60,106663500783765),(61,127005875388585),(62,14698569890),(66,572015983461097542),(67,1098976176821788824),(72,17114710203),(73,136355080093915),(74,17114685627),(75,1720444883556900943),(78,1878069765700976644),(79,188022796804115),(81,9002812841073782751383),(82,10403119253),(83,116011497177237),(84,1053952272356974664),(85,1013431976714698909),(86,9187537021625664159913),(89,2089179),(91,1243008891927830546),(92,1053969318679650413),(93,106663500816533),(95,933477516467660187686201417783),(97,9298208478321528496314),(99,134153035857993),(104,193134968324319696343904960528),(105,8560262138230789955653),(106,53880767791126),(107,129757875921097),(108,1148541612655509663),(109,8781704148400533872749),(110,7047228253789777281062),(111,100066498166935),(114,129207314636963),(116,193137688850243785514731831302),(117,62644717376685497644669823591119691831),(118,210029673177119),(120,110512261349529),(123,229255355490339),(124,13356212885382383886439),(125,579393721339162456438645964828),(132,3448852),(133,1860043277463150665),(135,103372529504894233801924681),(137,986394983572717723),(138,180326819766289),(140,139104932946145),(141,7600918841016261525640),(144,126456052408487),(147,1058448727709327517),(149,12751970459),(151,2072825),(152,1135030266030424159),(153,130306960507068),(155,17114603703),(158,210015244001311),(159,114852564887210058687053828),(165,210015244501039),(168,140204444573918),(169,17114652859),(170,1022656044101540738214270124036),(176,973123632192566931400972877828),(177,16711630906),(178,1297054836638056472),(180,129208187412646),(183,138551887888453),(184,4639042303424314166843528173889329169097097222),(187,16980000932),(188,1071983718196240553),(189,1878197864107655203),(190,128451984121095870547787811),(193,1071983720075485385),(194,819750801170038951),(195,9003047036501145976984),(196,38094646352592810669632841136509364795823716614148),(197,495452590436851762),(198,71939794188730202393526444),(203,1315075283132653602),(204,89620667891861),(206,75264635318051566324613272),(208,94569275629730),(211,1612349146650714147),(213,1612358492499599401),(215,51509674117993261889267651377434329092),(218,136904634532059),(221,206725233705086),(224,140203505017039),(225,8707921669112951423141),(228,819750800968704162),(229,1035923583082487970),(230,122608902586519),(231,1035927981531652258),(234,1013430875927609497),(236,195729781760005),(237,115463336817676664395079716),(238,1148531167227994270),(240,1333096278779002897),(241,12987642854852711424032),(244,1135035763588440154),(245,130856984846505),(246,127554960040072),(252,7951650389208922244491247448358918),(253,1612420065151172681),(256,9335151502766045102236),(259,115460902113240587350884446),(260,1053939631262097570),(261,1053946229137195179),(262,13691764905),(264,114859537981652103437107245),(265,194080178323581),(270,1076484020496883872),(271,122607157731487),(272,9150598492536651907224),(273,139104597033147),(274,1098976176888889492),(275,130303403532450),(276,1486237360290619461),(277,129206173687981),(279,180335343632401),(280,1144052859521712237),(283,16040911006),(284,103366643826863),(285,1076430138319028284),(286,9298212975317709856863),(288,140203505017057),(290,1135035761172521014),(291,73751042794079177950822551),(293,13825925270),(296,129208119910569),(297,138553499295917),(298,604172169900007333118124269720),(299,1044935730609332360),(301,123157516902454),(302,56631157612594),(314,1589427),(317,11437553315291949621273),(318,13020651699),(319,628949709146617444208074522718),(322,12617810068),(326,123160269275294),(327,8456454161),(332,25569050646),(333,62642323727969355694861295994355630084),(334,1071986467579355325),(338,139651399532613),(339,140194846818358),(340,104576695627671089065689117),(344,918837140133249183),(354,1612358492500017231),(358,11437553315291949621286),(360,1071985917890527388),(361,4058747620857481674793),(362,1071985919501541581),(364,846779546229661850),(382,69825901322313),(383,2072749),(384,139103053430941),(386,1058473471284715696),(387,186934024011902),(390,16712106185),(394,11437247068867953737750),(407,103365435744404),(408,1148518521434792089),(411,563016481055899684),(414,70126220951332925597876386),(421,139651399532665),(423,1486240109874995269),(424,15680173856103229587523),(425,1062977070912250014),(426,1711507513289982060),(427,1697996714407870572),(428,22817251353),(429,2072801),(430,126459072594119),(432,23019331640),(434,188022998360095),(435,113262516822174),(436,462796979918535004008360628671263985942532),(438,1531404198380904518),(439,1603350193397932105),(444,572011035054530615),(445,103366643802272),(449,188025011822665),(450,4685936919366223913033),(454,9371765728147974070329),(455,2072745),(459,13624737991),(460,1098984972981911703),(461,75264266036346186212532297),(463,8376828300067538385168630506635268),(466,1914073826997075976),(467,1071985919501549741),(468,113262516986030),(469,8781708649257691111597),(472,1062978719843836079),(473,14161313944),(474,572023680512303160),(475,68726389317673),(477,463924094040612896),(479,63477776521376308216953329077511716870),(480,572023680042491977),(481,115460680752311702836215902),(485,1071985916481134748),(488,1053968765031391334),(491,4746460213066546932806853627142194),(498,107214598815895),(500,134151694164121),(502,1720444883556589615),(506,1058449279075770522),(508,1062978719843999914),(509,3615841094063320653862),(511,130857454641328),(515,122608164405407),(517,140203504967870),(518,106397868775006295950950432),(519,210015244394575),(520,30830375736082308503060484),(521,103366643761306),(523,1071985916682657955),(529,16040943774),(532,140202833862830),(533,572015982856855607),(534,131406673731742),(538,10403119255),(539,71939646596776409353871518),(540,572013783833600055),(541,54500295131644212956895430670263844870),(542,123160269250751),(543,76775497462701615092203694),(547,4685896365526483279897),(551,1013430876397707417),(552,123157584666776),(553,14631461027),(569,12282355872),(575,15101165758),(576,71334297995501146275823676),(577,13691650208),(578,11437229051169969848345),(579,1148541065248620702),(580,5111746645576527164142245106139209),(587,15101206717),(591,139103322218668),(592,1477237307525636121),(600,136352864600133),(601,1053934680170930216),(603,188023401308239),(610,1139544862049501337),(614,8120770580),(615,876621),(616,17114194080),(617,140202766614686),(624,140202833592494),(625,2891897),(626,128654538793125),(632,1144045712696983711),(635,1062978718635786398),(642,136904231682200),(643,8486430116046624325785),(644,1053965466496508000),(650,12618410716013783662650),(657,59152836567704570843141095777907113990),(661,56631157661734),(663,3579091732648782200857),(664,140200350539936),(670,3948067141022061576233),(679,1697926886896443486),(686,1053925884077907992),(687,140202632241335),(690,7343049350197241128486661276581930),(691,200569863221943472370722406404),(704,103375185313593602240692246),(708,139104127639708),(709,1053944575775580218),(710,16980582619),(712,138554371817629),(721,139100167282744),(725,12618608884295006355550),(731,66527366176823),(733,1076489519061254295),(735,1013431976714698911),(739,9371999958214516793416),(741,27985862754),(744,196819964190787),(745,16443195450),(754,28723396658),(760,140200014921881),(762,109963646017594),(779,3416137),(782,105014300442775),(783,1720568580225638431),(784,8560262142083442729029),(790,38094646352575030115476774174121510233378448785412),(797,17114579119),(798,68727597539384),(799,14351864145614343290884),(800,33249260510078235318992904),(801,14499438098204019703812),(802,520014602124716410713876761488625781227524),(803,14647012050793696116740),(804,14794586003383372529668),(806,15089787958356128956422),(807,27985420396),(809,2924617),(810,1035932929870848162),(811,1148541062564094104),(812,213307940339721),(813,3252489),(814,14315015698961427202052),(815,14499483139698522718212),(816,14610163604140780027908),(817,1098981675117592649),(818,14942204997467551956996),(819,28454961202),(820,14351918195407746891782),(821,579387977797812130688010534940),(822,14610172612439680614406),(823,28253634610),(824,3514711),(825,824256599485079704),(827,24361320498),(829,22952861847),(830,3383639),(831,127005875265688),(833,1878085165641760772),(834,123707810193561),(836,188180185373013794954013704196),(837,3318049),(838,3514715),(839,3219749),(840,188180185631299740482142339076),(842,69827109281854),(843,4686036004055584063548),(844,3383607),(846,22953058326),(848,3547447),(852,3416379),(853,1135026961388634207),(854,22971841336687916407193604),(856,3449175),(857,11476992165),(858,130857723289769),(859,103912238424120),(860,3383643),(861,3187015),(862,104466155495590),(865,3449161),(866,3481929),(868,13208440770560141156425),(869,3219787),(874,196819494387719),(876,231453506150425),(877,3449173),(879,6577225778),(880,13135216814039457407012),(882,28253601814),(884,3416411),(886,12618626911883964006422),(887,8560329705972250853542),(889,14094924830806597451855),(890,136904298537113),(891,1148547662452875472),(894,3514721),(895,120409275457695),(897,8523669583),(898,3449189),(899,837759151493054619),(900,138554169589859),(902,127558181560496),(903,188022797180995),(905,3383659),(906,3416427),(908,3481963),(909,9408902450813486104729),(910,940939010721994323598328447067),(911,544994382743789609),(912,76171514096139185091829833),(916,66526762172438),(917,17114710079),(918,6912811058),(919,186933352824883),(920,16711991515),(925,119988322814695694584037380),(928,9039976582034362949807),(931,563016481123041336),(936,188022797033497),(942,15533946492995269345284),(943,102266125508775),(944,17114652855),(945,17114685662),(946,70126220838741285646262440),(947,122608030015637),(950,27985420338),(952,544994385696587826),(954,1148547661311893680),(956,115463853326510728799469615),(960,981884784526180375),(962,1098981674715512980),(964,1071984270166769859),(966,10000244796),(968,134156190892195),(970,117572721930475793989894150),(973,1612358492768493638),(974,1720444882952609847),(975,195720318378052),(976,1135017065582485575),(977,106397868775005746329387080),(978,1071983718196240547),(980,1603407919570575428),(982,13135225823437870047300),(984,104466222538912),(986,1612358492768493606),(988,126458804101314),(990,2040009),(992,1071983720075436230),(994,8670987650768714547362),(996,1071985919098699932),(998,569483248557709473859642834972),(1000,23575750731575332442406918),(1002,136901815582868),(1004,1720571878760570927),(1006,2089281327771039405301756061679620),(1008,981897980142665818),(1010,255037108223340089959562477572),(1012,188186834760201105790816354310),(1088,112161528709268),(1089,66527030607922),(1090,1040445327000658083),(1091,8389492804),(1092,14462598659850004201478),(1093,1582191371073917402547305542893572),(1095,1720444884026351671),(1096,12752216218),(1097,8744810636617775857818),(1100,2809977),(1101,3088695),(1106,100609542119447),(1108,13209003773841621442598),(1109,855787295844262058),(1110,6308806724),(1111,25502916733),(1112,11437260579666835947545),(1113,3481957),(1114,59380205125682),(1115,195720318304323),(1116,846779546229530778),(1117,1071985919098577069),(1118,2785429),(1119,3481959),(1120,16711753881),(1122,17114579151),(1123,103366643867802),(1124,195721459155021),(1125,2040039),(1127,1630371791967707210),(1128,136904365981874),(1129,2039977),(1130,1071985917487964323),(1131,136905574064281),(1132,195720318345252),(1133,195719647010852),(1135,1860043277530087462),(1136,2072812),(1137,12282282134),(1138,563003286043983904),(1139,66527366463561),(1141,210562785402905),(1142,1612476690000003151),(1143,2040027),(1145,544996034964029478),(1146,8120631316),(1147,3088681),(1151,544996034964373577),(1152,3383679),(1153,4686017981958144327735),(1154,3416405),(1156,23958421524),(1158,25703686200),(1159,16980213949),(1160,27918278712),(1161,8120729656),(1164,12617851040),(1165,12752183446),(1166,1720444883154198590),(1167,68727597793336),(1168,17114292378),(1169,2785285),(1170,27985420348),(1171,3416445),(1172,25301065788),(1174,17114652862),(1176,3481897),(1177,104466155495574),(1178,12752068768),(1179,16980099232),(1180,27717001295),(1181,25703719020),(1182,8781695137358424899760),(1184,3449209),(1185,3514649),(1186,544994382743797815),(1187,3416421),(1189,572023680512278584),(1191,2040024),(1192,10000212024),(1196,140203236507855),(1197,210015244525630),(1200,1116992771199557683),(1201,196819494158374),(1203,196819964190790),(1204,17114259606),(1205,16980484252),(1208,122604070314046),(1209,129757339050160),(1210,70126220865768382243831944),(1212,1747412050193326098),(1214,23892639749),(1215,229264549978210),(1216,139654620758084),(1217,190222021910554),(1218,3800470683629595877431),(1219,210019539738721),(1220,100617259835415),(1221,9408875406123158798486),(1222,1612349146919657545),(1223,2040040),(1226,6577225764),(1227,3088452),(1228,128651249950725),(1229,1720444883153936439),(1232,2695289),(1234,69827109306430),(1236,3407993),(1237,15905824889),(1238,991237),(1240,114362028515437),(1241,12752224425),(1242,227065191194718),(1244,1013431976446263449),(1245,16980000916),(1246,1013431975439237273),(1247,17114579127),(1248,27716763698),(1249,68726725296178),(1250,127557242020016),(1252,139104597278877),(1253,1040456320439091348),(1254,1135043461243666541),(1255,1067481769648562348),(1256,1540300898462031945),(1258,6863008542919232012345),(1259,7017978670444999372165796690182148),(1260,7248560201),(1261,3121273),(1262,8389599340),(1264,8389484612),(1266,8389484617),(1269,74959009166791254198411319),(1271,25502392427),(1273,25301065835),(1274,8389599339),(1275,188023401332809),(1277,229256563482679),(1278,195720318304329),(1279,25503309949),(1280,94569275646117),(1281,17114685615),(1282,23019143218),(1283,140200014921894),(1284,27985199154),(1286,66527634587698),(1290,17114710199),(1291,6912983113),(1292,188021186420761),(1294,7248601161),(1296,12752183462),(1297,208915598762044),(1298,130855843790957),(1299,441404444488687641),(1302,210022761488511),(1304,210015244181535),(1307,134153036554404),(1309,53882378567730),(1310,59380204978212),(1313,66527702040612),(1314,68727597785124),(1315,8389492756),(1316,1220729),(1319,589330793994077820207731531930),(1321,22953058455),(1323,193520556793936),(1324,2785353),(1325,1585326998728319008),(1326,188026622558278),(1327,208930027315229),(1328,1144028117624897718),(1331,495452590437023814),(1333,991309),(1336,991305),(1338,196819964190793),(1339,991300),(1341,210022760964158),(1342,1616862092597116990),(1345,2941271),(1346,17114652894),(1348,22817611796),(1350,1585320401457094685),(1353,8389492809),(1356,15705358435),(1358,139104597278907),(1359,59380205166642),(1360,16712106153),(1362,1148545462288375977),(1363,17114292399),(1366,100617260621977),(1367,1891580569482674205),(1368,544992186069491734),(1369,2072796),(1371,196819964190758),(1372,1071984269764141232),(1373,104466222637226),(1375,572023680512303195),(1376,1720444883825385566),(1377,16711639204),(1378,855787295844130979),(1381,139104060137651),(1382,188025011920966),(1383,1720444883153936415),(1384,1720444883153903647),(1385,846771299221258388),(1386,17114316895),(1387,104466155454634),(1389,16980476092),(1390,15906726044),(1391,1004406083547447455),(1392,140203504943294),(1395,139104597401788),(1396,9150598492536652300488),(1397,210015244476478),(1398,572023679236948024),(1401,127006143865001),(1404,89464975092337560468619289),(1406,819747501359702073),(1409,11437260581316170539046),(1410,139653010899039),(1411,51683153625108),(1412,60480388128841),(1413,8121016370),(1414,2785357),(1416,8376949635118416150647143802208262),(1418,562164749229097570219685734293766425067524),(1419,139104597401819),(1421,15121510078609214046209153087049875460),(1422,27985272882),(1423,21103076649220553042591711637287256068),(1425,11437553315291949621270),(1428,53332421509193),(1429,13208440772759499759657),(1431,9039976580387847266495),(1432,130857723101357),(1433,4685968444563615367218),(1434,1720444882952609823),(1435,3448900),(1436,17114603679),(1437,129208187412678),(1438,1720444883825049647),(1439,1013428673683030152),(1440,12101424440460393652249),(1441,38387453497865136886964274),(1445,195720318099492),(1447,136905574113481),(1448,1720568580225638479),(1449,136355146301539),(1451,1896208963679797273),(1452,188025011970070),(1454,1013430876934611104),(1459,188022796754963),(1460,9150639029325103300719),(1461,4259921471595435716387762557654132832283443204),(1462,56826228893425309376782393),(1463,873798943896707223),(1464,115759333264102050484060164),(1465,208915598368813),(1467,1603350193733214249),(1468,118479416146543790858043398),(1469,12101964941685715771400),(1471,104465886994595),(1473,1558297154224087069),(1477,123709085286556),(1478,208915598368797),(1481,2801671),(1482,180333329285137),(1484,1720444883556851791),(1485,855784546461147305),(1487,134705141178527),(1489,855786745484386458),(1490,8154307660125851435165),(1491,20871659570),(1492,1013430876934578336),(1496,463924642386853910),(1498,66524211814425),(1499,1540287702308937753),(1500,193524851810398),(1501,170849024859902946555495235588),(1502,17114579131),(1504,15975132599651529965590),(1505,12684599417),(1506,1540284404982013977),(1510,2785347),(1511,3416132),(1514,229254751510547),(1515,1076486766054400162),(1516,8486326530506013032598),(1519,188022998654998),(1522,188025011920918),(1523,1720444883825385534),(1528,1720444882751307807),(1530,1540287703919845449),(1532,544989434941472823),(1534,16711950537),(1537,1062963874759049385),(1539,8523409182484178960520),(1543,9002857882568285814946),(1545,106397868774996950102114336),(1546,8120975410),(1547,210015244632155),(1552,17114652847),(1557,13691756731),(1558,229254751543351),(1559,107212853936277),(1560,128108205842615),(1561,130857723297961),(1569,228704727261209),(1570,3615841092413986062361),(1572,195721459228708),(1573,66527030632503),(1574,123709957939353),(1576,123707676033177),(1577,139104597401820),(1581,16980476124),(1583,1071986469190246601),(1584,188025011429401),(1587,860289794953273506),(1588,71939794188730202729169068),(1591,71335294344902343740719266),(1593,9335124487216131555484),(1594,8486511180289757937703),(1597,14094456525172545388606),(1599,127007486189734),(1600,32946032764349313848573956),(1601,7748194937405214223364851924860934),(1606,71032583247640519694049452),(1607,1671357),(1608,1040432131183288470),(1609,1098990471211221145),(1611,17114710175),(1612,6936750483220548788377),(1614,92370051023005),(1621,140203236507838),(1623,13825990839),(1626,1040455771018903721),(1631,14351828114618972332050),(1633,15235055764),(1637,1013428677173092512),(1639,12215083159),(1642,18112313658703887385969942125837598724),(1646,27985420365),(1651,1035951068121186399),(1652,1144052858850607199),(1654,9298212981914779746415),(1655,1612349146919657510),(1659,16980041876),(1660,134152700854420),(1662,9297996782744386895935),(1671,1098999817059991709),(1672,1008908579635978298),(1675,129756332286127),(1681,1144050659827318879),(1685,927842140230459543),(1686,16711950489),(1687,1040435979809603759),(1691,1585320400517570589),(1693,1747441190875791432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457215 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c407580770bfd 0x7c00780db0b5a 0x3ae30680b9048a 0x1784083c4490905) (w 0x15d40b680eb04c2 0x1bfa00fc00f003e 0x223c314858b0606 0x1cd405f890103d2)) (q (w 0x2e412285fd0c1a 0x16b41188593001e 0x7c284860d01b6 0x7e2148632801f) (w 0x183400788cb1399 0x2e62218774801f 0x313405fca710151 0x17644da873481b7))) (q (q (w 0x8c400582590bfa 0x2cc04984c70986 0x17ec00785750c1a 0x1dc15440eb8952) (w 0x50c20a81eb01f6 0x52c23d84790b26 0x240435c86270c56 0x1da08bc57d0c1a)) (q (w 0x184c2ff82e11232 0x8c408b87450e6a 0x2fc22584690e36 0x15d430680eb03d2) (w 0x2fe06d84a902ea 0xb84657823b0539 0x183415b8347048a 0xc0c05f855d0aea)))) (q (q (q (w 0x24a4170891881b7 0x183411880db0bfe 0xf4206dc93504c2 0x2f0c19f40eb801e) (w 0x46c033414d84c2 0x177422484430237 0x1cd448086290b26 0x15d41ce80470bfa)) (q (w 0x9843068231017e 0x112c60141678606 0x6cc0b380a88367 0x36c0b68173029a) (w 0x11fa06dc57504c2 0x176421f84490492 0x53600785750bc2 0x59e21985191681))) (q (q (w 0x2be40b381fb0bad 0xe742ac814d049a 0x2fc2ae85fb0aea 0x3ac36289310966) (w 0x17fc39e88bf1532 0x536007860d00ee 0x3ac36a89990311 0x175a0b3c00f1532)) (q (w 0x24e0f485930126 0x15d40a484bd0c52 0x45c04941b98bf6 0x2ed40b381b91296) (w 0x2fc2ae85fb0aea 0x1cd448086f30e6e 0x22fc54c823101d6 0x183403b85ff0e7a))))) (q (q (q (q (w 0x534054844b001e 0x9840d9409381b6 0x2c45780d881b7 0x320208bc63b0172) (w 0x6b413281df0112 0x2ed45048137048a 0x24c408b824d0c26 0x17fc39b873d124e)) (q (w 0x15d406d84b300ee 0x3c54c89990afa 0x24c05f855d01d6 0x4dc12241178c1a) (w 0x1dc01e81df035a 0x24c12682610966 0x2a42fe873d1262 0x45c30680bf0aba))) (q (q (w 0x7ec31c40bf81d6 0x22fc05f80b9000a 0x45c05485fd0e7a 0x3c54c85750126) (w 0x27dc07540b981d6 0x17f439a867d0952 0x24a05fc0b90152 0x2e405f844b0dee)) (q (w 0xb0c65f40938aea 0x11ec09d80a10cba 0x2a3426d80751412 0x184c10c86e908c2) (w 0x1cfc493867d0dfa 0x17f405cc7370e6a 0x3c54c89990afa 0x142430680b303d2)))) (q (q (q (w 0x12ac05c40bf8126 0x2cc0f485fd0173 0x2a644cc857d0c1a 0x45e0498509001e) (w 0x4ee557856709bd 0x12d433486d11825 0x4ee3ec80970276 0x4f431681230c25)) (q (w 0x15dc2bf87eb0276 0x249c1ce89990afa 0x45c11880eb012e 0x45e04985090c1a) (w 0x45a09dc2951411 0x22fc48086fd0daa 0x1cf439a873f1282 0x3ac0078a990e6e))) (q (q (w 0x51455841178bfa 0x17f439a89010c56 0x62407581170152 0x1cd448087371332) (w 0x2a6439e88bf0daa 0x25045578231001e 0x183404985090bfa 0x2a6411886c901d6)) (q (w 0x17f439e88bf001e 0x3ac08b860d0152 0x23fc05440bf817e 0x3c54c80eb022e) (w 0x184c0928a88827b 0x8c43ec84b501f6 0x1cdc49389050afa 0x1cd4480873d117e)))))) (q (q (q (q (q (w 0x24c28480a90bfa 0x106c07581170c1a 0x7a205fc0bf027a 0x17f405f80b30172) (w 0x15f430680930a12 0x24e0078a991332 0x230405485770735 0x7a404989cd01d6)) (q (w 0x7a205fc60d0166 0x3ee30680b30956 0x184c17085f7018d 0xdc422a86db0e96) (w 0x3ec2848bfd0152 0x24c4e6800f1532 0x1cc411e40c78c1a 0x273400780c70462))) (q (q (w 0x2ef2063c60d0126 0x3aa07dcaa70852 0x273208bc0c7142e 0x24e30680930f7a) (w 0x24e04981170151 0x2a629682350a51 0x45e01e870b02e1 0x15209ec3170d79)) (q (w 0x262c4df8a15085e 0x59e2a2814d88a2 0x45a0b8caa709c1 0x1f4c3d388290c2e) (w 0x33ba08bc8270ffa 0x16ac25486390b26 0x17943338671117e 0x2cc08b81ad04ca)))) (q (q (q (w 0x45e281852502c6 0x17943388ad50b55 0x234c40841898a4a 0x45c0c4816304ca) (w 0x9bc12a41178a06 0x6262fb81871442 0x6242a9825709c1 0x626233846b008e)) (q (w 0x61a0d9c0931439 0x45a0dcc91b048e 0x135c23584670312 0x3ac54f41178a4a) (w 0x212c097886f1532 0x3ae496840b08ce 0x99441681b91441 0x17dc46980eb04c6))) (q (q (w 0x24b40b1846b022e 0x21ac0d9884c81d7 0x4bc49680eb10ea 0x209a075c40b08ce) (w 0x2edc417411794b2 0x3aa0c4c84d1012 0x5c618e80eb82e2 0x1b8c3b184a90b55)) (q (w 0x99436f8bcf1532 0x58c425882d06e2 0x14f450c803e8367 0x20ca01fc38704ca) (w 0x10ec32d803f13ca 0x8bc47681470cda 0x13ec1c384630152 0x205201fcb930b56))))) (q (q (q (q (w 0x17dc4588aa10566 0xfc400882704ca 0x16ac25487630312 0x1a6c36086e30e16) (w 0x30b4413403f825e 0x13ec01f890514b2 0x119c23584d70366 0x5c40b180eb0606)) (q (w 0x2a01fc0eb0646 0x327461740a992b2 0x234411283b3014e 0xc9c05440a78bee) (w 0xfc07583250852 0x2a60b6800a807f 0x18d431983250851 0xfe01f894e81d7))) (q (q (w 0x2a0a3c26f0511 0x1e7a0b8ccaf1a5e 0x12ac513418986e2 0x6e635c847a8367) (w 0x1e7a0dfc0cb17c9 0x1c428f41d78ca6 0x111a038c947120a 0x121441a41e98972)) (q (w 0x324062888a83ef 0x7fe1bf829883f7 0x29a107c16d0561 0x7da053c26f0cfe) (w 0x2ec437585e30d42 0x32c1c381ad1432 0x13ec4ca41f7906a 0x17dc0c382a50322)))) (q (q (q (w 0x203c465887103ee 0x2ff4429882308d6 0x2bc0a34225929e 0x2fd404e86e2846b) (w 0x1e5c438873110be 0x8ee097887d0fee 0x43e4388731021d 0x89443488cb0475)) (q (w 0x1b8a11dc0e110a6 0x214c152810f00e2 0x7dc434887109f6 0x203c2fb88cb10e2) (w 0x208c42982250476 0x6762fb819c821f 0x288448d80870145 0x21e2fb826f033a))) (q (q (w 0x289c39782e902c5 0x2c1462189051412 0x21c41a85f70e62 0x89443884fb101e) (w 0x9d2043c10f1182 0x21a0cec26f0eca 0x1d52043c10f00b6 0x34ac155410f8eda)) (q (w 0x184c43e41f79a5e 0x140413589c0844b 0x3142c080228477 0x197415c87e90d76) (w 0x6ea011c2150d22 0x22f414240c586ae 0x8f608888b88377 0x90e41a82b51045))))))) (q (q (q (q (q (q (w 0x1014033813515a5 0x2924569424580ae 0x21ea123c08710f6 0x1852126c0871492) (w 0x2dbc118836303fe 0x17a45ec8c6f0182 0x9bc43e8cf91986 0xba4170824d0342)) (q (w 0x10041228835101e 0xae41238c8f07ee 0x208c043887b056a 0x21c4a8887a83ff) (w 0x21ec35b81ff15a6 0x7fe0ff808710fa 0x21f43fb87970139 0xd1402b8d168463))) (q (q (w 0x91612c817518a2 0x91e1c385950c81 0x2ce42118a03003d 0x262c2de8054803f) (w 0x1e3c44540558c6a 0x1344214424d8f7e 0x95659c800a849f 0x12212bc0370015)) (q (w 0x9de07980f508d2 0x21a123c503048d 0x15d4470408791a6 0xf6c61582dc8513) (w 0x144c08985ef0ad2 0x7f416e42958a22 0xa541d8800a83fb 0x179c4bf429587be)))) (q (q (q (w 0x108c14a856b09f2 0x249c30982e1047a 0x21c43d85fd0e6e 0xa54131876c852b) (w 0x21c43d85fd0e6e 0x183404380c4852b 0x13da062c2950aea 0x260214ac16d09d2)) (q (w 0x103426d4299810e 0xdac11d8154853b 0xb9432e82990a2e 0x183c309857d0afe) (w 0x17f439b8735124e 0x21143cb87c70fee 0x316043887b018a 0x1e400583dd0ad5))) (q (q (w 0x142c29a81c5038e 0x150c2dd82ac838f 0x2dec2a142998a16 0x22404785a50a8e) (w 0x77c0d182a98a16 0x17fc39e89310d8a 0x1fba164c08d0112 0xb2616482cb8a8a)) (q (w 0x2b7402481c7167d 0x1d2c36185470552 0xaa61378aad0c1e 0x2c59f81c70051) (w 0x30c423980491372 0x142c15485750a8e 0xa61378aad02ea 0x1f6c39e83710749))))) (q (q (q (q (w 0xfa401484690bfa 0xae415a87cb0fa6 0x22404785450fde 0xa63f982c903a2) (w 0x17f439f86fd00e9 0xa416580758fc6 0x163459487de8053 0x1f6c3f18029011e)) (q (w 0x14cc63942a98a96 0x2ab435981c70532 0xfa413782870b12 0x1f2c3e982f919ee) (w 0x142c0e882b9056a 0xaa20e3c0290592 0xa40e387ef0232 0xdc44d08b948053))) (q (q (w 0x17dc3f781198fb6 0x782014c5470052 0x39a0e3c5ff11ee 0x32bc1a041e18196) (w 0x5cc5b687db0306 0x19c0ef83a31402 0x68c1bf83a7191e 0x16940b48b3b05aa)) (q (w 0x17f439e89310d8a 0x1d40468089011e 0xa40e8898f0fde 0x27d433540298a16) (w 0x12c01481770fe6 0x13c034806b00da 0x232c3f74169809a 0x19aa0b4c169050f)))) (q (q (q (w 0x5a40c88029148a 0x1b402588cb0fde 0x134027806900d6 0x1f4c5248cf68533) (w 0x5a40c881c7056a 0xa643f988cb0fde 0xad413787d282d3 0x7820e3c169050e)) (q (w 0x13120f0c0890116 0x283433542998bd6 0x13c035804b00d2 0x71c131804d00da) (w 0xa6143802902d2 0x4541c388df0d7d 0x1f6c51081a302d3 0x1f3427d86070aa2))) (q (q (w 0x1b4025804f0052 0x71e034806b009a 0x1f7c23284a90185 0x19f44718acd0182) (w 0x5a41c386bf0346 0xc5c19187f7022a 0x15443ed84fb038e 0x13c01487cd0c0e)) (q (w 0x1ac026806d0096 0x1f6a061c60d00d2 0x30c3e981ad02d2 0x13c01487cd09f6) (w 0x1ac026806d0096 0x30e2fb87bd00d2 0x1fca08ac7310fbd 0x281a061c0c3025e)))))) (q (q (q (q (q (w 0x68c0d687d304de 0x1f34046808903be 0x1b4025804f0052 0x1fdc034806b009a) (w 0x26fa0b4c73d1262 0xad43e9896914a6 0x1fbc39a867d02d2 0x1fbc2fe87f70186)) (q (w 0x9bc0bb41698186 0x39c22e896682ef 0x22439f89430116 0x17fc39e88bf1296) (w 0x1f3406187ef02d2 0x1b4025804f0052 0x71e034806b009a 0x1f2c154cc4d045d))) (q (q (w 0x12a41da87e3038e 0x17fc39e86c51296 0xa406187ef02d2 0x189452e82ae838f) (w 0x68c39a867d0606 0x71c29381ad0fa6 0x17fc39e893103be 0x22406187ef02d2)) (q (w 0x13c01487cd011a 0x1ac026806d0096 0xaa43f141c780d2 0x12a439e86c5095e) (w 0x1cd448081c70c56 0x30c3f780290bfe 0x30447141c782d2 0x1cfc4a1808b01ce)))) (q (q (q (w 0x77c0d687d30346 0x1fbc2ff873d1262 0x1f3404680890186 0x1b4025804f0052) (w 0x1f2c034806b009a 0x12a4626408d838e 0x2404117862b038f 0x17f439e87350d8a)) (q (w 0xae43e581690052 0x77e06187ef011a 0x77c18188af0681 0x17f40ba8737124e) (w 0xae43e5806f0fe6 0x1be06187ef011a 0x1cd448081c71581 0x12c02780290f9a))) (q (q (w 0x1a4035804d00da 0x23415c87cb02d2 0x1f6c2fe80c30fde 0x5a4037866b048e) (w 0x23c06187ef0112 0x12c02780290f9a 0x1a4035804d00da 0x12bc27184de8053)) (q (w 0x22c04780290fc6 0xa606187ef02d2 0x127c0b9896b18b5 0x5dc17c819f068e) (w 0x5e4117406f84c2 0x1cf436283a306fe 0x1f6c044808f0bfa 0x1f3c2c9808983d6))))) (q (q (q (q (w 0x2243e7408d8052 0x31c30840898052 0xcfc0b682e10846 0x18a43138303126a) (w 0x1cdc39a89271202 0x2242fe80c384c2 0x4dc03787f70fe6 0x1be04680290f9e)) (q (w 0x2c27984050ee9 0x112426883270852 0x23620284808113 0x57434b89b10665) (w 0x1fdc04684f30952 0xba422487f30112 0xc0c1708c8f05f2 0x5d4130868518a2))) (q (q (w 0x1bc3e982b70f96 0x5a603a80290f9e 0x5e625584af051d 0x782037c06f00e9) (w 0x67e03787d302d2 0x1f2a0e3c5750c35 0xa43e780f1033e 0x5a42ff873f1286)) (q (w 0x36402b84f281e3 0x9842d9800b02da 0x2a9421481eb01b6 0x46206cc5550896) (w 0x110c00540f181e2 0x1d40b985df0562 0x3c40de88bb00ce 0x98418285a50a16)))) (q (q (q (w 0x1d601487cf0a92 0x2c0c3fb83031259 0x5a403a87d7059a 0x3c40d1806f0fa6) (w 0x5a42ff87350d32 0x1cdc2e582d680eb 0x1bc27d81210bfe 0x5a407880750f9a)) (q (w 0x1a4035806d0096 0x249c457804d009e 0x4660b485ff0e6e 0x1fca0cfc2ed15cd) (w 0x73c3a0819f0232 0x23cc2c9806f082e 0x3c40d180750f9a 0x1ac036804b02d2))) (q (q (w 0x466026804f00d2 0xbac2098129065d 0x1f3c08c86550796 0x164c03781210052) (w 0x68c03a87cd11e6 0x1b4025816901e2 0x134027806900d6 0x2c0c39587f68233)) (q (w 0x164c08c87d7059a 0x1f4c03a87cd11e6 0x1a6407881a300de 0x1b402585ff0e6a) (w 0x134027806900d6 0x27cc335406f82d2 0x1b402585ff00de 0x134027806900d6)))))))) (q (q (q (q (q (q (q (w 0xe3c3f9406f82d2 0x1be01487cf00de 0x4bc3f74075850e 0xeec01a40f180de) (w 0x1f34045803f0fc6 0x134036804b009e 0x1f7c014806900d6 0x1bc3f780750e62)) (q (w 0x1154069845e806b 0x1ac42ab846d0086 0xeec37d87db0db6 0x1f3c045808f14ae) (w 0x12c02787cd0052 0x1a4035804d00da 0x1f7c01a87f70972 0x1fbc03a87cb0e62))) (q (q (w 0x1bd43f1403580de 0xa43e787cb006a 0x1fba01ac06f0fde 0x1f3a021c06f0c16) (w 0x1bc3f780290aa6 0x285c3ed40298086 0x1fdc25c802908ce 0x1f3403787ef007e)) (q (w 0x1b4025804f00ea 0xa6034806b009a 0x115c17085f70469 0x1be436d89270c26) (w 0x14bc26e87d30df6 0x23c01487e302f2 0x1fcc03787ef0116 0x1d408a803501e2)))) (q (q (q (w 0x2382014c06f0fde 0x184c42140358b06 0x52c14b839e8087 0x33448089390c56) (w 0x12e014867d08c2 0x13623d82c10c55 0x2ec2027c2670e75 0xc4017803309f6)) (q (w 0x1afc33e8b92805f 0xb401983710742 0xb402d87ae805b 0x1efa016c02f0f6e) (w 0x10da004c02d0012 0xbe556802d846e 0x26a2018c17503a9 0xe43b780e1013a))) (q (q (w 0x29244dd88210052 0x1dbc04e40338072 0x57426a405b8052 0x9141a0842914c2) (w 0x11a40ba8ba91372 0xbe414c861a80d3 0x16c39b406b8bd6 0x38403588210bfa)) (q (w 0x20b2019c0390066 0x67202dc2631616 0xad401c805b0a8e 0x93c626405b8066) (w 0x2bc4dd406d82ea 0x241404e84571066 0x1dcc07085fd0e6e 0xa401982b500b6))))) (q (q (q (q (w 0x168c01c806a8067 0x1dcc341405b8066 0xcc01486010e6e 0x2ea202dc05b1066) (w 0x11a40ba844b048a 0xc641018aba80d7 0x1ac005406f85d2 0x21da03ac4c3098e)) (q (w 0xb72045c8450e3e 0xa1407a86b3199e 0x241445e808f84e2 0x3132069c5ff0e6e) (w 0x2f4047407580ea 0x112c5d48069094a 0x323c03a81750072 0xba4069408f88d2))) (q (q (w 0x5d423480330072 0x17340ae834481a7 0x2c8a078c18d0846 0x7fc2e98265174e) (w 0x56c1f280df0732 0x23d405780f50182 0xe42a380f11532 0x1014032805b0066)) (q (w 0x5d423484f507ee 0xd6c0478445089e 0x1e206fc0d300d6 0xe4429b8539031e) (w 0xa04141820b09e2 0x1ee400a8c6e81e3 0x3d407885a506ba 0xee410e81cd09aa)))) (q (q (q (w 0x13d403280df0bae 0x101423481751996 0x1a4035844f07ee 0xd6c047844501a6) (w 0xa6c020406980ea 0x31ea020cb8306ca 0x2404309822519fa 0x180439b8735124e)) (q (w 0x1ae17082e905f2 0xefa000c0011071 0x1d6004814b155e 0x1d4047c7830139) (w 0x4743e840d38052 0x11ec49c88f503c6 0xc44069885d10ce 0x240437e862b0296))) (q (q (w 0x1cd439f89410dd2 0x2458286010e6e 0x24dc5dc883a81a7 0x1bf431583030446) (w 0x240c39a873f1202 0x80206fc5f90c02 0x34a078c5f907d2 0x34e58280e101be)) (q (w 0x244206fc03901e1 0x1ac06980df0462 0x1a402d803301c2 0x1a24369829c80d7) (w 0xd9410c83f10cbe 0x1bf4511835514be 0x21dc48289270cfa 0x31439b87350e7e)))))) (q (q (q (q (q (w 0x1e5c43e86011226 0x2832062c02910d2 0x34e17c85f90e5e 0x9cc13a82270385) (w 0x22f44dd828504e2 0x34c43b40df85f2 0x17fc39b890501be 0xe4070839d018a)) (q (w 0x26ec1318b1c818b 0x17fc39b88f5015e 0x12bc02540d38066 0x1bb443180cf01bf) (w 0x16c06280d30f16 0x1a42ff87350cfa 0x2c5c004803300d6 0x37a069c06b0bf2))) (q (q (w 0x9c39b89051246 0x180439a89010d32 0x297c66a40df8012 0x24e431e86130c1e) (w 0x1de406f88670f06 0x1cdc4938905004e 0x180439a86991202 0x1cbc06fc0090052)) (q (w 0x3d63008737120a 0x174c05780e515a5 0x3d406f826511ea 0xeac64640e584a6) (w 0x18a400584a90b26 0x2aec18183190c56 0x2bc11e82850d66 0x37c13288f50ba6)))) (q (q (q (w 0x3d42f385e90bd6 0x39430087351202 0x37c132884281cb 0x39417082e90c26) (w 0x3963008737124e 0x45617082e90085 0x18ac67480c70c1d 0x174c3598abb0606)) (q (w 0x2bc08a80f5050a 0x249c06f826511ea 0x180439a89010e6e 0xe406280d301ca) (w 0x1ac034805b0066 0x1ae174853080d3 0x20843c9804110cd 0x1cdc374890510ba))) (q (q (w 0x1cfc37e87350cfa 0x4c4020c0290012 0x1cdc49380430c26 0x4403c8ad28087) (w 0xcfc0b5825f0026 0x248418e806b0256 0x23a008c0b305d2 0x12a4000804109b6)) (q (w 0x96400585b30c72 0xd0419f815f02d6 0x1cdc3748927120a 0x10c170873f0dfa) (w 0x4e01480e10166 0x1060d481b11035 0x19a433a80b711e9 0xa72035c0290012))))) (q (q (q (q (w 0x1b4403580530246 0xd9406680410cd2 0xa7c0d18c7f18ea 0x1a641ce82651606) (w 0x1cfc37e87350cfa 0x2401484090c02 0x20ec25580008083 0xc9c00580411072)) (q (w 0x10c0098303064a 0x241449386e90022 0xe7403686010e6e 0x1a4059803901c2) (w 0x3c2000c03300b6 0x2cc00082f906b6 0x20c2000c03900d2 0x21ec420886d0872))) (q (q (w 0xce10388708027 0x802020c9611081 0x10e2fc82f3174a 0x10b202dc9d9104d) (w 0x235c30e406982ae 0x1ae2fb88e31442 0x1b6384816f0a3d 0x249c036800f0c1d)) (q (w 0x3c48f406d928e 0x2401489d6801f 0x31601487dc811f 0x197a063c0290cb9) (w 0xa433040d38052 0x396014866481bf 0x3c600480290c99 0x3d601480090cd1)))) (q (q (q (w 0x45600480290cd9 0x46600480291111 0x191a090c0090c7d 0x2432141238012) (w 0x4ae00486488253 0x1912001c0090005 0xa41b441578012 0x243e841698012)) (q (w 0x240148b6a82d7 0xa40048b1e82f3 0x240148b78831f 0x6a601487e4833f) (w 0x6c601480090a45 0x6f600480290fd1 0x70e00480291629 0x73600480291621))) (q (q (w 0x2dc20e7c0291901 0xa43ca41d58052 0xa458d41df8012 0x2464141e18012) (w 0x2421d41e38052 0xa435641ff8052 0x55600481548407 0x342103c0090eb9)) (q (w 0xa40d740d18052 0x82e0148690835f 0x2eea09fc029027d 0x7210ec0090052) (w 0x7e200ec0090052 0x5820fcc0290012 0x2401d41618012 0xa4004862c8077))))))) (q (q (q (q (q (q (w 0x2401480e88447 0x2401481fa81d3 0x276014809c83f7 0x8e00480290045) (w 0x12a014c0290499 0x24027404b8012 0x32c15982a28013 0x8960d48bb0809f)) (q (w 0x2ec437585e31781 0x6b406582b31432 0x3d4063422f870e 0x146c10b820a8463) (w 0x31a105c37111b6 0x1e7409f41218242 0x1d2c3ab847b08f2 0x9a4112413f8de2))) (q (q (w 0xc4418785e304ce 0x32c159804f0542 0x48c08a404f835a 0x1d637d8074842f) (w 0x210a082c1390209 0x216a09cc2651242 0x219469184ab0166 0x8d602089c0844b)) (q (w 0xab415581a301b9 0x8f6049860e81bb 0x462123cc2b05b1 0x16e42b9424d8d96) (w 0x9341e6424f8a16 0x9c461587d4849b 0x98e359857284a7 0x2f5a134c2790ce5)))) (q (q (q (w 0x9ce3af856f0a6a 0xa3213ac4530f21 0x2b5a13cc08300fe 0xc8c02a428184e2) (w 0x15aa02aca03007e 0x24ca141c635087a 0x18d421781dd02b6 0x232c42b41dd8652)) (q (w 0x2c143de8847142e 0x34b400b428789ae 0x9c42fb82e91586 0xa1c42a88d3002f) (w 0x1124107800a851f 0x61a107c5dd0886 0x61e2fb88cb1a5a 0x13ec25080710d81))) (q (q (w 0x205c465885700ba 0x200c2fb828f11a6 0x2ff442383711a5a 0x20a202ec28710aa) (w 0x205c0708167045e 0x232c42b803f11a6 0x1744c78551108e 0x2fc254815082cf)) (q (w 0x59c4018a1d142e 0x215c4c78551108e 0x4bc42e805d1196 0x2ef40348090817f) (w 0x216a034c03f1242 0x3a20a8c0bf0bfa 0x18ac0a58613057e 0x12a449c80ed0eda))))) (q (q (q (q (w 0x24044938175137a 0x296442341678cfa 0x24141488167045f 0xdc44cb815082cf) (w 0x4147c847050f 0x54439b873502ce 0x217405f885b10be 0x42e085873482a3)) (q (w 0x59e4248a7510c1 0x354385829312c5 0x18cc2d980048527 0x2cc05f42978c6e) (w 0x218425784ab010e 0xdc44848b4a8533 0x2c1446581b48537 0x2a1414b8298836b))) (q (q (w 0x6d214bc0870952 0x20ca0dac2970c46 0x299c0d68593142a 0x21bc27d87a10a56) (w 0x4c42a985451042 0x263c01f88510166 0x72e0bf81ca8263 0x2822098c5510261)) (q (w 0x4c44c741398272 0x61611f81848263 0x8fe20780f51a75 0x23bc355801704fd) (w 0x234c098887d0a0a 0x285c465886e802f 0x11ac0988ce910a2 0x21ba00bc94f002e)))) (q (q (q (w 0x21f435588cb0912 0x1c2447788510262 0x1c437189d084ff 0x5c0b785f709f6) (w 0x17443e885110de 0x29a02ec13111de 0x9fc02e80ad0a16 0x21ba00bc01704de)) (q (w 0x23bc42888cb0e42 0x13fc28d4017802e 0xdac00e405d86d6 0x24143ab845508ae) (w 0x5a00ec6e30d62 0x67c31740178f7a 0x7c409040718252 0x158c13583c9078e))) (q (q (w 0x29e38989c10ac2 0x232c43081b5142d 0x452056c7bd1092 0x1b6c09f4115840e) (w 0x81e52c85c68263 0x212c27d80970229 0x12b40a58a590ef6 0x456056808715a2)) (q (w 0x3f42ba82e1149d 0x183c13fc613078a 0x1bc43a5847908f6 0x18ac1818207022a) (w 0x1e740b186270b26 0x45604380ad095a 0x11ec307827f0479 0x1b6c35c874b08f2)))))) (q (q (q (q (q (w 0x164c0b181150dae 0x18ac313879d0606 0x4560568087095a 0x13ec357837905cd) (w 0x29643bd884b01ca 0x11ec1f5811f0432 0x1ba4307861308f2 0x1d5c3aa86db124e)) (q (w 0x2b404384ad022a 0x11ec0a1811881cb 0x1ae4069862b0296 0xe142be857f1202) (w 0x16436b86db155e 0x209c416811709f6 0x12b446580e50ee6 0x2b404388ef017e))) (q (q (w 0xb843c640598f7a 0x1642fb8a3719f2 0x115428b860e81cb 0x1d5436d892712fe) (w 0x2884181862b0eae 0x57c23980e50396 0x2a84137821309b6 0x151439880bf095a)) (q (w 0x21c02c85f70c0e 0x7742af4059815a 0x18dc5cf8486815b 0x456191860901cb) (w 0x1543b1411780b2 0x17dc4e08aa11532 0x2b40b186130586 0x1b6c35c874b08f6)))) (q (q (q (w 0x2cc05f8a590dae 0x25e202ac1b500b2 0x8ec5b38b8302aa 0x1d2c3a281090d72) (w 0x1b8c22f83890c26 0x2b40b184fb124a 0x6d402c80b3017e 0x1543bd884b01c2)) (q (w 0x262a02ac11708da 0xd04130825901de 0x1541708323067e 0xc3202ac11700b2) (w 0x154238832301ca 0x11c202ac059022e 0xc8c08a80e5169e 0x162077c05900aa))) (q (q (w 0x14d41984109937e 0x18c421680e50c0e 0x15407781090c6a 0x15602c832300b2) (w 0x212a072c3e90f91 0xb3c33140ef9526 0x17bc289821b18ce 0x15ac2b7897309f2)) (q (w 0x57426980ef0aea 0x169c23c8635078a 0x1b5c43586b90ec6 0x2fc4258a5913ca) (w 0x1640da85f70166 0x1a463340ef9196 0x15bc4b985130436 0x109c2d386350ad6))))) (q (q (q (q (w 0x2ec14541098ec6 0x17bc2898511044e 0x2bc52340bb8bee 0x2ec13a87c504a6) (w 0x4242ba8add0b0a 0x169c31a815d09a6 0x234c2fb80b30ec6 0x1a402c40bb80b2)) (q (w 0x2d9c5c181b080d3 0x1a3440a88c908ae 0xe1c38086d70ce2 0x28ec12e89c10bca) (w 0x58a084c09304ca 0x24c02d810900d2 0x2fc07780bb1532 0x6d402c88d30166))) (q (q (w 0x1563de80551196 0x3fc05b812b0cf1 0x16e5fe805480b3 0x212a034c3091889) (w 0x2c405a88150362 0xac1b5837306e2 0x1d2c38286db08aa 0x87205bc60f148e)) (q (w 0x2d4337882704ce 0x145c1b8857f0162 0x76422b84550056 0xae02d87050db6) (w 0x2da05dc4eb020d 0x96405d85dd0aea 0x34b4469805b129e 0x305a077c0551196)))) (q (q (q (w 0x8f4083c7451202 0x1fc07785930846 0x1cc405f803f010e 0x28a03fc0551196) (w 0x9bc0e588e300d6 0x234c46585f7030e 0x1754279406b9a5a 0x4d402683470952)) (q (w 0xfd40cc816302e6 0x294170803f010e 0xc0c53d85dc8147 0x19412f847f0176) (w 0x58c25c804c8177 0x1e1405181a11586 0x1d5c30982e10176 0x24c01586f10e96))) (q (q (w 0x253c03580b70aea 0xfc043807f131e 0x34b446985f700b6 0x1544658731017e) (w 0xfe49d8aea8057 0x143c28680791395 0x15609186cc809b 0x11fa02dc26118a1)) (q (w 0x1ae2248443195e 0x1bf439a89010c3d 0xf1c23c407f8e7e 0x20e415b827a8147) (w 0xc5c1a040b79006 0x10c205dc17505d2 0x2cc41d7806707aa 0x3be56e84230bae))))))))) (q (q (q (q (q (q (q (q (w 0x24640a781730235 0x110c224820d191e 0x4b40c080188213 0x9c410080431a1e) (w 0x18ca00cc5f905e6 0x160c2d380438506 0x15bc167861a822b 0x231408a84270bce)) (q (w 0xcac00585b30b06 0x1ba438e4115865a 0x73a08bc4f9124e 0x183c309815707de) (w 0x1d2c3ab8aaf09b2 0x276c11e411b8df6 0x17042e182548257 0x9b405340eb81d6))) (q (q (w 0x53c11b40a79412 0x98419f89191866 0x250403f8074826b 0x1fc5a880e880eb) (w 0x5a0a1c73f0dfa 0x18f411840178056 0xae30087351272 0x1d1a0a7c51908a9)) (q (w 0x29dc05f885b0a32 0xa120abc0bf10b6 0x49410141818676 0x13ec3798222824b) (w 0x8fc69b8222830f 0x217c3ec86f300fe 0x20a4128865710ae 0x211c01c8803056e)))) (q (q (q (w 0x184c22a851706e2 0x1cf445f89050efe 0x1cfc37e87351202 0x1cdc49389ef10b2) (w 0x215405f885b0bfa 0x249c307857d0afe 0x2fc42d85fd0e6e 0x31c11d81548343)) (q (w 0x1cd43bf8839171a 0xdac493857d0afe 0x241422a89dd0a2e 0x2fc42d85fd0e6e) (w 0x217c582854e818f 0x200c2fe80c70022 0x21540d088170572 0x26ca063c0bf10b6))) (q (q (w 0x4dc0a84155862e 0x54630680c71006 0x8ba061c5930185 0x1cdc48280c303d6) (w 0x31c05f885b0bfa 0x4dc0d0c85f102e 0x2fc42d81510572 0x2240d04151818e)) (q (w 0x1a141308919191e 0xad4401881702ea 0x216c0a88829056e 0x15b2044c0c7017e) (w 0x183c42c85750846 0x2ab40c886b3066e 0x2bc0a382850bce 0x249c482826f08ae))))) (q (q (q (q (w 0x216c04486010e6e 0x1cdc49388af017e 0x2fc42d80890c02 0x1dfc08d8854818f) (w 0x216c04486011282 0x2dc42d4147817e 0x217205bc699017e 0x15d448f415186b6)) (q (w 0x216c0a880890343 0x13c42b41b1817e 0x1dfc0d885d70a8e 0x112c13088170d32) (w 0x1cd414880011006 0x216c0a880890bfe 0x15f4069404f817e 0x13e027828e8363))) (q (q (w 0x323c30884491449 0x2cac42c41b585c2 0x6842ee41d990ae 0x2fc42d81510112) (w 0x57c3c080e683bb 0x247c2ba820f06f6 0x11c0848817007a 0x2dc0ee844b108e)) (q (w 0x13c0da8c511006 0x1cd439f89271286 0x2fc42d85ff0e6e 0xf614881510112) (w 0x13e211823703b1 0x13c05bc16d0681 0x1cf445f80c3102e 0x18a418180890bfe)))) (q (q (q (w 0xba405f885b02a2 0xf42c9888f1072 0x22405f885b121a 0x174011403d82a2) (w 0x1dfc0ab8193029e 0x8e04480bf10b6 0xac0f18b7301d1 0x18f401181db1892)) (q (w 0xa1c630893914be 0x24144a3877f0a4a 0x1cf44988737124e 0x17fc39a867d1202) (w 0x205c05f885b0112 0xf441480c71006 0x297c015402382a2 0x2fc42d877f18c2))) (q (q (w 0x251c5bb81ab0112 0x22fc39b8927120a 0x17fc39a867d0e7a 0x205c05f885b0112) (w 0xf441480c71006 0x8e011885702a2 0x5cc5f38add10b1 0x26cc48c88570606)) (q (w 0x17742ef81b50a92 0x240401182610186 0x17fc39b8735124e 0x216c01e882900d6) (w 0x8e0a88089017e 0xf6011801f10bd 0x1cdc4a3809313f9 0x2fc42d80890bfe)))))) (q (q (q (q (q (w 0x211c0a884fb007a 0xf6011885f01b2 0x217c01e80eb10ad 0x904007403d8046) (w 0x54404480bf10b6 0x20e2007c02310be 0x13e181831d1606 0x2b842c98cef10b1)) (q (w 0x1d44401405d8c72 0x16d412c81b518a2 0x13c02e84a90852 0x249c45f86990cfa) (w 0x17fc39b873d0e6a 0x205c0078857035a 0x217c09b8829007a 0x22405f885b0046))) (q (q (w 0xc641d4400f82a2 0x574217800a8047 0x19640ff403d8492 0x1761c3804f81ea) (w 0x30e0a2814908c1 0x249c063cb730445 0x39e5c68acf012e 0x662fc80191539)) (q (w 0x156c00c8c4b1071 0x2fc42d800f09fa 0x71c52140199052 0x17e400c81770322) (w 0x2fc42d84fd05f2 0x6411e885c8033 0x156c2fe8737124e 0x4a200cc0bf10b6)))) (q (q (q (w 0xd442c40998132 0x64153414f8032 0x2c140a341518522 0x3c0a8885f028f) (w 0x51a0a8c14f10ba 0x217c0a7885d001e 0x70464b87e0801f 0x21642d2800f1842)) (q (w 0x10240d741478032 0xc0c00284a904ba 0x20e431a863304ca 0x21643bf80950b4e) (w 0x1cd434c88290032 0x216c04481510c02 0x215c0a7885d017e 0x3a2007c00f028e))) (q (q (w 0x172456540198466 0x18d42168adf080e 0x226176831d0c6e 0x52c076893901d1) (w 0x169c08a8634817f 0x51e10e8a76822b 0x4820a7ca5b0c1d 0x21ea090c3c9078e)) (q (w 0x58c4204087810e 0x55e502846082a3 0x31ba00bc12f002d 0x17bc026412f8a22) (w 0x57e059800e809b 0x21cc08180ff0241 0x58e00b878f1082 0x115422b80b50439))))) (q (q (q (q (w 0x5de0788724816b 0x2cc007822508f1 0x2f7c43341af802e 0x5c50e884e836b) (w 0x20c44f58840838f 0x282414941d9802e 0x76e27d8883070e 0x2a140e08c970519)) (q (w 0x28220e0c01f0b4e 0x249c08b86130586 0x4e208bc6e908f6 0x45c437883309f6) (w 0x1cdc374847b01fa 0x2854059800f0bfa 0x20ca08bc1c10b4e 0x45a09cc86f0b6e))) (q (q (w 0x45e059800f0956 0x2abc309857d039d 0x1cdc4a089270c9e 0x1ddc42184ab0bfa) (w 0x2ce059800f022e 0x218441585b71075 0x169c50a81c10166 0x31a2059c095003e)) (q (w 0x10a08bc63507ee 0x160c00f85a70bce 0xbec08b890e8087 0x160c0218c530c36) (w 0x10e00f85a7022a 0xf143b182790319 0x1042f2868d035e 0x13ec2d38a15003e)))) (q (q (q (w 0x10c05981c110da 0x87c0054115802e 0x110411587630ade 0x27dc0d7884f078a) (w 0x179459886e30d1a 0x25402081151412 0x7c11285a7142a 0x2cc0e0886d09f6)) (q (w 0x270a00fc0170086 0x24404ac0170082 0x21b427d801f0aea 0x2cc43c8a150382) (w 0x7e00b80430b4e 0x27c2f2868d08f5 0x193a021c4610142 0x342048c7370172))) (q (q (w 0x5c436409f8296 0x2ce00b880a8143 0x213a05cc01708e9 0x5c43c4115802e) (w 0x73e00b8830822f 0x1e3a0eec01710e5 0x5c43241ff802e 0x80e00b881e8403)) (q (w 0x2732103c01715d1 0x5c2584213802e 0x87e00b82208437 0x4a110c01716a5) (w 0x5c0144013802e 0x10600b80408053 0x892115c0170469 0x5c5b44225802e))))))) (q (q (q (q (q (q (w 0x8be249800e802f 0x3a11ac48f001d 0xf459742418916 0x9464ea8150807b) (w 0x60a129c9ad03fd 0x15c09941838b5e 0x22607d80888267 0x45a12ac31f1735)) (q (w 0x8410e425d8bfa 0x99e09b8656843b 0xba028c05103f5 0x4e408b402f8a8e) (w 0x2361fe808c8273 0x3a03ec07d001d 0xf8400741fb87b6 0x9fe1e9800e84eb))) (q (q (w 0x3a141c3df001d 0x12640074287892a 0xa36261800e8517 0x3a147c4c7001d) (w 0x44400742938936 0x436086800e8223 0x3a14bc49d001d 0x123400741138226)) (q (w 0x3e248800e8533 0x128a14ec47707c5 0x11dc252429f88ee 0xa8e2f789ca8543) (w 0x4d2153c4af0a9d 0x12e400e41358a92 0x143c0e286ee803b 0xaae28189848553)))) (q (q (q (w 0x29e39b80a70e69 0x9bc5b78c910099 0x872157c50f0a1a 0x9ac0f042b18162) (w 0x7863748a0908f6 0xb061c4836b1159 0x1ba40f083c908f1 0x84e144821283c3)) (q (w 0x404118c0ff0461 0x9043b3800e8513 0xb2e0208b428593 0x186c30c8293121d) (w 0x104c16c84e4859b 0xa4e1498066859f 0x8e419f8ac50411 0x4f618b82d7027a))) (q (q (w 0x46a0dcc1b90dad 0x27c2304209895a 0xa5c149409f844a 0x110c14684f28527) (w 0xa3c0b6821e852f 0xb6e0b6823685b3 0xb76143828b00cd 0x18603280610541)) (q (w 0x6e607f81b908a9 0x1cd448084ad00e9 0xb7e4b884f280eb 0xb9e141828d0481) (w 0x8a2176c2830ad5 0x16e4176405580aa 0x14442b542ed8a16 0xf2c08942f184ea))))) (q (q (q (q (w 0x15c2089c10d05e2 0x155402342f183f6 0xd1a0f2c1e503ce 0x323c12f8587052a) (w 0xb420f3c28705ba 0x303a14ac1730672 0xa7217cc5e70a26 0x541e588d500c6)) (q (w 0x109c5d284f2853b 0x2354102812705d6 0x110c00a827d0796 0x45410d81d6802b) (w 0x902093c21303ba 0xb2c0a841d78506 0x23c2b1427d839e 0x199c33787190de2))) (q (q (w 0xb2e2ad821303fe 0x93a0dbc1b704d1 0x2f143ff424f910a 0x44c088842284d3) (w 0x14441ec856a8227 0xbee54c888285d7 0x6660cc80a51125 0x1ca20bbc1770b41)) (q (w 0x2a067c4c1019e 0x8ec04c4305851e 0x19f43878461099a 0xc361b582168133) (w 0xa6200cc1490031 0x78a0a4c111051e 0x1ba423d41e38ef2 0x283439b82c70533)))) (q (q (q (w 0x1d5c03842c78c0a 0x55c358826b04da 0xe2406e80c117ca 0x165425c80850716) (w 0x2161798ada80e3 0x37655982ff0525 0x137a17fc1950a39 0x3440b0823f01c6)) (q (w 0x3a4136826b0132 0x117c5048b0d0232 0x19f448280ed16b2 0x1e8a071c9010296) (w 0x1bf439b890514b2 0x15ec17f41618e7e 0x1b342b242ff89fa 0x6a409181f30b2e))) (q (q (w 0x1a640f143118712 0x2f3400443139202 0x2e641a6824c8013 0x3422a84790296) (w 0x1ba448081cd0dfa 0x1cd439f807f120a 0xb3a006c4ad0e6e 0x2144b58d0f025a)) (q (w 0x2acc2fc82f304e2 0x29c2cb81a8810b 0x47408084110af6 0x9b422f81e106e2) (w 0x115422b847b08f2 0x282433e823b161a 0x1cdc39a89050dd2 0x19dc2b140a789fa)))))) (q (q (q (q (q (w 0x3360668be4839b 0x9b4094836b1225 0x2f944c4862e83c3 0x344428a424d8972) (w 0xbce13a822e859f 0x1acc1fc824f044d 0x32bc0fb42278a16 0x67a113c22703ef)) (q (w 0x5aa04cc9390132 0x136426d823f00a6 0xa4c4e4405396a2 0x8fe166858f12d6) (w 0x93e0b683210689 0x22d20abc4b902ad 0x20fa149c2210436 0xb2a166c82f1206))) (q (q (w 0xb2e05080170a06 0x23841808405053d 0x37613780dd1566 0x3dc04d83c9042d) (w 0x50c23d847900fe 0x247439b86e911ea 0x240431385990296 0x26e25686010e6a)) (q (w 0x5820a1c2cb03b9 0x1fc2cc81df0da2 0x12b42fe8abf099e 0x21203fc82b105e) (w 0x1c7c41d4085806a 0x1ddc04d416190c6 0x584256879d059a 0xad430287351202)))) (q (q (q (w 0x22c41a407f80fe 0x12b4215407f80fe 0x208c40e88111026 0x8fc1c7807f1032) (w 0x37404280350bf2 0x96c053860480ff 0x22e3b9882f104a 0xf5a04dc36104d1)) (q (w 0xbec49683030e3e 0x22c0b0809b04ca 0x23844b583e915fa 0x8fc01a808500fe) (w 0x1fe1c780dd0bf2 0x204c3fd84fd0365 0x22c03f8819103a 0x23844b583e915fa))) (q (q (w 0xe3c11f8035010a 0x5f203fc5f901ba 0x40401481bd034a 0x11e423d83c90206) (w 0x1bc40518b83011e 0x19bc333859b0b32 0x12b4020815104fa 0x7fc2fc823f010a)) (q (w 0xe3c10180dd039e 0x774043807f0402 0x762042c07f0442 0x2244b5822507d2) (w 0xe3c110808511c2 0xd403f85f901ba 0x12e41638aec806b 0x8c05b800a80ff))))) (q (q (q (q (w 0xd61ad8034810b 0x44416c8ba305b9 0x2ac14b83048113 0x96403382dd02e6) (w 0x112c55c82d5074e 0x22e2d2850b0a8e 0xaa047c09d0e6d 0x1cd433e890101da)) (q (w 0x188436f402b8c02 0x23c2fe409b9476 0x43456e8112811f 0x29e129808e8147) (w 0x1ed45f382330351 0x24e407140b78f36 0xd4506887481bb 0x1e4c674804a8207))) (q (q (w 0x219c43e890115a2 0x1084319404b806a 0x16b4130893d0bbe 0x9c0f1410d8a92) (w 0x169461940278612 0x4462a485750126 0x24e4076814b02ed 0x19f448084b9182e)) (q (w 0x219c0d9880c8227 0xd420b0c0350e12 0x2b343678129079e 0x3b40d480f10232) (w 0x63c5f840f184da 0x13ec3798cdd0446 0x1472094c92716e6 0x5de2bf8611042a)))) (q (q (q (w 0x6c20bec4a9045d 0xd442141a58afe 0x6c601a88208353 0x21420d9c035094d) (w 0xd443e41df806a 0x7fe01a886683c7 0x203210ac03510dd 0xd408b4217806a)) (q (w 0x88e01a8832822f 0x1e4a117c03510e9 0xd42c84233806a 0x96e01a8cfc847f) (w 0x33b212ec03504b9 0xd46744269806a 0xb1e01a86e0853f 0x1c22165c0351151))) (q (q (w 0xd40b742cd806a 0x1de01a807682df 0x1e82036c03500d9 0xd40da42fb806a) (w 0x4e601a8138836b 0x182150c0350541 0xc5c4554035806a 0x20c2d4820e80c3)) (q (w 0x2b0400c87b4841f 0xa9c0d4401997ce 0x9a44c6822e8603 0x20da18cc21503be) (w 0x1ec218fc83d0782 0x15c2648429000a 0x11a40188c4d0e36 0x61a002c1750896)))))))) (q (q (q (q (q (q (w 0xc964938b8d159e 0x20da193cb8d0251 0x77a194cd1111ce 0xcae14f821511ce) (w 0x2a196c4c11669 0xaa0a4c14905ce 0x4a443442e794be 0x206400d882a8253)) (q (w 0x6e4938b73064a 0xc962ba84f70125 0x2d2197c06b049e 0x2c622b823b0162) (w 0x496309812508ad 0x4240f385bf0649 0xb9a198c09304c2 0x22fc48081770fb2))) (q (q (w 0x1cd44a38905124e 0x13ec2ff87370e7a 0xb9e41e8777108a 0x32bc31584a903ad) (w 0xcb40c341d78606 0x2e340154335971a 0x1cf445f82e70fb2 0x5dc4be87351202)) (q (w 0x1cdc4a384fb124e 0x9b40a343378bfe 0x5dc11d89c1171a 0x1cd44a3892712fa) (w 0xb9c27d85ff0e6e 0x5b4077800a828f 0x13b427982070156 0x12a4435806b03ce)))) (q (q (q (w 0x18ac314822d0b36 0x2e340c7802b15da 0x249c480893916e6 0xa9c39b873510c2) (w 0x1e1c43886010c7a 0xca015c2e7028e 0x226c13d403399ce 0x13f418940ab8c0a)) (q (w 0xc2430088830e6a 0x20f441680cf04ca 0x2fe2067c02b066e 0x21c4422883509f6) (w 0x3c2015c02b019e 0x29ac1f680b7061a 0x22fc162826d01da 0x240433e823b09f6))) (q (q (w 0x1cdc39e87351412 0x78c0d482330c06 0xae015821509f6 0xa2c23f8297195d) (w 0x8d2031c06302e6 0x2de040828d0e0e 0x247a067c2e50c29 0x3be00f80938126)) (q (w 0xd8434e40f18056 0x44b489bf0182 0x99c0b08222828f 0x88a0b0c01f02be) (w 0x5840d8814d0e3e 0x51e0a3801f045e 0x7fc0af810b0c05 0xac0d4814703be))))) (q (q (q (q (w 0x8ba085c0f1042a 0x88c132801f0ee2 0xac0d4810b026e 0x76a015c0f1042a) (w 0x248c04e40f184ca 0xabc017409d920a 0xb3c422402f84de 0x20144cd87fc8217)) (q (w 0xdc1254147901e 0x2cec0c1802d0722 0x151c13782a90a16 0x249c0a6c23d005b) (w 0x20aa0b0c6010e6e 0x20d2055c0ab054e 0x180439b80ab13f6 0x240433e810b028e))) (q (q (w 0x58400086010e6a 0x317a055c0ef0056 0x2462077c5a513fe 0x25d2085c1eb05b6) (w 0x97c033800b0806 0xd4c55c823f04b2 0x8f20a3c547046e 0x180439b892701de)) (q (w 0x1cda055c02b0156 0x38404ec5ff013a 0xdc0ad82f281df 0x10d40e2800b00fa) (w 0x32bc1258a211a5e 0xeca0adc26f05da 0x8720b0c07d0336 0x8f20c1c23b04da)))) (q (q (q (w 0x7da0c7c737124e 0x66e137815b05da 0x1ad2013c265004d 0x249c0edc9ff0b4a) (w 0x8b601586010e6e 0x66c1cb81850a85 0x1694285856b0ada 0x684055802b045a)) (q (w 0x24140898306830b 0x149430187370e6a 0x7040c2855b0156 0xa943d640ab8056) (w 0xa3c1468170830b 0x5c6137806b040e 0x3cc10380bd1715 0xd040058159051e))) (q (q (w 0x5d412c825f052e 0x2ac049415998a2 0x2ae075810c8127 0xb3414f80dd12b5) (w 0x78c1198291005a 0x88a06ec90103fe 0x1bf406e810d8096 0x180439b87350e7e)) (q (w 0x67c59e811881bb 0x240449c832d03c2 0x1804441873504d6 0x374045822f059a) (w 0x8ba06ec1e30466 0x2bb20cfc02d00fe 0xac06e819f04b6 0x37604981e30352)))))) (q (q (q (q (q (w 0x8cc14f809912b5 0x2660ff890103c6 0x67e0ef86010e6a 0x1b422d8c8f00e5) (w 0x24140b881e7050e 0x88c4a2802680db 0x78c292819f00da 0x1a64480873702de)) (q (w 0x44a013c6010e6a 0x180439a852500fe 0x6a401580dd004e 0x2692013c09303c6) (w 0x5bc5e7406d853e 0x1fe2ff873700e7 0xc8c4b48a531955 0x3762ff87350cfa))) (q (q (w 0x88c132801f0205 0x6a4015802701ba 0x22f407940278126 0x4a4430402b82ea) (w 0x206415c88048127 0x31e04b80c681bb 0x249c5c688070ed6 0x1dcc06340f3959e)) (q (w 0x2b3c07982b7105a 0x2012063c927171a 0x2404063882b056e 0x1cdc39e8735117e) (w 0x34a063c5fd071a 0x2e340b2814f16e6 0x1bf44be8301159e 0x1cfc4a389271202)))) (q (q (q (w 0x17f434587370e6a 0x38415d86a50d4e 0x40e0e88291004e 0x246a094c3010bf9) (w 0x5960eb800f086a 0x6cc096817d0235 0x24044a08165025b 0x1cdc48289230e6a)) (q (w 0x6dc12b824a82cb 0x4bc0b8c26f04aa 0xa0c0b8412f836e 0x5960b0816504ea) (w 0x95409785a90319 0x1942c281fb04de 0x40c2fe818f02ca 0x1a941b780d28207))) (q (q (w 0x38401c82bb10a6 0x115a069c79703a2 0x203c22a823b0562 0x249c5c6817701a6) (w 0x1cdc39a8947120a 0x21c442284fb0bfa 0x34e14880270206 0x22fc4808b730669)) (q (w 0x1cdc39e8735124e 0x21a441d87830bfa 0x72a069c0d310c2 0x9041428a2104f2) (w 0x323c09682c903ae 0x17b42f480e48207 0x9bc55684230206 0x92c5bf8b6e81cb))))) (q (w 0xa0c081ccaf0a0e 0x40a072c0e504ea 0x108c175818d0106 0x1614032826f155a) (w 0x25040c780e503f6 0x1cd4480894712fa 0x19606985fd0e6e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,110513133658233),(1,1842008533760098308),(2,1148541613527736423),(3,124828527693253172456595547),(4,1788115972734214148),(5,13825851550),(6,1697926885621375067),(7,990907380299677786),(8,140200283275417),(9,9371981919625543614558),(10,8781708648707129827491),(11,1053968765165699183),(12,945894393560840975846505660470),(13,38094646352605438214034526616330175612584246861828),(14,23019380827),(15,2089195),(17,13825990843),(18,25502392397),(19,12483239992),(20,36270652577777240387076114),(21,1531347578632978568),(22,129208120058039),(23,127007083389081),(24,123709823721625),(25,945862965290087241465245720678),(26,14832476251),(27,873798943896756375),(28,13490266265),(29,12581251484148577001496),(30,1103509467558568127),(31,572025879401291838),(32,102266796179507),(33,1540284954939449363),(34,11275534473),(35,13423018121),(36,13423149193),(37,1860126299114143799),(38,127008828096665),(39,6652868058062037714464774922944536),(40,2877989338365145849879),(41,7748752016769568874154105403326488),(42,222852783892173330467636002820),(43,15906611389),(44,1845862699850398018298664615821316),(45,123707675975833),(46,6652885394662938379005990774489112),(47,8389599292),(48,103366643867818),(49,123707340333146),(50,345765104640272615436724445111826464383066),(51,13691617436),(52,38387010600346091400871961),(53,15101206711),(54,9371954865588294066238),(55,15772115119),(56,3712121702509584122881105010843652),(57,27986034812),(58,13909417057455665012760),(59,128654135631929),(60,106663500783765),(61,127005875388585),(62,14161297498),(63,109959485268024),(66,1013423178474021038),(67,17046683768),(68,68009087958341898231545946),(69,1058472921126215770),(70,66800715491481844613365820),(71,68727597105156),(72,113945870626103323007746052),(73,4650225384838395231916804662272147375930966020),(74,6863008519279665315938),(75,1720444883556900943),(76,124830962830074401113317435),(77,70125667467947564648349746),(78,68727597367320),(79,63477573937449707224634792869485543442),(80,15436021862),(81,129205166891098),(82,10403119253),(83,8389599256),(84,123708883976353),(85,140203236327593),(86,17114292407),(88,15238541861195941617668),(89,10201530392),(90,12543984147199474941956),(91,557139516236361804215219355738),(92,14564262040),(93,123707608981657),(95,1022653937483642259404145246262),(97,22951747615),(98,255039224581425708654999519236),(99,5152301559452156760486990441832505),(102,1540300897656430611),(103,1711436585125765149),(104,23576045938027306682605586),(105,5152301559452304474075358091485274),(106,53880767791126),(107,129757875921097),(108,140202833682601),(109,129757473218729),(110,8264898033330282037305),(111,1783467236833591300),(113,4650267578852396295518912693344329098506715140),(115,69293758101699968216993410408581128196),(116,2877975834164675854366),(117,17114652897),(118,210029673177119),(119,84121029124152),(120,544992184660090935),(121,69293758047191921784555233158789292056),(122,213860246470686),(123,229255355490339),(124,13356212885382383886439),(125,17114603707),(130,10404679761800655495186),(131,209465488818267),(132,123709085261960),(133,1040455222471131305),(134,1860126299114619004),(135,25703718962),(136,127004935430253),(137,1860056472206753883),(138,13422755912),(139,1015928),(140,215509513912350),(141,15495837047794686476292),(144,264946674236677399775751061508),(145,1787965338231652356),(146,114860497212351632848027652),(147,15705112696),(148,837739357800243258),(149,15704498297),(152,103065612158143495944986628),(153,15906611390),(154,129757875765417),(155,17114603703),(156,126456052023355),(157,1878054924911566887),(158,1053945679448563890),(159,126941897095532422145433604),(161,579425456306199288191000207410),(163,8634116681718541041800),(164,71032693928100012605423706),(165,210015244501039),(166,1711494865484177533),(167,14021110831814080569376),(168,12483231802),(169,17114652859),(170,103366643867817),(171,572011034853130262),(172,68010194821538613115813978),(173,8707921675709215604826),(175,2089050),(176,116009819373658),(177,579412157863798495400436187163),(179,13208904707849059156064),(180,6896212397791966855650553534496772),(181,2877899259225504448536),(183,13422788677),(188,63477776521376307552870550120683503620),(189,1878197864107655203),(192,97317786230932),(193,15237321385697394130972),(194,13135225823442836111485),(195,69293758047160790948467845551450456068),(196,195720318378057),(197,495452590436851762),(198,71939794188730202393526444),(203,1315075283132653602),(204,71637488735172819424575637),(205,1062978720179347546),(206,1044962120633311400),(210,1769983380348436484),(211,1612349146650714147),(212,12483264570),(213,1612358492499599401),(215,1558385673836101706),(216,11275305000),(218,1540354226185265174),(220,423388397315776541),(221,22818554020),(222,2804202359321729925138),(223,1540300897656430617),(225,8376907545761727842981900785770500),(227,109959216726119),(228,819750800968704162),(230,4058770143806306533418),(231,12214796342),(234,14130777986340582334468),(236,6863008534123072208990),(237,1711497066520584317),(238,15704457322),(239,13422788680),(241,17046683772),(242,792726454291169432),(243,129207717568602),(244,4685882854727601168409),(245,130856984846505),(246,127554960040072),(251,1040444775902625945),(252,118488824206723604269195310),(253,129206375243866),(254,8670816494189718904986),(255,15033401440),(256,15033368672),(257,11275272232),(259,1013431976714698952),(260,15495837047794686451716),(261,881442929458005198112121126916),(262,13691764905),(263,8707921672412291621040),(264,114859537981652103437107245),(265,15704457325),(266,15436054630),(267,10201563160),(269,13422755909),(270,310772565826306066),(271,1013431976714305688),(272,15704457315),(273,12214829110),(274,15033368671),(275,71032915122378117446148249),(276,1486237360290619461),(277,1860088912900194402),(279,15704490090),(280,1845892415550198023570510305255428),(281,1015813),(282,999920077112557658),(283,16040911006),(284,103366643826863),(286,25503285373),(287,15906717853),(288,999920077649821786),(289,9371765736944067092537),(290,1013431426153308313),(291,918837140267589786),(293,13825925270),(294,115465034170400100385144923),(295,123707340488863),(296,837769597523804217),(297,5),(301,837769594772881471),(302,3080316),(305,8781708649256549941413),(307,140200014848152),(308,1053968765165731951),(313,4787230568707640663702781943931042),(315,8301791525877895577748),(317,11437553315291949621273),(318,56221765798946217657122910),(319,113813212455002),(320,12752216234),(322,12617810068),(323,123709890863194),(324,225328664007592532174134534148),(326,123710025097306),(327,123710024704090),(329,1053952272021422130),(330,8781708648707196969121),(332,229254483370010),(333,59378527141908),(334,8781708638260426989659),(335,139653010128991),(336,121509726355547),(337,127008828096660),(341,3948067154217409142839),(343,127008828219545),(352,6912983107),(355,1603407919503188004),(357,1612398626083758118),(358,15704490083),(360,1071985917890527388),(361,4058747620857481674793),(362,1071985919501541581),(364,1013430873108971610),(366,123709890592858),(367,68010194857552015227035710),(376,8707921672961913077850),(380,8670992135124942160040),(381,109959485120583),(382,69825901322313),(383,195720250761257),(386,1013432525530710106),(387,186934024011902),(392,4036580538902883295005060803573721250343829508),(394,11437247068867953737750),(396,13208922725546103660668),(399,69520614163210019166445626),(402,936845490120532077),(403,69293758101699968216993410408178475012),(404,67707225433788075404484666),(405,9371981940517472534649),(407,1013410533284487277),(408,68010268468874730323943514),(414,70126220951332925597876386),(421,139651399532665),(423,1486240109874995269),(428,22817251353),(435,113262516822174),(438,1531404198380904518),(449,188025011822665),(454,9371765728147974070329),(475,68726389317673),(481,115460680752311702836215902),(502,1720444883556589615),(506,1058449279075770522),(508,1062978719843999914),(509,3615841094063320653862),(511,130857454641328),(529,16040943774),(551,1013430876397707417),(569,12282355872),(575,15101165758),(587,15101206717),(603,188023401308239),(731,66527366176823),(744,196819964190787),(760,140200014921881),(762,109963646017594),(779,3416137),(807,27985420396),(819,28454961202),(823,28253634610),(829,22952861847),(830,3383639),(831,127005875265688),(834,123707810193561),(839,3219749),(842,69827109281854),(843,4686036004055584063548),(844,3383607),(852,3416379),(856,3449175),(857,11476992165),(860,3383643),(866,3481929),(869,3219787),(876,231453506150425),(877,3449173),(879,6577225778),(882,28253601814),(884,3416411),(889,14094924830806597451855),(894,3514721),(897,8523669583),(898,3449189),(902,127558181560496),(905,3383659),(906,3416427),(908,3481963),(916,66526762172438),(918,6912811058),(936,188022797033497),(944,17114652855),(964,1071984270166769859),(978,1071983718196240547),(980,1603407919570575428),(986,1612358492768493606),(992,1071983720075436230),(996,1071985919098699932),(1004,1720571878760570927),(1088,112161528709268),(1091,8389492804),(1096,12752216218),(1100,2809977),(1106,100609542119447),(1110,6308806724),(1113,3481957),(1114,59380205125682),(1115,195720318304323),(1119,3481959),(1123,103366643867802),(1124,195721459155021),(1127,1630371791967707210),(1132,195720318345252),(1138,563003286043983904),(1141,210562785402905),(1152,3383679),(1154,3416405),(1164,12617851040),(1168,17114292378),(1169,2785285),(1171,3416445),(1184,3449209),(1187,3416421),(1189,572023680512278584),(1197,210015244525630),(1203,196819964190790),(1204,17114259606),(1214,23892639749),(1217,190222021910554),(1219,210019539738721),(1229,1720444883153936439),(1234,69827109306430),(1237,15905824889),(1241,12752224425),(1248,27716763698),(1250,127557242020016),(1255,1067481769648562348),(1256,1540300898462031945),(1261,3121273),(1262,8389599340),(1264,8389484612),(1278,195720318304329),(1279,25503309949),(1284,27985199154),(1291,6912983113),(1299,441404444488687641),(1302,210022761488511),(1304,210015244181535),(1310,59380204978212),(1315,8389492756),(1324,2785353),(1328,1144028117624897718),(1331,495452590437023814),(1336,991305),(1339,991300),(1342,1616862092597116990),(1345,2941271),(1356,15705358435),(1359,59380205166642),(1366,100617260621977),(1371,196819964190758),(1372,1071984269764141232),(1382,188025011920966),(1383,1720444883153936415),(1385,846771299221258388),(1390,15906726044),(1401,127006143865001),(1406,819747501359702073),(1411,51683153625108),(1412,60480388128841),(1414,2785357),(1429,13208440772759499759657),(1432,130857723101357),(1433,4685968444563615367218),(1435,3448900),(1451,1896208963679797273),(1454,1013430876934611104),(1463,873798943896707223),(1465,208915598368813),(1467,1603350193733214249),(1478,208915598368797),(1491,20871659570),(1506,1540284404982013977),(1514,229254751510547),(1522,188025011920918),(1523,1720444883825385534),(1539,8523409182484178960520),(1546,8120975410),(1557,13691756731),(1572,195721459228708),(1574,123709957939353),(1576,123707676033177),(1583,1071986469190246601),(1599,127007486189734),(1607,1671357),(1609,1098990471211221145),(1612,6936750483220548788377),(1623,13825990839),(1626,1040455771018903721),(1675,129756332286127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457215 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3b45c68b73030d 0x249c03288611076 0x19f4480873d117e 0x1cdc4a3897d0e6a) (w 0x39c40d40658bfa 0x37409480f30572 0x22fc480897d00ca 0x1cf439a8947124e)) (q (w 0x34c01385fd0e6e 0x11540c18c1480cb 0x24144a384fb16ee 0x1cdc4938b8d0e6a) (w 0x211443888230bfa 0x24a032c0d300ca 0x20e493883b171a 0x21c41f784fb0121))) (q (q (w 0x12ac327820909b2 0x240437e897d0106 0x1cfc4a08947117e 0x17f439b873d0e6a) (w 0x82415c876e8107 0x19203ac94100ea 0xc2410840658106 0x53c15d817904ca)) (q (w 0x2b3c07a816b0d46 0x25f41948b8d07da 0x251c01380e10002 0x1bf439b86a9124e) (w 0x240401980970e7e 0xadc41240838e6a 0x24601380c70ffe 0x1f64518841b00b9)))) (q (q (q (w 0x20ac1e1884902ce 0x1b14070808310c2 0x1cd4480873d117e 0x20d202ec0010bfa) (w 0x17443888450b6e 0x17603281d10122 0x251c128897d0035 0x1a6439e88bf0e6e)) (q (w 0x17f439a89010066 0x19402e80270486 0x177c516833e8037 0x208c15c880e8067) (w 0x1844170803280bb 0x1cdc39a89271202 0x19619789dc8067 0x21da041c01b04c2))) (q (q (w 0x211441a88530556 0x345c56e869710e2 0x12a41478333064a 0x323c1438449040e) (w 0x16c18182e105ee 0x98400d80010d0a 0xa3c19240918106 0x36c02381090662)) (q (w 0x1472049c2610aea 0x79414a81911532 0x298419983670492 0xb8448c89b302da) (w 0x1cdc4a389270c22 0x98402385fd0212 0x6c04880930106 0x298412480a8818f))))) (q (q (q (q (w 0x2a6647820d1232 0x34e40382b71059 0x112c2aa80330bf9 0x2441c68093018e) (w 0x20c130801b004e 0x20d407888528067 0xc0c34a8871108a 0x20c00d80010d0a)) (q (w 0x25f419340918066 0x251c49388bf1202 0x17f439b873d0e6a 0x26ac06d4093863e) (w 0x2441c680d30126 0x6c01380830066 0x20e14683048067 0xb74647825f18a1))) (q (q (w 0x11cc04184f3050e 0x2b4a048c06b02ea 0x9fc11a80b7014a 0x87c16c833b0016) (w 0x97c04182dd00ce 0x2e048806304b2 0x196019801b00ca 0xb740ac8497040d)) (q (w 0x24e12c825f0106 0xc0c046844905bd 0x31441a282e1191e 0x40ba80490126) (w 0x9c0328afd0486 0xa1200dc0330036 0x2f41fc80658d66 0x11fc15082f9195e)))) (q (q (q (w 0x23601a826f191e 0x204a05bc0e1014d 0x23c15c881b064e 0x249c45f890112fa) (w 0x1cdc39e8735128e 0x2dc02e801b0bfa 0x256a00dc0270066 0x1bf404b829f01c6)) (q (w 0x1cdc39a873f1202 0x78c11981ff04ba 0x13ec00082910067 0x9ac02c408f842a) (w 0x282422b847b04da 0x2c1a02cc9050dd2 0x34413b8141015e 0x10c5f281ab0182))) (q (q (w 0x164371870b096e 0x313404884a90582 0x6c427d808f02ea 0x8cc00080390522) (w 0x10e07081e3042a 0x16600d81a90656 0x5bc27d81b90415 0x77c10a823303a2)) (q (w 0xb1c0e982ca811f 0x23c0d881df042a 0x1b1445f836d02f6 0x1b8c3738947120a) (w 0x24417d89d10972 0x10c0ef81e300b2 0x6c10a80270352 0x10e00d81a90272)))))) (q (q (q (q (q (w 0x85c27d82b70065 0x6c10a80270086 0x9b413580548067 0x1c54504851b0ac2) (w 0x22943174055928e 0x1c2c3aa8461156e 0xe2c1c480550dc6 0x15202cc4fb14ce)) (q (w 0xc4202ac947116e 0x9b413587010e26 0x7940c88a3d11b2 0x1c2c4b38ab70346) (w 0x16425f84c100aa 0x8bc038808f89f6 0x7ac2ba85930846 0x8cc019824f01b6))) (q (q (w 0x9bc13081e30352 0x6c427d82b70446 0x9c02182170572 0xb42038c01b042a) (w 0x241405a40978846 0x1c2c2bd826d04d6 0x9a418c808f0316 0x8cc0318097045e)) (q (w 0x85c0ef821509f6 0xbf4130824f00d6 0x88c03881df0066 0x85c15c82b70362) (w 0x8540d481e30086 0x85a00dc0270036 0x1ea019c1b10572 0x27fc0cd404384de)))) (q (q (q (w 0x1cdc03a8927047a 0x9c05b80dd0bfa 0x77a038c01b0086 0x17f401787350132) (w 0x9c03881a90066 0xd2a038c01b0086 0x10c038805d005e 0x27f2038c01b004e)) (q (w 0x1ca03ac077059a 0x2cc41394073805e 0x1d403dcadd07ba 0x1b7405e80791166) (w 0x1e942a1802b04ee 0x2f941bf80c10a76 0x12e403986e308be 0x1242d780a703be))) (q (q (w 0xabc0fb81750122 0x1ac13780e1005e 0x6c01380710086 0xdd41c88c068057) (w 0xc84125847f006e 0xde01681470102 0x29c2fa8b730161 0x1cd448289271246)) (q (w 0xcc01b85fd0e6e 0x10c015867f008a 0xae00d802700e2 0x1e41ca807b0f11) (w 0x1ac1568277017a 0x7dc2d781750086 0x12a4218403384de 0x2dbc230839507ba))))) (q (q (q (q (w 0x16bc03580330182 0xab2019c26f03ee 0xcc0e287a50cf6 0x1b7433e88b3030a) (w 0x7dc2d783070dae 0xac0f1805d005e 0x9c038804304de 0xadc10b402b8036)) (q (w 0xad411140338446 0x96c036405d8362 0x76c11e406d83c6 0x6c015806d13b6) (w 0x8dc0ae820680db 0x323c22483ff0e1a 0x152401c868500b6 0x41c16c407184c2))) (q (q (w 0x10142c982370c22 0x36c0f582e1191e 0x2d72039c1110216 0x2a4202816d0172) (w 0x4242ef85e1046e 0xe340198073008e 0x1524130806d00e2 0x6e015801b004e)) (q (w 0x6c57e80b700b9 0x77a00dc02b004e 0x9bc2f8402b94e2 0x22640da406d8036) (w 0x6c036826680e7 0x77c132872c80db 0x4ac0d482150446 0x1b400d801f0156)))) (q (q (q (w 0x7c09540758072 0x1d4036801b0066 0x1dc4ee406d804e 0x6c0368027003e) (w 0x4dc060807280eb 0x9c03a805d12d2 0x6e036801b02be 0x9ac161812108f9)) (q (w 0x6ea013c2e304da 0x28f44e081910dae 0x87459b86f080db 0x1b4136826b004e) (w 0x33c30a82e105c6 0x2b4053832a804f 0xba402d80e115e6 0xcfa036c01b0072))) (q (q (w 0x1ce13082e9063a 0x1804111804b0e69 0x16c0368073013a 0x1b600d82e901c2) (w 0x26940a2859f01d1 0x85438187291296 0xa4401780bb053e 0x440f182bd0002)) (q (w 0x231c11140018036 0x6c17480a30096 0x3bc000807e8097 0x2dc015400180da) (w 0x19f405f402b8072 0x9744d287351202 0x17415a80bb053e 0x4405b81e30362))))))) (q (q (q (q (q (q (w 0x6c15e80010056 0x241449381248003 0x30ac2c282f08057 0x28c10283f50a26) (w 0x5240fd824680bb 0x28c02e807d001e 0xaa007c2dd04e2 0x1cdc10c802107e2)) (q (w 0xaf42fe805f14ee 0x2b7410740218036 0x2464130808502e6 0x249c010860e8057) (w 0x192010c5fd0e6e 0x6c4638061014a 0x5414e405d8002 0x22042d783fe802b))) (q (q (w 0x8fc0cc8239010a 0x9c42a4813504c2 0x17e00d82e90002 0x6fa032c31b0111) (w 0xcc2ff87350cfa 0x12c39a406d8446 0x78c0ff825d001a 0x3a006c55b0042)) (q (w 0x12e13880a303fa 0x6c174815500b9 0x1bc174802a80eb 0x12c03a806c8057) (w 0x78c0008217001a 0x3600d802105d2 0x2adc5f3813b0031 0x1cd445f89010de6)))) (q (q (q (w 0xaf412e87370e7a 0x8427d81e30036 0x3411781e304d2 0x17200cc021042a) (w 0x17600d82e915e6 0x97439a8019021a 0x3dc05a406d8042 0x241400082170466)) (q (w 0x1cdc4a38bd505fe 0x88c01981b10c06 0x8bc000805d00be 0x640368021059a) (w 0xbbc025400d801a 0x3ec0ff400f801e 0x19f4111815f178a 0x2b401986030e6a))) (q (q (w 0x8410b801b001a 0x3608b80018002 0x18ac36c82bf11c9 0x8940ea811b0cde) (w 0x13ec04380390166 0x94c00682010142 0x89450b40198002 0x5440508019022a)) (q (w 0xd6404f40198002 0x1ac4136826b02d2 0x1c0c567814b0db6 0x8940ea811b0cde) (w 0xa4400c8203076e 0x80405084fb010e 0x34129800102a2 0x6411280128033))))) (q (q (q (q (w 0x3e416b40138002 0x2f9c3a683030e32 0x7741098017047a 0x400682710142) (w 0x28c4c388908033 0x4c0ea82e90032 0x3404380a10402 0x2a00cc2530002)) (q (w 0x79c16c809704c2 0x6e048806b00c6 0x2440a88261011d 0x233a010c2530002) (w 0x19bc45a8717069e 0x7e406286cb04da 0x1d540d587b50ba2 0x130425f80550e16))) (q (q (w 0x5c010820300b2 0x21c00d81dd0426 0x54400c80a109f6 0x6e1298001001a) (w 0xe0c3ec8a31009d 0x38401c8115070e 0x452010c00103a2 0x108c06a81eb070e)) (q (w 0x8405982d90196 0x282435f86e30e16 0x79c33787570456 0x135c05084fb010e) (w 0x6c02081cf0032 0x8a429040218002 0x7e434786cb032e 0x7c40fa81f3097e)))) (q (q (q (w 0x73459985610e02 0x19bc38b87570456 0x840ee8213002e 0x10405084fb03a2) (w 0x54400d81cf0612 0x452010c001010e 0x79c05983870062 0x1c2c00b82b30a5a)) (q (w 0x6b450482d307f6 0x10418480210406 0x21c0a8801b039e 0x400c80a109f6) (w 0xba4138813c8037 0xa1c4404021801e 0x36c4e281990482 0x20c58481150aaa))) (q (q (w 0x8e40b981610046 0x98448c805b1366 0x84c17482710142 0xce000800f002e) (w 0x1b3c181834f0c5d 0xdac0f780030502 0x1ea42b085630326 0x1c545ea87591892)) (q (w 0x2cac38588bf128e 0x840e780330406 0x3c0ee8213002e 0x13ec04380190036) (w 0x400682530142 0x296436d82088007 0x49200cc00d04a6 0x1d1430780250afe)))))) (q (q (q (q (q (w 0x9c417480070dae 0x21c1008013057a 0x3412980010006 0x4540d28a9e800f) (w 0x3fc08081eb0232 0x11ec2c9859d0b3e 0x19bc378815104fa 0x3412984fb0082)) (q (w 0xb8c06f40138002 0x48c5868615019e 0x9b413586d70e8a 0xb040ee81430386) (w 0x93c0f585930846 0x285c0098115065e 0x13ec04382610972 0xc0a880070142))) (q (q (w 0x4e0008253001a 0x11cc04683f70319 0x109c131401b82ea 0x2f465782f9050a) (w 0x6c56e813300ae 0x2ab4211401b84de 0x87200dc26f0036 0x1d145bb87a9019e)) (q (w 0x70c136826b0e02 0x7741098143002e 0x3405084fb010e 0x6a012c00104a6) (w 0x112c2278c4d006a 0xce14c86e28037 0x1440148be50202 0x425c826d04d6)))) (q (q (q (w 0x11ec5bb82308053 0x1bc438080c906e6 0x19bc4e081570dbe 0x13ec2ce859f0052) (w 0x28404384b90582 0x12e000800d04a6 0x13e1858a7d0355 0x55c45f81a700a1)) (q (w 0xe2c02780290cce 0x2cc160804b14ce 0x21c25c80a109f6 0xa2423d40298002) (w 0x167c3788b771192 0x9f433787010b3a 0xa400d80410456 0x12e450b8115004a))) (q (q (w 0x21c0a880130406 0x1c00180a109f6 0x4e000800d04a6 0x73c25c88eb0c5d) (w 0x5c0598303062e 0x21c015805b1366 0x60200dc00105d2 0xcfc1a086b3014a)) (q (w 0xc5c05d8061118e 0x32643e4402585d2 0x10bc21382f9002a 0x113c6268085006a) (w 0x1bc22582e904e2 0x2cc00e87508053 0x45401281cf0052 0xa600084b9142e))))) (q (q (q (q (w 0x73c1818a7d1655 0xba40ba80bb0682 0x1d42015c0010406 0x940e78b2b1506) (w 0x77400b802b0166 0x6c10184b90052 0x28400180070026 0x6ba001c001010e)) (q (w 0x6540c9898302c6 0x1043378a3d0de2 0x40af82010426 0xe413381d8800f) (w 0x8940ee850300e6 0x7c10980a1038e 0x1d2a009c0010006 0x25a401380c10dca))) (q (q (w 0x7740af8151000e 0x3412982250426 0xcc3a840078002 0x24840e780b301fa) (w 0x80c00380ad0022 0x140c0af82250026 0x284001801f03ba 0x2e9c18a40078002)) (q (w 0x40e781510082 0x32c0d682b301f6 0x1406c80b30406 0x1c09b81cf038e) (w 0x7c0ee85030426 0xe00080a10006 0x2cc37e822516ad 0x534017874b0e9e)))) (q (q (q (w 0x3400082010006 0x2f417b8284800b 0x7740cd8add044e 0xc1578cb513c2) (w 0x4002821b04de 0x15d44434007801a 0x1c4f081dd02b6 0x3400180050436)) (q (w 0xdc09340058002 0x2c022824f012e 0x1ac04880430cfe 0xc002802100c6) (w 0x43c4cd40058002 0x340e781510082 0x5fc19e40078002 0x1c17482850a7e))) (q (q (w 0x115c22f80af06fe 0x89408d803b0d62 0x21c0708039009a 0x151c100815f039e) (w 0x4129800d0006 0x1d44358811a8017 0x21c00580b3044a 0x8040af8005039e)) (q (w 0x2e000800d04a6 0x89422a86db0235 0x21c100800b0436 0x4006825302be) (w 0xc412280828017 0xa4a008c44b189a 0x81c1478325012e 0x323c0208449050e)))))))) (q (q (q (q (q (w 0x24c62882e905ee 0xc03880110092 0x34000800b000a 0x8dc4e782d88023) (w 0x42c0f580db05ea 0x2c001808b0022 0x54402080688027 0x674159814700ca)) (q (w 0x8840098203008a 0x21c00185470116 0x2c00281cf02be 0x4e00080110166) (w 0x177c16e82d9046d 0x1524130810903da 0x185c34d40178006 0x73c159815104f6))) (q (q (w 0x3c093401b8002 0x11c00b82030036 0x440598013022a 0x57c04380050016) (w 0x44c36b40058002 0x15dc002852508aa 0xb410d8761010e 0x3400080030426)) (q (w 0xb410d84548017 0x1f02007c0010006 0x934151837f0b26 0x291c0578043159a) (w 0x1d2c358800304de 0x3430787451202 0x1c1400581888023 0x436d800f03ba)))) (q (q (q (w 0x443b08086801f 0x183c3a5800f022a 0x400580050006 0x1d14092400b801a) (w 0x1b6c0038113057a 0x149410084ad027e 0x15dc0e780050006 0x7c043857d0afe)) (q (w 0x34129800b0426 0x4c422a40078002 0x2c0e780050972 0x317c10d801f010e) (w 0x84c2d28575000e 0x4129800d0006 0x42411b85de800f 0x16c48c804702da))) (q (q (w 0x3e001854904c2 0x1d4437c875500a5 0x7432780c3061e 0x14043803f0032) (w 0x8040058007039e 0x46000800d044a 0x7c0a982210129 0x2c00380030022)) (q (w 0x11fa008c00d0002 0xb546268c93007a 0x161c2a381eb033a 0x4e00185a518be) (w 0x3f463f80231121 0x1ba400a847b0392 0x1d440f486e302a2 0x80c12c80130166))))) (q (q (q (w 0x73c2d281eb1572 0x1425c80110016 0x4e00080030a8e 0x10406b82e90109) (w 0xd4122809b139e 0x12e4005803108d2 0x112c0018547000a 0x400982210022)) (q (w 0x4743408104802b 0x115c004847b028e 0x24143748bd5008a 0xba437181570216) (w 0x7643a880cb144e 0x4c11080150166 0x4400581cf0006 0x412980050972))) (q (q (w 0x19c1f381bc8013 0x97c05780bd0536 0x3c62882770406 0x304170811f02ea) (w 0x33423d86150166 0x1ae43a5875108c2 0x1b5c36d83810cfa 0x45410d8455115a)) (q (w 0x73c00284b90012 0x4008800b000e 0x3ac0434005801a 0x40018011000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h42 h43 h44 h46 h50 h52 h58 h59 h61 h64 h90 h92 h96 h107 h114 h120 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u106 := (R u42 Z2117 42)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s2457215 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4020,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1043,(R u70 Z1949 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u71 Z312 71),(R u90 Z1301 90),Z2303,Z3445⟩,⟨Z596,(R u90 Z1526 90),(R u57 (R u50 Z2497 50) 57),Z3775⟩,⟨(R u65 Z824 65),(R u43 Z1748 43),(R Z2777 u56 56),Z3922⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4046,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1093 70),(R u71 Z1993 71),(R Z3209 u125 125)⟩,⟨(R u1 Z382 1),(R Z1346 u59 59),Z2371,Z3579⟩,⟨(R u6 Z644 6),(R u96 Z1566 96),(R (R u50 Z2566 50) u58 58),Z3823⟩,⟨(R Z894 u114 114),(R (R Z1823 u44 44) u52 52),(R Z2829 u56 56),Z3944⟩⟩,⟨⟨⟨Z163,Z4087,Z163,Z163⟩,(R u71 Z1150 71),(R u120 Z2043 120),Z3318⟩,⟨Z474,Z1431,(R u43 Z2401 43),Z3653⟩,⟨(R u7 Z697 7),(R (R u96 (R Z1636 u92 92) 96) u128 128),(R Z2645 u123 123),Z3866⟩,⟨Z935,Z1850,Z2849,Z3974⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4141,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u120 (R u96 Z1207 96) 120),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3375⟩,⟨Z527,Z1481,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3716⟩,⟨Z746,(R u65 Z1685 65),(R Z2721 u61 61),Z3897⟩,⟨(R Z977 u52 52),Z1895,(R (R u120 Z2911 120) u128 128),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4027,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1053 u69 69),Z1958,(R (R (R Z3101 u92 92) u123 123) u128 128)⟩,⟨(R u7 (R u6 Z316 6) 7),(R (R u90 Z1318 90) u92 92),Z2315,Z3472⟩,⟨Z610,Z1547,(R u57 Z2506 57),Z3784⟩,⟨(R u65 Z834 65),(R u43 Z1760 43),Z2787,Z3928⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4068,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1103 70),(R u71 Z2000 71),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z405 65),(R (R Z1370 u92 92) u123 123),Z2382,Z3591⟩,⟨(R u70 Z664 70),Z1573,(R (R Z2615 u52 52) u59 59),Z3833⟩,⟨Z903,Z1830,(R u120 Z2835 120),Z3950⟩⟩,⟨⟨⟨Z190,Z4105,Z190,Z190⟩,(R u71 Z1156 71),(R u120 Z2051 120),Z3323⟩,⟨(R u43 Z481 43),(R Z1450 u61 61),Z2416,Z3661⟩,⟨(R u7 Z706 7),Z1640,(R u120 Z2680 120),Z3875⟩,⟨Z945,Z1869,(R u120 Z2889 120),Z3978⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4146,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1232 57),Z2267,Z3382⟩,⟨(R Z553 u44 44),(R u96 (R u90 Z1508 90) 96),Z2476,Z3722⟩,⟨Z769,(R u42 Z1698 42),Z2745,Z3902⟩,⟨(R Z1001 u92 92),(R u6 Z1912 6),(R u121 Z2933 121),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4033,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1067 6),(R u7 Z1971 7),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u71 (R u70 Z342 70) 71),Z1322,(R Z2327 u125 125),Z3491⟩,⟨Z622,Z1553,(R u121 Z2531 121),Z3791⟩,⟨Z845,Z1775,(R Z2804 u114 114),Z3934⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4074,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1120 7),Z2005,Z3257⟩,⟨(R u42 Z425 42),(R Z1374 u123 123),(R u43 Z2389 43),Z3610⟩,⟨(R u70 Z673 70),Z1579,Z2621,Z3840⟩,⟨Z916,Z1837,(R u120 Z2839 120),Z3956⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4111,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u96 Z1191 96),(R u121 Z2109 121),Z3333⟩,⟨Z495,Z1457,(R Z2430 u107 107),Z3689⟩,⟨(R u71 Z721 71),(R Z1661 u41 41),(R u120 Z2690 120),Z3880⟩,⟨Z951,Z1879,(R u120 Z2897 120),Z3982⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4157,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 (R u90 Z1249 90) 121),(R (R Z2271 u106 106) u107 107),Z3388⟩,⟨Z566,(R u90 Z1513 90),(R Z2484 u128 128),Z3737⟩,⟨Z778,(R u50 (R u42 Z1707 42) 50),(R Z2751 u125 125),Z3906⟩,⟨Z1013,(R u6 Z1924 6),(R u121 Z2944 121),Z4010⟩⟩⟩,⟨⟨⟨⟨Z35,Z4040,Z35,Z35⟩,(R u6 Z1077 6),(R u7 Z1977 7),(R (R Z3205 u125 125) u128 128)⟩,⟨(R u1 Z370 1),Z1336,Z2359,Z3572⟩,⟨(R Z630 u69 69),(R u96 Z1562 96),(R u50 Z2560 50),Z3806⟩,⟨Z872,(R Z1796 u107 107),Z2820,Z3938⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4081,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1139 71),(R Z2034 u56 56),(R (R Z3261 u125 125) u128 128)⟩,⟨(R u90 Z450 90),Z1395,(R u43 Z2394 43),Z3627⟩,⟨Z686,(R u96 Z1621 96),Z2639,Z3860⟩,⟨Z928,Z1846,Z2844,Z3968⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4135,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u120 (R u96 Z1198 96) 120),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3351⟩,⟨Z512,(R Z1477 u125 125),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3708⟩,⟨(R u71 Z729 71),(R u65 Z1676 65),(R Z2697 u114 114),Z3884⟩,⟨Z972,Z1884,(R (R u120 Z2907 120) u128 128),Z3988⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4165,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1257 121),(R (R (R Z2297 u41 41) u46 46) u61 61),Z3417⟩,⟨(R Z578 u92 92),(R u96 (R u90 Z1520 90) 96),Z2488,Z3759⟩,⟨(R u1 Z795 1),(R (R Z1743 u106 106) u114 114),(R u50 Z2759 50),Z3912⟩,⟨Z1034,(R u70 Z1941 70),(R u121 (R u90 Z2979 90) 121),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4023,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1045,(R u70 Z1950 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨(R u71 Z313 71),(R u90 Z1312 90),Z2304,Z3446⟩,⟨Z599,Z1534,(R u57 Z2499 57),Z3776⟩,⟨(R u65 Z828 65),(R u43 Z1751 43),(R u120 Z2781 120),Z3923⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4047,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1099 70),(R u71 Z1994 71),Z3211⟩,⟨(R u65 Z396 65),(R Z1347 u59 59),(R Z2377 u106 106),Z3581⟩,⟨(R u6 Z647 6),(R u96 Z1567 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3824⟩,⟨Z898,(R (R Z1824 u44 44) u52 52),(R Z2830 u56 56),Z3945⟩⟩,⟨⟨⟨Z187,Z4088,Z187,Z187⟩,(R u71 Z1152 71),(R u120 Z2045 120),Z3319⟩,⟨Z477,Z1434,Z2410,Z3654⟩,⟨(R u7 Z700 7),(R (R u96 Z1637 96) u128 128),(R Z2646 u123 123),Z3868⟩,⟨Z937,Z1851,Z2850,Z3975⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4142,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1216,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3376⟩,⟨Z528,Z1490,Z2462,Z3718⟩,⟨Z752,Z1687,(R Z2722 u61 61),Z3899⟩,⟨Z978,(R Z1900 u69 69),(R u57 Z2927 57),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4029,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1054 u69 69),(R u7 Z1965 7),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨(R u7 (R u6 Z317 6) 7),(R (R u90 Z1319 90) u92 92),(R Z2323 u125 125),Z3473⟩,⟨Z613,Z1549,(R u121 Z2525 121),Z3786⟩,⟨(R u65 Z835 65),(R u43 Z1763 43),Z2788,Z3929⟩⟩,⟨⟨⟨Z88,Z4069,Z88,Z88⟩,Z1105,(R u71 Z2002 71),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z411 65),(R (R Z1371 u92 92) u123 123),(R u43 Z2383 43),Z3593⟩,⟨(R u70 Z667 70),Z1575,(R (R Z2616 u52 52) u59 59),Z3835⟩,⟨Z905,Z1831,(R u120 Z2836 120),Z3951⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4107,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1158,(R u120 Z2054 120),Z3327⟩,⟨(R u43 Z484 43),(R Z1451 u61 61),Z2418,Z3663⟩,⟨(R u71 Z714 71),(R u1 Z1644 1),Z2681,Z3876⟩,⟨Z947,(R Z1874 u5 5),(R u120 Z2891 120),Z3979⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4153,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1234 57),Z2268,Z3384⟩,⟨Z554,(R u96 Z1510 96),Z2479,Z3724⟩,⟨(R u96 Z771 96),(R u50 (R u42 Z1701 42) 50),(R Z2747 u125 125),Z3903⟩,⟨(R Z1002 u92 92),(R u6 Z1915 6),(R u121 Z2934 121),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4034,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1071 6),(R u7 Z1973 7),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨(R u71 (R u70 Z343 70) 71),Z1330,(R Z2328 u125 125),Z3501⟩,⟨Z625,(R Z1555 u32 32),(R u121 Z2532 121),Z3801⟩,⟨(R u50 Z849 50),Z1778,Z2806,Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4075,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1127 7),Z2011,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u42 Z428 42),Z1383,Z2390,Z3611⟩,⟨(R u70 Z674 70),Z1586,Z2626,Z3854⟩,⟨Z924,Z1839,(R u120 Z2840 120),Z3962⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4112,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u120 Z1193 120),(R (R Z2112 u106 106) u107 107),Z3335⟩,⟨Z501,Z1465,(R Z2433 u107 107),Z3690⟩,⟨(R u71 Z723 71),(R u65 Z1670 65),(R u120 Z2691 120),Z3881⟩,⟨Z953,Z1880,(R u120 Z2898 120),Z3985⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4159,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 (R u90 Z1251 90) 121),(R (R Z2272 u106 106) u107 107),Z3390⟩,⟨(R Z574 u92 92),(R u90 Z1514 90),(R Z2485 u128 128),Z3739⟩,⟨(R u96 Z781 96),(R u50 (R u42 Z1710 42) 50),(R Z2752 u125 125),Z3909⟩,⟨Z1019,(R u70 Z1935 70),(R (R (R u121 Z2945 121) u123 123) u125 125),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4042,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1086 70),(R u7 Z1978 7),(R (R Z3206 u125 125) u128 128)⟩,⟨(R u1 Z373 1),Z1339,Z2363,Z3574⟩,⟨Z633,(R u96 Z1563 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3811⟩,⟨(R u90 Z873 90),(R Z1798 u107 107),Z2821,Z3940⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4082,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1142 71),(R Z2035 u56 56),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u90 Z453 90),(R (R Z1396 u26 26) u32 32),Z2396,Z3642⟩,⟨(R u7 Z691 7),(R u96 Z1627 96),(R Z2641 u123 123),Z3861⟩,⟨Z929,Z1847,Z2845,Z3969⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4137,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u96 Z1200 96),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3353⟩,⟨(R Z522 u107 107),(R Z1478 u125 125),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3710⟩,⟨(R u71 Z730 71),(R u65 Z1679 65),Z2700,Z3885⟩,⟨(R Z973 u52 52),Z1886,(R u120 Z2908 120),Z3991⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4166,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1258 121),(R (R (R Z2299 u41 41) u46 46) u61 61),Z3427⟩,⟨(R Z579 u92 92),(R u96 Z1522 96),(R u57 (R u50 Z2490 50) 57),Z3760⟩,⟨(R u1 Z806 1),(R (R Z1744 u106 106) u114 114),(R u50 Z2760 50),Z3915⟩,⟨Z1037,(R u70 Z1944 70),Z3052,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4024,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1048,(R u70 Z1951 70),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨(R u71 (R Z314 u69 69) 71),(R (R u90 Z1316 90) u92 92),Z2306,Z3469⟩,⟨(R Z601 u5 5),Z1545,(R u57 Z2502 57),Z3778⟩,⟨(R u65 Z830 65),Z1752,(R u120 Z2782 120),Z3924⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4063,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1100 70),(R u71 Z1997 71),Z3231⟩,⟨(R u65 Z399 65),(R Z1348 u59 59),(R Z2380 u106 106),Z3582⟩,⟨(R u6 Z650 6),(R u96 Z1569 96),Z2594,Z3825⟩,⟨Z900,(R (R Z1825 u44 44) u52 52),(R u120 Z2833 120),Z3946⟩⟩,⟨⟨⟨Z188,Z4089,Z188,Z188⟩,(R u71 Z1153 71),Z2048,Z3320⟩,⟨(R u43 Z478 43),Z1439,Z2411,Z3656⟩,⟨(R u7 Z703 7),(R (R u96 (R Z1638 u92 92) 96) u128 128),(R u120 Z2678 120),Z3873⟩,⟨Z939,Z1852,Z2858,Z3976⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4144,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1229 57),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3378⟩,⟨(R Z551 u44 44),Z1491,Z2468,Z3719⟩,⟨(R Z760 u32 32),Z1693,(R Z2726 u61 61),Z3900⟩,⟨(R Z998 u92 92),(R Z1901 u69 69),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1057,(R u7 Z1967 7),Z3158⟩,⟨(R u7 (R u6 Z318 6) 7),(R u90 Z1320 90),(R Z2325 u125 125),Z3483⟩,⟨Z616,Z1550,(R u121 Z2528 121),Z3787⟩,⟨(R u65 Z837 65),Z1769,(R u120 Z2793 120),Z3930⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4071,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1110,(R u71 Z2003 71),(R (R Z3236 u59 59) u64 64)⟩,⟨Z417,(R (R Z1372 u92 92) u123 123),Z2385,Z3602⟩,⟨(R u70 Z668 70),Z1576,(R (R Z2618 u52 52) u59 59),Z3837⟩,⟨Z907,Z1832,(R u120 Z2837 120),Z3952⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4108,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1163,Z2059,Z3328⟩,⟨(R u43 Z490 43),(R Z1453 u61 61),Z2422,Z3665⟩,⟨(R u71 Z717 71),(R u1 Z1647 1),Z2682,Z3877⟩,⟨Z949,(R Z1875 u5 5),(R u120 Z2892 120),Z3980⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4155,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1235 57),Z2269,Z3385⟩,⟨Z557,(R u96 Z1511 96),(R Z2482 u128 128),Z3733⟩,⟨(R u96 Z775 96),(R u42 Z1704 42),(R Z2748 u125 125),Z3904⟩,⟨(R Z1003 u92 92),(R u6 Z1918 6),(R u121 Z2942 121),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4036,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1074 6),(R u7 Z1974 7),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨(R u71 (R u70 Z344 70) 71),Z1333,Z2357,Z3512⟩,⟨(R Z627 u69 69),(R Z1558 u32 32),(R Z2537 u114 114),Z3803⟩,⟨(R u50 Z858 50),Z1784,Z2817,Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4076,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1129 7),Z2016,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u42 Z434 42),Z1384,Z2392,Z3613⟩,⟨(R u70 Z677 70),(R u96 Z1615 96),Z2627,Z3858⟩,⟨Z925,Z1841,(R u120 Z2841 120),Z3964⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4132,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u96 Z1194 96),(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u46 46) u58 58),Z3337⟩,⟨Z503,Z1468,(R Z2434 u107 107),Z3696⟩,⟨(R u71 Z726 71),(R u65 Z1673 65),(R u120 Z2692 120),Z3882⟩,⟨Z959,Z1881,(R u120 Z2904 120),Z3986⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4160,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u121 (R u90 Z1252 90) 121),(R (R Z2273 u106 106) u107 107),Z3412⟩,⟨(R Z576 u92 92),(R u96 (R u90 Z1518 90) 96),(R Z2486 u128 128),Z3756⟩,⟨(R u96 Z784 96),Z1720,Z2753,Z3910⟩,⟨Z1022,(R u70 Z1938 70),(R u121 Z2973 121),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4043,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1089 70),(R u71 Z1988 71),(R (R Z3207 u125 125) u128 128)⟩,⟨(R u1 Z376 1),(R Z1344 u59 59),Z2365,Z3577⟩,⟨(R u6 Z638 6),(R u96 Z1564 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3818⟩,⟨(R u90 Z876 90),Z1799,Z2823,Z3941⟩⟩,⟨⟨⟨Z161,Z4084,Z161,Z161⟩,(R u71 Z1144 71),Z2038,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u90 Z459 90),Z1428,Z2398,Z3651⟩,⟨(R u7 Z694 7),(R u96 (R Z1634 u92 92) 96),(R Z2642 u123 123),Z3862⟩,⟨Z931,Z1848,Z2846,Z3970⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4138,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u120 Z1202 120),(R u43 Z2188 43),Z3372⟩,⟨(R Z525 u107 107),(R Z1479 u125 125),(R (R Z2459 u46 46) u64 64),Z3712⟩,⟨(R u71 Z732 71),(R u65 Z1682 65),Z2703,Z3895⟩,⟨(R Z975 u52 52),Z1890,(R (R u120 Z2909 120) u128 128),Z3992⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4167,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1260 121),(R (R (R Z2301 u41 41) u46 46) u61 61),Z3437⟩,⟨Z580,(R u96 Z1523 96),(R u57 (R u50 Z2493 50) 57),Z3762⟩,⟨Z814,(R (R Z1745 u106 106) u114 114),(R u50 Z2770 50),Z3916⟩,⟨Z1039,(R u70 Z1946 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4026,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1051 u69 69),Z1952,(R (R (R Z3100 u92 92) u123 123) u128 128)⟩,⟨Z315,(R (R u90 Z1317 90) u92 92),Z2307,Z3470⟩,⟨Z609,Z1546,(R u57 Z2503 57),Z3780⟩,⟨(R u65 Z832 65),(R u43 Z1754 43),(R u120 Z2783 120),Z3927⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4065,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1102 70),(R u71 Z1999 71),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z403 65),Z1365,(R Z2381 u106 106),Z3586⟩,⟨(R u70 Z661 70),(R u96 Z1570 96),Z2613,Z3830⟩,⟨Z902,Z1828,(R u120 Z2834 120),Z3949⟩⟩,⟨⟨⟨Z189,Z4104,Z189,Z189⟩,(R u71 Z1155 71),(R u120 Z2049 120),Z3321⟩,⟨Z480,Z1440,Z2412,Z3658⟩,⟨(R u7 Z704 7),(R (R u96 (R Z1639 u92 92) 96) u128 128),(R u120 Z2679 120),Z3874⟩,⟨Z942,Z1860,(R u120 Z2886 120),Z3977⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4145,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1231 57),Z2266,Z3380⟩,⟨(R Z552 u44 44),(R (R Z1502 u26 26) u32 32),Z2470,Z3721⟩,⟨(R Z763 u32 32),(R u50 Z1696 50),Z2738,Z3901⟩,⟨(R Z999 u92 92),Z1905,(R u121 Z2932 121),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4031,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1060 6),(R u7 Z1968 7),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨(R u7 (R u6 Z319 6) 7),(R (R u90 Z1321 90) u92 92),(R Z2326 u125 125),Z3489⟩,⟨Z619,Z1552,(R u121 Z2529 121),Z3789⟩,⟨Z840,Z1773,(R u120 Z2794 120),Z3933⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4072,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1118 7),(R u71 Z2004 71),(R (R Z3237 u59 59) u61 61)⟩,⟨Z421,(R (R Z1373 u92 92) u123 123),(R u43 Z2388 43),Z3603⟩,⟨(R u70 Z670 70),Z1578,(R (R Z2619 u52 52) u59 59),Z3839⟩,⟨Z913,Z1833,(R u120 Z2838 120),Z3955⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4110,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R Z1187 u32 32) u56 56),(R u121 Z2107 121),Z3331⟩,⟨(R u43 Z493 43),Z1456,Z2424,Z3670⟩,⟨(R u71 Z720 71),(R u1 Z1653 1),Z2683,Z3878⟩,⟨Z950,(R Z1876 u5 5),(R u120 Z2895 120),Z3981⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4156,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u121 (R u90 Z1246 90) 121),(R (R Z2270 u106 106) u107 107),Z3386⟩,⟨Z560,(R u90 Z1512 90),Z2483,Z3735⟩,⟨(R u96 Z777 96),(R u50 Z1705 50),(R Z2750 u125 125),Z3905⟩,⟨Z1004,(R u6 Z1921 6),(R u121 Z2943 121),Z4009⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4039,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1076 6),(R u7 Z1976 7),Z3204⟩,⟨(R u71 (R u70 Z345 70) 71),Z1334,Z2358,Z3545⟩,⟨(R Z628 u69 69),(R u96 Z1561 96),(R u50 Z2547 50),Z3805⟩,⟨(R Z866 u26 26),(R Z1794 u107 107),Z2819,Z3937⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4078,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1130 7),Z2022,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R Z442 u26 26),Z1385,(R u43 Z2393 43),Z3620⟩,⟨(R u70 Z679 70),(R u96 Z1616 96),Z2632,Z3859⟩,⟨Z926,Z1842,Z2843,Z3967⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4134,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u120 Z1196 120),(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u46 46) u58 58),Z3341⟩,⟨Z506,(R Z1476 u125 125),Z2435,Z3707⟩,⟨(R u71 Z727 71),(R u65 Z1675 65),Z2693,Z3883⟩,⟨Z965,Z1883,(R (R u120 Z2906 120) u128 128),Z3987⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4161,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u121 Z1255 121),Z2276,Z3413⟩,⟨(R Z577 u92 92),(R u96 (R u90 Z1519 90) 96),(R Z2487 u128 128),Z3758⟩,⟨Z787,(R Z1742 u114 114),(R u50 Z2758 50),Z3911⟩,⟨Z1032,(R u70 Z1940 70),(R u121 (R u90 Z2976 90) 121),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4045,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1091 70),(R u71 Z1991 71),(R (R Z3208 u125 125) u128 128)⟩,⟨(R u1 Z379 1),(R Z1345 u59 59),Z2369,Z3578⟩,⟨(R u6 Z641 6),(R u96 Z1565 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3821⟩,⟨(R u90 Z882 90),(R (R Z1820 u44 44) u52 52),Z2824,Z3942⟩⟩,⟨⟨⟨Z162,Z4085,Z162,Z162⟩,(R u71 Z1148 71),(R u120 Z2040 120),Z3317⟩,⟨(R Z469 u106 106),Z1429,(R u43 Z2399 43),Z3652⟩,⟨(R u7 Z695 7),(R (R u96 (R Z1635 u92 92) 96) u128 128),(R Z2644 u123 123),Z3863⟩,⟨Z933,Z1849,Z2847,Z3973⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4139,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u120 (R u96 Z1204 96) 120),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3373⟩,⟨(R Z526 u107 107),(R Z1480 u125 125),(R (R Z2460 u44 44) u64 64),Z3713⟩,⟨Z739,(R u65 Z1684 65),Z2704,Z3896⟩,⟨(R Z976 u52 52),Z1892,(R (R u120 Z2910 120) u128 128),Z3997⟩⟩,⟨⟨(R u71 Z311 71),(R u121 Z1261 121),(R (R Z2302 u41 41) u61 61),Z3441⟩,⟨Z590,(R u90 Z1525 90),(R u57 (R u50 Z2496 50) 57),Z3763⟩,⟨(R u65 Z821 65),Z1746,(R u50 Z2771 50),Z3921⟩,⟨Z1041,(R u70 Z1947 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4018⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
