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
private def s2173071 : Store4 := (node (node (node (node (node (lf 286739) (lf 16040583343) (lf 136903762026649) (lf 3227943)) (node (lf 270353) (lf 16711622825) (lf 53332622934096) (lf 1187975)) (node (lf 50031738707987) (lf 56630151028807) (lf 130307900334283) (lf 139648178307096)) (node (lf 30239321546787) (lf 6375989319) (lf 1153058409375531192) (lf 136355146301546))) (node (node (lf 565253) (lf 3959840787) (lf 122060556427466) (lf 3211591)) (node (lf 12013723795) (lf 69823216672799) (lf 876643) (lf 14630838362)) (node (lf 6375858207) (lf 43985364631560) (lf 7449960551) (lf 14630469684)) (node (lf 127005875298467) (lf 6510223433) (lf 140754602934462) (lf 127005875298467))) (node (node (lf 79791760605864921497911300) (lf 279253966913945622) (lf 14832853197) (lf 3219847)) (node (lf 30238247673875) (lf 2105529) (lf 7248560164) (lf 1187892)) (node (lf 15100813465) (lf 58829979639883) (lf 110621361574202983892762670) (lf 14227767354)) (node (lf 8560118009301034123400) (lf 50583239802948) (lf 3227907) (lf 8560118009301034123400))) (node (node (lf 253969) (lf 31339772813337) (lf 15101321423) (lf 13422862408)) (node (lf 252215324504653832) (lf 1613893) (lf 1044962122311188646) (lf 15704662122)) (node (lf 12013854883) (lf 13758980293) (lf 7382630448) (lf 126458065109076)) (node (lf 3288719403) (lf 122060287819926) (lf 3260687) (lf 3288719403)))) (node (node (node (lf 1597573) (lf 3288703017) (lf 136903761928345) (lf 3309867)) (node (lf 1319057) (lf 34638576115739) (lf 53332488618016) (lf 11275395112)) (node (lf 1946378261) (lf 127007083520195) (lf 1071986469458493610) (lf 109962437656616)) (node (lf 56628540137507) (lf 14966989007) (lf 17181802716) (lf 56628540137507))) (node (node (lf 1613957) (lf 100067571941522) (lf 1810525) (lf 3244363)) (node (lf 46730922074131) (lf 17114325175) (lf 6913024067) (lf 15436144742)) (node (lf 14966579355) (lf 128107132035271) (lf 8523735143) (lf 16643981364)) (node (lf 8486322024707295297670) (lf 941365585509941392) (lf 2105599) (lf 8486322024707295297670))) (node (node (lf 7379454313395251101828) (lf 101717107957911) (lf 1008927827197329612) (lf 1089553)) (node (lf 10268893331) (lf 1153025970560958624) (lf 60480052543558) (lf 1187898)) (node (lf 2885984291) (lf 129207314800843) (lf 140203773485263) (lf 15704342586)) (node (lf 58827831894059) (lf 121510330671253) (lf 3178761) (lf 58827831894059))) (node (node (lf 1302673) (lf 66524279136281) (lf 140202833862815) (lf 14630821978)) (node (lf 119307817394327) (lf 5167980613) (lf 136904835915945) (lf 17046839422)) (node (lf 1351717) (lf 14832771277) (lf 679987) (lf 123159932829786)) (node (lf 3154468903) (lf 16711885013) (lf 3162391) (lf 3154468903)))) (node (node (node (lf 1335443) (lf 1466419) (lf 51133398278219) (lf 3309873)) (node (lf 1543675923) (lf 32438948806682) (lf 9445746397716005191888) (lf 12214919222)) (node (lf 414348759850500116) (lf 13893165251) (lf 893035) (lf 126455112319016)) (node (lf 88859811120685952419553286) (lf 14966972615) (lf 8523726910) (lf 88859811120685952419553286))) (node (node (lf 581639) (lf 30789882757140) (lf 51133398294605) (lf 3178845)) (node (lf 46731190542357) (lf 140200551833759) (lf 15504007363) (lf 16644104312)) (node (lf 1318945) (lf 128107668971721) (lf 8523735087) (lf 116560447045686)) (node (lf 252224121671548936) (lf 6107603027) (lf 17249018081) (lf 252224121671548936))) (node (node (lf 368645) (lf 105015642742935) (lf 53332690034719) (lf 11274616837)) (node (lf 10671546515) (lf 6644342851) (lf 128108608643271) (lf 14228267092)) (node (lf 3422904355) (lf 1679437) (lf 1076488969238724782) (lf 119860189937736)) (node (lf 129204361715875) (lf 120960574849172) (lf 3178765) (lf 129204361715875))) (node (node (lf 1433735) (lf 66524279021593) (lf 140202699612367) (lf 15436128358)) (node (lf 7969714099905612644488) (lf 117111478853827) (lf 136355080093864) (lf 10201022488)) (node (lf 29140078370853) (lf 15906611405) (lf 2039929) (lf 139652607492186)) (node (lf 7449468967) (lf 15101272217) (lf 3178785) (lf 7449468967)))) (node (node (node (lf 1089541) (lf 3557187603) (lf 423388948615282714) (lf 3350935)) (node (lf 10134659219) (lf 69823216705591) (lf 9445746397715736690848) (lf 13422878792)) (node (lf 6375612447) (lf 1646665) (lf 892973) (lf 12214255668)) (node (lf 100617059377319) (lf 53331750412365) (lf 141304358887615) (lf 100617059377319))) (node (node (lf 1630343) (lf 1499191) (lf 12839352759550854397980) (lf 3285391)) (node (lf 117108257235091) (lf 1564833) (lf 1053968771877191842) (lf 10201735192)) (node (lf 10625473221738958618640) (lf 8560262142083443769480) (lf 69826438324303) (lf 128655075131446)) (node (lf 6789194545579406164104) (lf 6107586579) (lf 3162371) (lf 6789194545579406164104))) (node (node (lf 9887797121271134814212) (lf 855785096552431766) (lf 69825364451359) (lf 12214255621)) (node (lf 1253401) (lf 15235326147) (lf 128108608413863) (lf 15033573472)) (node (lf 11476967587) (lf 6241755205) (lf 7449747505) (lf 136352864600136)) (node (lf 7315234859) (lf 14966907031) (lf 3326221) (lf 7315234859))) (node (node (lf 1695919) (lf 101717107875993) (lf 1843297) (lf 16644087928)) (node (lf 7969822190145161560200) (lf 954873085387358340) (lf 495455339820105802) (lf 123155503644696)) (node (lf 88253503491431971867082756) (lf 6376005711) (lf 140754200363224) (lf 139653010145376)) (node (lf 11745452199) (lf 136904298930389) (lf 3195173) (lf 11745452199))))) (node (node (node (node (lf 9518817198302440767492) (lf 8781505959783715651750) (lf 136904298930377) (lf 3309863)) (node (lf 401425) (lf 16711622809) (lf 53332622934048) (lf 10200743943)) (node (lf 10404368998033204142098) (lf 12027628456416746422278) (lf 131407411962059) (lf 11274715176)) (node (lf 56628003282983) (lf 7449862223) (lf 17248919773) (lf 139653681234026))) (node (node (lf 1122437) (lf 92484965266054652776169490) (lf 122060556427418) (lf 3227975)) (node (lf 12013756563) (lf 11732412989545260630046) (lf 811075) (lf 15033171975)) (node (lf 3468267126628559306774) (lf 43985364615176) (lf 8523735147) (lf 15033172020)) (node (lf 127005875364007) (lf 101553310987325458780586000) (lf 1153061708313116862) (lf 127005875364007))) (node (node (lf 110512261243017) (lf 252231819058266134) (lf 15101305045) (lf 1089543)) (node (lf 30238650343447) (lf 1450145) (lf 6577225764) (lf 12214255633)) (node (lf 1008894837821472912) (lf 58829979607107) (lf 140203773485287) (lf 14630469690)) (node (lf 8560118009301034107016) (lf 50583239802900) (lf 3260675) (lf 8560118009301034107016))) (node (node (lf 385041) (lf 66524279136309) (lf 17114603743) (lf 14227767301)) (node (lf 252219172996694024) (lf 4899512387) (lf 1071984270166769830) (lf 16643981329)) (node (lf 15235080355) (lf 14832738507) (lf 7248412720) (lf 128657088397396)) (node (lf 3288719399) (lf 14899789974) (lf 3293455) (lf 3288719399)))) (node (node (node (lf 1204359) (lf 11215841098488869093392) (lf 9150593986187708924056) (lf 3178801)) (node (lf 1450129) (lf 34638576050203) (lf 123710025212121) (lf 425991)) (node (lf 2214830101) (lf 13893181639) (lf 1062978719843958954) (lf 116559507521576)) (node (lf 56628540203047) (lf 13893198023) (lf 2089087) (lf 56628540203047))) (node (node (lf 73735) (lf 29140480991253) (lf 53332555817045) (lf 3293515)) (node (lf 46731190509587) (lf 17114325167) (lf 6913024035) (lf 15704342535)) (node (lf 12819095703) (lf 128107668906183) (lf 7449927759) (lf 17046683700)) (node (lf 1384489) (lf 1008921229322190992) (lf 141304358969569) (lf 1384489))) (node (node (lf 237585) (lf 101717107859607) (lf 1826911) (lf 1187973)) (node (lf 100615985504407) (lf 4765294659) (lf 60480052543526) (lf 13422362641)) (node (lf 3422855203) (lf 129207314768067) (lf 140203773485231) (lf 16643981370)) (node (lf 58827831861283) (lf 120960776315076) (lf 3211529) (lf 58827831861283))) (node (node (lf 1433745) (lf 31339638497305) (lf 14967070927) (lf 15033171973)) (node (lf 119309428007063) (lf 5704851525) (lf 128108608430249) (lf 92369177608216)) (node (lf 29139809902627) (lf 15906513101) (lf 6577340466) (lf 126458467762266)) (node (lf 4228243499) (lf 14564368537) (lf 3211543) (lf 4228243499)))) (node (node (node (lf 1597587) (lf 3691421747) (lf 51133398278171) (lf 3326257)) (node (lf 1812111379) (lf 279255615845777434) (lf 8302034753247350751392) (lf 475143)) (node (lf 1302559) (lf 15503777987) (lf 7315742797) (lf 128654135607336)) (node (lf 88859811120685952352403462) (lf 16040714439) (lf 8523595838) (lf 88859811120685952352403462))) (node (node (lf 1122439) (lf 252230719546621972) (lf 51133398294557) (lf 3211615)) (node (lf 46732801155093) (lf 1144019320927797406) (lf 15504007331) (lf 17046683655)) (node (lf 53328528793629) (lf 7969930299079227113608) (lf 69826438324327) (lf 119858981978166)) (node (lf 252227970163572744) (lf 5704933443) (lf 2105593) (lf 252227970163572744))) (node (node (lf 368669) (lf 855785096552530086) (lf 69825498701903) (lf 11275378728)) (node (lf 12282159251) (lf 5570617411) (lf 128108608643239) (lf 14630469649)) (node (lf 6644129827) (lf 5167996997) (lf 1144045712696787118) (lf 123158724870216)) (node (lf 11678343330) (lf 990910679573102740) (lf 3195149) (lf 11678343330))) (node (node (lf 1695879) (lf 12416639145) (lf 17114587343) (lf 15704342533)) (node (lf 7969822190145161576596) (lf 117111747289283) (lf 136355079848104) (lf 109961363914776)) (node (lf 3020234789) (lf 8707854109071898132676) (lf 141303956185305) (lf 126458870415456)) (node (lf 7449600047) (lf 16711885001) (lf 3211553) (lf 7449600047)))) (node (node (node (lf 73733) (lf 3959873587) (lf 423388948615217178) (lf 3178821)) (node (lf 10403094675) (lf 69823216705583) (lf 9445746396616225063072) (lf 14227767303)) (node (lf 2080595991) (lf 44535120453701) (lf 15906726093) (lf 475188)) (node (lf 127005338443943) (lf 6510223439) (lf 141304358756543) (lf 127005338443943))) (node (node (lf 1122313) (lf 34638441930791) (lf 15101305051) (lf 3342703)) (node (lf 83572884127876) (lf 2105535) (lf 6644342821) (lf 11274616849)) (node (lf 10625756950164884652048) (lf 8560262142083443753096) (lf 69826438324271) (lf 136351656640566)) (node (lf 8560118009301034123428) (lf 1744981) (lf 3187075) (lf 8560118009301034123428))) (node (node (lf 1679505) (lf 855784546461073558) (lf 12913153249393756454942) (lf 12214902838)) (node (lf 18143619768341) (lf 13624729795) (lf 131407143297191) (lf 15435874321)) (node (lf 12013838499) (lf 7315497029) (lf 7382859856) (lf 139651399532616)) (node (lf 3288703013) (lf 14899937478) (lf 3162383) (lf 3288703013))) (node (node (lf 927837191354318982) (lf 136901614297257) (lf 53332690051153) (lf 17046683653)) (node (lf 1269787) (lf 954875284410613892) (lf 495455339820105770) (lf 126454038577176)) (node (lf 11074289796) (lf 7449747535) (lf 140754200363192) (lf 128658296356966)) (node (lf 16040452267) (lf 123709622493337) (lf 3227941) (lf 16040452267))))) (node (node (node (node (lf 1204357) (lf 1450033) (lf 123709622395033) (lf 3162411)) (node (lf 663569) (lf 136901614182553) (lf 436900847076114464) (lf 10201653272)) (node (lf 10604470418) (lf 12027736546106338197510) (lf 1071986469458690250) (lf 100066832859176)) (node (lf 56628540153895) (lf 14027448523) (lf 2105565) (lf 139654620758136))) (node (node (lf 1220741) (lf 12282388643) (lf 120960977551514) (lf 3342663)) (node (lf 1220629) (lf 12819292335) (lf 811043) (lf 15033491552)) (node (lf 10671579287) (lf 114912455614661) (lf 7449960527) (lf 15435874356)) (node (lf 6715398561535624495238) (lf 123709085573325) (lf 140203706269886) (lf 6715398561535624495238))) (node (node (lf 6198790635083801870468) (lf 279253966913847318) (lf 15101305037) (lf 1106053)) (node (lf 10256524826167014998022) (lf 2105521) (lf 7248314404) (lf 12215001142)) (node (lf 1335331) (lf 12175256455500821782594) (lf 131407411994831) (lf 15033172026)) (node (lf 1400875) (lf 46734747664404) (lf 3326211) (lf 1400875))) (node (node (lf 647185) (lf 31339772715033) (lf 15101321375) (lf 14228168788)) (node (lf 252219172996677640) (lf 46734412128323) (lf 1071983720075411622) (lf 16644186232)) (node (lf 12013887651) (lf 15906480331) (lf 811091) (lf 136353669906516)) (node (lf 4228259887) (lf 15101272277) (lf 3326223) (lf 4228259887)))) (node (node (node (lf 1335431) (lf 11879702697) (lf 1794139) (lf 3211569)) (node (lf 1712273) (lf 34088820293674) (lf 141302345490641) (lf 1105972)) (node (lf 6241394717) (lf 127007486189767) (lf 1071985919098699946) (lf 119858042454056)) (node (lf 88858040197222780681601030) (lf 14966972619) (lf 69826438225983) (lf 88858040197222780681601030))) (node (node (lf 188423) (lf 31339638464533) (lf 53332555817037) (lf 3178833)) (node (lf 46732801122323) (lf 17114325151) (lf 7181459523) (lf 15704580202)) (node (lf 14966579351) (lf 128107132035269) (lf 7449927727) (lf 12214288438)) (node (lf 26940786663461) (lf 1008921229322158224) (lf 17249067257) (lf 26940786663461))) (node (node (lf 368657) (lf 105015642841239) (lf 53332690034767) (lf 10200743941)) (node (lf 10671562903) (lf 5033730115) (lf 56631426072614) (lf 13422960712)) (node (lf 2886000675) (lf 981897982156300482) (lf 140203773452495) (lf 17046683706)) (node (lf 10994520702001000833058) (lf 120960776315028) (lf 3227913) (lf 10994520702001000833058))) (node (node (lf 1695889) (lf 66524279119913) (lf 17114587355) (lf 15033475168)) (node (lf 119307280490633) (lf 5704884293) (lf 136904835670185) (lf 10200973336)) (node (lf 2751766563) (lf 14832738501) (lf 1859763) (lf 128657491050586)) (node (lf 7449468971) (lf 15101272265) (lf 3227927) (lf 7449468971)))) (node (node (node (lf 1597603) (lf 3959857203) (lf 52232909905995) (lf 3277107)) (node (lf 1812127763) (lf 1564735) (lf 9445746397716005191840) (lf 1105978)) (node (lf 2214846487) (lf 15503843527) (lf 7315742765) (lf 136350717116456)) (node (lf 100616656707747) (lf 16040845519) (lf 69826371108926) (lf 100616656707747))) (node (node (lf 1237127) (lf 29140413874196) (lf 53332555767885) (lf 3277151)) (node (lf 46732801187861) (lf 1564857) (lf 15772442819) (lf 17046757502)) (node (lf 53328528793625) (lf 8560226109437932765320) (lf 61030076833871) (lf 123157516910646)) (node (lf 128104984289447) (lf 5704933395) (lf 2105569) (lf 128104984289447))) (node (node (lf 630813) (lf 855785096552530070) (lf 69825498701855) (lf 425989)) (node (lf 12282224791) (lf 13356277955) (lf 131407277777095) (lf 14630920282)) (node (lf 3615787041520735256611) (lf 5436448837) (lf 1144045712428351662) (lf 126457259802696)) (node (lf 3288703019) (lf 14967054535) (lf 3244301) (lf 3288703019))) (node (node (lf 1433759) (lf 12416639129) (lf 17114587295) (lf 15704563818)) (node (lf 7969822186296669536392) (lf 117111747322053) (lf 1925227) (lf 116558433779736)) (node (lf 3557105701) (lf 5436465227) (lf 141303956054201) (lf 128657893703776)) (node (lf 11879702699) (lf 14564270233) (lf 3277089) (lf 11879702699)))) (node (node (node (lf 172037) (lf 3691405331) (lf 423388398255423514) (lf 3195205)) (node (lf 12013707411) (lf 69823216705567) (lf 1859683) (lf 14228185172)) (node (lf 6375596059) (lf 43985364631620) (lf 15906717900) (lf 13422362676)) (node (lf 127005875314855) (lf 53331750395977) (lf 140754603065566) (lf 127005875314855))) (node (node (lf 40134926082057) (lf 34638307680295) (lf 121510733455565) (lf 3252619)) (node (lf 116558232961156) (lf 17248542881) (lf 7315431461) (lf 11275477032)) (node (lf 10805829785) (lf 1663051) (lf 69826438291535) (lf 139650191573046)) (node (lf 8560081976655523119240) (lf 51132995625029) (lf 3195139) (lf 8560081976655523119240))) (node (node (lf 1679493) (lf 1515577) (lf 12913288357382577569822) (lf 475141)) (node (lf 18143619768329) (lf 15235342531) (lf 1071984270166999238) (lf 15436226662)) (node (lf 15235063971) (lf 7315628109) (lf 7382859824) (lf 119860995244116)) (node (lf 7315267629) (lf 14899937430) (lf 3211535) (lf 7315267629))) (node (node (lf 1187857) (lf 136901614297241) (lf 53332690051105) (lf 17046741118)) (node (lf 50031738724379) (lf 1630279) (lf 486447590205374506) (lf 128653061865496)) (node (lf 11275640964) (lf 6375989323) (lf 140754200232120) (lf 136354877866086)) (node (lf 12819226791) (lf 136903762026697) (lf 3162407) (lf 12819226791))))) (node (node (node (node (lf 1335429) (lf 3288719401) (lf 136904298930329) (lf 3195179)) (node (lf 1187977) (lf 34638576115755) (lf 53332622835744) (lf 11274616839)) (node (lf 2214830107) (lf 13490512067) (lf 1071986469458690218) (lf 11274764328)) (node (lf 56628003266595) (lf 14027448519) (lf 1941725) (lf 56628003266595))) (node (node (lf 1351813) (lf 12282388627) (lf 122060489179290) (lf 3195211)) (node (lf 29138736029715) (lf 12819292319) (lf 7181492323) (lf 15435874311)) (node (lf 12819095707) (lf 128106595147973) (lf 7449960495) (lf 15704342580)) (node (lf 8486285992611741450374) (lf 123709085556937) (lf 17249067257) (lf 8486285992611741450374))) (node (node (lf 7379382255801213173892) (lf 279253416822489110) (lf 14832804045) (lf 1187845)) (node (lf 10256632915856606773254) (lf 2105505) (lf 1892455) (lf 475153)) (node (lf 2617548835) (lf 129207314784459) (lf 131407411994799) (lf 15435874362)) (node (lf 58827831877675) (lf 50583239688212) (lf 3350935) (lf 58827831877675))) (node (node (lf 9961593105864873607174) (lf 66524279136297) (lf 140202833862863) (lf 14630469637)) (node (lf 101715094462613) (lf 5704818755) (lf 136904835915977) (lf 17046683665)) (node (lf 15235113123) (lf 14027432133) (lf 811059) (lf 139652204838996)) (node (lf 7449485359) (lf 14564368585) (lf 3195157) (lf 7449485359)))) (node (node (node (lf 1597575) (lf 97318457376912) (lf 52233044189267) (lf 3244337)) (node (lf 1204243) (lf 34088820293658) (lf 123709890961569) (lf 12214255623)) (node (lf 6241361941) (lf 15503794375) (lf 1941613) (lf 123156577386536)) (node (lf 88859811084653856798556166) (lf 16040714443) (lf 8523726942) (lf 88859811084653856798556166))) (node (node (lf 319495) (lf 30789882757156) (lf 53332555816989) (lf 3342673)) (node (lf 29139004497941) (lf 140200551833775) (lf 15772475619) (lf 16643981319)) (node (lf 14966841503) (lf 128107668906181) (lf 8523735119) (lf 109963377180726)) (node (lf 252227970163589156) (lf 1008921229187940496) (lf 17249067233) (lf 252227970163589156))) (node (node (lf 630801) (lf 100617327796375) (lf 69825498701915) (lf 10201636888)) (node (lf 12282175639) (lf 5570601027) (lf 60480052314150) (lf 14227767313)) (node (lf 3422871587) (lf 1053955576194228418) (lf 140203773452463) (lf 116561655005256)) (node (lf 10994736874783114616866) (lf 118761551593620) (lf 3326217) (lf 10994736874783114616866))) (node (node (lf 1302663) (lf 66524279119897) (lf 14967070879) (lf 15435874309)) (node (lf 6789122479188201341064) (lf 97926090784102505085681668) (lf 136355080093896) (lf 100065759117336)) (node (lf 3557072931) (lf 15906480325) (lf 1851570) (lf 136354072559706)) (node (lf 4228243495) (lf 16711950553) (lf 3195163) (lf 4228243495)))) (node (node (node (lf 873787397950718084) (lf 3557187619) (lf 423388948615282762) (lf 3277119)) (node (lf 3422773267) (lf 34638576148511) (lf 9445746397716005126304) (lf 13422362631)) (node (lf 4228128799) (lf 8486430125394151096454) (lf 893005) (lf 139649252048936)) (node (lf 127004935774371) (lf 1712209) (lf 141304358887647) (lf 127004935774371))) (node (node (lf 1368199) (lf 30789882642452) (lf 53332555767837) (lf 3318163)) (node (lf 83418980732527781374738436) (lf 1564849) (lf 15772442787) (lf 10200743953)) (node (lf 53328528777241) (lf 8560262138234951729288) (lf 61030076833839) (lf 126456051843126)) (node (lf 128105521160359) (lf 6107586627) (lf 17249018081) (lf 128105521160359))) (node (node (lf 630829) (lf 828762948696850582) (lf 69825364451407) (lf 1089588)) (node (lf 6715326495144419672198) (lf 13624713411) (lf 131407277777063) (lf 15033171985)) (node (lf 11208532131) (lf 7315529805) (lf 7449976913) (lf 128656283091016)) (node (lf 3020251173) (lf 14967054487) (lf 3260685) (lf 3020251173))) (node (node (lf 1695903) (lf 16711622839) (lf 9371954918371161129118) (lf 16643981317)) (node (lf 7969822190145161576584) (lf 918844288368394372) (lf 61030076801099) (lf 119856968712216)) (node (lf 3557138469) (lf 5436465223) (lf 136904835801273) (lf 136354475212896)) (node (lf 16040468655) (lf 16711884953) (lf 3178789) (lf 16040468655)))) (node (node (node (lf 303109) (lf 3959840803) (lf 122610379350219) (lf 3342661)) (node (lf 10403111059) (lf 69823216672815) (lf 843875) (lf 14630469639)) (node (lf 6375596055) (lf 40136872591368) (lf 1957999) (lf 14227767348)) (node (lf 127005338427555) (lf 6510223437) (lf 140754603065534) (lf 127005338427555))) (node (node (lf 79790579942186610048679940) (lf 279253966913945638) (lf 14832853205) (lf 3187075)) (node (lf 1237015) (lf 1515681) (lf 7248560196) (lf 426001)) (node (lf 15100813471) (lf 58829979623499) (lf 69826438291503) (lf 13422362682)) (node (lf 8560118005452542083208) (lf 46734814781461) (lf 3219847) (lf 8560118005452542083208))) (node (node (lf 13691388036) (lf 31339772813353) (lf 15101321435) (lf 1089594)) (node (lf 252219172996694036) (lf 1017924579749298371) (lf 1071984270166999206) (lf 15704342545)) (node (lf 11476983971) (lf 14027432139) (lf 60480387940400) (lf 123159530176596)) (node (lf 7315234853) (lf 14497136790) (lf 3244303) (lf 7315234853))) (node (node (lf 139273) (lf 12416524441) (lf 53332689952801) (lf 1187847)) (node (lf 50031738740763) (lf 56629748359235) (lf 131407546245347) (lf 136349643374616)) (node (lf 1368103) (lf 7449731147) (lf 136904768684216) (lf 139653412798566)) (node (lf 16040452263) (lf 119311307448473) (lf 3211559) (lf 16040452263))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1e082800500bd 0xf7a3c4c19d09c1 0x1774033478b819e 0x16f432085dc8f1b) (w 0x62c3c7c00300ce 0xbac3a947918312 0x1e5618783da8f27 0x1e223cbc2990b21)) (q (w 0x146c02f47898ada 0x16e431f85d08a37 0x1e6e001879980b2 0x1e7625a84b7002d) (w 0x2b43cfc5b90005 0x148426547a18b76 0x1e962df85d28f47 0x1ea62ee87a780b2))) (q (q (w 0x141c286836500bd 0x1eb6220805e8f57 0x1e6600181770f31 0x15ba3d7c5bd0005) (w 0x1e4c3af47b1895e 0x1ece0c2823e8f27 0x19a3dac0a50465 0x2cc39147b78bb6)) (q (w 0xd942c447b98df2 0x1ef629087728f77 0x1ea3dfc4b3002d 0x144427d47c18402) (w 0xe4c3e047c38942 0x7860f081cc8f83 0xf7206dc0db0481 0x128c00147c587d2)))) (q (q (q (w 0x1eea3e3c5bf0b7a 0xec42b5436386c6 0x1f2624f84c08f77 0x8ca3e5c2eb0985) (w 0xf7a3e6c21304be 0x129c2b547cf87ce 0x188e31e86228fa3 0x1f3a3e9c30f09c1)) (q (w 0x9dc2be47d5861e 0x7c00e82328faf 0x16223edc2150fb3 0x9dc2bd47dd8b52) (w 0x180631e86008fbf 0x1f861138225002d 0x8400f849f0985 0xf8a3f2c66f0fc7))) (q (q (w 0x14a42c847e788da 0x1fae1d083228fd3 0xf8a3f6c5b30af9 0x118c1ee47ef88de) (w 0x164a3f9c3e50fe3 0x84c11947f5889e 0x1fe600f801d0fef 0x164a3fdc3f30af1)) (q (w 0x85411947fd8896 0x20061f4857c8fff 0x15ea401c5b70af1 0x16b4402c4e90502) (w 0x11ac1a48426900f 0x17be32085ee9013 0x177603381030bba 0x202e2c983830b21))))) (q (q (q (q (w 0xf72406c30f07c1 0x112c2c7480f88be 0xdee1bd858e9023 0x1322409c453090e) (w 0x7f403d481585fa 0x206629f8590902f 0x167240dc30f09b9 0x207e239881d8a9a)) (q (w 0x132a410c19d09bd 0x1332411c49f0a52 0x127c2644825893e 0x163a414c529104f) (w 0x14a42c7482b8a7a 0x20be2258486905b 0xf12418c2d5062d 0x171c2f248338ad2))) (q (q (w 0xde41bd45c780ce 0x17960bf84ce86f7 0xa8c2f086390c2d 0xaa412a42a380ce) (w 0x20d625784dc8c2f 0x20de24e817f09bd 0x163a41cc17f09c9 0x65412b483b8a3e)) (q (w 0x1fe613187f8907b 0xf7a41fc30f07bd 0x15943e5484187d6 0xc3618684dc9087) (w 0x412422c2a90b41 0x109c1f18847813e 0x212e1f487669093 0x2136135803d01c9)))) (q (q (q (w 0xbea427c7ad0b11 0xab43e0485186da 0x94a429c59d0b42 0x6740e0485584e6) (w 0x28406b485784e6 0xb5c1b082fa8143 0x216e17584be90b3 0xb2242ec0b30461)) (q (w 0x2186362885f8552 0x1e7a431c3ed0d99 0xf94368479f8b76 0x219e0f681cc90cb) (w 0xf0a434c4210da9 0x113c434486b8166 0x174402c48698896 0x21be225842290db))) (q (q (w 0x1f406080c30f21 0xf8a438c67f0c8e 0x30c3c74873817e 0x8fc122814b043a) (w 0x91633f864700fa 0x8c243ac2a90b3d 0x98c4304877815e 0x902430c08b0112)) (q (w 0x183410548798426 0x8c243dc1e300fa 0x16417782190156 0x16f42e9861d0006) (w 0x6e412e887b0b7e 0x5fc16583550636 0x132c264855b0aba 0x191c045808700fa)))))) (q (q (q (q (q (w 0x1b42055c1ab0cfe 0x1b3417585d387d2 0x2ac360487b87e6 0x132c2ae814703b6) (w 0x14442908169097e 0x1b02055c6e10942 0x13f243ec2430426 0xc16684f910ce)) (q (w 0x17dc2dd85b90c0a 0x52c10d821d02f2 0x21941758862843b 0x16e63d4806689fb) (w 0x147c2ac882f0b49 0x16fc17387ae8ab3 0x2bc09b80de8b7f 0x17442fb805902f2))) (q (q (w 0x1ae40c785fd0b76 0x156c1f581db03ce 0xba41d086d10ac6 0x13ac12e86cd10b6) (w 0x5fc0a381bd0372 0x191c045808700fa 0x1b740d581690cfe 0x97443e47af897a)) (q (w 0x90c109821c905f 0xfac0ed86b904d2 0x216c1d086d10ac6 0x20bc0e184eb0d9a) (w 0x191c04580870f5e 0x6ac0b484a10cfe 0x13f436c84bd0dba 0x79c29285b8843b)))) (q (q (q (w 0x156c08a810d03b6 0xe8424384810ac6 0xf8c366844b05d2 0x6e40e184d909d6) (w 0x191c045808700fa 0x2fc25e81690cfe 0x16409b855889b3 0x19c2ed85bb0ba2)) (q (w 0x1ba412280c3052a 0x149429185270d72 0xe84368855b07d6 0x1f442d82e905c6) (w 0x12f4250867f0c8e 0xc3c19a424583b6 0xba6046808709d6 0x17fc2acc6410b79))) (q (q (w 0x51c0c780c10006 0xfac12285270d72 0xe8436885630ab6 0xba4366885b05c6) (w 0x1b6410e84d904ba 0x128433f864709fa 0x12f417086dd0356 0x91613981b8843b)) (q (w 0x21c10e86c5033a 0x1b740b486e10116 0x144425f421d8156 0x87437082e98942) (w 0x13a414081c2843b 0x2ac36e821d0dca 0x2ae0b4808b010e 0x128428982ed097d))))) (q (q (q (q (w 0xecc1da879a843b 0x13f6288885a89b3 0x2ac35e81750d81 0x144e22584208157) (w 0x6e2293c2990d91 0x16f60458087033a 0x9023d7c3a10ab5 0xbac3f5482f8436)) (q (w 0x218e25c856e8fd7 0x1b84432c4a10981 0x144437048678156 0x148c2c7486790ce) (w 0x21fe0d084e090fb 0x2206225851f0b39 0xf02441c2950b25 0x5d4119488585d6))) (q (q (w 0x192c25887be910f 0x4c25c47bf8d02 0x84c2b548898022 0x127c0c484ca9117) (w 0x223e06780f6911b 0x141437048918d72 0xcf424e84f70a3e 0x13de20b856b0b1e)) (q (w 0x21c12e826f1121 0x112c27b48918112 0x9d407b44f78762 0x2240438893819e) (w 0x225443586b8912b 0x161c27b48978852 0x117c36a86d10852 0x1b0444b86c50426)))) (q (q (q (w 0x1b5436883b10916 0x1312245c6e908be 0x20b436e44f782ea 0x22661d08480912f) (w 0x8ca44dc1850995 0xfcc2bf489d8166 0x139c1f98338913f 0x23404388a1861e)) (q (w 0x229629385929147 0x2292453c50f097d 0x1432454c6e90896 0x5425a88ab83a6) (w 0x112c44b48ad80d6 0x20ec28648af8dd2 0x12bc2b7822503a6 0x1ba4225806b115e))) (q (q (w 0x1b14225887d0dc2 0x16c224841f1152 0x1122245c6e90916 0x16c245846308da) (w 0x20ee17083328917 0x15ba454c1750f91 0xb841e748899112 0x22c60678840915f)) (q (w 0x8ba457c0a5115d 0x1b040ba88b38426 0x15f412e82770d8a 0x167a45ac5a707d2) (w 0xbdc1e748b7852a 0x192c06b80130132 0x22e6034868100b6 0xc5c1e780130175))))))) (q (q (q (q (q (q (w 0x13a445c83df1062 0x1af414284ed04f6 0xfa42be8579116a 0x1b4340864b0b4e) (w 0x22e613f84f0916b 0x161c28548bb861e 0x1b8425b856f02ca 0xbc400b834d05d2)) (q (w 0x1f3c19980c905c2 0x1b4340864b1176 0x2264366808d010e 0x122c02d846d116a) (w 0x10a422584630db2 0x16ec0c587b69177 0x16436e85d10996 0x1b8428c85570f62))) (q (q (w 0x15bc24e82e9097e 0x1f3c19980a105c2 0x21c03e80690d02 0x1b1433f8647011a) (w 0x19c0bb87a88b77 0x1b040c58213046a 0x191c03e849f099a 0xf3c05286dd0cfe)) (q (w 0x16ec17e8327061e 0xe6c1cf8137026a 0x22ec35c84810906 0x122c44c86cd0d8a) (w 0x10a422584630db2 0x112c44c86cd07ce 0x118c36c84290916 0x12fc2ab8480846b)))) (q (q (q (w 0xc3c36e849f0992 0xcec19c82e105fa 0x112c046808707ce 0x118c36c84290916) (w 0x148425384c88b77 0x1ea618784f08ba3 0x9242b787bf09e1 0x9cc3d487cf01a6)) (q (w 0x226436685bb046a 0x112c23186d9116a 0x217a11ac48b0852 0x92604580890b52) (w 0x3e41ec83c90665 0x234044808701ee 0x8c21e4c48b07ce 0x1b04109848301b6))) (q (q (w 0x9a42d482c9052a 0x92436283c90d72 0x1b9444c86cd046a 0x10a40458089116a) (w 0x118c36c848b0896 0x10fc221847681b7 0x8d6245806d00d2 0x21c067827d01ed)) (q (w 0xa5416443c98112 0x36e06d82348917 0x141211ac2630d81 0x26406b45bb8aaa) (w 0x39e034868101ce 0xb223d4c82f0d91 0x22c04482a904ee 0x5d435e47b78b5a))))) (q (q (q (q (w 0x22d605f824090bf 0x15ba45dc5110981 0x22424548bd82ca 0x16a442248bf8116) (w 0x230e11a86c51183 0x168410d82950481 0x2fc46085a90d8a 0x1b241f486e51186)) (q (w 0xa642c948c581b6 0x2326299858e918f 0x1b34465c4291131 0x1ba4466c44f07ce) (w 0x17d409c48c5918a 0x233e03385e10c72 0x1b12466c8cd0db1 0x37414a88c10f52))) (q (q (w 0x16a424483210b42 0xf8c46183a105fa 0x36c21483e70d9a 0x233437486b90db2) (w 0x3741f486e481bb 0x11241f586d9118a 0x1b0206ec6d500b6 0x19a462c25d10c2)) (q (w 0x144443245df8bbe 0x23461d88884919b 0xf941f686d10d9a 0x37636a842901ba) (w 0x8d611a88910d89 0x15aa448c03d0361 0x229436248d3893e 0x1b54227857d04ee)))) (q (q (q (w 0x3742d984430db2 0x168415a857c914b 0x36c2d988a50dd2 0x22d41ee48a581ba) (w 0x235e17e83da91ab 0x113c44c87950d99 0x167244bc44f112e 0x132428f88d98b52)) (q (w 0xf6c17e849f11b7 0x110c36c88970dd2 0x36c06e84290daa 0x6e442f823291bb) (w 0x8940ad80e70d82 0x5c2b7821102c2 0xf3c05280990f7e 0x1b743ca831305ee))) (q (q (w 0x230c1ed83dd11ba 0x21c325868100b6 0x1b9444b86e90116 0x37422186d9114a) (w 0x56e21480db0daa 0x56c22485b50931 0x234044805b01ba 0x159c26440dd81b6)) (q (w 0x150c14a86dd0482 0x16a42ce85a10a3e 0x4c04f8427069e 0x230436280d704d2) (w 0x1a04036805b0d72 0x56e05f82fd00d2 0x168446282950f51 0x33c36287a98b52)))))) (q (q (q (q (q (w 0xf6c1ee80bf02b6 0xc720adc0db01ba 0x225e1d0885f85d6 0x230e18788a58d9a) (w 0xf6c17e88290dba 0x10ec36c843f0da2 0x56c37480db01ba 0x237617583c682b7)) (q (w 0x167246fc51f0ab5 0x16842a948e18a86 0x15bc127824d09ca 0x5a126c06b00da) (w 0x34c11288490696 0x9342b788e387c6 0x1efc034864b0d02 0x102c18783e301a6))) (q (q (w 0x3740ad85710876 0x1f823dfc58501b6 0x217a3f0c64b0d02 0x1b341f183a105fa) (w 0x36c3df83f5019e 0x10ec36c86d102b6 0x230437447bf81ba 0x1b7417e84c90a52)) (q (w 0x1e7443348e5893a 0x1a0447283e301a6 0x1f842b748e58c96 0x23a6137885c91cf) (w 0x1ae42b782110d82 0x1efc47283e3019e 0x23ae06d815b0da2 0x239c17e83071149)))) (q (q (q (w 0x36c3df88e511d6 0x10ec36c86d102b6 0x236437447bf81ba 0x132428f8529114b) (w 0x36c36e82fd093e 0x239e051810491cb 0x1b4417e88c311c9 0x230e06e843b0db2)) (q (w 0x22fc472c5a90dd1 0x1b0413182410532 0x28407582110d92 0xf8c05f868100d2) (w 0x36c3df815b0d8a 0x1682075c8c30ade 0xa5406d88bf8b52 0x230c29386e89187))) (q (q (w 0x1b7425786e08a4f 0x1644461c5290a46 0x1b7440a884891d7 0x147c43384af0a06) (w 0x1a447586e90b4a 0x3ac293849d01b6 0x56c06e87bf0d8a 0x36c05f87a88a07)) (q (w 0xbf446d47a98d8a 0x127406d87a907c6 0x1a415984af0dba 0x140c3df80eb00d6) (w 0x37421f815b10ce 0x56e1f3879481d7 0x15f2159c5ad0b39 0x5d43e645038b5a))))) (q (q (q (q (w 0x1ae435e87a98166 0x15f436082830502 0x10fc36886c50b66 0x1efe06e80eb0dca) (w 0x1f5c07585b30dc9 0x1efe07586e50f7e 0xbf41d0887b0639 0x1b3406e843b0db2)) (q (w 0x3ac37287bf07e6 0x21ec05584c28f9b 0x902424c49d102b 0x149c360821304c2) (w 0x1a043ce80d30d8a 0x1efc1fb86b90c96 0x1b943e683e3017e 0x1efc42480db01d6))) (q (q (w 0x2052293c0eb0dca 0x192c47186e1094e 0x1f341f180690142 0x149c2b7868101b6) (w 0x3ac37287bf07ee 0x15cc126479d81ba 0x238c3ce86dd09c2 0x149c2b780a1049e)) (q (w 0x1efc1fb87cd07c6 0x192c34080eb0dca 0x3ae06e80db00d2 0x8ba126c5a91189) (w 0xa41e84527842a 0xb5c1a7479d804a 0x176e31f85da8f7f 0x1f3624f84a10ef5)))) (q (q (q (w 0x15e240ac12b07c5 0x11d42d0484987d2 0xf3246dc2b1118b 0x84c39648e387d2) (w 0xa41e748eb842a 0xaac2cf48ed804a 0x205e01b881691df 0x94a478c49f10b5)) (q (w 0x17a479c2c10576 0x111c02f48f5888a 0x21fe259887e91ef 0x23e6210836300bd) (w 0x68412d48fb887e 0x86c14c828e91fb 0x24060ce825291ff 0x130426284a305dd))) (q (q (w 0x241624f84ca9207 0x227a483c4ed0b01 0xbf4414489f89da 0x242e29488109213) (w 0x163a486c44b07b5 0x113c464490f889e 0x13b41f985809223 0x245617e84dc9227)) (q (w 0x2f20acc15902f5 0x14443b149178136 0x1876320861c9233 0x8fa48dc0a50461) (w 0x20d248ec1e503c6 0xb4c181491f861e 0x248624f84c90ad6 0x82c02c87a50c19)))))))) (q (q (q (q (q (q (q (w 0x15662ac80028f4b 0x15f2491c2050ac1 0x15f2492c28107ee 0x159425f492787de) (w 0x43e08782309253 0xa84495c4550b25 0x7cc0f8823e925b 0x24be23185a083e7)) (q (w 0x8ba2edc5db00cd 0x10c07c493183b6 0x12bc2a285049267 0xc5427249358692) (w 0x24e602180f6926f 0x1efa42cc02910b1 0x9448b47bf86c2 0x5ee013817a922f))) (q (q (w 0xbea17bc02905ed 0xdc0d342fb8052 0x6a601b81a8834f 0x6920bec02702f9) (w 0xd406b41a5806e 0x1f0601c87c081af 0x7820a1c0890285 0xcc02341d583aa)) (q (w 0x1160198044808f 0x2f20f0c08b041d 0x9405d40bd804a 0x83e04683a88177) (w 0xeba1d4c08d0755 0xcc02443ab811a 0xbe601482f88093 0xeb218bc039062d)))) (q (q (q (w 0xd405043ad811a 0xebe01488508143 0xf22418c0391061 0x6c02043c987ee) (w 0x6e00d803e8083 0xbba01fc0850745 0xc418242ef8042 0xc0e0188302860b)) (q (w 0x6420c9c02f0325 0xbc0c64191805e 0x63e017818e831b 0x5e2063c02d018d) (w 0x20c1054179803e 0x2de00e80b68417 0x4e209dc0810275 0xb406241398102))) (q (q (w 0xe8e12e8860818b 0x214a428c22511f9 0x28c44448538072 0x1e4601787908147) (w 0xa430c4a10f75 0x170c00145c18b82 0xe2e280028b87 0x1622e2c5d700b1)) (q (w 0x176402c45d58baa 0x175e2f0806680b3 0x88a033c5e300cd 0x18fc2f442238c2a) (w 0x178631f85fc8bb3 0x179a2f1c63f0c09 0x19042fc45e78c82 0x17e632086068bd3))))) (q (q (q (q (w 0x17322fec6410c4d 0x18f42f645cd8c7a 0x17ee31e85fa8bdb 0x170a2e0c63d0b81) (w 0x18e42e245c38c72 0x175e31c85d68b8b 0x19a302c6370c55 0x18642e740678c6e)) (q (w 0x181e30c86128b9f 0x162001c6190005 0xd400b40598c32 0x1ce0398016806b) (w 0x5a019c033002d 0xe400b4037806e 0x1be03780168073 0x5a038c071002d))) (q (q (w 0x1a8400b46138d02 0x186634a80168c2b 0x5a313c689002d 0x1a1400b462b8d52) (w 0x18e634680168c6f 0x5a31ec699002d 0x1ad400b463f8d5a 0x1a0635880168c83)) (q (w 0x5a342c6a5002d 0x1a7400b46898d22 0x2e005807a802f 0x1ea006c00d00f5) (w 0x191403d400f801e 0x106015804080f7 0x10200dc02b0035 0x1fc00d404180fe)))) (q (q (q (w 0x11e01180468037 0x122022c0230089 0x9c0ac40498046 0xce011803282b3) (w 0x1ea309c64b0c25 0x19a430a407b8c96 0x186632f86188c2b 0x18aa313c6530c4d)) (q (w 0x193c31b462b8ce2 0x18e632b86388c6f 0x18fa31ec6610c79 0x19f4320463f8cea) (w 0x191633c86808c83 0x1a22340c66d0d09 0x199400b46858cb6 0x1a26273857e802f))) (q (q (w 0x17a346c2f70795 0x1a461e783cd06da 0x139234ac6530d7a 0x96234cc039006e) (w 0x1a761148035006e 0x137c272832b09e5 0x1a9606982548d43 0x8a600280070451)) (q (w 0x1dd2024c0870091 0x13541ef46a98f7a 0x11dc03a812d0aaa 0xf41904555872a) (w 0x1ac625084be8d5b 0x13e235ac1290209 0x21f439c47bd8a42 0x231c3774889918e)))))) (q (q (q (q (q (w 0xd41ef48fd8de2 0xe34455493b8072 0x231c3c2493d80f2 0x139249fc73b0e96) (w 0x1a423b419f833e 0xf40d9494180da 0x99c375494384e2 0x9c4377494584d2)) (q (w 0x1c024a2c9450e0a 0xe6c2dc48fd91fa 0x4dc09a8947873e 0x1b8c37f84830902) (w 0x252633b87770d5e 0xe261c483910671 0x252e2398475001d 0x25361e782d507bd))) (q (q (w 0x1c124a7c21b047d 0x1c624a8c70304c6 0x99e4a8826704da 0x120c40984350b71) (w 0x24c1ba878e92a3 0x105c25184a50902 0x10ac2b583c30832 0x164c14e829b06eb)) (q (w 0x254e34386510d76 0x17d409c81070831 0x1204241837b0bae 0x4e24aac3b10856) (w 0x255437b49578be2 0x256634186b70df2 0x1d824adc0b3110d 0xbb41e0495d893e)))) (q (q (q (w 0x17d24b0c43512bf 0x16222e2c1390b8a 0xdb42c449638a1e 0x25961b182df06de) (w 0x177a4b3c225034d 0x146c2c449698bda 0x25b6141857c92d7 0x1db24b7c2150ad5)) (q (w 0x127c250876b0a86 0x25ce136852692e3 0x3430a497582ea 0x1b5636a800f0016) (w 0x25de13e84090af9 0x121a4bcc8f712d5 0x15e24bdc0850102 0x25fe1fe897d89ce))) (q (q (w 0x19f437489790f05 0x260e1d083209303 0x1e6a4c2c40112d9 0x25e439341018202) (w 0x2626250856a930f 0x19e437289790f01 0x263614d85b89317 0x148c487498f853a)) (q (w 0x1b744bc877a9323 0x1b344bc49938ce2 0x9024cac7570cc2 0x10ac1e149978532) (w 0x266e43e87629333 0x9520b8c171045d 0x4b423b499d819e 0x56c3ea881b072a))))) (q (q (q (q (w 0x26861ce8480933f 0xfac1e549a3885a 0x269e09c8488934b 0x12b44d4c3b70ad5) (w 0x26ae06783dc895b 0x9b411749ad87d6 0x26be10a871702ea 0x22be26188af0465)) (q (w 0x8544d8c1750942 0x26041f4857d04ba 0x1cac38b89af0f0a 0x15f412e88ae9303) (w 0x5d411749af87d2 0x16e24dac2151367 0x26ba2dcc6db0d4e 0x113c3b784a102ea))) (q (q (w 0x260410a897510fa 0x177c14e8592936f 0x113c487853b0a72 0x26e646387048a73) (w 0x17040b781cb02a9 0x8542b584ad0772 0x14ec30081910942 0x26e411c890f0a72)) (q (w 0x1a1c32886bb1222 0x26044db870d089e 0x194c4bc87128323 0x26ba29cc1910d7a) (w 0x262c24f8175042a 0x1e412581a48a77 0x4b42aa847709ca 0x5416a894d07b6)))) (q (q (q (w 0x238c1e7844705ee 0x22bc119849d014a 0xc120d2c25d07d2 0x6942be424b8596) (w 0x8541f4884912fa 0x14ec4c5899302ea 0x6460c8853912ea 0x261a0d2c3b90b81)) (q (w 0x195c36087211322 0x1c3a0c8c9810322 0x9741f482151362 0x14e44bc87748a73) (w 0x1b6433683e90afa 0x14e44b987768a73 0x644387872302ea 0x113c1d889528323))) (q (q (w 0x14e610a870b0e1a 0xec429dc42b1109 0x22be1fb896c8aab 0x10d44d0494d8dee) (w 0xecc1da879e92a7 0x25ce13589b492db 0x9dc2be83f70dea 0x23f24c0c8c70e62)) (q (w 0x15f443587d70506 0xfdc435895891fb 0xec443548fd91fa 0x10ac47e49598856) (w 0xa6c14e89810762 0x1d40d348fd8b26 0xf74189831108ee 0x25644aa498187be))))))) (q (q (q (q (q (q (w 0x1d9435786e3130f 0x164c14d829d11fa 0x264e135895a91fb 0x9dc2be83f70dee) (w 0x23f43ae876f0e66 0x227247ec215118e 0x264c4a649a184d6 0x1e5a4a6c44f042a)) (q (w 0x25343b749938a52 0x23f647e844f0eba 0x14e24a6c42d0f4d 0xefc26149af92ea) (w 0x26de11989b18aca 0x9b40b8c21502e1 0x10dc21a87a69377 0x14e44d788fc937b))) (q (q (w 0x22bc38045398322 0x10ac1d8886b11fb 0x25d43c249af8ece 0x1c5c3b889af137f) (w 0x1dca29cc1910a72 0xfdc37c49af8a52 0x270612e826b0afa 0x8cc05988af0df1)) (q (w 0x1c3c0ba89c1042a 0x270e29187969383 0x64429c89c10ebd 0x257e218895e9383) (w 0x2d4056879f10da 0x26ec11984a3094a 0x1a8c10a81750ad6 0x9b41d886d70cd6)))) (q (q (q (w 0xd4c1bf898c938b 0x105c2c9858f01fe 0xdfe1d883c10832 0x1da44e089c50eed) (w 0x64429c875f0e1e 0xa6c1448374882f 0x113c20c859301fe 0x1afc390842b0762)) (q (w 0x1c7c39186550d16 0x3fe0c884170e56 0x15f4052825d0461 0x17a0c8c3e911c6) (w 0x10fc3ce83d106de 0xdd604d86b48513 0x17c1b18417884a 0x1e74144c8fb0512))) (q (q (w 0x1efa29cc43f0b12 0x10fc0c848fb871a 0x1eb44b54191842a 0x1b4443e8763131b) (w 0x1eb447c49c18cca 0x19944e089c78896 0x7b42ee49c18da2 0x6460c889c08bbb)) (q (w 0x64437485390ecd 0x1af4144419181fe 0xa2621f85890f3a 0x112c43e49c9936a) (w 0x1b944c588f91397 0x1e7414489c904da 0xe7c2ad4289887e 0xa244e049c98a2e))))) (q (q (q (q (w 0x26fe4df87168513 0xc4c27242898512 0x273601e83229383 0xda4e7c9c90f4d) (w 0xa224e8c00f0016 0x8c20c8c0ff0322 0x1c4a144c215016a 0x194c35e8523131a)) (q (w 0x194c4e3858f13a7 0x2cc46e49d58d7a 0x156c103894693af 0x22bc32742078aba) (w 0x1eb44edc0b313b3 0x27762c480eb0462 0x277e293817513a9 0x13124f0c3f312f9))) (q (q (w 0x12bc28349e385d6 0x22bc44e864e93cb 0x3ac4ec87ac93cf 0x22bc37e49e98b12) (w 0x193c4bb866093d7 0x139c3ef49778cb6 0x146c39c87cd0eae 0x130417584a112ee)) (q (w 0x1ae24bbc50f098a 0x25da1e4c6c50792 0x97c4f483c902ea 0xf264ea89df04d6) (w 0x26f44bbc37b0901 0x27562f885f30bb6 0x9040f989690189 0x2b435786e312d3)))) (q (q (q (w 0xf024efc2150462 0xf0a172c3b305ca 0x17044f4c3b5015a 0x1e3443689bd05ca) (w 0xa6c4f6c5db0bbe 0x163c2c8845508a6 0xbb41e349ef8512 0x176c3c6886d137a)) (q (w 0x5bc4e989ee93e3 0x1a1c32886bb02ee 0xb442b549ef8a4e 0x79c0f881ae85a3) (w 0xbac42183c093e7 0x27d625087809087 0x127c0c98209035d 0x6ca4fbc56b094a))) (q (q (w 0x12220d9c07f0106 0x26f44fcc139073e 0x176c3c685f110da 0x164c22a845313e6) (w 0x5c414487d90b22 0x27ee10a82330166 0x25464ea813912a1 0x271a4eac9b513dd)) (q (w 0xf124f7c6e50cf2 0x148c3c049fd85d6 0x19e4427851b13ff 0x27be4f7858f0dca) (w 0x210c26285191379 0xc544e84a0185d6 0xfd441f4a038342 0xf8c23589d0907f)))))) (q (q (q (q (q (w 0x27ba501ca030342 0x27be4ea83c904da 0xa2c23f8111128d 0x163c1de83bf02ee) (w 0xba426087c30ab6 0x146c38984a10ad6 0x8544e9884f0a1e 0x194c34386510d76)) (q (w 0xa2e14d829d0d7a 0xf1c2b2822d0f95 0xbac18e847b0782 0xf7417e83f50e12) (w 0x1bac22580cf07c6 0x33c41f43bd84de 0xa2c1de8592877f 0x27544f7871504ce))) (q (q (w 0x256c380428b8792 0x25d43c28215115e 0x9ac47e43bd8e2e 0x1c5c4ba8785077a) (w 0x6460c880ff0516 0x1ffa145c15f03a5 0xef60ba826b0166 0xf261d983b50ab1)) (q (w 0x1dd223fc9bd10d6 0x21943ba47ff8a46 0x5d4427898d0a1e 0x64438786d90cda) (w 0x12940c9419181fe 0x23f61da80c68327 0x16fa3e3c4a50f8d 0x1f1c2b584c3043e)))) (q (q (q (w 0x274e18784e48b7f 0x27c408181d90521 0x130406380df026e 0x17bc2b28569076a) (w 0x7662ef85ed0f1a 0x1c944eac30f07c5 0x37c38e8921017e 0x16fc23e82eb0442)) (q (w 0x18940ec83c3078a 0x114c2c6878d0b8e 0x1afc34586550896 0x11f614d8299053a) (w 0x16fc301822113ed 0x180e3c6806713e2 0x2a443682e50ab1 0xf241e140a98162))) (q (q (w 0x176c3c689bd0152 0x5b4172c1730153 0x884049828e9243 0x24e4d8878d0b7e) (w 0x2fc067882f0e31 0x180a2dfc3f507ba 0xe0c0ec83c3086e 0x1c920ecc9f308aa)) (q (w 0x8fc0c2817f13a6 0x16fc37681d90436 0x1e340498a010e3a 0x1afc345865513e6) (w 0x112c2c883830a3e 0xc7a049c59308aa 0x1b044e341d985d6 0x1c9c291858f0cae))))) (q (q (q (q (w 0x180e3608657131a 0x1c9a417c5230b21 0x14a439249c78a46 0x27c6250872693df) (w 0x1caa4f9c9470901 0x3fe07f81910c06 0xf220c8c45312ed 0x2b4081460382de)) (q (w 0x25de10a82890462 0x1e341bd8139090d 0x1e9c3c684530be6 0x27de14d829d02e2) (w 0x26b2500c0cf01e9 0xb5401b4a058896 0x96411282270796 0xfac06782551082))) (q (q (w 0x1fe63fc8658940f 0x282635b80bf01c5 0x282e39d8a050dfd 0x189a506c00d0c89) (w 0x2540814a0f801a 0x14a43b0411b8236 0x176c08589569423 0x42e4bd81910906)) (q (w 0x89411389810d39 0x255e067825904aa 0x2c007800d0c71 0xa6446a49818d82) (w 0x26b438c82670436 0x281a46ac44b07d6 0xa944c04a0784ea 0x265e10d89969427)))) (q (q (q (w 0x285614e829b0f19 0x285e09c89470911 0x115450cc5db0be2 0x1a9a50dc29b08a6) (w 0x89c34e8313099e 0x33c12a83e3044a 0xc4321802f0d06 0x163414a844b1436)) (q (w 0x269e2f889a69437 0x286c13a86831431 0x286614d845308aa 0x2864010801d078d) (w 0x9b41d087589433 0x17c409c848902e2 0xa6c22984550bb6 0x1bfc06783dd07ea))) (q (q (w 0x286422589bb0d5e 0xb6c1d0863c9433 0x122408880fb084e 0x89c05e80ef0262) (w 0xfd41f18255044a 0x12413a80cf07ba 0x112c06783dd07ea 0xa22088c0b5052a)) (q (w 0x44437f4a1b84da 0x27ea088ca191436 0x1a5a4fdc26d02ea 0x27ec50cc02b1306) (w 0xe842ed89a6943b 0x287435787590a62 0xf741f183f505fa 0x114c22a844b019e))))))))) (q (q (q (q (q (q (q (q (w 0x1bfc34189fa934f 0x27941a749a7934e 0xb6c1c583f5062e 0xf741f185830882) (w 0x3ec0678423084e 0xa3414786ff038a 0x112c10a89a71436 0x20424449a78a3e)) (q (w 0x44608889e5810a 0x4442c889e5134d 0x294443411181fe 0x122409880ef134f) (w 0x1243a782750742 0x9b406783dd07ea 0x112c08887650dea 0xe7c3d34111842a))) (q (q (w 0x120c24081390be6 0x9b44dd8a1b0fb6 0x141a50fc593053a 0x41c28d8291038a) (w 0x41e10a84830272 0x1a7450183130fdd 0x96442882270346 0x1df43f7c0cf04aa)) (q (w 0x1b9437f82750a52 0x164c14a8a1f0cf2 0x41a501c97b0b1e 0x176c3b085f1095e) (w 0x1a6c4cd852f0a52 0x280c36886650d9e 0x163c14e829b0a3e 0x1c42083c1110b26)))) (q (q (q (w 0x9d43f782590bca 0x194c35e82950b1a 0x112c06783e305fa 0x172400d83208223) (w 0x266e1d085310bb6 0xbf438481110b22 0x33c1ee83e307ea 0x1aec225845508a6)) (q (w 0x1c42501c6eb0d0e 0xa5413a85290fde 0x1bac50185930b1e 0x41e08386bd0ca6) (w 0x2a4016802b01c1 0x26ec3ed823302d6 0x280e059826b042a 0x1b3c33189c910d9))) (q (q (w 0x21de10a88769443 0xa6c2c685db1441 0x1a6c367845308aa 0x29c081828e9443) (w 0x1e342f78887042a 0x21dc51085910a62 0x1b3c34d87651376 0x103410a826b077a)) (q (w 0x157a510c45308aa 0x23a4385455f8416 0x8545108a238e2a 0x27940c88a029443) (w 0x5c406c89489407 0x164c14d829d1406 0x21dc4f9494984d6 0x1b3c34d87651376))))) (q (q (q (q (w 0xa7413589490cc6 0x288c4a4c5930536 0x41e10a81071442 0x176c4fb85f113f1) (w 0x115414c829b0d1e 0x27ce13687db08a6 0xb401782470d1d 0x286c4f989f993f6)) (q (w 0x277c3cb49f3842a 0x277e39d829904be 0x2794229845513e6 0x904048888693e7) (w 0x24614c879712d2 0x1a6c3b2873104da 0x115410a89f30d9e 0x73c14949f388a6))) (q (q (w 0x17bc2fc85230206 0x7cc06081810f1a 0x1e5c43b8241129e 0x1d9439889bb0532) (w 0x9ac1de86cf0d36 0x1154206821513e6 0x51c1e4410388a6 0x2cc435878d0466)) (q (w 0x27a44b4894f03e6 0x1c1413382990f2e 0x194434387150e16 0x115422981030d76) (w 0x252450f4103842a 0x24fc38287310d86 0x40e0838103118e 0x89411382db0071)))) (q (q (q (w 0x33c210825507c6 0x2854321868304ea 0xfd450e4107852a 0xc434180cf07ba) (w 0x1f6c4de810713f6 0x112c214826d1376 0x9d43f7410788a6 0x1b9433c82951293)) (q (w 0x3bc15e87ee93e7 0x12418b80cf04ea 0xaf61fa82db0716 0x108c1ee83e3122e) (w 0x1b9437f80cf0842 0xc843654a038cf2 0xfd4510c2fd143b 0x1adc06783dd07c6))) (q (q (w 0x10a4501810700fe 0x2852083c47b0896 0x27e4501c2990d1e 0x9b44dd87db137a) (w 0x11544ef8453042a 0x28841f149df88a6 0x2fc0c286db107e 0x9b414c8241129e)) (q (w 0x1fc37186c30d6e 0x112c10a810713be 0xaf41f1410788f6 0x73a15ec0cf07ba) (w 0x148c0c0878d0bf2 0x1e5c4a781f30526 0x245c15e87310532 0x26ec210842301f6)))))) (q (q (q (q (q (w 0x1a6c3b286f504da 0x41c36886650d9e 0x11542258429042a 0xd743d3410788a6) (w 0x20fe2c68a150ab6 0xd640b581530985 0x1e342fc87a7039e 0x164414985230a62)) (q (w 0x108c07d8877107e 0x1b3c34d87651376 0x41c13583bd0cc6 0x11542258429042a) (w 0x1c12083c47b08a6 0x44614782990222 0x3ec08888e90dd5 0x41c38a870b0846))) (q (q (w 0x41e21482150896 0x9d43f785290d4d 0x190c33f868f0d06 0x26ec3ed897b12a2) (w 0xa542c788c704da 0x4462c9829b053a 0x1bfc29489f30ef9 0x231c21b81110e76)) (q (w 0x121a088c58f0b26 0x43c0a9c139128e 0x14bc2eb85f51376 0x1b3c34d876504da) (w 0x163c10a81110cc6 0x4462c9829b053a 0x1e9c1ae835909ed 0x14bc43b878d12a3)))) (q (q (q (w 0x1b3c34d87651376 0x44413583bd0cc6 0x164c14d829d0b1e 0x25dc0eb82908223) (w 0x1baa4bbc2150a4e 0x194c35e82951292 0x1c4446387050b26 0x25da4a4c58f0a52)) (q (w 0x17bc4de894904de 0x1c54385852f0f1a 0x44435d86510d0e 0x164c2c7829d0536) (w 0x3fc2068103020e 0x26f42fa8a168207 0x27ec14d8a150bae 0x1dbc1de89bb1436))) (q (q (w 0x1a7c369870d0eba 0x113c22a84530cce 0x4464bd8a1e820f 0x1dbc35786e312a9) (w 0x164c14d829d0222 0x1dbc13689f68223 0x10d4333869f0da6 0x164c088842b086e)) (q (w 0x85408582308223 0x42e2c9829b053a 0x10bc4a649498d36 0x14bc50a89bb1292) (w 0x1a6c3b2875d04da 0x163c08886630d9e 0x10b424041118b26 0x21dc50a87a7128e))))) (q (q (q (q (w 0x1d943ae89bb0a5e 0xef433186cf0d36 0xa742c7811104d6 0x1c2a088c5930536) (w 0x1aec343870d130e 0x164c14e829b0222 0x116a081c103020e 0xa74083c5d70c6a)) (q (w 0x17943b941118536 0xe0406787ef04b2 0x163439a82750222 0x1b5c35182950532) (w 0x103437c86d90cda 0x160c48b84228223 0x1cd42868507057a 0x47c1498241038a))) (q (q (w 0x1dd42578107023a 0x147c29185310ee6 0x4442c8880b0fd2 0x19b436b86a3042a) (w 0x112c387826d0db2 0x1772088c40d0df2 0xa3c14680ad023a 0x1da208ec2150462)) (q (w 0x1c3c07f8111138a 0x1d7c10a895b0ebe 0xdfa088c70f04da 0x9d43f787690862) (w 0x1b6433686a30df2 0xa243d387350ee6 0x19ac38789bb04da 0x14a450a895b0dae)))) (q (q (q (w 0x164c2c782950a5e 0x1d7c1368111118e 0x1a8c36b870f0eee 0x17a081c2150206) (w 0x13d41b087bf00da 0x5ac05281cf07a2 0x85429382310522 0xa6c50a85f90f3a)) (q (w 0x26ec10a828f08a6 0x26b4347411184da 0xb401786830486 0x85413681110523) (w 0x23fc38241118896 0x44415ec6eb135a 0x108c21080fb0896 0x4464f2844b087e))) (q (q (w 0x26b413680910e65 0x44434f870d0dee 0x113c225821513ca 0x43a048c45308aa) (w 0x2dc119410f842a 0x148c0e7800102d6 0x7b43c685e70bf2 0x85441f85910526)) (q (w 0x11ec22984550776 0x112c214842301f6 0x9b408787db1376 0x112c10a826d0522) (w 0x108c07d82bc8003 0x269c1e640b78896 0x435b83eb0223 0x10a410a80b704da))))))) (q (q (q (q (q (q (w 0xfac13681108003 0x854000870d0dee 0x40c0488429089e 0x10fc48d83cc8003) (w 0x2de06980ba8123 0xbf417083e307a2 0xf41ce83210646 0x1b3402f416b81b2)) (q (w 0x28543d3835102d6 0x112c21f879d08a6 0x7b60188a1882d7 0x1e9c1ad89cd0e5d) (w 0x28544a3820702d6 0x114c22a83e703da 0x5ae2c6829b0532 0x29c31885d9018d))) (q (q (w 0x279407280e30872 0x9bc040804f00fe 0x8540b58090840f 0x5ae13788770fb6) (w 0x5ac34f89cf1429 0xeec14c858d040e 0x1f6c2298455089e 0x5ae4dd826f10ee)) (q (w 0x10fc21180fb051d 0xc8a103c44b042a 0x1d4401e83210496 0x1dac2ef815b0c46) (w 0x1b4c2948531128e 0x5ac2c882070d3e 0x113c22581031376 0x21dc3ed845308aa)))) (q (q (q (w 0x82a0b5c00104de 0xe842ad856103ba 0x16340338611040f 0x1aec22984550536) (w 0x3ec384828f0d0e 0x10fc048842307ce 0x40c10a816b0e1a 0x4137844f0896)) (q (w 0x1e9c1a8805e8003 0x1b9433c867710ee 0x9ac0b8826b0dc6 0x114c14c8a151416) (w 0x17a048c6e30d5e 0x148c3c0816b868e 0x10fc21080910b22 0x1c543b786790dca))) (q (q (w 0x40c225844f0002 0x43c2fa81528003 0xa6c14e810b0bae 0x2462c7852f0b26) (w 0x1202085c09b0175 0xa744a38a1512a2 0x242087c97b0536 0x5d40d8409192f6)) (q (w 0x6c6015802f02a7 0x163c2c9852f021e 0x9b443b87db1376 0x15bc25b87be821f) (w 0x92e35a8225084a 0x2443418a070d1d 0xa54463843f0f3a 0x9b44dd87db0b26))))) (q (q (q (q (w 0xaf61f589568523 0x190c341868f04ea 0x1f6c4dd82910122 0xa54463826d021e) (w 0x24608180010b26 0x74c34a81a30d41 0xd2c212850d0216 0x15bc11382250c4e)) (q (w 0x13ca087c4af087e 0x11dc26e812d0f9e 0x189c148c93d0626 0x43c2b78227044a) (w 0x93c272410f895e 0x189c1bfc31307c6 0x147c2b78227044a 0x1c4425788c70e0a))) (q (q (w 0x21f4389858f0a52 0x1c1428f80d9021e 0x163c2948711118e 0x1092087c87d0e26) (w 0x1af43f7439d8252 0x9d432982bd0ca6 0x14a4388810f0dd6 0x231c08180910e0a)) (q (w 0x42c78593052a 0x68c35086908123 0x143421281d30216 0x89c11286990696) (w 0x43e257843f0ade 0x89c11282910d31 0x43e257810f0ade 0x89c112837f0d31)))) (q (q (q (w 0x147c06c810f0ade 0x1e0425786e50cf2 0x163c294877d10fa 0x1fbc15e4291927e) (w 0xa4437f8275057b 0x1b9449f85290efa 0x163c14a80910cf2 0x608180010b26)) (q (w 0x1dda048c0fd0831 0x29c063410392ea 0xa4601e884d01c6 0x8941bfc4b70add) (w 0x10fc0b58420877b 0x4081870e82d7 0xb5412580388003 0x26b423580cf07be))) (q (q (w 0xf3405c83cb0f3a 0x242081c43f07d6 0xe742104091885e 0x82428c855c8497) (w 0x42d980fe873b 0x14142c184208003 0x10e61e4856a8863 0x116e14184090d11)) (q (w 0x11de4bd88cf090d 0xf322c1c085128d 0xf9c1e545d7887e 0x177600089be8bb3) (w 0xd6e1cf835b0ab5 0x177607f85b30bb9 0xa6c297810d08ed 0x164c2c78487053a)))))) (q (q (q (q (q (w 0x177446a872a88ef 0x108c08583d08bcf 0x18c6390843f0beb 0x108c38c80fb11fd) (w 0x113c3908103087e 0x179c23b40fb8896 0x1bb434587230e56 0x5cc48145e78bba)) (q (w 0x10b43d385190c6b 0x43c0b58721085e 0x1c9c3c687250c3a 0xa6c28f85290a5e) (w 0x163c43e8719053a 0x195c39188c70b26 0x1afc34586c10caa 0x177438183bb0e56))) (q (q (w 0xf9c08585d6821f 0x113c390816b8846 0x1cac214810f0896 0x43e2ee871d0e46) (w 0x4dc30e86350f4d 0x120c50a839f0aae 0x6442c9858f0902 0x1c8421f816a8c3b)) (q (w 0x43c30e844b089e 0x1954391872b01b2 0x1c741dd86bf0d16 0x1c92087c5dd0e06) (w 0xa542948275057a 0x231c2c9858f0e32 0x1bb439586c10cae 0x1c944c9871882d7)))) (q (q (q (w 0x113c390815b0206 0x43c376816b0896 0x177438e87230e56 0xb5c1b082f68207) (w 0x1c920b5c3cb021f 0x147c2948727106a 0x18c215ec58f10fa 0xbf415e844b089e)) (q (w 0xf44e6832105c2 0x1c8c1d0872b01b2 0x179c07d8898857b 0x13cc1d082bd0dda) (w 0x1c8c08183190e56 0x3ee2ee87290e06 0x5cc0d781930981 0x1302081c2090a32))) (q (q (w 0x5b425284810aae 0x180408180a9137a 0x14a4297878d0bbe 0x164c2c7829d0536) (w 0x1afc3458655118e 0x248404941038e06 0x14a43938725095e 0x19542c685310a46)) (q (w 0x114c22a86bf0d16 0x2c423e4093889e 0x195405487a702da 0x285414d844f08aa) (w 0xe7422986bf0d16 0x40c04989c90b22 0x3ec38f872b0e06 0x16fa049c5dd0e46))))) (q (q (q (q (w 0x1c92058c5930896 0x255429487210fde 0x1b0432b858f0207 0xa7414a86bf0d16) (w 0xa6438c82750536 0xfd44d541738dda 0x1c640b981938896 0x24c37680b10532)) (q (w 0x1c8c07d871f0e56 0x40a049c5dd0e3a 0x163c14a829d0536 0x1a2c36086570b26) (w 0x1bb40c986ed0d7e 0x24c12e826704e2 0x1c7c381872b0e3a 0x1774394872301f6))) (q (q (w 0x250c0ef85628127 0x11dc297898f0412 0x22642c9858f086e 0xc82058c3a112a6) (w 0x36401e840b11ae 0x40e39183a10632 0x96439282fd0bc9 0x9d406787ef07c6)) (q (w 0xa5414c858d0e32 0x5ce22586c10cae 0x9d43f782a71425 0xa3a0d7c6c10cae) (w 0x86c1208969012a 0xd240d787190413 0x1fa439284af0862 0x147c37686bf0d16)))) (q (q (q (w 0xf8a147c5230e4e 0x1c9406781af062a 0x1644147852904ce 0x1c8408186ed02e6) (w 0x112c227845508a6 0x1afc34586550162 0x1ca4391871f0e06 0x1cac07f80fb0126)) (q (w 0x24e07f85b30bba 0x1f1a058c5310b21 0x145c11984c1014e 0xfb43ca40fb82ea) (w 0x285407d898e81ff 0x40e2da809281f7 0x9b443b813b0521 0x9d41f8888e82e7))) (q (q (w 0x1a6c07d41af8282 0x5d40d982330166 0x21dc10a87d902e2 0xb8417440fb84d6) (w 0x110c2ec898b051f 0xbb428b84f68523 0x8cc3d0886c857b 0xe7610a81710512)) (q (w 0x10c601f80590c5d 0xb243d581f503c1 0x1e0413a877d095e 0x24fc14a851f0a52) (w 0x19e42c9858f10fa 0x117c24a41f58dca 0x5040fa44778876 0x24c4b989750dfe)))))))) (q (q (q (q (q (q (q (w 0x4fc08241f58206 0x19a421d84770846 0x23424c447d800a 0x27c40745bf8112) (w 0x25aa2f2c13f020a 0x179421145e791ea 0x1e0223bc43b08ee 0x1d941d885e71312)) (q (w 0xfb423b876f0522 0x112c4ba86790dca 0x40c10a809303ea 0xa4622183cc83eb) (w 0x22404680db0935 0x199422183d281b7 0x16fa1e9c0250052 0x17b40b940db81b6))) (q (q (w 0x176c2ef86fd0be2 0x222435586df035e 0x21f446384790eae 0x14bc2c9829b053a) (w 0x6bc37a41738b1e 0x1a0a2dfc73101f6 0x1e9c4c78a03035e 0x5d407d82bd0366)) (q (w 0x8543ec85bf0512 0x25e207dc9bb04da 0x36c07d83bb07a6 0xf9407d45bf8092) (w 0x14bc0b985bf0092 0x1242c988c70b1e 0x6bc4d086fe81f7 0x12410a8093127e)))) (q (q (q (w 0x1bfc0d7873a82e7 0x1d922dfc26b04be 0x3ec0ba898b02e6 0x6ca07dc87d0126) (w 0xbac174417382ea 0x179614d80b08367 0x187604280830ac1 0xf9414880b707b9)) (q (w 0xd9c00982f6816f 0xa441e581410176 0x110c1f284950922 0x18d621d896a8c63) (w 0x5c414482bd0f4d 0x1e3450a80b082e3 0x1b8c357867702e2 0x18d43b7845908ae))) (q (q (w 0x1f2a0b8c6e50cf2 0x5d40b887810942 0x1d642df86310eca 0x24c07d844b12ea) (w 0x3ee0fa81030092 0x16d432986bd0bcd 0x40c43e87128207 0x2dc38241038126)) (q (w 0x1c4c0a085230f2e 0x1af42218979092a 0xfa05bc5b50ca6 0x262438941718c5a) (w 0x2dc38583b10bce 0x112c1f684770e1a 0x194c35e82150206 0x2de07d80930b6a))))) (q (q (q (q (w 0x2cc06f88fd0789 0x17b4385813b05d6 0x176c2ef89790be2 0x179414e852f0e26) (w 0x21dc2c9858f10fa 0x8e40d786eb04de 0x1af435d84791372 0x1242da86870ca6)) (q (w 0x1f1a081c7150e12 0x1e342b583c5015a 0x1c3422b84590762 0xbac17487130c6a) (w 0x112c318870b0bca 0x16d405b87090206 0x1af435d82150126 0x3ec34386530ca2))) (q (q (w 0x21f4294877a816f 0x5d446640fb8b1e 0x2cc14887628207 0x5d412f8233014a) (w 0x16dc3eb873913d6 0x11de081873883eb 0x16fe06d865b0bce 0x8cc2f389db07a5)) (q (w 0x16dc06d817503ea 0x1f5c2df87970a46 0x16fc12f82150b6e 0x24c1f785b70fae) (w 0x270c38241f5816e 0x1af42f387d70e26 0x7d41f785b10ca6 0x1f5a0fac093016e)))) (q (q (q (w 0x16dc45745bf8b6e 0x16fe1f785be8be3 0x73e0a481d7039d 0x17cc063813b01bd) (w 0x26405d413b8bd6 0x115e22b858e8c5b 0x21403f83230d95 0x18d61d887d08c63)) (q (w 0x20c2328c3f90fad 0x3e2334c3df0722 0x3c01a46898282 0xbd42ec4691801a) (w 0x1a862b688aa8d2b 0x8c235ac4a70f45 0x6fa3cac0a70432 0x90a3d0c19d04f6))) (q (q (w 0x1e323d1c24103de 0x1f661c087ab8242 0x1f6e25884b30c7d 0x24ba3f7c12501ad) (w 0x16b4457483f8b5e 0x223e42983da909b 0x15aa455c3e50795 0x1e62467c4a5042e)) (q (w 0x2c340479982de 0xbba46ac6d9001a 0xafc24d48d786a6 0x110c2c4805f06d6) (w 0x13042b3822e857f 0x240e0bb886491fb 0x23b248bc3e50799 0x4f403d492187d2)))))) (q (q (q (q (q (w 0x8c12c80ef03fe 0x32c077492f804a 0x32e0128023027a 0x1e6a49ec38d0849) (w 0x167a49fc2ed05ce 0x16cc2bd49438a86 0x25262038688928f 0x25361fb82830afd)) (q (w 0x1e6e25184a50f35 0x189a4a8c5650789 0x141408953910e 0x25561088009000e) (w 0x255e01280231401 0x11d423982ab00f5 0x8444f349738b3e 0x5d412e89210cca))) (q (q (w 0xfcc276857d0c4e 0x25de00280070012 0x11224c3c2850af9 0x143c224c58913ba) (w 0x15f424f83ef097e 0x194c27482810c56 0x84402e823302ea 0xbac00280070012)) (q (w 0x248433289d90166 0x1e624c5c9770cc2 0x16224d0c3b50766 0x127c1e38429114e) (w 0x9ac32984e90c56 0xbac4ec80b31316 0x1c00489210cca 0x229e4bb8661000a)))) (q (q (q (w 0x199412e80b312a9 0xfdc31b857b1242 0x15e40048005000e 0x1e7a453c5b3114e) (w 0x1f2a4aac4a3094a 0x190c00c82bd0f36 0x195a15ec1750c92 0x113c336479b914e)) (q (w 0xf4421f84430c2a 0x940048007000a 0x5d426048a78052 0x262e0a082c892ef) (w 0x12224d3c2a90451 0x12ec1e249b9826e 0xab446244bb8ad6 0x26ee21f83d0918b))) (q (q (w 0x26fe14f81f30b21 0x23b2114c2390451 0xf424e2c01707ce 0x273e01480250886) (w 0x18e413789570c9d 0x1a1412e879b0c8a 0x1400480070452 0x664152825893bb)) (q (w 0x24f649e842293bf 0x27a4214842b0c2a 0x9bc32780cb0f0e 0x9743cd86450c72) (w 0x2400382290d0a 0x2796325805d000a 0x10a433083a10911 0x279400b83d107fe))))) (q (q (q (q (w 0x4c407489df00f6 0x9b43298029004a 0x18e4137864f0196 0x8a4342879b0c8a) (w 0x9740038009000a 0x33c07740e993ba 0x193c012802301d2 0x1e6c322863904de)) (q (w 0x1c114868504ba 0x1852074c0050012 0xfc4336486f90de 0x18e4137864f01d2) (w 0x1c4ee879b0c8a 0x6ba074c0050012 0x1411486850046 0x8c20d7c009000e))) (q (q (w 0x18e405380e90422 0x1400381af0c6e 0x153c03d49dd8012 0x18ac3e8867493cb) (w 0x18542a7854b0772 0x11cc236859f00f6 0x8442d489a708ea 0x279e0028009000e)) (q (w 0x67427283d904b1 0x147c29482950ce2 0x42c7859304e6 0x15b422589e70cfa) (w 0x1a144ee86390cbe 0x1400480070452 0x147c283863e93cf 0x158c2b0850f0a22)))) (q (q (q (w 0x83433081d30742 0x6fc0dc84eb040a 0x15b40118027033a 0x1a1413989dd0cda) (w 0x1400480070452 0x27ce056823093d7 0x14a42c788a70cca 0x19f400089eb0c56)) (q (w 0x3a431c865f0422 0x14004800713ba 0x3a44f388c081d3 0x1c00282290d0a) (w 0x83410140e98012 0xd324eec19b0407 0x2402e838d083e 0x15ac30184c0883f))) (q (q (w 0x84432180190f8e 0x114c2c7460381d2 0x5bc11949e78a5e 0x15ac43683c9016a) (w 0x180c3e385190a2e 0x84432486430032 0x190c3c685db01d2 0x101407840e98c92)) (q (w 0x3c601280230282 0x214a301c91d0ac1 0x260c33048538b52 0x27ae4748636923b) (w 0x8444e78665035e 0x143cd86450c72 0x3a20d7c009000e 0xa7449540e98a5e))))))) (q (q (q (q (w 0x18e410888e89257 0x1c002879b0c8a 0x273e3ce86650012 0x24ac2f280e90c71) (w 0x1c32f81af0cda 0x163a074c0050012 0x1e1c074890f10de 0x162c05b82790196)) (q (w 0x18e432f864b00ba 0x143cd82290d0a 0x6bc3368009000e 0x273c327879d0cca) (w 0x16a44d3859e816f 0x269c1ca892e90df 0x33c43782751182 0x8a434280b70cfa))) (q (q (w 0x193c0028009000e 0x243c30a40b7939e 0x19b446084230cfa 0x9740658787035e) (w 0x8a434289cf0c9e 0x1740028009000e 0x277c03d492f8c96 0x147c4978395019e)) (q (w 0x1e6c322826d0ca6 0x8a434280cb0c72 0x9740028009000e 0x27de4e7864f016e) (w 0x21bc33e8811125d 0x1982497c0b713ee 0x139427582fd1336 0x14bc338819d1042)))) (q (q (w 0x19f4495892f0a52 0x9b432989f710de 0x15b43248643016e 0x197c31c879b0c8a) (w 0x2400382290d0a 0x273c0d7866d000a 0x2264275863c816f 0x5c33888a71042)) (q (w 0x19f404980e90a52 0x1a1432f856d10de 0x2400380050452 0x2dc21481af0cda) (w 0xe98a3e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9371954888128483254325),(1,15089733908562725355524),(5,927837191354343568),(6,927837191689978000),(7,927848737300267152),(11,954869784503271508),(13,145138219417609),(25,106663500726409),(26,873787398286360708),(27,873790147803627652),(28,896322989347455108),(31,12396644407632502292552),(32,145140367032329),(34,92369178460297),(35,109961364504713),(36,13423149193),(44,15089778950057228369924),(51,14942214005766452543494),(55,873787398823231620),(56,873794545850138756),(57,932351786366419076),(61,113261375897733),(72,3579091738697908314141),(73,139653010489403),(80,819753549076562071),(81,128658296758419),(84,132043682994921191422822028166384825974788),(85,128657424261157),(88,8523333679),(91,14765416581),(93,10201768082),(94,14228299922),(98,1252017190694215698),(99,1252030385236402194),(101,828762947421675653),(107,819742003801809042),(109,140752589619345),(110,14832844945),(115,833265996756328593),(116,98415217074232),(117,1810577),(120,1013420427345838213),(125,128658296528990),(127,127008694321353),(128,123875410563966681466545386598760192196612),(129,7181082665),(131,237713202851774099552966148102),(133,10403119253),(135,13624737989),(136,66498890031541957647810601),(141,1270064574820999191),(142,1237820680773418691505349064328054132283932678),(156,1297054836638056472),(157,7950942266045951457288255875219474),(161,123156108132504),(169,252230718942658568),(172,1400997),(173,127008492921033),(181,990910679573160136),(184,14315105791298295660616),(185,30789882683409),(188,10773132750418941878306),(189,1351842),(190,1376421),(198,10846928735012546469922),(199,10847144907794660253730),(200,69825498677327),(201,110513200767071),(207,8781690634857772081315),(210,119989245278008415965200388),(211,1035923583082487970),(212,1035927981531652258),(215,15100960901),(216,30789882683399),(217,7181344841),(231,1342130966160039973),(234,1342104578082299938),(236,46734143701000),(240,11879694504),(246,13422567431),(249,499930348655099951),(250,1144006672852148277),(257,8781505959233624285350),(259,11216115846105631408168),(260,18444620622987191160342911444068728838),(261,1369121227842879528),(263,114912791199944),(270,7181344845),(273,120894722026998438381764626),(276,12013576247),(282,972857242225680437),(290,6752301057431987060872),(292,140200082071697),(293,120960977551519),(294,140197464318009),(307,100066833408057),(324,382838407678042141),(325,11678343335),(327,1613931),(328,123709555384468),(337,193137688850243785514731831302),(345,140204444598494),(350,329317742817041313726982225938),(351,77379554463064066396127364),(360,45084607799346),(370,1081701851094394392709024660987929353158443012),(372,876612),(375,11953868503918762827842),(379,112163609419970),(380,116561655931074),(381,116561924366530),(385,1468216364308684866),(386,1468229558850871362),(390,8781695141208057831625),(395,1035941177416278210),(429,60479649718341),(433,17181548747),(442,14966546581),(445,8523489359),(447,15772041379),(452,8560293671679284551816),(462,947885127744423214865636472347282705485971460),(465,9445881463366983557173),(468,123159329751244),(469,123159329734856),(470,123159329751240),(471,121510263562434),(478,15772082339),(479,127007083389081),(484,14499523693536048365572),(489,123709554729044),(523,1004423677881172117),(527,122610379219077),(536,1947311891813782304171306845863940),(540,118780577721809221885935620),(548,42540346769484023409793566090547601458),(555,69826371084367),(557,136904701452441),(571,1053942371987136553),(574,9445746397715736076378),(575,65300292897131373037521799907802923012),(581,1153022671489073215),(598,58829979541554),(605,382851051658977300),(620,1724210337328127398455371941068804),(635,59378191736873),(638,58830449451081),(641,140204444418232),(649,120960977551455),(653,130307899654276),(659,32439351549988),(668,140752186941584),(669,436899197338927177),(682,53332421550153),(684,14499438098204019703812),(687,91882421060840776687517736),(705,240184850066509599230654464004),(732,4665206772184756009858194104090628),(733,628944875251336109586487263406),(734,8523224525001905701009),(735,16711950519),(736,14647012050793696116740),(737,14794586003383372529668),(738,188180185373013794954013704196),(739,15089787958356128956422),(742,3252489),(743,3350793),(744,7181492294),(745,136903761469524),(746,14610163604140780027908),(747,120411020501140),(748,120960574890180),(749,14351918195407746891782),(750,1144037461929189429),(751,14610172612439680614406),(752,3186983),(753,3186987),(754,8523309103),(755,1153050712323784836),(756,3219749),(758,3252503),(759,3219739),(760,16711950489),(762,8191345281055881461912),(764,3219755),(765,3252517),(766,3219787),(768,3252519),(769,4058644014976307970095),(770,3318091),(771,3350833),(777,106663500726417),(778,981891382267494490),(779,1148519072331612310),(780,106663500726330),(782,901137),(785,3252551),(787,873790697559441448),(789,1035934577795940454),(790,10201784469),(792,13422329873),(794,481941791085076530),(795,873787398353469464),(796,106663500726324),(798,900826588974825544),(799,1053948976305422442),(800,1144020968852832382),(802,1116999371088609400),(808,1153058408905744567),(820,8486506695383976550550),(832,1008912980031717472),(834,873798394140835894),(836,8302007711854148878472),(838,8117540287063394943170),(840,62266099888742817472839812),(842,120960574922953),(844,71939609680752668994322564),(846,58639912842818273202552964),(848,8781708636060866953378),(850,855785096552530067),(852,1053968771675185248),(854,360328107062009881),(856,7248633924),(858,7181492262),(874,981897980142665818),(963,112160790503568),(964,8560329690579088072873),(965,118760544854169),(966,14462598659850004201478),(967,1582191371073917402547305542893572),(968,2089281327771555914135819929124868),(969,1008922878186094661),(970,30789882552339),(971,69826370822199),(972,1541626553982344917482255098626052),(973,16711573637),(974,14765695109),(975,14351864145614343290884),(976,75264192600692997936677000),(977,252231819058339862),(978,188181697009966716149051817988),(979,14499483139698522718212),(980,382836208453361689),(981,118478235554923072574324742),(982,121510732890244),(983,60480388079689),(984,15772475570),(985,3800308533151081578537),(986,671067134360961060),(987,140204444147857),(988,1008889885857849365),(989,53882177364018),(990,486447590541115466),(991,128656686538949),(992,1076469725167599760),(993,7382851626),(994,136904097570966),(995,1769969080590188548),(996,7248601124),(997,53881774612516),(998,15705358435),(999,117111478861974),(1000,58830784970802),(1001,1044962122311213222),(1002,127007888842902),(1003,140754200232119),(1004,118478235523397875182731270),(1005,1053969321632612458),(1006,17114693852),(1007,140754200363191),(1008,106664910282897),(1009,843781),(1010,1884165),(1011,140202431004822),(1012,8523669566),(1013,53332018798600),(1014,16711876792),(1015,819740354534367378),(1016,140202833805462),(1017,140202833780886),(1018,69825498669118),(1019,252231819259576340),(1020,100063678734341),(1021,140754200363209),(1022,14966317118),(1023,1053965466630742112),(1024,140754200207544),(1025,136904768757976),(1026,140754200354985),(1027,140204444541097),(1028,129207314800794),(1029,8523472958),(1030,1040453574210429078),(1031,123709756735638),(1032,14966317166),(1033,69825498570784),(1034,122059079803039),(1035,927846537807249552),(1036,69825901084719),(1037,1071984270166999241),(1038,1153061707843354831),(1039,140754603008207),(1040,8781695141208057634985),(1041,8523669542),(1042,6912786470),(1043,7382818886),(1044,8523669574),(1045,69825901346895),(1046,8523669598),(1047,8523702334),(1048,1035941177416278213),(1049,46733808001044),(1050,1071985919501590726),(1051,1071984270165958695),(1052,1071983720075411495),(1053,7969930299079226622021),(1054,6789226075724801400982),(1055,17114603710),(1056,117111277166742),(1057,50583239729188),(1058,140754602934455),(1059,10604470423),(1060,140754200363221),(1061,1144051209113419860),(1062,17114800281),(1063,1153051261676945540),(1064,1040435979809480854),(1065,140202632339600),(1066,855784546461098150),(1067,8560329682332281020552),(1068,14228742341),(1069,59380205264969),(1070,382836758209249305),(1071,46734613487686),(1072,58829979689010),(1073,1053968769662468258),(1074,7248633892),(1075,15705251985),(1076,8117477199280048185439),(1077,414377900465627161),(1078,14315015698961427202052),(1079,140203705917573),(1080,359033744110604699735278428183),(1081,14899789847),(1082,140754603065527),(1083,265743167897444377),(1084,279253966913970198),(1085,136903761469509),(1086,8523702366),(1087,1044962120432017571),(1088,140754602025055),(1089,12818833502),(1090,50583239802953),(1091,252230719546662932),(1092,1053942376886419515),(1093,53881573138485),(1094,60480052191267),(1095,1153061707239325840),(1096,2693476858883266084889),(1097,972878135564640392),(1098,118759537975441),(1099,53332018798662),(1100,53332622934089),(1101,495452590436704297),(1102,3136198723250170396697),(1103,136902688047273),(1104,1121523314768552072),(1105,136904701452433),(1106,130856783061118),(1107,117106914877535),(1108,59380540547113),(1109,123709823819972),(1110,1071985917488029841),(1111,17181909145),(1112,117111277412505),(1113,30790016999460),(1114,680077632351952946),(1115,140754603065407),(1116,1117020816129073305),(1117,7181451300),(1118,15168004259),(1119,17114579134),(1120,17114579127),(1121,124804301578351),(1122,17181958303),(1123,69825297080375),(1124,69826169856094),(1125,121502545199177),(1126,876580),(1127,5503361059),(1128,50583642480713),(1129,6912884786),(1130,8265069193209423577184),(1131,11953868503369007013954),(1132,17114710238),(1133,140754602614943),(1134,50583239729172),(1135,16039903312),(1136,1153061708111864030),(1137,136903963353236),(1138,17248166014),(1139,12013781147),(1140,544982287713189913),(1141,12214247475),(1142,14497259653),(1143,140754603065519),(1144,59380540809289),(1145,141299526549670),(1146,123709890363524),(1147,121510330237060),(1148,9445732885817543753860),(1149,128657827389637),(1150,59377386430500),(1151,69822948237338),(1152,8523251547150365376681),(1153,59380808982573),(1154,7382818854),(1155,9445854480807251869865),(1156,13355704423),(1157,14966317159),(1158,14497136735),(1159,69826371133531),(1160,572015983461146715),(1161,1153058407294894249),(1162,1071984270166999111),(1163,123709823819924),(1164,128657088421972),(1165,81917374799922),(1166,900793049507479560),(1167,1071985919501590729),(1168,16711852165),(1169,11879170128),(1170,140754199847065),(1171,140754200305848),(1172,7248437316),(1173,69825498406943),(1174,69825498374175),(1176,252230719546728493),(1177,65289410679062857581273236),(1178,1062978720179642575),(1179,1071983720075485350),(1180,65289410679062857581273238),(1181,972884183012753540),(1182,120960977592474),(1183,1724175665335251888982071854546948),(1184,1144037465621479569),(1185,1153061708111863998),(1186,819747501359702073),(1187,16712007864),(1188,9187491959788853690504),(1189,1148540513613627536),(1190,16712007833),(1191,279255616248537126),(1192,54431530385428),(1193,480371516104553997303571431444),(1194,1751954682080706564),(1195,972878686863958149),(1196,436899197338689561),(1197,3136198723250170437657),(1198,126458065084500),(1199,50033483989069),(1200,53332018872397),(1201,17181671533),(1202,1153045763179724995),(1203,8486326531056171548839),(1204,151098332143503642042877495923767377002502),(1205,1153050711988240516),(1206,14351949740946371952644),(1207,53881573171253),(1208,1148549311249539162),(1209,1153061708313124997),(1210,66524413337641),(1211,59380205002793),(1212,1153050711518478468),(1213,6510329873),(1214,1153058409308422345),(1215,1153058409308397769),(1216,113261375897652),(1217,53331213467656),(1218,140754200207513),(1219,1153058408301404313),(1220,7181320242),(1221,9445746380121402900633),(1222,1153050711921131652),(1223,21103076649220553042591711637287256068),(1224,69826169806939),(1225,69825901060151),(1226,1153038616017846344),(1227,571989592027619350),(1228,436899197338927124),(1230,855785096552530073),(1231,628943666177924526870420431049),(1232,1724210337328459453359497595109380),(1233,436900847008981065),(1234,120960574849177),(1235,140200551800965),(1236,53882177216562),(1237,122060287697049),(1238,122060086370457),(1239,1035951068121260128),(1240,46734814511125),(1241,30789882757161),(1242,32439351549993),(1243,3136320322089578283044),(1244,436899746758762521),(1245,120410819035284),(1246,118780540864369113610452996),(1247,571987942693027887),(1248,1071983720075387046),(1249,69826169495607),(1250,7416464905029190459476),(1251,128651384184884),(1252,7382769741),(1253,14966317163),(1254,360328106927792153),(1256,62266099929281262238433412),(1257,1071983720075436198),(1258,127008492822678),(1259,414377899861647385),(1260,140754199552024),(1261,9445854435169733615637),(1262,8781690615065019236521),(1263,828762948495548566),(1264,140754200355017),(1265,59379332751396),(1266,9408915964910231601285),(1267,8523620431),(1268,50583239565331),(1269,480369702346889729621893750834),(1270,1081701851094536381957766235719026983231864836),(1271,126452360929332),(1272,15704285236),(1273,382836758209249299),(1274,136355146301539),(1278,46734747705364),(1279,1117021358972141679),(1282,117110270533727),(1284,5608490272739909836808),(1286,614080526323379183558149144696),(1287,510089935508051612032952303656),(1288,1035944471051493460),(1290,118479416146543790858043398),(1294,900763910636969992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2173071,get4 s2173071 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2173071 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139427582fd1239 0x17240ce88210036 0x14a429785db0ce2 0x21bc33e85e51256) (w 0x3a4137826d0ca6 0x15b432486430a3e 0x197c31c879b0c8a 0x2400382290d0a)) (q (w 0x3a60d7866d000a 0xf8c213838b00f5 0x32c067878713be 0x27ac139864b00ba) (w 0x185422588a70cca 0x19f4049890f0b1e 0x191431c865f0422 0x3a40d7866d0f36))) (q (q (w 0x2400382290d0a 0x142c31f486f800a 0x8342ae81d30a22 0x9cc1648587040a) (w 0x269c2d480e90ada 0x112c2418131083e 0x8a4342886f1182 0x10a40028009000e)) (q (w 0x2de0d7866d016e 0x189a074c1f703c1 0x18e432f80b712ea 0x1c002879b0c8a) (w 0xfac06b40b78012 0xec400b888f07c6 0x1c00284270c2a 0x86c3e8864b0012)))) (q (q (q (w 0x192c2cc865f0f0e 0xe3c1c983950cb6 0x1c33a80050c56 0x152402e854d0012) (w 0x1ec1ca88bf00f6 0x12e405b856e835f 0x153c004854b000e 0x11a42d041af835e)) (q (w 0xc5a0f0c2ad0b5e 0x22fa114c3e307ce 0x6be0d782ad08ea 0x26ec30a441f91b2) (w 0x1e1e2d489728b0f 0x8c15c82b501dd 0x6bc3c3479b804a 0xb341a241af883e))) (q (q (w 0x193c4a48678883f 0x8c12e826104c6 0x8c3444787804a 0xfe41e94689804a) (w 0x240038005002e 0xfbc22f847c90df 0x1c00283b10c2a 0x11f643785b30012)) (q (w 0x254a447c2830d11 0x16cc24f8671100a 0x18e444786370166 0x21bc00380050012) (w 0x2431c87870ad6 0x11f41f78007000a 0x8c223ec65f0436 0x1400486390436))))) (q (q (q (q (w 0x18e432f89db000e 0x192c30a85390cca 0x1c00485b30cb6 0x9844ec464b800a) (w 0x2431c85b30c96 0x192e32d8005000e 0x5a338c5b313b1 0x19c44ac87879242)) (q (w 0x18e423e866d0c96 0x1400380090cb6 0x231c227858688fb 0x940048007000a) (w 0x10e22c3c67d0052 0x7cc060878d0f8e 0x90411f8147023e 0x8cc46385911016))) (q (q (w 0x86c32486430032 0x19f405982690532 0x1c00286450c72 0xf941e940c18012) (w 0x30400b85870cda 0x3060048007000a 0x1c00b83fb07a5 0x3d21e9c0050012)) (q (w 0x9fc12080bf07d6 0x8c00b83d30002 0x19f414c821b004a 0x14004863904c6) (w 0x202c10443d3800e 0x1924321892b0b22 0xd7426242098532 0x19841ce82eb1086)))) (q (q (q (w 0x6042b580f10946 0x90411f89b1017e 0x190c00c81750466 0x19b414c821b0c92) (w 0x18e413183d30412 0x304327867d0c8a 0x3c600280070012 0x194c13f88b501dd)) (q (w 0x824336814101e2 0x18e406082630c9e 0x86c14c847d0c8a 0x2400380050cbe) (w 0x6bc33e80250046 0x944dd40c18cb6 0x30c12040258052 0xfc432740298542))) (q (q (w 0x90408f859281e3 0x101c44741818542 0x8262ac87d8835f 0xa862c9880b020d) (w 0x18aa1cec4e90afd 0x15344f243d3893e 0x10e61c084c8880f 0x158223ec16f045d)) (q (w 0x203c30a457f8742 0xbac4a8885a8b0f 0x196e154867c8c97 0x15aa338c5270cbd) (w 0x7fc0d3480f8432 0x69e0fe81a69087 0x21be08b81190b25 0x223e21083950a09)))))) (q (q (q (q (q (w 0x195a344c4050d11 0x2dc4ce48a784de 0x9440dc48b58182 0x8c01382b70f36) (w 0x9b432988b50182 0x2400380050c72 0xade453864f04ba 0x19d40ce85330c55)) (q (w 0x1854067880904ae 0x1ec2c98591089e 0xaa4152867d020a 0x240038005052a) (w 0x19d606080cb016e 0x8c01384e90f41 0x10dc336479b8182 0x25b42c4886d0b62))) (q (q (w 0x8b41e383c50852 0x143c28b863902de 0xbac3e584bf03be 0x190c00c84ed0cc2) (w 0x1e6c315849f0c92 0x1e860048005000e 0x5fc06088230cb5 0x196e0118027037e)) (q (w 0x9ac32781af0bb9 0x16cc2bd87a10c4e 0x14004825d0c72 0x19e432f858b000e) (w 0xe5403d41af856e 0x6642d0859f0f43 0x2dc15482530b5a 0x210a404c0c104ba)))) (q (q (q (w 0x167c203c007080e 0x94c2d680cb1012 0x30412e80b70552 0x202409685a09087) (w 0x210c31b826b0ca6 0x19f415485ad04aa 0x18e406080b7035e 0x2412e82b70cf2)) (q (w 0x17720d7c007000a 0x1400486390cea 0xade32f866d000e 0x9bc32789570181) (w 0x2484322825d0c72 0x2400381af002e 0x9bc32783eb000a 0x5c49086450c72))) (q (q (w 0x240038005035e 0x1c3388638835f 0x130a322c0050012 0x1912251c2e30946) (w 0x1c002863902ea 0x1642322c1af0012 0x11cc2d2464f8a66 0x95428f80d500f6)) (q (w 0x127c32d867d0996 0x6740bf862b1046 0x191432981bf0332 0x240038005004e) (w 0x8e06080b70046 0x5d444385670f95 0x1ee2db8926804f 0x143c32f82150891))))) (q (q (q (q (w 0x18ac24f85b3097e 0x2431c805d0f36 0xbac1dd8007000a 0x2b428c82bc80bb) (w 0xbac01384f7016a 0x2431c805d0c4e 0x1ec3c38007000a 0x6bc0048007000a)) (q (w 0x135c277405d8cc2 0x30405b82530b4a 0x10a4227889880f7 0x19f4012879d0c2a) (w 0x2dc12a83d700f6 0x1400386610182 0x23b41f2866d0012 0x113c012861480f7))) (q (q (w 0xa54154867d0b26 0x23b41f2866d00f6 0x1c002805d0182 0x3c2012c0230012) (w 0x113c1e2866d0166 0xadc205407b8762 0x1ec30a84230876 0x19f42c9844b0c72)) (q (w 0xa5415382a9020a 0x2400380050182 0x1ee330866505d6 0x1f2c09d81770f4d) (w 0x15941da886f021a 0xf1c1e280df06ba 0x192400c80b30c96 0xbac0d780c10472)))) (q (q (q (w 0x19f209dc65701e3 0x102c23c813b107e 0x95405f80cf0c6e 0x17406080b700f6) (w 0x19940048007000a 0x20fa02ec661004a 0x4ee060807b8552 0x167c16481b5080d)) (q (w 0x35409d81430b52 0x2dc154825504a6 0x26843e5413b8182 0xf141ae84370aca) (w 0x18e4059864b078e 0x240038019000a 0x6617586490c86 0xf1405f83b10b0d))) (q (q (w 0x1c00280b301e2 0x195c33682eb0012 0x18dc09d867d0032 0x14060805d12ae) (w 0x19940118009000e 0x267200cc661004a 0x8e06080b7056e 0x94c2cf81ff0f41)) (q (w 0x2dc15488c10b52 0x1a2401140258182 0x6406080cb004a 0x197c4da86268047) (w 0x17610a885c804b 0x18dc31c865f138a 0x8c0048005000e 0x96a00cc019035e))))))) (q (q (q (q (q (q (w 0x9431c402381aa 0x24003800504e6 0x1600c81af0182 0x1942003c31707c5) (w 0x2cc01340098b6e 0x96201897c8033 0xaa4013c27304b1 0x5bc10b8232816f)) (q (w 0x32e10a86188183 0xf42078c5b50bcd 0x6be21f813b9236 0x6d617682e70f31) (w 0xa4c0a6c14d031d 0x3c600280f0856f 0x147c29486990c55 0x12bc2a184e4857b))) (q (q (w 0x11261bc87aa880f 0xaf22c3c2631165 0x147c27242bd800a 0xaec160869c8bcf) (w 0xfa449d42bb800a 0xaee15d85888c2b 0x18f230ac0050c29 0xf8c3e7844b1132)) (q (w 0x189e21484430d02 0x1401a80390576 0xd401c86268577 0xffc05d4627800a) (w 0x147417a83cb07a2 0xaec30989790c73 0xf4a321c0050c4e 0xb8419784bf09c2)))) (q (q (q (w 0x142b680370072 0x19161b2834e87a7 0x1401a803907c5 0x1cc1d4848d0c93) (w 0xba431f448d800a 0x184c1e582e10a36 0x194600286270576 0x13bc1d088df09c9)) (q (w 0x18f42b680370072 0xdbc17b4653800a 0x196e05d83d08caf 0x1a041fd865f8cae) (w 0x194415d850f0ca6 0x146c31c43fb8c4e 0x189c15d861307f6 0x100432f43fb800a))) (q (q (w 0x189c15d83fb07fa 0x210405d43fb8ca2 0x195c1e88039006a 0x189e00286270576) (w 0xf4c19a836b0919 0xaec28780330c86 0xe41fd86510c4e 0x1428d4033800a)) (q (w 0x17e002805e8577 0x23d21e9c0050f59 0x1447b43fb800a 0x146e0028698891b) (w 0x24ea01cc0050071 0x1401b4627800a 0x1ce0028072806f 0x1ba01ac0050069))))) (q (q (q (q (w 0x14038406f800a 0x18e6002896a80e3 0x213a321c00513a1 0x144c64651800a) (w 0x197e00288f88ca7 0x25e215fc005057d 0x143484661800a 0x5fc0dc86bc800b)) (q (w 0x149c11f816902ea 0xaa436486c511d6 0xa540458087056a 0x6f42bb81b88ccb) (w 0x132a2bbc08b010e 0xdfa336c49f0a3e 0x167c15481a902c2 0x16c28e84e900d6))) (q (q (w 0x13a436e866d0ae6 0x1484393416182fe 0x3c005863686ff 0x20e231bc6b9001a) (w 0xa643cb823f0a3e 0x2c00786848cdb 0x23ba338c6c5001a 0x137a33ac5a90a9e)) (q (w 0xedc0d246798336 0xede1b8805e834b 0x2c233ec3e90795 0x171c31d40b183ca) (w 0x95c0d3825483cb 0x18ee28884f8834f 0x1a0626185670465 0x88a342c17f09c1)))) (q (q (q (w 0x85436442238b86 0x13fc15a859e8b87 0x15f42c4805b0a3a 0x22a435e42b581d6) (w 0x1a4616c82f68d13 0x1ebc36684ed0d11 0x260436e80db0db2 0x230c02d851d095e)) (q (w 0x162428782b50dd2 0x1ac034857901d6 0x184a15ac5b300da 0xd3c21184b7013e) (w 0x113c43482dd0daa 0x124c36c83db07ba 0x1a4036805b0896 0xd3e046808900d6))) (q (q (w 0xbea344c8c30b1d 0x2ac45d469985b2 0x15cc0e1469d8dc2 0x5d435e85890aea) (w 0x21ec25f84c30a1e 0x21c34e84b702f6 0xad4075849d0116 0x9cc12a42b58d82)) (q (w 0x34c1f145738ada 0x1a761f386908aeb 0x8a625a84af0451 0x1e1fa80c9000d) (w 0x260413785c3035d 0x1b94036806b00d2 0x184c05c86b9056a 0xf2c43384b7096a)))))) (q (q (q (q (q (w 0x22aa0d7c0eb07a2 0x19942cf478781d6 0x16a42c484ff0f33 0x9bc04c82291282) (w 0x1b403580691302 0x2e435c82b50dca 0x219c25b84b50c26 0x6bc07583d10796)) (q (w 0x143c3ee41af8f0e 0x16c34e81ae8453 0x1b8414781ae8d3b 0x20940bf81bc8f0f) (w 0x22c04382fd064e 0x1af40bd805b0d22 0x1b7417084c302ea 0x12dc4c0849d095e))) (q (q (w 0x1ac03481af0f0e 0x184c04c87cf00da 0x1a741e68787096e 0x16c0d782d90d22) (w 0x92437441af81d6 0x169441186e88493 0x132c0d4851f04a2 0x1274035817f02c6)) (q (w 0xb9435e469d898e 0x191c0b48147037a 0x19fc045808700fa 0xb960bf81af0da2) (w 0x23c43384b70c25 0x130c1738871018e 0x1b642ef85ed05ca 0xfb41c181f10d72)))) (q (q (q (w 0xcac26484cd07ea 0xf8c17e82dd062e 0x1b405f811f07ba 0x131c24e867f00fa) (w 0x31e0d786d10896 0x14644de89b90f4d 0x1b4403e86470aae 0xfb435c86d9035e)) (q (w 0xd3c472411f87ea 0x19fc03e878d023e 0xe0c075850f0b12 0x17b6075822885cb) (w 0xd3c22a83ed0db1 0x7c417285ed0dd2 0x115447242e581d6 0x1b123c3c0eb0b12))) (q (q (w 0x1e1c2ef818b11e6 0xf6c31183ed0db2 0x132417e83810606 0x19fc03e817f05ca) (w 0xbb418c844b0ada 0x6bc36884c305ce 0x1274260850f0b12 0x47c310479b81d6)) (q (w 0xbf41c0830307b6 0xb9c3cd84cd0996 0x127426184c105da 0xc640d786d10896) (w 0xf04215845c8f37 0xc0c3c682d30a7e 0x1b6431086330f0e 0xbf41ed83ed023e))))) (q (q (q (q (w 0x19fc03e82e5099a 0x6bc368844b093a 0x1e6c25e850f0632 0x2a208fc5170706) (w 0x184c06986c50316 0x1b6425b84b50f0e 0xfd41f680ab0d72 0xe040a383e307b6)) (q (w 0x47c26484cb05fa 0x1f4323850f03be 0x1b44225849d0cfe 0x184a08fc79b035e) (w 0x156425b84b5011e 0x51c1ed86210156 0x132c17e83810606 0x127433f86470992))) (q (q (w 0x140421041df8896 0x177c22887870daa 0x188418184cd03e2 0x184c04785590b82) (w 0x2ac36c84b7096a 0x1a4323806d07da 0x127433f807d00d6 0x77c1c1844b01d6)) (q (w 0xd3c45242e58632 0xd3e28f844b01d6 0x6e4362825d0485 0xbf41f1869d01a6) (w 0x52c30986bd099a 0x12dc25a816d028e 0x77c1a780ab05ca 0x5a408f84bf05ce)))) (q (q (q (w 0x22c04383190f36 0x6bc368844b093a 0x1c30940c7818e 0x2ac20584b7096a) (w 0x131c0d782b500da 0x47e16e8316800f 0x47c1ed85b5000d 0x1f2c42d850f0b12)) (q (w 0x127403680c70d9a 0x131c0d786d101d6 0xb040dc40078896 0x34c36281850d7a) (w 0x3ac2c4808b010e 0x1a447980d6818f 0x52e07585890ada 0x52c008817b018d))) (q (q (w 0x12dc29086e0818f 0xb741ee80c90c26 0x12741ed82fd0992 0x5b602d851c8297) (w 0x1e4421581350905 0x34c29586d50d8a 0x14043098421011e 0x12fc173816d096e)) (q (w 0x52c35c80c70a1e 0xb7426484cd0d3a 0xf6c1ee86d905fa 0x1a4323806d0926) (w 0x234044807d00d6 0x6bc36880eb093a 0x4d407140c7800e 0x974020818d0186)))))))) (q (q (q (q (q (q (q (w 0x6e42e585ff0f1a 0x13c42ac852b0356 0x1f43238613011e 0x131c33f808b010e) (w 0x12fc17381f102fe 0x1f240a38169093a 0xad40d786d10a1e 0x30e1d88998811f)) (q (w 0x16c04784b70a39 0x22e407b408f8632 0x131c044808f0d72 0x31c1ec82dd0676) (w 0xccc17e84cd0992 0x16c34c808d010e 0x23e24e82b5035e 0x6e40b485870d81))) (q (q (w 0x95c36281850d7a 0x5fc04785890582 0xccc17e83d9099a 0x1274046808b010e) (w 0x16c34c80eb0ada 0xad437281af018e 0x21740598832811f 0x1ae4360814b84de)) (q (w 0xad437281af0da2 0x2f416080f882db 0x143c2c4816d0192 0x47c42d82eb07be) (w 0x21c036808f0d9a 0x1b44075849d0112 0x1ba2047c4c7035e 0x23c36c84630d12)))) (q (q (q (w 0x1a22047c007018e 0x1e644c04007800e 0x9342d4858909fe 0x3ac035806900da) (w 0x1c37482b50dca 0x8a404787c90156 0x1e07580070dd2 0x1c36e84af10cd)) (q (w 0xcec2688332811f 0x6bc34c808d010e 0x23c00386dd00b6 0x1b8424e84fc811f) (w 0x1b3400386dd095e 0x1e0d786d1011e 0x23e2c4843b01b9 0x1b02055c04101c9))) (q (q (w 0x1b44366864b0166 0xfc41f283ed0d72 0x16d4047850f01b6 0xde41c1855a811f) (w 0x36e1398900818f 0x376298829f0b21 0x47e12a896704b1 0x3e407b80990179)) (q (w 0x5b6044808701ef 0x6be05282310d81 0x74a0efc2db062d 0x44082422980d6) (w 0x5ea114c0690452 0x9560e181c102ae 0x120a15ac51910d9 0x84c4ad42dd8856))))) (q (q (q (q (w 0xb9636286bd0d72 0x13b436689630f5d 0x3ac364857b03ea 0x1a44c085b30a52) (w 0x23c36c806d00d6 0xa0c172434f8b16 0xd3c12e82770502 0x1ac034806d1302)) (q (w 0xd3e45186cc85cb 0x26042c581f50d91 0x2014036806b00d2 0xb9617286dd0b66) (w 0x1f3a22ec9290781 0x19f42be80e7064e 0x16cc3eb884911c6 0xb9436880eb07fa))) (q (q (w 0x124e00980ba81cf 0x2ea27ec0130d19 0xb942e944ff930a 0x19f417089cc8a03) (w 0xf342d984fe8a63 0x3ac02d850109fa 0x39e07382e50da2 0x3e2172c49f097d)) (q (w 0x6be0448087035e 0x6bc13f81110d79 0x224c11a86c50426 0x1b94044808701d6) (w 0x1ac034898101ce 0x70a088c3eb00da 0x24c0bd85bd09de 0xfd405e86c90022)))) (q (q (q (w 0x9d444a80cf01de 0x162c0458089010e 0x3ba0d7c0e7011e 0x5fc12180bf1236) (w 0x5a40ba86bd0372 0x22c04480870b0e 0x1a44c082630b86 0x39c372806d00d6)) (q (w 0x1e8c409878c846b 0x17ac2f980c50272 0x2b44d8856b0f8e 0x1af40ba8233016a) (w 0x98c496823504fe 0x1f432381af0d8a 0x1b9404786d90cfe 0x170c36880d901ce))) (q (q (w 0x1ac03489810222 0x14bc2ad411180da 0x279c36c41398736 0x29c3c741af811e) (w 0x8cc25181450bca 0x13ac0b4817b0d9a 0x191c13988570b7a 0x19fc045808700fa)) (q (w 0x85408886b904de 0x1b403580691302 0x1b9436481af1256 0x29e04786d901ce) (w 0x17bc300811b056d 0x113c0f9878d0bbe 0x231c3cb8241129e 0x1b7405386c50532)))))) (q (q (q (q (q (w 0x8540d5867f00fa 0x260413788771256 0x1ae4036806b00d2 0x1b9436481af0222) (w 0x29e04786d901ce 0x130c08d81cf0525 0x1e3416785ef0bf2 0x113c0f9853310e2)) (q (w 0x231c3cb8241129e 0x24ac33f807d0532 0x44435c826f10ee 0x15ac04786d9035e) (w 0x260410a80a7093e 0x1b24036806b00d2 0x77a073c0e70dca 0xf741f181c30656))) (q (q (w 0x41400880d302f6 0x113c36a84230842 0x1ac034806d0896 0x23c36c808b010e) (w 0x9cc263882d01d6 0x29e05380e70d8a 0x162c05385dd0d91 0x1ac0348981011e)) (q (w 0x2fc3ea40a780da 0x1b842a189d281cf 0x1c05386e9119a 0x6b4288855c8223) (w 0x147c2a186bd0dc2 0xc3c27084e509d6 0x29c374817f0222 0x201c3724111800e)))) (q (q (q (w 0x51613282690d7a 0xba20d7c2e10675 0x150c37088671076 0x1ba4046808709ca) (w 0xc3c0e7c007014e 0x99613786c0846b 0x29c37482a910a9 0x912149c6bd02fe)) (q (w 0x1af4149822502f6 0x9160bf808b010e 0x260413289b50d91 0x914036806b00d2) (w 0x9143db86e4848b 0x156a122c0a70dd2 0xa4e1d082658a22 0x1b6428f85430dc2))) (q (q (w 0x1ba408886cd011e 0x1ab435e42b7814e 0x139417e84df09d2 0xe840bf8007056e) (w 0x23c36c81110d9a 0x250c33289808657 0x1ac034806d0b52 0x1502251c0a70dd2)) (q (w 0x51c26041e583ca 0x1e5436044ff894a 0x13fc0c785ff0ab2 0x19fc323855b03e2) (w 0x137c27981ab098e 0x514195831d05c6 0x139417e82450d8a 0xe840bf8007056e))))) (q (q (q (q (w 0x444366808f0db2 0x108a122c0a70dd2 0xb6c1a6846d0452 0x91428785050a0e) (w 0x1394075806d00b6 0x1c05386e9056e 0x182c105422982fe 0x76c0f8818f0bc2)) (q (w 0x23342ad856309fe 0x6ac11486e10a22 0x131c1d0832b09e6 0x23c36c81110d9a) (w 0x5fc00382b709be 0x1b8433289428223 0x16a44c0824d0a22 0x1ac03480a70dd2))) (q (q (w 0x253c36441f180da 0x167c14a82a90d8a 0x16a40f8855b0a3e 0x44405386e9049a) (w 0x7c604786d90742 0x201c4c089b50d79 0x514035806900da 0x7c437287b70d8a)) (q (w 0x7c636480a70dd2 0x90a114c1031301 0x1f84362814501ce 0x1b3408887b10422) (w 0x91605386e903e2 0x91400982f10cb5 0x7c436680eb01b2 0xade1098242848b)))) (q (q (q (w 0x1b140a286c101ce 0x1b3408880a70dd2 0x8a435e40e783e2 0x1b840738235033a) (w 0x1ac034806d048a 0x206a073c1f10d9a 0x7c41a74007800e 0x219c0d782e88223)) (q (w 0x21c00385430dc2 0x1b3405386e9011a 0x13540e7400783e2 0x22b4370414589ae) (w 0xb8417d885905d2 0x128c43341af80b6 0x6bc04680870666 0x1af41388145061e))) (q (q (w 0x444372800709d6 0x1e0f886cd01ce 0x2a42e581350155 0x22a43e4817708fe) (w 0x30433f807d0c8e 0x1b7404786d90166 0x16a43cc407d800e 0x1ba2046c0a70dd2)) (q (w 0x1b02055c0a70bda 0x12f411b40e7811a 0x516059814b0223 0x15741cd81e300f9) (w 0x241424f885b0ab6 0x1c36e808f0db2 0x39c28f8981028a 0x1ac034806d0da2))))))) (q (q (q (q (q (q (w 0x39e303820a80fb 0xe840f182ef0c3e 0x156c2ae81770596 0x2ac45487c9097e) (w 0x127c48284c91392 0x23c36c80070dba 0x23203ec07d0776 0x260403e808d8a3e)) (q (w 0x934036806b00d2 0x6e203ec0a70dd2 0x21c2bd857d02c2 0x21ec2bc40ab8116) (w 0x13f405d4145836e 0x1b3417586d1079a 0x16c0de857709da 0x2ac0a2808b010e))) (q (q (w 0x1f2425f86bd02d2 0x1a403689811152 0x36405386e900d6 0x143c00386dd093e) (w 0x1f437285a70b12 0x1e05386e901d6 0x26041d1808d0ab5 0xe84035806900da)) (q (w 0x1624287808f0db2 0x29c37480eb0dca 0xe8c0ba88fc80b7 0x92203ec0a70dd2) (w 0xfd407c408b814e 0x1c35c8089010e 0x1b141098230810f 0x1b403580691302)))) (q (q (q (w 0x6541294089814a 0x21c0458088811b 0x1ac03489810746 0x9fc05386e900da) (w 0x1f2043c0070d72 0x1af407585890a1e 0x1ac0348981010e 0x1b9402d86cd00da)) (q (w 0x16e05386e90b52 0x16a034c2db0d41 0x1ae00386b907ee 0x1c35c828302d9) (w 0x1ae44c2805b00d6 0x16c2d6805b000e 0x2612003c0a70dd2 0x114c415405b8b5a))) (q (q (w 0x1b6130823080d7 0x4405d407d8166 0x22614c894e810f 0x205a045c00d0c85) (w 0x3428d408f800e 0x29e003800b001e 0x3c31540ab861a 0x3ae003800d0016)) (q (w 0x1fba0a2c4af0fb5 0x5940e9409f813e 0x5961c581de82c3 0x235a0b6c1f90515) (w 0xf941484195859a 0x6de13989de835f 0x1f620cfc4b3033d 0x21422441bd8062))))) (q (q (q (q (w 0x77e250863a839f 0x20f8c66f0b71 0x7c0da40018b16 0x7d62c581f4836b) (w 0x240a11ac2270d49 0x6ac0fa42378a2a 0x92610d866c848b 0x19c401b803504b5)) (q (w 0x11d44a5800d0016 0x1c045424d800e 0x94e06a83dc8117 0x1f02145c1ff0115) (w 0x8042a8412b8256 0xb6e2a5859e8523 0xb8e23985490b39 0xb6a186c54b11dd))) (q (q (w 0xd7c1d442db855e 0x2f407c431d870a 0xdfc39240bd8192 0x1c00580048657) (w 0xd3e44b8754869b 0x1c2d0812b0b39 0xe160ba870686ff 0xe2e38d821b0e31)) (q (w 0x5f21d1c2ab1301 0xf6a0abc1570406 0x66442a417d87de 0xa6410d82468407) (w 0x346068806e848f 0x5e21d1c2ad0745 0x1c620c2c1850312 0xc2c1ed444984d2)))) (q (q (q (w 0x496092884688ff 0x96a251c529121d 0x13ac3e944d581a6 0x14140fd81d289af) (w 0x10f421244fd8a16 0x14061f787f0887b 0x1f9a28ac09901ad 0xe3e1c78427024a)) (q (w 0x95c270812b09bd 0x3c507412b800e 0xfd406b451b800e 0x141a299c3db07c6) (w 0x83a2a0c0070576 0xda624a849906d2 0x15de1b7837107a1 0x96a246c0070919))) (q (q (w 0x28322bdc59f0516 0x26722dcc007001e 0xe427145bd84f2 0x22c005800f001a) (w 0x5dc11745c3800e 0xecc1da87908ba7 0xaee00382ba8bbb 0x1f0202fc00700bd)) (q (w 0x1c02345e1800e 0x1160038044808f 0xfea1e9c00707a5 0x1c4a543fb800e) (w 0x3e003800e8bdb 0x32005c0070015 0x1c31c400d800e 0x17fe00386508be7)))))) (q (q (q (q (q (w 0x14e2303c0070ca5 0x1c32f4539800e 0xafe00382be8c27 0x12319c0070cc1) (w 0x1c0784005800e 0x18e6003885281e3 0x32003c007076d 0x14bc22b41d183a2)) (q (w 0x115e2d98632876f 0x95a297c3e907b5 0xab42cf463b833a 0x14140b381d28c87) (w 0x17b41f141678a12 0x15342a7834c8c8f 0x194e27584e28ca3 0xd232dc2711121))) (q (q (w 0xf8a32fc4b30962 0x13462e180a709a2 0x12cc006854d126d 0x2c01c41a18342) (w 0xf8a330c313062a 0x17ec2ea466589b6 0x151c2a2834c8bf7 0x19be00686608cdb)) (q (w 0x1906005800f0c81 0x19ba095c12b01b5 0x19be18a82a7054a 0xd2011c2b10045) (w 0x1354328865f1382 0x1942011c02304b6 0xc4c01c465181aa 0x3c18886468ce3)))) (q (q (q (w 0x13ac18487888623 0x19f60cc82588613 0x11fa33fc0bb079d 0x9d412c447f87ce) (w 0x142684689819e 0xc4412884e4800b 0x198400280730962 0xabc15885990342)) (q (w 0x214433883e2800b 0x1600285a50ca2 0x89c2d284db09a9 0xac433042518aea) (w 0x442ba8251055e 0x944002884484a3 0x146c081863e800b 0x150c2f681a11302))) (q (q (w 0x1423984750a9e 0xabc2bd41a190ea 0x68406982270016 0x686002847308ea) (w 0x89c00581a309a9 0x8c1ec819e84a3 0x1392011c1a304b6 0x8c2b682250ce2)) (q (w 0x11d423982510346 0x9342b680a68047 0x6842cd85970046 0x16002847508e6) (w 0x8e11382250065 0x29e23a84730115 0x194a0cfc8590669 0x3f408041a1861e))))) (q (q (q (q (w 0x4062e5801a81fb 0x93649e87bf0849 0x94610682a50591 0x96e1b3836d0935) (w 0x1184188c00d0c81 0x514315433588ca 0xaf615e85290a46 0x130a268c2130f65)) (q (w 0x129c44d44d58942 0x129c26544db8a42 0x165e12287288aeb 0xbe22ccc2e90f05) (w 0x41216ac32705aa 0xba43a4409b8136 0x17b62d985888b37 0x1caa315c32f0799))) (q (q (w 0x1c6a320c73d04c6 0x271c3954385870a 0x1e142cb87148ca3 0x85411845978e96) (w 0x18aa329c74d0e56 0x1084211810f0136 0x19862d988ae8c57 0x1c7a346c5b30fad)) (q (w 0x1a663a0876703ea 0xf8234ec0930e99 0x10fc17d46a5813e 0x148c3bd42fb86da) (w 0x1dc3df46ad8a52 0x412315c4210c56 0xdb421046b98016 0xf7a35ec10f05ee)))) (q (q (q (w 0x1b1621286c1824a 0x2162364c3af10b2 0x175a366c4210c56 0x1b022ebc24d06ea) (w 0x175c42c8425064e 0xa6439846d1865e 0xe2e475838a8db3 0xd220bc4170841)) (q (w 0xf7c2b780d3096e 0xf7c04c86268dbb 0x175e2eb862a8dc3 0x216416a832f0d89) (w 0x74427e42d585f2 0xebc42c850b0496 0x13921d7c4af126a 0x11bc336850702da))) (q (q (w 0x18ae25783db0faa 0x10f42a381290d71 0x43c17b86bd0a0a 0x13ac49a84af075e) (w 0x1d1c46387368d73 0x9bc37746bd8a52 0x7ec28546e584c6 0xbec16a46e98a0a)) (q (w 0x11c26981b885ab 0x440bd83eb0ade 0x41427982c1058a 0x9342c4832f11ce) (w 0x93617d82d50bae 0x1b3412686d109dd 0xc9c315424d85f6 0xebc35c84f3065e))))))))) (q (q (q (q (q (q (q (q (w 0xbd402f424d849a 0x13bc19783270d92 0xd1c02f424d849a 0x93403b824b0f7e) (w 0x86c39d424d85f6 0xbd62fd817885ab 0x156a193c0b30789 0xf820eec56103ba)) (q (w 0x9a197c423024a 0x223a01ac035006e 0x1af42c743af8692 0x1d240fa872687c3) (w 0x222443e874889a7 0xc5e1c883168baf 0x1082011c0230add 0xebc2dd45fb88be))) (q (q (w 0x1dc04d43af8dd2 0x93417d85ec8b77 0x1c7c0ba870a849b 0x7e40fd84e485f7) (w 0x1ac427b871283f7 0x13dc358872689ef 0x154e1ca855289ef 0xb5c212824b0209)) (q (w 0x92e1e9824d0026 0x3ea126c5b30bfd 0x2c2dc42d78896 0x17b619e84208b73) (w 0x164216fc30705bd 0x9c4376462b8d5a 0x98c398427184da 0x98c39746b98e3e)))) (q (q (q (w 0xb4c18146bd8e3a 0xdf420f42d38702 0x1b361a383728d93 0x1336018802f0999) (w 0x60e0c1853f1209 0x132206fc0bf01bd 0x2c28d46d186ee 0x1e1e11e856a8a37)) (q (w 0xb7e25a834b05bd 0x13623c8c10f07a1 0x13661e383c1016a 0x1c8a046c2250119) (w 0xd23ccc745042a 0x15aa01ac08d046a 0x3c46a479b936e 0x1e8613787008f3b))) (q (q (w 0xf6a3d5c3e7079d 0x21e23d6c4910652 0x17b40ef47b384c6 0xdcc19486c48bdb) (w 0xaec22083470496 0x13bc1fa84ef00be 0xbf4225832e8d8b 0xfd41e9882901f6)) (q (w 0x3d2197c6c509de 0xd1c2128417024a 0x9fc02183d300be 0xcf428946c587ea) (w 0xf4c289c1df10fa 0xcbc362877b0d5a 0x6a2197c4f109de 0x17b20afc1f902be))))) (q (q (q (q (w 0x7e629488c90896 0x17b638d826f0de1 0x15b41ef86dd013d 0xebc21283290662) (w 0xb7c02f83470d9a 0xf4c125832f09de 0x1b1610a88e885bf 0xf2407d862105a5)) (q (w 0x9bc059886b0182 0xb9c0f482088dbb 0x232432789e909fe 0x1bf428882e90f86) (w 0x133441488230dba 0x1c9a0f4c7e30c3a 0x16d42ff42098a26 0x7bc0ee80a88bff))) (q (q (w 0x18ac4f3847b08aa 0x304356861d01f6 0x1d8c13781e90166 0x1ab43f186fd0eea) (w 0x17a054c823099a 0x156c19e839706e6 0x1ab4054851103be 0x42c16b84228153)) (q (w 0x17fc10480a907a2 0x1dea054c6ad0632 0x1ab41e980a90a26 0x13bc12582df0f9a) (w 0x17f40de40a9865e 0x193c4f3841f0162 0x77c2ae882901f6 0x1c9c38f845d043a)))) (q (q (q (w 0x6f635686bf0e46 0x28541ad88770f4d 0x1d0417481390fd2 0x1b3c331876304de) (w 0x7a43af86f50d36 0x10c209cc6ad037a 0x20a40bb835506ee 0x1f24172861d0ab6)) (q (w 0xc0a0dec5290fc6 0xe6c02c82cb0c4a 0x156c1ad882902ee 0x1f8c3e482e50c3a) (w 0x2a20f4c529037a 0x39c31742df8576 0x208c0f18377007e 0x1542ae855b1052))) (q (q (w 0x1eb201fc1bd00a6 0x11e401f40e788be 0x1ab4104850f0356 0xc6405483d305be) (w 0x1d8a0dec4ef09e2 0x4e421b847b1192 0x7a401f80530ab6 0x4e6356849f0356)) (q (w 0xbbc02085cf0c3d 0x4dc05782cb01ca 0x1bf4172882904de 0x7a401f851300aa) (w 0x8240de81390776 0x6ac20682df0d5a 0xcbc05483d30a1e 0xfe27884ef0632)))))) (q (q (q (q (q (w 0x2c420f85fd039d 0x21f42c8835506f6 0x12fc2ad855d03be 0xb7c3e686ad0ef6) (w 0x2a4287803f0d4e 0xcc4360403f881a 0xd1c36684250652 0xf4c12584ef00be)) (q (w 0x1f240da84be80ab 0x17c1a384168153 0x2a2057c43f07a2 0xaec02a40a9893e) (w 0x1df41e981f880ab 0xfe01f80550f02 0x13bc21d83ed01cd 0x181430840558b6a))) (q (q (w 0x4e628b84d881cf 0x3da0dec0ad0369 0x17c36682c70662 0xf4c13f80430496) (w 0x3de27784f10c0e 0x1c04059826f0ca5 0x1cac3c2876701ee 0x2be12580af007e)) (q (w 0x14b448281e30ab9 0x2be15d80ae81ef 0x17a44de89e902f1 0x51c305860d0f3e) (w 0x1ad417381db0416 0x233407b85990aba 0x1444359867b0dce 0x194a0a3c7830a42)))) (q (q (q (w 0xf441ff80a50f42 0x1e14277824b0796 0x2bc0a38767087e 0x6ac3bf80550ef2) (w 0x5e601f872b09e2 0xffc1e582e10b31 0x1094009864483d3 0xf4408580bb127a)) (q (w 0x5e40f482e905c2 0x1e0c0a38767087e 0x13bc02a8779015e 0xfc3bf84f10356) (w 0x8c410a874c807f 0x1c6c2c3872c80ab 0x39e073820a815f 0xe3a0a3c4a70f79))) (q (q (w 0x1d42a841798726 0x127c39241e980ee 0x1c6443586ee83f3 0x16bc2ce42098e62) (w 0xaac15685b88497 0x6f605a81bc8597 0x1ca20bcc1790521 0x5e42d0429184be)) (q (w 0x1b643a041798b3a 0xca600980d685bf 0xcbe3b382eb0eb5 0xcc635685210f05) (w 0x23720d4c1fd0351 0x16cc30341fd8852 0xdde1e9861286b7 0x621c7c5110e4d))))) (q (q (q (q (w 0x1bc439f801984d6 0x147c2b043938e0e 0xa161428580881b 0xdda1b2c3650a39) (w 0x62c2ba43778b66 0x61c26544178a6e 0xd4c20f41878a5a 0xcd62318334883f)) (q (w 0xf2a1a9c3530d91 0x9cc1284431887e 0xcc6263833084a3 0xafa0c3c4ab030d) (w 0x5640ab42bf87f2 0x4761c1811c82af 0x5ea15fc5b1057d 0x5dc3e4415782ae))) (q (q (w 0x2d41e1447b8a32 0x11ec3d389bd0957 0x10dc1e144cd92c2 0x27a405444f1816a) (w 0x14de29087628a27 0x2c007800d0c79 0x160629082928aeb 0x28e21280a30209)) (q (w 0x19f2082c281120d 0x4dc24145b984f2 0x17a643587008b9f 0x20f22ffc08f04ad) (w 0x144439c4607819e 0xcdc1b383a88c1b 0x17fc4ce43378672 0x28a19cc0cf04fa)))) (q (q (q (w 0x11bc12683d306ca 0x1f2051c35b06ee 0x129c27d407d8426 0xdde1c3849886cb) (w 0xa2e270828b09b9 0x1d8a1d4c7ff0ef1 0x3432444998a46 0x16cc40245ff801e)) (q (w 0xdc01c84e08c27 0x23c2f084de806f 0x40c38444df8516 0x1c9c0d9871c89c3) (w 0xe5426e462f8e3e 0xa4c0a244dd8722 0x170c2ba80370a3e 0x151c28640378f3a))) (q (q (w 0x170e2a38678828b 0x18f614083e90a05 0x412238c4711039 0x10044c3464587fa) (w 0x194e2d486328c9f 0x78c43683010bb5 0x127c48289c90992 0x78e1d081dd0afe)) (q (w 0xc06155854b0b45 0x15fe1ac83550901 0x1bb233cc27f1271 0x1aea224c6e50892) (w 0x1c3a33ec6bf02e6 0x1b063ba87230206 0x67a364c5a90619 0x6cc39f419f863a))))))) (q (q (q (q (q (q (w 0x5e62d48178863b 0x1cfa366c46d0cea 0x1b663a08745112e 0x1b3236ec8970e39) (w 0xbac3ac46c98d92 0x149629282648d9b 0x2412376c31d0e91 0x11b445f418b8316)) (q (w 0x152446c470f855a 0x62e296818a8a93 0x1c3c2ffc00b0bfd 0x11c2364c46d0d92) (w 0x5e2238c6c90b52 0x11b42a4847108da 0x20dc11f41798d92 0x3431f446d8ad6))) (q (q (w 0x1d92238c00f0016 0x45412045498d9a 0x148c0ef4115822e 0x5f2120c33d022f) (w 0x1dc20bec50106fe 0x8340e045018762 0x5e401f463f8336 0x1b2610987ba807f)) (q (w 0x13fc0ed81ad05e9 0x173a0d6c7c90aba 0xeec42542f5885e 0x1c3e0ce84d68b9f) (w 0xf7a15ac5170569 0x26400987c5062e 0xbda04cc3cf0cfe 0x35c1e68013088e)))) (q (q (q (w 0x20c429740138a2a 0xfa40098077025a 0x4c33487c48027 0x13a413d80138132) (w 0x1914424857d0c9e 0x1cca04cc5b307d2 0x1cf213dc735089e 0x1cca18bc7370946)) (q (w 0x1b9a322c73d02f2 0x13e2327c6d302f2 0xf7a29ac3410a6a 0x19a626e828b025a) (w 0x238a33fc3ed1019 0x26021b6c3cf06da 0x189a065c56b0196 0x189e007800b001a))) (q (q (w 0x1e8613b82a904b1 0x2c006800f006d 0xde31383ef07e6 0x1eb605185550da9) (w 0x2c30a8017006e 0xfcc2ba800d001e 0xde31383ef0f3a 0x15d430a87ad002d)) (q (w 0x34005800f07e6 0x1eb631383ef0f3a 0x13a428d82eb1399 0x1e741d080370f5a) (w 0xfdc1f785750c6e 0x185400b862707e6 0xde006800b001e 0x19220b0c1610a15))))) (q (q (q (q (w 0x3c006800b066a 0x185640885fe866b 0x340058335057a 0x2ec2bb4335801e) (w 0x226421487dd00be 0x1e7400585ff0896 0x5a05dc0d9066a 0x2c05d85778aaa)) (q (w 0xcd43ce800f001a 0x15da05dc1790daa 0xd3405d86371082 0x34007800b0072) (w 0x5e436a83350f3a 0x112c16e80168177 0xe41a685330f9e 0x1e74006800f0016))) (q (q (w 0xcd409881790daa 0x15d41a6808b016e 0xfd433c40b78176 0x2602299c34d05bb) (w 0x18dc3e7801712b2 0x3c00580390a66 0x1b5419a879d001a 0x2ec2ba834d02f2)) (q (w 0x3c15e40b7816e 0x2dc188800d0016 0x2dc30a83108177 0x127c06540b78176) (w 0x2ee007800d0016 0xcc2b786530971 0x1b5405d83b1002e 0x3c006800b02f2)))) (q (q (q (w 0x91430c4017898e 0x5c29483108067 0x5e00b83110c2a 0x3400580331301) (w 0xce05b851b001e 0xc44203822908e1 0x5c075808b0066 0x34007800b0072)) (q (w 0xda005c0b70a36 0x16b418682e3118a 0x3e0d98738801b 0xcda019c42b1131) (w 0xbac37940378712 0x22e1b783ca8073 0x200a05bc2b10015 0xadc34740bb87de))) (q (q (w 0x5a065c02d005e 0x1432075c47508e6 0xdbc27e416d82da 0x2a00ac2d9002a) (w 0x1662038c07300e2 0x1bc03840738bae 0x1c6097881480df 0xf8c1ee830f0815)) (q (w 0x1ccc21587348453 0x1394038808e8563 0x151c00540718ce2 0x5b420342b78a8a) (w 0xa2a0b6c4af0a86 0x148c37e428b89ba 0xaac00b42bd8e02 0x12a44d44017855a)))))) (q (q (q (q (q (w 0x1cd4463874485b3 0x14fc14d85908623 0xcde10988d2866b 0x1d521a6c4750015) (w 0x14640d643899132 0x1e2431d41ad88f6 0x11c6140889e880f 0x1fb223ac42b0ee1)) (q (w 0x151449b44b98506 0x127c252818e89bb 0x14ac368855a894b 0x2cc13781108a1b) (w 0x11a400541118296 0xdc1ed414b88ce 0xb6c46d800a806f 0x11401b42db85c6))) (q (q (w 0xe601c86f488d3 0x167c23381f70015 0x7de15488c103c2 0x1c1a233c22d0789) (w 0x14ae38b851b83ea 0x167c38b45338552 0xb2429980e90a36 0x1bac0a087030a66)) (q (w 0x3a42d7852a81d3 0x1c0c12e826704de 0x146e1fa878a81d3 0x7fc295c5a90b3d) (w 0x1c1c0498005023e 0x1c0c29980cf0d12 0x1bac131826704ba 0x3a6074870304de)))) (q (q (q (w 0x47e2d082ad0015 0x1814033845906a5 0xab61be81cd0c12 0x1caa1a9c5010ecd) (w 0x854395437d8bd2 0xb7c3b344598e9a 0x1d441d8874e85bf 0x14ce24f896e8a03)) (q (w 0xafe1fc82bf0af9 0x135a29fc0a70aa5 0x11d43b344d7832e 0x150e288877488eb) (w 0x1dc09f846506d1 0xe4e1c9874080ef 0x1672019c44f0065 0x16cc29c454788c6))) (q (q (w 0x1cac08187168a73 0x1d022bac7830aa7 0x22840498749063a 0x17c1b1836b0bf6) (w 0x9342d98805008a 0x93629c80a302f2 0x1d9c3c181b30eb5 0xf4c330824c863b)) (q (w 0xe76140839c849b 0xee404843d387d2 0x1e7c02c81d508a2 0x186c30f85e30bb6) (w 0x19c41ec88508123 0x894113807083ab 0x26ac09783390bc2 0x1c61fb878b062a))))) (q (q (q (q (w 0xce20eac23503a9 0x75409780710ada 0xfdc4d5878b062a 0x32432f407184fa) (w 0x7562d385788193 0x8d614184010fd9 0x15b412b8163034d 0x2c2a280aa82c7)) (q (w 0x16b43eb40ab8b86 0x4600880d6834f 0x1ba06bc22700dd 0x2e4037409d813a) (w 0x1be069806e8173 0x932069c22501ad 0x5e44b840d786b6 0x93618480d2844f))) (q (q (w 0x14d2112c2250c0d 0x8e40024257894e 0x9f60bc83ae800b 0x6b2184c49f0a19) (w 0xa2408e41ad80ae 0xce62d3859e823b 0xf6a1adc3f11355 0x83e107838708c2)) (q (w 0xe1e2b285690f35 0x8ce10c80ad0465 0x112c1ec85e70b1d 0x50413a82c8875f) (w 0x5bc1c388ce8803 0x102620484b88a1b 0x127c25cc38b0ad5 0x1d0411c87470762)))) (q (q (q (w 0x1cb229ac0a30e86 0x1fb229cc5350b7e 0x221439f457787e6 0x1cb41d882770aee) (w 0x1d143a0842b0a6a 0x9de05187430a72 0x1d3429ac4a30e8d 0x9dc2d882be8a73)) (q (w 0x1d0a29cc5390e8a 0x14e629c857781ae 0x1c6c32981030e91 0x1676383853904ee) (w 0x167429c863d04ed 0x2ee05d874484ef 0x1c6c1dd86610725 0x9dc05d84e709d2))) (q (q (w 0x2ec21585768177 0x1d041e982768177 0xe8429843938176 0x10a41c987070e7e) (w 0x16cc4c286f10e8a 0x16cc4bf80bb0e82 0xe4e05d874104ee 0xe2c1c287b5122d)) (q (w 0x15f412e84290e36 0xe4c1fc857909d2 0x16dc13b80bb0e82 0x1d041c980090726) (w 0x40c38340098176 0x18cc40287490177 0xe4e38d82770b66 0x2439f89d70e35)))))))) (q (q (q (q (q (q (q (w 0x253437883930e82 0xdc1ce804487a7 0xfcc4f0830f0b6e 0x253413b83d3006f) (w 0xbac00483c0808b 0x9dc02284e70e7e 0x15da004c3930e82 0x241c987410762)) (q (w 0x962d880248013 0x5e00b80eb0b41 0x11613182130301 0xf1c19180b30035) (w 0x1724436835d06ae 0x5d40bb816f12da 0xbac2b284c310b6 0x20ac29e843881d7))) (q (q (w 0xad40bb84c484ef 0xc541ed435d90da 0x52c2d1439387ca 0xa94153800a873b) (w 0x18ec18980d2854f 0xa2a1e9c0cf080e 0xf7c1ed80cd0192 0xf4e13c83d28193)) (q (w 0x138a1fcc0930011 0x1194005408f811e 0x11cc1a6443988c2 0xdfe1bf83da869b) (w 0x1ba129c46504a5 0x2cc3ae406f8962 0x6cc39844658dee 0x16ac231817c898b)))) (q (q (q (w 0xf6c1bb836882fb 0xbdc1e7437788c6 0x1b8217bc5150652 0x1202271c493010e) (w 0xe66226842d0732 0x158c0ed81e70f49 0xea43cb41db8ab6 0x1dfa298c7350ef2)) (q (w 0x13a42a943318662 0xd3229cc7830662 0xaac1a6453d8cea 0x147c2bbc3390566) (w 0x15e629185398a72 0x134a2cec5230ed9 0x14e4356857909d2 0x15e62d988488a73))) (q (q (w 0x1ea424c45a18a72 0x1ce438982bd0b42 0x1f7c40282830ca2 0x162c29c85b3128e) (w 0xcc215ec5230d5a 0x15de15e851f0aee 0x190c40f83d5011d 0x7542d382b30672)) (q (w 0x75629c8946811f 0xaf428f808f0639 0x7541418539006e 0x23e29c85790aee) (w 0xfbc2be82810ae9 0x11c42a941d58b62 0x23c3bc82930eb6 0x1ac20eac1d50f06))))) (q (q (q (q (w 0x1dfa141c3cb05c2 0x3c40ea42bd85ca 0x1de417e89828a73 0x1c043ad803d0a72) (w 0x4b417b403d8e2e 0xf41f4852f07be 0x4b428a836c85ef 0xbdc01e852f07be)) (q (w 0xfa4346403d87d2 0x11d4468403d807a 0x1d9c096c0d70ee2 0x1d6c29c8779007a) (w 0x116c234403d8cc2 0x139c29c830f07e6 0x10241be42f7807a 0x14e401e877908ea))) (q (q (w 0xbdc3b380a306a6 0xf422b81d4807b 0xbde05c83ce807b 0x1c3439082450e85) (w 0xdf61f8825286db 0x149209cc13908b9 0x1f543bf44098736 0x2fc09a858301ee)) (q (w 0x19ec35980e101ca 0x4d613783a10eb6 0x1c041ff848d0795 0xb843d580a5026a) (w 0xfa09ac3a10eb6 0xfd4199833b061e 0x39613780e48677 0x1d9c0da896d101d)))) (q (q (q (w 0xe842e68041026a 0x5dc0ed886d0baa 0x1acc395817502de 0x13043bc86e70cf6) (w 0x1caa09ac785097e 0x19c308820b12ee 0x31c08c81e7036b 0x27242bf84890ac6)) (q (w 0x4d402b835906aa 0x12fc3bc86e70d66 0x4cc06381b4826b 0x1b9c35984890902) (w 0x156c2b181e700a6 0x10c41f585f48267 0x121c3b887670896 0x10a4086842f086e))) (q (q (w 0x4ce25f82e10266 0x10a421b85d90ecd 0x6d61d0875b05c2 0xb843b3848d0bb1) (w 0x4dc07241db8eb6 0x1c04021833a81cb 0xd4c2e5804101ca 0x6f41e189e90ab2)) (q (w 0x1c5c0ed83bb05ce 0x19ec359817502de 0xb843c287790dce 0xe840da872b0eb6) (w 0x12fc09a8133072e 0x17a020c7790982 0x93409540e58d2a 0x1202095c4eb033a)))))) (q (q (q (q (q (w 0xf3a099c39b089a 0xb4209ac2f10926 0x22dc1464137859e 0x1e3a0dac509038a) (w 0x1fca0e2c6af0cee 0x76e23183e506fe 0xb8c0f0c1e10015 0x118c2d783010b5e)) (q (w 0x3cc2028048849b 0x4b43bc404981de 0x173c1f9875b0ece 0x3ce14087ec81df) (w 0x75407880ef007a 0x2c6058820a807b 0x3be03f80850641 0xc8a096c1ab0cf9))) (q (q (w 0x1c435b41d585d6 0x4b412f826b0d86 0x9b435f42cf8d7e 0xb3c371412d825a) (w 0xbac31842cf825a 0x1032178c6cb05a3 0x5ca180c083010a 0x100c2d8857d04ba)) (q (w 0x14a430e41738d7e 0x13c16781f10677 0x18c02680650096 0x194c047435380c2) (w 0xd661a986e70c3a 0xd64367842b0909 0x187428f82b30896 0x5cc36b8081010a)))) (q (q (q (w 0x5ce1a986e70c9e 0x1b2c0be853b0dad 0x28c36983b102e6 0x5ce1ac86cf059e) (w 0x5cc19dc33b0dcd 0x12c02782cf03e2 0x184031804d00ca 0x12c09686e28097)) (q (w 0x13603480d28097 0x67427280db011a 0x13ac50e404f895e 0x12bc272882105fa) (w 0x14a436f86db033a 0x1aec03f80850a46 0x1b7a030c51f0096 0x158c288806381e2))) (q (q (w 0x125a032c083010a 0xb4436740698ffa 0xbf442f86ca811b 0x33c4d583e307ea) (w 0x2142258a050d9e 0x1adc13186c312f6 0x1872096c6bf04de 0x4b436b406180c2)) (q (w 0x2140ea406580ca 0x185c373412d80fe 0x12c35d827300c2 0x38c06786b682e7) (w 0x1fc0408173017e 0x3bc365417380ca 0xbc2077c2fd060e 0x22c41ef86cf07ea))))) (q (q (q (q (w 0x6dc32341d5819e 0x38c03080bf0dce 0x12c35d807f0102 0x75435b80d300ca) (w 0x1860b980d301de 0x1b7a077c12d0d9d 0x14a429086e7036a 0x158c30e850f0a3e)) (q (w 0x1b0c10d8083010a 0xcea0b9c36300c2 0x5cc02f41b58b52 0x6820b9c6c7036a) (w 0x1aec0b986db0602 0x28241f141738096 0x1b3c17e83db07d6 0x204042812d0642))) (q (q (w 0x5cc365806500fe 0xdda096c97b0896 0x1ff437341a18b5e 0x1b1a0dac7f307ba) (w 0x1fcc0da86e70532 0x2041f280e3017e 0x184361806500fe 0x1b2c077812d0dae)) (q (w 0x148c031407f82e6 0x5040d0861d0dce 0x1b5c03f86b707e2 0x14aa031c173025a) (w 0x57c28384b70352 0x18426388230dce 0x187428f806302fe 0x18c05385a480ff)))) (q (q (q (w 0xa544a786c68103 0x18436180650102 0x12c35d819b02fe 0x224363408180c6) (w 0x1b0c031817f0dce 0x1b6c040806500c2 0x143c28886df00fe 0x21430e85630a3e)) (q (w 0xcc36b40618106 0x1b3c36983ef0d96 0x26406b87ed113e 0x1aec03086e30502) (w 0x200404640638096 0x1b9c2d689130d96 0x12c35d828100c6 0x5ea025c0610dc6))) (q (q (w 0x1860e081c3032e 0xc44124063858a 0x9e41124065805e 0x20618c81ec80ff) (w 0x20e273845b006d 0x20c2db81ed0d45 0xa12041c0650d4e 0x97c121408589d2)) (q (w 0x1a2c10980850d0e 0xb403883f70d1e 0x1943538083005e 0x1a2c13581b080e3) (w 0x201434380710d06 0x1c603286a70106 0x13ac18783f50191 0x3fc0ec86968107))))))) (q (q (q (q (w 0x1a9c015803108c6 0x7b2042c69b00ca 0x23603286a709d6 0xf4c34782630195) (w 0x194353886b0d06 0x1c4357868b0762 0x1a6c0bc869f0856 0x21604286a3011a)) (q (w 0x1a9c13680050195 0x1a1c03886af00ca 0x762002c68b010a 0x1a2a018c02b0062) (w 0x9b434540858362 0x1c43578085014f 0x101c43f806e810b 0xc3c27582730e1e))) (q (q (w 0x1a3c123869280df 0xb4018869700de 0x1acc03286a7005e 0x1a6c0428687000a) (w 0x2040378696800b 0x1a1a016c0650d4e 0xbc015802d02a6 0x1a2a015c68b0196)) (q (w 0xb603886af04de 0x1a2c13183d30d1d 0x1a9c046802d0d06 0xb603886af00ca) (w 0xac01680a70d0d 0x22aa015c0710d5e 0x14016c6b105c2 0x1422180f10d56)))) (q (w 0x1624287802b0d46 0xac35185b50886 0x11841c94005800a 0x16bc23184948057) (w 0x25a404a88fe805f 0xa644cb81810706 0x1410d8797118e 0x318096))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1008898684031033397),(1,15089733908562725355524),(2,7),(3,1941725),(4,2039866),(5,13825851550),(6,17114800363),(7,1053942374067675190),(8,819744752983539863),(9,75264118746179203442851992),(10,1058458625931518147),(11,1153061706165239911),(12,382846104058011673),(13,145138219417609),(17,124259109716151),(18,136904701649097),(19,855784545857093782),(20,4685725226541284319257),(21,127008694247631),(22,1013430876732489835),(23,1148541614803320992),(24,571989592027619352),(25,572010485097603145),(26,873802793664045225),(27,1121523866067869848),(28,954873082366435352),(30,17047691390),(31,136355080093915),(32,9372063005305799016546),(34,572023676820955167),(35,13423018121),(36,68008866511834724789567636),(37,17),(38,71939757133102022558859426),(39,589330491614994917466362462377),(42,1143983578343186452),(44,15089778950057228369924),(45,140204444393625),(46,382838407678042137),(47,204),(48,8560329682882036834440),(49,9482671416006201909384),(51,14942214005766452543494),(52,77379554481075714448678974),(53,69825901371471),(54,247727119919161364),(55,127007083389097),(57,1144042960427139140),(59,1153045214162124959),(61,17114603703),(62,46732935602201),(63,100616656674969),(65,127007083274393),(67,10939990165),(68,571989592027619366),(69,1067474072463122637),(71,16712024175),(72,243202733820328651448662172066333514453707729506713604),(73,139653010489403),(76,16711852201),(77,10604470421),(78,106664641708181),(79,100065961246871),(80,819753549076562071),(81,16711991515),(84,267426181461682414784704806918),(85,71032952232065437472727198),(87,100063678775332),(88,1369164108997689384),(91,1148531167496429742),(92,959373384130699413),(93,92366157856821),(94,65289816507427530919305352),(96,30789882634260),(97,53332421550100),(98,1252017190694215698),(99,7248535631),(104,106663500832919),(105,13020618931),(107,2040027),(109,1040435979809603753),(110,8523276335),(111,680074332206211092),(114,14765695177),(115,1490718417781882920),(116,92367097372712),(117,210474894582734991224308023300),(120,1925345),(121,16711876777),(123,7248601135),(125,128658296528990),(126,15121510078609214046209153087049875460),(127,127008694321353),(128,215506963595273),(129,7181082665),(130,1153058408301666473),(131,237713202851774099552966148102),(133,10403119253),(135,13624737989),(136,544995484000231449),(138,252231819058225183),(139,8523702346),(141,1270064574820999191),(142,18444965493282953677927866609948557318),(143,1153061707239243950),(146,1269911),(149,8523413686082866700457),(153,53332488708175),(154,972894630990864536),(155,4631060530),(156,1866192153896326680147465527672836),(157,8117526766908730679346),(161,123156108132504),(162,8671010170415783207082),(163,59380809392202),(165,140202833862830),(166,10847144907794861588519),(171,130854635823269),(172,1400997),(173,127008492921033),(176,8707921672961711825070),(177,8486524692189158899862),(178,126457461932231),(179,1071986469458493614),(181,990910679573160136),(182,1148547113099542726),(184,14315105791298295660616),(188,2089179),(189,1351842),(190,17114800353),(192,571987942693027871),(193,69825900961833),(194,88255385108873683681992741),(195,6912598051),(197,6912663599),(198,10846928735012546469922),(199,10847144907794660253730),(200,69825498677327),(201,110513200767071),(202,1459212463790161989),(207,70125962633868248935350408),(210,14647124667723489001476),(211,140204444418231),(214,33249260271364912059645956),(215,15101239444),(217,7181344841),(219,100617059377302),(222,25692219556204164505796614),(226,5030334710891531416292169246457872),(231,14462675240287337824262),(232,1058459173606678686),(237,140754602959061),(238,7382630445),(239,7382851658),(240,140202833723566),(241,2231320101368921020383728999907332),(242,2555858464789129534723152861593606),(244,131407344877727),(249,499930348655099951),(250,92367500042293),(251,1153061707440382129),(252,15435849780),(253,1040455772025512107),(254,121501739720724),(257,855784546461147305),(259,11216115846105631408168),(260,7822239225954089713718),(261,1369121227842879528),(263,1013428677441585352),(270,7181344845),(273,1338782651207984607975840436764676),(275,140203772371034),(276,74961924220797439194628246),(281,382836758209134611),(282,16711852185),(283,7181082669),(288,13624139883),(290,69822948220969),(292,69823804902848700724215863),(293,140203706294494),(294,17114685665),(296,1153022121666224288),(297,123709555138719),(298,1044936280432255112),(299,486447590541058127),(301,9445746394416463519904),(306,7382851664),(307,100066833408057),(312,83571004350505),(315,69825901379663),(317,8265123229804727623734),(318,71335294362929938671821002),(321,990910679572381803),(324,382838407678042141),(325,8560329705974935371934),(327,1613931),(328,1116958682111205417),(329,60480320970825),(336,314465787518850522659967598598),(337,193137688850243785514731831302),(339,13825990839),(342,172879228499638258845803380607088704225286),(344,8265123229802445840438),(345,140204444598494),(346,1747456580682645508),(347,131407411994782),(349,1941739),(350,1144040757645901892),(351,140754200305877),(357,1148554258247311480),(361,1468225710895726663),(362,1116992771199557683),(363,128658297315455),(364,56630956286002),(365,140754603040951),(366,905316444572688534),(367,1144030865799151679),(369,140754603040975),(370,7248601156),(372,876612),(375,11953868503918762827842),(378,436900847008587801),(379,7969952814328316182681),(380,116561655931074),(381,116559507521573),(385,1468216364308684866),(386,1468229558850871362),(388,7248601167),(390,140754603040943),(392,1008906380612730974),(395,9371981917420815867958),(398,1144042962441273470),(403,382851052867067929),(404,878301993499820183),(405,128658296397876),(407,1144030867007455301),(408,1144042963648626799),(410,69825901060143),(411,56630352207925),(412,140204444598462),(422,17114587310),(423,8486403049913471115334),(429,123709957791897),(430,117268608713992147396853764),(433,17181548747),(434,495455339820146730),(436,77379554490087314837536928),(438,119858042757210),(442,14966546581),(445,8523489359),(446,123707340349593),(450,11274764325),(451,382851601817575460),(452,8486403049913471189084),(453,1490995),(455,15704367156),(460,53332421501005),(462,9445881514501254660270),(465,140201558532148),(468,1144042963245850720),(469,123159329734856),(470,123159329751240),(471,8523413698176286384255),(475,8523571279),(478,15772082339),(479,127007083389081),(484,14499523693536048365572),(496,126456052047966),(508,139654688669864),(509,1843421),(512,9445746380121335791769),(516,7181443151),(523,58830784749615),(527,1486237360290619461),(540,15101321390),(542,986405430141468826),(548,100065759666233),(555,16712032469),(556,17046683699),(562,8043735262827290992661),(563,3136315825087289139237),(566,589329584920143750655992324146),(568,16711753897),(571,1053942371987136553),(573,6912647213),(574,30789882757155),(575,122060086567113),(581,1153022671489073215),(582,1810645),(585,13087473813),(588,1053958869560975444),(593,69825901371483),(594,1324112719359836199),(597,414377900465627165),(598,58829979541554),(604,12214616146),(605,382851051658977300),(610,954863183741919286),(614,973052004297215174123473469444),(616,3800308533151081603113),(617,128654135779434),(618,7181205540),(619,1040455772226789539),(620,15287846144530282596244116079808397316),(621,58830784749609),(622,1058472921193373862),(623,8560329705973794463902),(624,900812291632070709),(625,118760544600213),(632,436895898602479645),(635,128654135623748),(638,1062978719843958946),(639,7248076835),(640,981901280421765192),(641,140204444418232),(646,46733002711075),(649,267426181720080960749280821254),(653,110514207645849),(659,32439351549988),(664,9371999954914773827643),(665,56630352240693),(666,1035897739793883194),(667,1053958868487168084),(670,17114652895),(671,1076488968768700583),(672,130857656139946),(673,128657893728352),(675,140754603065569),(676,1117009269243183173),(682,53332421550153),(684,14499438098204019703812),(687,91882421060840776687517736),(697,1022421581300048022),(701,633902376736029476273035395222),(704,58830785093705),(705,240184850066509599230654464004),(707,66524144902180),(715,139654621102200),(716,139653681233988),(717,15704031290),(718,1053962168095858778),(732,7010587002960048496790),(733,13892804757),(734,855784546461098137),(736,14647012050793696116740),(738,188180185373013794954013704196),(739,15089787958356128956422),(742,3252489),(744,7181492294),(745,30789882757165),(746,14610163604140780027908),(747,128655075303518),(749,14351918195407746891782),(750,2089298664070889265111775794298884),(751,14610172612439680614406),(754,8523309103),(758,83571004358713),(759,3219739),(760,16711950489),(761,17181794524),(764,3219755),(766,3219787),(768,3252519),(769,4058644014976307970095),(774,128655075156022),(777,16711999657),(785,3252551),(789,128658296528958),(790,10201784469),(791,128657089167412),(793,17181794517),(794,481941791085076530),(796,17114579143),(797,8523224525002509721750),(799,8560329682881969725576),(800,1144014369366941753),(802,100064014581814),(805,59379332751380),(808,139653681111092),(809,17114685653),(811,130305551278274),(813,4464440851153048338457),(816,2039961),(818,1076487319434092694),(820,8560329705974935519430),(822,1076489519061254295),(823,127006949236919),(826,17114652847),(831,1040455223880523926),(832,306275564543836180),(834,1044962122311188519),(836,104465886920857),(838,16711876791),(840,124808261599429),(842,120960574922953),(844,139652205183060),(846,139653010489470),(848,8781708636060866953378),(850,8191327255110419177624),(852,1053968771675185248),(854,128658296529007),(856,7248633924),(858,7181492262),(860,954863184681533497),(862,900819989152989241),(864,128657894211680),(866,544982288115867673),(868,441402796966076469),(870,1117002666804420677),(876,1008922878185881658),(878,900773257492873268),(882,819738703185780789),(884,1062978719843958959),(886,128656282918970),(903,1040455772226904233),(963,441397847687356455),(966,14462598659850004201478),(968,990909029634605204),(969,1008922878186094661),(970,30789882552339),(971,69826370822199),(972,15033172019),(975,14351864145614343290884),(976,1148554806459416726),(977,252231819058339862),(978,188181697009966716149051817988),(979,14499483139698522718212),(983,60480388079689),(984,15772475570),(985,544969643463712790),(988,1008889885857849365),(989,53882177364018),(991,128656686538949),(993,7382851626),(995,1769969080590188548),(996,7248601124),(997,53881774612516),(998,15705358435),(1000,58830784970802),(1002,127007888842902),(1003,140754200232119),(1006,17114693852),(1010,1884165),(1012,8523669566),(1013,53332018798600),(1018,69825498669118),(1019,252231819259576340),(1020,100063678734341),(1021,140754200363209),(1024,140754200207544),(1025,136904768757976),(1026,140754200354985),(1029,8523472958),(1036,69825901084719),(1038,1153061707843354831),(1041,8523669542),(1043,7382818886),(1044,8523669574),(1046,8523669598),(1047,8523702334),(1048,1035941177416278213),(1050,1071985919501590726),(1055,17114603710),(1062,17114800281),(1069,59380205264969),(1072,58829979689010),(1073,1053968769662468258),(1074,7248633892),(1077,414377900465627161),(1078,14315015698961427202052),(1081,14899789847),(1082,140754603065527),(1083,265743167897444377),(1086,8523702366),(1088,140754602025055),(1089,12818833502),(1093,53881573138485),(1094,60480052191267),(1099,53332018798662),(1100,53332622934089),(1101,495452590436704297),(1102,3136198723250170396697),(1108,59380540547113),(1111,17181909145),(1118,15168004259),(1120,17114579127),(1123,69825297080375),(1125,121502545199177),(1126,876580),(1127,5503361059),(1128,50583642480713),(1129,6912884786),(1134,50583239729172),(1136,1153061708111864030),(1140,544982287713189913),(1144,59380540809289),(1149,128657827389637),(1150,59377386430500),(1151,69822948237338),(1154,7382818854),(1156,13355704423),(1157,14966317159),(1158,14497136735),(1159,69826371133531),(1160,572015983461146715),(1162,1071984270166999111),(1164,128657088421972),(1167,1071985919501590729),(1169,11879170128),(1170,140754199847065),(1173,69825498406943),(1174,69825498374175),(1176,252230719546728493),(1177,65289410679062857581273236),(1183,1724175665335251888982071854546948),(1185,1153061708111863998),(1186,819747501359702073),(1187,16712007864),(1194,1751954682080706564),(1196,436899197338689561),(1198,126458065084500),(1199,50033483989069),(1200,53332018872397),(1202,1153045763179724995),(1206,14351949740946371952644),(1207,53881573171253),(1211,59380205002793),(1215,1153058409308397769),(1220,7181320242),(1221,9445746380121402900633),(1223,21103076649220553042591711637287256068),(1224,69826169806939),(1225,69825901060151),(1226,1153038616017846344),(1227,571989592027619350),(1231,628943666177924526870420431049),(1233,436900847008981065),(1234,120960574849177),(1237,122060287697049),(1238,122060086370457),(1239,1035951068121260128),(1241,30789882757161),(1244,436899746758762521),(1246,118780540864369113610452996),(1247,571987942693027887),(1248,1071983720075387046),(1249,69826169495607),(1252,7382769741),(1253,14966317163),(1258,127008492822678),(1262,8781690615065019236521),(1265,59379332751396),(1267,8523620431),(1268,50583239565331),(1270,1081701851094536381957766235719026983231864836),(1271,126452360929332),(1272,15704285236),(1273,382836758209249299),(1274,136355146301539),(1278,46734747705364),(1279,1117021358972141679),(1288,1035944471051493460),(1290,118479416146543790858043398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2173071 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aa032c3b111a5 0x102038c4eb095e 0x1d2a020c77f093e 0x14111408185aa) (w 0x236025886c810b 0x175204ac04b0f4d 0x12c02c40a78096 0x14025806680b3)) (q (w 0x1402585c680cf 0x12c00285da8157 0x1402585de8193 0x14025878c8197) (w 0x3be002879e81c7 0x1562096c0050b81 0x140014153800a 0x57e00285828007))) (q (q (w 0x5ce0258005131d 0x686002804b1429 0x6a6002804b13d9 0x47602580050239) (w 0x26f20d8c0050f8d 0x144b641b58096 0x70e00283c88383 0x6920e7c005039d)) (q (w 0x12c2ee41a5800a 0x766002895483ab 0x3f6002804b01f9 0x7b6025800509b1) (w 0x41e0258005020d 0x2a602580050151 0x6f602580050379 0x13320f8c04b0f49)))) (q (q (q (w 0x140f142238096 0x12c49f41e38096 0x140f24225800a 0x12c28941e58096) (w 0x12c15a4243800a 0x6b602581ac848f 0x97e002804b0559 0x9ae002804b0545)) (q (w 0x246002804b0121 0xa16002804b0541 0x3aa150c04b06b9 0x4e2075c0050096) (w 0x1712002c04b000a 0x12c0e241398096 0x716077808c8097 0x99c38a82910e75))) (q (q (w 0x69421780a684cf 0x8ba148c41d0836 0x98c39c422f8dca 0x27fa151c7810e4e) (w 0xc541b442ad811e 0x31c2c742b587b6 0x37c1ee42cf8a52 0xb4624687dc81bf)) (q (w 0x2da0b8c0c902e1 0x18b41ee40b7855e 0x1a4422383cc855f 0xbc6239847e85ab) (w 0x632180c6230195 0x5b2183c0cb0c02 0x250c165838d0722 0xca4431416d91c2))))) (q (q (q (q (w 0x7fc3d040118022 0x1f5c19c834d07ae 0x1d42165c2a91182 0x1c84059847111ba) (w 0xc5449286f6862b 0x2643ae43158b66 0x6cc3a84315862a 0x251c2f984ed0eda)) (q (w 0xc5421482810b66 0x1db218ac0990eba 0xf2194c7210206 0x1c3219cc31506da) (w 0xce400683150652 0x15740488194862b 0x14840a383651392 0xc3c237828a8123))) (q (q (w 0x1234072432982b6 0x2e416a82f681cb 0x142a16ac4b5096e 0xbcc1b080b9117a) (w 0x12341e583cd00be 0xfac07282bb05aa 0x78c29680c885ab 0x4cc2288041048e)) (q (w 0x1d3443b867b1132 0x1dc416a870104de 0x3c43bc872b0efe 0x115c32987850eb6) (w 0xee423e812c83c7 0x127c2e9856b014e 0x78c216877f0cf6 0xb54380826f10ee)))) (q (q (q (w 0x1164395877f05b2 0x1e143bc87710e9a 0x78e329845701e2 0xb1416082550d39) (w 0x194c31980f1007e 0xb5402381e308ae 0xb14160825483c7 0xe140b180ae84ab)) (q (w 0x9f409280930b2e 0xfc1a3843d04aa 0xb04329845701e2 0x18cc2c282bb00be) (w 0x158430580b0807f 0x114c14d80c903ba 0x9142c787e908aa 0x1c843a183a10a52))) (q (q (w 0x2be3b487510ed6 0xfe16a8047007d 0x952058c5350e89 0x2c4049804709de) (w 0x78c16a803f015e 0x3c4319865308ae 0x2b405a81c4807f 0x2c607785f6815f)) (q (w 0x1dea0b1c5f901c5 0x77638887250206 0x200c27680f109b6 0x1c620f1c0250806) (w 0x45a0f1c1e30206 0xce401e856b082a 0x94051817d0f9a 0x13b438287030426)))))) (q (q (q (q (q (w 0x78c2ca84031006 0x5f4078808f007a 0x1ce4268872683c7 0x3c40ee81e30e26) (w 0x13b42d8857d04ba 0x78e01284031006 0x183438c88a90e09 0x7740f180090532)) (q (w 0x5f4012803d01e2 0x96201880309da 0x7120f1c4030d1a 0x87c1a1833f038e) (w 0x7162b584f909f6 0x3c417583270c5d 0x5f406b83390762 0x20143e88754843f))) (q (q (w 0x1d5c10a84e10762 0x3c42d8821f0e3a 0x5f60be80d70672 0x5f437e803905d1) (w 0x130201cc0f10be2 0xfbc2be828105f6 0xe43b189190942 0xafc07880090b62)) (q (w 0x195a01cc1e30b62 0x17bc071417d8926 0x1c7405986f283c7 0x21607e8084843f) (w 0x1bf207ec12d0c51 0x184213ec7270166 0x79c228820b00ce 0xe7c21685630902)))) (q (q (q (w 0x15c1cc89c90a2e 0x82e10987a280af 0xa6410d80290509 0xa637b874304d2) (w 0xbe1f88141005d 0x242134c6350ec9 0x2460a382570686 0x28c158827b1131)) (q (w 0x1cf439880390e6a 0x95e276872f0132 0x1cbc478800d0c19 0xa044a384ed04ae) (w 0x184c04c87310e6e 0x16cc319847684af 0x9ee38c82570e0a 0x1cc201bc4e7006d))) (q (q (w 0x1bbc38c801904f6 0x1cbc12b87050cc2 0x82200cc661006e 0xac439983b10cc2) (w 0x1cc400c80a30072 0x35c18b8732806f 0x6401c87350b16 0x183445487188147)) (q (w 0xdc12b87050ca6 0x28c39e80190e6e 0x15342a781e08033 0xdc2d78546806f) (w 0x15ac11081c4806f 0x63e27f818e8147 0x1674294804f0ed5 0x163c2c9851f052a))))) (q (q (q (q (w 0x13e225814b0ee2 0xa9c2c9844b08fd 0x86c4df41c5852a 0x1d0c18a876f0052) (w 0x7ac2fe81ce8053 0xdec1aa82cd068a 0x45c27d882f10fa 0x1284291826505d2)) (q (w 0x786078876d0a22 0x826155814b0495 0x46a125c3a500bd 0x202c3d9810903c6) (w 0x8c447f81810bca 0xa9c39982130e86 0xc543b787210496 0x4261048771052a))) (q (q (w 0x17c15c844500d1 0x8243b885b5052a 0x13c24b40698212 0xfec125804f8282) (w 0x1bdc2da82a5054e 0x9b413787330e1a 0x1c84034825d04c6 0x2a034c3150ede)) (q (w 0x1d0c0fa820d06fa 0x17c0fb83a50ee2 0x16d403487210802 0xb242ce89228213) (w 0xd7c005813f02ce 0xe5c03483a506d6 0x55c0dc411b8b6a 0x4fe139820d0332)))) (q (q (q (w 0x4fc1ce811b0ee1 0x9cc02f83a7008e 0x42608485b500d2 0x42443a836d0ee1) (w 0x270c3b641098b6a 0xdac1af874302ce 0x9fc164805f041a 0x1ccc2da80690282)) (q (w 0x1dc4014810906da 0xc543b7826308f2 0x151c39081090e66 0xa439940698b6a) (w 0xa612e827304fe 0xb840de813b0eb9 0x144417482310982 0x1114084c76d0942))) (q (q (w 0x1d0c10a80f100be 0x944027411b8e42 0x1c3437b814107f6 0x98c136826f0e66) (w 0x1c8418a876f04ba 0x13e08d85b500d2 0x80409783950015 0x1644102848a80d3)) (q (w 0x125c1cb80290ac2 0x16d4027851f08f2 0x37a014c36d07f6 0x4c4221848f08ca) (w 0xa40a086f704de 0x37e18a876f0e42 0x23a43ae86330211 0x9bc06f8743042a))))))) (q (q (q (q (q (q (w 0x16d401481410dee 0xa618a876f0e42 0x37e01480370ee1 0xc2407b80e7083d) (w 0x144417484f90aba 0x1db2073c47b0206 0x1c8411380e7049a 0xa43b8804f0a3e)) (q (w 0x39a014c0df0ed6 0x152c3b5876d094e 0x147c390814b0a9e 0x1dc2014c029009e) (w 0x2062014c02903c2 0xc04169404f853e 0x1c8429080e681bf 0x37c4144109893e))) (q (q (w 0x20b419a892b00d6 0xb8c186801681bf 0x37c4b740178b52 0x1d0c39080170ee2) (w 0x1da4084876d093e 0x6d408040df8052 0x5bc00283230222 0x1f2c172817502ee)) (q (w 0x16175849f0742 0x2bc21b80eb0789 0xc7c1ab82ff03da 0x5dc42d82eb0646) (w 0x2be24f87cb02de 0xc9c080c87701d5 0xbac057801b04de 0x2be24f87cb02ea)))) (q (q (q (w 0x172c0e081b50781 0x5dc0b780af0b92 0x1d0c39086670f96 0x1da418a876f093e) (w 0x2be06f82eb0052 0x1d7401f85810ed9 0x1da406f8319015e 0xc0a057c4c70052)) (q (w 0x37e26584cf0952 0x34c06a866d1381 0x137415380db004e 0x1d42013c4af033a) (w 0x92417e830f112e 0xa43b487710e86 0x356057876b095e 0x2084c5a911c1))) (q (q (w 0x3543998743004e 0x1c8401481090ee2 0x35622580af0ed6 0x16a433a881d023d) (w 0x46e43987b28213 0x143411b84f10449 0x5d41c384c30466 0x3ac4b7412f8942)) (q (w 0x1bc3a187510512 0x199c250812f0e1a 0x2bc3b580290ed2 0x20c3a8413f8e42) (w 0x5bc06087cb08ca 0x26fc2b580e30386 0x4fc38687330426 0x1da433384a1025e))))) (q (q (q (q (w 0x1c84057876b0052 0x1d7406a876d0eba 0x1da43b8845308aa 0x1dac22580290212) (w 0x167414940d5815e 0x534146412f8eda 0x6ac0658601027f 0x414c8089137e)) (q (w 0x114c22a82130e86 0xa43b481090ee2 0x1c84057876b0896 0x1da4013812e8297) (w 0x4be057876b0052 0x4bc0a6c0930e85 0x56c3a8814b0e66 0x112c084877101aa))) (q (q (w 0x35601480af0ed6 0x33c344866f07c5 0x1ccc38686f7033a 0x1dbc131826d04de) (w 0x2bc3b58721062a 0x1d4206ac44b01aa 0x2bc3b5806f025e 0x1dac0848771029a)) (q (w 0x1d0a014c029015e 0xa4097c733118e 0x1dac084877101aa 0x4e42434029815e) (w 0x3542c7413982be 0x1dac014853d0ee2 0x9c097414b815e 0x1dc406a814b0b3a)))) (q (q (q (w 0x2bc3b580290a7a 0xa429e877106da 0x4b2014c0af0ed6 0xb92057c0a702de) (w 0xc2c00540d585c2 0x52e01e8784825f 0x22a0a6c0090e95 0xfdc050408b86e2)) (q (w 0x732050c3db07c6 0x10b420d415782c6 0x5e4014415f8522 0x2004140800082c7) (w 0x16cc004871d0072 0x40c38e4001807a 0xa04384800d0eae 0x61f480010a06))) (q (q (w 0x21c04ec09d10c5 0x1f34047889a82cf 0x4144bf800d03ba 0xff40d380190b5a) (w 0xf3c09a81668333 0x16b402d897f001a 0x1c4c28880d507fa 0x25fc00681dd0332)) (q (w 0x16e1fe85ad020a 0x2404c80390125 0x1a32000c00100b6 0x94049405b87e6) (w 0x16c1f9800901e6 0x16e2d687fa804b 0x1c2c38f81030ec5 0x5e401481dd00ca)))))) (q (q (q (q (q (w 0x139c27680090436 0x4012805b001a 0x641f981a680b7 0xb2a012c02500b6) (w 0x1b202dc0190b66 0x16c10d871d043e 0x1d3c42686f30012 0x24a02dc0250002)) (q (w 0x2401c805b0c26 0x16c299875480b7 0x9406b85010e3a 0x1554000c0090002) (w 0x1ee44fe40258052 0x16cc01483b1115e 0x960008039004a 0xfa400083190025))) (q (q (w 0x4e1f482350d1a 0x16e01280390ebe 0x8dc3ca8877015d 0x132417f806591fa) (w 0xd4413080010012 0x198c165801900be 0x1bd42d9876112ba 0x246404787630cc2)) (q (w 0x24488803c8013 0x263b080290ec6 0x16cc00488cb0be5 0x16c009871f0002) (w 0x441f14001804a 0xacc42681e90142 0x16b400686390596 0x4225844f0296)))) (q (q (q (w 0x35c2b8802900b6 0x2629e81088003 0x184c1fc400d8002 0x601c8001001a) (w 0x212006c42b0711 0x4604b8343067e 0x13ca009c1b70125 0x427740198002)) (q (w 0xe6000877c804b 0x1ca201ec0010dfd 0x43b2405b8002 0x216000840a80db) (w 0x1cea047c0010eb1 0x43c040978002 0x28600086768133 0x1c52057c0010eed))) (q (q (w 0x42cb40d58002 0x3ce00086cc81af 0x27d2082c0010a91 0x402041678002) (w 0x12e000804a8083 0x2020bcc0010451 0x40b640818002 0x666000826682db)) (q (w 0x9a20d3c0010545 0x33c2dc40018002 0x6e62138028836b 0xc4c4e0806907c5) (w 0x18ec12c856d01a6 0x10840144069833a 0x736067806881a7 0x52a074c0e901a9))))) (q (q (q (q (w 0x1ae403641dd8c82 0x78e35e808e83c3 0x135a0f6c5ed0299 0x111c34a41f78966) (w 0x8263fc80a08403 0x5120e6c2790399 0xd8400a4145895e 0x7fe0ff853e802b)) (q (w 0x80a10fc4b11381 0x841124203854a 0x2de05b857a844b 0x267a107c20f0755) (w 0xb0403142278652 0x14602881ac80c7 0xa20d6c3470051 0x11ac01442298696))) (q (q (w 0x8d61a480288467 0xa2124c43b0051 0x11bc014424b88be 0x966220802884af) (w 0xa2133c43f0051 0x109401442698846 0x85e10b847c8053 0x1122028c05300a1)) (q (w 0x612029c25d1316 0x22341dc81c70162 0x15ac27d86b50f92 0x1c9c1c7832b095a) (w 0x1c94078871b0716 0x19540b1803703f2 0xcac3d740b18e32 0x1c7c17880090e3a)))) (q (q (q (w 0xe3c4f8856b0762 0x1c8c2d482e302c6 0x61605883a30716 0x250c38f81f90f75) (w 0x71e2d481630c66 0x1ebc44680510121 0x1c9419584170d6a 0x1ac42b583b10012)) (q (w 0x71c393838f13e2 0x1c6405881850e46 0x652028c65502c6 0x20fc30f87230f5e) (w 0xec41dc81cb0006 0x12b42b584fb03be 0xe3c4f8851f0d62 0xaa40e3859f0e4e))) (q (q (w 0x58c2d4865500a2 0x44c05f80b68007 0x4b408680cb0246 0x88405182870392) (w 0xd0c00884190e36 0x13040a881d70682 0x58c28884fb03be 0x15a42b382110caa)) (q (w 0xe5428f844b0472 0x23042d482a90b3e 0x4416d87268023 0x1c6a008c38b0b52) (w 0x2aa001c0110006 0x18843128153030e 0x144404c40118606 0x12cc25880b880a3)))))))) (q (q (q (q (q (q (q (w 0x1efc2dd82688147 0xdd401440ab91f6 0xfac08540b181a6 0x206040856a816f) (w 0x72c0b7818902a9 0x8cc00540b98942 0xcf4069410d84ae 0x48e0f581568227)) (q (w 0xaa443a81ff0d11 0xf2096c5a91182 0x11142c4415184c2 0x9b4074415580be) (w 0xec4416864482af 0x4c407c80a50786 0x4441441858906 0x58c0ee8191030f))) (q (q (w 0x2941e183b30762 0x974098811901f2 0x24240ee40f98892 0xec417081630666) (w 0x209a08cc3c3078e 0x155c31282e70606 0x8b412180590986 0xde41cf8119016a)) (q (w 0x61407c8489072e 0x1c6412e847b13d2 0x66402183190cb2 0x16624f844907ea) (w 0x126a05ac3a700bd 0x50407cc5b507f6 0x25c05a8449080a 0x9741fa89328233)))) (q (q (q (w 0x30c0f041858332 0x58c0c280a501ca 0x1cda0c2c1190e6a 0x120c22580590212) (w 0x1660b180970856 0x5dc048c0f70121 0x3de46682e502de 0x1cd402c80e50e61)) (q (w 0x11240c281310232 0x20c0cc4059812e 0xf12084c0970892 0x115400841858382) (w 0x20b41d983b50702 0x4629484c90ad6 0xe2c00882010e61 0xc6432c849f00be))) (q (q (w 0x46402c81dd0e6a 0x164084873680b3 0x10e41f882b480b3 0x42604b80590892) (w 0x4662b0851f0a81 0xe842b1860d095e 0x78c0e981090e6a 0x4640d3418980b2)) (q (w 0x1640f183a1119a 0x233407881a68233 0x5a40ac81190e6a 0x6240cb84b3037e) (w 0x18c03082050586 0x1860cc825d0c7e 0x137a031c5b50211 0x14a03ac07500f2))))) (q (q (q (q (w 0x5ec0ae80750b6a 0x18c106819b0376 0x18e04b819904ba 0x111c1e880ed0795) (w 0x17c17082eb0e62 0xec22483a10646 0x1cd402c81e3012e 0x18e030806300eb)) (q (w 0x184031814100e9 0x772030c0970892 0xfc401784951216 0x16d404b84490282) (w 0x269414781a680c7 0x1cd40028731007e 0x112432c871900c6 0x1cdc02c81e3012e))) (q (q (w 0x1cd400281e080c7 0x17c03183fb088e 0x78c32c8719012e 0x186030873700b2) (w 0x112c106888300a5 0x1dc24a83a50016 0x1640cc83f101f2 0x16d404b84490282)) (q (w 0x17c1fd803703ba 0x14e0308059004a 0xc8c19081370609 0x32c2e486230036) (w 0x279c49585e50192 0xe2c396800903ba 0x131c02987350742 0x9bc0cc81ab004a)))) (q (q (q (w 0x1640f180970e32 0x8d4282405380c2 0x18606682dc80b3 0xfc407c836b00bd) (w 0xaec32840638282 0x1c8c0f1850f0f5e 0x14c131800300c6 0x20c411872480eb)) (q (w 0xc395882f0476 0x1de0cc805304c6 0x1e628e836b01f1 0x1d415d8077034d) (w 0x5bc07e841e80eb 0xb3c17284c1022e 0xed41d980830072 0x99c14140778142))) (q (q (w 0x143c03b806d07fe 0x69c0b3888b1322 0x14c0cc80af0576 0x1de0ee807500b6) (w 0x101415d814100f1 0x5c01c407780ee 0x1d403b85a902da 0x84c1dd800080f3)) (q (w 0x39403640cd8072 0x1e40d38009019a 0x16c029807702c6 0x22c02f407780ea) (w 0x262045c3eb00f3 0x2401c8861002e 0x16c109808b03c2 0x5e0b1807500a6)))))) (q (q (q (q (q (w 0x512045c46713c5 0x22a066c00b03a2 0x59c16a81e1020a 0x16c109850f0ad6) (w 0x1d403b808f00a6 0x143c15687ae8117 0x18c057801703ba 0x5e03a8077011e)) (q (w 0x5c16a8105097d 0x1d4287808b0aca 0x54402d401780ee 0x5c031c0530892) (w 0x13ac3f581e2802f 0x8ec06f40758332 0x1c944f78591040e 0x188c308801b00ea))) (q (q (w 0x24b406580670b9a 0x18c06c81ab13ce 0x98c001872b01ba 0x1c6a00dc0530332) (w 0x3c432840678f2e 0x6c391806700eb 0x98c001872b03c2 0xc03a401b80a6)) (q (w 0x1cac033805304c6 0x1d602982630006 0x98c00180670e55 0xbf436e406780a6) (w 0x19444f78083106a 0x1d439180670a3e 0xc39580630036 0x14c13181e10332)))) (q (q (q (w 0x18c16a86508037 0x6c02982630006 0x151402c401b80ce 0xfec0174059895e) (w 0x2344047402f80c6 0x78401780af0856 0x58c00d801705a2 0x19e4c9814c805f)) (q (w 0xe401781dd00a6 0x5417c40758036 0xeb402f81ad06e6 0x561dd847900b2) (w 0x23c0d382ad0525 0x5401781dd0036 0x17a00ac075002e 0x23c019807584b2))) (q (q (w 0x23c01980150036 0x5601781dd0036 0x18c16a89c3034d 0x54036814d00a6) (w 0x5601781dd0036 0xa406981290199 0xa602c81ad09fa 0x2bc00b85b502a9)) (q (w 0x162200ac01b002a 0xcdc02d4017802e 0x6c01c801b00a6 0x111c0f082590762) (w 0x18c00a8083002e 0x2f416e40178332 0x80416383f50086 0x18c0cc801504ba))))) (q (q (q (q (w 0x18200ac05f002e 0x19a41ed4017827a 0x49c04d87908037 0x164c22580d304d2) (w 0x17a017c267052a 0xf42029c0d306c6 0x9a41b083cb016e 0x17c2c9844b01a6)) (q (w 0xa202cc7f504ce 0x1b2014c2bb095e 0xba43ba40618f76 0x1de13e83c480c7) (w 0x83a045c45101c5 0x2ac1e5409b86ce 0x24438840ab8162 0x2ae05583cc8123))) (q (q (w 0x34a05bc1230f85 0x42c3c840bd82d6 0x2f413480d307d6 0x2c608780b0817b) (w 0x1361de804d0add 0x26e2066c0f70ea9 0x131439c40df885e 0x48405b40ed8e5e)) (q (w 0x21f44178523018e 0x92c12480d2816f 0x40a380c7867a 0x12940d580188003) (w 0x3e611f856b08da 0x2da07ec3b112bd 0x2da082c8cf046e 0xbb40b841098a1a)))) (q (q (q (w 0x42e2ad82e906f6 0x4aa08cc14f0319 0x7d43924123895e 0x10cc25541278e8e) (w 0x8dc04641298762 0x3f609480fd0257 0x1c8a046c1c10119 0x45a09ec7271322)) (q (w 0x19520a2c2e9083e 0x1a0432a41478412 0x76010801d003e 0x8f40f7821504d5) (w 0x115422985910022 0x7e0028823093e 0xc405f80d902f1 0x8740954021932e))) (q (q (w 0x53e0ea87868257 0x8941e2822b09a9 0x14340e0856b0432 0x4ae09582370942) (w 0x14342b581c301c5 0x22a0a8c49f00d6 0x2a439b408b889a 0x2a610982190c1a)) (q (w 0x15aa08dc11b0e61 0x7cc0f240a98152 0x104410b815e82ab 0x3da0acc40f0826) (w 0x3de33187631232 0x17ac07180c50415 0x114408a8482818b 0x54e0a980c5022b))))))) (q (q (q (q (q (q (w 0xba435687970e71 0xaba0aec59b057a 0xcb400d415f87ca 0x126c12d820f064a) (w 0x1ca00dc1410146 0xf9400d815f0896 0x8c41c7401b85c2 0x541c5801b02ba)) (q (w 0x6bc05285b501e2 0x110c1f283cb05c2 0x7d405d84d28037 0x16d40be858880e7) (w 0x1a2422183cb035e 0xf94129800b0346 0x2e072802b054e 0x11840a0883109c5))) (q (q (w 0xf2c04d84910936 0x6bc00580e507ca 0x2e00d85b50886 0x17940c082990509) (w 0x12844b781048037 0xae3b189190e3e 0x8543a485110209 0x127438780728137)) (q (w 0x112c08940a38ad6 0x1d3205dc87d022e 0x44e250810592de 0x5763b182df105d) (w 0x14440d980dd0215 0x57e3a4872d0a46 0x183400785230215 0x19fc07c400f8e72)))) (q (q (q (w 0x180410d80bf0a3e 0x3c14c89970f2e 0x11e40af85e50196 0x6c1db85d70896) (w 0x1c9c39c8749008a 0x11e4015838b1312 0x1bb2007c00b002a 0xec407f80ed0036)) (q (w 0x15a42eb815d0896 0x2c00a8479001e 0x3c3e684b8801f 0x6c05d8738808b) (w 0x5741d8815f0492 0x15a407d862b0242 0x2c23c8015008a 0x6f402a400f801e))) (q (q (w 0x54395859910ca 0x1e0c288800b0ece 0xa6c083400f801e 0x1d041bc84150242) (w 0x99408b882f10fa 0xae3b184990056 0x7ac0eb828704bd 0x21f43e189890292)) (q (w 0x23341748117105e 0x73402440458a46 0x2940a08275019e 0x12617589fd00ee) (w 0x1243ab809b0145 0x402024c0450e4e 0x1d2437e875704de 0xd6c07f86730e4e))))) (q (q (q (q (w 0xec4124824b0176 0x12623c802b0092 0x114393896f0e91 0x9241258052808b) (w 0x1f3402283b100a7 0x16d423c802b0092 0xcba007c00f0016 0xec42cc824b01fe)) (q (w 0x2c3b3872b020a 0xae00787830942 0x4141d880c703bd 0x128401583310e56) (w 0x2c00787670f06 0xa8405681d88017 0xae17589fd001f 0x1fa44168121029d))) (q (q (w 0x1c640fc89ef0996 0x3c1e240458e4a 0x2e078800a801f 0x1c9c38c89c30e35) (w 0x1d8416f87e88093 0x16d403c858880ab 0x9c407440778886 0x15b41ec89648137)) (q (w 0x80c0db803500be 0x9cc2da8439054a 0x2d41fd84908147 0x1d12051c0a30b6a) (w 0x99c05e40b58a62 0x2d4225844f0177 0xf32063c00b0bae 0x8ba058c3cb0162)))) (q (q (q (w 0xbd404a80e982ee 0x231c38d86f100ae 0x63a07cc1470622 0x1c8c43b8089048e) (w 0x3e422786f90e8a 0x32c07180c90c02 0xedc0a380dd0302 0x3a40b940f9802a)) (q (w 0x1bbc02b887700b2 0x3e439687190e6a 0x2c00a8147076e 0xadc0fd89dc81d3) (w 0x2c412b83d5021a 0x99c01f84af017a 0x15bc10880e9005e 0x31c01f84c7095e))) (q (q (w 0x12bc113402f8356 0x39401740b189d6 0x31e1f380aa805f 0xec44ac8793064d) (w 0x1c8c019871c81d3 0x1be401986f281f3 0x1fd2019c0f901d2 0xce019875f05be)) (q (w 0x1c8c3dc81110c95 0x17a074c6f90ea6 0xbc01980298052 0x59435240f98016) (w 0xf82069c0d304d2 0x34e04280d30896 0x86463844b0041 0xbc01980f901a5)))))) (q (q (q (q (q (w 0x6c3a240d38016 0x1d4069401b8e6a 0xce005802f0066 0x1b6203ac2550be5) (w 0x34e1ed802105fa 0x1ab402a87970dd9 0x175c22580ed01a6 0xbc0198085002a)) (q (w 0x13ac48f40338016 0x34e25d889c80ab 0x1be439187b90426 0x152076c0150e6a) (w 0x1561f0858f0a3e 0x3b63af83b101d9 0x3b6076844f00a9 0x1d8202ac0550065))) (q (q (w 0x1cc43a089930042 0x34411481b88043 0x7dc4ea8071013e 0x1d1c294801e80e3) (w 0x163408e40d18e36 0x7c3cb873681f3 0x344229804501f2 0x540a3838b0036)) (q (w 0x112c01080710016 0x5401980ed00aa 0x38200dc00b005e 0xec08b86fd04fa) (w 0x27c0dc833d033e 0x13ac1878179017e 0x7c3bd4021802a 0x144411b81088077)))) (q (q (q (w 0xec0738736808b 0x1ab43e680d10f2e 0x57401085d7089e 0x2d4024844b089e) (w 0xbc0a3801b0bae 0x4fa00dc0330016 0x264c044821b0532 0x241408c80108043)) (q (w 0x159c0888976805f 0x1c6c4d987068067 0x6c4a2838b0126 0x27cc0d8401b8016) (w 0x84c28681c30ad6 0x14a400f882c8077 0x21940a480b6803f 0x150c39182370f86))) (q (q (w 0x6a02ac7750752 0xc43a2408985aa 0xec3a040318e6a 0x32c30080210e36) (w 0x279c06e818101c6 0x2240d58021803a 0x6c06c838b0062 0x1c6a01dc00b002a)) (q (w 0xec04983850b0e 0x5dc293403b8016 0x24ac4f3850d0352 0x1c6439882890bca) (w 0xc4044803b0e5a 0x6c06c8015003a 0xfac055403b8016 0xa24095408984ce))))) (q (q (q (q (w 0x8439c872d0157 0x57402480730356 0xec2eb844f0112 0x541c5801d0062) (w 0x6e00d80d90016 0xa74183851709fd 0x1fa4411827702e6 0x862f2847b093e)) (q (w 0x21dc01080270ee5 0x1c8c049826f048a 0x2c33586f90e8a 0x9aa018c01b0472) (w 0x20b40f7803b88aa 0x8e401387471046 0x4d401a404993ce 0xfc039c27307ce))) (q (q (w 0x16414a801b004e 0x1a1432d40898062 0x2d6383873f0032 0x56c3ea824f075d) (w 0x1ec40118313016a 0x20b2011c01b095e 0x8c09381830076 0x24c1c287070de2)) (q (w 0x2c02c89e70112 0x8e018801b0472 0x192018c0e5007d 0x18c132813706aa) (w 0x1d14391879904de 0x1dd437c83a90a86 0x243c05d403b8cd6 0x15b41d7821f0a3e)))) (q (q (q (w 0x16414a80db006a 0x674139806f00d2 0x2c011803b0036 0x99c16b80bc80b3) (w 0x1ca031c6ad121e 0xec00d8063038a 0xee02c800b0046 0x24c02cc3851199)) (q (w 0x2c011803b09a6 0x7bc09083068047 0x1fa4482882d04ee 0x48c3b989af093e) (w 0x1d7c137850d01d2 0x6ac11c86f90e46 0x12402e86fa8077 0x164c41689ef1422))) (q (q (w 0x1d8202ec0270b1e 0x1bea031c829069e 0x20b402e89ef04de 0x21448680270b1e) (w 0xec013806305fa 0x70c069405d84e6 0x1bec10a80b30a1a 0x27bc50880490342)) (q (w 0x9c2c78593105a 0x3443a0404993ce 0x1d8443b802080cb 0xba010c6f50e3e) (w 0xbe4f7872503f2 0x8540a886c50df5 0x32c3008021005e 0x12422a80650bca))))))))) (q (q (q (q (q (q (q (w 0x9c3f281ab0472 0xec4f3805d0632 0x2c00d802304e6 0x1bd4137871e8043) (w 0x1bec24f80108093 0x124017826f042a 0x179449580cb0c02 0x8e44f3802103da)) (q (w 0xc6401387e50356 0x8c139803b00ba 0x2272008c00b0036 0x1c1c378871b0066) (w 0x24c04d83850d32 0x4600580230022 0x1d7c02a826f0155 0x19ac3ba86f90e46))) (q (q (w 0x1d04022871a8043 0x512017c1ed0e92 0xce3b18499121e 0xee393813d0289) (w 0x1b14022c12b0df9 0x17f400e80330512 0x24ac4f385e501c6 0x1bf407e8144803b)) (q (w 0x74024826f0c9a 0x38c06485fd0076 0x279c01785e51256 0x2c01180110042) (w 0x5fc14a86888023 0x1dcc4d788230b22 0x2c3a28093039a 0x4200ec0110036)))) (q (q (q (w 0x7c3a3402185aa 0x7e3a0865d039a 0xefc00c89150db1 0x95c33286888033) (w 0x151415b890f054e 0x12bc06780190a3e 0x1d1c068882c8033 0x1c6c3a0801f0032)) (q (w 0x6c008801d0cba 0x3200cc0210016 0x1a8402682290a36 0x147c2de80350ae6) (w 0x20b42c9858f052a 0x33c0db807f04ea 0xfd417e8062801b 0x7e06789ab07c6))) (q (q (w 0x112c416800d0ec1 0x4ba006c1cd003e 0x33c28d8017036e 0x640068092802f) (w 0x6c005801d0042 0x64c2c7400d8022 0x1d2428887af0e7e 0x6c00881cd0d5a)) (q (w 0x134a00cc01d001a 0x66006801900b2 0x243c08689ad003d 0x73435680cf036e) (w 0x6c00580190126 0x3600e800d0022 0x7c2008c0270061 0x1ebc2b181f31262))))) (q (q (q (q (w 0x58200cc3a10426 0x12bc09d810f0dd2 0x554301401b807e 0x226408a81330116) (w 0x146404a801b0852 0x37c2b780190a1e 0xfc1d084c7095e 0x13d4109867b0eb6)) (q (w 0x1de40d580e500ae 0x1d9c34e800d0016 0x5439e877912b2 0x34380872b0016) (w 0x99c014803e8033 0x7600c80e50037 0xcbc3ad80eb064d 0xa2a010c7670cf6))) (q (q (w 0x1c4275830f04ae 0x4440208023895e 0x21dc00e87670042 0x1c0439580150e9a) (w 0x1a7400c800b001a 0x1dfa00cc00d0016 0x19ec04180c50446 0x2b408a813301b2)) (q (w 0xec4061842b0eb6 0x1de416a87670aaa 0x2c39e8213002a 0x1c5a00ec00d0e56) (w 0x5400e80299366 0x34395873d0426 0x15ac4b0802a803b 0x112c09c402b81d6)))) (q (q (q (w 0x4943d98269052e 0x9fc06c80f5017e 0x12f40c2402f8086 0x1222019c7f70182) (w 0x10a43d98483039e 0x3d40178131017e 0x25401980a51266 0x174c0c58517048e)) (q (w 0xfd4041877f0082 0x9fc10987790cf6 0x1d6c021874d0512 0x19ec3a682890056) (w 0x1cf410980150ef2 0xb543b3801d0e56 0xa4005800d0032 0x1cac39e8213002a))) (q (q (w 0xe841774019801a 0x3bc053861b01be 0x15c4c483b9034a 0x99c09d401d895a) (w 0xeec00ec01d0053 0x1cf410987790cf6 0x166417082370206 0x1444432816f002a)) (q (w 0x1cac00c87830016 0x1d9a015c00d0e02 0x1cf4380802b00fa 0x54a015c00d0e56) (w 0x12b44c483b902b2 0x21940b782370426 0x19ec01484090a22 0x1de406c82e10426)))))) (q (q (q (q (q (w 0x20c02040298f06 0x1c5c0158029063a 0x1e0c2cc85110206 0x2c39e80150032) (w 0x1a7200cc00d0e56 0x3400580190022 0x44c2b4801c8053 0x8dc46682e102de)) (q (w 0xa43c185990206 0x1c04137867b0776 0x2c00687790e56 0x840918040803b) (w 0x1a7443b82730222 0x1d9c13780190e9a 0x343958701003a 0x1bc38b40218016))) (q (q (w 0xc7428881030082 0x2c00e80210f06 0x7600c800d0e56 0x25dc38b81cd0081) (w 0xa43c184a10a22 0x64006872b0016 0x5c3ad4021803a 0x14013877e8053)) (q (w 0x7439580290cf6 0x1de401087670032 0x2c34e800d0016 0x5c38b4005801a) (w 0x1e0c2cc8103065e 0x6400e8021000a 0x24c2002c00d0e56 0x10bc0f381f10716)))) (q (q (q (w 0x22643d789a30ac6 0x2e00a81470742 0x157a006c0090009 0x62c2e8860f0636) (w 0x2e425f8237034a 0xc0b187530ad6 0x5e335850f0356 0x5c00cc2010a39)) (q (w 0x1dd43b987450d52 0xe2c3e682d10e6a 0x5e0028653001a 0x58c3d788810015) (w 0x2652005c0030b52 0x16a400583bb019a 0x1f94168850f0006 0xb4200ec00502c6))) (q (q (w 0x5c00e86530032 0x5e002800d0356 0x110c02f836f0275 0xc168838b002e) (w 0x1b2200bc015000a 0x1cd43af8773093e 0x66002800302c6 0xb8c186834d023d)) (q (w 0x1eba010c5a9003b 0x1d8448c80f70a6e 0xec427880a88053 0x1f3400181630052) (w 0x6600280190042 0x18e408d838b0f75 0x58c41f8463052a 0x6412687cd0006))))) (q (q (q (q (w 0x5c006802b800a 0xbe0108004802f 0x942019c5a905b5 0x7a42a881b50286) (w 0x167c1ca80090066 0xce46085a90552 0x5e002801700f6 0x5bc389800b0121)) (q (w 0x130427b897702ee 0x143c1dd87cd02c6 0x343f2801905a2 0xbc00280030d82) (w 0x76c015400b802e 0x1400580370b52 0x21c249809c8017 0x1c00cc36f07a2))) (q (q (w 0xae09682d100be 0x10ac43581290089 0x1f9436080290762 0x58c096802b02ae) (w 0x3400580170006 0x2c03d802f000a 0x231c0a64003800a 0xc0a580af089e)) (q (w 0x4404b80b10036 0x232002c0310006 0xf141448177086a 0x534286868111ba) (w 0x2564011808f01e6 0x2bc050803d0166 0x3a005c00300da 0x362b5896109e2)))) (q (q (q (w 0x15940e08247097d 0x534286800d0512 0x284005808301e6 0x25c109806d015e) (w 0x14001805b0006 0x19c01c400b802a 0x25c00580030296 0x7f403a400b8006)) (q (w 0x9c0478025008e 0x16c01e80b30016 0x36001800500da 0xecc035892b030d) (w 0xc64007c8d3076a 0x53410a80a1001a 0x1403680270072 0x16c00580af0296))) (q (q (w 0x43400f400d8006 0x53400680cf0026 0x1401380390946 0xc0a5800b015e) (w 0x2ba002c00301ae 0x2e001814b1322 0x99c06389cb0179 0x140a580990016)) (q (w 0x9040dc400b8006 0x25644e58179013e 0x52c0578083007a 0x12a006c00300da) (w 0xecc43e850d08aa 0x13c167888b076a 0x5404b800d0072 0x23c0b3805100b6))))))) (q (q (q (q (w 0x2bc005806d0526 0x52c00282ad0132 0x854007400d8006 0x340378039029a) (w 0xa4c047805b0142 0x264057800b00da 0xc0a58005055a 0x1c1f580188017)) (q (w 0x24168807900be 0x18400585a9003a 0x16c01980970426 0x7404c8163094e) (w 0x2c00480390b52 0xf9403b40078006 0x16d40294009800e 0x25c10980008017))) (q (q (w 0x1c04c805100b6 0x600180090072 0x6cc04783ed0145 0x264004806d0002) (w 0x202000c003000e 0x23a004c00b0762 0x59c004400b8366 0x2a004c003000e)) (q (w 0xc04c800900de 0x110c01640018002 0x14404c800100da 0x1c0788003000e) (w 0x1408180988003 0xc00080d500b6 0x1440b384c0800b 0x1402d81750042)))) (w 0x16001800101aa 0x404c810301a9 0x14078800300b6 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  intro h32 h44 h50 h52 h56 h58 h59 h61 h64 h94 h96 h105 h107 h114 h120 h122 h123 h125 h126 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u30 := (R u94 Z1481 94)
  have u93 := (R u126 (R u96 (R u94 Z1511 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1520 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1522 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1523 94) 96) 126)
  have u43 := (R u107 Z2170 107)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2173071 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z1156 71),Z2265,Z3501⟩,⟨(R u7 (R u6 Z317 6) 7),(R u96 Z1419 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3942⟩,⟨Z599,Z1752,Z2732,Z4031⟩,⟨Z900,(R u7 Z1976 7),(R Z3103 u123 123),Z4159⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z1235 57),(R (R Z2323 u105 105) u125 125),Z3644⟩,⟨(R u65 Z408 65),Z1553,(R u57 (R u50 Z2493 50) 57),Z3962⟩,⟨(R u7 Z706 7),(R (R (R Z1824 u44 44) u52 52) u164 164),(R u56 Z2807 56),(R Z4054 u90 90)⟩,⟨Z939,(R u56 Z2028 56),(R (R Z3260 u123 123) u125 125),Z939⟩⟩,⟨⟨Z164,(R (R Z1345 u59 59) u155 155),(R u126 Z2363 126),Z3868⟩,⟨Z477,(R u96 (R u94 Z1626 94) 96),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),(R Z3984 u90 90)⟩,⟨(R u96 Z784 96),Z1866,Z2832,(R Z4079 u93 93)⟩,⟨Z1002,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3321,Z1002⟩⟩,⟨⟨(R u7 Z285 7),Z1378,(R u107 Z2413 107),Z3916⟩,⟨(R (R Z551 u44 44) u140 140),Z1693,(R Z2644 u123 123),Z4006⟩,⟨(R u65 Z832 65),(R u70 Z1938 70),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4117⟩,⟨(R u7 Z1113 7),(R (R u107 Z2221 107) u123 123),Z3386,(R u7 Z1113 7)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u56 Z1176 56),Z2269,Z3524⟩,⟨(R u71 (R u70 Z343 70) 71),Z1440,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3946⟩,⟨(R u6 Z638 6),Z1775,(R Z2750 u125 125),Z4036⟩,⟨Z913,(R u71 Z1993 71),(R u126 (R (R Z3205 u122 122) u125 125) 126),Z913⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1263 u90 90) u93 93),Z2329,Z3665⟩,⟨Z425,(R u96 Z1567 96),(R u57 Z2502 57),Z3968⟩,⟨(R u71 Z727 71),Z1831,(R u56 Z2811 56),(R Z4060 u90 90)⟩,⟨Z950,(R Z2060 u120 120),(R u126 (R u96 Z3294 96) 126),Z950⟩⟩,⟨⟨Z190,Z1351,(R Z2377 u78 78),Z3901⟩,⟨(R u107 Z504 107),(R u96 Z1638 96),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3988 u93 93)⟩,⟨(R u1 Z798 1),Z1892,Z2846,(R Z4085 u93 93)⟩,⟨Z1019,Z2161,Z3351,Z1019⟩⟩,⟨⟨(R u71 Z301 71),Z1385,Z2418,Z3922⟩,⟨Z560,(R u50 Z1705 50),Z2682,Z4014⟩,⟨Z845,(R u70 Z1946 70),(R u57 Z2928 57),Z4132⟩,⟨(R u7 Z1122 7),(R u107 Z2252 107),Z3422,(R u7 Z1122 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1216,Z2281,Z3550⟩,⟨(R u1 Z370 1),(R (R (R Z1453 u30 30) u61 61) u157 157),Z2482,Z3950⟩,⟨(R (R Z656 u30 30) u142 142),(R u107 Z1783 107),(R u56 (R u50 Z2754 50) 56),Z4042⟩,⟨Z923,(R u71 Z2002 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z923⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z1292 u30 30) u58 58) u154 154),Z2334,Z3742⟩,⟨Z434,Z1579,(R u121 Z2528 121),Z3974⟩,⟨Z739,Z1842,(R u56 Z2815 56),Z4066⟩,⟨(R (R Z975 u52 52) u148 148),(R u57 Z2070 57),(R u126 Z3302 126),(R (R Z975 u52 52) u148 148)⟩⟩,⟨⟨(R u6 Z259 6),Z1365,Z2386,Z3905⟩,⟨(R u107 Z513 107),(R u1 Z1650 1),Z2623,Z3994⟩,⟨(R u1 Z809 1),Z1905,(R Z2855 u120 120),Z4104⟩,⟨Z1043,(R (R Z2168 u105 105) u122 122),Z3372,Z1043⟩⟩,⟨⟨(R u71 Z309 71),Z1395,Z2422,Z3928⟩,⟨Z575,Z1721,(R (R Z2695 u114 114) u120 120),(R Z4018 u93 93)⟩,⟨Z856,(R u70 Z1951 70),Z3052,Z4139⟩,⟨(R u7 Z1129 7),(R u107 Z2256 107),Z3469,(R u7 Z1129 7)⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1226 57),(R (R Z2299 u61 61) u173 173),Z3613⟩,⟨(R u65 Z396 65),Z1547,Z2486,Z3956⟩,⟨(R u7 Z695 7),Z1799,(R u56 (R u50 Z2766 50) 56),(R Z4048 u90 90)⟩,⟨Z929,Z2013,Z3246,Z929⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1322,(R Z2354 u62 62),Z3823⟩,⟨Z451,(R u96 (R u94 Z1616 94) 96),(R Z2537 u114 114),Z3980⟩,⟨(R Z760 u32 32),Z1850,Z2820,Z4072⟩,⟨Z998,(R u57 Z2083 57),Z3317,Z998⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1373 u123 123),Z2398,Z3909⟩,⟨Z527,(R u65 Z1676 65),Z2630,Z4000⟩,⟨(R u65 Z824 65),(R u6 Z1923 6),(R u56 Z2869 56),Z4110⟩,⟨(R u6 Z1067 6),(R u107 Z2214 107),Z3380,(R u6 Z1067 6)⟩⟩,⟨⟨(R u71 Z313 71),Z1409,Z2435,Z3934⟩,⟨Z579,(R Z1743 u114 114),(R (R Z2721 u61 61) u181 181),Z4024⟩,⟨Z866,(R u7 Z1967 7),(R (R Z3099 u122 122) u123 123),Z4146⟩,⟨(R u71 Z1148 71),Z2261,Z3489,(R u71 Z1148 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1158,Z2266,Z3505⟩,⟨(R u7 (R u6 Z318 6) 7),(R u96 Z1420 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3943⟩,⟨(R Z602 u5 5),(R Z1768 u43 43),Z2738,(R Z4032 u90 90)⟩,⟨Z905,(R u7 Z1978 7),(R u126 Z3198 126),Z4161⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1237,(R (R Z2325 u105 105) u125 125),Z3645⟩,⟨(R u65 Z411 65),(R Z1555 u32 32),(R u57 (R u50 Z2496 50) 57),Z3963⟩,⟨(R Z709 u143 143),(R (R (R Z1825 u44 44) u52 52) u164 164),(R u56 Z2808 56),(R Z4055 u90 90)⟩,⟨Z942,Z2033,(R Z3261 u125 125),Z942⟩⟩,⟨⟨Z187,(R (R Z1346 u59 59) u155 155),(R u126 Z2367 126),Z3897⟩,⟨Z480,(R u96 (R u94 Z1627 94) 96),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3985⟩,⟨(R Z787 u78 78),Z1869,Z2843,(R Z4081 u93 93)⟩,⟨Z1003,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3323,Z1003⟩⟩,⟨⟨(R u7 Z286 7),Z1379,(R u107 Z2414 107),Z3917⟩,⟨(R (R Z552 u44 44) u140 140),(R u50 Z1696 50),(R Z2645 u123 123),Z4009⟩,⟨(R u65 Z834 65),(R u70 Z1940 70),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4118⟩,⟨(R u7 Z1116 7),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3388,(R u7 Z1116 7)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1184 u32 32),Z2275,Z3545⟩,⟨(R u71 (R u70 Z344 70) 71),Z1442,Z2462,(R Z3947 u90 90)⟩,⟨(R u6 Z644 6),(R u107 Z1777 107),(R Z2751 u125 125),Z4037⟩,⟨Z916,(R u71 Z1997 71),Z3211,Z916⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1277,Z2330,Z3668⟩,⟨Z428,(R u96 Z1569 96),(R u57 Z2503 57),Z3969⟩,⟨(R u71 Z729 71),Z1833,(R u56 Z2812 56),(R Z4062 u90 90)⟩,⟨Z951,(R Z2061 u120 120),Z3296,Z951⟩⟩,⟨⟨(R u6 Z255 6),Z1356,Z2382,Z3902⟩,⟨Z506,(R u1 Z1644 1),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3991⟩,⟨(R u1 Z800 1),Z1895,Z2847,(R Z4087 u93 93)⟩,⟨Z1022,(R (R Z2164 u105 105) u122 122),Z3352,Z1022⟩⟩,⟨⟨(R u71 Z302 71),Z1389,(R u107 Z2419 107),Z3923⟩,⟨Z563,(R u50 Z1707 50),Z2683,Z4015⟩,⟨Z847,(R u70 Z1947 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z4134⟩,⟨(R u7 Z1124 7),(R u107 Z2253 107),Z3424,(R u7 Z1124 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1220 57),Z2283,Z3551⟩,⟨(R u1 Z373 1),(R (R Z1454 u61 61) u157 157),Z2483,(R Z3951 u93 93)⟩,⟨Z686,(R u107 Z1786 107),(R u50 Z2759 50),Z4043⟩,⟨Z924,(R u71 Z2003 71),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z924⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1293 u58 58) u154 154),Z2336,Z3752⟩,⟨Z437,(R Z1586 u93 93),(R u121 Z2529 121),Z3977⟩,⟨Z743,Z1847,Z2817,Z4068⟩,⟨(R (R Z977 u52 52) u148 148),(R u57 Z2072 57),(R u126 (R u96 Z3303 96) 126),(R (R Z977 u52 52) u148 148)⟩⟩,⟨⟨(R u6 Z261 6),(R Z1370 u123 123),Z2390,Z3906⟩,⟨(R u107 Z516 107),(R u1 Z1655 1),Z2624,Z3997⟩,⟨(R u1 Z811 1),(R u6 Z1912 6),(R Z2856 u120 120),Z4105⟩,⟨(R (R (R Z1051 u69 69) u86 86) u93 93),(R Z2169 u122 122),Z3373,(R (R (R Z1051 u69 69) u86 86) u93 93)⟩⟩,⟨⟨(R u71 Z310 71),(R u96 Z1406 96),(R u107 Z2425 107),Z3929⟩,⟨Z576,Z1724,(R (R Z2699 u114 114) u120 120),Z4020⟩,⟨(R u50 Z858 50),Z1952,Z3095,Z4141⟩,⟨(R u7 Z1130 7),(R u107 Z2257 107),Z3470,(R u7 Z1130 7)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z1229 57),(R (R Z2300 u61 61) u173 173),Z3632⟩,⟨(R u65 Z399 65),Z1549,Z2487,Z3957⟩,⟨(R u7 Z697 7),Z1800,(R u126 Z2787 126),(R (R Z4049 u90 90) u93 93)⟩,⟨Z931,(R u56 Z2019 56),Z3247,Z931⟩⟩,⟨⟨Z141,Z1327,(R u126 Z2358 126),Z3825⟩,⟨(R (R Z468 u78 78) u90 90),(R u96 (R u94 Z1617 94) 96),(R u50 Z2551 50),Z3981⟩,⟨(R Z763 u32 32),Z1851,Z2821,Z4074⟩,⟨Z999,Z2117,Z3318,Z999⟩⟩,⟨⟨(R u70 Z273 70),(R Z1374 u123 123),(R Z2404 u43 43),Z3910⟩,⟨Z528,(R u65 Z1679 65),Z2639,Z4003⟩,⟨(R u65 Z826 65),(R u6 Z1924 6),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4112⟩,⟨(R u6 Z1069 6),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3382,(R u6 Z1069 6)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1410,Z2437,Z3937⟩,⟨Z580,(R Z1744 u114 114),(R (R Z2722 u61 61) u181 181),Z4026⟩,⟨(R (R (R Z896 u86 86) u90 90) u114 114),(R u7 Z1968 7),(R (R Z3100 u122 122) u123 123),Z4153⟩,⟨(R u71 Z1152 71),Z2262,Z3491,(R u71 Z1152 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1163,Z2267,Z3517⟩,⟨(R u7 (R u6 Z319 6) 7),Z1421,(R (R Z2459 u64 64) u176 176),Z3944⟩,⟨(R (R (R Z627 u69 69) u78 78) u93 93),(R Z1772 u43 43),(R Z2747 u125 125),Z4033⟩,⟨Z907,(R u71 Z1988 71),(R u126 (R u94 Z3200 94) 126),Z4166⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z1257 121),(R (R Z2327 u105 105) u125 125),Z3651⟩,⟨Z421,(R u96 Z1565 96),(R u57 (R u50 Z2497 50) 57),Z3964⟩,⟨(R u71 Z723 71),Z1826,(R u56 Z2809 56),(R Z4057 u90 90)⟩,⟨Z945,Z2039,(R (R Z3263 u123 123) u125 125),Z945⟩⟩,⟨⟨Z188,(R (R Z1347 u59 59) u155 155),(R u126 Z2369 126),Z3898⟩,⟨(R Z496 u43 43),(R u96 (R u94 Z1628 94) 96),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3986⟩,⟨Z792,(R Z1874 u5 5),Z2844,(R Z4082 u93 93)⟩,⟨Z1004,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3327,Z1004⟩⟩,⟨⟨(R u7 Z287 7),Z1383,(R u107 Z2415 107),Z3918⟩,⟨(R (R Z553 u44 44) u140 140),Z1698,(R Z2646 u123 123),Z4010⟩,⟨(R u65 Z835 65),(R u70 Z1941 70),(R u57 Z2926 57),Z4120⟩,⟨(R u7 Z1118 7),(R u107 Z2250 107),Z3390,(R u7 Z1118 7)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u96 Z1194 96),Z2276,Z3546⟩,⟨(R u71 (R u70 Z345 70) 71),(R (R (R Z1450 u30 30) u61 61) u157 157),Z2469,(R Z3948 u90 90)⟩,⟨(R u6 Z648 6),Z1778,(R Z2752 u125 125),Z4039⟩,⟨Z919,(R u71 Z1999 71),Z3231,Z919⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1283,Z2331,Z3689⟩,⟨Z431,(R u96 Z1570 96),(R u57 Z2505 57),Z3970⟩,⟨(R u71 Z730 71),Z1837,(R u56 Z2813 56),(R Z4063 u93 93)⟩,⟨Z952,(R Z2062 u120 120),(R u96 Z3297 96),Z952⟩⟩,⟨⟨(R u6 Z256 6),Z1360,Z2384,Z3903⟩,⟨(R u107 Z507 107),(R u1 Z1647 1),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3992⟩,⟨(R u1 Z804 1),(R Z1900 u69 69),Z2849,(R Z4089 u93 93)⟩,⟨(R Z1025 u5 5),(R (R Z2166 u105 105) u122 122),Z3353,(R Z1025 u5 5)⟩⟩,⟨⟨(R u71 Z303 71),Z1390,(R u107 Z2420 107),Z3924⟩,⟨Z568,(R u50 Z1710 50),Z2693,(R Z4016 u90 90)⟩,⟨(R u50 Z849 50),(R u70 Z1949 70),(R u121 Z2943 121),Z4135⟩,⟨(R u7 Z1126 7),(R u107 Z2254 107),Z3425,(R u7 Z1126 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z1223 57),Z2287,Z3559⟩,⟨(R u1 Z379 1),Z1534,Z2484,(R Z3952 u93 93)⟩,⟨(R u7 Z691 7),(R u107 Z1789 107),(R u50 Z2760 50),Z4045⟩,⟨Z926,(R u71 Z2004 71),(R (R (R Z3237 u59 59) u61 61) u191 191),Z926⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1294 u30 30) u58 58) u154 154),Z2340,Z3754⟩,⟨Z440,(R u96 (R u94 Z1614 94) 96),(R u121 Z2531 121),Z3978⟩,⟨Z746,Z1848,Z2818,Z4069⟩,⟨Z984,(R u57 Z2074 57),(R u126 (R u96 Z3306 96) 126),Z984⟩⟩,⟨⟨(R u6 Z262 6),(R Z1371 u123 123),Z2392,(R Z3907 u90 90)⟩,⟨(R u107 Z519 107),(R u65 Z1670 65),Z2626,Z3998⟩,⟨(R Z814 u145 145),(R u6 Z1918 6),(R Z2857 u120 120),Z4107⟩,⟨(R u6 Z1060 6),(R u107 Z2201 107),Z3375,(R u6 Z1060 6)⟩⟩,⟨⟨(R u71 Z311 71),(R u96 Z1407 96),(R u107 Z2427 107),Z3930⟩,⟨Z577,Z1730,Z2700,Z4021⟩,⟨(R u50 Z860 50),(R u7 Z1962 7),Z3097,Z4142⟩,⟨(R u71 Z1139 71),(R u107 Z2258 107),Z3472,(R u71 Z1139 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z1232 57),(R (R Z2302 u61 61) u173 173),Z3633⟩,⟨(R u65 Z402 65),Z1550,Z2488,Z3958⟩,⟨(R u7 Z701 7),(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R (R Z2802 u86 86) u114 114) u120 120),(R Z4051 u90 90)⟩,⟨Z933,Z2022,(R (R Z3258 u123 123) u125 125),Z933⟩⟩,⟨⟨Z161,Z1333,Z2360,Z3854⟩,⟨(R (R Z472 u78 78) u90 90),(R u96 Z1623 96),(R u50 Z2560 50),Z3982⟩,⟨(R u96 Z771 96),Z1852,Z2823,Z4076⟩,⟨Z1000,Z2122,Z3319,Z1000⟩⟩,⟨⟨(R u70 Z276 70),Z1375,(R Z2408 u43 43),(R Z3911 u93 93)⟩,⟨Z532,(R u65 Z1682 65),(R Z2641 u123 123),Z4004⟩,⟨(R u65 Z828 65),(R u6 Z1925 6),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4114⟩,⟨(R u6 Z1073 6),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3384,(R u6 Z1073 6)⟩⟩,⟨⟨Z315,Z1411,Z2439,Z3938⟩,⟨Z590,Z1746,(R (R Z2725 u61 61) u181 181),Z4027⟩,⟨(R (R (R Z897 u86 86) u90 90) u114 114),(R u7 Z1973 7),(R (R Z3101 u122 122) u123 123),Z4155⟩,⟨(R u71 Z1153 71),Z2263,Z3498,(R u71 Z1153 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u56 Z1170 56),Z2268,Z3519⟩,⟨(R u71 (R u70 Z342 70) 71),Z1439,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3945⟩,⟨(R u6 Z635 6),(R u107 Z1774 107),(R Z2748 u125 125),(R Z4034 u93 93)⟩,⟨Z911,(R u71 Z1991 71),(R u126 (R u94 Z3204 94) 126),Z911⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z1258 121),(R (R Z2328 u105 105) u125 125),Z3663⟩,⟨Z424,(R u96 Z1566 96),(R u57 Z2499 57),Z3967⟩,⟨(R u71 Z726 71),Z1828,(R u56 Z2810 56),(R Z4058 u90 90)⟩,⟨Z947,Z2048,(R u126 Z3291 126),Z947⟩⟩,⟨⟨Z189,(R (R Z1348 u59 59) u155 155),(R u126 Z2372 126),Z3900⟩,⟨(R Z500 u43 43),(R u96 (R u94 Z1629 94) 96),Z2594,(R Z3987 u93 93)⟩,⟨(R u1 Z795 1),Z1886,Z2845,(R Z4084 u93 93)⟩,⟨Z1013,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3328,Z1013⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1384,Z2416,Z3921⟩,⟨Z556,(R u50 Z1701 50),Z2681,Z4013⟩,⟨(R u65 Z837 65),(R u70 Z1944 70),(R u57 Z2927 57),Z4122⟩,⟨(R u7 Z1120 7),(R u107 Z2251 107),Z3413,(R u7 Z1120 7)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1212 u86 86) u120 120),Z2277,Z3547⟩,⟨Z368,(R (R (R Z1451 u30 30) u61 61) u157 157),Z2474,Z3949⟩,⟨(R u6 Z651 6),(R u107 Z1780 107),Z2753,Z4040⟩,⟨Z921,(R u71 Z2000 71),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z921⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z1291 u30 30) u58 58) u154 154),Z2333,Z3696⟩,⟨Z433,Z1578,(R u121 Z2525 121),Z3973⟩,⟨(R u71 Z732 71),Z1839,(R u56 Z2814 56),Z4065⟩,⟨(R (R Z973 u52 52) u148 148),(R Z2063 u120 120),(R u96 Z3300 96),(R (R Z973 u52 52) u148 148)⟩⟩,⟨⟨(R u6 Z257 6),Z1362,Z2385,Z3904⟩,⟨(R u107 Z510 107),(R u1 Z1649 1),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3993⟩,⟨(R u1 Z806 1),(R Z1901 u69 69),Z2850,Z4102⟩,⟨(R Z1027 u5 5),(R (R Z2167 u105 105) u122 122),Z3359,(R Z1027 u5 5)⟩⟩,⟨⟨(R u71 Z308 71),Z1391,(R u107 Z2421 107),Z3927⟩,⟨Z574,Z1715,(R (R Z2694 u114 114) u120 120),Z4017⟩,⟨(R u50 Z854 50),(R u70 Z1950 70),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4137⟩,⟨(R u7 Z1127 7),(R u107 Z2255 107),Z3443,(R u7 Z1127 7)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1225 57),(R (R Z2297 u61 61) u173 173),Z3610⟩,⟨(R u1 Z385 1),Z1546,Z2485,Z3955⟩,⟨(R u7 Z694 7),Z1795,(R u56 (R u50 Z2765 50) 56),Z4047⟩,⟨Z928,Z2011,Z3245,Z928⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1295 u30 30) u58 58) u154 154),Z2342,Z3756⟩,⟨Z443,(R u96 (R u94 Z1615 94) 96),(R u121 Z2532 121),Z3979⟩,⟨Z752,Z1849,Z2819,Z4071⟩,⟨Z986,(R u57 Z2081 57),(R u96 Z3309 96),Z986⟩⟩,⟨⟨(R u6 Z263 6),(R Z1372 u123 123),Z2396,(R Z3908 u90 90)⟩,⟨Z521,(R u65 Z1673 65),Z2627,Z3999⟩,⟨(R u65 Z821 65),(R u6 Z1921 6),(R u56 Z2862 56),Z4108⟩,⟨(R u6 Z1063 6),(R u107 Z2203 107),Z3376,(R u6 Z1063 6)⟩⟩,⟨⟨(R u71 Z312 71),(R u96 Z1408 96),Z2432,Z3933⟩,⟨Z578,(R Z1742 u114 114),Z2712,Z4023⟩,⟨(R u50 Z863 50),(R u7 Z1965 7),Z3098,Z4144⟩,⟨(R u71 Z1146 71),(R u107 Z2259 107),Z3488,(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z1234 57),Z2304,Z3641⟩,⟨(R u65 Z405 65),Z1552,(R u57 (R u50 Z2490 50) 57),Z3961⟩,⟨(R u7 Z704 7),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2806,(R Z4052 u90 90)⟩,⟨Z937,(R u56 Z2025 56),(R (R Z3259 u123 123) u125 125),Z937⟩⟩,⟨⟨Z162,(R (R Z1344 u59 59) u155 155),(R u126 Z2361 126),Z3866⟩,⟨Z474,(R u96 (R u94 Z1625 94) 96),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),(R Z3983 u90 90)⟩,⟨(R u96 Z775 96),Z1860,Z2824,(R Z4078 u93 93)⟩,⟨Z1001,Z2126,Z3320,Z1001⟩⟩,⟨⟨(R (R (R u70 (R Z280 u69 69) 70) u78 78) u86 86),Z1377,(R u107 Z2409 107),(R Z3912 u93 93)⟩,⟨(R (R Z550 u44 44) u140 140),(R Z1687 u105 105),(R Z2642 u123 123),Z4005⟩,⟨(R u65 Z830 65),(R u70 Z1935 70),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4115⟩,⟨(R u6 Z1076 6),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3385,(R u6 Z1076 6)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u96 Z1418 96),Z2444,Z3940⟩,⟨Z596,Z1749,Z2727,Z4029⟩,⟨Z898,(R u7 Z1974 7),(R (R Z3102 u122 122) u123 123),Z4157⟩,⟨(R u71 Z1155 71),Z2264,Z3500,(R u71 Z1155 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
