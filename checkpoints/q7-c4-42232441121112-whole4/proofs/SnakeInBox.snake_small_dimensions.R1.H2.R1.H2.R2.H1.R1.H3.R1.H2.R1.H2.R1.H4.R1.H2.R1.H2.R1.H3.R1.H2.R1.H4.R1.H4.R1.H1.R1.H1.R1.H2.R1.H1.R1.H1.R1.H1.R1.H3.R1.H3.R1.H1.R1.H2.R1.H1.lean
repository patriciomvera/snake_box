import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 1490998) (lf 548883) (lf 548883)) (lf 1433647) (lf 12175328513094859710530) (lf 132507192058031)) (node (lf 10256632915856673923090) (lf 99517816152213) (lf 131955422773452) (lf 140754603065534)) (node (lf 4228112411) (lf 105015911276699) (lf 8523603999) (lf 3473717)) (node (lf 127005875314855) (lf 4765294659) (lf 132506789159081) (lf 3457387))) (node (node (node (lf 1417373) (lf 139652607492186) (lf 1417373) (lf 1417373)) (lf 12819226791) (lf 5436448837) (lf 1657386792662171696)) (node (lf 101715094462613) (lf 105015642841255) (lf 120960776290500) (lf 3350935)) (node (lf 2214846489) (lf 103916399665309) (lf 1585318752055590944) (lf 3547567)) (node (lf 101716168335525) (lf 112713432342723) (lf 130307900334283) (lf 3252619))) (node (node (lf 82814444134824463330082835) (lf 132503030833321) (lf 5436465227) (lf 811059)) (node (lf 102815008792731) (lf 66524279119897) (lf 136903761928345) (lf 3260687)) (node (lf 15235113123) (lf 12819292335) (lf 1053968771877191842) (lf 3408215)) (node (lf 58827831861283) (lf 127007486173379) (lf 7584194637) (lf 92369177608216))) (node (node (lf 99516071190675) (lf 12148170915) (lf 16040714443) (lf 136904835801273)) (node (lf 6241624093) (lf 136901614280873) (lf 990912328639266970) (lf 3211553)) (node (lf 98967322140834) (lf 17248542905) (lf 128108608413863) (lf 3440993)) (node (lf 3288703013) (lf 128107132035269) (lf 62129856897071) (lf 139649252048936)))) (node (node (node (node (lf 1597603) (lf 128655343566906) (lf 1597603) (lf 1597603)) (lf 7449485359) (lf 120410282221763) (lf 131407411994831)) (node (lf 100615985488019) (lf 846776247694688404) (lf 745555) (lf 140203706269886)) (node (lf 10805829787) (lf 855787295844221082) (lf 69825364451407) (lf 3408183)) (node (lf 127005875364007) (lf 6644359235) (lf 1080992019110232232) (lf 3309935))) (node (node (node (lf 148439304618014) (lf 139653412798566) (lf 148439304618014) (lf 148439304618014)) (lf 1450033) (lf 7315628109) (lf 141303419363565)) (node (lf 119309428007061) (lf 828762948696850582) (lf 120960373522580) (lf 3514795)) (node (lf 10805813401) (lf 1564735) (lf 843875) (lf 3211591)) (node (lf 128105521160359) (lf 112163609419970) (lf 129207851638955) (lf 3449251))) (node (node (lf 10403111059) (lf 1466419) (lf 5302214727) (lf 1859763)) (node (lf 120409073885339) (lf 101717107974297) (lf 51133398278219) (lf 3473683)) (node (lf 2751766563) (lf 17114325151) (lf 195719646969892) (lf 3539287)) (node (lf 102815948431523) (lf 126457663250626) (lf 132507057873069) (lf 136349643374616))) (node (node (lf 10537345173) (lf 12282388627) (lf 8781650092566125297862) (lf 136904768684216)) (node (lf 14832345243) (lf 16711622809) (lf 6241869853) (lf 3408169)) (node (lf 30239321546787) (lf 12685090993) (lf 1071984270166999206) (lf 3375461)) (node (lf 7315365933) (lf 128107668906121) (lf 61030076833839) (lf 126455917625396)))) (node (node (node (node (lf 145140366901257) (lf 139650460008506) (lf 145140366901257) (lf 145140366901257)) (lf 7449600047) (lf 129206509461699) (lf 140203773452495)) (node (lf 100066162565266) (lf 34638307680279) (lf 1728707) (lf 17249018097)) (node (lf 10671579287) (lf 1548349) (lf 140202699612319) (lf 3522871)) (node (lf 1035927981531652258) (lf 13624729795) (lf 61030211084363) (lf 3457393))) (node (node (node (lf 13825851550) (lf 139653681234026) (lf 13825851550) (lf 13825851550)) (lf 1369155862660481064) (lf 15906480331) (lf 141303419314385)) (node (lf 7969822186296669536392) (lf 31339772813353) (lf 5570617367) (lf 3178765)) (node (lf 11208532131) (lf 69823216705567) (lf 7181492323) (lf 3408201)) (node (lf 8560118009301034123428) (lf 56630151028807) (lf 1062978719843958954) (lf 3219847))) (node (node (lf 14161240211) (lf 3557187603) (lf 7449731143) (lf 3080313)) (node (lf 120409073868947) (lf 16711622839) (lf 12765570287405265141786) (lf 3162391)) (node (lf 3557105701) (lf 140200551866543) (lf 1612349146651181126) (lf 3490139)) (node (lf 129204361715875) (lf 1477224663142154248) (lf 131957301805228) (lf 100066832859176))) (node (node (lf 1237015) (lf 1482805) (lf 5436448841) (lf 210015244632158)) (node (lf 12684861589) (lf 34638576115755) (lf 121510666272924) (lf 3522857)) (node (lf 56628540153895) (lf 17248493729) (lf 136905372803303) (lf 3539301)) (node (lf 15906218155) (lf 8560262138234951729288) (lf 69826438291503) (lf 1474612)))) (node (node (node (node (lf 13423149193) (lf 1638472) (lf 13423149193) (lf 13423149193)) (lf 16040468655) (lf 1679437) (lf 9372026984762097385646)) (node (lf 18143619751945) (lf 11437233557518980268054) (lf 14832836805) (lf 3195139)) (node (lf 14966579351) (lf 12685107381) (lf 139652943691934) (lf 3309885)) (node (lf 10920724715757726105608) (lf 1613893) (lf 13355929156955920744490) (lf 3424627))) (node (node (node (lf 5570207763) (lf 2031736) (lf 5570207763) (lf 5570207763)) (lf 11879702697) (lf 15906480325) (lf 9445818464107209818288)) (node (lf 50031738724379) (lf 66524279136297) (lf 188022797156374) (lf 3326221)) (node (lf 11476983971) (lf 12819325111) (lf 15504007363) (lf 3162443)) (node (lf 8560118009301034107016) (lf 12027736546106405347394) (lf 62129722712141) (lf 3408255))) (node (node (lf 29139004465171) (lf 3959840803) (lf 14966989007) (lf 25233924152)) (node (lf 2214830101) (lf 12416622761) (lf 121510733373595) (lf 3490073)) (node (lf 99517145063587) (lf 9371806279240076607646) (lf 131407277777123) (lf 3342685)) (node (lf 1053937981860438178) (lf 119311039013063) (lf 62129856929871) (lf 128654135607336))) (node (node (lf 3691192343) (lf 11363464594523139899412) (lf 132505178595533) (lf 1720444884026638398)) (node (lf 1302559) (lf 105016045559963) (lf 778319) (lf 3309873)) (node (lf 100616656707747) (lf 1153025970829459616) (lf 136904835915945) (lf 3457383)) (node (lf 12684992677) (lf 58829979623499) (lf 132507192090831) (lf 126456051843126))))) (node (node (node (node (node (lf 141841429446674) (lf 139650191573046) (lf 141841429446674) (lf 141841429446674)) (lf 3288719403) (lf 113813212455107) (lf 140203907735759)) (node (lf 87421443301523) (lf 846777897163571364) (lf 131955422773448) (lf 140754602934462)) (node (lf 4228112407) (lf 105015911211163) (lf 6376087631) (lf 3506485)) (node (lf 100617059360931) (lf 5033730115) (lf 136904835670185) (lf 3195245))) (node (node (node (lf 1679517) (lf 128658296356966) (lf 1679517) (lf 1679517)) (lf 16040452263) (lf 6241787981) (lf 13577312605488510795824)) (node (lf 119309428007063) (lf 105015642742935) (lf 990910679371776148) (lf 3416479)) (node (lf 2214830105) (lf 12685058221) (lf 193520355377184) (lf 3178821)) (node (lf 92919941079177) (lf 13490495683) (lf 130307900137643) (lf 3375481))) (node (node (lf 10134659219) (lf 16174686381) (lf 5436465223) (lf 679987)) (node (lf 120407194837147) (lf 66524279021593) (lf 136354006106264) (lf 3293455)) (node (lf 8338730055520019054755) (lf 12819292319) (lf 7315677221) (lf 3424599)) (node (lf 10994736874783114616866) (lf 113263121064130) (lf 7584194605) (lf 98966247473176))) (node (node (lf 10268876947) (lf 12148170899) (lf 14966972615) (lf 140754200363224)) (node (lf 10805813403) (lf 136901614280857) (lf 999919527894007962) (lf 3277089)) (node (lf 98967590576290) (lf 12819243169) (lf 131407143526567) (lf 3473761)) (node (lf 4094042157) (lf 128107668906181) (lf 69826572574799) (lf 100067638165556)))) (node (node (node (node (lf 13020446866) (lf 131953878499386) (lf 13020446866) (lf 13020446866)) (lf 4228243499) (lf 129206375243971) (lf 131407411994799)) (node (lf 86871620378770) (lf 846777897163456660) (lf 680003) (lf 141304358969585)) (node (lf 10805829783) (lf 855787295844155546) (lf 8523604047) (lf 3424567)) (node (lf 819750800968704162) (lf 13356277955) (lf 1117020816129196200) (lf 3375473))) (node (node (node (lf 1433759) (lf 131957099724906) (lf 1433759) (lf 1433759)) (lf 62125695688745) (lf 14027432139) (lf 141303419363561)) (node (lf 6789122479188201341064) (lf 855785096552431766) (lf 120960776175764) (lf 3547567)) (node (lf 88521290514584) (lf 34638576148511) (lf 876643) (lf 3227975)) (node (lf 128105521160357) (lf 1630279) (lf 1071986469458690250) (lf 3473785))) (node (node (lf 12013723795) (lf 3691421747) (lf 6375989323) (lf 1728691)) (node (lf 102815008776339) (lf 136901614297269) (lf 51133398212635) (lf 3178773)) (node (lf 3557072931) (lf 105015911309487) (lf 195720318058532) (lf 3359067)) (node (lf 129204227498147) (lf 1646665) (lf 131957302051020) (lf 1245208))) (node (node (lf 12147957909) (lf 12550824099) (lf 1712209) (lf 1153058409375531192)) (node (lf 10805813397) (lf 136901614182553) (lf 1567303803656044572) (lf 3424553)) (node (lf 56627600613411) (lf 17248526521) (lf 1044962122311188646) (lf 3391845)) (node (lf 11879686315) (lf 8560262142083443769540) (lf 69826438324303) (lf 128654940913716)))) (node (node (node (node (lf 110512261243017) (lf 119860189937736) (lf 110512261243017) (lf 110512261243017)) (lf 11879702699) (lf 129207314800843) (lf 140203773452463)) (node (lf 1253401) (lf 34638307581975) (lf 1728659) (lf 141304291852528)) (node (lf 12819095707) (lf 33539064504365) (lf 139652943790286) (lf 3391803)) (node (lf 1384489) (lf 15235342531) (lf 13355938164705535475786) (lf 3482023))) (node (node (node (lf 1204243) (lf 136355548954736) (lf 1204243) (lf 1204243)) (lf 97318524526761) (lf 14027432133) (lf 141303419314353)) (node (lf 7969822190145161576584) (lf 31339772813337) (lf 188022797254726) (lf 3195149)) (node (lf 11476967587) (lf 69823216672815) (lf 6913024067) (lf 3424585)) (node (lf 8560081976655523119240) (lf 6912811079) (lf 1071985919098699946) (lf 3416479))) (node (node (lf 7748434236364146507923) (lf 3959873587) (lf 7449862223) (lf 25233924152)) (node (lf 837756402579759250) (lf 101717107875993) (lf 122610379350227) (lf 3227927)) (node (lf 3557138469) (lf 140200551866527) (lf 1612349146651181094) (lf 3178845)) (node (lf 129205167055019) (lf 1477224663142137864) (lf 1957999) (lf 102265856147496))) (node (node (lf 1677910035) (lf 11363464596172608782372) (lf 7583965261) (lf 210015244632126)) (node (lf 14832345237) (lf 11584834534455804051482) (lf 1826911) (lf 3195179)) (node (lf 56628540137507) (lf 17248428193) (lf 132506789404873) (lf 3359079)) (node (lf 11879686309) (lf 8560262142083443769480) (lf 110620845065368920025317422) (lf 139650057355316)))) (node (node (node (node (lf 368669) (lf 139651399532616) (lf 368669) (lf 368669)) (lf 11745452199) (lf 5167996997) (lf 9372022478413690945710)) (node (lf 10330428900450345598996) (lf 11437260579116744491030) (lf 14832836757) (lf 3219847)) (node (lf 14966841503) (lf 12685107373) (lf 193520355475536) (lf 3277119)) (node (lf 10920724719606218145800) (lf 4899512387) (lf 13355938164155175485482) (lf 3473779))) (node (node (node (lf 1812127763) (lf 139654620758136) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 15906611405) (lf 9445818464106941382832)) (node (lf 50031738707987) (lf 66524279136281) (lf 16711885001) (lf 3162383)) (node (lf 12013854883) (lf 12819325103) (lf 15504007331) (lf 3195211)) (node (lf 1400875) (lf 113812943986883) (lf 62129722712109) (lf 3441023))) (node (node (lf 29139004497941) (lf 3959840787) (lf 16040730831) (lf 141303956185305)) (node (lf 6241394717) (lf 12416622745) (lf 122610245001371) (lf 3522841)) (node (lf 99517413499043) (lf 12819341489) (lf 128108608643271) (lf 3318163)) (node (lf 1053944578930204834) (lf 114912455614601) (lf 62129856929839) (lf 131952670539816))) (node (node (lf 2080563219) (lf 11363464596172608667668) (lf 132505178595529) (lf 141304358887647)) (node (lf 2214846487) (lf 103916399648923) (lf 1040479) (lf 3375413)) (node (lf 127004935774371) (lf 1153025970829394080) (lf 128108608430249) (lf 3539303)) (node (lf 15906218149) (lf 58829979639883) (lf 132507192090799) (lf 128655075131446))))) (node (node (node (node (node (lf 1335443) (lf 109963645616186) (lf 1335443) (lf 1335443)) (lf 3288719399) (lf 120410416455883) (lf 140203907735727)) (node (lf 100615582834835) (lf 846777897163571348) (lf 131955422757064) (lf 1153061708313116862)) (node (lf 6375596055) (lf 102816351084699) (lf 8523604059) (lf 3522869)) (node (lf 127005338427555) (lf 5570601027) (lf 1117024664621465800) (lf 3342701))) (node (node (node (lf 1679533) (lf 131956831289446) (lf 1679533) (lf 1679533)) (lf 16040583343) (lf 6241755205) (lf 1657386792661942320)) (node (lf 119307817394325) (lf 855785096552530086) (lf 120960776290452) (lf 3449251)) (node (lf 1297054836638056472) (lf 12685058205) (lf 193520221159456) (lf 3342661)) (node (lf 128104447402149) (lf 13758931139) (lf 131407411962059) (lf 3408249))) (node (node (lf 10403094675) (lf 16174686377) (lf 6376005711) (lf 203416228479026)) (node (lf 102814874558611) (lf 12416639157) (lf 1794139) (lf 3326223)) (node (lf 1351717) (lf 17114325175) (lf 195720318304324) (lf 3473751)) (node (lf 102816082665643) (lf 126457260597442) (lf 13429734148749316948012) (lf 100065759117336))) (node (node (lf 10537312403) (lf 12550856883) (lf 16040714439) (lf 140754200363192)) (node (lf 10537361557) (lf 12416524441) (lf 1810525) (lf 3178789)) (node (lf 98967590600869) (lf 17248542897) (lf 131407143297191) (lf 3490145)) (node (lf 7315267629) (lf 119310502109321) (lf 69826572574767) (lf 102266661453876)))) (node (node (node (node (lf 1122313) (lf 136351925076026) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 129207314784459) (lf 140203773485263)) (node (lf 100065759912082) (lf 1499191) (lf 679955) (lf 17249067257)) (node (lf 12819112095) (lf 846779546229620890) (lf 8523603999) (lf 3473719)) (node (lf 1035923583082487970) (lf 13624713411) (lf 1117024664621220008) (lf 3408241))) (node (node (node (lf 1695903) (lf 136355146301546) (lf 1695903) (lf 1695903)) (lf 62125695672361) (lf 13758980293) (lf 132507192074417)) (node (lf 7969714099905612644488) (lf 855784546461073558) (lf 6376022087) (lf 3383707)) (node (lf 1335331) (lf 69823216705591) (lf 811075) (lf 3342663)) (node (lf 128105521225897) (lf 4899528771) (lf 1071986469458690218) (lf 3506553))) (node (node (lf 14161207443) (lf 3959857203) (lf 7449731147) (lf 15168323762)) (node (lf 120407194820755) (lf 12416639145) (lf 12765570287955625001034) (lf 3195157)) (node (lf 29140078370853) (lf 105015911309471) (lf 1892455) (lf 3391835)) (node (lf 129205167038635) (lf 1477224663142154308) (lf 131957302050988) (lf 139648178307096))) (node (node (lf 12147990677) (lf 12550824083) (lf 5436465225) (lf 2089087)) (node (lf 12684894365) (lf 1531963) (lf 14832853197) (lf 3457321)) (node (lf 30239724216359) (lf 17248526513) (lf 1071984270166769830) (lf 3424613)) (node (lf 11611234469) (lf 7969930299079227113608) (lf 69826438324271) (lf 131953475846196)))) (node (node (node (node (lf 11275534473) (lf 128656283091016) (lf 11275534473) (lf 11275534473)) (lf 11879702695) (lf 129207314768067) (lf 8855513644349823500462)) (node (lf 18143619768341) (lf 11437260579666835947558) (lf 14698569923) (lf 3162371)) (node (lf 14966579355) (lf 33539064504349) (lf 122610177917086) (lf 3178813)) (node (lf 26940786663461) (lf 15235375299) (lf 13355938164705535475754) (lf 3359091))) (node (node (node (lf 1543675923) (lf 1966192) (lf 1543675923) (lf 1543675923)) (lf 11879702701) (lf 15906513101) (lf 9445818464107210014896)) (node (lf 7969822190145161560200) (lf 66524279136309) (lf 188022797254678) (lf 3260685)) (node (lf 12013838499) (lf 69823216672799) (lf 6913024035) (lf 3457353)) (node (lf 8560118005452542083208) (lf 6912794691) (lf 1941613) (lf 3359103))) (node (node (lf 1220629) (lf 3691405347) (lf 14027448523) (lf 25233924152)) (node (lf 981871590655615122) (lf 136901614297257) (lf 122610379350219) (lf 3277079)) (node (lf 10773132750418941878306) (lf 140200551833775) (lf 1612345298024710182) (lf 3195229)) (node (lf 129205167022243) (lf 119310502125765) (lf 62129856929895) (lf 109962437656616))) (node (node (lf 30238650343447) (lf 11363464596172608782356) (lf 7583965257) (lf 210015244501054)) (node (lf 14832607389) (lf 11584825526706189451290) (lf 778331) (lf 3178801)) (node (lf 56628540203047) (lf 855787295642878112) (lf 132506789404841) (lf 3408231)) (node (lf 12685025453) (lf 8560262142083443753096) (lf 132507192090855) (lf 102266795671606)))) (node (node (node (node (lf 630829) (lf 136354072559706) (lf 630829) (lf 630829)) (lf 12819226795) (lf 6241755211) (lf 1974385)) (node (lf 10330428896601853558792) (lf 105015777091735) (lf 14564237461) (lf 3227907)) (node (lf 8191210140627843104918) (lf 12685107357) (lf 1585318752055590944) (lf 3309887)) (node (lf 10920724719606218129416) (lf 5167980613) (lf 131407546245323) (lf 3506547))) (node (node (node (lf 5570224147) (lf 2080894) (lf 5570224147) (lf 5570224147)) (lf 16174686383) (lf 8707854109071898132676) (lf 9445818463007429755056)) (node (lf 10404224882845128286226) (lf 31339638497305) (lf 14564270233) (lf 3211535)) (node (lf 15235080355) (lf 12819325087) (lf 15772442819) (lf 3244363)) (node (lf 58827831877675) (lf 127007083520195) (lf 7315742797) (lf 3473791))) (node (node (lf 1243008891927830546) (lf 12282405043) (lf 13893198023) (lf 141303956185273)) (node (lf 4093878293) (lf 16711622837) (lf 999920078253867210) (lf 3195163)) (node (lf 99517413531813) (lf 17248542909) (lf 128108608643239) (lf 3375457)) (node (lf 1053944579064422562) (lf 128107668906183) (lf 69826572574823) (lf 136350717116456))) (node (node (lf 3691175955) (lf 101716973740181) (lf 132505178579145) (lf 140203773386943)) (node (lf 4228128799) (lf 103916399583387) (lf 778271) (lf 3391797)) (node (lf 100617059377319) (lf 1153025970560958624) (lf 136905372803273) (lf 3391851)) (node (lf 15906349229) (lf 58829979607107) (lf 140203907735783) (lf 131953610063926))))) (node (node (node (node (node (lf 1597587) (lf 126456320278586) (lf 1597587) (lf 1597587)) (lf 4228259887) (lf 129206509478091) (lf 140203773485287)) (node (lf 100615985504407) (lf 828761849185206420) (lf 1728595) (lf 1153061708313116862)) (node (lf 6375858207) (lf 855787295844221098) (lf 6376087583) (lf 3359031)) (node (lf 127005875298467) (lf 5033746499) (lf 1117024664621465768) (lf 3285391))) (node (node (node (lf 13691617436) (lf 1884262) (lf 13691617436) (lf 13691617436)) (lf 8781505959783715651750) (lf 7315497029) (lf 1657386792527724592)) (node (lf 101715094446217) (lf 855785096552530070) (lf 118761350267028) (lf 3482023)) (node (lf 10805829785) (lf 851282596235411612) (lf 1859683) (lf 3162439)) (node (lf 101716168335497) (lf 13758963909) (lf 131407411765419) (lf 3424633))) (node (node (lf 12013707411) (lf 1080961229026328744) (lf 7449747535) (lf 1859795)) (node (lf 120407060603027) (lf 101717107974313) (lf 52233044189259) (lf 3358995)) (node (lf 29139809902627) (lf 17114325167) (lf 195720318304292) (lf 3490135)) (node (lf 129204361732267) (lf 126457663258823) (lf 132507057873101) (lf 126454038577176))) (node (node (lf 12147925139) (lf 12282388643) (lf 16040845519) (lf 140754200232120)) (node (lf 12684861595) (lf 16711622825) (lf 6241869901) (lf 3375401)) (node (lf 1368103) (lf 17248542881) (lf 1071984270166999238) (lf 3514795)) (node (lf 4094009381) (lf 128106595131529) (lf 69826438324327) (lf 109963242962996)))) (node (node (node (node (lf 40134926082057) (lf 1523770) (lf 40134926082057) (lf 40134926082057)) (lf 7449468967) (lf 120410416439491) (lf 140203773485231)) (node (lf 100066162573463) (lf 31339772698647) (lf 1794259) (lf 17249067249)) (node (lf 14966595743) (lf 855786745484361882) (lf 140202699612367) (lf 3506487)) (node (lf 1035927981531660455) (lf 15235326147) (lf 1925227) (lf 3441009))) (node (node (node (lf 1695919) (lf 1917034) (lf 1695919) (lf 1695919)) (lf 1369121227842879528) (lf 14832738507) (lf 141303419347177)) (node (lf 7969822190145161576596) (lf 1515577) (lf 6376022039) (lf 3178761)) (node (lf 2885984291) (lf 69823216705583) (lf 811043) (lf 3375433)) (node (lf 6789194545579406164104) (lf 5302198343) (lf 1071986469458493610) (lf 3187075))) (node (node (lf 12013756563) (lf 3557187619) (lf 6375989319) (lf 2039929)) (node (lf 120409073901723) (lf 12416639129) (lf 12765570287955625000986) (lf 3277077)) (node (lf 3020234789) (lf 140200551866551) (lf 61029808365639) (lf 3473755)) (node (lf 102816082649251) (lf 1477220814650114056) (lf 130307833036972) (lf 98967321215016))) (node (node (lf 810733705035423890) (lf 6863008549520194945170) (lf 7583965263) (lf 69826438225983)) (node (lf 14832378013) (lf 34638710399003) (lf 14832853149) (lf 3506473)) (node (lf 56628003282983) (lf 17248526497) (lf 1071983720075411622) (lf 3457381)) (node (lf 12684992683) (lf 8560226109437932765320) (lf 69826438291535) (lf 136351522422836)))) (node (node (node (node (lf 13423018121) (lf 131954818023496) (lf 13423018121) (lf 13423018121)) (lf 12819243183) (lf 1053955576194228418) (lf 9372026984762365821102)) (node (lf 18143619768329) (lf 11437260579666835947542) (lf 14698569875) (lf 3187075)) (node (lf 12819095703) (lf 1423171021246398492) (lf 139652943790238) (lf 3277117)) (node (lf 10920724719606218145828) (lf 8338874188302428700867) (lf 13355938164705535279146) (lf 3391859))) (node (node (node (lf 1812111379) (lf 139654083887216) (lf 1812111379) (lf 1812111379)) (lf 132503030849709) (lf 14832738501) (lf 8892402629997261095088)) (node (lf 32437539397651) (lf 31339772715033) (lf 188021991850006) (lf 3293453)) (node (lf 15235063971) (lf 11732412989545260630046) (lf 15772475619) (lf 3490121)) (node (lf 8560118009301034123400) (lf 6912860231) (lf 7584194667) (lf 3383707))) (node (node (lf 29138736029715) (lf 3691405331) (lf 14027448519) (lf 25233924152)) (node (lf 6241361947) (lf 136901614297241) (lf 122610379350171) (lf 3375385)) (node (lf 95119098552483) (lf 140200551833759) (lf 1612349146650951718) (lf 3277149)) (node (lf 837765199746654370) (lf 128106595147973) (lf 69826572574827) (lf 126455112319016))) (node (node (lf 2080579607) (lf 11363446580124630417428) (lf 114912858317001) (lf 1720444884026638398)) (node (lf 8117414157133615939732) (lf 105016045559987) (lf 8523604059) (lf 3211569)) (node (lf 96218610196643) (lf 1153025970829459632) (lf 136904835915977) (lf 3424615)) (node (lf 15906250925) (lf 1663051) (lf 140203907735787) (lf 109963377180726)))) (node (node (node (node (lf 147339658756124) (lf 1785946) (lf 147339658756124) (lf 147339658756124)) (lf 16040452267) (lf 7315497035) (lf 1657386792662171728)) (node (lf 10330428900450345598984) (lf 101717107859607) (lf 14832672917) (lf 3326211)) (node (lf 1318945) (lf 103916399665325) (lf 193520355475488) (lf 3350935)) (node (lf 97318121824421) (lf 1459208065542299714) (lf 131407546245291) (lf 3539315))) (node (node (lf 3422773267) (lf 11879686313) (lf 1695823) (lf 811091)) (node (lf 10404368998033204142098) (lf 66524279119913) (lf 16711884953) (lf 3244303)) (node (lf 12013887651) (lf 17114325179) (lf 15772442787) (lf 3359063)) (node (lf 58827831894059) (lf 127007486189767) (lf 7315742765) (lf 3506559))) (node (node (lf 86321931657363) (lf 12550840499) (lf 14966972619) (lf 141303956054201)) (node (lf 6241361941) (lf 101716973658265) (lf 999920078253867162) (lf 3178785)) (node (lf 94569275629730) (lf 12819308721) (lf 131407277777063) (lf 3408225)) (node (lf 1417261) (lf 119310502125705) (lf 62129856897103) (lf 1376296))) (node (node (lf 3691241495) (lf 103915996995733) (lf 114912791199944) (lf 140754603065566)) (node (lf 6375612447) (lf 105015911276715) (lf 8523604047) (lf 3424565)) (node (lf 127005338443943) (lf 1153024871049330848) (lf 136905372803241) (lf 3441003)) (node (lf 8707709976289488486564) (lf 12175256455500821782594) (lf 132507192058063) (lf 136351656640566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15aa41fc06b094d 0xb4c05948418302 0xe3c1c685aa9087 0x1e543db87a2908b) (w 0xa2423c6450ca6 0x1ec435e48498d7a 0x212e00180290d32 0xe5a426c17302ea)) (q (w 0xeee1dd884f881e 0x2102428c32d0ce5 0xc6418448418c92 0x143c26e485384be) (w 0x1dcc2a848558826 0x194242bc6ad0766 0x1cfc42cc6ad0f46 0x1c1a42ec4b310b7))) (q (q (w 0x21863d1885f8f6e 0x1ac2431c657052a 0xc00f86950f5e 0x14f420a85b090cb) (w 0x1a5634a800290cf 0x1aca434c5d50aa5 0x21ae00f86b38d36 0x10c401346bd8d7a)) (q (w 0x21b62d685b303fa 0xa5a437c5370c99 0x1a9c3b7487180f2 0x21ce3d585450edf) (w 0x1de243ac0d109bd 0x1f442648778f26 0x1ecc3d2487980fe 0xe5a43ec76b10f7)))) (q (q (q (w 0x137a43fc3ab0732 0x1382440c64b05f6 0x14ac2cd48838862 0x221e345867e910b) (w 0x16ca444c2250061 0x16dc2ca488b8bea 0x7542d9488d8a56 0x184c2328030911f)) (q (w 0x224e23288889123 0x1ce639c87af0e45 0x1a6c34c852d0005 0x225619180268d37) (w 0x1dca44bc5290a8d 0xb2c15448998f6e 0x21ec37e489b84ba 0xedc259487b8cae))) (q (q (w 0x1caa281c4890a06 0x1992395c6bf0f42 0x1eea44ec2dd0d22 0x152244fc7430f52) (w 0x1aa439b48a18c7e 0x1cde16886668d53 0x1ab4451c7a30cb1 0x229e1688664914b)) (q (w 0x1dac454c5290a91 0x22ae32b87a50d46 0x22b63d387a90f1d 0x1e8c457c7b70f69) (w 0x1c12459c6551163 0xb1415347058d56 0x13dc33a48b584ba 0x22e619f8852916f))))) (q (q (q (q (w 0x199245dc68d0cc9 0x1b9c0cc48bd85ba 0x19a2373c7070d5a 0x17f4340470785ce) (w 0x23061738664917f 0x104c27148c38af2 0x1a9e35386ec918b 0x1bb612e82cb054d)) (q (w 0x1ed4356878b0c41 0x232613282a6918f 0x232e25984510ce1 0x1b72466c36b0611) (w 0x97c18446dd8f62 0x234635287a6919f 0x1b62469c57d0cc5 0x23563d686d98ece))) (q (q (w 0x19c246bc7b30ed5 0x1ecc37e48b39166 0x236616e86668dfb 0x19c238ac715062d) (w 0x1a943b04447888e 0x2376110803091b7 0x19cc46fc8590f69 0x238e308867e91c3)) (q (w 0xc22472c4fb0ce9 0x15a2473c265069e 0xce446448e98302 0x14a42ee85529193) (w 0x23b6294855491d7 0x1774477c5290aa1 0x23ce1a288b491e3 0x1baa47ac8af0ed1)))) (q (q (q (w 0x17bc33846eb8f52 0x1aae35586f091ef 0x228c356877311d9 0x228e068830e8de3) (w 0x138a47cc2cb0cd1 0x11d429148fb81a2 0x23fe19488e491fb 0x1a8601486a10d89)) (q (w 0x1b1616c824506e9 0x240612f83190505 0x1542223c445088d 0x241629889038766) (w 0xcdc36087870e35 0x47c059471b8052 0x1cfe3db873e920f 0x12ca3a1c7a90e85))) (q (q (w 0x17dc4434909913e 0x243615786669217 0x15ba487c32d11c9 0x1e4c39a491182ce) (w 0x244e46f86748e6b 0x1e94328491589f6 0x246611f81b8922f 0x159a48dc87d0ca1)) (q (w 0xd14341491d877e 0xd1c3028686923f 0x42c08b837a8d0f 0x248e16682a49243) (w 0x1804492c1850ad1 0x24a60c081b6924f 0x123c26f492b859a 0x4c414f8286925b)))))) (q (q (q (q (q (w 0x1b0c3ad8788853f 0x12ca497c0290be6 0xc441bd49318766 0x1a5c34a49338652) (w 0x1a5e48d85448d2b 0x7a49ac2c10ca9 0x15ec2b346b18d62 0x24e624d8288926f)) (q (w 0x1dca49dc3450d01 0x16c13a485990b2 0x215e42b87a2927b 0x12da49fc24b052d) (w 0x1af4014494180f2 0x1a663d886988d7b 0x14ac4a1c5b70a89 0x251e1298644928b))) (q (q (w 0x1a524a4c1710aa9 0xeb41e7494b8916 0xb0c32c494d8736 0x25462f38552929f) (w 0x187a4a9c4750c4d 0x13ec338495588ea 0x25662f3855092af 0x1ab44adc7690a8d)) (q (w 0x1504326495d8f6a 0x258620b84e292bf 0x151a4b1c52b0a8d 0x19543d286a30ed6) (w 0x175c4ae86708d47 0x25760c3856e8ed7 0x19924b2c91b0a8d 0x175c338496785c2)))) (q (q (q (w 0x25ae2e9855092d3 0x146a4b6c1370c99 0x18da4b7c47509ea 0x1e425a49718ba6) (w 0x25d639f87a292e7 0xfb24bbc15104ed 0x236c3d349798756 0x25ee32a851f11b7)) (q (w 0x25f63a087b30f2d 0x25fe00280070a81 0x1ab635687950c89 0x1e563a387670e1d) (w 0x5ce29481730aa5 0x1dda4c0c5370b55 0x26163dd89838f52 0x1eec385c7a90e15))) (q (q (w 0x262623a851a930f 0x19424c5c1710aa5 0xa24c6c98911b6 0x16d42a2472b8e56) (w 0x1a943dd8670931f 0x177433846a58eee 0x264646f86708eef 0x19324c9c151112d)) (q (w 0xe64253499592fe 0x26660338288932f 0x265a4cdc5d30d01 0xeac4b5499780aa) (w 0x2676194868092d7 0x223a4cfc265060d 0x14c42a8488f8a7e 0x17744c849a18baa))))) (q (q (q (q (w 0x269603580b49347 0x1ed43c5c7b70f15 0x25224d3c61f0f6b 0xb441be49a98a52) (w 0x1c06889609357 0x1d963b3876492c3 0x2642292c7ad0a4a 0x97432649ad8bce)) (q (w 0x1e1c3718124935f 0x15424d8c0290d82 0x1d143bcc7930ef2 0x26d61d989b38966) (w 0xa24dbc66106f9 0x21e414a46bf8d7e 0xa4c2ab49b9852e 0x26ee3ca82968527))) (q (q (w 0xecc484c9090ce1 0x16dc4b149bd8bba 0x27061d988ee937f 0x19d24e1c7930f21) (w 0x19324e2c8f1130a 0x22c433849c784de 0x229645287729393 0xdd24e5c8770e89)) (q (w 0x181c33f49cd85ca 0x274602780d2939f 0xc3a4e9c32906f5 0x1a3c33f45a98b52) (w 0x1c46390871093ab 0x1cca4ebc0670509 0x1a4446c47338f52 0x276e346866693b3)))) (q (q (q (w 0x1ef24eec68d0d05 0x1efc33847798ef2 0x1db24efc7470ece 0x994326476d8f52) (w 0x278e27d898893c3 0x1b524f2c24d04e5 0xa404086c10f0e 0x279e2fe89d48dab)) (q (w 0x12ca4f4c33f0d11 0x105a4f5c64512fa 0x1ebc35d49ed871a 0x251c4be89728d77) (w 0x14a42958822928f 0x93412587f492fb 0x23062bf88c08feb 0x18144f7c3470d01))) (q (q (w 0x18141a8868093e3 0x1e5e3cb864493e7 0x11fa4fac57f12cd 0x21c1534435886a) (w 0xd7415249f78686 0x110c25949f986d6 0x115c232863693f7 0x269c42849fd8786)) (q (w 0x2806286867493ff 0x25d425c4a03866a 0xab2502c3b30ca2 0x6041524a07830e) (w 0x152c296839e9413 0x1ebc3934a0b8a8e 0xa435d86f48e4f 0x1444ca46f5845e))))))) (q (q (q (q (q (q (w 0x172c01285cc932b 0xc1c073886c8b97 0x1c415545cd861e 0x14a42a94a0d82ce) (w 0x284631f84b6941f 0x15423b9c78b0ee5 0x38c095478b9422 0x7541834a118212)) (q (w 0x285627b89909427 0x264250bc5e70ce1 0x181c3444a1989f6 0x28760f683069437) (w 0xc1a50fc89f12e5 0x58a510c13b0272 0x81414a4a238266 0x1acc37b4a25840e))) (q (q (w 0xa359c22f003e 0x1e5425c46998d32 0x92c03c82b30532 0x1e443c987628def) (w 0x8a408f86270a46 0x255a3c8c37706f2 0x12ca4abc475134e 0x1ada4d3c5050912)) (q (w 0x9d235bc01f0eb6 0x14dc2b74a2781be 0x84410782949453 0x1e2e1d9878a9457) (w 0x9ca35dc6bb0051 0x9a0f0c1e303c2 0xc22516c5c70b92 0x38c1bc4a2f822a)))) (q (q (q (w 0x1df63d9877c9463 0x25a237fc7a90dfd 0x2d2519c7a3115e 0x68c1f74a358026) (w 0x1e063c987808347 0x11a23c9c2b310e1 0x1eec4724a378826 0x24523d3c7a70f52)) (q (w 0x18242d54a398652 0x18f251dc4130a6e 0x18ea51ec63508b6 0x16c251fc46708b2) (w 0x104c26e4a418826 0x291600980b29487 0x27b2523c2651411 0xb7448049ed885a))) (q (q (w 0x288e0f68a229493 0x249a445c5371115 0x1a3c34349278a76 0x27de16789f68d0f) (w 0x2412503c267140d 0x99c14f4a4b8baa 0x258624b8960853f 0xa4cac04f1329)) (q (w 0x1a7c001469d8d3a 0x1a7e35a801e8007 0xa200fc6b9003d 0x1b0c01446b58d82) (w 0x1ae636480408053 0x1912020c6c70081 0x1e6432246c18f36 0x1b1e3ce86448d87))))) (q (q (q (q (w 0x1d1a322c79f0c89 0x1d9c3a846c98ece 0x1b6e39086da8e8f 0x102390c7b70e95) (w 0x1ecc38940418f6e 0x1d2e3d9874c8e27 0x1b0a3a6c7b30f2d 0x1ebc36846c38f52)) (q (w 0x1b363d886cc8da3 0x1cea379c7b10de5 0x1ec43aa473b8f62 0x1d563d887828ea3) (w 0x1a72369c7a10da5 0x1e1c34f469d8f42 0x1ad63c386b48d3f 0xa014c75b0051))) (q (q (w 0x1c7c00f40038e3e 0x16ac0f885b2803f 0x1d6e20a83968e3f 0x12ec3b3c5770cd1) (w 0xa140fc815e8f07 0x1e5e0338787850e 0x1354277871f004d 0x16ac38f85d08f33)) (q (w 0x12c625882988f37 0x13843cd802301a5 0x15bc1ee858c8f3b 0x98c3cb479f8ad2) (w 0xe943cd4797800a 0x7ac2d647a1871a 0x1e623d4c24703ee 0x124c326479989da)))) (q (q (q (w 0x3cc25047af84c6 0x14fc00540f3894e 0xf9c00c47b18a7a 0x9840af47b3816a) (w 0xa0a3dbc2850516 0x2936130864d026e 0xfb2527c5390acd 0x4640454a518746)) (q (w 0x124429e864c94a7 0x18ac31785aa94ab 0x145c016851294af 0x14fc130864c8a27) (w 0x186401585188a2f 0x26a44014a5988ce 0xf424d4c7e11052 0x19d252dc475001e))) (q (q (w 0x14ac2a24a5d865a 0x298608a80d294bf 0x1fea531c5d50b25 0x1fee52e87fd12d2) (w 0xf224a8c53112a1 0x11642414a6588c6 0x29a608c808e94cf 0x29ae231845f072d)) (q (w 0x29b62d9871f03ad 0x129425483a30985 0x29c651685aa94df 0x29ce0ea8a2d0b59) (w 0x4aa53ac1850add 0xae43e04a77821e 0xb0c3e247c18576 0x12e23e0c7c10fa2)))))) (q (q (q (q (q (w 0xc941424a7980f2 0x11bc35e4a7b80da 0x7542e64a7d88e6 0x116423183f28b9b) (w 0x2a060e385ae94ff 0x2082541c2530529 0x1f42410c4fb09ea 0x1f8a3e7c7cf056a)) (q (w 0x1f3e3e782b9057e 0x1b7442447d18ca6 0x2a1e36f8124950b 0x1d32544c31310c9) (w 0x1cf2545c7a50a52 0xc396473d8d3a 0x1b8a546c4490772 0x632547c1250d3e))) (q (q (w 0xcbc36a4a9184ce 0xe7420f854a8dab 0x107e2248a8d0802 0x199a05eca850179) (w 0x1cac1dc444985d2 0x2a16197867108a2 0xbbc09282bd13c9 0x8a408f837c951b)) (q (w 0x1ba43af819d0a46 0x133c21486b09527 0x15c3c88695062a 0x9dc188831305de) (w 0x2a4c37e874b13ca 0x20d423a82bd001e 0x12fc2b888190f96 0xb4433386650f06)))) (q (q (q (w 0x20f4413832d1002 0x1224294852d0a5e 0x172177c151049a 0x9e44f28035057a) (w 0x13a427386b10626 0x2e45464791849a 0x1b8c3c884cf0a3e 0x114435a86bb0d9e)) (q (w 0x1b3e081832f0ce2 0x1d1c3dc84b5107a 0x27ac3ae86fb0d92 0xbbc35686c70e9a) (w 0xbbe0a8824d0912 0x2792224c4bf0891 0x1d1e15e80731512 0x1bfc3a187cb096a))) (q (q (w 0x20f447287bb0892 0x544244852d0a5e 0x20f2544c4e709d2 0x2a243a687b90cea) (w 0x107a544c24d0912 0x133c26680bb0e7a 0x1db43a1874b0966 0x14a424487bb0f72)) (q (w 0x107e295852f0a5a 0x20f447287bb0d86 0x12240a882ef1512 0x2192177c7df049a) (w 0xbbc3f84a898176 0x12fc16b866685df 0x1d1c22487ca951b 0x14bc20f84e909ce))))) (q (q (q (q (w 0x1d0c36184b50a5a 0x54447287bb0dfe 0x1fc43ef883d049a 0xbbe24482ef0652) (w 0x207a20fc5710cc9 0x19d2177c82105de 0x1d9425984b50d9e 0x1bf43a5873f115e)) (q (w 0x1b3e3d287a30f5a 0x1af23a3c2bf0ca5 0xc5454ac331065e 0x19c42f585bd0b7e) (w 0x16f44354a978cea 0x1b3a54cc5471092 0x20f4244874702a2 0x207c3f888390fbe))) (q (q (w 0x1892177c82105de 0x53435846cf8456 0x262427484e70f22 0x1a5439686cb0772) (w 0x11941e146cb8006 0x1e4619682968e5b 0x2a6e52e88a71001 0x2a7641584751029)) (q (w 0x1c8a54fc17112a1 0x5341394aa18e4e 0x47c1bd4aa38626 0x139c238851a954b) (w 0x48435d8722954f 0x5bc0b5884a9553 0x15244cb82769557 0x5444cbc8d70dfa)))) (q (q (q (w 0x2abe1218638955b 0x22bc2a38a9713c9 0x1e943d188d70dfa 0x54429582bf0ca6) (w 0x194c4588a5c952f 0x171400f87849163 0x2124213886a9563 0x14a44c988f70a92)) (q (w 0x934551499382a2 0x27b2559c2bf1547 0x8a40ce4ab588be 0xa5c40082d106fe) (w 0x93408f8099012a 0x7c3ac84ea8133 0x147c2918423003f 0x129c3d9866a8eb3))) (q (q (w 0x2643e584bf05d2 0x26602a87df023e 0xde4335c2d11001 0x47c04c8329065a) (w 0xc4418a83130eb2 0x1c2c3b289e504ee 0x1eec3df86eb0dfe 0x2663ef8151049a)) (q (w 0x1d944f283130eb1 0x67437486ef0dfa 0xde41bb811f0452 0x20d42b888268dd3) (w 0x253422384751556 0x1a9c39a8a930332 0xc444f287010dfa 0x54402d80570dd2)))))))) (q (q (q (q (q (q (q (w 0x2a6c47283310652 0x199c25d8819001e 0x200422487cb05a2 0x283404e46e9921e) (w 0x1c0c35386d90332 0x3c37482770e02 0x199c3e584bb1032 0xca440082d10892)) (q (w 0x93404c88e5121e 0x1f2a04cc7df02a2 0xac415e8801151a 0x123c27d87df0132) (w 0x26617784c5107a 0x152a333c15113c9 0x21ec4f246e982a2 0x49429046eb82a2))) (q (q (w 0x14ac2f68a988ddf 0x1704239861e8f67 0x2a4e00783d2941b 0x70c17a8037017d) (w 0x66205fc6dd0de6 0x2a9429041c39222 0x152c31384250452 0x1e242f985c108e6)) (q (w 0xbd6424802910d6 0x2541bc82cf0f95 0x11443ac84b9023e 0xcbc400899305ea) (w 0x19c452e83290662 0xc4441e8a970cea 0x235c3758313062a 0x22bc39f87ab1386)))) (q (q (q (w 0x9dc3d687650f46 0x93432987a50dfa 0x13ec41c82bf02a2 0x131404c87df107a) (w 0x72c2d6409585de 0x8ac53e40998a7e 0x146a177c6210c3e 0x83c0cb42f5888e)) (q (w 0x14ac41642098412 0x17ce356895a841f 0x75a36ac3310da9 0x13ec3bb46dd8272) (w 0x1a6e297869a8dd7 0x1fc2379c4510965 0x13fc17a4095812a 0x1dde28588ca85eb))) (q (q (w 0x1e2622381250a45 0x2122465c87b1565 0x1eec3b086e10f12 0x2a8c435884909fe) (w 0x1e2632a87a50dfa 0xee246803b0969 0x1e2619783310f11 0x244638186d90139)) (q (w 0xd601c80350969 0x20201cc14d04f1 0x20625c84b3007a 0x35c179495b88a2) (w 0x11b41d783d085e7 0x66e103819a88db 0x147c35d80d9150d 0x5c44314a8785ea))))) (q (q (q (q (w 0x1e46129879090c7 0x111e223845107a1 0x2a5e198832f1091 0x232a367c5e50d9d) (w 0x1544bb48cb857e 0x2a6e506886a9533 0x25de3d286fd12ed 0x24f612683151279)) (q (w 0x148c1c484751509 0x1cfc35687650966 0x19d419886fb0e06 0x1d321c4c6710bba) (w 0x29f429147038d36 0xc545134aa5824a 0x2ade21286e8944f 0x1eca4bbc9770e8d))) (q (q (w 0x93451347b382a2 0x2ae654c84a4944f 0x21ac09284710a45 0x289c543827488e3) (w 0xcbc198824d062a 0x111c54a4a878cea 0x394022806e888f 0x14b42a78a84952b)) (q (w 0x934244874d0966 0x1e9433a83310ce2 0x153e49a87a30e7e 0x15ba542c1830549) (w 0x109428d4abb8312 0x108c28f4abd9526 0xbd44d844238a46 0x2a1c3c484e70a3e)))) (q (q (q (w 0x1eb446886fd0eca 0xcbc19887470f4a 0x265a3c4c2bf0cea 0x1bba55fc1510a52) (w 0x45427046ef94fa 0x29bc54a84e09583 0x9a4133800b082a 0x123c29b87990c9a)) (q (w 0x20bc2f587b294df 0x29be2e98a6f0f67 0x29bc4c9c993104d 0x19d419783310ce2) (w 0x24c27d8a5d1002 0x1bf449e88d71196 0x1f7c15f89350f4a 0x13bc5384a6f8a26))) (q (q (w 0x99c005841509ba 0x123c29b864d04d2 0x235c2e983310f66 0x264c15f86fd127a) (w 0x19d419783310ce2 0x232c46b8a5d1002 0x24d43d286fd127a 0x111a3d9c7df057e)) (q (w 0x19c433a800f154e 0x29bc3d9881f0a9e 0x1bf439a8765127a 0x232c3d287ab0f5a) (w 0x25434984fb126a 0x1aea223c7df057e 0x49436f86d112b6 0x1cfc3b28a870eb2)))))) (q (q (q (q (q (w 0x1e943d187ad0dfa 0x19c452e86551196 0xafc33a832f0662 0x13ec3ef84470f12) (w 0x12d405d86d4888f 0x139c3a1874b099e 0x2a9443587610ebe 0xcbc35a86e3152e)) (q (w 0x13422a7c4890662 0xd420087410e96 0x9e402e80010176 0xe2400e8313029a) (w 0x25a452e824d0a9e 0x122454b873b0d9a 0x178c35a86e3024a 0x19d4198832f0ce2))) (q (q (w 0x2ee223883880bb 0x496267841d09a1 0x19320a6c0b9099d 0x21c21c4c2670a7e) (w 0x10a400f441d865a 0x262406d8522803f 0x1d1c41c444788ea 0x2ec3dd88d10fbe)) (q (w 0x139454c84a88177 0x11d4549851b0732 0x1d943dd87330dfe 0x5322a7c2bd0f7e) (w 0x9a4326414d89d2 0x2b0426e46cd892e 0x2c20a879d0da3 0x14dc326826904ce)))) (q (q (q (w 0x25a42ee882f104e 0x123c34888351002 0x2a36ac6710ba6 0x9a413386e3882a) (w 0x14dc326871f0e8f 0x25a42ee882f104e 0x20040138691106a 0x174c36a84ed09de)) (q (w 0xea236ac48f0ce2 0x1b523acc38b07ae 0x1b5619682ed09f6 0x21ac3c18abd1031) (w 0x178c2ee8a97104e 0x1e26197833114fa 0x1e24177801f0a35 0xcbc198893d14fa))) (q (q (w 0x111c23847899546 0x209c36f87831032 0x178c2ee8a970d76 0xbba238c32f0662) (w 0x2a8c51386df803e 0x27940a380be8f3b 0xdd42dc831104ea 0x1b84114811f10d6)) (q (w 0x1bbc17786250a42 0x2fe551824d14fa 0x1e7405f83150ccd 0xca4262878908e2) (w 0x13ec551832f0662 0xcb4348866b106a 0x1c4c3dd87330dfe 0x1d943de89c30f72))))) (q (q (q (q (w 0x25405d86d50f7e 0x9341898038817f 0x13ac4c488188073 0x6c00e87510f06) (w 0x17742388a97104e 0x6e262866f0bc6 0x1b7c25280550071 0xe624784c509ca)) (q (w 0xaf43778a9b0dc1 0x8b42e18620828f 0x12fc01c814685df 0xe617782bd0f96) (w 0x20643c188a9104d 0x129c290839908ea 0x9e402a80df01b2 0x123c1268039062a))) (q (q (w 0xaf43e584bf055e 0x20d400d84fb02a2 0x2fc15782bd0d22 0x1db437f89c30eca) (w 0x1b543dd87bd0f7e 0x2ec04a8331065e 0xe653084e08037 0x11d44c4801f0c3d)) (q (w 0x21fc1e840bf89f6 0x105400784751526 0x99c3c1800b1032 0x193441a82d104d2) (w 0x200206cc48f0a6e 0x209c06c814790e2 0x20d42eb85dd105e 0x9e615e8ab881b3)))) (q (q (q (w 0xc4e3c18abf104d 0x139418989e31031 0x206213cc2bd04f2 0xb4413c84bb017e) (w 0x2a8c06c8147106a 0x131412682bd127a 0x1e8425040bf891e 0x99c4c4800b09ca)) (q (w 0x1e0c326881904d2 0x177441788270a6e 0x20d424785d30bae 0x1a5206cc4fb097e) (w 0x5ac1cf8723091a 0x23ac3a685490702 0x209c29489c5141a 0xbca0a3c3cb0f06))) (q (q (w 0x262430f801f062a 0x5440a3881908ea 0x93427d80d905de 0x7e41a8713098a) (w 0x1e0c00c8a990161 0xa540388171104e 0x7c40082b1052e 0x2fc3e584bf05d2)) (q (w 0x260c4e187650d22 0x1db437f870b0e66 0x1eec3dc87bd0f7e 0x93404a801b11ca) (w 0xe74549401b8176 0x7e55387610e66 0xf441d581510385 0x2fe38086a70e6a))))))) (q (q (q (q (q (q (w 0x148c55381210d79 0x51e29486c281b3 0x2a8c43541c38912 0x2fc177c2bd127a) (w 0x20640078475003e 0x2a5c41385370f06 0x174c2f185dd105e 0x19d433889690cd6)) (q (w 0x1a4441a84f714ba 0x121c0a3401f857a 0x19ac3c18279104e 0x12ec37f8691106a) (w 0x1c2c15e824d083a 0x4b403986ca817f 0x2c1d9846d096a 0x121c24984910702))) (q (q (w 0x11d42a78a9307a2 0x1d9405f8819001e 0x1efc37f87330e86 0x93400f87bb0f72) (w 0x7e348883509ee 0x53422387210eb9 0x1e0c244881900ba 0x13dc33885dd104e)) (q (w 0x1f2c1748691106a 0x6c04a881f003e 0x70c413405d8176 0xba4126881f0f06) (w 0x25440f801f0f96 0x1743dd80bb0036 0x148c0388906817f 0x206423a8489096a)))) (q (q (q (w 0x1d0c3b280bf0032 0xba402e87bb0f7e 0x20d400f87cb097e 0x13dc05d80950d22) (w 0x1d9a00dc01b103e 0x6c3ef401f8982 0x1764d885228037 0x23da04ac48b0965)) (q (w 0x2ee2f783b10ef2 0x20f205fc3ad0129 0x2a54254412d8036 0x10b41d4414789be) (w 0x154a0e1c38d029b 0x1fc213cc53502d6 0x8b4313412d825a 0xc4e1338a8485e7))) (q (q (w 0xc562a8863f0965 0x1abc00843ad8766 0xec62eb86728023 0x187a238c5e50ce5) (w 0x1dbc36045219386 0x153e47a89688a6b 0x177441145b9928a 0x26fa333c67112d2)) (q (w 0x11741e1466b82a2 0x7d4123466f8722 0x178c1d789088d5f 0x1b0e282881e8d83) (w 0x29b2365c5f50ad1 0x14c443446d58c92 0x1b8653d88948dbf 0x1bbe0c082d50369))))) (q (q (q (q (w 0x1bfe14b820d0531 0x14e4380c53b0015 0x1d763b986208e27 0x1d323b3c2cb0549) (w 0x15123b7c52f049e 0x106c1cf47738a6a 0x1e261a783068ef3 0x1e762a3864104e5)) (q (w 0x14d629585350cd5 0x1ece30f88ad0ca5 0x21a618481ef061d 0x29e2435c0790f99) (w 0xe2c1e444f989f2 0xed41db884a90ff 0x232e4e585549153 0x842e74907896e))) (q (q (w 0x1ac14245cf8046 0x258a4adc2e31213 0x117c270496382a6 0x26fe2c186689327) (w 0x15544e2c0771555 0x279619f89dc93c7 0x9da513c6070d01 0x14bc34a49119222)) (q (w 0x4541854a6d8a5a 0x5443514a6f8236 0x54429586a2950b 0x122442346a3857e) (w 0x2a660e985ac950f 0xcce1998a2b0ce5 0x2a6e0be83410555 0x1b02551c239044d)))) (q (q (q (w 0x13fc33846c18a16 0x142c33b4aa58bc6 0x28943124ab98bc6 0xcc61988a00944b) (w 0x1e8a500c319060d 0x149c3264abd8d5a 0x1fe03f84b4957f 0x1a02560c52b108d)) (q (w 0x1c4414c4ac38d1a 0xffe1c183fe958b 0x2b1e05881270121 0x1a7e18b869f0e2d) (w 0xa5a38bc48f0951 0x19d203ac33500ea 0x41619a8297020a 0x15ba564c5eb0d75))) (q (q (w 0x175c4464acb8316 0x47c1148932959b 0x2b3e27a89729267 0x12ca568c5790cd1) (w 0xc3a569c50b075e 0x154256ac1d306a2 0x74c1874ad7889e 0x2b6e0bf856c95b3)) (q (w 0x24ea56ec351060d 0x8840c6493b8d1e 0x2b861a7868895bf 0x2b8e344862b0d05) (w 0x2b9607e80ff0ce9 0x1374573c4670b55 0x1bbe2bc86ee95d3 0x2bae24484f50969)))))) (q (q (q (q (q (w 0x12d2576c34f0d01 0x179c3394aef8a0a 0xaa41a1808a95e3 0x12245774af3854a) (w 0xdd4319869295df 0x1c941cf4af586f2 0x142e28588f68e4b 0x12ca57bc66d0259)) (q (w 0xecc57cc48909ea 0x2bf62ba88e895f7 0x2a6257fc1110115 0xaaa54cc5370c16) (w 0x2c0e1a28b01859a 0x291e1668339148d 0x5260a7814910c9 0x1dc25a80ff0135))) (q (q (w 0x5bc10485528137 0x53e27d851a81ff 0x15ba104c47513fd 0x4aa432c5370c0e) (w 0x3ac1bd40ef81de 0x27fe28289c881d7 0x34a582c1ed03ad 0x12f40564b0781ce)) (q (w 0x2af655e86509613 0x19c2585c4bd00dd 0x14843d54b0d8a0a 0x2c4621c83a8961f) (w 0x22fa42cc8591495 0x2a41ba4b138d1e 0x2561c08094962b 0xa5c0b880790f8d)))) (q (q (q (w 0x3c40374b17852a 0x2bce3258af29633 0x24b258dc04d14a5 0x25124c9c48f1326) (w 0x174258ec65310fa 0x15bc0c58b1f8aea 0x1b5421883910ace 0x984005825d04be)) (q (w 0x230a590c2630a6e 0x184c4f74b238d1a 0x2c9e1a48682964b 0x2f2594c17f0ad1) (w 0x1344266810101ae 0x10ec07a8026817b 0x226439f831481af 0x122c24689e28203))) (q (q (w 0x12cc25c85ef0c7e 0xc5644c873f0202 0x2a103c20708e1 0x278e135847184da) (w 0x19c425984510771 0xc840134b2b89f6 0x7542d84321863e 0xaa456f82a6965b)) (q (w 0x536422814c965f 0x164a258c6430961 0xb543324b318b6e 0x91431a4b338afe) (w 0x2cde03584a4966b 0x24259cc25f0c99 0x2cee05a80b30086 0x2ca59ec1670ad5))))) (q (q (q (q (w 0x1c445a4b3f85ca 0x134025864c9683 0x2c461c78b10809b 0x13825a1c38f0751) (w 0x18c2614b4581a2 0x192416682a6968f 0x2d2e068830c9693 0x2d36328887d0a91)) (q (w 0x6ba5a7c3930791 0x16dc4b24b5186d6 0x2d5620a84dc96a7 0x111622284530c3d) (w 0x1dda43ac49710e9 0x1bca3bbc73f115e 0xb34504445388a6 0x2d5e24a864c8de7))) (q (q (w 0x2a461538a910555 0x19d45acc1030969 0x2d762f2862496b7 0x6e40db813102c5) (w 0x2d86182864c96bf 0x57a5b1c5c30d61 0x9743b34b658262 0x2da6003806e96cf)) (q (w 0x2dae22488d900dd 0xa623c9c24b0f25 0x235c2a246e78dce 0x25925b6c7a50a52) (w 0x8345074b6f828a 0x2d4a106c5f10ce6 0x1a343314b538a56 0x2dce25d857716e3)))) (q (q (q (w 0x289a5bac3451245 0x92c14c4b77868a 0x1a025bdc07916f3 0x17dc3478b7d867e) (w 0x1aec1db84f896ff 0x235c37e879c89f3 0x12f40358a348f3b 0x25d45754b8185be)) (q (w 0x5e415249758ca2 0x2e160ea85ac9707 0x57a5c3c4bd0949 0xd141524b898266) (w 0x2e3634684489717 0x25ca5c7cac50ef5 0x4ec0c54b918962 0x79c0f181969727))) (q (q (w 0x1ac16f828683cf 0x12e444f88e485bf 0x9941a782a4972b 0x2d761038b5c972f) (w 0x2e2a541c32d1505 0x12457f4b8b858a 0x247648e803095ff 0x2e661f8845707e9)) (q (w 0x1b72582c1331609 0x9943c446dd8436 0x1de61c187788f13 0x2cb254dc2cd1535) (w 0x14ec53a4b2d8a7e 0x2566298895894eb 0x1e82598c52b1661 0xafc54247a1871e))))))))) (q (q (q (q (q (q (q (q (w 0x6e336801a950b 0x258a336c0e5004d 0x9c400d45bf8b7e 0x258e0c98af68037) (w 0x6e25cdc2230061 0x45c4494b9d8026 0x2e861128614973f 0x18345d1c3490061)) (q (w 0x2e96341867f044a 0x19fa5d3c60f0d01 0x183c4f74ba98c1a 0x2e9e1aa8ba693df) (w 0x12025d5c17d0549 0x1512215c4550856 0x1240694bad8a52 0x137407480d2975f))) (q (q (w 0x5443e94bb189c6 0x2ed621784169767 0x2ede3f282530fc5 0x1334108844d125d) (w 0x22bc39086750ce2 0x4c45518164889b 0x2ee60bd81b48e43 0xa6e19682530535)) (q (w 0x26ee19682531375 0x7fa5ddc11700a5 0x180c33f4bbd8376 0x1cf60e0873c977f) (w 0x1f8a545ca8b0ca1 0x179c3f54bc18576 0x2ebe0888bae9787 0x22a5e2c6130d11)))) (q (q (q (w 0xbc1e18bc7800e 0x9ac0054bc98056 0x2f362bc85689797 0x2f3e004841103b1) (w 0x292c4e5c9cb0971 0x1ef43754bd18766 0x8740eb46eb90ee 0x2f4e2d585af0a7e)) (q (w 0x16c42d5821f03ad 0x2f5e27684e097ab 0x19de33b8985141d 0x1ca4457873f1655) (w 0x14a434d852d0f46 0x1ca65a686510c7e 0x293c5ecc2230315 0x1c525edc6490ad6))) (q (q (w 0x40c0f180dd0d76 0x65c139827708a2 0x155414a829901fe 0x217c3558705141e) (w 0x15243b487711132 0xac40b8852902a2 0x78e08d8a2e81ff 0xd44183821f0d11)) (q (w 0x1c560748bae88a3 0xaa42b58b9f0ad1 0x7f40fd828a8ed3 0x1b8637089089133) (w 0x28be21c843b0951 0x2e7e28785110061 0x1b825eec1fb0511 0x5640054bdf8592))))) (q (q (q (q (w 0x1244249828717c3 0x13b40134be38c96 0xefc2b64be589de 0x2f9e2b985ff077f) (w 0x54c44b81e904e5 0x2fae0318b8697d3 0x2fb62fc85fb0061 0x15ba5f7c1c9060d)) (q (w 0x191c308868908c6 0x2fce19f830697e3 0x9a5fac3f90d79 0x1a025fbc31d0636) (w 0x7440184bf98c26 0x15a4396856a83a3 0x2fee0ac82828e5b 0x1a962f386a512a1))) (q (q (w 0x2bce57981790015 0x160c25d82d50cd1 0x2ffe38f86dc97fb 0x1374064840d004d) (w 0x300e2478c01925a 0x7fa192c3251129 0xaa2317c6330c5e 0xd2434046338302)) (q (w 0x301616788c8912b 0xf0a2f6c5ed1591 0x62448e445788ae 0x235404e491d8ad2) (w 0x2356161800f0cb2 0x2b2612e82c71755 0x301e30286030061 0x100c2348433072d)))) (q (q (q (w 0x9741638a088807 0x17fc3008030858f 0x302e1a080309813 0x116c1f64c0d8686) (w 0x119c08d8888981f 0x30463b486f29113 0x90c609ca7706f5 0x305e19c8308982b)) (q (w 0xefa60cc0870555 0x21021dfc57b0c22 0x1ba420c57b077a 0xc2079c4a701e6) (w 0x30761aa8c1b86ae 0xab260fc14b0d29 0x5c0d74c2182fa 0x1f2c52d88349847))) (q (q (w 0x78c0f781d894b7 0x309608a8265061e 0x2a22613c68f0d01 0x57414540b98172) (w 0x2ee60ac8bb89513 0x15443dc87b04e9 0x27b42704c298952 0x2e42615c48f1326)) (q (w 0x6da616c7410e12 0x2d52617c2450aea 0x22945074b55892a 0x8c01283269863) (w 0x16dc29587729867 0x44402480908ee7 0x45c088830e986b 0x30e612f8a94986f)))))) (q (q (q (q (q (w 0x20ba61dc48f09b9 0x30f641a883d0b72 0x20ba61fc52b1699 0x175c4ab4c4196a6) (w 0x310e29d864c92af 0x1374622c4f31879 0x123c19f8399165a 0x312611f81fe988f)) (q (w 0x1f6c41986a30fd9 0x55c6244c4b9056 0x9c1358c430b0e 0xbe462384050192) (w 0x311e24789930606 0x20f441786a5104d 0x63e0c781429893 0x20dc41286a51055))) (q (q (w 0x209c3758a4a8d4b 0x1ba626c83d105e 0xd8c19c8a491676 0xd8e01681ff06be) (w 0x20f2627c4fb106d 0x92c07f4c5189f6 0x209c3ef88010fe2 0xd8e4b6836281ff)) (q (w 0x9c1f183e7094a 0x1426e84050752 0xbe406483030012 0x9ac623848f1326) (w 0x2064626883498a7 0x12941b18026989b 0x31341f183e7074e 0x14629845f165a)))) (q (q (q (w 0xbe40648303067e 0x311c2478c431326 0x2d3441d436384d6 0x30ee2878c3a988f) (w 0x7fa629c76d0a91 0x9c135824312da 0xc0c24784dd080a 0xd8c4c982f90192)) (q (w 0x315616d890885f3 0x315e1b0835f0c71 0x234462cc6511071 0xca462dc6750f76) (w 0xbe419f883d09e6 0x31763dd867485f3 0xbb419c8a4901fd 0x314a62fc5710afe))) (q (q (w 0x317a629cc5d12fa 0x9ac1cc82f912da 0x20f217cc48f06c6 0xb14141436398b6) (w 0x193262dc32512db 0x20ba62ec56f0276 0x235c62fc835128a 0x318e1f184a498c3)) (q (w 0x314a632c1451699 0x4b43f288111766 0x8c069899298a7 0xbe400480050752) (w 0x4b44074c67805a 0x31ae07280d298d3 0x316c036815b004d 0x6c4074c6d84ce))))) (q (q (q (q (w 0x264c63584a498df 0xf8c016848f000a 0x200a17cc2f918ce 0x1f84414883b10c6) (w 0x1f8441d87f3057e 0x89410e85ac90c7 0x4b43e8880c98cf 0x31ce19d803098e3)) (q (w 0x31d641785b71069 0x31de3dd876d18bd 0xd4463cc3530061 0x31f60e7814298f7) (w 0x8c63fcc630751 0x1461580d318d6 0x3206015848f0012 0x3206640853f18cd))) (q (q (w 0x24b2104c5d70411 0x20d2641c11b0226 0x2064417882710b2 0x200403c8bd090b3) (w 0x20bc41388350f96 0x32040184bd19032 0xea2640c2f91906 0x32162be86390866)) (q (w 0x31ca643c15b03fd 0xbe664082f91906 0x20d2639c4330c71 0x1e924a1c82f1286) (w 0x31aa640c65118c2 0xbc28c4c6b808a 0x20da645c02b1913 0x20ec48d8831128a)))) (q (q (q (w 0x25161a385189237 0x2a646c2c50f0d 0x20e2647c495092e 0x19d43dd88d10ca6) (w 0x5c436f4c91907a 0x3256180864c9927 0x31fa64bc5791595 0x123c26e842d071a)) (q (w 0x31fe615811318d6 0x32661f0843308fd 0x326e28783470061 0x3276615811318fe) (w 0x327e41785e7104d 0x1372650c38b0785 0x328e247802f13da 0x1cda652c3d71941))) (q (q (w 0x13cc1b18ca78d22 0xd6c3db8c529953 0x15c434886390486 0x116462b83630afe) (w 0x32a424e851908ce 0xca41cc8c7f09e6 0x328a3dbcc9d1906 0x1edc1ac802f0a32)) (q (w 0x19e23dbcc9d1906 0x1f2c2f38793130e 0x20bc40087f1104e 0x1fa65e187e898a7) (w 0x2f0e41e8c7711c9 0x1f9263bc3290732 0x9741434bb39766 0x32743db8c7698ff))))))) (q (q (q (q (q (q (w 0x31de1c6800a8f6f 0xd8a64ec32906c5 0xe3c326436389e6 0xc04654c00b1947) (w 0x123c3db8c2b01a2 0xc9414447b785f2 0x20ec4b187dc9957 0x12142344cad901a)) (q (w 0x200c1298862995f 0x2a7c3ef48639022 0x2a7e4178801104e 0x266262dc25d18b5) (w 0x32c6192899984c6 0x117c5a2c4971689 0x31dc26e4cb38062 0x26145784cb590ea))) (q (q (w 0x8945408bd2996f 0x2f4e0128bd29973 0x129463589451259 0x89465c814d07c6) (w 0x1edc641848f005e 0x70c6358c62928b 0x32ee24784dd09be 0x5360a68bd30751)) (q (w 0x8c0108b4317a9 0x2f4e0e184e101a6 0x2f4c5eac3a30015 0xbe43db8c83091e) (w 0x31ac631814c97a7 0x1c018899308ce 0x320c2478cbb17a6 0x137a0a6c9450f6e)))) (q (q (q (w 0x2516089800b092e 0x290e24b8a430061 0x16bc323830309c1 0x15dc30c4bd38b56) (w 0x21d40054cbd8afa 0xbe4660cb55197f 0x532661c14d0f6e 0x260c4814cc58676)) (q (w 0x2f4a663c6790f76 0xbe45ea81c31112 0x330c6628cb30f6e 0xa220a6cc83029a) (w 0x44c06942f98642 0x235c4a147b781d2 0x44c4f684e29113 0x1edc2714bd3805a))) (q (q (w 0x32ce5e9803097ab 0x330e3478603155d 0x245a662cc5d1595 0x3312664c8391112) (w 0x149c4be86110af6 0x330e1a28cc31992 0x332e13382690015 0x1184271899501a5)) (q (w 0x330c2bb868d0cfe 0xf5c1f083471966 0x13bc21b83990752 0x123c5e9814d17ca) (w 0x1c1c68bd49967 0x32ce247814d1966 0x330e293856f12f9 0x326e659811b1935))))) (q (q (q (q (w 0x20e41ae8c650c5d 0x8946618cc9155e 0x314a110c21d0442 0x2a317c83d09f6) (w 0x2cec317815b0f2e 0xd741b3836103fe 0x85c10e802b0652 0x112446c862e98a7)) (q (w 0x160c2bb834118a6 0xe641d483e70442 0x126464d8be50652 0xbc64c84370eb2) (w 0x1a445574221829a 0x314e0038bd48c5f 0x123c01789ed0442 0x314c1d44221829a))) (q (q (w 0x314e21b848f0386 0xb141424c65829a 0x32ce21b83251996 0x31a46598bd306b1) (w 0x123c110849f0b02 0x31941d18c9b029a 0x326c19483991786 0xa2c0ad800a8443)) (q (w 0x13cc64d8c9c98cb 0xc941424c9d8442 0xa842b78c4c9967 0x31a2150cb430c9a) (w 0xe8c2c18ccb050a 0xb4439b835d0542 0x116423383590c5e 0x46c64e8519005e)))) (q (q (q (w 0x12645f28c9b0442 0x10dc3ac848f093e 0x28dc0184221829a 0x1cde029800a8543) (w 0x1ebc64dc5170015 0x192426c8052993b 0x319c65c800b011e 0xa843068030999b)) (q (w 0x10dc3ac8349068e 0x5341108c5307c2 0x2c1348052999f 0x302c668c1170226) (w 0x3342669ca370132 0x9746464cd18712 0x17e41a1803099ab 0xd62669ccd30bf6))) (q (q (w 0x2ecc3944ccd999a 0x1e5c0968863101a 0x26462b800b0066 0x31c2394cbe50652) (w 0x169464e88630f4e 0x17ec1ac811309c6 0x15cc2c08cd30e52 0x123c1e583290afa)) (q (w 0x245441c45fb97ca 0xa740d78145188e 0x192426c858700a6 0x32e40058a290a4e) (w 0xa8446e821718ce 0xa861948a370132 0x72c018853f1481 0x154c33988288e53)))))) (q (q (q (q (q (w 0x1eac3d18877115e 0x16c40b3852718b2 0xdfc0fc81ef035e 0xb345d780b11422) (w 0x104c2c384e3047e 0x174c11280311476 0xa8634983290542 0xaa23d3ca371815)) (q (w 0xb4456f84e3175e 0x32f439484131996 0x160c2bb87a7044a 0x20f2150ccd10542) (w 0x22bc4078801121e 0x2cea3d3cc590f46 0x3334174844906ce 0x123c1ac82250132))) (q (q (w 0x98c634486397ca 0x32f404c800b00a6 0xb401581170226 0xa843d3858310c6) (w 0x2f941d18ccf0bf6 0xf8424784ef093e 0xe6462983e307ce 0x8840a684370eb2)) (q (w 0x17ee28780308543 0x6bc63447a78236 0x7ac14e82a31962 0x332c2d78053160a) (w 0x14641ac800b08ce 0x10dc1d483e70f4e 0x1ca424f84d709a6 0x135465c811b17ca)))) (q (q (q (w 0xa76110814d0542 0x2114151c4670061 0x46c26a8cb9053a 0x8860a682210542) (w 0x2a14ec2c918fd 0x292c41a42a18286 0xd664178819104e 0x2042394c2610015)) (q (w 0x10545ea47a7825a 0x98c0054863800e 0x218e24a8862922b 0x29064e888c50061) (w 0x7fa46cc68d11b1 0x186217bc2ff05ee 0x7342d685b10826 0x97c17c42ff98ce))) (q (q (w 0x31d4439865285f3 0x292e4be8cc890e7 0x28de287860d146d 0x1f2a56fc33f0441) (w 0x1e4e3f888010f26 0x2cee324853f0e6d 0x3fa5eac26b02c1 0x3440054c0b85da)) (q (w 0x7b40ad830d18a7 0xc6c605825f05f2 0xe641d485730672 0x2f9424f8221086e) (w 0x46c5e94c0b829a 0x315e6288c3c97a7 0x161c62b8a3b0061 0xcf419d8c0b0732))))) (q (q (q (q (w 0xea2605cadf0442 0x2c40774c578b02 0x6ac186837f186a 0x73417f81ff0c92) (w 0xce418d823f1786 0xea41f3857b067a 0x126411083290732 0x315c3498be5093e)) (q (w 0x53456f84371816 0x2b7e0e685b08357 0xd8c5e1cc9509c5 0x12541108329067e) (w 0x6ae0d5838f071a 0x20d21b1c3510bf5 0x151446b878d0c42 0x138c08d82a28bf7))) (q (q (w 0x16c463388450606 0xa8e1c7838d092a 0xc0e10e821703fd 0x2f52605c57d0751) (w 0x239441e4bd584be 0x25f419488890f72 0xbe40ad895e98cf 0xd3c07f4c9584be)) (q (w 0x160c2bb8c9518ce 0xea4247849f17ca 0x302c11082ed0732 0x319e0a684370356) (w 0x2a180c30109c5 0x89465e846711f6 0xd2c01848fb8b5e 0xc8407f834d869a)))) (q (q (q (w 0x23ec20984d9061a 0xcfc17f86490a7e 0x2f942c18577039a 0xbb41cc83a9091e) (w 0x10dc0d58c0b0442 0x32a217fcc67029a 0x90c004800705ee 0x2f9411082ff092a)) (q (w 0xb7414242f7829a 0xc6c17b8bd502c2 0x2f9424f80090afe 0x8840d582ff029a) (w 0x12541b18bc2829b 0x1934233830085ef 0xc462689e1192e 0xe8c0a682f70676))) (q (q (w 0xe2c1c680090356 0xa8c24a8bd3071e 0x20aa0a6c22105fe 0x208a0d5c8250bce) (w 0x6ae0d585dd0bae 0x137465d802d13d9 0xa8e11e86388443 0x309a17bc1510fe1)) (q (w 0x5345718b9f0c0a 0xea421b84dc85ff 0x179c42843018386 0x203c413882f1002) (w 0x1eac43b8a9e9047 0x218443848fb8ca2 0x94c19686510f82 0x203c41c88010f96)))))))) (q (q (q (q (q (q (q (w 0x127c1424861907a 0x31a419282c50442 0x2a7e18083a71996 0x2b1a47dc8fb1071) (w 0x20f205ac0b50f2e 0x15cc2c08a9f11f6 0x200247dc2ff0602 0x324454fc80f065a)) (q (w 0x32425e1c7c1158f 0x1ffc3e4832d056e 0x20f45e1880d0fba 0x22bc64f86709787) (w 0x2f4e41c86510f46 0x208e3d188af1045 0x208c633c7c10ca5 0x31a2648c83d1072))) (q (q (w 0x162c156855d0f5e 0x31a416d8796992b 0x2f4a5e1cc951786 0x2ebc0278bc30aea) (w 0x20f40118bd714c2 0x2f0e27981c30752 0x1fa264ac2c518d1 0x1e8c4578671058a)) (q (w 0x30aa3f4c2af0ca6 0xa1c24f806d14c2 0x2c52982ab0262 0x32a66658c690f2e) (w 0x4b23f4cc6f0fd1 0x1fa63f4880d058a 0x32a46658bdf18d1 0x13cc1d3883d0fd2)))) (q (q (q (w 0x1b843cb87288fd3 0x208c6388653055e 0x32441d3883d1072 0x2f0c2b985810fd2) (w 0x1fa647d82ff029a 0x331a411c1890559 0x23ee40c8827153e 0x1fa25e1c11518d5)) (q (w 0x1fd45db47e9891e 0x209c49888188feb 0x2f7e04c800a976f 0x31be26f866d008a) (w 0x1fa42fb814d184d 0x162c2fa8980984f 0x2f0c2704c718386 0x1940054ca989ba))) (q (q (w 0x2f7c0134cb9804e 0x331e64481d6997b 0x333629f81d10b59 0x129465484130a31) (w 0x31c41f18c271976 0x23d452e4ccf8fd2 0x2d3440687ff0a92 0x331c2d748f5988e)) (q (w 0x1384530800517da 0x8c012842d0602 0x1fa46678c570b02 0xafc4554cc7984e) (w 0x1f4c5d987e5100e 0x32f2455c12d101a 0x1294455806d00ce 0x103462b8c270732))))) (q (q (q (q (w 0x1b440e1857307c6 0x2a5d9c7e9198e 0x19c1928027190e 0x169c45584a500da) (w 0xf8c2b98bb30c5a 0x1b4420681c318ae 0x309c3f48399198e 0x1b545828caa8b4f)) (q (w 0xc25d9ca810b5e 0x23c39b4c87838e 0x16b43248c8d18aa 0x2ecc20984d9190e) (w 0xc945f2849f0132 0xb6c077408f886e 0x23c315837b06ee 0x90c62b87e9029a))) (q (q (w 0x23e21b832517ca 0x149c47a84fb188d 0x32340a281ed0b5a 0x26400582631962) (w 0x2cec64e48f59156 0x18ac1bd89210212 0x22ac192808f11ea 0xea462b82430ae6)) (q (w 0x169c21b849f17ca 0x1fa40a68399184e 0x1444635408f891e 0x169e1108c2b094a) (w 0x1f2c25a80791001 0x1e8c1b7873f1612 0x12c0b087d103fe 0x2c10d821504c6)))) (q (q (q (w 0x1a046618cc509e6 0x332c31f868918ba 0x20e466485270c9a 0x20d458e882e8fd3) (w 0x2c13087cf11eb 0x2e7c4f684e3009e 0x332c3f486130c22 0x20e466485270c9a)) (q (w 0xe642d3849f17ca 0xf9c1f18587029a 0x1fa6047858d07ae 0x27b2490c1ef0511) (w 0x2f0c2524b0988c2 0x310a59dc2211856 0x149c3d74bb384c2 0x161c5d98cc90016))) (q (q (w 0x23c1cc87e918d2 0x29d40ed8aa28fd3 0x1614309817f004a 0xf8c1e18b9f0752) (w 0x169e11085a70a1e 0x10dc1d4857b1495 0x169e1cc85a71547 0xa0a5d9c23906ed)) (q (w 0x31141104c2782ba 0x1fa455185a70732 0x886047814d0732 0x169e3448b0909b9) (w 0x1fa6309817f0add 0xc2110c48f0441 0x19ec43285ad0436 0x14dc51d8a270a22)))))) (q (q (q (q (q (w 0x31a429b8c9c9547 0x2a8c50d4c458b0e 0x16342c383d7188a 0x2a8e110808f029a) (w 0x2f5c30581150061 0x70c1d483010b56 0x31162bd8a3b0a6e 0x42464e8b3f1529)) (q (w 0x32ec63785a50222 0xf8c1d383e7094a 0x2a8c622808f0b0a 0x2cfe11084df09ba) (w 0x55c09d8b5103fd 0x209a09fc23f027e 0x6bc0a28b4d0a52 0x13c0c8811d06e2))) (q (q (w 0x29040058ccb0096 0x183c41c864d027e 0x12e341823f0d12 0x138c01880cd0015) (w 0x183c025853f0b4a 0x16b2025ca370d12 0x32aa520c60f038e 0x12c5f24b5182ba)) (q (w 0x5341cc8b3f09de 0x16141f083d707ce 0x23c1108aa3188a 0x31bc01586188097) (w 0x137420984a51976 0x311e0ab8142967f 0x209c41e85dd1431 0x245250cc839106a)))) (q (q (q (w 0x12c50c491584c2 0x23c1108aa3188a 0xc43078bde8097 0x1294033806d004e) (w 0x127c5a88be497bf 0x33340054b5197be 0x31be03280310c1e 0x20043f882b504e9)) (q (w 0x5f40ff87f50622 0x8cc0e38227034a 0x53437e80310c1e 0x1546378027122e) (w 0xe9c5a884a504eb 0xf8451b804b0a22 0x31142c283e307ae 0x2d4604782211546))) (q (q (w 0xc4637c60f1501 0x14445a88be509aa 0x12c1eb83e1146e 0x8845518c450b0a) (w 0x2f7c13a4b51811e 0x20e41d38511094a 0x12c1eb83e1146e 0x2a8c622858507c6)) (q (w 0xc213ac08f0442 0x192413a8be51482 0xf8451b883916a2 0x16141eb804b0a22) (w 0x8845518c45011e 0x16bc01781d68097 0x2906338883c84eb 0x1fe251ac1291469))))) (q (q (q (q (w 0x28625a8c80714ba 0x8845518c450096 0xb043e2404b811e 0x86c2b7408f856a) (w 0x16ac10f85b08443 0x286616c82868f8b 0x2a025c48f0095 0x29d40054aa38086)) (q (w 0xb945084bdf8062 0x2b2622c37706f6 0x3c40754c878252 0x27ae12989ea81d7) (w 0x28c2646c67b06f5 0x30c0134a3181ce 0x138428789ec993b 0x2e6c1554cab89be))) (q (q (w 0x16b45cd82a08557 0x32ee07389d08543 0xa82573c41315cd 0x8d40ff41d183a2) (w 0xa862098ae8846b 0x6b657a81ad06f5 0x20ea574c9691015 0x19446564cbd89f6)) (q (w 0x126024800a995b 0x330e404801b0fd5 0x6e405801b0fd9 0x1fb63fd8ae91011) (w 0x1fee19282d90505 0xab2404c5e710ad 0x2742405c2a50142 0x215e32584e10da2)))) (q (q (q (w 0x1e1a574c60f0061 0xb2c63f864d026e 0x18140184cc584ba 0x331e34085110a1e) (w 0x196c3404ccf95c6 0x12944ca860f19a3 0x143c6548a610062 0x8c21b8bd70a22)) (q (w 0x123c0e183a90602 0x1bdc4cb8c2c99a7 0x1f2c294815102e2 0x209c3ef87f11002) (w 0xb4434187f509e6 0x1a345c682af05ba 0x334c1f1858313b6 0x334e0a6804b091e))) (q (q (w 0x1934252855919a1 0x10dc24788571952 0x15dc0e183a90046 0x3346025814d19a6) (w 0x30ac4f6802d18d5 0x262669c48f1952 0x334459f800b14b2 0x1294036802700ce)) (q (w 0x334c1d383e3091e 0x2cfe1f1848f094a 0x2cfc24f8c6517c9 0x160c16e83250f2e) (w 0x160c63483a70096 0x129259fccd10096 0x16ba632c48f1952 0x9d44ca41d783ae))))))) (q (q (q (q (q (q (w 0x29645308519000a 0x123c26e84e10da2 0xea40118025086e 0x9d66688b3f0386) (w 0x265401785f903ad 0x1b445308519000a 0x9421b84dd09c2 0x15f460581c30046)) (q (w 0x12c2478cd104ea 0x2004104882e83af 0x8264078819106a 0x12743308c430f0d) (w 0x215c2bc848f18ca 0x70c1d48023086e 0xac09542758aee 0x19841bb8379048e))) (q (q (w 0x30cc632865b097e 0x8c012843704ea 0x15c42bc81c30752 0x12c0a681d70aee) (w 0x16ac3e286188097 0x9d663e803083af 0x206432885311011 0x20e441e8827105e)) (q (w 0x202603c88d48c33 0x2c1908bef004d 0x97c2c283a710af 0x31f60e4800a967f) (w 0x1b1242bc25f10ad 0xe9c2c58b3f0632 0x215c2168bd71422 0x2cdc252806d00ce)))) (q (q (q (w 0x215e025848f029a 0x2c59fc25f1885 0x1294025885700ce 0x20243e54857891e) (w 0x20e43ef88191002 0x2f8450c858a9013 0x315266bc25f0b16 0x2cfa66cc25f0632)) (q (w 0x2d1466b800b091e 0x215c1f1849d0386 0x4dc52448578096 0x215c025848f1672) (w 0x123c25280670016 0x2d1409b800a9493 0x19840e182870c9a 0x215c52483e3093a))) (q (q (w 0x215e247804b04be 0x2f941908a1d05f1 0x97c42b8437093e 0xc3a42bc04b029a) (w 0xc6c5f74a1d83aa 0x20d42eb883c9493 0x1fc4351882e967f 0x92c29a46a38fbe)) (q (w 0xbde17b87de8a6b 0xc266bc1a5044d 0x9ac29d8275030a 0x118c233856e99b7) (w 0x14ec135864c99bb 0x25a42eb88c699bf 0x34466f800a918f 0x337e247804b1856))))) (q (q (q (q (w 0x193261fc2f7187d 0x338e0058ce184da 0x337c0258537091e 0x339e5a2800a99cb) (w 0x31c62b9857518e1 0x33a601880cf061d 0x2a64672826b03aa 0x12c0a68cdf1476)) (q (w 0x10b406480269477 0x339a66fc4dd09be 0x123c65a8ce5956a 0x21cc41c4ceb8096) (w 0x55c11981af055e 0x25f41cc83a7004e 0x143c01881770192 0xf9c65580cf0b4e))) (q (q (w 0x28ec0a685870b0a 0x55e025848f19d6 0x169e247814d0b4d 0x21ce302868f0545) (w 0x162c1f085a7173e 0x89a2d3c1571476 0x18140e781770476 0x16040e18c3b0062)) (q (w 0x32ac06781570b4e 0x33ac247804b029a 0x169e5248cde82af 0x6ac3384a4984d6) (w 0x13cc1cc8c3c9877 0x33ac247814d1492 0x169a524c1570096 0x33ac135848f029a)))) (q (q (q (w 0xe9c01345a78096 0x1384064831b19db 0x7246764cef956a 0x5342c58cef060e) (w 0x32451d8ceb04d6 0x123c2d38ab509c2 0x174c4c845a78096 0x33ae2c086189323)) (q (w 0x292451d81570b4e 0x169e0bb822682af 0x73418d89e3060d 0x123c025814d1802) (w 0x9ac50e4a3b82ae 0x138417e85b0943b 0x136c23883089493 0x284e1358a1299db))) (q (q (w 0xc3c0e6831d004d 0x10b452484db08e2 0x136c2d4431d9492 0xc74673842d8c92) (w 0x2cb426d8a1c863b 0x12c51d8ced0b53 0x16a46738157029a 0x53402581571476)) (q (w 0x53451d85a9063a 0x55e0ab848f0096 0x339a18ecb610b61 0x5340258a1319da) (w 0x12c0a68a13197e 0x123c2168ce29477 0x339c0a6804b0b52 0x16a60a6804b0b52)))))) (q (q (q (q (q (w 0x104c005853f03a1 0x300444080cf03f2 0x16a443a84dd09be 0x746247804b1476) (w 0xc1c2d4c1410c99 0x28ee55a8ce704d6 0x32d466f826b17dd 0x123c025814d1476)) (q (w 0x27840c74a3b83a2 0x4f415280fe831f 0x119c6428369031e 0x5943488519005e) (w 0x15fc2b88c0b004a 0xbec36882ed0732 0x339455a84e105fa 0x215c24781571476))) (q (q (w 0x5960e8814d0096 0x19c43dd876d1285 0x5944be883d0356 0x339462184f30732) (w 0x74455a84e105f6 0x596025848f1476 0x308a1b4c68b13e5 0x16245c6823905ce)) (q (w 0x27ce40580fe9287 0xf8c2c184a51632 0xda417683991286 0xc43268137027a) (w 0x339462181650a1e 0x2d140ab8857029a 0x2ad427082fb0da2 0x12c51d848f03a2)))) (q (q (q (w 0x2c6409e89f282cb 0xf8c2c184a5031e 0x310c0fc802f0602 0x337c44089ed05fa) (w 0x21d426e84df196a 0xe640e88a3b02ca 0x12c1768857029a 0xc20abc157091e)) (q (w 0x125436882a10f8a 0x87c639802682cb 0x119c31c418f838a 0xe9401341d188b2) (w 0xe9412080268543 0x264431c445983a2 0xc464c823b1103 0x162c41e883908b2))) (q (q (w 0x138436880c909e6 0x250e0ab838d092a 0x7fa4c8c467155d 0x264401881c5046e) (w 0x9c5fb800902c2 0x250c1f083a10b02 0x125427086d10192 0x22021f0c157071a)) (q (w 0xc8441c883d0866 0xc411d818f060e 0x13cc0a6858b08b2 0x744018445984be) (w 0xc8418381c503d6 0x97c22c83a1004e 0x1b44064814d07c2 0x55c1c6849509c2))))) (q (q (q (q (w 0x9945c98cdc8743 0xc40e881eb060e 0x8dc0c781fe87c3 0x337211bc38f07c2) (w 0x62e00480310316 0x18e422cc2150add 0x10cc4f0818b0c02 0xe3c1c58237004e)) (q (w 0xa820c5c00902c2 0x62a0fac1d103ea 0x3242ba814d17ee 0x12541c686d109c2) (w 0xa8a11bc3a102ae 0xc430082370866 0x3240a6818b03ea 0xe3424a84e10da2))) (q (q (w 0x62e1d0857502ae 0x7d600483e103b1 0xc1c0fa8213031d 0x62c12f8319071e) (w 0x1b440a683a10aea 0x59424a84e10192 0x62e0ab838d071e 0x7fa0c7c3a30b15)) (q (w 0x63a0fac1c519ae 0x30fc417418f99d6 0x202211bc3991072 0x278417c805500d6) (w 0xe3c24a802703da 0x9411081d88543 0x8dc12f83070542 0xe3c1c58009029a)))) (q (q (q (w 0x15d42b9862b0192 0xbec651418f831e 0x63c1c6849509c2 0x59424a84e10316) (w 0x62e0ab838d071e 0x31120c7c1c50469 0x297a110c23f0d26 0x8d641688330a9e)) (q (w 0xe8c2c6814d0441 0x2fdc06483a5004e 0xc841834221874a 0x13840c582208543) (w 0x62e0ab838d092a 0xc4110cc9910e5 0xe340c586d10a1e 0x1632151c157092a))) (q (q (w 0xe8c2c283a18fd2 0x62c28780310546 0xe3c24a86d10716 0x8d20c5c157071a) (w 0x8d641688330b6e 0x8e41ba81a9044d 0x321c4688c668547 0xf863f68c350f76)) (q (w 0x32b400d8a331985 0xb34563883c8a9f 0x162c1228375055e 0xabc64a8ac68c03) (w 0x2bd43008575107a 0xc03 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,224854557343762),(8,213310087823369),(13,8855274923878597517424),(15,1121523314298650777),(20,222656339492894),(26,188022796754963),(28,552187756521978178479307587730),(29,188022796804115),(32,124824616366432827151122451),(36,106663500800151),(37,8707912661913830965434),(38,15167840403),(46,871538200365499015169833140248),(58,93696436745360302324047897),(63,1540282755110592543),(64,103373414390132628451999768),(71,819738703185780789),(74,188022797148227),(76,1071986469458256035),(77,103373488123058029636821012),(90,534845714274416638430534598792),(92,27505866598602031528951835),(93,4685936919366223913033),(94,57491017589530227767376192838092308498),(95,188022797180995),(107,130306960498860),(108,58487938586368310209139727872299335705),(117,1153025970023932053),(119,121506840690840),(121,7969939303528494465170),(127,8486322028005896519738),(128,1860047126156525638),(130,115463853326510728799469599),(146,12765570287405265166362),(150,139650057699387),(159,77682191579682167781089416),(163,67103500542408131668770968),(164,2804202359321729925138),(166,1062977619862528191),(167,193522570068048),(171,8707912662465063198914),(178,71335294344912241560207555),(185,1612349146650828835),(197,614089594706093041497805463739),(199,8707709982336936681636),(205,89462835193463266739535880),(209,574467049787519346391219757221),(213,1080992568865448047),(214,633902076054294733440282861728),(225,13624737989),(232,9445818463006825767088),(235,628946084214071732561583390922),(240,11363446580124630523949),(241,1004406083547447455),(243,10920747242002669969446),(250,39549320100205198233345256197312585897),(259,1720444884227596335),(260,72544183153926438822862956),(262,1720571878760570927),(263,136355146301539),(272,77077913394053756881510575),(282,74962256307174529263452228),(283,1117021363670253736),(314,559611164336586053228418064542),(316,1612349146650714147),(329,108202919603114775992000535),(333,11437553315291882373142),(334,824258248618221716),(335,6752323574330410852500),(336,7527127368819182813354),(337,589329885639443083959662354592),(341,72240918636317558076326038),(355,1040435979809628329),(367,815249400431673497),(375,118788325313792732328960025),(377,13577312604387119833129),(378,1720568580225597519),(379,12080971813),(380,918837140468826260),(383,9408924974860077850821),(384,8191340772507579359426),(385,8707723493685574607012),(393,855785096552505507),(394,124826276812127627878146073),(398,71335294344906742861095067),(400,112162871140533),(402,13691756725),(408,210015244214303),(409,115463853326510728799469615),(422,113262516986039),(428,1612420623699329224),(433,9408843900718117511326),(436,1148554810351902895),(452,129206710624419),(464,5172628539734807906794770336891055),(470,13209409048328652177481),(472,1720444884228071486),(477,68312389428000567846273219),(479,9408879922918737649830),(496,21925134041186645118370207070044301563665513914462),(511,12175256455500821782597),(513,589327771199949475862355165379),(526,93696436758871651297673241),(527,1153058409979633848),(529,193520355352608),(533,16107839691),(534,71032767728592055201939643),(538,130306155331784),(546,1657386792527847503),(547,1585329197550215197),(548,17181909145),(550,68623971425746554798507030023783464990),(552,9408839380075791401135),(553,188023938105423),(555,114912388505794),(556,8781690634857772097711),(566,180325209153544),(568,106665178718370),(600,11437355163505415086118),(636,117580653994370105849659417),(641,188023401308239),(645,210015244574799),(649,17047478490),(651,129206710608035),(656,1914091971422290000),(658,207264116506656),(666,4169446090902155468841),(679,5152346130131192927171696357531742),(723,71938096822548198619160739),(724,115460667695267),(732,572019282264440900),(735,195720250826797),(741,16108069098),(742,71939757254703061325463715),(743,15906717853),(758,1751970081485447198),(761,486442641329111076),(765,8854932610719800655920),(768,42208019500510310823060274512621994078),(780,1144050660499308744),(791,9187564047075276095661),(793,8523224525002509721750),(802,237501088940082),(819,14094366441079263076446),(821,1603343596931948585),(822,112161730027669),(823,13624737991),(827,4685968447312394436646),(835,140203907596463),(842,213859441066002),(843,66527702040644),(844,216058464321554),(845,26374594578),(846,218257487577106),(847,342307110677479452),(848,224855362748446),(849,1053941280126476396),(850,76775645036653097337471014),(851,3481897),(852,3514697),(853,3547433),(854,227055728476210),(855,1080967826297438376),(856,213310356422684),(857,2804125800877313556508),(858,220457316237342),(859,222656205258780),(860,128149162370373057381564435),(861,213860246470686),(862,2878034374362090684444),(863,217708537167902),(864,572019280586596425),(865,14630772831),(866,8892186430823445373088),(867,235302065684530),(868,3514711),(869,8892389116999288766630),(870,124259512279187),(871,13577375657530682105897),(872,990912328639266975),(873,3252503),(874,71939757146614470708412578),(876,3514649),(877,3547417),(878,102266125508775),(879,1612350796187099174),(880,918835491201499289),(881,1058466322579734674),(883,138665908974841367788668502024),(884,1603340845535633449),(885,197370860937319),(886,1121500773102297238),(887,9187518980837935972488),(888,544992184458739750),(889,1040435979809603753),(890,2877912777172151762974),(891,3468303168071438483481),(894,3416373),(895,11437233557518980341782),(896,127008828309650),(897,1878217104151691282),(898,3547445),(899,136904768684201),(901,3449143),(904,3547447),(905,15504007314),(906,121508518387863),(907,120960977502356),(909,2877975834164675854366),(911,1071985919098699949),(912,589316889317888796777419940003),(914,1837510434241421378),(915,3187015),(916,106664776065170),(917,179775386009630),(918,8560329705973391835302),(921,3449161),(922,3481929),(923,63475763668198435427893396),(924,2711877),(925,3219787),(926,12212226498243695304722),(927,3383639),(929,3449175),(931,1058466322579906739),(933,3416411),(934,229254751731762),(936,3219805),(938,3219821),(940,128106796474565),(941,71032730817084561135534275),(942,1616854396015837232),(946,3514721),(947,9187334333254019203238),(948,574474002033287802400930152614),(949,38387564223372724861124644),(950,3449189),(951,229253677752355),(953,508965587268436018),(955,227057674633295),(956,178125917454405),(958,3416427),(960,3481963),(961,136904701452472),(963,6789217068525479542932),(964,1148521271623344298),(965,13209409048328652005398),(968,11437553315291949621270),(969,1396215952123822142),(970,2810167),(971,101167217836179),(972,8781708649257959661787),(973,8855509141299683492042),(974,15385070979222629425188),(975,614090803816416128959495078054),(976,1080994768224821443),(979,1144016572014461054),(980,72544330885527005354639528),(983,15168086163),(984,15772442770),(985,4464621033075992297528),(986,3137905),(987,995400533492850834),(992,819747501359702073),(994,1062978719843958959),(999,819754099503210553),(1000,1693453527530406009),(1012,9408879933363896836265),(1018,102266796671027),(1021,918833841732657316),(1029,7010587004609114611861),(1040,17047437407),(1041,8523251546600273993878),(1055,972892981387763865),(1056,8523301092793580413097),(1057,65288746528717261354745992),(1058,1071986469458452675),(1059,544989436484976690),(1060,215509513912350),(1061,2877989338365145890834),(1062,31132717844420014532444178),(1063,68312389428000567644946627),(1064,1720444884026351671),(1065,104466155479194),(1066,9408897944465281007823),(1067,8707912661913830965429),(1068,1080992568866046073),(1069,2809977),(1070,66526762385478),(1071,3383607),(1072,9372062984418836676760),(1073,71032583252144118314819770),(1074,1148547113099509926),(1075,1062978719374139562),(1076,855786745484386458),(1077,1143997876691984407),(1078,8781708649255677542556),(1079,129208120131762),(1080,11437260579666835947545),(1081,1148550411970019503),(1082,999920078253678739),(1083,3481959),(1084,3800380596242677555223),(1085,4464382312605236477972),(1086,3088741),(1087,126457663250629),(1089,8744747603266966757530),(1090,1630363545428901930),(1091,1148554810352320734),(1092,1878133001713107012),(1093,1085496718316355754),(1094,1630365194897940522),(1095,1071985917487964323),(1096,1148549312122773662),(1097,131404995747998),(1098,140754603065503),(1099,195720318345252),(1100,1067454278904684692),(1101,1121496924677259414),(1102,136905372795061),(1103,3137879),(1104,195718640336932),(1105,8080529691030267969683),(1106,24093073464),(1107,140754200363191),(1108,3800349060048760324114),(1109,76775940166519693489012804),(1110,3088753),(1111,3383679),(1112,4686017981958144327735),(1113,572023680512278584),(1114,104465887043734),(1115,210015244476478),(1116,140200283381914),(1117,140204444549304),(1118,140754200363189),(1119,1153061708514517182),(1120,140754200436905),(1121,140754200354985),(1122,8670969634171383308442),(1123,4685981960860928294960),(1124,102816686727318),(1125,1544791303614152742),(1126,9482482240632663720090),(1127,855787295844245658),(1129,1153058409979510985),(1130,4464440851152175808532),(1131,3416421),(1132,140204444418229),(1133,3088737),(1134,113262516822174),(1135,3137657),(1136,69827109437502),(1137,1153061707843354831),(1138,25636626494),(1139,1148521271623344282),(1140,8781695141208057634985),(1141,1612358493171146790),(1142,196819494158374),(1143,196819964190790),(1144,1612358493171146822),(1145,140200014946454),(1146,1080992561550098488),(1147,1720444883556876367),(1148,1121523865061089461),(1149,569512871225264178290838224990),(1150,1585329197550215200),(1151,25637150847),(1152,102816686710948),(1153,1612349146651181129),(1154,1612349146919657545),(1155,3800470677032324612118),(1156,846777897163571353),(1157,1148554810352296158),(1158,140754200231993),(1159,210015244214327),(1160,138665304511909035328179175432),(1161,69827109306430),(1162,13020602547),(1163,3407993),(1164,8560118007651766665352),(1165,9372063014109139943492),(1166,71939646596776409353871518),(1167,140754602934455),(1168,6678523090535762395284),(1169,855784546461098150),(1170,8781695141208057569443),(1171,1085495069048692899),(1172,70126220762173494508462216),(1173,8560329682332281020552),(1174,122060556427418),(1175,33854018603831621241389086),(1176,1540287703718445129),(1177,1152956143317164065),(1178,206716306628633),(1179,8781690634857973596329),(1180,8154438265065002385572),(1181,140203907727543),(1182,11363460092572981239833),(1183,11437260579666835972118),(1184,1540276157235519513),(1186,67103500542399335240056991),(1187,3615985221895981555737),(1188,13208332681418425950249),(1189,213860581916690),(1190,180324806451208),(1191,206716306530329),(1192,1612358492768493606),(1193,1657386792527667248),(1194,1657386792662171721),(1195,572019282331656265),(1196,1612358492768493638),(1197,1121499673456427161),(1198,8781690634857772146851),(1199,8634112169872106864802),(1200,70730351788226115544768659),(1201,98964569808937),(1202,66527702040612),(1203,1153058409375244457),(1204,1720444884228071518),(1205,1612420071593664610),(1206,846777347407757476),(1207,1585329197416144969),(1208,8892393620597372223599),(1209,1540282755110592537),(1210,8120918038),(1211,4464364296557258154004),(1212,7969930299079092404295),(1213,544987238132809760),(1214,15705358435),(1215,128658297348243),(1216,1071986469458731210),(1217,3449191),(1218,3137895),(1219,3137847),(1220,1585329197550370889),(1221,13208364209366475661353),(1222,544997683627786313),(1223,195728975347780),(1225,120960977592474),(1226,128658296758419),(1227,1032507282506340233752680480804),(1228,103366241058963),(1229,140754602672239),(1230,140754603065407),(1231,855787295844262058),(1232,1612350796187099206),(1233,572023680713678942),(1234,7969822201690503454856),(1235,188025011920966),(1236,108208232837426736717086790),(1237,9445854466512392683680),(1238,572023680311025758),(1239,124258908299445),(1240,2877899259225504448536),(1241,4058747620860099182662),(1242,4058747620860099182665),(1243,77380439983342997478965408),(1244,767553957074780194301421215794),(1245,12655038424156780027926),(1246,4685981958111276712009),(1247,1121515067961442473),(1248,196819964190793),(1249,3481969),(1250,255039224581425708654664015890),(1251,68312057278507104712540306),(1252,207266465562718),(1253,197368645992470),(1254,7010609521507941220505),(1255,1153061708111864030),(1256,837767947586076827),(1257,1153024870512328767),(1258,140203907727582),(1259,846777897163571347),(1260,136905372663989),(1261,140204444418232),(1262,140204444467390),(1263,188574767890526),(1264,124258908332215),(1265,13020651699),(1266,140204444467387),(1267,140203907670238),(1268,140203706269883),(1269,3615985221896719786039),(1270,128656686538949),(1271,140754603040943),(1272,140754603090095),(1274,1153058409979224233),(1275,100617260621977),(1276,1157529020365422758),(1277,1540282755110805583),(1278,72846488539929276753395888),(1279,207266465562715),(1280,855786745685754026),(1281,210015244181535),(1282,544992186069491734),(1283,1040435979809480854),(1284,8523251547150365376681),(1285,13135541006139197554724),(1286,202317723713613),(1287,196819964190758),(1288,10805797016),(1289,1058450378654703779),(1290,69827109437531),(1291,1720444883825385566),(1292,815249400431673492),(1293,1148547113099706558),(1294,1058450378587398298),(1295,1724930339832782873),(1296,855787295844130979),(1297,12080996517),(1298,7464694291124384699911276423692335),(1299,1153061708111863998),(1300,1071985919434211494),(1301,11437481256048577101871),(1302,132507057873052),(1303,130306222432404),(1304,1153025970560802971),(1306,65289410679062857379946644),(1307,9408897943914786971846),(1308,12818833529),(1310,9445818463007429746864),(1311,9445818460807802511536),(1312,210023767457886),(1313,71032583247640517277892755),(1314,65289410679062857581273238),(1315,127006143865001),(1317,1117024664688574532),(1318,945859288190328995),(1319,1071984270166769859),(1320,7969930299079227105416),(1321,122605748281490),(1322,15772180658),(1323,9482711950605160300746),(1324,1144046262788341983),(1325,12102145059831818010665),(1326,1720444882952609847),(1328,1004404981955256466),(1329,109411956125732189210689610),(1330,126458804101314),(1331,131956362322120),(1332,122607761555607),(1333,8338932739496235008195),(1334,26106159122),(1335,1004406083547381919),(1336,8892402629447102578844),(1337,72846562340430663319314588),(1338,1071983718196175011),(1339,122606352302232),(1340,1540282754305286169),(1341,101167217918109),(1342,4169328977519896150044),(1343,8560293671679284551816),(1344,8781713157803979694253),(1345,11437553315291949621286),(1346,544994935116832809),(1347,544989437088956466),(1348,6936804533563641110676),(1349,66527366365234),(1350,140754199961753),(1351,2804103275731411501080),(1352,69520245219352135603650710),(1353,12101424440460393652249),(1354,98966449619093),(1355,1765480878152605755),(1356,1062978720179380399),(1357,100617059377302),(1358,1080992566852010065),(1359,102266796236863),(1360,2679109),(1361,106663500767381),(1362,210015244656719),(1363,1585318751988457545),(1364,1463712762936172569),(1365,31132717844412317951049746),(1366,1032507282506340233752680480809),(1368,4132561623149539852316),(1369,11363739317399145783337),(1370,128657827389637),(1371,13134568220373415272489),(1372,1720444884227842110),(1373,8781690634857772146863),(1374,66527030820914),(1375,14094319715),(1376,544994384287301682),(1377,140204444598462),(1378,15975132599651529965590),(1380,855784546662473897),(1381,589329282504743889796995547298),(1382,1630372891680661546),(1383,1540281105843150873),(1384,1121523315305283753),(1385,1540300897052647497),(1386,9408897926320587399322),(1387,13208364209366475989071),(1388,8670825501388973662362),(1389,8781695141206178521257),(1390,9408686257138100986026),(1391,8707921672961711890605),(1392,1148548761762881719),(1393,1148550411768807614),(1394,210015244001311),(1395,8707921672963121438927),(1396,1148549312391266462),(1397,22951976982),(1398,1153061708312830135),(1399,188025011920918),(1400,1720444883825385534),(1401,63777995150135236364533906),(1402,76775940180032691931381920),(1403,98967321829435),(1404,22951977030),(1405,188023401308233),(1406,8892402627248079167657),(1407,10403119255),(1408,855784545857093782),(1409,1148518521636176022),(1410,102266259726501),(1411,851282594758877330),(1412,131407344656581),(1413,8006792250481563574418),(1414,210015244632155),(1415,1697919189308506192),(1416,130307363242181),(1417,140203907670206),(1418,65591236323615140064993429),(1419,767592343199653063989620260905),(1420,851279295821291666),(1421,122609707712663),(1422,544997684500004920),(1423,8744806156658789417129),(1424,589331096225663323305812541612),(1425,140204444541097),(1426,140754603008175),(1427,140754602934431),(1428,8781695141208057569449),(1429,945889565199456730109268525122),(1431,69520023853916902279889046),(1432,1630365194897940554),(1433,1153058409979240617),(1434,9445818464107210014889),(1435,990910679371653273),(1436,124258908332213),(1437,579426366432104320314163896506),(1438,1044962122311188519),(1439,139654083764331),(1440,104465887043607),(1441,124808261599429),(1442,990912328102273171),(1443,1117012018022490259),(1444,1022421581300048022),(1445,8080520683831013228691),(1446,66527030706212),(1447,126459072594119),(1448,115460902113240587350884446),(1449,66528037658660),(1450,1058467972988494019),(1451,124259512377522),(1452,1540282755110658079),(1453,14094852773211955413023),(1454,14094969866803542097967),(1455,70124486750212318741995656),(1457,1747458785142210588),(1458,94569275646117),(1459,1121500773102297254),(1460,878300893853974677),(1461,9445854480804231684242),(1462,207265190436932),(1463,90717830348898),(1464,140204444549336),(1465,140204444541129),(1466,1148518522240180390),(1467,1153061708111863991),(1468,11437233557519181594646),(1469,11437233557519181594649),(1470,140754603065531),(1471,140203907702971),(1472,905323042246492313),(1473,7010591510958326489251),(1474,8781713157805590405283),(1475,990907380232560788),(1476,94569476980901),(1477,1148518522441580710),(1478,17114800281),(1479,13245014476742516326422),(1480,846844682090527914012996583449),(1481,819753550150434983),(1482,572008834420686870),(1483,1148520721666203814),(1484,8560262141533687939208),(1485,131405465313438),(1486,70125113957525223174865049),(1487,140202699612334),(1488,8855513644349823500479),(1489,140201558532270),(1490,140754603040990),(1491,1153061708111470767),(1492,1153061708111790287),(1493,7010591510958326538409),(1494,195720318345284),(1495,102265051635863),(1496,67103463608383188885553298),(1497,9445588753034933297321),(1498,1053963822665654466),(1499,1540357529820446802),(1500,70126220762172394527023240),(1501,63475652987732343903125651),(1502,8707709976289488437291),(1503,1153061708514443471),(1504,6715425557287482589209),(1505,122608030015637),(1506,1148544913472209071),(1507,107212988154007),(1508,900829338626359447),(1509,106665178718354),(1510,9187550532427431878822),(1511,7637866384454172639403),(1512,72544183289042124225577054),(1513,1117021365884411998),(1514,102816351060133),(1515,986403780874027162),(1516,1076460377775333538),(1517,574474001000288147571924598946),(1518,8744603467186022228116),(1519,71939609590682877617750162),(1520,873797844854939794),(1521,950360688593019028),(1522,14832853164),(1523,1085494517682479270),(1524,107605761603952953134563373),(1525,990907380232560787),(1526,132507192090782),(1528,9408879925118163730598),(1529,1148521271623303338),(1530,264946674347497482404600463388),(1531,13691756731),(1532,1153061707843092655),(1533,6936804533563976655011),(1534,136902688039081),(1535,71939757254709658328064167),(1537,8670969634721742938284),(1538,102816619372694),(1539,140203907735710),(1540,132507192058014),(1541,9187564044324349452482),(1542,13825990839),(1543,72241287647769572788437128),(1544,574474002033256276653447127206),(1545,77379480558980436747059352),(1546,633898146122850126325492187288),(1547,846779546565230746),(1548,7010591510957521100953),(1549,1148531167496429742),(1550,140201558532279),(1551,1751936542487912466),(1552,7010587004609718722710),(1554,579423343010606505986220114079),(1555,6936804533563976687785),(1556,544757093122765734425450160178),(1557,1053963273782206618),(1558,125731753547593655125327897),(1559,8892371076208338976904),(1560,544996034964029478),(1561,112712626946228),(1563,842270998262964375),(1564,842271547012087957),(1565,14094393464882962882654),(1566,1144046262451683396),(1568,128650981548068),(1569,127007687327907),(1570,9445588753034396377243),(1571,68310876628332994337489059),(1572,1144042963648364582),(1573,74962256307203669542961260),(1574,1144046262452797640),(1575,139654083772511),(1576,2080863),(1577,986394983572717723),(1578,103366241173657),(1579,8892380094404589273257),(1580,3080440),(1581,112162468438180),(1582,8781690634858577576099),(1583,195729177788484),(1584,229264282435652),(1585,8597173645728883974292),(1586,990912329041920186),(1588,139650460450984),(1589,102265185853589),(1590,918834941445562517),(1591,9408902456310104449197),(1592,74962293209729257149620421),(1594,16108044397),(1595,111613651992722),(1596,1148531167496462510),(1597,140201558532283),(1598,873801143658307730),(1599,828762948898160788),(1600,131957099798596),(1601,120960977461407),(1604,139652943437982),(1605,17047478447),(1606,77077839548507026179358880),(1607,14698569890),(1608,628948501991901443334748831896),(1609,13208377722364716572713),(1611,5050909321196418182810300444950690),(1612,128107132076229),(1613,1058461374173585554),(1614,986400480124199067),(1615,128658296529007),(1616,113263121064133),(1618,128106930692293),(1619,136905372663991),(1620,8117553796212875280533),(1621,77077655067571434596901018),(1623,594283158134536328401124917446),(1624,112162334081171),(1625,918835491201499284),(1626,67103500542408131735937186),(1627,1616862092395864126),(1628,918840988155527317),(1629,851282596168188059),(1630,139654620708959),(1632,8670969634721742938274),(1633,8633913994994082898026),(1634,9187424405246566531220),(1635,9445881516150388121790),(1636,1117024664687493188),(1637,13020618931),(1638,8781713157804248031390),(1639,9445881516151059210430),(1640,77077728913094523718484154),(1641,8634067138823836876949),(1642,824258248886730900),(1644,12550840473),(1645,8523323606392395554974),(1646,1040455773703495846),(1648,124258908332179),(1651,8117553791814291906722),(1652,66196289538246061134823594)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438096 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ac16282db1921 0x2bd430085730b02 0x1b44583839909e6 0x13840038a6101c6) (w 0xe341c78165092a 0x18ae0a681570316 0xa2a0d6c6930359 0x8d42a783e1058a)) (q (w 0x57c1f183e71236 0x241cc81ad0b1a 0x38c0108b0709e6 0x534315800714c2) (w 0xe3c0b28ca90da2 0xe3424a84e10316 0x21cc01841ad82ae 0x55c24a838d0da2))) (q (q (w 0x8d60d6850f1932 0xf8615182391919 0x2c1c1f083a30b19 0x298401081db01c6) (w 0xc4004800709c2 0x12541c686d10a1e 0x5340b281ad046a 0x62c0ab838f071a)) (q (w 0x20f42798bd28317 0x8d6295882e835b 0xe3424a818b09b9 0x3ac5b5418b82ae) (w 0x18ae3488b6a8a9f 0xda628783690061 0x62c003862b0949 0xe3424a84e10192)))) (q (q (q (w 0x90c0e8462b82ae 0x9c315865b0a32 0xda427080c9074a 0x62c24a838d0da2) (w 0x28c4530436982ae 0x18ae632866109c2 0x18aa01cc0230071 0xe340c583690d22)) (q (w 0x5340ab8007092a 0x7fc10c845886d3 0x162432682fb17aa 0x325c6264459838a) (w 0x31d44be85448c57 0xe6461d87bb0eda 0xe2c0048c97107a 0x119c1c789e1071e))) (q (q (w 0x322427984950062 0xda41c781650316 0x55c1c684950da2 0x2fdc50883e08c73) (w 0xe8c1d28b8d0b12 0x2fe43468681043e 0x18e4287868d0062 0x1b441b4818b029a)) (q (w 0x55c1c6849509c2 0xe8c4f0862a86d3 0xf861c7838b0012 0x298432d86611461) (w 0x185a315c4e11676 0x255c402463988ce 0x1e9c0968cc30036 0x5743fd401b98ea))))) (q (q (q (q (w 0x1254003862a8fdb 0x5940c5814d071a 0xda40ab838d071e 0x6c3768c9682cb) (w 0x59426e418b8b12 0x55e0ab8495071a 0x59613581c9061d 0xda60b2847110d1)) (q (w 0x53402584d717ca 0x22cc41e447182ae 0x295c1bd462b9072 0x7ac0f7810f029a) (w 0x2b9c018886717ca 0x55c26a838f0f8a 0x1a4c1bd47fb88e2 0x7bc0f587fb100b))) (q (q (w 0x43c433814d17ca 0x1f1457380310a22 0x11c40ab84d5071e 0x18642ba82368ff7) (w 0x97c23883a30ff6 0x53426b8be510d2 0x8845cf423782ae 0x8de11b82218a1e)) (q (w 0x714404cbf70615 0x22063f48b9e90e7 0x16142c684f3187a 0xe2c1cc82371157) (w 0x11c41d187fb071e 0x119c12e8aca846f 0x29dc28c8c55005e 0x31a41928601021e)))) (q (q (q (w 0x2427981ad0aea 0x8841d1838f0716 0x11c42778437029a 0x22ac3fd8157046e) (w 0xe3c1c583990746 0xc20d6c7fb08e2 0x886287851117f2 0x1a445fb84491829)) (q (w 0x8dc4ec8c68846f 0x13bc24c857f029a 0x55c0d6843717ca 0x8dc3458cc6846f) (w 0x12a11bc1ad029a 0x734025447186d2 0x55c26a88450b5e 0x135c0a684708c03))) (q (q (w 0x1804626447182ae 0x11c41d1823714b2 0xdd2300c15717ca 0x43c32ec37b0cba) (w 0x2b9c0f781eb0a32 0x6b41c7814d10ce 0x1fee0ab8be508e2 0x325c1f08cc50035)) (q (w 0x18042bc87fb0c72 0x11c4004838f0746 0x6b4269849f17ca 0x55c21b8759046e) (w 0x21cc018401b9916 0x9bc16a89da87c3 0x11c417089da88e3 0xe3c1d1864d0b12)))))) (q (q (q (q (q (w 0xf8466880070012 0x53426b84d3086e 0x12640d685110a1e 0x8dc00d815717ca) (w 0x8dc3468220846f 0x6e00d814d035a 0x88648283b31395 0x20943fe81710d49)) (q (w 0x13641b442378fb6 0xbb413280fe86d3 0xc1c0688c7c81ff 0x315c5fb80ff0612) (w 0x5341cc804b10ae 0x3fe0ab8be5086e 0x219c52b81ef1889 0x138c2c586190486))) (q (q (w 0x3fc1c6838f0746 0x2f94247801b029a 0x9b463b40ff82ae 0x596271816510d2) (w 0x21a21b4c36915bd 0xf86324853f18a6 0x311a1b4cbe506d2 0xda4525417782ee)) (q (w 0x3fc2c283a30096 0x3fe0ab814d0732 0x73456f84d91011 0xbfc07f447197ca) (w 0x2f941f0847081ff 0x16141d1804b1496 0x10dc0a6839901fe 0x42432e40ff82ae)))) (q (q (q (w 0x17e431681ef0062 0x53442288670f8a 0x10dc5a18c0b17ca 0x123c00d84e302ae) (w 0xbfe07f857d0386 0xdec1bb82e91421 0xf86348824317ee 0xbe412f81ed0541)) (q (w 0x326430d862e8543 0xf84069802d0056 0x123c0a684e305fe 0x15f40e18be509de) (w 0x55c21b8c0b000e 0x219a17fc0ff0036 0xda65f28369039a 0x22243dc8c511875))) (q (q (w 0xe641b4897d107a 0xda60ab82ff029a 0x34c01681d71899 0xe341c783a309c6) (w 0x123c1b4804b000e 0x6c0ab82ff09de 0xda60ae828685ff 0x53407f89dd05fd)) (q (w 0x149432840ff8036 0x18c41bd811f1072 0xc42ff846908d6 0x5845fb8243031e) (w 0x15cc2ba83010012 0x2f9424f82a109ca 0x55c21b8759029a 0x6c27180cf01fe))))) (q (q (q (q (w 0x1dcc4174161891e 0x190431f8c3d189e 0xa8656f818f9992 0x584150838f0e01) (w 0x2f941cc84e301a2 0x123c07f801b02ae 0x58426c816482c3 0x6c0a6848f17ca)) (q (w 0xb14430416182ae 0x31a4056832515ea 0xe8c0c785750032 0x4241cc8499093e) (w 0x3a45d7800701a6 0x10dc24a838d09c6 0x7bc0f58804815b 0x424056886718e2))) (q (q (w 0x138c07480d3004e 0x12c0038495071a 0x55c21b814d02c2 0x138a056c0ff0036) (w 0x12540b0c031019e 0x63e067803082cb 0x7fa150c48f02c1 0x2c0c137815d064a)) (q (w 0xe8c326858d047e 0x138c0618111004e 0x2424a803103ba 0x10dc150804b000e) (w 0x18445718bc502ae 0x1a2458485590abe 0x3fc00d80ad1436 0x14ac2fd404b829a)))) (q (q (q (w 0x7fc2e98229105e 0xbec1828c75192e 0xc744f0845917aa 0x1d642bc85710732) (w 0x138c1d4800917ca 0x2d0c32681c30036 0x55c21b848f0aee 0x62a056c0ff0096)) (q (w 0x15c42bc85770c2e 0x7bc0f5865c8317 0x2f940a6818b10ce 0xb45a180090eb2) (w 0x1c06981090056 0x138c0568baf0752 0x13bc24781c30036 0x12c2bb8157086e))) (q (q (w 0x6c0a689dd01fe 0xb743c3401b8096 0xc3410e81d88097 0x103c01840ad919e) (w 0x55e4348be4829b 0x1284254806b0985 0xa861dd800a8317 0x2f942548b0b0941)) (q (w 0x55c43a42ff891e 0x268441a430581a2 0x1024013431d905e 0x125426f84dd0192) (w 0xe3e5f284a8871b 0xe5c2d5846503ad 0x2d2a0ebc495082a 0xecc40c43bb84da))))))) (q (q (q (q (q (q (w 0x11662878bbe87c3 0x305a238cbe51259 0x7c418344d384ca 0x75400545258636) (w 0x13843258495061a 0x11d42904559968a 0xc341dd8bca8a43 0x2fdc2ac85a3082a)) (q (w 0x15665fb84d28777 0x2aaa0cdc16f0335 0x1b41c745a380ae 0xa4c3c5438f891e) (w 0x8bc31242938766 0x17ee247883e8bf3 0x2a300c5330aa1 0x12f42fd462d810a))) (q (q (w 0x1a963c087bc8c5f 0x1dce4158a9d0c3d 0xa9a3c0c0670e2d 0xe1c442478b981a) (w 0xbc612d82f11556 0x1f6e12e82c50549 0xcdc25682f10e99 0x5c40b780290e3a)) (q (w 0x179c083844f0efa 0x22bc4a8895915e2 0x19443d587a310ee 0x1f7c4d6891712fa) (w 0xcde22583fe85e3 0x2e22178c2f1104d 0x263c07f444f83da 0xbc441740ff8732)))) (q (q (q (w 0x12b60e6802685e3 0x1d6a2f3c4290a89 0x77c2e2471d8a7a 0xc1c06484ac8eb7) (w 0xc8412f84ad8612 0x110e22185508ff7 0x11f41d384ed0879 0x1d6a23ec5c7081a)) (q (w 0x47c01388970846 0x1d5457a8a7b028a 0x2a5c12e82c518b6 0xca43fd880f153e) (w 0x22bc3b288f70cea 0x1e943d187ad11ae 0x108e32883250b1e 0x192413686e30b55))) (q (q (w 0x11f45fb84ad1426 0x19d42e9832918d2 0x19443d188af0ce2 0xbc423e84fb0846) (w 0x108e413861d0b16 0x123c1c7806d18c5 0x3241dd46e397ca 0x1f9454287d28777)) (q (w 0x2f942da85290776 0x1d562c586e3025a 0x4b43aa83bb100d 0x17245168be50dc6) (w 0x162c178847d0846 0xeee5f28c0285e3 0x108e2f783b70aa1 0x173223ec26d0609))))) (q (q (q (q (w 0x11c22c5c53f04d6 0x20e22e6c0cf10d2 0x5740ff42f185e2 0xc7c12081cd0eab) (w 0xc145dd80308eb7 0x105438f430584da 0x25ac53847d38a7a 0x1f9629e8415072e)) (q (w 0x12822e4c5c90eb5 0x2fdc256475b891e 0x2062256c2650672 0x31123fdc2f10b02) (w 0x10f42d782fd0c62 0xbf62e3840d17ae 0x2fdc1ba80a50e2d 0xbf43ad84c305ca))) (q (q (w 0xbf62478581048a 0x1f9406484ef09c1 0xbf2318c48f082a 0x344136886917ca) (w 0x174c194858b0016 0x3fc31886710cea 0x1e943d588d710ee 0xbc441385290ca2)) (q (w 0x2c0217ec8df09f6 0x2814476807102ce 0x19d41948a9f0766 0x194441387ab10ee) (w 0xbf43fd84fb05e2 0x99c5c142fd91be 0x186417e88388c63 0x3382178c2f10b02)))) (q (q (q (w 0x5740d742fd92fe 0x714183461985b2 0x1f9612686ac8eb7 0xc3210ec21d0611) (w 0x12f459b47fb84d6 0xbc6178883c8ffb 0x2722402c2b5127d 0x268c41348258bba)) (q (w 0x209c62888249057 0x20e432882f1106a 0x29f437c85f885e3 0x22645f245f98052) (w 0x20fe38f83ba904b 0x2592178c2f11079 0x21e440248458a52 0x21862478b8690af))) (q (q (w 0x285a442c4bd0941 0x4e40c8488989f6 0x24f435848978436 0x283c10286209157) (w 0x81643b89c30bc2 0x1c722f0c06910c1 0x1444342471d892a 0x1b8c01348618692)) (q (w 0xe3e010838e8dc7 0x23461a8858b0015 0x55a46fc2e506f9 0xca442b415789ae) (w 0x215e48f86851002 0x2b8a48dc68f13e1 0x1164018493d867e 0x250e3028680927f)))))) (q (q (q (q (q (w 0x1a3c1a48347127d 0xbc43478ccf05e2 0x20fe209883e927f 0x304a4a8c26d02ad) (w 0x1c5a4abc31919b2 0x31aa4acc92d18d6 0x259649687170226 0x2a4b5c42f09c5)) (q (w 0x6ba23ec35308fa 0x16bc2538a2307d2 0x129a4c7c48f0036 0x7ec0d783e907ce) (w 0xd740c88285131e 0x8fc344834506c2 0x274463580d3000a 0x215427184ef17ca))) (q (q (w 0xb42c28587091e 0x104c178860d005e 0x4dc0ff43e7927e 0x138c0a685410282) (w 0xd744b287b717ca 0xfa64bf848f06ca 0x1a244c7c4611761 0xbc016897f07d2)) (q (w 0x2ef42ca43e9891e 0x20bc5a985d5028a 0x31d42e58be5106a 0x19443d2877d12ca) (w 0x25f41b2835d104e 0x13bc4e8864c9323 0x1a2423084dd09c6 0xbc424783e91322)))) (q (q (q (w 0xf9c2e5801b005a 0x310441a43e7927e 0x25e6009897887d3 0x138a37ac6f50c4d) (w 0x42c08482a70e8e 0x2e8a084c2cd06ea 0x1d1e344810b868e 0x26461668ccb0549)) (q (w 0xe7c02c81551699 0x2dc37287230082 0x21342fc86bb091a 0x94c0b9817510f2) (w 0x270c5068a0f0f46 0x14a42a883b5076e 0x10632887ab10ee 0x26440fe81ef10cd))) (q (q (w 0x3e402088010212 0x183c507803102ce 0x77c11f87470ba6 0x123c1e5819317ca) (w 0x1eac43b880f106a 0x16608588270ca2 0x9c40081df0081 0x59c07c80c31322)) (q (w 0x174c3078a0f0062 0x24b426e840d0d12 0x21dc085805916aa 0x209c40786510f56) (w 0x161c0c982f1106a 0xf9c49f85850796 0x44c3444059891e 0x4261a48688816f))))) (q (q (q (q (w 0x11043bc873907fd 0x270c2c9861f141a 0x19443d287ab0efa 0x31d41e584c51992) (w 0x20bc2ea882f106a 0x25f42c28835104e 0x32ca02cc93f00b2 0x45c059415585b2)) (q (w 0x19fc1784173821a 0xe0c39e41ef80b2 0x164c2ca8a0d07fe 0x1e943d5877d1386) (w 0x34c32880331992 0x20bc27184dd01d2 0x10fc306846118ea 0x203c41a84c5005a))) (q (q (w 0x306a1c1c5d3091e 0x2eb2112c683044a 0x1aec2e18723073e 0x18bc3e540418082) (w 0x26e440282bb0fe2 0x21e40ba80410656 0x283c2a883b7076a 0x21dc42f80ff141a)) (q (w 0x1eac3d188d71386 0x209c29483cb0f4a 0x894400865104a6 0xbc40f785d30706) (w 0x1642c381930b0a 0x14a4407893f106a 0xd143444041904e 0x7be209871e80b3)))) (q (q (q (w 0x1852112c53114c5 0x179a195c02d0056 0x34c2714383884a 0xf9e0168007081e) (w 0x105a220c023082d 0x10441c458588c2 0x137438a84e28083 0x17e615887ee8bcf)) (q (w 0xaec1be81270f95 0x21dc3d58657055e 0x180c48180310216 0x18145d146e58ba6) (w 0x1c5634184590cfe 0x1fc239ec0410d16 0x2a5c1ce86ed05de 0x19e41e7846d0652))) (q (q (w 0x1cbc03887bd001e 0x88443b87cb0df6 0xecc4818a8d0202 0x1f7c64f8c5111f6) (w 0x203c41e882f1032 0x1044be857f0afa 0x10434888270e7a 0x2cbc29e8aa28443)) (q (w 0x145c12e8cc50c9a 0x26144a442ef8596 0x12fc05a43cf921e 0x200205ac06b05c6) (w 0x1f7c09682ef079e 0x206424783b30a52 0x242c2bf857d101e 0x2b121e7c2210082)))))))) (q (q (q (q (q (q (q (w 0x1f343bd82b700f2 0x2d44d4825302e2 0x1e9c3f082ef1006 0x206c408848f0766) (w 0x15f42bf8019079e 0xf3e11080411216 0x1eec15b870b162d 0x2d4419682530f8e)) (q (w 0x4b417787f9016a 0x1f5c414848f09f6 0x88448583cf100e 0x1042be857f0032) (w 0xcb602a8c7e8443 0x2e921e7c68d123d 0x2a8c3c346798d1a 0xca465b86de8df7))) (q (q (w 0x1cf644d86ed02ce 0x19c5f2815d18fd 0x160c180800b0f02 0x123c28b82ef14aa) (w 0x31343a3c25d0596 0xd0c0c687668f4f 0x22c3e3c25d0056 0x1e5c2768c6d165e)) (q (w 0x2ff431784a1094e 0x172c00d87a70976 0x974165848f0e8e 0x2e9c3068c1a8e8f) (w 0x2a3d3c6830cfe 0x196c25387d780ce 0x29542c183010f4e 0x974247851705de)))) (q (q (q (w 0x30742f386ec8f4f 0x97432683e7072a 0xd5c035808a8ddb 0x4dc44d876718fe) (w 0xe3c3768541027a 0x1e9c2e5897f0036 0x123c11087470c9a 0x4de12e80410596)) (q (w 0x7dc1abca1106e9 0x75c13e827f09c6 0x14f452a8863082a 0x12845f285170016) (w 0x18bc24784a700ce 0x88402085890976 0x7ec4cc8c9a83af 0xe9c1d185d103fa))) (q (q (w 0x162424781d70036 0x313c11b41d78442 0x6ac2ea883083ef 0x6ac3ae85508357) (w 0x1edc32e822903ee 0xeac1c884e31422 0x2c1f3848107da 0x25f409b8325149a)) (q (w 0x18bc00a838f18ea 0x129c03384a109da 0x12ec0eb85cb0036 0x10424782210b12) (w 0x12ec46c804105ba 0x4de02082210b12 0x6ae38e83e7078d 0x98c033836917c9))))) (q (q (q (q (w 0x6ac64d81d78f02 0x160c170848f071e 0x127c44c41ab8082 0x6c26e83a50ba2) (w 0x6ac0fbc1c30602 0xb842c1848f0442 0x160c1108c4d0082 0x7da0d5c041026e)) (q (w 0x126c14541f7891e 0x2f940ae89db064a 0x6ac02082e109da 0x196c3414237826e) (w 0x7dc11b84a112ca 0x4dc2c182e10356 0x4de24780410442 0x20f20d5c43b0ba1))) (q (q (w 0x23c20fbc8350bba 0x206441e83b30dd6 0xda61108237906a 0x26e21d2c041079e) (w 0x235c38885450736 0xacc29487750ef6 0xd643e58329087e 0x1a0c33f8c751742)) (q (w 0x20643468679171a 0x1fc412683a51002 0x8840208369101e 0x1dd46494359826e) (w 0xac433c8997105e 0x14a412683cf1002 0x20d43ef87f105ee 0x12ec2c18c69101e)))) (q (q (q (w 0x123c09b822106b2 0x138a020c8270082 0x4de00384970b0a 0xbac3344221932a) (w 0x1f1458285b086b3 0xe6e246894a86d3 0xe9631e8a3d08fd 0x35a1e3c2e51739)) (q (w 0xbec65d40d783fa 0xfb620d83fe85f7 0xcda1ffc02f179d 0x14fc53943378836) (w 0x16c62478bd68a8b 0x2faa31ec53b12b9 0x46c1b146eb8926 0x186611f861886c7))) (q (q (w 0x1782376c60f11a1 0x245ed45e189de 0x9d613582748e8f 0x334a3aec11b1289) (w 0x323c1504767893e 0x1e9e13889628543 0x31723e2c02b1849 0x97c05647e18a76)) (q (w 0x1c865118720815b 0x1282182c0d10609 0x46c3e247ef9676 0x1c8639081628f8b) (w 0x250a3f7c48f0fdd 0x18d23fcc3470d16 0x1c5221ac63b086a 0x14f45ab46358d1e)))))) (q (q (q (q (q (w 0xca42e9858a8e2b 0xe7a402c6750ce2 0x240c2a88a0d076a 0x10542d945518a52) (w 0x183c0e986ed0a7a 0x201e20a81648ddb 0xd66260858306b1 0xac288880708f9)) (q (w 0x201e0678a1d0983 0x1bb413680d115a9 0x201e1a988068ddb 0x1522408c97f0d99) (w 0x241441748298702 0x18061da86009063 0x762431c2650549 0x324056486790d2))) (q (q (w 0x11f2056c321004e 0x6ac441447d8a22 0x201c01848798ba2 0x18404180529107) (w 0xe361c6800a8107 0x1a2c4fa48d190ea 0x19de194867691e3 0x4aa460c6911181)) (q (w 0xdf447dc37701da 0x1c364e1870c9207 0x2416132834b1755 0x242e2718bb509bd) (w 0xfcc1f884330901 0x6560ca86b287e3 0x6da10ec21d0619 0x10ce11d83f382fa)))) (q (q (q (w 0x1f7c40081711891 0x842e84943904e 0xd0448149458046 0xcfc3414341847a) (w 0x252e00b81b89207 0xe324aec2e71765 0xe3643a81cf038a 0x228a4b1c1fb02c5)) (q (w 0x102421e48a384da 0x15a4232856a9323 0x118422e8566932b 0x15ac5cd85669343) (w 0x61409c8ce89347 0x14d43f841858ad2 0x14d641a88010fbe 0x15a2427c3c1109d))) (q (q (w 0x224e4d188dd1126 0x34443a896b12c1 0x2c20a879a92c3 0x86410a85688f37) (w 0x219e433830e92d7 0x26a626d84091011 0x219a493c9270061 0x26b6015800b04da)) (q (w 0x229a2cdc6a50b35 0xf042b346a58d22 0xd445e243c18c22 0x2c1de8a4e914f) (w 0x184c0c249b98c26 0x14ec135803118f6 0x7e171801e830b 0xc41e1861314e9))))) (q (q (q (q (w 0x3a41f349c98012 0x268a4e5c4e309ba 0x268a4ecc9a10722 0x182c59449dd8786) (w 0x1a342888b268c17 0x1fe63fc803093e3 0xadc03c8b8f1291 0x2a424a4c3b302e2)) (q (w 0x1fe24f9c34505a2 0x11664f8868d08b2 0xe8c25d88d901e5 0x1a0c2798bd1171a) (w 0x1a3401883470016 0x123c22c89f1171a 0xdf40768a768ff3 0xd1c4ae82390d06))) (q (q (w 0xaaa4aec2e70d1a 0xd14168868114a6 0xaae4f8868d079e 0x25241d9863f1281) (w 0x1fe44f78030879f 0x27c45c6868d0556 0x103c4f28bb08ff3 0x123c3fc850f0016)) (q (w 0x143c462440f93e2 0x23164f780310ff3 0x12a425380ef136d 0x27d62e5801a936f) (w 0x2f424dbc48f136e 0x283e4db86630976 0xd1c27986810432 0x11645c680311216)))) (q (q (q (w 0x231402386cd000e 0x27c4207864d009e 0x4da518c48f0d1a 0x143c4c9867f09da) (w 0x103c02788c51462 0x123c32689f10d1a 0xc42878ba8809f 0x3ac037440f93de)) (q (w 0x1a042798219141e 0x11645c683470d06 0x19341308267000a 0x27c4027840f091e) (w 0x263c33f40eb8d1a 0x3ac018850f081f 0x1934027800504d6 0x13e4f8868d091e))) (q (q (w 0x153c4db40eb8f62 0x2d3c5e884bb07e2 0x1a0400a84f30432 0xc41a3895d0d06) (w 0x27c45c6868d0556 0x3ae075804f08b2 0x3ac28789e5081d 0x3ae4f8868d091e)) (q (w 0x1a3401889ef12fd 0x3ae075804f13e2 0x206440089490f95 0xb9c25d88270fbe) (w 0x22f445d86630fea 0x143c4f2891f0082 0x1a34027852701d6 0x27c4018404f971a))))))) (q (q (q (q (q (q (w 0x3ae346804f164a 0x13c075850f11c5 0x32ac38b404f8d1a 0x2c6418540eb891e) (w 0xc2e588801a8557 0x32a403783950881 0x1cda037c48f0952 0x1e6424d86490a7a)) (q (w 0x19a2207c48f09ae 0x12fc17185fb0036 0x2cdc03582e3104a 0x129a171c4bf091e) (w 0x8cc113444180c6 0x3443fc4459838e 0x1bb423e800b0062 0x130601684c08a9f))) (q (q (w 0x14f4287860d107d 0x1bb4247854f0062 0x14f462944c18982 0x1834209883f09c6) (w 0x2eb22a7c48f0a1e 0x14f400545fb8b6a 0x1284253879900c6 0x21fc1f84663891e)) (q (w 0x1ec61338c4287e3 0x19323fcc5fd110d 0x1a2c20f48258a72 0x21fe1c88a4e883f) (w 0xbe418f81ed0619 0x6c4d1488784be 0x22f62768b430b96 0xf0629c83c102c9)))) (q (q (q (w 0x2316287851113b9 0x105c4858023175d 0x7145cf495d8bce 0x2f9427684d71012) (w 0xbec1ba497f867e 0x2764326896b09c2 0x18c5cf800b0a72 0x128426180a9014a)) (q (w 0x13c24785110e2e 0x143c2888185014b 0x9da054c97f067e 0x273217dc7f105ee) (w 0x130c079496b824e 0xe443a3897f92d6 0x242c271886903d6 0xc6c01880cf1012))) (q (q (w 0x25844538be509da 0x2a402789e90c22 0x137a3a3c33f091e 0x18444538747031e) (w 0x1d1e054848f13d2 0xcfc3a3818f10a5 0x2a445389e90c22 0x18442e680308e8f)) (q (w 0x229c570834f04ca 0x339a054c0a90e8e 0x32844d18539117a 0x143c2888ab5030a) (w 0x70c1e041858152 0x16c2180c8a70602 0x293c5a1800b01a2 0x249c65085fd1346))))) (q (q (q (q (w 0xc042878511030a 0x2a624780a90386 0x2f9427684d710e5 0x8e40fa8026830b) (w 0x3242e5843d17ee 0x14e43f4839109c2 0x2a42c6861314ce 0x13c2478351030a)) (q (w 0x3ac5a384a083eb 0x6140fa800b01a2 0x143c4e4848f06a2 0x3ae5cf804f0a22) (w 0x3ac652830b1101 0x143c054804f0b1a 0x2fdc11f897e81d7 0x33c433847104be))) (q (q (w 0x594018840906a6 0x1c0048539109e 0x3ac453804f091e 0x18440c7890a82cb) (w 0x229c247816513d2 0x2a4027858d01d6 0x2c4a075c0a913ea 0x2a0b2c0eb06c6)) (q (w 0xc20c7c35112a2 0x221a0fac539109e 0x59449e430180ce 0x286a054c0a901d6) (w 0x1bb45cf883f18f2 0x2a605485370c0e 0x76c075c3470545 0x34c583802101c6)))) (q (q (q (w 0xf0c1c8800709c2 0x2724247858d0fd2 0x13c309850f0a22 0x2d1c38b40d38152) (w 0x14e418587ef0016 0x2724054804f01a6 0x1942069c50f0a22 0xc2071c5b7161e)) (q (w 0x34e287851101a6 0x20e441a898d1031 0x34c0edc4e502cb 0x1fc2069c04f09e6) (w 0x235c41787df0cd6 0x312c41c86510f4a 0x62c2b4817f18ea 0x268c5cf838b1122))) (q (q (w 0x1444287848f118a 0x20e2151c0d3009e 0x237405283991902 0xf0c5cf86130ada) (w 0x14444e482a30a72 0x76c069804f0a1e 0x2c92052c04f09e6 0x2e7c05280d38d1e)) (q (w 0x76e1a38bc4814b 0x270c3b9852b0b25 0xa8e3d287ab0efa 0x1a22185cc7518b2) (w 0x2a418585d312ca 0x13740e183f7009e 0x20ba1b1c48f014a 0x19321e0c8351662)))))) (q (q (q (q (q (w 0x138c23489d10ab6 0x11a624784ef0062 0x13f423a85db0de9 0x270c41a8819105e) (w 0x316463a87ab0546 0xc421f846907ee 0x16340c986890692 0x13b42428be503be)) (q (w 0x76c05484e502ca 0x59602780a506c6 0x270c41a89551031 0xa8e41c86510f56) (w 0x13c63a81650ba6 0x7fa0b2c0a513ce 0x68611f83750342 0x1a242e985fd0615))) (q (q (w 0x13741fb81c312ca 0x13c05280a9091e 0x5141f488388617 0x141b1c1dd03fe) (w 0x11a62e5848f1762 0x11a44d0853b06c5 0xd741b280310b96 0x19fc02781db0692)) (q (w 0x2a433f868f0d12 0xc2c5f28165014a 0x13c63a82a2814b 0x29605285d30bfa) (w 0x1e6a0b2c3a11345 0xf0c00384150072 0x2a4027848f02ca 0x14dc3038799173e)))) (q (q (q (w 0x143c28889c9014a 0xc201ccb9f01a6 0x137c0ed80a98226 0x34e50d848f10aa) (w 0x2f940f781db1745 0x5963038a1b0a6e 0xe6052803901a6 0x1f7a052c0cd1215)) (q (w 0x1a5a069c7f1150a 0x1a5c41c41ef92fa 0xe442c88388547 0x31ec183430b809e) (w 0x73e1358031039e 0x9040dc81fb0c6d 0x1a3c11e843484d7 0x8f649f80310c0a))) (q (q (w 0x14442878039009e 0x2db4328430b8616 0xe8601c885886c7 0x1a3c19f8c070d09) (w 0x123c18584df019e 0x270440c43c38742 0x156e347868288d3 0x137c2ad811312b1)) (q (w 0xf0c0e1848f0616 0xe84247830b09ba 0x209c41888188227 0x216419f855a8387) (w 0x15521e1c0390616 0x217c21f848b10ae 0x1e8c21a874d10ee 0x196437287a50f56))))) (q (q (q (q (w 0x1fc41d98531056a 0x209c40c882f1002 0x1fd4347891f0d0e 0xe843478243123e) (w 0xe4185804117ca 0x25c21d0c1130786 0x5740dc443f88d6 0x11545d842418482)) (q (w 0x1a3c31d843510c2 0x1eac43b81c2886b 0xd241bb82af0caa 0x10d42e986030062) (w 0x90c1d281fb1962 0x123c42c86870d1e 0xe4185804117ca 0x44c27683250786))) (q (q (w 0x44e02788390742 0x209a05bc32b016d 0x111c02e41c38072 0x90e376803080bb) (w 0x148c07d80971361 0x111c23a85df07a2 0x20d41d683b3140a 0x1eac43b87351032)) (q (w 0x1eb43b287a30e7e 0x8040e184f30ca2 0x8f4288850f0062 0x13c01c85110a1e) (w 0x1a2204bc04f1072 0x44c11ec60f068e 0x284c260430b812e 0x44c1dd833f0636)))) (q (q (q (w 0x121451b43a1812e 0x104c4e584ed078a 0x44c01c848f10aa 0x4240184039812e) (w 0xe404b830b0213 0x21dc23440398742 0x174c0e186510f56 0x123c0a340398072)) (q (w 0x104c447854e828f 0x33427141c38c1a 0xaec37f84f88617 0x17dc4ea43a180f2) (w 0xe608980970072 0x1b540338b051241 0x104c4e5800b0b5e 0x25e04c848f005e))) (q (q (w 0x1bb4089c1c31105 0xeee11e8030875b 0xe602780391071 0xf0e5a281cf0015) (w 0x26a21e2c57b0361 0x14e42b783970436 0x10d624783a3077a 0x15443d864101a5)) (q (w 0x86c63a879f0946 0x149c06944558f9e 0x34a22acc7508aa 0xf1422a87eb0a56) (w 0x84c188836b13f2 0x344451821d0436 0x1c8466d800b04da 0x31d42478025074e))))))))) (q (q (q (q (q (q (q (q (w 0x105c5fb83c2843b 0x13c3408435043a 0xd44288850f0072 0x12845858716843b) (w 0xbf417f426d891e 0xe9c0128023091e 0x20ba17fc21d0072 0xfdc0dd877d0b32)) (q (w 0x194427088090f4a 0xd44247826d0192 0x2c1d1897d18ea 0x143c2888bf7039e) (w 0x123c17f82fd0072 0x1c4c326421d843a 0x209c2ea80e285fb 0x11ac41780e3906a))) (q (q (w 0xbf442984db087a 0x172c1a883a70f02 0xbf6247803904be 0x73c18381c50159) (w 0x87412f82fd0642 0xc4288850f06a2 0x9b2056c5110a1e 0x271a0e2c023074e)) (q (w 0x541f7421d9576 0x2a6c13742fd8b0e 0x2410e82fd0c9a 0x1bc52984170722) (w 0x128438b84bd1952 0x1204056804f091e 0x1be2878039038a 0x1bc0e2c3991901)))) (q (q (q (w 0xfa460f87f080df 0xe141cf8723043b 0x194464087a50e9a 0xd1c41187f505ff) (w 0x257c1e5864d0a4e 0x11c02184170832 0x143c24787171952 0xe40198007000a)) (q (w 0x1be056806f038a 0xbfa190c3bd072d 0x20d4071848d08e6 0x19443d2874d105e) (w 0x108428d40e392fa 0x320417f836b884a 0xbfe32887ad0eca 0x5fc4dc853b0ad1))) (q (q (w 0xe4453243858af6 0x7fc20486e28787 0x85410d800b1372 0x1e7c130827f0502) (w 0x123c1c287130c9a 0xdd210ac039009e 0xa0413e82330606 0x1024326802704fe)) (q (w 0x16a213ec48f072a 0x8e400585a704c2 0xbf41a3848f04fa 0x4ac21582150786) (w 0x128438b838f1952 0x1bc3fe80ad0a22 0x172c027848f0072 0xa2455f8b6e842b))))) (q (q (q (q (w 0x30ac0058b0704c2 0x144410a83a30ece 0x31d4247803900de 0x7143c040ad815a) (w 0x143c018806f015a 0xd440c2406f8a22 0x61663a86a2815b 0x8563d588770639)) (q (w 0x38a13ec7130641 0x38e40787f1049a 0xf2c07183850d45 0x1c4c492427f98ea) (w 0xe4056827e8607 0x1444287803100de 0x15a429382fe84ff 0x1fd4351857b02fe))) (q (q (w 0x1a8a17fcc750796 0x9a40c482a5059a 0xcc63a82ff06aa 0xc40c783cb01c6) (w 0xe413f8005000e 0x1bc287851109e6 0x9f4394864c8067 0x48c0ca418f8e26)) (q (w 0x1b7c28f836b0c42 0x20d43e58c5f0baa 0x1d94413882f07d2 0x1eb446b89c310ee) (w 0x63c32887a50f56 0x13cc01c848f0c5e 0x2f940ef84d509ca 0x1bc100803318ea)))) (q (q (q (w 0x65615788f48247 0x2c130815b050e 0x48c1cc83a30ece 0x2b40198be50072) (w 0x2b2466a40ad80de 0xe640ca412386aa 0x48c534862f0dc2 0x14131806700a6)) (q (w 0x13b401c848f015a 0xc4019806f09ae 0xaaa019c5110a1e 0x128438b84bd152a) (w 0x87c01c867d091e 0x1df41e0406f8066 0xf2c03780e2815b 0x1be01986130072))) (q (q (w 0x2c0718bf7039d 0xf2c03783a3074e 0x184c01c85110a1e 0x228c071406f8066) (w 0xe433e83cb00de 0x1be019821f0c26 0x38c26b84ed1011 0xe433e806f0796)) (q (w 0x1be0198613043e 0xf0c17e82d906f9 0x1c5c4ab8ca90856 0x4ac10c867d091e) (w 0x184c288838f0c5e 0x13c01c80330cf6 0xedc554412b80de 0x20d43e585510a3e)))))) (q (q (q (q (q (w 0x13944138c61042a 0x270c43b87650256 0x19443d287ab0f5a 0xe42e984f30c5e) (w 0x1bc01986130402 0x1ce41f64033838a 0xcc018406f8ef2 0x13c41c85110a1e)) (q (w 0xe40e2826c8067 0xcc26f80c910ea 0x229c018412b891e 0x29c0f58374832b) (w 0x29444048bf7024e 0x33c271890b0722 0x1844240819506a6 0x13b45f2848f13d2))) (q (q (w 0xc72053c039097a 0x31d4069882712f2 0xad4452419592fa 0x6563f88801032a) (w 0x13b425e802f0902 0x202a100c0390256 0x80402c82650446 0xcc09580a706a2)) (q (w 0x11ac15a87b28403 0x1fc463a81951002 0x20d4413882f0baa 0x18542328c0e832b) (w 0x34c009819500b2 0xcc25e897d18ea 0x129c05382010072 0xcc01c848f097a)))) (q (q (q (w 0x6ec2cb40a78256 0x138c3be880907ee 0x19441a980cf0f4a 0x13b4247882f0062) (w 0x18442e988a718ea 0x656019812b13d2 0x1aec24680570135 0xe041cf8723043a)) (q (w 0x21dc39f86d9063a 0x1eb40ba846f08e6 0x1ecc58e87ab0f46 0x175404789351862) (w 0x1fc43e588271002 0xf2c63a882f106a 0x26e05381950072 0xab45a481c90319))) (q (q (w 0x2fdc04584510f12 0xd3c408832b0c9a 0x65404d805904ca 0x2f94019848f014e) (w 0x58204dc12b09da 0x229c4f48b090c22 0x26c1cc81ef091e 0x21a204dcc750066)) (q (w 0x20e2053c353019e 0xc204dc04f0136 0x14e44f4847d0c22 0x123c453864d0a76) (w 0xc640e7412b84be 0x1c5c336840511a2 0x123c26f80cf09ba 0x5d61c68adc82c3))))) (q (q (q (q (w 0x5340cac58513d1 0x584012831f02ea 0x123c26e84df019e 0x536019809b04be) (w 0xbf20b0c3510eb5 0xe4c4f4845b0fda 0x18bc01882a10016 0x13c019812b0072)) (q (w 0xc7c0b080a709da 0x26c12f814d17ca 0xc7c0e48bf2814f 0x344180412b84be) (w 0x2f94276812b014e 0x1372053c09b029a 0xe9c1d1848f032a 0x2dbc17c40d18072))) (q (q (w 0xe9c63a80d1093e 0x2afc0198039014e 0x20e4247809b04be 0x22140a3409b809e) (w 0xb9452240a7891e 0xe401980a681a3 0xf1c1ef80f28257 0x15ec11f813f0ad6)) (q (w 0x9bc09a813b030a 0x193419086831996 0x2f9424787130f6e 0xe4019809b0b96) (w 0xfa209ac12b09b2 0xd941ae81ff028a 0x77430888e30d12 0x4d400280cd0062)))) (q (q (q (w 0x76c04d85cb17ca 0x245a09ac12b0066 0x51e2e9813f815a 0x14e4326826f00b2) (w 0x138c1fb809b0016 0x536019848f026a 0x105c2c2845d0fc1 0x68c0ff41618012)) (q (w 0xd941ae83bf0af6 0x19fc344845d030a 0x5340038137082e 0x13b45f2816103ba) (w 0x4ac0ed809b0b96 0x4d4271842b0072 0x38a095c033091e 0x4ac04d80390796))) (q (q (w 0x11741c8890a81c7 0x13c07188388257 0x38e0278839038a 0x25941fb81470d11) (w 0x26c019848f09ba 0x2c0eb8796826b 0xd841ae81f5149a 0x123c33f86890692)) (q (w 0x3340c7414783b6 0xdcc3aa414d89c6 0x23432a811d0f82 0x2b409b81dd0f4a) (w 0x5341fb84d902c2 0xc419183490d06 0x13b40a385d30c22 0x123c0ed813517ca))))))) (q (q (q (q (q (q (w 0x38c01c862f0066 0x209a056c5cb0136 0x4d64178835044a 0x123c26f80b712b1) (w 0x1eba05bc09b0066 0xc41f3800b0a82 0xd741a38349149a 0x123c33f868906c2)) (q (w 0x2ec41fb813e826f 0x4dc2e9832b0442 0x38c1c78033091e 0x2b405b84ed0136) (w 0x257405482ac815b 0x184429c85631216 0x2a602c848f03b6 0x13b45d883950b09))) (q (q (w 0x2a405b88110656 0x2b402c825d0c9a 0x38c04d8033091e 0xce0278839038a) (w 0x26e288850f0486 0x2c1c2813b0f3d 0x21bc6548047082a 0x13c24784a10e2e)) (q (w 0xcc30385370072 0x8443c8ccc8153 0x2e7c04d80a8815b 0x9b4056800a8153) (w 0x128425e8717152a 0x2e443f140ad891e 0x1f0a05bcc290f86 0x2dc047c08f1782)))) (q (q (q (w 0x59c0d085550622 0x8cc3fa8347044e 0x38e1aa8c20816f 0x217c39f80b7104d) (w 0x19443d587a310ee 0x149c2d080e31072 0x29dc013864d038e 0x2b403280470086)) (q (w 0x144428784f305fa 0xe425084bd009e 0xf0c215840d082a 0x26c24787171952) (w 0x2e7c019860f0152 0x1960be8b748087 0x71c29f826102ed 0x13c17e80310016))) (q (q (w 0x144428780330072 0x103421583c3004e 0x1e0438b8ca9082a 0x2a402187fd071e) (w 0x26c0198039091e 0x1e6429f86628087 0xe425e8b9f0c1e 0x14fc3cc409b8066)) (q (w 0xfaa054c60f081e 0x19453480a901d6 0x192429b8b4f05fa 0x71c637879901ae) (w 0xe40778b9f0c1e 0x13545f285110066 0x143c02184ed0902 0x10e021809b009e))))) (q (q (q (q (w 0x326a04dc039014e 0x123c5aa809b0f02 0xca04dc0430066 0x44c01940a7847a) (w 0x21dc47788268153 0x2b641c86510f56 0x2d3c20a871f0ba6 0x12041f583ab0792)) (q (w 0x104c5d840b78082 0x2a405b80e3805a 0xe4027848f097a 0xcc0b284ed17ca) (w 0x2de021809b014e 0xcc02180a70225 0x20041608b7a81d7 0x217c077c7cb0fe2))) (q (q (w 0x42209bc6510f46 0x3ac247803301c6 0x22aa084c043014e 0x20041d08a0d0582) (w 0x20d440787cb0fe2 0x1cfc413813b8fea 0x1e8c37e89c310be 0x4fe32887a50f56)) (q (w 0x2c1c481479072 0x174c05683ab0e3a 0x77c01880f90212 0x13c0b280a717ca) (w 0x10c05b80eb01c6 0x2de04d848f0066 0x21c2075c4bd0881 0x1f2c3f888010582)))) (q (q (q (w 0x1fd432887a310be 0x13c34483291072 0x164084c0330226 0xe405b80eb014e) (w 0x51a0a6c043091e 0x33427185a50d9a 0x174c306803101f2 0x29c0898be503be)) (q (w 0x123c01c80b701d6 0xcc021809b02ca 0x2a205bc14d009e 0x24e2054c0330dda) (w 0x56c0e583eb10da 0x2c1e4853f04c2 0x3ae5f284ef0fa6 0x72c14381a70285))) (q (q (w 0x2c0ae853f04c2 0x44e38e83ef05fa 0x44a056c3ab0159 0x174c05683eb0936) (w 0x104071848101d6 0x2f94027848f0152 0x10c04d816509da 0xe405b862f0066)) (q (w 0x1bb40e183048153 0x35c5ee40ad891e 0x44e131815481d7 0xf2417e414780ce) (w 0x183404b414d8902 0x2b40758147029a 0x2a4003826300ce 0x13b40b280b70c5e)))))) (q (q (q (q (q (w 0x13c021809b17ca 0xc0a021c0330072 0x2f7c5cf800b07ae 0x26e288850f0c0e) (w 0x16d441c8363104d 0x2e7c307800b199a 0xe8c04d85110a1e 0xcc02183990072)) (q (w 0x1d645ef409b809e 0x181c42a8c831126 0x123c0b28a1b0a6e 0xe41d383a30066) (w 0x26c1dd80328153 0x2662fd8098815b 0x235c29482f70a91 0x2de41387d10f4a))) (q (q (w 0x12f41f880131072 0x11c20a6c0410732 0xf94252415b993a 0x2642e9813a82c3) (w 0x270c42f873f104e 0x1eac3d188d70dfa 0x3e41cc86510f4a 0x2661d3815b03be)) (q (w 0x26c054804f0299 0x2b40058389100e 0xcc01c80430746 0xe2441c8099091e) (w 0x123c05688070016 0x26c05483a30066 0x26602780390086 0x26424781c301c5)))) (q (q (q (w 0x159a04cc0330136 0xa8a04dc3d507c6 0x1e6463785270b6a 0x1784375802709aa) (w 0xc430783a70732 0xcc28780990a22 0x2a602780390086 0x1e64023809b0949)) (q (w 0xe4247853710de 0x143c28880310c1e 0x6cc65c8160808f 0x26e1d383a308b2) (w 0x8e404d8167026d 0x5143f881510fbe 0x3fc1cc8529169a 0x209c46b848f0a52))) (q (q (w 0x31ba04dc6510f4a 0x26c2da8be509aa 0x183c002834706c6 0x2a40238839104e) (w 0x2642888031009e 0xe6401c80330a1e 0xbdc5a640478086 0x9a436680650a4e)) (q (w 0xe640278839008e 0x26428880310086 0x1d642b740478a1e 0x215464188dd1126) (w 0x59450d85370c0e 0xe41d38033091e 0x26e02380a680cb 0xc405784130bcd))))) (q (q (q (q (w 0x19fc1a4836106ce 0x123c25e80630d12 0x42401983ad0072 0x29e04d80470132) (w 0xfc405b8013027d 0x56c26f81df0932 0x183401880f9019a 0xe9c24780a70ba6)) (q (w 0x2641d688390082 0x1941cc80390066 0x26c0278043008e 0x16941858030809f) (w 0x13c02c86cd0c1a 0x264019848f0136 0x123c64d4047808e 0xe402183a3008e))) (q (q (w 0x3ac540404f8066 0x266202ccbe509aa 0x2a0404cc1fd03f6 0x14c26d80c7004e) (w 0x48c02c86eb14d2 0x98c03380310c1e 0x143c288804f000a 0x10c1d38033091e)) (q (w 0x1742029c0470072 0x14c11e40598132 0x25c5f240998066 0x25e0188a430c1a) (w 0x12641f881470029 0xb406684df0106 0x10402c8099012e 0x1940278263075a)))) (q (q (q (w 0x10c1d3804700a6 0x560198039091e 0xab2019cb9f1236 0xe61aa818304ce) (w 0x24fa020c21b060d 0x4ac27140438ae6 0xcc31a8014808f 0xce2bd8ada802b)) (q (w 0xc940fe80ed064d 0x13e1bb837d17ee 0x1e1a029c4fd00fd 0x4c40c840598a76) (w 0x94c5454065878e 0x20e067890a80ff 0x237a04bc6c9096d 0xd3c3414099824e))) (q (q (w 0x3600683d28137 0x29e07e80fb052d 0x2cc2054c1670ad9 0x122456740ad8bae) (w 0xda42938548815f 0x2a2401340b7828a 0x8e40db40c7864a 0x8e41f940cd82fe)) (q (w 0x3ae00a82f081c7 0x1ff404884370225 0x1ac5f18127094e 0x24625e82e51702) (w 0x129c0aa84370ff9 0x12f4172806b17c6 0x1462048c09104ba 0x2c2076c515002a)))))))) (q (q (q (q (q (q (w 0x244172801300d6 0x4c03281b68123 0x12f4048406585ca 0xf1c0bd81628123) (w 0x24412282e5185e 0x12f40b940ff8026 0x7ec0f681f90342 0xf1c018812701fe)) (q (w 0xb940668245185e 0x8fc0b140ff8026 0x3b2084c1b7036a 0x268420b41138232) (w 0x4ae34888d28247 0x2d8a09bc4bf10d5 0x309c013413b8b82 0x20f40fb8670827f))) (q (q (w 0x5362b8889c828f 0x15aa0adc5dd1619 0x16ec179416197b2 0x1f4148870282cb) (w 0x4ae25d812a82e7 0xf3c0bac79516f1 0x5c4158824b00f2 0x122428289bc82ef)) (q (w 0x2bbc28289de82fb 0x1e8c39f80ae82ff 0x6164f182ac8307 0x22a434a80110335) (w 0x1a9c149807900fa 0x14cc2ab82790e7e 0x190414c82950206 0xae43d588770aa6)))) (q (q (q (w 0x463d1885f02e2 0x1a7a0c2c3390309 0x9dc13980dd03d2 0x6462db8814831f) (w 0x19d20cac489099d 0x16ca0cdc6710422 0x227c57741a18dba 0x12bc3c841a3916e)) (q (w 0x69e457885f14ba 0x6ce6548c3909c1 0x1b2a0e1c1eb048d 0x2ffc44541c58a6e) (w 0x273c5bf845f19ba 0x71e29b85ff0d1e 0x2bbc0cd81731091 0x280c2448505116e))) (q (q (w 0x2fdc19e837a82e7 0x30e06184e08393 0x72e24984910015 0x2f8450c41cf82b2) (w 0x1ebc32581d78922 0x6ac2e884390952 0x15d416c88990a6e 0x17442fa8b208357)) (q (w 0x55616c889902aa 0x75e325849303ad 0x75c3058a2f02a9 0x6d20aac5370356) (w 0xe5c1908565002e 0x192c01284311642 0x2462012c5370c16 0x10e41d18027002e))))) (q (q (q (q (w 0xc842ce85668357 0x8fc0dc8017077a 0x2c0d58025004e 0x1ac033853705b2) (w 0xa04130864b00da 0x287c52e402582aa 0x1ffc40685050912 0x75e41d87c9103a)) (q (w 0x13a0c5c64b0315 0x62a086c37f021a 0x1584005871d09e2 0x1ac01380170c32) (w 0x98c130815500da 0x15d42e585790af6 0x76c21d818a83b7 0x18620c5c5790af6))) (q (q (w 0x5542af806b002e 0x15d42e58b1f0f42 0x62c2bd84390752 0x2764314810c82ab) (w 0x5c1de83210ace 0x31c013806b0482 0x2c32582d9064a 0x173c13182610c92)) (q (w 0x55401285cb048a 0x1ac140894a821b 0x10c421d83210952 0xb642e58245021a) (w 0x984324800b0c96 0x4360aa802504c6 0x31c03582810355 0x9408684390b9e)))) (q (q (q (w 0x98413181550016 0xc9409f402585b2 0x2092063c2d914f6 0x43600580250922) (w 0xa14141806702b2 0x5ca09fc02505b2 0x207c41e8a9f1572 0x22bc39f88351002)) (q (w 0x75c32887a50f46 0x5ce60682c682ab 0x19e03384930951 0x62e2ba82450361) (w 0xdb41ad8a2702a9 0x15a42bd8017035e 0x2f34326848f15e6 0x50c0c585cb0b3e))) (q (q (w 0x5ec0ac853b05be 0x4fc18c810d0012 0x10e421d806705b2 0x20ca012c025018e) (w 0x265430b40678bae 0xcf4018410d8ad2 0x159c0d2856e827f 0x181c0d088648287)) (q (w 0xcbc33941558a6e 0x7543fd418b8be2 0x51e0a388268343 0xc2429280e9004d) (w 0x6961a58ad881d3 0xc320d5c2cd1191 0x110c30f41af84be 0x14ec39641d78bbe)))))) (q (q (q (q (w 0xb4c60c41db8012 0xf6c4b1863683bb 0xc411d8433078a 0x6042ba856d17ce) (w 0x9ac0b181b483bf 0x2140ef8457002e 0x3024389853b0ada 0x282431981170ed2)) (q (w 0x1b1a042c1810aea 0x119c0764097812e 0x1a0c340832b03bf 0x27409085a283d3) (w 0x25ca04ec2bd013e 0x48603c82b71376 0x23f20b0c1610acd 0x3a20f6c65111b6))) (q (q (w 0x25d2074c43b01ae 0xac1a041ef80e2 0x7f63468b7c83f3 0x2a2044c0890015) (w 0xac30d40a98756 0x232c49841ff805a 0xebc1e642018766 0x8661fd8bf4842b)) (q (w 0x276210ec60d15d1 0x185c2c2802b0e26 0x1c04091422188c2 0x54204822110fe) (w 0x1c01680a48247 0x7cc0b140a5892e 0x2b420b1c6ef1252 0x3ca110c4bf05d6)))) (q (q (w 0x123c05284e318ee 0x3ce1738ad0814b 0x58e2bc82d502c5 0x2de2084c1db0211) (w 0x4dc4a982b30e1a 0x1f343f9881b1006 0x231a09bc4bb106e 0x4dc417883518a2)) (w 0x59c4608c750452 0x88400b82e70212 0x3cc00a85790976 0x26f))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,224854557343762),(6,1477255999693332548),(8,13909390027611965939753),(10,2089179),(13,129758010237125),(15,1121523314298626201),(18,130307631521961),(20,222656339492894),(25,8781690621113876734121),(26,188022796754963),(28,1148518522038804630),(29,188022796804115),(32,7010609527555859275943),(33,1117025214377189577),(35,8634076146023964139674),(36,106663500800151),(37,9187293798107721253012),(38,15167840403),(39,9445800431013915459760),(41,188021991727135),(44,69823841733316148160954516),(46,7139687983346975076488044985171992),(50,574473698879455158262861996185),(51,9150665994297548857451),(55,405366852450582597),(58,93696436745360302324047897),(63,544992185264070711),(64,103373414390132628451999768),(65,579423041849166354041236054175),(66,596756921559801500884354351273),(68,873798943896756375),(71,819754098429468729),(72,110513066680473),(74,188022797148227),(75,441397848157077526),(76,9445588746436856766617),(77,1153061707239088311),(78,46525069133799827033769418782429855752),(82,4746633558828592016123505893654680),(83,11437233557518980227103),(84,1071984270165729319),(86,1630372891680661578),(87,188022595706905),(90,9187298303356615991432),(91,107603105867361763047284804),(92,27505866598602031528951835),(93,4685936919366223913033),(94,57491017589530227767376192838092308498),(95,188022797180995),(97,8117553796212875059357),(99,112162334195881),(102,8560329682881969725576),(104,7969898756287098986646),(105,810740300024479842),(107,15906611389),(108,58487938586368310209139727872299335705),(113,8560118013149727498376),(116,1067474620473893042),(117,136355080093915),(118,14966964382),(119,11437801079798351470630),(121,136904701575337),(127,72846340961476386118508697),(128,1860047126156525638),(130,115463853326510728799469599),(132,574474001074025583170678997128),(133,17114448063),(134,628946084140271246017618624678),(137,14966964375),(144,38386863129977942421348377),(145,594281949577759689883602411666),(146,12765570287405265166362),(149,16712081609),(150,139650057699387),(154,13356523701934580662346),(155,616564870247948983146330333353),(157,213312839983132),(159,113262516986030),(161,8781690634857772032165),(163,1720514711740268638),(164,2804202359321729925138),(166,136905372786869),(167,193522570068048),(170,77077692010589831262847148),(171,8228243272801384358066),(173,1720444884228038747),(176,70126220951332925597876386),(177,75264155491030419136331912),(178,13577312603837364019241),(185,1040444775902650537),(186,12654718666384012001302),(187,3800358072197092548633),(190,572019281995980873),(191,69826371084310),(193,207264049192985),(194,873801144329355414),(197,1720444883556589615),(199,762604010232545086754993356836),(200,1053952271551668296),(202,1558297154291458074),(205,210015244501039),(208,1058449279075770522),(209,69825095778326),(210,8670811988391068295322),(211,15237582607670458122295),(213,102816619503766),(214,9150648038180068745413),(215,846779546430947482),(217,66499000698575873828389013),(225,1080961229026320552),(226,1085496718383702182),(227,1148550411903099087),(228,9445651802879423676575),(229,1728674),(231,116010624819365),(232,9445818463006825767088),(235,111234383782268798545707087),(237,1044962120566096035),(238,7010586999661312336025),(239,16040845470),(240,11363446580124630523949),(241,1004406083547447455),(243,10920747242002669969446),(244,9445881515601370595518),(246,544997683627630624),(247,10134429787),(250,69823546702512806597869726),(251,139654083764327),(252,9445818434416838828184),(254,140204444598459),(255,1144045712696983711),(256,3800470683630199971878),(258,1914091971288031279),(259,1720444884227596335),(260,72544183153926438822862956),(262,1720571878760570927),(263,136355146301539),(266,1477224663544832068),(268,32342123319908009335046172),(270,140203773485214),(272,136904701190297),(282,1917027),(283,139654084493415),(314,68311909709049317496742046),(333,11437553315291882373142),(334,824258248618221716),(335,6752323574330410852500),(355,1040435979809628329),(367,815249400431673497),(369,136903895982233),(375,75264303276668684913254568),(377,13577312604387119833129),(378,1720568580225597519),(379,12080971813),(380,918837140468826260),(381,11364005089700745723924),(393,855785096552505507),(394,124826276812127627878146073),(400,69823804956933137469309123),(402,13691756725),(406,828762948898160661),(408,210015244214303),(409,115463853326510728799469615),(411,1486240109874995269),(422,113262516986039),(427,7010609525906457452696),(428,136902687924377),(433,66527702081604),(436,8707921672961711882405),(437,193520355352645),(449,195719647174733),(452,129206710624419),(461,26106028066),(466,77380144848956864285180080),(472,1720444884228071486),(496,13422616647),(511,932356736383549611),(513,589327771199949475862355165379),(526,93696436758871651297673241),(527,1148554810352263352),(529,1612358492500017231),(534,71032767728592055201939643),(537,72846340749794557503545480),(543,8892393620595224207441),(546,1657386792527847503),(547,1585329197550215197),(548,17181909145),(550,68623971425746554798507030023783464990),(551,11476992165),(553,188023938105423),(566,180325209153544),(568,122060488933530),(598,1058466322647048375),(600,11437355163505415086118),(617,103366643867802),(641,188023401308239),(645,210015244574799),(649,17047478490),(651,129206710608035),(656,1914091971422289993),(666,8855256909480087871570),(674,8892402629444485013660),(684,112162736890010),(709,1071985916682657955),(717,14130701415250976653354),(724,115460667695267),(728,120410282213530),(732,572019282264440900),(735,195720250826797),(740,8892389092256921264297),(741,16108069098),(758,1751970081485447198),(761,486442641329111076),(764,9150395774467387613225),(768,196819964190787),(789,1144050652176695352),(790,873798943896707223),(792,855785096552456355),(793,8523224525002509721750),(796,9372026984762365960366),(798,1071983718196240547),(802,237501088940082),(814,9187527991886756577440),(819,14094366441079263076446),(821,1603343596931948585),(822,112161730027669),(823,13624737991),(827,7047228253789777281062),(828,140204444573918),(842,213859441066002),(844,216058464321554),(845,26374594578),(846,218257487577106),(848,224855362748446),(850,136905372795063),(851,3481897),(852,3514697),(853,3547433),(854,227055728476210),(855,1080967826297438376),(856,213310356422684),(857,2804125800877313556508),(858,220457316237342),(859,222656205258780),(860,128149162370373057381564435),(861,213860246470686),(862,2878034374362090684444),(863,217708537167902),(864,572019280586596425),(865,14630772831),(866,8892186430823445373088),(868,3514711),(870,124259512279187),(871,13577375657530682105897),(872,990912328639266975),(873,3252503),(874,71939757146614470708412578),(877,3547417),(883,138665908974841367788668502024),(884,1603340845535633449),(888,544992184458739750),(889,1040435979809603753),(891,3468303168071438483481),(893,58639691468378040452792471),(894,3416373),(898,3547445),(899,136904768684201),(901,3449143),(904,3547447),(905,15504007314),(906,129207314702514),(907,120960977502356),(909,2877975834164675854366),(910,1058466322244468931),(911,1071985919098699949),(914,1837510434241421378),(915,3187015),(917,179775386009630),(921,3449161),(922,3481929),(923,63475763668198435427893396),(925,3219787),(926,616549454598763710638042472551),(927,3383639),(929,3449175),(933,3416411),(934,229254751731762),(936,3219805),(942,8117553787416043864223),(946,3514721),(948,574474002033287802400930152614),(949,38387564223372724861124644),(950,3449189),(951,229253677752355),(955,227057674633295),(958,3416427),(961,136904701452472),(963,6789217068525479542932),(965,927842690590458006),(968,11437553315291949621270),(969,1396215952123822142),(974,15385070979222629425188),(976,1080994768224821443),(979,69822948220969),(980,72544330885527005354639528),(984,127007687368867),(985,4464621033075992297528),(986,3137905),(994,8634080632029593223327),(995,75264118597542821405933727),(999,819754099503210553),(1003,106664775925909),(1005,104465887043750),(1010,1860040527677186101),(1020,1148554810352263390),(1026,14094370921041806483550),(1028,918838790138970266),(1040,17047437407),(1044,1603335348178935844),(1045,1035897741404676190),(1056,8523301092793580413097),(1057,65288746528717261354745992),(1058,66527702081572),(1059,544989436484976690),(1060,215509513912350),(1061,2877989338365145890834),(1062,31132717844420014532444178),(1063,69823804997469932564807875),(1064,1720444884026351671),(1065,104466155479194),(1069,2809977),(1070,66526762385478),(1071,3383607),(1073,855786745887121574),(1074,1148547113099509926),(1075,70729171052474814881349786),(1076,855786745484386458),(1079,129208120131762),(1083,3481959),(1086,3088741),(1092,210015244607591),(1094,1630365194897940522),(1098,140754603065503),(1099,126456052408487),(1101,1121496924677259414),(1102,136905372795061),(1104,195718640336932),(1108,3800349060048760324114),(1110,3088753),(1111,3383679),(1112,4686017981958144327735),(1113,572023680512278584),(1114,104465887043734),(1115,210015244476478),(1116,140200283381914),(1117,140204444549304),(1119,1153061708514517182),(1120,16712081577),(1121,140754200354985),(1124,102816686727318),(1126,9482482240632663720090),(1127,855787295844245658),(1130,4464440851152175808532),(1131,3416421),(1132,140204444418229),(1136,69827109437502),(1138,25636626494),(1139,1148521271623344282),(1140,8781695141208057634985),(1141,1612358493171146790),(1142,196819494158374),(1144,1148554810351853737),(1145,140200014946454),(1147,1720444883556876367),(1148,1121523865061089461),(1149,77378263046843376076046488),(1150,1585329197550215200),(1151,25637150847),(1152,102816686710948),(1153,140754602934459),(1154,842274297670394025),(1155,3800470677032324612118),(1156,846777897163571353),(1158,140754200231993),(1159,210015244214327),(1160,138665304511909035328179175432),(1161,69827109306430),(1162,13020602547),(1166,71939646596776409353871518),(1167,140754602934455),(1169,855784546461098150),(1172,70126220762173494508462216),(1173,8560329682332281020552),(1174,122060556427418),(1175,33854018603831621241389086),(1177,1152956143317164065),(1179,8781690634857973596329),(1181,140203907727543),(1184,1540276157235519513),(1185,9371999958213309300830),(1186,16108069021),(1187,3615985221895981555737),(1188,31133455745708161044389913),(1190,180324806451208),(1191,206716306530329),(1194,1657386792662171721),(1197,1121499673456427161),(1199,8634112169872106864802),(1203,1153058409375244457),(1204,1720444884228071518),(1205,7010609521507941212313),(1206,846777347407757476),(1207,1585329197416144969),(1209,1540282755110592537),(1210,8120918038),(1211,4464364296557258154004),(1213,544987238132809760),(1214,15705358435),(1216,1071986469458731210),(1217,3449191),(1218,3137895),(1219,3137847),(1220,1585329197550370889),(1221,13208364209366475661353),(1222,544997683627786313),(1224,71334740911058234872725699),(1225,120960977592474),(1227,1032507282506340233752680480804),(1228,103366241058963),(1229,140754602672239),(1230,140754603065407),(1231,855787295844262058),(1234,7969822201690503454856),(1235,188025011920966),(1237,9445854466512392683680),(1238,70729318639943150436868250),(1239,124258908299445),(1240,2877899259225504448536),(1241,4058747620860099182662),(1242,4058747620860099182665),(1247,1121515067961442473),(1249,3481969),(1250,255039224581425708654664015890),(1257,1153024870512328767),(1259,846777897163571347),(1261,140204444418232),(1264,124258908332215),(1265,13020651699),(1267,140203907670238),(1269,3615985221896719786039),(1270,128656686538949),(1271,140754603040943),(1273,77078208514909848531697814),(1275,100617260621977),(1276,1157529020365422758),(1277,1540282755110805583),(1278,72846488539929276753395888),(1279,207266465562715),(1280,855786745685754026),(1281,210015244181535),(1282,544992186069491734),(1283,1040435979809480854),(1284,8523251547150365376681),(1285,13135541006139197554724),(1286,202317723713613),(1288,10805797016),(1290,69827109437531),(1291,1720444883825385566),(1294,1058450378587398298),(1296,855787295844130979),(1297,12080996517),(1298,7464694291124384699911276423692335),(1299,1153061708111863998),(1300,1071985919434211494),(1301,11437481256048577101871),(1302,132507057873052),(1306,65289410679062857379946644),(1308,12818833529),(1311,9445818460807802511536),(1312,210023767457886),(1315,127006143865001),(1322,15772180658),(1325,12102145059831818010665),(1326,1720444882952609847),(1333,8338932739496235008195),(1334,26106159122),(1335,1004406083547381919),(1339,122606352302232),(1340,1540282754305286169),(1341,101167217918109),(1343,8560293671679284551816),(1345,11437553315291949621286),(1346,544994935116832809),(1347,544989437088956466),(1349,66527366365234),(1350,140754199961753),(1351,2804103275731411501080),(1352,69520245219352135603650710),(1353,12101424440460393652249),(1355,1765480878152605755),(1356,1062978720179380399),(1359,102266796236863),(1360,2679109),(1362,210015244656719),(1363,1585318751988457545),(1366,1032507282506340233752680480809),(1368,4132561623149539852316),(1369,11363739317399145783337),(1370,128657827389637),(1371,13134568220373415272489),(1374,66527030820914),(1375,14094319715),(1376,544994384287301682),(1377,140204444598462),(1378,15975132599651529965590),(1382,1630372891680661546),(1385,1540300897052647497),(1387,13208364209366475989071),(1392,1148548761762881719),(1394,210015244001311),(1397,22951976982),(1398,1153061708312830135),(1399,188025011920918),(1403,98967321829435),(1404,22951977030),(1405,188023401308233),(1406,8892402627248079167657),(1407,10403119255),(1408,855784545857093782),(1414,210015244632155),(1418,65591236323615140064993429),(1421,122609707712663),(1425,140204444541097),(1429,945889565199456730109268525122),(1432,1630365194897940554),(1433,1153058409979240617),(1434,9445818464107210014889),(1436,124258908332213),(1438,1044962122311188519),(1439,139654083764331),(1440,104465887043607),(1452,1540282755110658079),(1453,14094852773211955413023),(1454,14094969866803542097967),(1455,70124486750212318741995656),(1458,94569275646117),(1459,1121500773102297254),(1460,878300893853974677),(1464,140204444549336),(1465,140204444541129),(1467,1153061708111863991),(1470,140754603065531),(1471,140203907702971),(1474,8781713157805590405283),(1477,1148518522441580710),(1478,17114800281),(1481,819753550150434983),(1482,572008834420686870),(1483,1148520721666203814),(1484,8560262141533687939208),(1499,1540357529820446802),(1500,70126220762172394527023240),(1505,122608030015637),(1507,107212988154007),(1508,900829338626359447),(1522,14832853164),(1523,1085494517682479270),(1524,107605761603952953134563373),(1526,132507192090782),(1528,9408879925118163730598),(1531,13691756731),(1533,6936804533563976655011),(1538,102816619372694),(1540,132507192058014),(1544,574474002033256276653447127206),(1557,1053963273782206618),(1558,125731753547593655125327897),(1560,544996034964029478),(1561,112712626946228),(1563,842270998262964375),(1572,1144042963648364582),(1574,1144046262452797640),(1576,2080863),(1577,986394983572717723),(1578,103366241173657),(1581,112162468438180),(1583,195729177788484),(1588,139650460450984),(1590,918834941445562517),(1594,16108044397),(1607,14698569890),(1615,128658296529007),(1619,136905372663991),(1623,594283158134536328401124917446),(1626,67103500542408131735937186),(1630,139654620708959),(1632,8670969634721742938274),(1634,9187424405246566531220),(1637,13020618931),(1642,824258248886730900),(1644,12550840473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438096 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8d441a8c510ed5 0x20f400a8c75105e 0x5409b81b9028a 0x88400b82e71182) (w 0x6042bc80f30976 0x5c2bc82e70212 0x4de11080f30976 0x88e4948365058d)) (q (w 0x89632489d70e25 0xa2c48a81230365 0x4340cf82831332 0x8fc1b68be5044a) (w 0x26420d9c48f002a 0x1274013884f0906 0x1b65f2848f00da 0xe2c26e86390285))) (q (q (w 0x2c091806d0e2e 0x5745f2848f002a 0x98c4eb406d844a 0x82441e406d80da) (w 0x6cc0dc806d0632 0x31d42e580cd0446 0x5344b382e11772 0x3cc25d8017026e)) (q (w 0x1b600a85790442 0x4d430f847500dd 0x260c3be89c303ae 0x16e43dd87b90f7a) (w 0x209c64f882f0cce 0x20f42628c51106a 0x1b463a897d002a 0x30ac1d3866c80db)))) (q (q (q (w 0x123c5f284a1094a 0x92c0a885f280df 0x2ab2066c4890a56 0x3ce12585290562) (w 0xba4091c4bf0cd1 0x4de035829c826b 0x55205ac0190169 0x10020a1c5370e3e)) (q (w 0x2a092c4d1024a 0x23820a6c6cd0712 0x1f2a0aac83d03ee 0x203c40087df0242) (w 0x1340464121907a 0x207c0be8818809b 0x23641a883d104e 0x207a0a3c821028d))) (q (q (w 0x4c421415d89ea 0x1f7c46a881882fb 0x1404541b38f96 0x1600280d48117) (w 0x2a003c00701a9 0x1440054045808a 0x186030800a80a3 0x2a031c0630015)) (q (w 0x32c005405f80be 0x2e062800a8197 0x2602062c8411995 0x9940d240d58c0e) (w 0x75e24a81f4834b 0x26b20facc8f1969 0x94c20e42098196 0x50e3038142844f))))) (q (q (q (q (w 0x2e52119c9150df5 0x11d441a423989f6 0x80629482008477 0x61c11ec1cb0c99) (w 0x2b9428f423f8aba 0xb341bb42418a02 0x22bc5014243868a 0x23b401e89c4848f)) (q (w 0x1d0c4c184b30972 0x9863458b32807b 0x22a131c5170fad 0xa9444d808b822e) (w 0x193429c87d684d3 0x9a2135c25d0f62 0x9a6165825d030e 0x256c00c836f1349))) (q (q (w 0x97411084bf151a 0x2d200cc2cb0f06 0x14dc0a6401f803e 0xad41258104829b) (w 0x9be3b482a484db 0x9e647b85ef15ad 0x1260248111000d 0x12602481110009)) (q (w 0x9f634785fd16f9 0x1e2a13fc4891581 0x5441e428384ba 0xa462868b5a8517) (w 0x243a149cc090c6d 0xf6c31b4295930e 0x302410b84330066 0x282431981170062)))) (q (q (q (w 0x6045f380c50ae6 0x45e4ff86588067 0x85e2ba81810ad9 0x91410b853913f9) (w 0x2bba14bc57515fa 0x214a14ec3291682 0x18c05842a1819e 0x19d40818a0480c7)) (q (w 0x2c632887a3115e 0x122428380770969 0xa8e19c88628207 0x2c32155c4670225) (w 0x2bdc40742cb8f6a 0x146028895e85ab 0xb8641a8acd105d 0xbc62f185091165))) (q (q (w 0x23a217ec48f0c99 0x261447542ff8af6 0x1d74216430182b6 0x69427089930062) (w 0x27841c48cc118a6 0x7dc41341a5891e 0x99438a81a48607 0x69427684ac834b)) (q (w 0x9ae1358cc4834b 0x209c41a85d5105d 0xc2e1a28ac2860b 0x8ca186c5770609) (w 0x9a43428119178e 0xb74346834511e6 0xc4605788008467 0x1d0c33587f10466)))))) (q (q (q (q (q (w 0x2e343e587df0eda 0x13d422380d88467 0x1f2c3ef816501b3 0x8cc3b0878f171a) (w 0x17642ed823b02cb 0x207c41a8819167e 0xc142bc830d0ba6 0xc7603c8aee861b)) (q (w 0x20d2186c30d105d 0x20f418fc82f0bae 0x1f9a186c30d002a 0x1f540c887f7019a) (w 0x33640b8813102a 0x6464648aff09a5 0x207a193c2dd1175 0x17640b2428b8516))) (q (q (w 0x174c417883d0bb6 0x20d418f84750516 0x1f5c02c4165860a 0xa2e324853b0a72) (w 0x54193830b0199 0xc7c18685d31036 0x1f5c14240cd82ca 0x334591883c82cb)) (q (w 0x48a066c305063e 0x2dcc066430b85ae 0x33618f883d060a 0x1ce03b80731095) (w 0xc1a03bc0f30ee9 0xb2c3124305869a 0xbf613282fc8597 0x1932186c6431291)))) (q (q (q (w 0x105439b431f93c6 0x323c07a80f10186 0x14bc12c86ac8187 0xee4550839e81e3) (w 0x1944456862681eb 0xcae12e896c84b3 0x3160c080c51821 0x15d4075432f8af6)) (q (w 0x7d455a84e08683 0x29543eb41f5991e 0xe8c5b484a6868f 0xd3625d89be8697) (w 0x44a1a8c5751669 0xd4e34089f30c1a 0x24021aac5830e0d 0xe6405b435b85b2))) (q (q (w 0x269c40f40b78952 0x81e103822e86bb 0x2e2a117c3a3094d 0x73c16f436184ba) (w 0xb7e2ff8172839f 0x9a005c00b004d 0x73406580c10816 0x302448e40c183aa)) (q (w 0x2443ef41d593ee 0x8be035822e86cb 0x8ba1b3c9150c96 0x8be48a864b097a) (w 0xd941b6c2b91001 0xdbe1b38c5486cb 0xc644074373897a 0xdfe11a874c86fb))))) (q (q (q (q (w 0x1e941bf825306f9 0x10bc1b484870ca6 0x35c323828719b2 0xc941d384a70956) (w 0xb6c25e836706de 0x84c0e140d780d6 0xd9406b88008387 0x84e08a81de81af)) (q (w 0x22e154808b0549 0x20643e581770fe1 0x1d243208ac482ef 0x1e415b8941120e) (w 0x1f7a1b2c3b302e2 0x113c2d6417782ee 0x1f742fc87fe86cf 0x5440e43698f9e))) (q (q (w 0x19da1b7ccbd09ea 0xdf615482a702ce 0x1b44537840917ed 0xac2478be503b2) (w 0x30c013437f8012 0xc24434840d143a 0x19c41640c3819e 0x83c2cd867080cf)) (q (w 0x822107c83b105a 0x46c067830f0b52 0x123c4f1802d0106 0x55c06186d08107) (w 0x278c247811b0232 0xcf443440838106 0x33c4f1808308e2 0x2f940e688088107)))) (q (q (q (w 0x123c20a86d10b62 0x30e19e8083019e 0x11fc1a580d11285 0x123c34980eb0c6e) (w 0xd2c62640d1802a 0x7fc06882e90d22 0x346016848f002a 0x3ae32e86910219)) (q (w 0x15a4086c5d30c55 0x1bf417d411b855e 0x20e402a86550f4a 0x46c0d68341094e) (w 0x123c06880eb0d26 0x5408c84f30056 0x3460878375055e 0x34c17b85bd031d))) (q (q (w 0x1bf441787f1046a 0xb9441c86550f4a 0x18da075c2af0986 0xc841ee83d903fe) (w 0x197c1cb869301d6 0x43431b40eb8932 0x25ac349834b08fe 0x3445c981a905ce)) (q (w 0x7241ba82af01d6 0xc6c40481f103d6 0x2f9427784ed09aa 0xa84016848f05da) (w 0xac43382490c92 0x43c279833d019e 0x20c00480c30f8a 0x2c545b440d1802a))))))) (q (q (q (q (q (q (w 0x2fdc404802103d6 0x102425484a106fe 0x43c06886d103ea 0x20c00480cf091e) (w 0x346061833d0542 0x13405180a1094d 0x994324811d06ea 0x20c004802b10ce)) (q (w 0x123c27189ed0636 0x11c40f580c3005a 0x34449684ed1012 0x25ea026c33d019e) (w 0x3132050c83918a2 0x19841d280a382c2 0xdc405082e70976 0x28a075c11f055e))) (q (q (w 0x1a4425d865b00da 0xdbc10740a3802a 0x225c2b385d3011e 0x28402183690362) (w 0xddc05186930986 0x47c09380a501d6 0x7c40f58a23009a 0xc6c1fb88090376)) (q (w 0x138c02384e509da 0x344132892d08e2 0xa8406188670c92 0xac2478015067a) (w 0x260418009019e 0x19a021c15906b5 0x97454f4047819a 0x12f4255404d84be)))) (q (q (q (w 0x1aec03d869480cf 0x20e0bd81da80f7 0x1cec424408f8396 0x28e32581ce8143) (w 0x2ba052c5390641 0x72a061c07902ea 0x2f1a068c26b04d2 0x22a075c7d70f8e)) (q (w 0x118c0a1408b84ce 0xac076410d88be 0x97c5004119805e 0x27bc1a283528237) (w 0x48e1758122823b 0x2d20a1c5e31091 0x84c0fe40198032 0x2d634688b91206))) (q (q (w 0x289c1a4810d01d9 0x236405a84bb0b12 0x43633c868d064e 0x44c076810f0165) (w 0x11dc1fa40b394fe 0x7cc0db410f874e 0x18b40314113836a 0x2e641d1811302f2)) (q (w 0x4c169810f004e 0x18e043817c804f 0xb4c01380e30061 0x1b4c35f40278026) (w 0x194c43e854a810f 0xb4c31682a881c7 0x44e1728a34821f 0x1c920abc2bf12ed))))) (q (q (q (q (w 0x93c12885490006 0xb3406240038c82 0x1a60348112818b 0x1c8a089c39d0d61) (w 0x8141b5839f00f6 0x1eb43b287ab06c6 0x4432b407b8ca2 0x2661a480988023)) (q (w 0x25c3ba828f11d9 0x56600a881e812f 0x1220b0c48f05dd 0xa2c59c417581ce) (w 0xaf40cc417b85ba 0x4343ef87f105ee 0xf441d5886502ce 0x3c11d86a70e6a))) (q (q (w 0xc42086cb230fbe 0x4343a2868d16ee 0x1f2c40c8015103e 0xd14188417d971a) (w 0x5740ca41998d02 0x6f41fc83fd0172 0x1dfc4468b310382 0x207c0fe8233101e)) (q (w 0x2e64138b23002a 0xb444d586af06f1 0x1474057811f1002 0x1844309810b02ba) (w 0x1d8c3468b230172 0x5440f87450e9e 0x2e343e5823b106a 0x5f4066882f1032)))) (q (q (q (w 0x33463a8521104e 0x209c41a881902fa 0x5f62db85208173 0x1cc400832d0d71) (w 0x203c4a381bf04b6 0x4bc0a480b505ba 0x19ac2a387f1028a 0x26aa05ac5b70a56)) (q (w 0x20041a282d111f6 0x80c10c80f900a6 0x1e343118229045a 0x132c26480b511ae) (w 0x1f2c1fe83fb098e 0x5440f84e709d2 0x5f43a285b70d1a 0x3e423686bc816b))) (q (q (w 0xc4116820301f3 0x1e3430886130c46 0x1dfc3be87330466 0x139c27480b51662) (w 0x1f7c0078015103e 0x2d62db87cb1646 0xc4116822b01f1 0x1e3430886130c46)) (q (w 0x1dfc3be87330466 0x16dc06680b5111a 0x13a441a823b0b1e 0x3c00a881f09ce) (w 0x2d63e58b230fbe 0x181c08687450331 0x207c34680b5105e 0x20645c687cb002a)))))) (q (q (q (q (q (w 0x200205ac0b9104e 0x7f41a2880f13d6 0x12244da85d31336 0x5440f815d07c2) (w 0x1a3405a85291032 0x174c49d8800816b 0xf8410089b302e2 0x15c43ef88270a52)) (q (w 0x12240ae80b50afe 0x2e640c8015103e 0x1a9417481771001 0x2d434588270cca) (w 0xd7c51f40cd864e 0x1fe445f841f0216 0x2e405a868b019a 0x1e4a07ccb23019b))) (q (q (w 0xbac38885d3133a 0x199413087491366 0x209c5db83e10a52 0x2e406688f101f2) (w 0x12240ae80b50d16 0x63205ac015103e 0x1a340f440b98262 0x47433c40cd868a)) (q (w 0x15f42c1868d019a 0x2d2066c0b50aee 0x30c3e540f98976 0x236448682e90fe2) (w 0x207c34680f913b6 0x3344008171002a 0x160c3ef8577104e 0x2d425d8b71016a)))) (q (q (q (w 0x1b0c01b84ce816b 0x4ec00d8a6d103e 0x13941cc86e90b6a 0x18fc02a84a5094e) (w 0x1bf43a5899704ee 0x20d405a883d11ae 0xe6410a40378ae2 0x139405384a11362)) (q (w 0x314422389890a46 0x1cc43af878d0d9e 0x20d425f80930e12 0x1fc412587df0562) (w 0x15c42bb88190476 0x2d441e8801026a 0x37401b40a7803e 0x29c37e827304ee))) (q (q (w 0xac417b8135097e 0x7c3f8824b0fbe 0x1b3c02e40379002 0x1d0c4e1876500a6) (w 0x20143dd87bd0f7e 0x4b411d880f0d82 0x15dc40c87df0126 0x20bc36181cb106a)) (q (w 0x20f4400848f0a6a 0x7c01b8487016a 0x1fc200fc1350ae2 0x51c24782e301e6) (w 0x23ac3ba88770f7a 0x5c42248691106a 0x20f4400801f104e 0x7e3ef84bf016a))))) (q (q (q (q (w 0xc0462481a5103d 0x20f4151816718a2 0x329c41a82d7016a 0xdf201bc827097e) (w 0x20843c389f9053e 0xb8c12e806b1212 0x209c181803718d2 0x2a3416b80b5107a)) (q (w 0xde00f84bf194e 0xb54132823f0545 0x20f401b85770032 0x7c16b830b016a) (w 0x2d411b88268033 0x15fc1ac8221003f 0x7a00cc0190246 0x31b4075401f8796))) (q (q (w 0x6c25084a709da 0x12ec24788f90e7a 0x31444a1401b8b96 0x209c00c882f0036) (w 0x20f400f8819106a 0x1f5c025401b816a 0x2a0c407825f14aa 0x5c44c5877b0e22)) (q (w 0x58428b8801056e 0xc0c00c87cb0036 0x20f424788270a52 0x262a00dc7df016a) (w 0x63201bc52900ee 0xce418d813d0082 0x278403782d10546 0xdc4008265034a)))) (q (q (q (w 0x1f7c00d87f118d2 0x12ec24788270606 0xd5405a801f1032 0x6e00f88190976) (w 0x6c173834d0119 0x1cc0bf401f816a 0x5ac4c184230c02 0x56c18087bb02de)) (q (w 0x6c40f801f0fbe 0x20f441383030a52 0x20d400c87cb016a 0x8ac3b280d88037) (w 0xb2c36087bf045a 0x7e40f8b0d0912 0xeac63a871d0299 0x2a4c52d89550732))) (q (q (w 0x1eec3de87331386 0x19c411d88350f96 0x206411d801f091e 0x20f400d82d10f06) (w 0x20d400c87cb016a 0xde05a8a40803f 0xbdc1d7839f0a91 0x1a540bd88490e46)) (q (w 0x5b40b480750d32 0x18fc321848d0916 0x12d4506880f0962 0x1d0c4e182270972) (w 0x1eec3de876d0e16 0x20f400d848f006e 0xadc41a8193016a 0x1f2c00f880100f2)))))))) (q (q (q (q (q (q (q (w 0x5fc40f40378032 0x7c4008079006e 0x643e580b5107a 0x9dc02b869a803f) (w 0x9243f882f70e9a 0x21240e5823d1672 0xca419a86fd0b16 0x2bc09081a30e82)) (q (w 0x20f414682b700f2 0x64c00c87cb18a2 0x2d440f84890a6e 0x3642e182f2806f) (w 0x1d143a189c30ec2 0x10442018cae8083 0xb5466a82830fae 0x1c431e88c90396))) (q (q (w 0x1041ae8aeb0756 0xb443c188190476 0x207c28980371002 0x174c0c980190f96) (w 0x14dc41a85e30bca 0x20f4628801f008e 0xde00d864f016a 0x10617e80d105a9)) (q (w 0x75a025c2950f21 0x10543d085b303a6 0x12c4078009063e 0x10440082b700f2) (w 0x11c29b8037091e 0x20f4327801f0ba6 0x314400d80190f96 0x58a004c193016a)))) (q (q (q (w 0x7e17385790446 0x1b414d85371679 0x1eec40f83ab0e16 0x2a7c48781a30472) (w 0x15e405a883d101e 0x89459c40379002 0x1d4442440418632 0x66c31f838309d6)) (q (w 0x12d422389891406 0x1b243b287bb015e 0xebc46b870f0e16 0x59c37b8c2d0532) (w 0x1fc4084824b0566 0x200403c80370082 0x5c041808f003e 0x230c173834d1032))) (q (q (w 0x314400487df0af2 0x6c41a80190f96 0x1e4a004c0b5107a 0x27c0ce82731266) (w 0x1b6c35587050e22 0x92c13882b7051a 0x44a00dc7cb00f2 0x19142a485bf0736)) (q (w 0x20bc11a801b0ee2 0x59c0b4805b038a 0x3c03c86e71222 0x15c4348812b1032) (w 0x643e582b70012 0x22743f881510496 0x200200dc0090ae2 0x242b8801b0d4a))))) (q (q (q (q (w 0x7e46080088037 0x6e00f801b0fbd 0x1fc201bcca70011 0x23b40b3809d16ce) (w 0x1c425c874510ee 0x1eec47283291522 0x1b5c397894d007a 0x1f7c0fc800f062a)) (q (w 0x2ec34888c105a2 0xdc25d881907c2 0x643e5883d09f6 0x209c29480b50012) (w 0xc341b2400f8036 0x643e5801f0fbe 0x200400d88270a52 0x22007c819001e))) (q (q (w 0x29b2004c00f0256 0x32c184400f806a 0x14e403080588033 0x22bc120401b8a76) (w 0x7e3d687650f46 0x1c6a01ac25d10dd 0x1eb43b2801f05ea 0x11144fd87b2803f)) (q (w 0x1cfc3d589c308a6 0x5d418340378f46 0x9c0938062807b 0xdda013c4bd00d2) (w 0x4fa020c24505b2 0xffc00540478676 0x7340608031080e 0x92c199400b83a6)))) (q (q (q (w 0x15e0ba830e8097 0x1202cc265060a 0xb640af400581ce 0xc6412f8289050a) (w 0x151c007875280b7 0x740a984eb04ee 0x76128869c801f 0x288202ec53f1709)) (q (w 0x212a02bc13900ae 0x192400d406182d2 0x18e14083468037 0x2441c8c5110b9) (w 0x16b400585aa80d3 0x664f180188017 0x161838005061d 0x84024406d986e))) (q (q (w 0x72a010c86703b2 0x209a037c34f140e 0x194c3d588770aa6 0x2b842e9883912fa) (w 0x4e4002830f022a 0x59c00a806f031a 0xd3c15382af055a 0x20e2002c00904ca)) (q (w 0x1ce069806f8012 0x11413e8c7519aa 0x4f4433818d0a72 0xab40028abf0c9a) (w 0x160d58265069e 0x8643380210079 0x99400a80571245 0x2a143f5403d869e)))))) (q (q (q (q (q (w 0x1e943be85950fb2 0x31d4037897d0ca6 0x2c6a022c5d30c06 0xbe40228ae1059e) (w 0x9d401180e517e2 0x6ec09981110092 0x1b40a0864d007a 0x8402b8b97055e)) (q (w 0x99400a834f000a 0x8402b8b97119a 0x99400a834f000a 0x2bb4155809a8043) (w 0x2b82002c0050042 0xd3c02c821f0232 0x860028015005e 0xc3c02880e7000d))) (q (q (w 0xe410d8189060e 0x140158021055a 0x161a78265002a 0x2a1c1d9874d012d) (w 0x3b2003c5290912 0x17dc4f381c7112a 0x1fc40040218d1e 0x842fb893b104e)) (q (w 0x203c00a881f0912 0x56004883916fe 0xf84010c85b15f1 0xae004858c8047) (w 0x4b2004c0090d25 0xe615282c5059a 0xf641a882b00dd 0x23a41c986490109)))) (q (q (q (w 0x21a022c575042e 0x40404085ef0be2 0x19441d987a30e7e 0x14626e881e8093) (w 0x247a022cc090089 0x15ec06240578d1e 0x1b62bd80fe80b3 0x43a03ac38101e9)) (q (w 0x3bc03740779996 0x206665808480ff 0x752041c1b300dd 0xae400840858ae6) (w 0x12e15a804a8023 0x1ba010c02100dd 0x55403740238046 0x236247881e810f))) (q (q (w 0x207a047cc8f103d 0x105440f4097881a 0x276202881e8137 0x207a04fc413103d) (w 0x33c40f40a78812 0x2ee064881e816b 0x207a060c4ef103d 0x314c40f40c389da)) (q (w 0x32626f881e818b 0x2a065c4e1103d 0x81c118400b80ba 0x14ec0c3826e819b) (w 0x34616087ca819f 0x6a069c07d0d31 0x974164862d0c66 0x32a00dc53b0a72))))) (q (q (q (q (w 0x2c0206cc0511786 0x31406440e58302 0x2004002880e81cf 0x3be15f87de81d7) (w 0xa4459584530e55 0x3ce2448b0d0336 0xbc23d829300c9 0x16aa017c581048a)) (q (w 0x22b44aa4065813e 0x26c06540f58ca2 0x68407b808f00be 0xad43f8405f8176) (w 0x6e207bc06f1002 0x4c2c08b5f03f6 0x19c421f851a81f3 0x1b4016802e81ff))) (q (q (w 0x14dc3048064805b 0x1962f28142805f 0x11c0188bf70031 0x16ac04f809b012e) (w 0x6654c853700ba 0x1b604d853d0b55 0x2ec03685450189 0xc405a88ce80db)) (q (w 0xc640178a99008e 0x192c5fd81ca805f 0x14fc29e8164818b 0x27c02841018c92) (w 0x2961d180a4813f 0x2d62084c1870115 0xe64006410b820e 0x139408f84a90156)))) (q (q (q (w 0x1aa43b2896f0a46 0x5e4045400d88ea 0x19e1d380668117 0xa22055c0970195) (w 0x2fb2086ca5504c6 0x32c036c06d016a 0xe1c05e40cb812e 0x26c05240018002)) (q (w 0x2964be88468137 0x39a00ec24f0039 0x1a6c55e408f811e 0xfc39d812481cf) (w 0xcba01fc8a91092 0x12bc073410f8a6e 0x21443c8806500fa 0x22bc42f81051162))) (q (q (w 0x26a03ec6550f46 0x2d4018409b811a 0x282a04fc09f0192 0x2d60a886e906d6) (w 0x12c4245848d00c1 0x19bc5e486d480c3 0xca42b786f301ca 0x60433886750ba6)) (q (w 0x22c0878537148e 0x784359408b859a 0x92c07a82591456 0x17ac45940c988ea) (w 0x15d449540e789fe 0x28b403640f5848a 0x1434058406d8176 0x91417280f88163))))))) (q (q (q (q (q (q (w 0x3e62fa80188177 0x20602c85390101 0x772082c2910e35 0x5c0c080450686) (w 0xb34040401781ea 0x11405d802c808b 0x5e1668016805b 0x14ec29c807701a1)) (q (w 0x3dc07780590302 0x2b4c108892e80b3 0x122445b8b0d0522 0x5a03bc73f115e) (w 0x38413d4017808a 0x164405e404581be 0x612040c4f701ce 0x102c0b380310112))) (q (q (w 0x16ac2ac8197080e 0x1740058a9903ca 0x2044178ab10a6e 0x190c128819b0ba6) (w 0x63c27b8117116e 0x10a4022812d101e 0x1eac353874b0b6a 0x1e9437e87a3115e)) (q (w 0x2e17b87df0ca6 0x7a022c5050999 0x4b427b88b70336 0x1e8c457828d0016) (w 0x1132005c7f10ca6 0x16f421384291142 0x9b4096818f09ee 0x153417b88010496)))) (q (q (q (w 0x1bf43d1885f115e 0x2c32987a511ae 0x1e9c18b400b8fe2 0x17606e86b70e32) (w 0x17d451483ab0041 0x1f7c41a81e702ce 0x20632987ab0d4e 0x116212841b0089)) (q (w 0x1143ef808100b9 0x1e940ab874b0f3a 0x38c31f8641046a 0x1f7c17b80730ca6) (w 0x2e41e800b0fe2 0x3ca022c27f00ed 0x1143bb80018002 0x13dc39f848915f2))) (q (q (w 0x13dc52e88af116e 0x1e943a5824b0a9a 0x20043f888af0096 0x217c41a800b002e) (w 0x2e41e86530f46 0x16f404a8003031d 0x6411a882f0a92 0x2caa022c80f0b6a)) (q (w 0x18fc29687230e4e 0x15340228073016a 0x1cfc3d286fd11ae 0xbdc3ef87ad0eca) (w 0x1e8c45786710ba6 0x92c08240458caa 0x16f42f5818f0c86 0x203c2da8019105e))))) (q (q (q (q (w 0x1ddc497405d8ba6 0x1cc31f852b0522 0x19c40cd867500ba 0x1fc42a682f718a2) (w 0x1e9437e812d0016 0x19543d1873f115e 0x148c06d86b080ef 0x20bc23584290bda)) (q (w 0x3e431b80ff02a6 0x239440785b500ba 0x29e202ec6710ba6 0x20043e5807f0152) (w 0x52c246884a80ff 0x20bc2a3874d01ce 0x17a040c8d7046a 0x28b45fb80c10252))) (q (q (w 0x2fc04080f90b8e 0x17403f802d1032 0x1d9402586710ba6 0x22bc42f873f048e) (w 0x1e8c3d6880f0dfa 0x314432a88b10f4a 0x200412582450aea 0x1dc41a87f1002e)) (q (w 0x1c6a005c83d0016 0x66c577806501a6 0x2c3445b876f0216 0x141405f84890a0a) (w 0x12240008af8805b 0xf2c000c8b709ee 0xb440c404b8a9a 0xb63a5812d0096)))) (q (q (q (w 0xbfc400890f0001 0x629b854d0796 0x4ec04580c91001 0x2b944d886bb0126) (w 0x26340f684e909ce 0xb40c980011032 0x22bc42f873f105e 0x2cfc2f286fd0e96)) (q (w 0x13dc3d287a30ba6 0x1fc4329811705e2 0x282000c00b0c3a 0x82c2258337020e) (w 0xb8405689690762 0xb630e882f18be 0x4b43f884fb0089 0x13aa022c0010796))) (q (q (w 0x1aec3ab813b156e 0x53c47e8ae50d6a 0x1b3c55284fb088e 0x1f7c02288190476) (w 0x1eac4e1861d0fe2 0x1e9446b87ad0eca 0x194c3d188af0002 0x2cc04740458016)) (q (w 0xb944f1880501d2 0x2a7c00c84bd0026 0xca42e982ff00fe 0x26c62888e51166) (w 0x332009c5370af6 0x4ec00e8627001e 0xa435d86bf0df2 0x23f40cd80bf15ca)))))) (q (q (q (q (q (w 0x235c27d8447029e 0x1eac4e187a50dfa 0x2a943d687650e7e 0x8ec32987a3115e) (w 0x1140c980131032 0x22bc42f873f005a 0x1e943d188d70efa 0x2c30e87f10ca6)) (q (w 0x203a000c83d0002 0x1a3c1a8400b84fa 0x12243f2400f8bfa 0x194c3d1800b02b2) (w 0x92c075400b906a 0x1e943d1874d0fca 0x5411a800a8027 0x2e00087f1106a))) (q (q (w 0x8d4009c4890025 0x20a434a401982b2 0x13a401d813b14da 0x2be43b784cd09a2) (w 0x1d2c46b848909ea 0x16d406a83f70053 0x19ac41782f702b2 0xee46b87f10fbe)) (q (w 0x1d42b383cb0055 0x2be401b836b0756 0x1cfc30e854d09ea 0x18fc3d687650f46) (w 0x181c01d80730dd2 0x1f7c335882f0a6e 0x1cfc00087f102b2 0x194c3d288d70f46)))) (q (q (q (w 0x6432940378016 0x92c0c088008033 0x150c1d5874d10ca 0x564014848915f2) (w 0x1e942da80d507ee 0xa632987a30e7e 0x200455384470191 0x219449b81811032)) (q (w 0x56427a8af90756 0x1cfc42f87a50dfa 0x194c3d687650f46 0xa430385370326) (w 0x43f880370032 0x2fa42e240018016 0x1a8435f8785003a 0x1a414888a88017))) (q (q (w 0x1d343b78251107a 0x109c00540198a52 0x1a640a588450a92 0x1bf446b8331152e) (w 0x83429482790f4a 0x1eac43b87a3115e 0x2ac2ac400b8ca6 0x22bc146801f09ca)) (q (w 0x12c4378401d8f46 0x744008a03109a 0x1234005880f00da 0x6424384890916) (w 0x187444488e5105e 0x9e439f885f0f4a 0x1e8c457820d0a52 0x20f432987ab10ee))))) (q (q (q (q (w 0x2e00087f1104e 0x6606185c70195 0x20f40fb8c511165 0x2e00088270016) (w 0x5432985290025 0x4e00581590fe2 0x200400181ab05ed 0x93412585c1101e)) (q (w 0xed43a6876f00f6 0x122428184f500e2 0x5645758af915f6 0x1cfc294800b0fe2) (w 0x194c3d288d70f46 0x44138013106a 0x2e3d08a6a8007 0x267a009c00300dd))) (q (q (w 0x285c417401d8672 0x1f7a00fc82718a2 0x160401340299566 0x20640588048804f) (w 0xa3401bcc51104e 0x1f2a01dc83d0582 0xb0407b803b004e 0x1bc3f8801301de)) (q (w 0x2640e880ec804f 0x1f2c122868f00ae 0x9141218c33009e 0x1fc415782c101de) (w 0xd143478015000a 0x1bc013801301ee 0x5c07787f0804f 0x1bc009802701ee)))) (q (q (q (w 0x20f4628803c8027 0x122454540178026 0x9e413880f049a 0x1a2429e81cb0015) (w 0x27dc316821d0062 0x141328905180a 0x1fc41a28631004e 0xb94009801702b2)) (q (w 0x2c07b80028017 0x1fc407780028017 0x2bfc473400b8016 0xb0400140178356) (w 0x2e00587f10f96 0xa013c0f70001 0xe3f8800b00b2 0x239447e80fd1361))) (q (q (w 0x2a945ae8c51088e 0x270c11d8093107a 0x1d943d188af0f56 0xc40c86510f5a) (w 0xa2018c013106a 0x2a3c602880f01ca 0x2a9c223807101f6 0xd1427a8aeb11fa)) (q (w 0x1cfc3b2803102b2 0x1e943d187ad0dfa 0x24c00188190ca2 0x2c00988350fe2) (w 0x1f2c16080008007 0x63f8800b0006 0x9a001ca2b1449 0x6037800b0002))))))))) (q (q (q (q (q (q (w 0xa1a005c3290071 0x30c04b80d9016e 0xd9a009c001011a 0xc940638c5b0202) (w 0x4162825d0026 0x3c41da803e8027 0x4c24489a7157a 0xf43388a2d0ba6)) (q (w 0x14a4628801f1112 0x1cfc12e82c514f6 0x22bc19888270316 0x4e000880f107a) (w 0x1d2c43b88af04f2 0x1e943d587a311ae 0x209c294883d0ca6 0x1e8c0d3874c803f))) (q (q (w 0x200412986530f4a 0x203c41e8529003e 0xa7c66a401f904e 0x2e2013c00100d6) (w 0xd8466a81370626 0xb6c04880d7068a 0x564011800100d6 0x562011c827003e)) (q (w 0x4479807115d6 0x1cfc0ac83110053 0x8c3e586590f46 0x94c003401f803e) (w 0x97400d8084800f 0x30c21e401b8002 0x31c04e83a708ee 0x8e000825d02e6)))) (q (q (q (w 0x1f2018c0350001 0xb7c14b403584a6 0x26bc00040398002 0x4012800e8077) (w 0xfe145803a801f 0x404682c50046 0x200462888b08047 0xea011c83d0046)) (q (w 0xcc14581090396 0xce00082c50036 0x13dc01988b11001 0x20f4407801f0046) (w 0x4162803e8047 0xcc48788008067 0x1e8c457880f003e 0x72a01dc08d0ca6))) (q (q (w 0xb1400d80330212 0x22bc01d88b7153e 0x8c01286530f46 0x8e000883d003e) (w 0x9c3c380550105 0x1f6c45a818700e2 0x2a7c02686f3058a 0x19d2013c0010652)) (q (w 0x194c3d188af18a2 0x7c0118027107a 0x31444894023907a 0xb404680308067) (w 0x20f43d188af11ae 0x20d432987a50efa 0x200200fc023003e 0x20f4407801f006a))))) (q (q (q (q (w 0x22da00fc023106a 0x1cfc457883d053a 0x400f86530f46 0x8c54f88b68047) (w 0x194c3d188af003e 0x1cfc014401f907a 0x2a1a011c6530f46 0x94c0ac8015046a)) (q (w 0x203c00f80231002 0x35c05787ca8053 0x8c000880102b2 0x194c3d1873f003e) (w 0xc4d888fc8063 0x13d42238053075e 0x270c010823b015e 0x1e8c39f885f0f56))) (q (q (w 0x20d432987ad0eca 0xc40ac88190912 0x8c40082530052 0x244a001c01f101e) (w 0x31441918b650016 0x97441e8373026e 0x2e000809101ae 0xa3404980371079)) (q (w 0x20f2005c80f0016 0x2c00fca9f0066 0x235c009400b907a 0x22bc28587a50e96) (w 0xaec40086510f46 0x20f4001800b0f96 0x9401c400b904e 0xb0c3e540138002)))) (q (q (q (w 0x2f9c00940218fbe 0x4e000818102e6 0x314400d80271225 0x2c00980030042) (w 0xaec3e54013907a 0x11e431b401b9002 0xdb43ef40238bfe 0x7e00f883c804f)) (q (w 0x13dc01e40138026 0x20f451c82c68053 0x2e00f80010016 0x20f403883290345) (w 0x19c15482a50186 0x4dc192832316ca 0x1ac06b8373045e 0x33c66a401f8002))) (q (q (w 0x8dc413800104ba 0x7c015806b004e 0x4c0058003055e 0x2c00180210002) (w 0x1c44ba81588017 0x4e005800111e6 0x209c40080071031 0x2c0ac8091101e)) (q (w 0xc00d80010026 0x6c00140078026 0x13d4038800c803f 0x1cfc41a881915d6) (w 0x28c32887a30f5a 0xc157809100d6 0x2c003800f02b2 0x1e009801f0002)))))) (q (q (q (q (q (w 0xc01381ef11e5 0x4003800b02b2 0x1e0008cd90007 0x2005c2d90001) (w 0x97c000400d8632 0x4e1428000801f 0x200fc8530001 0x1b140004027858a)) (q (w 0xc62e480008057 0x2019c0c70001 0x6bc0004025804a 0xde1128000806b) (w 0x201cc7d70001 0xd6c000403b8656 0xfe08d8000807b 0x2021c0430001))) (q (q (w 0x104000404580b6 0x12603180008083 0x2025c10d0001 0x314000402f805e) (w 0x3c00c80328003 0xaa026c08d0006 0x124022402b9422 0xc0188043007a)) (q (w 0x2c040cf83568063 0x1c19c84d315fe 0xc005803d001a 0xcec0e9803e807b) (w 0x74227803a808b 0x113c025401d801a 0x640368bf7006a 0xc2200cc00f011a)))) (q (q (q (w 0x9401180470056 0x3c2ba8033048a 0x8e001800d000e 0x66001804d0031) (w 0x274a012c025005d 0x77c53b89130f52 0x27c4a284f303c6 0x1c0078045005e)) (q (w 0xa015c5370006 0x9c0c84035803a 0x9e001800d000e 0x2c00080370c99) (w 0xc72000c00d001e 0x194c01bc7a30e7e 0x6400a883d0f96 0x7440080070042))) (q (q (w 0x22ca00ac0310006 0x14401e84f30036 0x4c0618039014e 0x3c00580430066) (w 0x20f464f808d000e 0xc006801502b2 0x30c40b888008027 0x4c3ef8021003a)) (q (w 0x327c0018827000e 0x4e00a8159107a 0x5441e8c9f1429 0x1cfc08140198026) (w 0x95c2f487a31152 0x4432c890704aa 0x122403c8171014a 0x200400d80410fbe))))) (q (q (q (q (w 0x64002833f0d1e 0x1c3e58003001a 0x209c00a8235105e 0x18453c40058026) (w 0x314407389730336 0x22bc501873f10be 0x1c3e586590f46 0x20040ac882f107a)) (q (w 0x8c01087df004e 0x460038005002a 0xd44008037129d 0x9f4011883d0fbe) (w 0x1400387cb0006 0x2c0e140058022 0x7c508837b06f2 0x240438329007e))) (q (q (w 0x564001800d000e 0x23fc074400b904e 0xb4012802f0056 0x1e8c46b877d115e) (w 0x3c00486510f4a 0x234001800d106a 0x140058159107a 0x14014883c8013)) (q (w 0x5c18840058012 0xc00680070f96 0x2c00e83108017 0x1f2c32887a30e7e) (w 0xc0028009000e 0x19440c18800800b 0x240028001006a 0x1bc00387cb0006)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h32 h42 h43 h44 h48 h50 h52 h58 h59 h61 h62 h64 h96 h107 h112 h114 h122 h123 h125 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have u106 := (R (R (R Z4121 u42 42) u62 62) u126 126)
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4075 u62 62) u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1110,(R Z1875 u5 5),Z2839⟩,⟨(R Z495 u3 3),Z1303,(R (R Z2061 u72 72) u112 112),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u7 Z700 7),Z1466,(R u48 Z2392 48),Z3568⟩,⟨Z933,(R u1 Z1644 1),Z2692,Z3806⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4139,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1153 71),(R u6 Z1918 6),(R (R Z2881 u52 52) u64 64)⟩,⟨Z556,Z1359,(R (R u106 Z2164 106) u122 122),Z3328⟩,⟨(R u48 Z746 48),Z1513,(R (R u48 Z2459 48) u64 64),Z3620⟩,⟨Z979,Z1720,Z2732,Z3854⟩⟩,⟨⟨Z391,Z1202,(R u7 Z1962 7),(R u57 Z2927 57)⟩,⟨Z609,Z1391,Z2269,Z3386⟩,⟨(R u65 Z837 65),(R u96 Z1565 96),(R Z2537 u114 114),Z3718⟩,⟨Z1022,Z1784,(R u50 Z2765 50),Z4015⟩⟩,⟨⟨Z450,(R u121 Z1251 121),(R u71 Z2000 71),Z3098⟩,⟨(R u6 Z653 6),Z1416,(R Z2327 u125 125),Z3470⟩,⟨(R (R Z895 u66 66) u114 114),(R u96 Z1620 96),Z2630,Z3760⟩,⟨(R u6 Z1069 6),Z1837,Z2813,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4085,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1120 7),Z1883,Z2844⟩,⟨Z512,(R Z1320 u122 122),(R u57 (R u43 Z2076 43) 57),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z714 71),(R Z1477 u125 125),Z2396,Z3574⟩,⟨Z942,(R u1 Z1656 1),(R Z2696 u114 114),Z3824⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4157,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1163,(R u6 Z1925 6),Z2887⟩,⟨Z569,(R Z1372 u123 123),(R (R u106 Z2168 106) u122 122),Z3337⟩,⟨(R u96 Z777 96),Z1534,(R u57 (R u50 Z2490 50) 57),Z3644⟩,⟨Z986,(R (R Z1742 u66 66) u114 114),Z2745,Z3861⟩⟩,⟨⟨(R u65 Z405 65),Z1216,(R u7 Z1971 7),(R u121 Z2943 121)⟩,⟨Z616,Z1404,Z2281,Z3407⟩,⟨(R u50 Z849 50),(R u96 Z1570 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3724⟩,⟨Z1035,(R (R Z1798 u67 67) u107 107),Z2783,Z4029⟩⟩,⟨⟨(R u106 Z460 106),(R u121 Z1258 121),Z2005,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u70 Z668 70),(R u96 Z1420 96),(R u48 Z2333 48),Z3509⟩,⟨Z900,(R u96 Z1624 96),(R Z2642 u123 123),Z3775⟩,⟨(R u6 Z1077 6),Z1845,Z2819,Z4057⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4089,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u7 Z1130 7),Z1890,Z2849⟩,⟨(R (R Z526 u67 67) u107 107),Z1334,(R u121 (R u106 Z2098 106) 121),(R u96 Z3308 96)⟩,⟨(R u71 Z723 71),Z1481,Z2424,Z3579⟩,⟨(R Z950 u67 67),(R u65 Z1679 65),Z2703,Z3829⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4161,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R Z1189 u8 8) u32 32),(R u70 Z1941 70),Z2902⟩,⟨Z577,Z1377,(R u43 Z2185 43),Z3372⟩,⟨(R u65 Z821 65),Z1550,(R u57 Z2499 57),Z3653⟩,⟨Z999,Z1752,(R Z2751 u125 125),Z3868⟩⟩,⟨⟨(R u65 Z412 65),(R u57 Z1226 57),(R u7 Z1977 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨Z625,(R u96 Z1408 96),(R Z2302 u61 61),Z3422⟩,⟨(R u50 Z860 50),Z1575,(R (R Z2615 u52 52) u59 59),Z3739⟩,⟨Z1043,(R (R Z1824 u44 44) u52 52),(R (R Z2805 u114 114) u126 126),Z4033⟩⟩,⟨⟨Z474,Z1269,(R u48 Z2022 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u70 Z676 70),Z1439,(R (R Z2379 u112 112) u126 126),Z3515⟩,⟨Z907,(R u96 Z1632 96),Z2678,Z3783⟩,⟨(R u70 Z1093 70),Z1849,Z2824,(R (R Z4061 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z4111 u62 62) u126 126),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1146 71),Z1905,Z2857⟩,⟨Z538,(R Z1346 u59 59),(R u106 Z2154 106),Z3319⟩,⟨(R u71 Z730 71),(R u96 Z1508 96),(R (R Z2433 u107 107) u112 112),Z3603⟩,⟨(R Z975 u52 52),Z1693,(R Z2725 u61 61),Z3837⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R Z4165 u62 62) u126 126),(R u1 Z377 1),(R u1 Z377 1)⟩,(R u96 Z1194 96),(R u70 Z1950 70),Z2909⟩,⟨Z590,Z1384,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3380⟩,⟨(R u65 Z830 65),(R u96 Z1561 96),(R u121 Z2528 121),Z3661⟩,⟨Z1003,(R Z1769 u3 3),Z2756,Z3882⟩⟩,⟨⟨Z427,(R u57 Z1234 57),(R u71 Z1993 71),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨(R u6 Z644 6),(R u96 Z1412 96),Z2311,Z3437⟩,⟨Z873,Z1586,Z2621,Z3749⟩,⟨(R Z1053 u69 69),Z1830,Z2809,Z4043⟩⟩,⟨⟨(R u43 Z484 43),(R Z1294 u58 58),Z2040,(R (R Z3237 u59 59) u61 61)⟩,⟨Z686,Z1457,(R u48 (R u43 Z2387 43) 48),Z3550⟩,⟨Z926,(R u96 Z1636 96),Z2682,Z3789⟩,⟨(R u70 Z1100 70),Z1860,Z2835,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4076,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1113 7),Z1879,Z2840⟩,⟨Z501,(R Z1317 u122 122),(R (R Z2062 u72 72) u112 112),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u7 Z703 7),Z1468,(R u43 Z2393 43),Z3569⟩,⟨Z935,(R u1 Z1647 1),Z2693,Z3811⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4153,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1155 71),(R u6 Z1920 6),(R Z2882 u52 52)⟩,⟨Z563,Z1365,(R u106 Z2165 106),Z3331⟩,⟨(R u48 Z752 48),(R u96 Z1518 96),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3632⟩,⟨Z980,(R u106 Z1721 106),Z2736,Z3858⟩⟩,⟨⟨(R u65 Z396 65),(R u96 Z1204 96),(R u7 Z1965 7),(R u57 Z2928 57)⟩,⟨Z610,Z1395,(R (R Z2274 u107 107) u112 112),Z3388⟩,⟨Z840,(R u96 Z1566 96),(R u50 Z2548 50),Z3719⟩,⟨(R Z1027 u5 5),(R (R Z1794 u67 67) u107 107),(R u50 Z2766 50),Z4016⟩⟩,⟨⟨(R u106 Z451 106),(R u121 Z1252 121),(R u71 Z2002 71),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u70 Z661 70),Z1417,(R Z2328 u125 125),Z3472⟩,⟨(R (R Z896 u66 66) u114 114),(R u96 Z1621 96),Z2633,Z3761⟩,⟨(R u6 Z1071 6),Z1839,Z2814,Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4086,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1124 7),Z1884,Z2845⟩,⟨(R (R Z522 u67 67) u107 107),(R Z1321 u122 122),(R u57 (R u43 Z2078 43) 57),Z3295⟩,⟨(R u71 Z717 71),(R Z1478 u125 125),(R u43 Z2399 43),Z3575⟩,⟨(R Z945 u67 67),(R u65 Z1670 65),(R Z2697 u114 114),Z3826⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4158,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1170,(R u70 Z1935 70),Z2890⟩,⟨Z574,(R Z1373 u123 123),(R (R u106 Z2169 106) u122 122),Z3339⟩,⟨(R (R Z787 u72 72) u112 112),Z1546,(R u57 (R u50 Z2493 50) 57),Z3645⟩,⟨Z992,Z1746,(R Z2747 u125 125),Z3862⟩⟩,⟨⟨(R u65 Z408 65),(R u57 Z1220 57),(R u7 Z1973 7),(R u121 Z2944 121)⟩,⟨Z618,Z1405,Z2285,Z3412⟩,⟨(R u50 Z854 50),Z1571,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3733⟩,⟨Z1037,Z1799,(R (R Z2800 u114 114) u126 126),(R (R Z4030 u62 62) u126 126)⟩⟩,⟨⟨(R u106 Z463 106),(R u121 Z1260 121),Z2011,(R Z3104 u122 122)⟩,⟨(R u70 Z670 70),Z1421,(R (R Z2354 u42 42) u62 62),Z3510⟩,⟨Z902,(R u96 Z1626 96),(R Z2644 u123 123),Z3776⟩,⟨(R u70 Z1086 70),Z1846,Z2820,Z4058⟩⟩⟩,⟨⟨⟨⟨Z187,Z4104,Z187,Z187⟩,(R u71 Z1139 71),Z1892,Z2850⟩,⟨Z527,Z1339,(R u121 (R u106 Z2100 106) 121),(R (R Z3311 u112 112) u126 126)⟩,⟨(R u71 Z726 71),Z1486,(R (R Z2429 u107 107) u112 112),Z3591⟩,⟨Z951,(R u65 Z1682 65),(R Z2721 u61 61),Z3830⟩⟩,⟨⟨⟨Z368,Z4162,Z368,Z368⟩,Z1190,(R u70 Z1944 70),Z2903⟩,⟨Z578,Z1378,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3373⟩,⟨(R u65 Z824 65),Z1552,(R u57 Z2502 57),Z3654⟩,⟨Z1000,(R u43 Z1754 43),(R Z2752 u125 125),Z3875⟩⟩,⟨⟨Z417,(R u57 Z1229 57),(R u7 Z1978 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R Z627 u69 69),Z1409,Z2303,Z3425⟩,⟨(R u50 Z863 50),Z1576,(R (R Z2616 u52 52) u59 59),Z3742⟩,⟨Z1045,(R (R Z1825 u44 44) u52 52),Z2806,Z4034⟩⟩,⟨⟨(R u43 Z478 43),(R Z1291 u58 58),(R u48 Z2025 48),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u70 Z677 70),(R Z1451 u61 61),Z2382,Z3519⟩,⟨Z913,(R u96 Z1633 96),Z2679,Z3784⟩,⟨(R u70 Z1095 70),Z1850,Z2829,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4112,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1148 71),(R u6 Z1912 6),Z2858⟩,⟨(R Z550 u44 44),(R Z1348 u59 59),(R u106 Z2156 106),Z3320⟩,⟨(R u71 Z732 71),(R u96 Z1509 96),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3610⟩,⟨(R Z976 u52 52),(R u50 Z1696 50),(R Z2726 u61 61),Z3839⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4166,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1196,(R u70 Z1951 70),Z2910⟩,⟨Z599,Z1385,(R u106 Z2263 106),Z3382⟩,⟨(R u65 Z832 65),(R u96 Z1562 96),(R u121 Z2529 121),Z3663⟩,⟨Z1004,Z1773,Z2757,Z3883⟩⟩,⟨⟨Z433,(R u57 Z1235 57),(R u71 Z1994 71),Z3095⟩,⟨(R u6 Z648 6),(R u96 Z1413 96),Z2317,Z3439⟩,⟨Z876,(R u96 Z1615 96),Z2623,Z3756⟩,⟨(R Z1055 u69 69),Z1832,Z2810,Z4044⟩⟩,⟨⟨(R u43 Z487 43),(R Z1295 u58 58),Z2043,Z3245⟩,⟨(R u7 Z691 7),Z1460,(R u48 (R u43 Z2388 43) 48),Z3563⟩,⟨Z928,(R u96 Z1637 96),Z2683,Z3792⟩,⟨(R u70 Z1102 70),Z1866,Z2836,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4078,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1116 7),Z1880,Z2841⟩,⟨Z503,(R Z1318 u122 122),(R (R Z2063 u72 72) u112 112),(R Z3261 u125 125)⟩,⟨(R u7 Z704 7),Z1471,(R u43 Z2394 43),Z3570⟩,⟨Z937,(R u1 Z1649 1),(R Z2694 u114 114),Z3817⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4154,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1156 71),(R u6 Z1923 6),(R (R Z2884 u52 52) u64 64)⟩,⟨Z566,(R Z1370 u123 123),(R (R u106 Z2166 106) u122 122),Z3333⟩,⟨(R (R Z760 u8 8) u32 32),(R u96 Z1519 96),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3641⟩,⟨Z981,(R u106 Z1724 106),Z2738,Z3859⟩⟩,⟨⟨(R u65 Z399 65),(R u96 Z1207 96),(R u7 Z1967 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z612,(R u96 Z1402 96),Z2276,Z3390⟩,⟨Z845,(R u96 Z1567 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3721⟩,⟨Z1032,(R (R Z1796 u67 67) u107 107),(R Z2777 u62 62),Z4017⟩⟩,⟨⟨(R u106 Z454 106),(R u121 Z1255 121),(R u71 Z2003 71),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u70 Z664 70),(R u96 Z1418 96),Z2329,Z3488⟩,⟨(R (R Z897 u66 66) u114 114),(R u96 Z1622 96),Z2639,Z3762⟩,⟨(R u6 Z1073 6),Z1840,Z2815,Z4049⟩⟩⟩,⟨⟨⟨⟨Z141,Z4087,Z141,Z141⟩,(R u7 Z1127 7),Z1886,Z2846⟩,⟨(R (R Z524 u67 67) u107 107),Z1322,(R u57 (R u43 Z2080 43) 57),(R u96 Z3297 96)⟩,⟨(R u71 Z720 71),(R Z1479 u125 125),(R u43 Z2401 43),Z3577⟩,⟨(R Z947 u67 67),(R u65 Z1673 65),(R Z2699 u114 114),Z3827⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4159,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1176,(R u70 Z1938 70),Z2892⟩,⟨Z575,(R Z1374 u123 123),(R u43 Z2181 43),Z3341⟩,⟨Z792,Z1547,(R u57 (R u50 Z2496 50) 57),Z3651⟩,⟨Z995,(R u43 Z1748 43),(R Z2748 u125 125),Z3863⟩⟩,⟨⟨(R u65 Z409 65),(R u57 Z1223 57),(R u7 Z1974 7),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z619,(R u96 Z1406 96),(R Z2297 u61 61),Z3413⟩,⟨Z856,Z1572,Z2594,Z3735⟩,⟨Z1039,(R (R Z1820 u44 44) u52 52),(R (R Z2801 u114 114) u126 126),Z4031⟩⟩,⟨⟨(R u106 Z466 106),(R u121 Z1261 121),(R u48 Z2016 48),Z3211⟩,⟨(R u70 Z673 70),Z1428,(R u106 Z2360 106),Z3512⟩,⟨Z903,(R u96 Z1628 96),(R Z2645 u123 123),Z3778⟩,⟨(R u70 Z1089 70),Z1847,Z2821,Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4108,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u71 Z1142 71),Z1895,Z2855⟩,⟨Z528,(R Z1344 u59 59),(R u121 Z2107 121),Z3317⟩,⟨(R u71 Z727 71),Z1487,(R (R Z2430 u107 107) u112 112),Z3598⟩,⟨Z952,(R u65 Z1685 65),(R Z2722 u61 61),Z3833⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z4163 u62 62) u126 126),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u96 Z1191 96),(R u70 Z1947 70),Z2907⟩,⟨Z579,Z1379,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3376⟩,⟨(R u65 Z826 65),Z1553,(R u57 Z2503 57),Z3656⟩,⟨Z1001,(R u43 Z1760 43),Z2753,Z3880⟩⟩,⟨⟨Z421,(R u57 Z1231 57),(R u71 Z1988 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R Z628 u69 69),Z1410,Z2304,Z3427⟩,⟨(R Z866 u2 2),Z1578,(R (R Z2618 u52 52) u59 59),Z3743⟩,⟨Z1048,Z1827,Z2807,Z4036⟩⟩,⟨⟨Z480,(R Z1292 u58 58),(R u48 Z2028 48),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u70 Z679 70),(R Z1453 u61 61),(R u48 (R u43 Z2383 43) 48),Z3545⟩,⟨Z916,(R u96 Z1634 96),Z2680,Z3786⟩,⟨(R u70 Z1097 70),Z1851,Z2833,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4137,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1150 71),(R u6 Z1914 6),Z2859⟩,⟨(R Z551 u44 44),Z1354,(R u106 Z2158 106),Z3321⟩,⟨Z735,(R u96 Z1510 96),(R u48 (R Z2457 u44 44) 48),Z3611⟩,⟨(R Z977 u52 52),(R u50 Z1705 50),Z2729,Z3840⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R Z4167 u62 62) u126 126),(R u1 Z383 1),(R u1 Z383 1)⟩,(R u96 Z1198 96),Z1952,Z2911⟩,⟨(R Z601 u5 5),Z1389,(R u106 Z2264 106),Z3384⟩,⟨(R u65 Z834 65),(R u96 Z1563 96),(R u121 Z2531 121),Z3665⟩,⟨Z1013,Z1775,(R u50 Z2759 50),Z3884⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),(R u121 Z1246 121),(R u71 Z1997 71),Z3096⟩,⟨(R u6 Z650 6),(R u96 Z1414 96),(R Z2323 u125 125),Z3443⟩,⟨Z882,(R u96 Z1617 96),Z2624,Z3758⟩,⟨(R Z1056 u69 69),Z1833,Z2811,Z4045⟩⟩,⟨⟨(R u43 Z490 43),Z1298,Z2049,Z3257⟩,⟨(R u7 Z694 7),Z1462,(R u48 (R u43 Z2389 43) 48),Z3564⟩,⟨Z929,(R u96 Z1638 96),Z2690,Z3803⟩,⟨(R u70 Z1103 70),Z1869,Z2837,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4084,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1118 7),Z1881,Z2843⟩,⟨Z506,(R Z1319 u122 122),Z2064,(R Z3262 u123 123)⟩,⟨(R u7 Z706 7),(R Z1476 u125 125),(R u43 Z2395 43),Z3572⟩,⟨Z939,(R u1 Z1653 1),(R Z2695 u114 114),Z3823⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4156 u62 62) u126 126),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1158,(R u6 Z1924 6),(R (R Z2885 u52 52) u64 64)⟩,⟨Z567,(R Z1371 u123 123),(R (R u106 Z2167 106) u122 122),Z3335⟩,⟨(R u96 Z771 96),(R Z1532 u126 126),Z2488,Z3642⟩,⟨Z985,(R u106 Z1730 106),Z2742,Z3860⟩⟩,⟨⟨(R u65 Z402 65),(R Z1212 u72 72),(R u7 Z1968 7),(R u121 Z2942 121)⟩,⟨Z613,Z1403,Z2278,Z3401⟩,⟨Z847,(R u96 Z1569 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3722⟩,⟨Z1034,(R (R Z1797 u67 67) u107 107),Z2782,Z4026⟩⟩,⟨⟨(R u106 Z457 106),(R u121 Z1257 121),(R u71 Z2004 71),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u70 Z667 70),(R u96 Z1419 96),(R u48 Z2331 48),Z3508⟩,⟨Z898,(R u96 Z1623 96),(R Z2641 u123 123),Z3763⟩,⟨(R u6 Z1074 6),Z1841,Z2817,Z4051⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z4088 u62 62) u126 126),Z161,Z161⟩,(R u7 Z1129 7),Z1889,Z2847⟩,⟨(R (R Z525 u67 67) u107 107),Z1330,(R u121 (R u106 Z2096 106) 121),(R u96 Z3299 96)⟩,⟨(R u71 Z721 71),(R Z1480 u125 125),Z2422,Z3578⟩,⟨(R Z949 u67 67),(R u65 Z1676 65),Z2700,Z3828⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4160 u62 62) u126 126),(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1184 u8 8) u32 32),(R u70 Z1940 70),Z2896⟩,⟨Z576,Z1375,(R u43 Z2183 43),Z3351⟩,⟨(R u1 Z798 1),Z1549,(R u57 (R u50 Z2497 50) 57),Z3652⟩,⟨Z998,(R u43 Z1751 43),(R Z2750 u125 125),Z3866⟩⟩,⟨⟨(R u65 Z411 65),(R u57 Z1225 57),(R u7 Z1976 7),Z3052⟩,⟨Z622,(R u96 Z1407 96),(R Z2299 u61 61),Z3417⟩,⟨(R u50 Z858 50),Z1573,Z2606,Z3738⟩,⟨Z1041,(R (R Z1823 u44 44) u52 52),(R (R Z2804 u114 114) u126 126),Z4032⟩⟩,⟨⟨(R Z468 u66 66),Z1263,(R u48 Z2019 48),Z3231⟩,⟨(R u70 Z674 70),Z1431,(R u106 Z2362 106),Z3514⟩,⟨Z905,(R u96 Z1629 96),(R Z2646 u123 123),Z3780⟩,⟨(R u70 Z1091 70),Z1848,Z2823,Z4060⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4109,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1144 71),(R Z1901 u69 69),Z2856⟩,⟨Z532,(R Z1345 u59 59),(R u121 Z2109 121),Z3318⟩,⟨(R u71 Z729 71),(R (R Z1505 u32 32) u62 62),(R (R Z2431 u107 107) u112 112),Z3602⟩,⟨(R Z973 u52 52),Z1687,(R Z2724 u61 61),Z3835⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4164,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1193,(R u70 Z1949 70),Z2908⟩,⟨Z586,Z1383,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3378⟩,⟨(R u65 Z828 65),(R Z1555 u32 32),(R u121 Z2525 121),Z3658⟩,⟨Z1002,(R u43 Z1763 43),(R u50 Z2754 50),Z3881⟩⟩,⟨⟨Z424,(R u57 Z1232 57),(R u71 Z1991 71),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨(R u6 Z642 6),Z1411,Z2306,Z3432⟩,⟨Z872,Z1579,(R (R Z2619 u52 52) u59 59),Z3746⟩,⟨(R Z1051 u69 69),Z1828,Z2808,Z4042⟩⟩,⟨⟨(R u43 Z481 43),(R Z1293 u58 58),Z2038,(R (R Z3236 u59 59) u64 64)⟩,⟨Z682,Z1455,(R u48 Z2385 48),Z3546⟩,⟨Z925,(R u96 Z1635 96),Z2681,Z3787⟩,⟨(R u70 Z1099 70),Z1852,Z2834,Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4138 u62 62) u126 126),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1152 71),(R u6 Z1915 6),(R (R Z2880 u52 52) u64 64)⟩,⟨(R Z552 u44 44),Z1356,(R u106 Z2161 106),Z3327⟩,⟨Z739,Z1512,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3613⟩,⟨Z978,(R (R Z1715 u2 2) u42 42),Z2730,Z3841⟩⟩,⟨⟨(R u1 Z385 1),(R u96 Z1200 96),Z1958,(R u57 Z2926 57)⟩,⟨(R Z602 u5 5),Z1390,(R u106 Z2265 106),Z3385⟩,⟨(R u65 Z835 65),(R u96 Z1564 96),(R u121 Z2532 121),Z3716⟩,⟨Z1019,Z1778,(R u50 Z2760 50),Z3885⟩⟩,⟨⟨Z448,(R u121 Z1249 121),(R u71 Z1999 71),Z3097⟩,⟨(R u6 Z651 6),Z1415,(R Z2325 u125 125),Z3469⟩,⟨(R (R Z894 u66 66) u114 114),(R u96 Z1618 96),Z2627,Z3759⟩,⟨Z1057,Z1834,Z2812,(R (R Z4046 u62 62) u126 126)⟩⟩,⟨⟨(R u43 Z493 43),Z1301,(R (R Z2059 u72 72) u112 112),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u7 Z695 7),Z1465,(R u48 Z2390 48),Z3566⟩,⟨Z931,(R u96 Z1639 96),Z2691,Z3805⟩,⟨Z1105,(R Z1874 u5 5),Z2838,Z4074⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
