import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2462923 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3277151) (lf 286725) (lf 286725)) (lf 1333091880732508168) (lf 1035941177416278150) (lf 1117024664621465800)) (node (node (lf 139273) (lf 12483338298) (lf 139273) (lf 139273)) (lf 91882494582086001678942224) (lf 14027448523) (lf 7584210993)) (node (node (lf 7896026205551422750854) (lf 14362484822) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107974297) (lf 972895731106496662) (lf 17249018097)) (node (node (lf 6375596059) (lf 117660227125306) (lf 6375596059) (lf 6375596059)) (lf 4228341807) (lf 16980353229) (lf 3244331))) (node (node (node (lf 1351813) (lf 3162479) (lf 1351813) (lf 1351813)) (lf 10994520702001000833058) (lf 128107132035269) (lf 1071985919098699946)) (node (node (lf 10403094675) (lf 16644087928) (lf 10403094675) (lf 10403094675)) (lf 12282405043) (lf 16174948557) (lf 811059)) (node (node (lf 119309428007061) (lf 102264782405656) (lf 119309428007061) (lf 119309428007061)) (lf 33539064487963) (lf 136903762026697) (lf 3178761)) (node (node (lf 10805813401) (lf 17047289928) (lf 10805813401) (lf 10805813401)) (lf 1144019320927797406) (lf 140752254075040) (lf 3424567))) (node (node (node (lf 6198790635083801870468) (lf 3375481) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686315) (lf 12175328519692063703115) (lf 1024045)) (node (node (lf 83418980840616371454885892) (lf 13422362631) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103916265447603) (lf 14698602707) (lf 141303956054201)) (node (node (lf 120407194820755) (lf 117659019165736) (lf 120407194820755) (lf 120407194820755)) (lf 855786745484361882) (lf 12765570287955625000986) (lf 3178773)) (node (node (lf 3557138469) (lf 126458467762266) (lf 3557138469) (lf 3557138469)) (lf 1613893) (lf 811077) (lf 3490115))) (node (node (node (lf 385041) (lf 1105925) (lf 385041) (lf 385041)) (lf 7449600047) (lf 14832738507) (lf 132507192058063)) (node (node (lf 47832447000599) (lf 16912449543) (lf 47832447000599) (lf 47832447000599)) (lf 1396146124410372118) (lf 8117540287063797563540) (lf 141304358887615)) (node (node (lf 10805813403) (lf 136351522422836) (lf 10805813403) (lf 10805813403)) (lf 68723570810909) (lf 68725718556749) (lf 3211553)) (node (node (lf 88859811084653856798556166) (lf 138554572243056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1630279) (lf 131407143297191) (lf 3375445)))) (node (node (node (node (lf 548899) (lf 3375461) (lf 548899) (lf 548899)) (lf 128105521160359) (lf 40136939708425) (lf 1117024664621220008)) (node (node (lf 1187977) (lf 14228168788) (lf 1187977) (lf 1187977)) (lf 1080961229026328720) (lf 16040714443) (lf 132507192074449)) (node (node (lf 18143619768329) (lf 15704342545) (lf 18143619768329) (lf 18143619768329)) (lf 136901614297241) (lf 119311441764553) (lf 3219847)) (node (node (lf 86441664369572614550798358) (lf 131953878499386) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 34638576148527) (lf 9298154428528259072156) (lf 3244337))) (node (node (node (lf 188423) (lf 3309935) (lf 188423) (lf 188423)) (lf 129205167055019) (lf 128107132035209) (lf 7584178221)) (node (node (lf 12013723795) (lf 2080901) (lf 12013723795) (lf 12013723795)) (lf 12282388627) (lf 5839167571) (lf 1859763)) (node (node (lf 7969822186296669536392) (lf 119856968712216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11584825526706189451290) (lf 14564270233) (lf 3195149)) (node (node (lf 3422855203) (lf 128657088397396) (lf 3422855203) (lf 3422855203)) (lf 4094042145) (lf 1859683) (lf 3359035))) (node (node (node (lf 9887797121271134814212) (lf 3473785) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12685025453) (lf 119860593524939) (lf 62129856897103)) (node (node (lf 99516339658901) (lf 14362001415) (lf 99516339658901) (lf 99516339658901)) (lf 846777897163571364) (lf 1744981) (lf 140754200232120)) (node (node (lf 981871590655615122) (lf 131952670539816) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094124061) (lf 121510733373595) (lf 3277079)) (node (node (lf 98967590576260) (lf 138553095848026) (lf 98967590576260) (lf 98967590576260)) (lf 5167947843) (lf 195719646969892) (lf 3375433))) (node (node (node (lf 9961593105864873607174) (lf 1187845) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11745452199) (lf 990906280989769924) (lf 140203773485287)) (node (node (lf 87421443301523) (lf 10201735192) (lf 87421443301523) (lf 87421443301523)) (lf 101717107957911) (lf 990910679573102740) (lf 140754603065534)) (node (node (lf 10805813397) (lf 109963377180726) (lf 10805813397) (lf 10805813397)) (lf 139100906021045) (lf 14832853205) (lf 3227941)) (node (node (lf 127005875314855) (lf 17047715964) (lf 127005875314855) (lf 127005875314855)) (lf 56630151028807) (lf 1071984270166769830) (lf 3490133)))) (node (node (node (node (lf 9798992004) (lf 3506533) (lf 9798992004) (lf 9798992004)) (lf 8560081976655523119240) (lf 1477224663142137864) (lf 7181459531)) (node (node (lf 1204243) (lf 14630821978) (lf 1204243) (lf 1204243)) (lf 3557187619) (lf 62127843434569) (lf 141303419117745)) (node (node (lf 1261025489527685128) (lf 16643981329) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 136901614182553) (lf 16711885015) (lf 3326211)) (node (node (lf 10671579287) (lf 116561655005256) (lf 10671579287) (lf 10671579287)) (lf 105015911309471) (lf 1576312102153994270) (lf 3375413))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (lf 3288703019) (lf 8560262142083443769480) (lf 8389484621)) (node (node (lf 29138736029715) (lf 10201653272) (lf 29138736029715) (lf 29138736029715)) (lf 33538661834789) (lf 6107619411) (lf 3080313)) (node (node (lf 50031738724379) (lf 136349643374616) (lf 50031738724379) (lf 50031738724379)) (lf 105016045559963) (lf 1794139) (lf 3326221)) (node (node (lf 1351717) (lf 17047388244) (lf 1351717) (lf 1351717)) (lf 1441185969645944864) (lf 811043) (lf 3309887))) (node (node (node (lf 1286277) (lf 3219847) (lf 1286277) (lf 1286277)) (lf 3288719399) (lf 630859) (lf 13503521126143666798638)) (node (node (lf 7822122132367603810436) (lf 15435874311) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 846777897163456660) (lf 1531274456545771588) (lf 8389369917)) (node (node (lf 6241361947) (lf 102266661453876) (lf 6241361947) (lf 6241361947)) (lf 68723570860085) (lf 990912328639266970) (lf 3522841)) (node (node (lf 30239724216359) (lf 136354877866086) (lf 30239724216359) (lf 30239724216359)) (lf 5704851525) (lf 1612349146651181126) (lf 3162443))) (node (node (node (lf 1302663) (lf 10201636888) (lf 1302663) (lf 1302663)) (lf 16040452263) (lf 7449747535) (lf 140203773485231)) (node (node (lf 118208171548823) (lf 12215001142) (lf 118208171548823) (lf 118208171548823)) (lf 105015642742935) (lf 52232641372183) (lf 141304359002353)) (node (node (lf 14832345237) (lf 126456051843126) (lf 14832345237) (lf 14832345237)) (lf 139100905971869) (lf 121510733455565) (lf 3309863)) (node (lf 1035927981531652230) (lf 56630687883331) (lf 132506789404841) (lf 3473751)))) (node (node (node (node (lf 303109) (lf 3457383) (lf 303109) (lf 303109)) (lf 1400875) (lf 114912455614601) (lf 130857656139978)) (node (node (lf 1812127763) (lf 15704563818) (lf 1812127763) (lf 1812127763)) (lf 3691405331) (lf 14027448521) (lf 1153054011731607728)) (node (node (lf 101715631349911) (lf 2080785) (lf 101715631349911) (lf 101715631349911)) (lf 1116994424628641944) (lf 136903762043033) (lf 3482023)) (node (node (lf 2214846489) (lf 128656283091016) (lf 2214846489) (lf 2214846489)) (lf 140200551833775) (lf 17248788641) (lf 3506485))) (node (node (node (lf 79790579942186610048679940) (lf 3473779) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 401453) (lf 50033081278531) (lf 925741)) (node (node (lf 46731190542357) (lf 12214255623) (lf 46731190542357) (lf 46731190542357)) (lf 1387141674136125476) (lf 6107586579) (lf 3080313)) (node (node (lf 10404368998033204142098) (lf 100066832859176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911211163) (lf 52232909905947) (lf 3260687)) (node (node (lf 3557072931) (lf 131955757547606) (lf 3557072931) (lf 3557072931)) (lf 5033730115) (lf 7181459523) (lf 3440961))) (node (node (node (lf 1679517) (lf 3441021) (lf 1679517) (lf 1679517)) (lf 4228243499) (lf 630853) (lf 140203907735787)) (node (node (lf 30238247673875) (lf 16107044871) (lf 30238247673875) (lf 30238247673875)) (lf 30239992635415) (lf 1531274456545656852) (lf 17181941948)) (node (node (lf 4093878293) (lf 119858847760436) (lf 4093878293) (lf 4093878293)) (lf 8389107765) (lf 68725718605909) (lf 3277083)) (node (node (lf 56628003266595) (lf 136355146301546) (lf 56628003266595) (lf 56628003266595)) (lf 112163609419908) (lf 13208364209366475784230) (lf 3408207))) (node (node (node (lf 1695903) (lf 12080685108) (lf 1695903) (lf 1695903)) (lf 7583703087) (lf 6375989319) (lf 9372026984762097385646)) (node (node (lf 118209782145171) (lf 13422960712) (lf 118209782145171) (lf 118209782145171)) (lf 828762948696850582) (lf 1540282755446259734) (lf 17249067249)) (node (node (lf 2214846487) (lf 138550679928886) (lf 2214846487) (lf 2214846487)) (lf 1135011022429847708) (lf 139103053766813) (lf 3457321)) (node (lf 26940786663433) (lf 127007486189767) (lf 136905372803273) (lf 3391835))))) (node (node (node (node (node (lf 286727) (lf 3318163) (lf 286727) (lf 286727)) (lf 1333091880732491784) (lf 1035945575462789254) (lf 1117024664621465768)) (node (node (lf 270353) (lf 13422362629) (lf 270353) (lf 270353)) (lf 132503030849705) (lf 14027448519) (lf 7583965233)) (node (node (lf 1253401) (lf 14630920282) (lf 1253401) (lf 1253401)) (lf 136901614297269) (lf 118761685827734) (lf 3162371)) (node (node (lf 4228112407) (lf 119859250413626) (lf 4228112407) (lf 4228112407)) (lf 4228341791) (lf 16980353181) (lf 3260715))) (node (node (node (lf 1613957) (lf 3211631) (lf 1613957) (lf 1613957)) (lf 10994736874783114616866) (lf 128107668906181) (lf 925803)) (node (node (lf 12013707411) (lf 16912449541) (lf 12013707411) (lf 12013707411)) (lf 12550840499) (lf 16174948553) (lf 679987)) (node (node (lf 101715631349897) (lf 109961363914776) (lf 101715631349897) (lf 101715631349897)) (lf 94902964506261946789871642) (lf 119311307448473) (lf 3211529)) (node (node (lf 725166411895472272) (lf 117661971955796) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228358193) (lf 140752254009504) (lf 3473719))) (node (node (node (lf 7379382255801213173892) (lf 3408249) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11611234469) (lf 129206509478091) (lf 13429788193594112835628)) (node (node (lf 117108257235091) (lf 13422878792) (lf 117108257235091) (lf 117108257235091)) (lf 103916265447573) (lf 14430134419) (lf 136904835801273)) (node (node (lf 120409073901723) (lf 119858042454056) (lf 120409073901723) (lf 120409073901723)) (lf 1548349) (lf 12765561280206010400794) (lf 3227925)) (node (node (lf 88253503491431971867082756) (lf 128657491050586) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 46734143692867) (lf 811045) (lf 3178821))) (node (node (node (lf 647185) (lf 1089543) (lf 647185) (lf 647185)) (lf 11879702699) (lf 14027432133) (lf 132507192058031)) (node (node (lf 47832446984211) (lf 16912539772) (lf 47832446984211) (lf 47832446984211)) (lf 1396149973036613654) (lf 990910679573217428) (lf 17181958382)) (node (node (lf 10537361557) (lf 138550545711156) (lf 10537361557) (lf 10537361557)) (lf 95509714816837451367415836) (lf 68725718556701) (lf 3244321)) (node (node (lf 88859811120685952352403462) (lf 17047617648) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 47833655337027) (lf 1071984270166999238) (lf 3391829)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716705222821) (lf 1477224663142154308) (lf 1925227)) (node (node (lf 1319057) (lf 14362001413) (lf 1319057) (lf 1319057)) (lf 1466419) (lf 16040714439) (lf 141303419314385)) (node (node (lf 18143619751945) (lf 15704662122) (lf 18143619751945) (lf 18143619751945)) (lf 101716973658265) (lf 136903762043093) (lf 3227907)) (node (node (lf 10805829787) (lf 136351925076026) (lf 10805829787) (lf 10805829787)) (lf 34638576148511) (lf 52232909938767) (lf 3260721))) (node (node (node (lf 319495) (lf 3342703) (lf 319495) (lf 319495)) (lf 102266259734699) (lf 7969930299079227113608) (lf 1024107)) (node (node (lf 12013756563) (lf 1187847) (lf 12013756563) (lf 12013756563)) (lf 12550824083) (lf 6107603027) (lf 1728691)) (node (node (lf 7969822190145161576584) (lf 126454038577176) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11584834533905444192282) (lf 16711884953) (lf 3244301)) (node (node (lf 2886000675) (lf 131955623329876) (lf 2886000675) (lf 2886000675)) (lf 1441185969645944864) (lf 843875) (lf 3391803))) (node (node (node (lf 1286289) (lf 3506553) (lf 1286289) (lf 1286289)) (lf 12684992677) (lf 128656686547147) (lf 62129856897071)) (node (node (lf 117110136316053) (lf 14362402902) (lf 117110136316053) (lf 117110136316053)) (lf 846777897163571348) (lf 51132995624981) (lf 136904768684216)) (node (node (lf 2214830107) (lf 138549740404776) (lf 2214830107) (lf 2214830107)) (lf 8389107771) (lf 120960977617098) (lf 3408153)) (node (node (lf 1368103) (lf 17047437402) (lf 1368103) (lf 1368103)) (lf 5704818755) (lf 1892455) (lf 3408201))) (node (node (node (lf 1302673) (lf 1089553) (lf 1302673) (lf 1302673)) (lf 12819226795) (lf 1695823) (lf 131407411994831)) (node (node (lf 100615582834835) (lf 11275477032) (lf 100615582834835) (lf 100615582834835)) (lf 105015777091751) (lf 1761367) (lf 140754603065534)) (node (node (lf 12684894365) (lf 116560447045686) (lf 12684894365) (lf 12684894365)) (lf 139100906021037) (lf 14832853197) (lf 3162407)) (node (lf 127005875364007) (lf 56630687899719) (lf 1071983720075411622) (lf 3539285)))) (node (node (node (node (lf 1089541) (lf 3539301) (lf 1089541) (lf 1089541)) (lf 8560118005452542083208) (lf 128106595147973) (lf 13355938164155175485482)) (node (node (lf 1543675923) (lf 15435874309) (lf 1543675923) (lf 1543675923)) (lf 3557187603) (lf 62127843418185) (lf 1153054011731804368)) (node (node (lf 1261025489527668744) (lf 16644186232) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 833265998702641304) (lf 14564384921) (lf 3350935)) (node (node (lf 12819095707) (lf 117661166649416) (lf 12819095707) (lf 12819095707)) (lf 140200551866551) (lf 14832836817) (lf 3391797))) (node (node (node (lf 1368199) (lf 3359091) (lf 1368199) (lf 1368199)) (lf 3020251173) (lf 8560262142083443753096) (lf 8389484589)) (node (node (lf 46730922074131) (lf 11275395112) (lf 46730922074131) (lf 46730922074131)) (lf 33538661834773) (lf 5839151171) (lf 3080313)) (node (node (lf 50031738740763) (lf 138548666662936) (lf 50031738740763) (lf 50031738740763)) (lf 103916399648923) (lf 52233044189211) (lf 3162383)) (node (node (lf 29139809902627) (lf 119861129461846) (lf 29139809902627) (lf 29139809902627)) (lf 175926021586976) (lf 7181492323) (lf 3350935))) (node (node (node (lf 1417349) (lf 3375485) (lf 1417349) (lf 1417349)) (lf 4228259887) (lf 5436448837) (lf 13503521126143398363182)) (node (node (lf 7822230220957683957892) (lf 15436144742) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1499191) (lf 1531274456545771540) (lf 208915598639164)) (node (node (lf 2214830101) (lf 109963242962996) (lf 2214830101) (lf 2214830101)) (lf 68723570860077) (lf 120410617757850) (lf 3162395)) (node (node (lf 56628003282983) (lf 138553901154406) (lf 56628003282983) (lf 56628003282983)) (lf 5704884293) (lf 1612349146651181094) (lf 3195211))) (node (node (node (lf 1433735) (lf 11274616837) (lf 1433735) (lf 1433735)) (lf 16040583343) (lf 5302214727) (lf 140203773452495)) (node (node (lf 118209782161559) (lf 12482723857) (lf 118209782161559) (lf 118209782161559)) (lf 7010591510958326464662) (lf 1540282755446358086) (lf 17249067261)) (node (node (lf 14832607389) (lf 128655075131446) (lf 14832607389) (lf 14832607389)) (lf 851282596235411612) (lf 139103053766869) (lf 3375401)) (node (lf 1384489) (lf 56630687948871) (lf 136904835915977) (lf 3490135)))) (node (node (node (node (lf 565253) (lf 3539303) (lf 565253) (lf 565253)) (lf 58827831877675) (lf 128107668906183) (lf 130857656139946)) (node (node (lf 3422773267) (lf 16107044869) (lf 3422773267) (lf 3422773267)) (lf 3959840803) (lf 132505178595529) (lf 9445818464106941382832)) (node (node (lf 88520954912905) (lf 2080913) (lf 88520954912905) (lf 88520954912905)) (lf 1116994424494424216) (lf 14564368585) (lf 3514795)) (node (node (lf 2214830105) (lf 131954818023496) (lf 2214830105) (lf 2214830105)) (lf 140200551833759) (lf 17248755921) (lf 3522869))) (node (node (node (lf 79791760533807327459983364) (lf 3506547) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094009381) (lf 58829979607107) (lf 8389533773)) (node (node (lf 46732801155093) (lf 12214919222) (lf 46732801155093) (lf 46732801155093)) (lf 1387141674136125460) (lf 14430150867) (lf 3080313)) (node (node (lf 120407194837147) (lf 102265856147496) (lf 120407194837147) (lf 120407194837147)) (lf 855787295844221098) (lf 50033349713947) (lf 3293455)) (node (node (lf 29140078370853) (lf 136353804124246) (lf 29140078370853) (lf 29140078370853)) (lf 6644342851) (lf 7181459491) (lf 3522881))) (node (node (node (lf 1679533) (lf 3539325) (lf 1679533) (lf 1679533)) (lf 7449468971) (lf 761933) (lf 132507192090831)) (node (node (lf 47830433718291) (lf 16107233392) (lf 47830433718291) (lf 47830433718291)) (lf 34638307581975) (lf 121510599237781) (lf 140754468700348)) (node (node (lf 6241361941) (lf 126455917625396) (lf 6241361941) (lf 6241361941)) (lf 8389107757) (lf 51133398294557) (lf 3522845)) (node (node (lf 56628540137507) (lf 138554169589866) (lf 56628540137507) (lf 56628540137507)) (lf 116561655931012) (lf 128108608643271) (lf 3178833))) (node (node (node (lf 1695919) (lf 12214255621) (lf 1695919) (lf 1695919)) (lf 3288703017) (lf 7449731143) (lf 9372022478413690945710)) (node (node (lf 118209782210711) (lf 14227767313) (lf 118209782210711) (lf 118209782210711)) (lf 855785096552431766) (lf 118211661586583) (lf 141304224751857)) (node (node (lf 4228128799) (lf 17047142454) (lf 4228128799) (lf 4228128799)) (lf 1135011022027194524) (lf 14832804045) (lf 3506473)) (node (lf 26940786647049) (lf 127008023060679) (lf 136905372803241) (lf 3195229))))) (node (node (node (node (node (lf 286739) (lf 3342687) (lf 286739) (lf 286739)) (lf 128104447402149) (lf 1035945575865442438) (lf 1080992019110232232)) (node (node (lf 401425) (lf 13422862408) (lf 401425) (lf 401425)) (lf 132503030833321) (lf 16040730831) (lf 1657386792661942320)) (node (node (lf 18143619768341) (lf 15435874321) (lf 18143619768341) (lf 18143619768341)) (lf 101717107875993) (lf 118211594469526) (lf 3187075)) (node (node (lf 6375596055) (lf 126456320278586) (lf 6375596055) (lf 6375596055)) (lf 4228309039) (lf 139103053717709) (lf 3309867))) (node (node (node (lf 1105927) (lf 3244399) (lf 1105927) (lf 1105927)) (lf 129204361732267) (lf 128106595131529) (lf 8389533803)) (node (node (lf 14161191059) (lf 16912523388) (lf 14161191059) (lf 14161191059)) (lf 12148170899) (lf 8855378520966094717072) (lf 203416228479026)) (node (node (lf 6789122479188201341064) (lf 116558433779736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11584834534455804051498) (lf 136903762026649) (lf 3227913)) (node (node (lf 2617548835) (lf 119860995244116) (lf 2617548835) (lf 2617548835)) (lf 4228358177) (lf 140751985574048) (lf 3506487))) (node (node (node (lf 7379454313395251101828) (lf 3424633) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12684992683) (lf 129207314784459) (lf 1957999)) (node (node (lf 117108525670547) (lf 14227767303) (lf 117108525670547) (lf 117108525670547)) (lf 101716973625493) (lf 14698569875) (lf 140754200363224)) (node (node (lf 120409073868947) (lf 126455112319016) (lf 120409073868947) (lf 120409073868947)) (lf 4094124085) (lf 12765570287405265141786) (lf 3277077)) (node (node (lf 99517413531813) (lf 131956025983066) (lf 99517413531813) (lf 99517413531813)) (lf 4899512387) (lf 6644342821) (lf 3227973))) (node (node (node (lf 385055) (lf 1106053) (lf 385055) (lf 385055)) (lf 11879702695) (lf 14832771277) (lf 140203907735759)) (node (node (lf 47832447049751) (lf 2080775) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579116744491030) (lf 972894631594852500) (lf 140754603065534)) (node (node (lf 12684861595) (lf 17047126068) (lf 12684861595) (lf 12684861595)) (lf 103916399665325) (lf 12839352759550854397980) (lf 3277089)) (node (node (lf 100617059377319) (lf 138555109113976) (lf 100617059377319) (lf 100617059377319)) (lf 56629748359235) (lf 1071984270166999206) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 1204357) (lf 1204357)) (lf 101716705222793) (lf 1477220814650114056) (lf 7449960523)) (node (node (lf 1450129) (lf 14362386518) (lf 1450129) (lf 1450129)) (lf 3691421747) (lf 1071971074416656582) (lf 141303419314353)) (node (node (lf 1261025489527685140) (lf 16107044881) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 136901614280873) (lf 119311441764505) (lf 3260675)) (node (node (lf 10805829783) (lf 138550948364346) (lf 10805829783) (lf 10805829783)) (lf 11732412989545260630046) (lf 52232909938719) (lf 3162419))) (node (node (node (lf 581639) (lf 3408241) (lf 581639) (lf 581639)) (lf 128654538801323) (lf 8560226109437932765320) (lf 876621)) (node (node (lf 7748434236364146507923) (lf 1105937) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 837769598330101906) (lf 5704933443) (lf 15168323762)) (node (node (lf 7969822190145161560200) (lf 128653061865496) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105016045559987) (lf 136903761928345) (lf 3260685)) (node (node (lf 3422871587) (lf 136353669906516) (lf 3422871587) (lf 3422871587)) (lf 175926021685296) (lf 876643) (lf 3440955))) (node (node (node (lf 1417361) (lf 3539321) (lf 1417361) (lf 1417361)) (lf 846773498580123812) (lf 1679437) (lf 61030076833871)) (node (node (lf 117110136348821) (lf 14630469639) (lf 117110136348821) (lf 117110136348821)) (lf 828761849185206420) (lf 46734814781461) (lf 1153058409375531192)) (node (node (lf 1946378261) (lf 17047027752) (lf 1946378261) (lf 1946378261)) (lf 33539064504365) (lf 120960977617050) (lf 3473689)) (node (node (lf 30239321546787) (lf 128658296356966) (lf 30239321546787) (lf 30239321546787)) (lf 46734412161093) (lf 56631493189671) (lf 3457353))) (node (node (node (lf 1433745) (lf 1187973) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 5436465223) (lf 131407411994799)) (node (node (lf 118207768879251) (lf 12080021521) (lf 118207768879251) (lf 118207768879251)) (lf 105015777091735) (lf 52232641470535) (lf 17114710206)) (node (node (lf 14832378013) (lf 117659958689846) (lf 14832378013) (lf 14832378013)) (lf 139100906021021) (lf 16980353243) (lf 3211559)) (node (lf 819750800968704134) (lf 47834057990211) (lf 136905372803303) (lf 3359063)))) (node (node (node (node (lf 73733) (lf 3359079) (lf 73733) (lf 73733)) (lf 8560118009301034123400) (lf 110514274869385) (lf 131407411962059)) (node (node (lf 1812111379) (lf 15436128358) (lf 1812111379) (lf 1812111379)) (lf 3959873587) (lf 12396576851988690042896) (lf 1153054011731804336)) (node (node (lf 101715094462613) (lf 16912449553) (lf 101715094462613) (lf 101715094462613)) (lf 1116994424628740264) (lf 136903762043081) (lf 3416479)) (node (node (lf 12819095703) (lf 119860189937736) (lf 12819095703) (lf 12819095703)) (lf 140200551866543) (lf 17248788697) (lf 3424565))) (node (node (node (lf 1630343) (lf 3391859) (lf 1630343) (lf 1630343)) (lf 368683) (lf 1663051) (lf 1024113)) (node (node (lf 46732801122323) (lf 12080021511) (lf 46732801122323) (lf 46732801122323)) (lf 29140480991253) (lf 5839151123) (lf 3080313)) (node (node (lf 50031738707987) (lf 17046896664) (lf 50031738707987) (lf 50031738707987)) (lf 103916399583387) (lf 51133398278171) (lf 3211535)) (node (node (lf 2751766563) (lf 126458199326806) (lf 2751766563) (lf 2751766563)) (lf 175925887369248) (lf 6913024067) (lf 3375425))) (node (node (node (lf 1679493) (lf 3391869) (lf 1679493) (lf 1679493)) (lf 7449485359) (lf 6241787981) (lf 13503516619794991923246)) (node (node (lf 7822230220957885309060) (lf 15704342535) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 34638307680295) (lf 1531270608053633044) (lf 141304224522429)) (node (node (lf 4093911069) (lf 116560312827956) (lf 4093911069) (lf 4093911069)) (lf 4094074925) (lf 1810525) (lf 3195163)) (node (node (lf 56628540153895) (lf 17047535718) (lf 56628540153895) (lf 56628540153895)) (lf 97926090784102505085681668) (lf 1612345298024710182) (lf 3244363))) (node (node (node (lf 1695879) (lf 11275378728) (lf 1695879) (lf 1695879)) (lf 1450033) (lf 6375989323) (lf 140203773452463)) (node (node (lf 100615985488019) (lf 12483436602) (lf 100615985488019) (lf 100615985488019)) (lf 855785096552530086) (lf 1540282755446358038) (lf 141304358969585)) (node (node (lf 1302559) (lf 131953610063926) (lf 1302559) (lf 1302559)) (lf 1135011022429913260) (lf 121510733455517) (lf 3408169)) (node (lf 26940786663461) (lf 98530627489893313900199942) (lf 136904835915945) (lf 3539287)))) (node (node (node (node (lf 1122437) (lf 3391851) (lf 1122437) (lf 1122437)) (lf 58827831894059) (lf 119310502125705) (lf 130857655943338)) (node (node (lf 82814444134824463330082835) (lf 16107217008) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959840787) (lf 16174948559) (lf 1153054011328954544)) (node (node (lf 101715631349909) (lf 98966247473176) (lf 101715631349909) (lf 101715631349909)) (lf 1531963) (lf 16711885013) (lf 3547567)) (node (node (lf 10625473221738958618640) (lf 136352864600136) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 860289795624386718) (lf 140752254075088) (lf 3359031))) (node (node (node (lf 79791760605864921497911300) (lf 3539315) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 368677) (lf 12175256455500821782594) (lf 8389533741)) (node (node (lf 46732801187861) (lf 12482723847) (lf 46732801187861) (lf 46732801187861)) (lf 1387137825643986964) (lf 14698586323) (lf 141303956185305)) (node (node (lf 120409073885339) (lf 109962437656616) (lf 120409073885339) (lf 120409073885339)) (lf 855787295844221082) (lf 12765570287955625001034) (lf 3326223)) (node (node (lf 3020234789) (lf 138552827412566) (lf 3020234789) (lf 3020234789)) (lf 5033746499) (lf 15772475619) (lf 3547567))) (node (node (node (lf 918828892453732484) (lf 3383707) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228243495) (lf 14027432139) (lf 132507192090799)) (node (node (lf 30238650343447) (lf 16643981319) (lf 30238650343447) (lf 30238650343447)) (lf 1396149973036711974) (lf 121510330671253) (lf 140754468700348)) (node (node (lf 6241624093) (lf 128654940913716) (lf 6241624093) (lf 6241624093)) (lf 8389107741) (lf 68725718605901) (lf 3522847)) (node (node (lf 56628540203047) (lf 17047568490) (lf 56628540203047) (lf 56628540203047)) (lf 116561924366468) (lf 131407277777095) (lf 3211601))) (node (node (node (lf 927837191354318982) (lf 12214902838) (lf 927837191354318982) (lf 927837191354318982)) (lf 7583703085) (lf 7449862223) (lf 1974385)) (node (node (lf 6715326495144419672198) (lf 14228267092) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855784546461073558) (lf 118761685926086) (lf 17249050873)) (node (node (lf 6375612447) (lf 109963645616186) (lf 6375612447) (lf 6375612447)) (lf 1564735) (lf 16980353237) (lf 3522857)) (node (lf 1333091880732508196) (lf 127008023109831) (lf 132506789159081) (lf 3277149))))) (node (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (lf 97318121824393) (lf 1646665) (lf 1117020816129196200)) (node (node (lf 663569) (lf 14227767301) (lf 663569) (lf 663569)) (lf 797232803100295312) (lf 13893198023) (lf 141303419363561)) (node (node (lf 13745439023113) (lf 15436226662) (lf 13745439023113) (lf 13745439023113)) (lf 136901614297257) (lf 14564384981) (lf 3195139)) (node (node (lf 6375858207) (lf 128655343566906) (lf 6375858207) (lf 6375858207)) (lf 4228309023) (lf 139103053717661) (lf 3211569))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (lf 129205167038635) (lf 128107668971721) (lf 7584178253)) (node (node (lf 10403111059) (lf 2080773) (lf 10403111059) (lf 10403111059)) (lf 12550856883) (lf 1728595) (lf 1859795)) (node (node (lf 7969714099905612644488) (lf 117657945423896) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11584834534455804051482) (lf 16711885001) (lf 3178765)) (node (node (lf 2885984291) (lf 126458065109076) (lf 2885984291) (lf 2885984291)) (lf 4228259873) (lf 1153042465383121056) (lf 3522871))) (node (node (node (lf 368669) (lf 3449251) (lf 368669) (lf 368669)) (lf 11879686309) (lf 129207314800843) (lf 62129856929895)) (node (node (lf 117110136283283) (lf 14228185172) (lf 117110136283283) (lf 117110136283283)) (lf 6936804533563976614036) (lf 981902380739747986) (lf 140754200363192)) (node (node (lf 837756402579759250) (lf 128654135607336) (lf 837756402579759250) (lf 837756402579759250)) (lf 4094124077) (lf 121510733439179) (lf 3162391)) (node (node (lf 94569275629700) (lf 136354072559706) (lf 94569275629700) (lf 94569275629700)) (lf 46734412128323) (lf 565285) (lf 3227975))) (node (node (node (lf 647199) (lf 139269) (lf 647199) (lf 647199)) (lf 12819243183) (lf 14832738501) (lf 140203907735727)) (node (node (lf 84023517438318590189256710) (lf 2080903) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105015777091763) (lf 990909030104334484) (lf 17181958334)) (node (node (lf 14832345243) (lf 102266795671606) (lf 14832345243) (lf 14832345243)) (lf 103916399665309) (lf 12839492372788972978204) (lf 3178789)) (node (node (lf 127005338443943) (lf 17047683192) (lf 127005338443943) (lf 127005338443943)) (lf 47834058006599) (lf 1044962122311188646) (lf 3473749)))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (lf 6789194545579406164104) (lf 1477224663142154248) (lf 7449960491)) (node (node (lf 1712273) (lf 14630469637) (lf 1712273) (lf 1712273)) (lf 3959857203) (lf 1712209) (lf 132506789224625)) (node (node (lf 1261021641035644936) (lf 16107315312) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614280857) (lf 14564384969) (lf 3293443)) (node (node (lf 12819112095) (lf 17047175226) (lf 12819112095) (lf 12819112095)) (lf 105015911309487) (lf 1576312102422429726) (lf 3277107))) (node (node (node (lf 1122439) (lf 3457393) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 8560262138234951729288) (lf 876589)) (node (node (lf 1220629) (lf 1187975) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 5704933395) (lf 2039929)) (node (node (lf 1269787) (lf 131951596797976) (lf 1269787) (lf 1269787)) (lf 105016045559979) (lf 9150562459341049888920) (lf 3293453)) (node (node (lf 6644097059) (lf 138552693194836) (lf 6644097059) (lf 6644097059)) (lf 175926021685280) (lf 811075) (lf 3277117))) (node (node (node (lf 1679505) (lf 3187075) (lf 1679505) (lf 1679505)) (lf 3288719403) (lf 5167996997) (lf 61030076833839)) (node (node (lf 6641530511650192507012) (lf 14630838362) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 846776247694688404) (lf 51132995510293) (lf 2072701)) (node (node (lf 4093878299) (lf 100067638165556) (lf 4093878299) (lf 4093878299)) (lf 33539064504349) (lf 120960977551514) (lf 3490073)) (node (node (lf 56627600613411) (lf 131956831289446) (lf 56627600613411) (lf 56627600613411)) (lf 5167980613) (lf 61029808136231) (lf 3490121))) (node (node (node (lf 1695889) (lf 10200743941) (lf 1695889) (lf 1695889)) (lf 12819226791) (lf 6376005711) (lf 140203773485263)) (node (node (lf 100615985504407) (lf 12080783412) (lf 100615985504407) (lf 100615985504407)) (lf 105015642841239) (lf 47834326425623) (lf 141304359002361)) (node (node (lf 12684861589) (lf 119858981978166) (lf 12684861589) (lf 12684861589)) (lf 139100905971885) (lf 14832853149) (lf 3227943)) (node (lf 1035923583082487942) (lf 56630151012419) (lf 132506789404873) (lf 3408215)))) (node (node (node (node (lf 172037) (lf 3408231) (lf 172037) (lf 172037)) (lf 8560118009301034107016) (lf 128107132035271) (lf 129207851638955)) (node (node (lf 3422724115) (lf 15704342533) (lf 3422724115) (lf 3422724115)) (lf 3691405347) (lf 12396716465226540220432) (lf 1085498367650955440)) (node (node (lf 119307280507029) (lf 16912621692) (lf 119307280507029) (lf 119307280507029)) (lf 1116994424628740248) (lf 119311441666201) (lf 3449251)) (node (node (lf 1318945) (lf 126457259802696) (lf 1318945) (lf 1318945)) (lf 140200551866527) (lf 17248788689) (lf 3473717))) (node (node (node (lf 40134926082057) (lf 3424627) (lf 40134926082057) (lf 40134926082057)) (lf 3288703013) (lf 58829979623499) (lf 925773)) (node (node (lf 29139004497941) (lf 12080701492) (lf 29139004497941) (lf 29139004497941)) (lf 33538661720085) (lf 6107586627) (lf 3080313)) (node (node (lf 10404224882845128286226) (lf 98967321215016) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015911276699) (lf 51133398212635) (lf 3244303)) (node (node (lf 29140078338083) (lf 128657222615126) (lf 29140078338083) (lf 29140078338083)) (lf 4765294659) (lf 6913024035) (lf 3408193))) (node (node (node (lf 1417373) (lf 3416479) (lf 1417373) (lf 1417373)) (lf 3154468903) (lf 663629) (lf 132507192090855)) (node (node (lf 1237015) (lf 15704580202) (lf 1237015) (lf 1237015)) (lf 34638307680279) (lf 12544200348022960848916) (lf 17181941980)) (node (node (lf 6241394717) (lf 117659824472116) (lf 6241394717) (lf 6241394717)) (lf 4094074909) (lf 51133398294605) (lf 3244315)) (node (node (lf 30239724199971) (lf 131957099724906) (lf 30239724199971) (lf 30239724199971)) (lf 117111747322053) (lf 1612349146650951718) (lf 3342667))) (node (node (node (lf 1433759) (lf 12080021509) (lf 1433759) (lf 1433759)) (lf 3288719401) (lf 7449731147) (lf 8855513644349823500462)) (node (node (lf 118208171532435) (lf 13422362641) (lf 118208171532435) (lf 118208171532435)) (lf 855785096552530070) (lf 1540278906820018198) (lf 17249067257)) (node (node (lf 2214846491) (lf 136351656640566) (lf 2214846491) (lf 2214846491)) (lf 1135011022429913244) (lf 139103053766861) (lf 3424553)) (node (lf 22542605918217) (lf 118211393167559) (lf 128108608430249) (lf 3359067)))) (node (node (node (node (lf 1220741) (lf 3342701) (lf 1220741) (lf 1220741)) (lf 58827831861283) (lf 128106595147913) (lf 129207784521898)) (node (node (lf 10134659219) (lf 16643981317) (lf 10134659219) (lf 10134659219)) (lf 92484965266054652776169490) (lf 14027432137) (lf 811091)) (node (node (lf 119307817394325) (lf 100065759117336) (lf 119307817394325) (lf 119307817394325)) (lf 33539064487979) (lf 14564368537) (lf 3383707)) (node (node (lf 10805829785) (lf 138551887888456) (lf 10805829785) (lf 10805829785)) (lf 1144019321196232862) (lf 120960776274080) (lf 3408183))) (node (node (node (lf 110512261243017) (lf 3252619) (lf 110512261243017) (lf 110512261243017)) (lf 499757) (lf 12175328513094859710530) (lf 1024077)) (node (node (lf 83417800140907063963435012) (lf 12483354682) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1387141674136010772) (lf 14295916691) (lf 141303956185273)) (node (node (lf 102815008776339) (lf 116559507521576) (lf 102815008776339) (lf 102815008776339)) (lf 846779546229620890) (lf 104575551798932480008470554) (lf 3358995)) (node (node (lf 3557105701) (lf 17047404630) (lf 3557105701) (lf 3557105701)) (lf 97322144410151951708749891) (lf 15705358563) (lf 3391811))) (node (node (node (lf 253969) (lf 57349) (lf 253969) (lf 253969)) (lf 7449468967) (lf 13758980293) (lf 140203907735783)) (node (node (lf 47830836387863) (lf 16644104312) (lf 47830836387863) (lf 47830836387863)) (lf 1396149973036711958) (lf 990910679573217476) (lf 16980345020)) (node (node (lf 85837127663781805736280084) (lf 131953475846196) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570810925) (lf 68725718605853) (lf 3178785)) (node (node (lf 88858040197222780681601030) (lf 136355548954736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 954875284611965060) (lf 131407277777063) (lf 3342673))) (node (node (node (lf 1187857) (lf 12482723845) (lf 1187857) (lf 1187857)) (lf 7583703081) (lf 100949364644900102929465414) (lf 7584211025)) (node (node (lf 7895918115861830975622) (lf 14362001425) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107974313) (lf 118761685926038) (lf 17249050865)) (node (node (lf 2080595991) (lf 116560715481146) (lf 2080595991) (lf 2080595991)) (lf 4228341815) (lf 14832803997) (lf 3162411)) (node (lf 1333088032240467976) (lf 963883583378350214) (lf 136904835670185) (lf 3342685))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1acc419885d1081 0x1c5c42c49eb8d4a 0x27be39a806893db 0x1a438388510e69) (w 0x76c0ee89f18016 0x27d61fd84fc93e7 0x1ac24fbc4470a95 0x27ee38f89f99082)) (q (w 0x21743ce49fd8fda 0xb74500c84113ff 0x213c3934a038d6e 0x2c502c0490e06) (w 0x2a504c0bd140f 0x1c1405a8a0b8e06 0x283e32385d2941b 0x1ca602487090e51))) (q (q (w 0x15dc02e4a118e6a 0x2c0e08a049427 0x285e38f87e0942b 0x286638a87e309a5) (w 0xaea50dc5bd0d59 0x1fb250ec7150f26 0x75416e4a17942e 0x288607082de943f)) (q (w 0x1532511c719101d 0xe5c3764a25828a 0x28a64188818944f 0xb742e98a2b8f46) (w 0x39407189f2945b 0x28c642b8842945f 0x1bc43714a339016 0xf042e44a358cca)))) (q (q (q (w 0xe5c1ca807c946f 0x1aac199854c9473 0x205442e87728667 0x28ee37a86e28ee7) (w 0x28f6245827300f9 0x28fe25d850b09fd 0x1b22520c4610dad 0x291637b8a438a56)) (q (w 0x2052523c3d10b91 0x17543c88a4990ba 0xa340ea82bd1497 0xa3c1a882b8949b) (w 0x1d644138782949f 0x179c35385008f07 0x29461fd85f30a2a 0x294e206846d0821))) (q (q (w 0x17b452ac7010d89 0xa8418182f894af 0x6c00a8a5294b3 0x28c6518879294a7) (w 0xfcc2794a5b8d6e 0x1f1a52ec4b10b16 0x11f42e847c7907e 0x172252fc3f309e6)) (q (w 0x1aea530c4d50d3e 0x299638c8a639092 0x1c6c3e74a678f9a 0x29ae40585c894d3) (w 0x17a2532ca650ef1 0x1a92536c5ef0cbe 0x1c7c3d44a6f8516 0x1dbe41f876e8f53))))) (q (q (q (q (w 0x217c03481e30e6e 0x2122000c8670002 0x17220f1c7cd1062 0x1c54405885f8b56) (w 0xfa42e848679086 0x28ce51986b694e3 0x29244204a738b92 0x288c3cb4a758ba2)) (q (w 0x16ac15e85c914ef 0x29ee18686ca94f3 0x1e6253ec8570fc5 0x2a063f48a7f900e) (w 0x135440788310fcd 0x2a161f085009507 0x29aa543c6fd0d91 0x1c6c3f44a6b8e2a))) (q (q (w 0xbe2545c4d51513 0xaf2546c2a105fe 0x1adc42188570f26 0x2a4642186b4951f) (w 0x2a563f18a938e2a 0x15323cdc71d0f35 0xbfc1794a978ad2 0x296c15c42f38542)) (q (w 0x2a5e25e8a969533 0x7fa54dc9fb0f39 0x21cc00c801514ca 0x12ec28384fe94cb) (w 0x2a7e38a8816953b 0x1402550c9ff0f21 0x1dd2551c50b0976 0x105c2004a6b94d6)))) (q (q (q (w 0x169428184830d8a 0x2152552c5110dee 0x2aa64218aa790ae 0x1b92555c6bb0da6) (w 0xbfc5324aad8cbe 0x1e4442e883294cb 0x1c643bc4aaf8d4a 0x2ace1a586d29563)) (q (w 0x2ad6150830305ed 0x224a55bc4a909a9 0x103443983eb03d2 0x1c543ba87cb03fe) (w 0x220c25484d50fc6 0x1b2428e8527110e 0x5c00a8a590606 0x2ada55cc01b0032))) (q (q (w 0xcf255dc01b002e 0x17b40f74abd86d2 0x1d564288754957f 0x29ea560c2a30679) (w 0x21143594ac38bfe 0x2b1e3dc8ac58e2e 0x2b2642288470f71 0x21123a9c84f0ea5)) (q (w 0x21743da4acb8e2e 0xf5c26f47b58f3a 0x2b3e1fd8502959b 0x1d3a568c5f90d89) (w 0x215c4054ad3900e 0x103256ac7cb1017 0x129c27f4ad787c2 0x1e4a56dc4d515b3)))))) (q (q (q (q (q (w 0xc0c3644add90ae 0x2b862f686c495bf 0x1f2571c6f7114d 0x7a45464ae584de) (w 0x2ba61fd85e295cf 0x80a575c6730dc5 0x224c13f85ab14d6 0x17e42f988731136)) (q (w 0x5436486c5060e 0x2ae2535c01b0032 0xcf255cca590396 0x1792576c2a70726) (w 0x16ac2ea4aef83d2 0x1742579c3eb15e3 0x27b43f24af58b56 0x27b64f6879495ef))) (q (q (w 0x2be600d801910bd 0x1dda4f6c9ed0da5 0x1c743be4777908e 0x1c7c40a8af08efb) (w 0x5c56d4afb93f2 0x63c5524adb8036 0x1b8c51e85dd15fb 0x218428186c50dce)) (q (w 0xcf22eec8a710d2 0x35c2ee4aff8686 0x13522eecae31116 0x14442ee4b018d46) (w 0x2be444945dd9116 0x2c1626084fe9607 0x2583c6a90c35 0x7fc101827707d6)))) (q (q (q (w 0x220c4398a53081a 0x643648a6b060e 0x1f343bc887b0036 0x5c089874d0e32) (w 0x203c57c4001802a 0x1e5c2f687191126 0xea413f82bf1136 0x221a1d4c019002e)) (q (w 0x169c2aa857d09b2 0x10441ac848f1146 0x1e4c3f187cf057e 0x1dd43bd87150e36) (w 0x220c43983a90406 0x1b243628a6b060e 0x6c00c8017002a 0x40cb8adf10ee))) (q (q (w 0x1b64451400190f6 0x1e6415f834306b2 0x21dc55d87e90e36 0x5c28e88871572) (w 0x35c57180010032 0x1774070887b01be 0xea61a883268003 0x177654e8adb110d)) (q (w 0x1c4e03487130e79 0x299239ecad70a09 0x1d3617e82f70396 0x143c253873d1105) (w 0x1f8c3e685dd09aa 0x210c42487150e32 0x6c00b80150d66 0x14122eeca9d110e))))) (q (q (q (q (w 0x35c2ee473d894e 0x1776000889f1116 0x6400b828d151d 0x1d36150874c8f9f) (w 0x228c439c6351135 0x1742449c6f30df2 0x29962d98a5387d6 0x15542be8ab31145)) (q (w 0x224c37184850b46 0xe4c1cc887f00fa 0x224e43488610736 0x228c535c6f30db1) (w 0x21dc15f834306b2 0x221c0cb88930e9a 0x21543a78abb0226 0x1c5438d87930fc6))) (q (q (w 0x5435a88431096 0x35c4538019002e 0x38443d8001113e 0x9fc10140018bba) (w 0x1d361878a428bbb 0x7fa449c85d0fd9 0x28ea3b9c5d50ee6 0x72c17c4a438cb2)) (q (w 0x2ae655d888a951f 0x172256bc5bd0bc5 0x2b6e3f38719101e 0x1b22571c30f0d8d) (w 0x72c2f24af9861e 0x18ac44b4b098b52 0x2c361fb85029617 0x1f32533ca670819)))) (q (q (q (w 0x2a5426a4b0f9062 0x2c4e2f785e49623 0x178a58ac69f148d 0x14a42d24b1787f2) (w 0x1bae33386ea9633 0x51a509c5791425 0x152c28280a70af2 0x44a58dc4c10aa6)) (q (w 0x23c34e4b1d806e 0x240428885a4963f 0xf72590c08b011e 0x14444c94b2388ce) (w 0x7a410a4b258a4e 0x2a605480fc964f 0xdd2594c4bd0a99 0xf721bac37700ae))) (q (q (w 0x213c3e8437788be 0x2cb654988549657 0x1b4a597c0bb0575 0x2a242694b3186b2) (w 0x2cd634e890e9667 0x13ca599cb331095 0x1c145054b3787d6 0x12a405d84d29417)) (q (w 0x2cee35889129673 0xbf259ec7270091 0x17dc2f14b3f83d2 0xa3c1a282b89683) (w 0x2d1628389009687 0x20525a3c345075d 0x2d262e989fb93f6 0x240a55bc0bb156d))))))) (q (q (q (q (q (q (w 0x23f426884ab0ada 0x2dc15d4b4b8aaa 0x1c9c3b380490386 0x12e400587030e0a) (w 0x22ac434807f0d46 0x2d3e1c986e6969b 0xa3414788f111ea 0x23c414a88f496a3)) (q (w 0x2d4447782ff06d2 0x240c4748b4d0d4a 0x24045a585730a1a 0x17440d283eb07ca) (w 0x210438f88150ba6 0x20d43c985ad0d6e 0x244c47c87e303e6 0x72c5a447938686))) (q (q (w 0x1b6436b8793041e 0x19ec2fd85fd1226 0x1a6434e89170c8a 0x18ac317862d0b8e) (w 0x234044806f00da 0x6c448585ad011e 0x1be448d47938b96 0x184c228843c9693)) (q (w 0x184e5a48792887b 0x3943c9c28d05bd 0x147447e4b4b870e 0x243a5a8c3d1169b) (w 0x242c3098b538c46 0x66c3a080c08c27 0x1a5a060c1110e0a 0x2d56047808d0cbe)))) (q (q (q (w 0xeb25abc0e109ed 0x8ee11d8237846e 0x1c1a508ca1100d1 0x2dc0864b5990a2) (w 0x10240874b5b8336 0x17c45a94b5d89ee 0x243c5aa891a96bf 0x241c4858b5f0c46)) (q (w 0x1bbc36b46138c26 0x1b40358369073e 0x2d7e14a86a496ab 0x1b5a5b0c36911ea) (w 0x2e45034b638df6 0x22ac434807f0166 0x2d9e29388f896cb 0x18ac48b4b5196a2))) (q (q (w 0x2343118b3496d3 0x242c36086c3011e 0x135405782cc966b 0x2dae2d684a914de) (w 0x240c16684b114dd 0x243c5b1857309b6 0x16b43158623122e 0x242c5b588fd1216)) (q (w 0x2db62568b6489b7 0x2d8c2aa84d909a2 0x18b43118917121e 0x142c47488fd0c56) (w 0x2cd426d89010a32 0x1f8c0d8890b16a2 0x23bc0da81bd106a 0x136e30988eb037e))))) (q (q (q (q (w 0x1364268862d16d9 0xed40fd811296a3 0x2db62aa85a296c7 0x1adc5b7ca0105bd) (w 0x2dce0ea85d496e3 0x168a5bac3c109cd 0x2d4448785550dfe 0x143c47c83d10c46)) (q (w 0x23a4485808f0116 0x24045a288fd0fc6 0x184c47581bd036a 0x2404289890b16d2) (w 0xb3c5b088f0968b 0x1a92090c1210602 0x66c5b14b61853a 0x1c0c38287270092))) (q (q (w 0x1fc1e584cf0016 0x6d40de88ab10d2 0x2dde37f86d696c7 0x245c2aa8623121e) (w 0x2d925bcc90b0c56 0x18b45a884d30796 0x245c09088e916f2 0x12a453781b10c56)) (q (w 0x23bc5a288fd0b5a 0x23ac0de81b5037e 0x242c3f188350c26 0x1ee43a78b6296a3) (w 0x211442587170e36 0x23a406880910d6e 0xd0c47c84d30a52 0xb3416483d1015e)))) (q (q (q (w 0x18b45378b5116d6 0x12c43688fd0952 0x1f8c0d8890b0b5a 0x23ac0df88ef106a) (w 0x136c4898b450c26 0x2c0cd8a0496a3 0x23e401b83c50226 0x22ac434807f0a36)) (q (w 0x2d82502c1b5037a 0xa840804b61896a 0x32c1668125054a 0x22c044806b115e) (w 0x2dae1bf82de96c7 0xa844788b7981c2 0x114c5024b7b8516 0x281601b840d081e))) (q (q (w 0x1cd4100827700d1 0x1c1c17c87090396 0x28141f183e70016 0x3fc0bc80e111e2) (w 0x2bc0638113021e 0x23e401b8b7b059a 0xda447a8b610a36 0x21a403f806b115e)) (q (w 0x1e740da85ad1156 0x1f343bc88410e3e 0x1c6c3a788490e32 0x2d8c47486b71096) (w 0x6c40df88ef09d6 0x23ac41a890b16d2 0x2d1426d89130c26 0x7dc087470796a2)))))) (q (q (q (q (q (w 0x2bc47880e105c2 0xb24168828b0542 0x1c6c3ce874f0e0e 0x1adc420884b0e3e) (w 0x23bc0d88b6311d2 0x13ac30988eb037e 0x2d4426d8913168a 0xdc28d88f88e0f)) (q (w 0x2d4239ac10f0e13 0x1c2630988eb0e12 0x1de61e283e30819 0x1c14393862d0091) (w 0x1c163bc800b0e06 0x44c0cd851b11f2 0x2bc39a80db0e12 0x242c455886900fe))) (q (q (w 0x1f345a881b5037a 0x1c6c3a788490e32 0x184c47586b71096 0x1c2626d8913168a) (w 0x1cd40fb80c10e05 0x12d407082e10016 0xa8453788f10966 0x21a438482cf0516)) (q (w 0x6c448585ad1156 0x6fc47781b5106a 0x1c7c3ce8b510992 0x212c38d874f1082) (w 0x2d1430988eb0d6e 0x1032060c4db1226 0x13bc0fb857316ea 0x240c16f82dd122e)))) (q (q (q (w 0x23d4258837f0c56 0xa2c35582a314de 0x148c16788f111f2 0x30447480cb0602) (w 0x20d40d8890b0b5a 0x1e745a881bf11de 0x1c643e688410e3e 0x23ac38386b71092)) (q (w 0x136c4898b450c26 0xb740fa83ac8183 0xda435188f506fe 0xb041a181b10242) (w 0x16b45b4830111e2 0x1c7c3ce81bf11de 0x211438b87b91082 0x174c48341218d6e))) (q (q (w 0x1b94322865f0e13 0x7d448d890f0de2 0xebc1da837d04fe 0x23e401b87048e37) (w 0x21a403f819b0a36 0x23d45b0871b1156 0x16b4315891706d2 0x1c7c40a81b5037a)) (q (w 0x211438b87b91082 0x1adc42487190f9a 0x23a40df88ef0686 0x2d4438380c10242) (w 0x23ac26d8913168a 0x30648588350c26 0x302090c6450ba5 0x283c48344db9526))))) (q (q (q (q (w 0x72c2fd85f5121e 0x234044820f042e 0x1c1614a82de8c27 0x1c1e087803716cd) (w 0x1c6e26d8b351225 0x23a45bd85111201 0xdfc16f80d7024a 0xb3414582a111e2)) (q (w 0x1cd60d8808b0112 0x1d3e08981fb0755 0x80413f8abf121d 0x1bbc363874f0212) (w 0xbdc0e5837d073e 0x23c41a1837914b2 0x2dec06b80e10592 0x22bc026804b0e0e))) (q (q (w 0x24040d8806d00d6 0x23d439a80af0a22 0x177c384406d91d6 0x1b5434c86c70c8a) (w 0xde45aa890f0396 0xb243118a5905ee 0x20cc5af8a6f11e2 0xf4426a87e10e3e)) (q (w 0x45c47e88f90952 0x1b447485250a5a 0x1cd405785111202 0x234026804b11ea) (w 0x23ac0df88ef011e 0x1362d681b10c26 0x246a036c7010d31 0x38447882f70726)))) (q (q (q (w 0x14ac474870701ae 0xb3405785111202 0x6fc477804d0546 0x244c38d861311d6) (w 0x1e7c3db881709b6 0x30438a874b0eea 0x13648585ad0362 0xafa060c71d0f75)) (q (w 0x1bc436b411794b6 0x177e37886d889b7 0x1b6a309c44b0aa5 0x12a44f546d58ada) (w 0x1c2625484d28e0f 0x291a38dc30d0d8d 0x1914371471d9466 0x1d3e32285d08e6b))) (q (q (w 0xf443ddc4a909a1 0x149c28e88f911fa 0x1f9c35e86d70aaa 0x2d3238cc80f0e32) (w 0x243c2fc88f9148e 0x242c2d687190c46 0x1364858b69009a 0x1a6238cc3d109a1)) (q (w 0x1f36047808d0cb2 0x13d2407c9fd09e9 0x2a543844a0581c2 0x28ce4498840941f) (w 0x203a537c3d111f1 0x6fc42f480f8952 0xdc0df85dc9527 0x2cd60df82be957f)))))))) (q (q (q (q (q (q (q (w 0xf442798a1709a1 0x20d250bc4a907d6 0x2d7c5a2c7ef10ae 0x1c7c41986a4969b) (w 0x1e925a8c28d0e3f 0xc9a5aac7f3100e 0x76c2e94b63868a 0x16f430c4b678b56)) (q (w 0x2cce59986b696d3 0x29dc5234b758176 0x1e825bdc1bf0572 0x2a7c41a47a1908e) (w 0x2df60ea85d2953f 0x1f825bfc0bb0579 0x1c625c0c4d11492 0x2be25c1c7150fc6))) (q (q (w 0xf042724b858a32 0xc540658318970f 0x2e2e18c82cc9713 0x2e361be86450dc9) (w 0x1d3a5c3c0af170d 0xd0c36c474f87c2 0x2e4614682b8971f 0xae2542c0d71509)) (q (w 0x32c0964b93837e 0x2e5e31a890e972b 0x6fc42d879b0571 0x16ac5b94b998da6) (w 0x241c2d9890a9737 0x2c7a5cec65f0cb2 0x21545984b1f811a 0xd4436947158e2a)))) (q (q (q (w 0x1c5c3ca8b92973f 0x2e862588a048e2f 0x184a5d1cb2d1661 0x18ac4854ba5828a) (w 0x2ea625d89f4974f 0x245c5d5c6f9172d 0x10fc2dd86a4975b 0x1c0c3e883210016)) (q (w 0x1c9c576884f11ea 0x264502804911e2 0x8fc23983bd025e 0x23a42288343029e) (w 0x147c369853d0a82 0x13c2aa89170b12 0x22ac03f804b10d2 0x215c41a87f910aa))) (q (q (w 0x1fb427a84f31086 0x240c258884110ba 0xdf45c783ae829f 0x1ee447481050dce) (w 0x1fb427a8845108e 0x29ba190c84110ba 0x134419083bd8a52 0x53c2be88fd0e12)) (q (w 0x1ad442188570fc6 0x240c25885950aaa 0x29d4358414f9236 0x2e7448383eb0643) (w 0x13da2ddc6450cbe 0x16ec34c470387d6 0x23e4047808d172e 0x165428d857d122e))))) (q (q (q (q (w 0x1cdc03445bb9236 0xb7c51782dc8e4f 0xb6e16d85d68fa3 0xef607083bd11d1) (w 0x23d43f6c3690db1 0xb7c146829511de 0x1344373837d077a 0x215c42e87e30f3a)) (q (w 0x12c435a88431082 0x242a1dec9031236 0x197c334890f0c46 0xeb4128806890ab) (w 0x2d9441f83470e6e 0x14a400588e90e16 0x2d842e988f90536 0xf441e983cb0d4a))) (q (q (w 0x134442a89070b56 0x20d440c87b90e12 0x215c41888470fc6 0x1ad44218849108a) (w 0x1914455807f10d2 0x2e0c421407f91ea 0xe4c03f47378d62 0x23c437186e706fa)) (q (w 0x16ec47e8589077a 0x53c2c5858d1236 0x1654025804f0aaa 0x2bd203fc9030962) (w 0x2154483814f87d6 0x205448d86e30c8a 0xf4426887e110ba 0x147429388fd11f2)))) (q (q (q (w 0x1554258807f1226 0x134203fc5951206 0x29fc15d43bd952a 0x12ac39b45bb8fd2) (w 0x244c47e88f90fd3 0x240459085070a1e 0x240c2aa859500fe 0x211625d84fc80ff)) (q (w 0x169242ac6f30b49 0x20c441748698dfa 0x18d45a4890e905f 0x245c047808b0b4a) (w 0x1bdc48d48ab80fe 0x29be1b4839c945f 0x1b8a53aca290fe1 0x2a563788a7f8cbe))) (q (q (w 0x246a455c57d1155 0x1fc455858910aa 0x23c045804b009e 0x102a03fc56d0097) (w 0xf4426c458987a2 0x1fc31a891690ab 0x2bb633486e29157 0x184a5a4cbad0dc5)) (q (w 0x19645d34613814e 0x245c455890f1692 0x1a8c39b88f89693 0x23c407e82df0a2e) (w 0x2d8606b806b115e 0x2d841c9844b1635 0xf8427e85050c26 0x217440c879d0ba2)))))) (q (q (q (q (q (w 0x1ac442488411062 0x241c1be8645173a 0x2a5447e86e70dc6 0x2d242b986f10f9a) (w 0x1ac037804f0aaa 0x22ac487804b0982 0x184e3de87a680d7 0x1e7642c87a105bd)) (q (w 0x12a3d3ca9b05c5 0x1ac48d47cd8ad2 0x20662848ba880d7 0x2c82035c06b1201) (w 0x1ae0358913145e 0x1e76146879d1661 0xb7a418c6170aa5 0x2032480c3af0f6a))) (q (q (w 0x189448b480d908e 0x1fc4858b1f121e 0x136035804d0b2a 0x1b1258dc2a70d59) (w 0x2d4a026c04d145e 0x136485804d0bda 0x22ae2f688ab121d 0x178a485c6f715d9)) (q (w 0x1f9258fc5bd07fe 0x195c5cb47e5908e 0x22bc0378407163e 0x15b448b88ab09d6) (w 0x136035804d0096 0x23e429383dd0865 0x21b40278569009a 0x22ac025808f0112)))) (q (q (q (w 0x23ac2fd869a809b 0x18d43228037121e 0x20543e585d1081a 0x1f843f1885d10ae) (w 0x2342d583d109a2 0x23a447c83eb011e 0x28bc2d2852b0a4e 0x22c2aa88fd0952)) (q (w 0x1ac0268907011e 0x1fc0258569122e 0x13637786e28097 0xbf2027ca2b05b9) (w 0x2b6c268406f8726 0x205614782b88fc7 0x139a410c84f1041 0x13ca455c01f0046))) (q (q (w 0x1cca457c6a5168a 0x2a7c2e84733909e 0xa3c475c3eb0d4a 0x16ac2d689cc920f) (w 0x2a7e225854e921f 0x1b9a56dc1950a09 0x259c03e8b1f8736 0x28e43734b21917e)) (q (w 0xcc03788ba9473 0x28e65908a390062 0x2c86275806b09b5 0x2d1625d850b09c5) (w 0x2d26147828d12cd 0x2a8e5bd8aa3118d 0xa2c147828d1471 0x2d4e28886c49473))))) (q (q (q (q (w 0x1f8a5b0c6f50bf6 0x22ca5c1c1bf07a2 0xc401a88c31546 0x63c0ca8aa49547) (w 0x2a8a552c07d0dce 0x2a9446988d70b66 0x28e432c865f0686 0x2c8451d86650cce)) (q (w 0x2b4251ccb610dea 0x12ac38c4aa38a2a 0x7c01184e48e33 0x2a8c51c85de954b) (w 0x199c34d4a398dea 0xe54372469b8506 0xcc5724b618cce 0x75402785d095cb))) (q (q (w 0x2b5656a840c809f 0x20ce42e883316bd 0x1f40ca8a9515f9 0x1a9257eca351642) (w 0x199c3714835906a 0x1bd437386f515fa 0x2c862fd871a95fb 0xb725afc6f50dcd)) (q (w 0x2e7614a8b9786fe 0x29645af8a6f0bbd 0xcc0388073116e 0x177e51c8afd0062) (w 0x34251cc34b130d 0x29be16682c902de 0xdca57ec6f50d89 0x1725afc05900b6)))) (q (q (q (w 0x1722c1c5810b06 0x28f22c3c5870b0a 0x122c34b4ba78722 0xbd25d4c3ff0906) (w 0x16ac2e94baf83d2 0x2ece34f84f69763 0x26aa5dac4b11349 0x2ecc2e84bb78c6a)) (q (w 0x2ee626086ac9767 0xb825ddc2a30675 0xd025dec5e70396 0x19143764bbf84d2) (w 0x2f0e33486ec9783 0x24925e2c2430675 0x8b419d4bc781c2 0x2f2e01f81249793))) (q (q (w 0x2f362ff852d0d99 0xcea5e7c6231351 0x94416e4bd18452 0xfec56b4bd384a6) (w 0x1f1641f87c495af 0x2a583cb070675 0x1aac19e4b5996b2 0x2f5e25884f297ab)) (q (w 0x1cbe02488030e5d 0xaea5ecc15b0575 0x17aa5edc0b706c2 0x97c16e4bdd8b7a) (w 0xd843694bdf84c2 0x2ece1f58bb297c3 0x1a25f1c4430c31 0x89c19d47338e66))))))) (q (q (q (q (q (q (w 0x2f9e25889a297cb 0x1e5240ec8571039 0x130427e4795908e 0x2fae223848c97d3) (w 0x18625f6c03f0861 0x2fbe22385bd0cd6 0x2fc634a84850d39 0x17aa5f9c4470c31)) (q (w 0x9041444bf587fa 0xdde011837697ef 0x71a5fcc45f0895 0x840e441c78042) (w 0xf7e01183de97f7 0xf721ecc02307b1 0xcc0f743dd8046 0x7c601981f083df))) (q (q (w 0x352144c08d0511 0xc408040d5803e 0x7b601981ec8203 0x3f207fc03101fd) (w 0xd451e40fd8062 0x10e0178042947b 0x68a020c02f0081 0x23414341a38116)) (q (w 0x34e00f80d2850f 0x33a068c01f01a1 0x23c25240cf803e 0x1160178044894b) (w 0x10021edc02307b5 0xd42014401806a 0xffe01a83fe8807 0x2a2202c0350809)))) (q (q (q (w 0x8c59140a98062 0x2360468bf69647 0x2fa0e4c2430391 0x5401e40bf802e) (w 0x125e0438496807b 0xea01cc0150071 0x21c24a403b802a 0xf5600d83d4892b)) (q (w 0x77a1fac02d07e9 0xac0f041df8056 0x70e00c81c283c3 0xa020cec0830339) (w 0xa40734281810a 0x2af61518abc81cf 0x2f325d3c035174d 0x191c5324bcd8622))) (q (q (w 0x2e962628ba497ef 0x27ca5d4c0351751 0x1c2c00549f38056 0x1c36386800a8e17) (w 0x2a387c70f0015 0x1cb4024400b8e22 0x1cae39580488e23 0x1a2024c7310091)) (q (w 0x1cec034472d8e72 0x27639f809c80d3 0x6220afc75b02bd 0x1e3414f41898eba) (w 0xa7e3c7829e8e63 0xefa39cc7c1077d 0x1f6423f43bf8f7e 0x1cee41c86a488ff))))) (q (q (q (q (w 0x1a9239fc8370d49 0x20f4352475b9076 0x1d7640387f28d4b 0x1d4239cc8070e71) (w 0x1ef40af47518f7a 0x6263de818882bf 0x2723c6c85d0fed 0x215c3d5409d90ba)) (q (w 0x1eae42b87f88f1f 0x20d21dfc857077d 0x211c39f47bd90ae 0x1d1e42787468e7f) (w 0x1dfa3b5c84f0ed5 0x213c398477f909e 0x1efe42887d28e63 0x1c923e0c8510ff5))) (q (q (w 0x20fc3a14725907e 0x1da641f87688e87 0x1e2a385c83f0e15 0x209c386478b904e) (w 0x1c4641387108e1b 0x1c3a396c8270e59 0x200c034470f9006 0x2e3d9800a80d3)) (q (w 0x42024c7b30091 0x1d400840318062 0x1ece430801080eb 0x42012c0250021) (w 0xcc008402f805e 0xd601a80108067 0x42038c0710021 0x22b4008407380e6)))) (q (q (q (w 0x1f6646780108fa7 0x423f9c8bf0021 0x234c00847f79166 0x1fee45880108ff3) (w 0x42401c8b70021 0x235c00848079186 0x20d64738010904f 0x4241bc8df0021)) (q (w 0x22ec008483991c6 0x20f646380109077 0x4241fc8cb0021 0x3c03e401191b6) (w 0x1f6432807c801f 0xe201ec0270079 0x9c01d4039804e 0xf6040803c8077))) (q (q (w 0xea01cc0810071 0x74021403b8102 0x10600e80408087 0x232022c01d0089) (w 0x840e4408d84c6 0x98e00987b28393 0xba012c8630049 0x21ac3e9402f803a)) (q (w 0x1f6436807c8f67 0x1fca3e9c8910fb1 0x21d43fb47d99102 0x1fde44a87f88fe7) (w 0x200a3fcc8710ff5 0x221440347fb90f2 0x201e44c88269007 0x20da413c8a91069)))))) (q (q (q (q (q (w 0x229441c48359142 0x20e643e883a906f 0x20fa41dc8891079 0x2274008483d911a) (w 0x20fe3da83ac8023 0xa541bf81d505ba 0x213e1bf83ac908f 0x71a428c28f1725)) (q (w 0x215e16682cb0496 0x13bc170485d818e 0x754277c7bd0baa 0xcc2f548618b56) (w 0x7c1684865806a 0x1640a348918042 0x2176152885c914b 0x22b615284bf0d59))) (q (q (w 0x5c6272817109bd 0x22c649480e112dd 0x112459c00d0559 0x7c16640458112) (w 0x2e6c4bd40898042 0x275a45bc94d13aa 0x22fe31a88bb8c56 0x1402461c62b13b9)) (q (w 0x80a463c0350062 0x18ac4b948cb806e 0x13e607084f8919f 0xeb2469c62b100d) (w 0x187246bc37f0696 0xa5416e4225844a 0x21461a2885091b7 0x210c46fc5ab0f79)))) (q (q (q (w 0x239e1e984d091c7 0x2e6e352879b10a1 0xa3c3de4bfd851e 0x211e13f884697ff) (w 0x240e481800f0fa5 0x3006184852d0d91 0x25ea601c5f30d89 0x116c59e4c0586fe)) (q (w 0x302609a8a06980f 0x1494605c3090d91 0x303e2d687bc981b 0xeb2608ca5b10a1) (w 0x9fc3424c1384fe 0x12dc09989f0982b 0x6ec15c4c178972 0xbda1a6c34d1833))) (q (q (w 0xd1415d4c1b81e6 0x74c0e789f0983b 0x308625b87bc983f 0x3cc27f4c238b72) (w 0x309e25d850d184b 0x2b742e48b870579 0x30a60df8b879016 0x207a615c50b0d89)) (q (w 0x1c2a321c6430092 0x12bc505481f8972 0x2a844284c2d895a 0x1a7c26685c8985f) (w 0xd32618c2bd099b 0x195c2f1434d851e 0x30d62ab88e69867 0x205261bc5730dad))))) (q (q (q (q (w 0x104261cc1bf14b6 0x3c0194c3b806e 0x30fe05e82ba987b 0x1cfa620c28f069e) (w 0x12a427a4c438952 0x4e43c18222988b 0x311e1b986da8f07 0xf1e25683c709a1)) (q (w 0x312625780b51665 0x136461683d31679 0x1ad44218a7d1666 0x95412f81fc9897) (w 0xf4458a84d0989b 0x313e097854c962b 0x2bd2628c3fd1879 0xaa44134c5387c2))) (q (q (w 0x315e2dd870898ab 0x7fa62cc4a9137d 0x282c39281cf0076 0x2f405a8b3d0e56) (w 0x12b42578b5898b7 0x2cf41e38b5898bb 0x318605c80b318bf 0x1032574c5ef15d1)) (q (w 0x2e40894c6387a2 0x319e2d6895c98cb 0x27ba634c3d31421 0x13ca62fc73318be) (w 0x16ac5bd4c6b88f6 0x31be514873a98db 0x31c625780b509a5 0x1304639c5191849)))) (q (q (q (w 0x31de3a98b3c98eb 0x1ca263cc6411679 0x16f42f24c7b8c82 0x54000810e98fb) (w 0x12d427a4001802e 0x1f3c43d4c7f8126 0x159438887fc8f9f 0x94e12982008acb)) (q (w 0x21ee0bf80990271 0x23be477800f0ff5 0x280a640c3cd0821 0x8d41924a0383aa) (w 0x86430d423586a6 0x210c56e8c1c86a7 0x2f6260ec6b50176 0x116c503434f869e))) (q (q (w 0xd3a5ecc5b10b5e 0x280446d434f851e 0x33a500c1d50d66 0x7fa641c1630142) (w 0x1cb43b24c85837e 0x2dc606b8b70990f 0x1ab2644c77f0445 0x112a645c4c50552)) (q (w 0x104c1ec4c8d890e 0x32461a28c12991f 0x13ca649c51513e9 0x224c3e44c958952) (w 0x321e643819c8f93 0x134264bc50d09c5 0x1f242054c998956 0xe041c189f08f93))))))))) (q (q (q (q (q (q (q (q (w 0x32761f5840a9937 0x174a64fc45f07b1 0x802650c5b7039e 0x27d2651c25504be) (w 0x2ec26a4ca58a1e 0x28365068b3c994f 0x4d40988557140d 0x1ef22a2c5450a7a)) (q (w 0x1c8401d4ca98b66 0xb401484f69957 0x22c04785a4995b 0x32c625d84e2995f) (w 0x15f42744cb38afa 0x32d600f80231112 0x22c047806b0b45 0x32de24785a480d7))) (q (q (w 0x135265cc0af09a9 0x15ec1ec4cbb9502 0x32fe24383fe997b 0x330625e856909c5) (w 0x2d14272857b191d 0x331601b8c629987 0x1d6a663c2790759 0x18d44a44cc99512)) (q (w 0x69c11982229997 0x28c651882ba999b 0x334605d8ccf8d6a 0x1502669c09f019d) (w 0xf0426f4cd58956 0x7c01184e899af 0x336e32b85e499b3 0x18fc32083c5140d)))) (q (q (q (w 0x2c435082910b92 0x203415f82b9016e 0xaea66ec3590f2a 0x84a66fc0b10526) (w 0x13da670c1e9060e 0xb82671c4b307c6 0x27ba672c2df04ba 0x3f2673c479030e)) (q (w 0x19cc3764ce98322 0xaec54084d299d7 0x1ef2676c3510ab2 0x30ca677c5b10522) (w 0xe6c07f4c338b7a 0x17540e582f505f2 0x6e450a4cf189d6 0x33ce2be86d6942b))) (q (q (w 0x1cca67ac6a10571 0x66c1da4cf7870e 0x6ac1104cf986ba 0x62c2cf422184ae) (w 0x211e1a5884699f7 0x33f619e82450681 0x1e7a67fc1bf1299 0x340616f8a1d943a)) (q (w 0x24d2681c8170ba5 0x1ef43cf4d0581c2 0x342625184309a0f 0x12a405d85bb09a9) (w 0xb7c1d2810c9a17 0x1f843f589ff0ea2 0xdbc1b8805c874b 0xfc41f989f086e3))))) (q (q (q (q (w 0x343e2fc84329a1b 0x80408883a705c5 0x1fd455887510c26 0xfac01b8b570fe2) (w 0x17521d3c1d501c2 0xb2a53ac4f714ea 0x38c3854d118196 0x344e0ea85b505c2)) (q (w 0x1b9a658c5071961 0x226268ac1a3031e 0xfac44a8669181e 0x1e7c3d2875d16ae) (w 0x221425480e105be 0x1474293888d1112 0x1b24145804d0a22 0x21f4440837f0dde))) (q (q (w 0x20ec61b87d29a2f 0x1d745028c450962 0x3407082df0f4a 0x1aac2858aa49a33) (w 0x34760c9839c9a37 0xa8468fc2a706e5 0x214e38f88529a43 0x1fea691c6350021)) (q (w 0x2acc3ec82a31662 0xf2c5034d25801a 0x34a605e8d2787a6 0xa8c18783791121) (w 0x2212695c05300a2 0x17e43fb87f318da 0x34b600685ed0bf6 0x2a0615c8a8109a1)))) (q (q (q (w 0x1b62697c5ff0d95 0x34c637786e7065a 0x201c1be86690dc9 0x20e415088789a67) (w 0x1fbc5448a051672 0xa2c00687bd0eb6 0x6fc3f94d358952 0x34e61a28d0a9a6f)) (q (w 0x220468b82a10ff6 0x341e888a91a62 0x149c3fc88850516 0x3437e86c90a56) (w 0x34ee446857d1112 0x191469ec6e31151 0x16ac1f585d11a7f 0xf4426887e11492))) (q (q (w 0xb0443c4d418952 0x350e3f181bf0db2 0x16b4403890b1151 0x22542fa87f31a86) (w 0x1bf400683d11a82 0x22342be88890952 0x21f26a0cd3b0aaa 0x1b9c1be82e71442)) (q (w 0x1b1429587f91152 0x13443f089ff1a82 0x12a42aa828b07a2 0x223437e800d1a76) (w 0x1f426a0c57d1112 0xdf4173887d1a0e 0x4c2c588a90dce 0x3516145886b10c6)))))) (q (q (q (q (q (w 0x22cc68c830f10e1 0xa2c3738d3106fa 0x1fe2459c8a910fa 0x351445983091a6a) (w 0x22ce2d584a9001a 0x16ac45983cb1a85 0x300c2ff87f70fe6 0x350440185270d8a)) (q (w 0x22243e984a91a76 0x342aa857d0ada 0x22a2459c6fd111a 0xb0468cc2ad1a62) (w 0x3437e88b30db6 0x14c0288d1e9a63 0x1b6c6988d1f8582 0x3462698c6fd1166))) (q (q (w 0x3466169800d055e 0x21e41518d171151 0x342a68bc2d31a32 0x348441c4d1987a2) (w 0x1b2429587f91a2e 0x1bf445986db1a62 0x22ce0298051001a 0x345e3ad875d16ad)) (q (w 0x22a2690c5ab07d6 0x34d61be8d318dce 0x348444a85ed1a45 0x2214690c4a9001a) (w 0x1b2428e85271112 0x21f4446828b0d8e 0x3445988370542 0x179c33681ec9a77)))) (q (q (q (w 0x16b444a88070bc6 0x1b0c2938885074e 0x1fcc43e888d0d52 0x17cc44a4d41801a) (w 0x3469085ab1006 0x13dc1f08d410d8a 0x22cc41b84a90d4a 0x1d74309800d061a)) (q (w 0x34ec1bf82df0f4a 0x21f407082a31102 0x3486145888d0542 0x1aac69dc51d1549) (w 0x213e13f884e9a83 0x34846a1c6f71151 0x21c2690cd411112 0x34864598d211a56))) (q (q (w 0x1ee2695ca451151 0x9fc1da87178e2e 0xd6418887f30516 0x34843fd88b3106e) (w 0x34c26a2cd2b001a 0x65c0938101032a 0x1b1469680111a8a 0x34ac18483591a86)) (q (w 0xa2c00f801d0a56 0x350444488b3106e 0x34ae0068d210ff6 0x22cc698c635106d) (w 0x1af42cf4d45801a 0x15540cb8d478b46 0x103c2698b1d091e 0x1e645878a8915a6))))) (q (q (q (q (w 0xdc05d84a90f2e 0x1fcc0df82bd07d6 0x17e42fd87f7110a 0x2c7605d800d0bda) (w 0xf446a4c3591a15 0x2c743628527110a 0x1fe46a2889d0e02 0x222469087fb1a56)) (q (w 0x223445988371a82 0xaea459c28b001a 0x2e4a58ec28b06b2 0x1b2c18887f306b2) (w 0x2c7405d88710a32 0x346c444828b001a 0x16c45034b1d9166 0x15843208d218b5e))) (q (q (w 0x1fcc1ac8d2516f6 0x21c428c86cb0622 0x3405d80b5017a 0xa2c43588630026) (w 0x21644598d1b1112 0x34ae4428b1d0f2a 0x22141e881bf14c1 0x29864598d1b1112)) (q (w 0x15342888ce909fd 0x13642aa85590fa6 0x1aac0068311060e 0x35064598d1b1112) (w 0x21d46a085110d95 0x288c5448d2b14c2 0xf4458e87970f32 0x22cc68d8889110a)))) (q (q (q (w 0x15346748b0494c3 0x34942aa85590fa6 0xd6415d879510b2 0x1aac0068311060e) (w 0x22cc68d88890516 0x20e417484fe963b 0x2c743f981bf149a 0x16ac45986ab001a)) (q (w 0x75452582b885d3 0x1fcc43e81bf06b2 0x2ec43883110612 0xfec3fb85ab05d2) (w 0x145421786cb07c2 0x8c00e800d14c2 0x22cc68d88890516 0x2a403c840085d3))) (q (q (w 0x348a054c4ff09fa 0xa2c0068a4b9a5a 0x22cc68d888905d2 0x9fc0fe42e986b2) (w 0x1e5c0ea8ab114c3 0xd0c68f82b910fa 0x1fdc00881bf0db2 0x17cc2fc86c90fe6)) (q (w 0x22cc14585150bfe 0x2c7600682e9106e 0x1b642aa83431501 0xa2c523869f0dae) (w 0x1f4a540c1bf07a2 0x1b6c2aa856d1932 0x2a243cd82b90686 0x6fc54088111026))))))) (q (q (q (q (q (q (w 0xba441b828b0fe6 0x346c44483d1001a 0x2a0658e88851166 0x146468fc3110d91) (w 0xd0c2dd84d89a4b 0x2ec36b86d90aaa 0xa2c5408d250ff2 0xf4400682e9106e)) (q (w 0x22144598d1b1112 0x2a4c3f94a81963a 0x342f685fb0fee 0xaf434f8cba9527) (w 0x2c760df83d1148e 0x2a064598a8116a5 0x84c10b82650511 0x32ee029801d0042))) (q (q (w 0xba441b86fd1501 0x16c450542e9801a 0x350c3624a818b5e 0x2a8c2f680a89a57) (w 0x21e415088b30d56 0x34fc2e940a985d2 0xb743d18a290b56 0x22041bf828b03aa)) (q (w 0x1afc150887d0546 0x3418687f31a56 0x1032696c2e910f2 0x27fc58782df150a) (w 0x12ac26887e10fce 0x1b6c2aa856d0fa6 0xdc1e88635106e 0x34b444a85f3110a)))) (q (q (q (w 0xa2c35580a90022 0xb044598d1b1112 0xc343f9830f0ff2 0xa8c440837f001a) (w 0xba443c82a110fa 0x7b2054cd2b0d7e 0x2a162f185e70cc6 0x346e2f28265050d)) (q (w 0x2a645985110151 0x1441bc8511150d 0x224415188b300a6 0x2a617488790152) (w 0xba6333866500f9 0x87c10e81351a19 0x1d74192832709ee 0xb7c3cf87a50f1e))) (q (q (w 0x1f4c3fc84b101c2 0x6540c98553024a 0x22642258175031e 0x199432c87f700fa) (w 0x1b9c371865f0cce 0x740098055111a 0x1aac4358863003e 0xd0c15188810516)) (q (w 0x34150887d1122 0x13c3f948919a6a 0xf84200841b0426 0x6542d984ff0a0a) (w 0x1fdc0f8807d1132 0x197c33386650cb2 0x8437386e30c8a 0x3414586ab003a))))) (q (q (q (q (w 0x224469a82a110fa 0x7c2be84e6809f 0x2402448c6ab0046 0x4b4094819701ae) (w 0x13e02788a89167 0x22ce00f801d1165 0x1b9a480c1970249 0x65c1d78a8786fa)) (q (w 0xbbc16f887c9a57 0x49406b86e706fa 0x21344ff80c11a56 0x7c00e86b51082) (w 0x3405488350516 0x33443fc42ef9152 0x2a441a828b05de 0xbbe006804f0ff6))) (q (q (w 0x1f4695c3970dcd 0x1f644548b61146a 0xbbc1ac8345106e 0xbbe006804f0ff6) (w 0x2a4696c6b11069 0x224441b4d3f801a 0x1ad44218aa71662 0x7c35584e70aaa)) (q (w 0x3405488350046 0x13c3fd82ef1076 0x1704268404f801a 0x2ba2177ca7d0f7a) (w 0x133c15e48918cae 0x350625889ea95d3 0xb7c44680e31a19 0x21f42828b6703ba)))) (q (q (q (w 0x1b9c1be82e7032a 0x27fc2e985d107c2 0x1acc42488411452 0x1f444c85b302ea) (w 0x199c33286590fee 0x21ac43180130cbe 0x2a441a828b0d56 0x22a4322804f001a)) (q (w 0x186a027c6f91a7a 0x13c45440a98452 0x7041aa82b8809f 0x226637f883685cf) (w 0x20dc006804f1a45 0x7c273857d1a7b 0x351600686ab0046 0x225269ec00d1a79))) (q (q (w 0x16b42d588070cd2 0x1bcc3734d4b801a 0x34f46a7c37d1a9b 0x145c27f4d519152) (w 0x5740ac87089aa7 0x55c0a987089aab 0x1eea6aacd55075e 0x22a26abc45308aa)) (q (w 0x34f41d6834314d6 0x354469f884d0182 0x356637986e294d7 0x1b6419682c10559) (w 0x83c45486f30dce 0x29ac13a827f10ea 0xb4c69e801d0042 0x27fc6a882dd0396)))))) (q (q (q (q (q (w 0x13c0088d3f1082 0xeb2027c28b001a 0x134a0aac3b302aa 0x15542b687d30956) (w 0x17145a142ad801a 0x220414587bd15ba 0x210c53e84d1054e 0x20e415087fb1a7e)) (q (w 0x1f4c2558555009e 0x22240068d3d0ada 0x1bcc45442c19a8a 0xb046238d3d065b) (w 0xa9c150805300a2 0x3402788391a7a 0xb060ea8a2c809f 0x2d5a516c0bb19d9))) (q (q (w 0xf40874a6b87d6 0x1ab42d487bc988f 0x28b62558a2c99db 0xb8269ec5ad13d5) (w 0x147465a4d3f8c26 0x22126a2c00d1076 0x149c44687f91a32 0x346600685110a56)) (q (w 0xfac457c5ab115d 0x2a9625d8aa49aa3 0x3441d851f1969 0x13542e287bc996b) (w 0x1eba6adca7d0956 0x12f427347af8e22 0x8c00f85731abb 0x128c28784329abf)))) (q (q (q (w 0x13da6b0c023003a 0x102a6b1c6b51466 0x4da6b2c3cf08aa 0x2ec1ea4d67812a) (w 0xee3e187210076 0x1f0e1a185550da5 0x340a0ddc1bb0e51 0x2e3c15d4d0383aa)) (q (w 0xf4426c87eb0f36 0x2ec18985ff110a 0x1bf46a286c90d8a 0x40c43e828d055e) (w 0x292c3624d698a22 0xd6443e828d001a 0x22742fc8d609ad7 0x3442a88030c6a))) (q (q (w 0x2ec15d87991512 0x20dc1ac887d051a 0x1b5a6b4c00d1ad2 0x1c046914d6d8dfa) (w 0x346b688371ad6 0x2a944448d690aaa 0x1bf436d4d698a22 0x341a18359106e)) (q (w 0x22a437b85a09ad7 0x1e64569810d032e 0x13a444480bb0576 0x3841468023003e) (w 0xd6443e8d69111a 0x2ec2dd8b389adf 0x35c62fd83128b77 0x22a46b9c6f70dcd))))) (q (q (q (q (w 0x15543ce8d7586fa 0x35a444680e11ade 0x35be006883710fa 0x1e644498ad316b9) (w 0x12a468582bb0f22 0x22244428b5d8176 0xd646b7851d0a4e 0x384146800d106e)) (q (w 0x35be43e8d69111a 0xa346b583a50559 0x351405d887d01c2 0xe966b4888d1ade) (w 0x149c08681970b41 0x15543cc880315a6 0xe942dd82bb16ba 0x35bc37e8d450176))) (q (q (w 0x346b4888d01c2 0x2a921d2c87d051a 0x21645984d698a16 0x1f26b7c2bb0f2a) (w 0xe541cb8d77890a 0xdcc68a86e70b46 0x15f437986db0dc6 0x1b926bcc05300a2)) (q (w 0x2e8c41b4d7b8de6 0x20d408182af1af2 0x35f6454800d074a 0x2c126bfc35919a1) (w 0x33a442a88030a1e 0x12a453e883d0a9a 0x1adc5998843094e 0x20dc2b680bb0206)))) (q (q (q (w 0x20d46be88891afe 0x3443e828d074a 0x1f4c2558b329b03 0x35f444480bb1b02) (w 0x35f600683a5106a 0x28140d28b5919cd 0x339417084f719c6 0x224c66f82b905be)) (q (w 0x210c4208add13fe 0x223435a888501c2 0x22ac658851b094e 0x34668883b19b2) (w 0x21ac431801f0026 0xcb436d4d81851a 0x35f42aa8d810686 0x3443e83a5106a))) (q (q (w 0xf846318884865b 0x318e58285050a1e 0x7c28384bb09c1 0xf9c6b24d818046) (w 0x2d6438589ef0e56 0x146c44281c119c6 0x8c00f801309c2 0x3604446886b10c6)) (q (w 0x338c5ac4d658aaa 0x281428d8ce7110a 0x35942538cd909ee 0x33941708387034a) (w 0x337c15c8bdb05be 0x2b7458789ff1126 0x1ad442188491082 0xd6443588630026)))))))) (q (q (q (q (q (q (q (w 0x20ec6c0888d01c2 0x20d419688371afe 0x1554006828d074a 0x1b2a196c87d1afa) (w 0x63408043a58bea 0x34094812d17b7 0x34da673c01f003a 0x22844f682b90622)) (q (w 0x21f4146800d1746 0x339c66c855506b2 0x20dc196887109d6 0x34264851f196a) (w 0x17224f6c32d10e2 0x218c00987bb17b2 0x27dc03e4bd990d6 0x1b9c1368599045a))) (q (q (w 0xcf419d81490dda 0xdf41bf87d91152 0x340cb819f075e 0x21f4027805300a2) (w 0x1f6269bc32d10e2 0xb7c0ca837f067a 0x3406b81010322 0x21f4275828d009e)) (q (w 0x359469b81269acb 0x3441b837b06b2 0x14c028801f003a 0x27fc1968871055e) (w 0x1ad442680c11082 0x52437986d49a6f 0x341be833d1152 0x1fda6bec04f00a2)))) (q (q (q (w 0x11ac50d8c5f03b6 0xcfc1ca807d045a 0x1b542aa8149067a 0x4c00686f30db6) (w 0x21ac431805300a2 0x3945e988a9009e 0x35541d9835501c6 0x35f41d782df05ba)) (q (w 0x27b4444887d051a 0xcb4438819f032e 0x360e2b686d69afb 0x19bc1164d858de6) (w 0x1ba46c3c26d00fa 0x1bcc6c281490682 0xd0c1d7837d1152 0x14c028800d1afa))) (q (q (w 0x21c40cf8197009e 0xdfc5a34d7d865a 0x2d1c6be87d8968f 0x35f643e800d032e) (w 0x6943b78d0d03c1 0xaec15c8727016a 0x13dc0ba834308f2 0x359467282e109ea)) (q (w 0x35f409380d70202 0x27fc44980c11a6e 0x21044268a7d15ba 0x4c00686b51086) (w 0x21ac431801f003a 0x13ac1968871051a 0x27b444484a910fa 0xc54006883503e6))))) (q (q (q (q (w 0xcb443884eb19ce 0x1b5441b4101855e 0x65c1d7834306b2 0x30416f80d7024e) (w 0x1ad4420884d13fe 0xa3400f801d001a 0xc5643e832d10e2 0xebc6b28197024d)) (q (w 0x21341ac89ff0182 0x1ad441b837b1082 0x7400683150de6 0xabc0298051003e) (w 0x361a18ac32d10e2 0xdec19e833b0286 0x1b9c37687d90de6 0x3418a837d06fe))) (q (q (w 0x21f4027805300a2 0x40426388a9055e 0x27b4006883509d6 0x1ca46ab8c808203) (w 0x1ad456483ae862b 0x11540dd80389593 0xf8c3dd840b081a 0x6ee43580130786)) (q (w 0x6cc0db80390629 0x218c00981bb16b2 0xaec15c80b510d6 0x210c4248add161e) (w 0x1be437141bb8d6e 0x2d415b8bd8862b 0xd5439483cd09aa 0x12a443580130376)))) (q (q (q (w 0x1adc4218a7d1016 0x30fe1ab8c3e8377 0x2d641aa81b70571 0x102c1e683c30e56) (w 0x13cc27b846f01c6 0x1c84392873307ce 0x21ac43180130376 0x212458788850952)) (q (w 0x2b7461f88411126 0x40429486b71086 0x3441a832d10e2 0x21f414689ed1112) (w 0x13cc2378588836f 0x218c0db89ef07ce 0x2c3c44284a910d6 0x1adc42088931092))) (q (q (w 0xcb443881010a52 0x27b4444800d106a 0x1d8c39281ba836f 0x2f4c1d9819d0ec2) (w 0x30fc5a581b7070a 0x213456e89ff0182 0x221435b88431082 0x3441a81010a52)) (q (w 0x21f41968871051a 0x1e7a080c9ed1112 0xd6438b41b791be 0x1e742aa85a08377) (w 0xebc0cb812701ae 0xa3400f801d0376 0x339c18887f310fa 0xcb443884eb0a56)))))) (q (q (q (q (q (w 0x40445486f7001a 0x3441b8a8706b2 0x6ee08088a90dee 0x1f4252819f10d1) (w 0x225457086731806 0x1b9c32282730582 0x14ac37b80550dc6 0x8a41ca834080ab)) (q (w 0x1566a580548583 0x1bdc0dd8a870dc6 0x339c18887f31152 0x3427581010a56) (w 0xcb4438887d051a 0xc4402a87f28203 0x4a202ac00d148a 0xa3400f801d16e2))) (q (q (w 0x34080883d0a26 0x6ee43e832d10e2 0x49c281819f1479 0x144c436801f003a) (w 0x3c46bb85a48e2f 0x20d40dd87170232 0x1b9c543827300aa 0x21f414686f30dc6)) (q (w 0x34080883d0a26 0xe8202ac32d10e2 0x15445441bb84e6 0x156438a87b680ab) (w 0x65c44487d3075e 0x340938a9d160a 0xd64289801f003a 0x1c5e37b8d2c8e2b)))) (q (q (q (w 0x184c2aa884d0b42 0x35c08c82df0f3a 0x144c45988a90e2a 0xcb44388101107a) (w 0x3402a883706b2 0x49a38ac87d051a 0x7c00e819f01e2 0x361c37647638a26)) (q (w 0xdf41bf87d90676 0x21f40278053001a 0xcb443887630e2a 0x22a40068101107a) (w 0x144157805506f6 0x8a41a0405580a6 0xcb659888368203 0x8de1aa82370571))) (q (q (w 0x227238ac3551831 0x75413f889514ae 0xc341a187f3075a 0x3401082cd059e) (w 0x21e443e804f003e 0x1564269476380aa 0x2c143e9479d8956 0x21a6006883d0f3a)) (q (w 0x2c143e984ab19d9 0x2224421804f001a 0x8c42a2486d954a 0x6bc1dd85330a6e) (w 0x1f4c3de8327064a 0x129c26084d309aa 0x20dc1b4888110da 0x20f4552888910d2))))) (q (q (q (q (w 0x41453e878f0f56 0x1aec3fc884301c2 0xebc1d68197024e 0x3401082cf0686) (w 0x218c00f801d0026 0x15443c804f10d6 0x21f416f82dd01ae 0x21b43b188a090db)) (q (w 0x2b82436c87d05ba 0x14dc2a248b38df6 0x1ef426885af0a66 0xc941e882030466) (w 0x2204008827f064e 0x218c00983691166 0x1ee43bb87e510d6 0xd0c3db87ab0f1e))) (q (q (w 0xc3c3fc8037059e 0x84166830d0fe6 0x15443c804f003e 0x1b4a119c4ab001a) (w 0x8cc41b87778ab2 0x22144448b050fa6 0x225441e8a51154a 0x1fe40e681d501c2)) (q (w 0xc3418783430fe6 0x3401082cd059e 0x15443c804f003e 0xb740e582df01ae) (w 0x21b43db8aa710fa 0x21b43dc8acb1a5a 0x17e44014233801a 0x35a444683eb0d8a)))) (q (q (q (w 0x21b60068ae10fee 0x6d422d8c5d09a1 0x27bc39483d310be 0x4c2ea85d308f6) (w 0x20ea459c86b10c6 0x16ac2ea88b310da 0x1d8c3808ae10fee 0x9ec0cc819b113a)) (q (w 0xebc1d6827704fe 0xc3c1a187f30ff2 0x228416682cf061a 0x28a43dc884d0d66) (w 0x1e84309880b14fa 0x84119879f0f46 0x21e4027801f001a 0x1bdc543423380aa))) (q (q (w 0x8ce69a823290db 0x1bcc37c8d23106d 0x8ce454800d0466 0x35c070810510d1) (w 0xd0c3fc82e3075e 0x35d41678af90ec6 0x30435988a10dee 0x216c3f287a11596)) (q (w 0x7c006802110b2 0x15443c887d009e 0x27b61a182ce90d3 0x7c01088690da6) (w 0x21a602a8879009e 0x29463fc80e105c5 0x22846ba830f0ec6 0x1e8456580c10d66))))))) (q (q (q (q (q (w 0xd0c369885910b6 0x2a9416682cf111a 0x3401088691076 0x21e443e804f003e) (w 0xda4167476380aa 0x13c00f802110b7 0x227437c85a090d3 0x20dc1d78635032e)) (q (w 0x21f414a87d910d2 0x2dc6006805510f2 0x13c00f8021059d 0x68a60cc05510f2) (w 0x2be437385a1072e 0x21a46984c5d8dee 0x21f414a8c818fb2 0x3402a887919cf))) (q (q (w 0x4843fb4ced8466 0x227437c8aad0dd2 0x2dc41be82d519da 0x21244268a290182) (w 0xd0c62e88350d66 0x1443b185551832 0x1f6443488370d42 0x21e443e8233052a)) (q (w 0x8ce454800d00aa 0xb3411986c114fd 0x21e4027801f0042 0x12a41d342d580aa) (w 0x149c44488850ec7 0x1fcc119887d0a3a 0xb3418787f9061a 0x21e4027801f0042)))) (q (q (q (w 0x3416a87f700aa 0x2dc6288883c85ab 0x22a4006823305aa 0xb54673801085ab) (w 0x3066006805510f2 0x38460c883f05bd 0x1fe4167834310fa 0xb54008827f061e)) (q (w 0x84166830d0fe6 0x15443c804f003e 0x341198b71001a 0xdfc64042d59aea) (w 0x3443e805510f2 0x2dc600688d2907f 0x196460cc6f90dd1 0xdf441f889d16e2))) (q (q (w 0x1f6443488371152 0x15443c887d06fe 0x1a0c208483f801a 0x143c444888507a2) (w 0x384084883d0a0e 0x9fc43a830b0ff2 0x30416f83ad075e 0x21044268b0f13fe)) (q (w 0x1aec1a182951092 0x21a416682cf1102 0x21e4027801f0042 0x20fc43e823300aa) (w 0x34c400682d5106a 0x844f64683801a 0x27b643c804f003e 0x6943854b7180aa))))) (q (q (q (w 0x12b4266872b05ba 0x13440a986a3095e 0x218c00983d109b2 0x210c53e880b10d6) (w 0x2dc41d7884113fe 0x21f435a884d0182 0x3416a8835107e 0x66c28f8870895b)) (q (w 0x147c18c44cd8466 0x8cc128828103e6 0x21e4166868305aa 0x13c00f802100aa) (w 0x4c26687290f0e 0x21a441b44cd90d6 0x21e446d87d90da6 0x210c553883f00aa))) (q (w 0x20d435a884113fe 0x317643e800d05aa 0xeb425684cd1075 0x1ad442680c1075e) (w 0x20d45b88c5d107e 0x256c00d05aa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18790686725),(5,15089733908562725355524),(7,927837191354343568),(8,16107323504),(18,1196039),(23,1196169),(24,10134634628),(25,11208376452),(26,13355860100),(28,145138219417609),(29,960664442732669702551944470537),(30,145140367032329),(32,92369178460297),(33,109961364504713),(34,13423149193),(36,15089778950057228369924),(37,16711917713),(38,140204713124078),(39,1466501),(42,12214902837),(52,14942214005766452543494),(53,17181057110),(54,1121528814340014256),(55,9408681751339450286230),(56,10671505540),(57,11745247364),(58,13892731012),(62,113261375897733),(63,16980353169),(68,101167217918085),(70,16107577515),(78,124824616366432827151122451),(84,1071985919098577071),(95,10182836931263069331474),(96,3547457),(103,810733705035423890),(104,954848893111279762),(105,954862087519248530),(106,954862087519273109),(115,10256777031044749778962),(126,819742003801809042),(127,963857191877664914),(128,8670825501388973662362),(139,544968543817728020),(144,1612420065151172646),(167,1612349146651091017),(170,175926021586973),(175,130869614444426742494085140),(184,972894631594852509),(196,130869688240410236721250326),(206,1297054836638056472),(209,88521290514584),(219,170980971003954),(221,1144045709810909342),(225,10773132750418941878306),(227,11544101029),(228,12080996517),(239,10846928735012546469922),(240,10847144907794660253730),(241,3088713),(246,100067236446375),(247,126455515512999),(248,126456052433063),(272,1342104577746755623),(274,1071985917487866029),(281,14497005701),(282,11585118262331840020525),(283,11807303349947760787501),(285,175926021562405),(297,10920756244253853925384),(305,1196037),(320,11216124826914795126824),(323,97318457409704),(324,131953275027628),(335,120894722026998438381764626),(342,12544925502333180878868),(352,9408897926320587399322),(362,16711598213),(365,108202919603114775992000535),(371,169328347856941),(372,1148550412170936453),(375,1878051627853299762),(377,7010587006258583486614),(394,17114734830),(400,544996034964373574),(406,1711506406664536117),(409,990912327229857971),(422,1387141124380270633),(423,1387159816480661533),(425,130857656139819),(440,9334971339537013407876),(442,138551150198964),(443,14228742341),(466,1121523315305283753),(467,31133049957880832020783129),(468,94905288805022433649508378),(478,544986138151632964),(479,126034132625999394608021571),(483,1531274456545730627),(490,11953868503918762827842),(492,13691846853),(493,14228717765),(494,14228750533),(495,116561924391109),(506,12027664488512367419458),(511,117661570236615),(512,126457663258823),(513,126458200129735),(514,126458200178887),(542,7343049350197241128486661276581930),(575,125732343947000001010942022),(586,1513254010252525640),(587,1513271052884099148),(594,1080978823360118984),(598,6715213872163352813612),(614,527417467767540686853884928033),(621,140204713058524),(631,8458651263486426389876372696088614),(636,12617996332615760011289),(674,31606021166182012815459974692770543491744591298564),(690,230284051237417362433687814148),(705,1139532213303509124),(707,9335047913924214259844),(708,1477227412391010374),(733,27808503967444253712728089),(750,1333127614860394504),(751,1148557009912471767),(777,3547447),(801,307042983576775559181114671108),(833,12214902897),(845,77380661380308926557708457),(850,237501088940082),(874,140754468692156),(885,1153061708514181295),(897,12618036865013211799574),(898,1396149973305188374),(899,544989436820758578),(900,1531274456680013844),(901,14647012050793696116740),(902,14794586003383372529668),(903,14942159955973048942596),(904,14794631044877875544068),(905,15089787958356128956422),(906,1387137825644060713),(907,206725435089042),(908,1531274456948449353),(909,1153058409375244457),(910,544989436686442532),(911,227055728476210),(914,3252489),(915,14610172612439680614406),(916,14499483139698522718212),(917,14610163604140780027908),(918,14794640053176776130566),(919,14942204997467551956996),(920,117570176023058208151322642),(921,14351918195407746891782),(922,17181958255),(923,544986138151632969),(924,129660910084843282132140099),(925,233103042428978),(926,118210788769875),(927,231453774987314),(929,3252501),(931,3186967),(934,140754199945369),(935,1612420071593664610),(936,3547417),(937,3186971),(938,3219739),(941,235302065684530),(942,3514711),(945,31133049971391630902894617),(948,3252517),(949,3186983),(951,3252519),(953,31133455732189664775536648),(955,1711436583985127484),(956,1477228511432826888),(958,3547433),(959,3186987),(961,17614096474918247351157474233877225490),(965,3285297),(966,3383643),(967,3416379),(969,1396149973036736534),(970,3449141),(973,3547445),(974,1531292598890307604),(976,3449143),(979,544969643463589910),(980,3383611),(981,3416411),(983,11695578040494670872580),(985,1196049),(986,2629943),(989,1531274456680013892),(990,229254751731762),(991,3219787),(992,3219805),(993,208922041884797),(994,3252549),(995,3252551),(996,1544778657552711748),(998,14832803985),(999,100063678734341),(1000,421967250557172199599835663569578553819140),(1001,14630928474),(1004,12483444794),(1009,3615976216347537866788),(1010,3449173),(1012,544986138554310729),(1014,140754468430005),(1017,11275485224),(1019,15436234854),(1020,10201743384),(1021,12080791604),(1025,13422968904),(1027,15704670314),(1029,3416421),(1030,3449189),(1031,544987237797502998),(1034,1387141674538803236),(1036,127008023158985),(1038,3416427),(1039,119989245278008415965200388),(1040,3187055),(1043,2080914),(1047,3481969),(1048,8670992152169519866010),(1049,1860040527677186103),(1050,16644194424),(1051,16912629884),(1052,12215009334),(1053,14228275284),(1054,14362493014),(1055,12214902847),(1058,118761685950662),(1059,4612194981814089474089),(1063,11806425146921314607145),(1064,169328750534697),(1065,209463542431794),(1066,1531274456545697812),(1067,828761849185239188),(1069,9334894773945100435604),(1070,959367887847751827),(1071,195719982514212),(1072,1032550203062307902870994173993),(1074,1071983720074985604),(1075,207264854605860),(1076,139100771754117),(1078,17114800191),(1081,16107151365),(1085,1270064574820999191),(1096,8892389116449197318345),(1097,3383639),(1100,141303418601596),(1106,923340188796805266),(1109,120960574963845),(1110,124259109609619),(1111,3800452665383399768114),(1112,8043600154838470156311),(1113,32705069130730410762963727141648809519755978588188),(1115,13209012797537443446854),(1117,131957099831408),(1119,16108044413),(1121,17047568509),(1123,972895731106070660),(1125,10920801280799883427865),(1127,128655075287094),(1129,15704670333),(1131,1441220604195168304),(1133,1396149973305188390),(1135,229255087276082),(1137,207264854720562),(1139,1531274456545771597),(1141,33249260510082084213694514),(1143,927840490963058740),(1152,6789090952341407989793),(1153,981897980142665818),(1155,272377942098592433878585532469),(1157,140204444573927),(1159,15705358435),(1269,66527030820914),(1270,8925978676),(1271,14462598659850004201478),(1272,1582191371073917402547305542893572),(1273,2089281327771555914135819929124868),(1274,1040450275608510665),(1275,1058466873409683663),(1276,3375225),(1277,2941049),(1278,2809977),(1279,3383607),(1280,4464575970688150986793),(1281,4464575970687882510377),(1282,12617996332616565317657),(1283,1541626551262151142884897198227460),(1284,115708633757849303062952939926953771712516),(1285,14351864145614343290884),(1286,115708633757849303062952971453800430747652),(1287,544986138285875220),(1288,1582216129875072045039775274549252),(1289,9335047917222749143172),(1290,1541626553982344917482255098626052),(1291,3800452668132514504777),(1292,1878051627853299732),(1293,129208120131762),(1294,1400652473018236948),(1295,11437445230550093021225),(1296,11437373172956055093273),(1297,3481957),(1298,990912328639144083),(1299,140203705983135),(1300,3481959),(1301,2941239),(1302,37782289553216984324653081),(1303,17249018001),(1304,1697890048424689684),(1305,3088727),(1306,140204713058511),(1307,195726290993188),(1308,1053944575775555645),(1309,140204444623086),(1310,1076469725167599760),(1311,136903627808918),(1312,140754468577483),(1313,140204444623083),(1314,140204444156057),(1315,1603335349118509092),(1316,3383655),(1317,5050896915498272735625226872070194),(1318,255045269358160792482652389396),(1319,1387177408666705956),(1320,93697359487905547256520742),(1321,13208364209366475923529),(1322,136905372795096),(1323,136905372786904),(1324,1121496924677259414),(1325,2531449),(1326,1540287703517159503),(1327,108211478892380371997573199),(1328,1333127614860410916),(1329,3473529),(1330,13208364211565834723401),(1331,544975691784421384),(1332,3514697),(1333,103366957998188231062380569),(1334,9408924972109151125670),(1335,524942193923226595085950009476),(1336,13208364209366475857993),(1337,66527030706212),(1338,31133455808773400576704534),(1339,2924853),(1340,3800335553099242700820),(1341,1121523865061073065),(1342,3416405),(1343,140754603090151),(1344,1751954682080706564),(1345,1607831801718931476),(1346,72846340961487381033566376),(1347,17181958207),(1348,3514709),(1349,1932090974889607188),(1350,824258248953872534),(1351,828762948696719399),(1352,3407993),(1353,107603585509746316132515893),(1354,140204713058535),(1355,14698586266),(1356,544968543817842724),(1357,2547833),(1358,14430150806),(1359,8634067138824441004186),(1360,2548021),(1361,1153058409979502793),(1362,118761685950597),(1363,3416445),(1364,3121529),(1365,68727597662268),(1366,1153061708514517182),(1367,169881123831858),(1368,3481897),(1369,208915598639163),(1370,1121500773102297238),(1371,12544177830023884349465),(1372,186931338715141),(1373,186922815889413),(1374,1139515171880214682),(1375,10920981438529678942233),(1376,855787295844245658),(1377,1121515067961417897),(1378,3448953),(1379,2629753),(1380,66524614721568),(1381,3449209),(1382,8117540287063797637321),(1383,1040450275608436886),(1384,1153058409979510985),(1385,3514649),(1386,1607825203843858440),(1387,8781708652557031366857),(1388,118761685434451),(1389,968389381894693023),(1390,3416373),(1391,1153058408301519029),(1392,1153058409979633880),(1393,1153058409375244441),(1394,927846537807249552),(1395,1040432131384615062),(1396,93090719587568061463805988),(1397,140754603008207),(1398,140754603040999),(1399,8781695141208057634985),(1400,196819494158374),(1401,1612345297286537254),(1402,196819964190790),(1403,3121493),(1404,1153058408301502617),(1405,66527366266918),(1406,1148554810352271576),(1407,855786745484230717),(1408,1531270607113969684),(1409,23892639749),(1410,120411020517526),(1411,8781708629464401273002),(1412,1071984270165958695),(1413,15704498181),(1414,972895730905194646),(1415,3481929),(1416,544982289659494420),(1417,8892402627248079315110),(1418,13135613054937746448420),(1419,8781695141208057831625),(1420,1153035867306328217),(1421,124258908332215),(1422,107597534220986440384585748),(1423,140754602614943),(1424,1153058409979224233),(1425,14832795845),(1426,136903760986184),(1427,70126220762173494508462216),(1428,120960977641626),(1429,3187019),(1430,3121273),(1431,11363577188362316300313),(1432,208915598639157),(1433,544986138151632916),(1434,1387141674136051732),(1435,12618036868861838114889),(1436,12544200349122673680409),(1437,25234964625),(1438,14315015698961427202052),(1439,8523251546600273944726),(1440,8781690634857973596329),(1441,169328750534692),(1442,1121517267924459668),(1443,1441184320042999840),(1444,102266795630643),(1445,1396163716932083743),(1446,1544788553761251383),(1447,140754602647735),(1448,1860040527677153333),(1449,140754200363223),(1450,2810167),(1451,12617964804669589348377),(1452,14499438098204019703812),(1453,1261037034668236822),(1454,215427259202817858582060670998),(1455,112712626946228),(1456,1153061708514156719),(1457,11584834533905645584410),(1458,359028303870629451561504546837),(1459,1612349146650828835),(1460,130857656180938),(1461,1396148323769270294),(1462,140751448309853),(1463,1697891148070535190),(1464,12214902845),(1465,13208332681418425950249),(1466,4464526443738177118233),(1467,16980517084),(1468,11437373171306787651609),(1469,29621818855846707108134953),(1470,13208364209366475661353),(1471,11363577184513824161817),(1472,1616842849465811012),(1473,29622077164319030540410921),(1474,1153058408234393753),(1475,1032507282617525124442947469348),(1476,9150544428997608276117),(1477,614073272288864169763928211604),(1478,140754602025023),(1479,17181941821),(1480,1387141674270367780),(1481,1387141674136125481),(1482,65289853400927223680278664),(1483,1396148323769270310),(1484,4612100382582012002345),(1485,3615931166055666696233),(1486,170428262178854),(1487,1711436584052023349),(1488,12617996334815924117529),(1489,68727597662261),(1490,8634062628077853696147),(1491,8818439988574923710608),(1492,8892375596302721409200),(1493,141304358117501),(1494,141304358994065),(1495,8523251547150365376681),(1496,196819964190758),(1497,108211478923908318168162326),(1498,981901272838471763),(1499,131955623436372),(1500,124259512541362),(1501,855787295844245674),(1502,767592950577887103354531102742),(1503,7010605019008228188314),(1504,17114316911),(1505,140203505017022),(1506,7010609527555859259557),(1507,7822104082230603603991),(1508,70729171056983362579579052),(1509,60755311598650549368701076),(1510,1153058407294771353),(1511,128657088454740),(1512,8670825501939333480623),(1513,1396146124410462255),(1514,950363987597811866),(1515,1540282755714834502),(1516,59157542161012345634904089052586410002),(1517,963870386621178002),(1518,1071985919434211494),(1519,1396176911071592495),(1520,1711436584051974173),(1521,1071985919098740941),(1522,8670825501939333480621),(1523,963886874597425235),(1524,120411020517574),(1525,8781708645408662216902),(1526,70125667467947571359850649),(1527,129208120205519),(1528,1153054011328946352),(1529,1071985919098839247),(1530,8781690634858913194150),(1531,13208377722364716834889),(1532,128656686538949),(1533,12081004709),(1534,441397847418904617),(1535,1878054926186668085),(1536,1153058407294886041),(1537,1153058409308422345),(1538,139650191056955),(1539,14315092260155092500484),(1540,123875410563966681466545386598760192196612),(1541,1153058408301519001),(1542,1153058408100192409),(1543,229255355711538),(1544,66524413337641),(1545,1441214007326769193),(1546,1657386792661942313),(1547,15121652085187000624538223610226065412),(1548,140203907727550),(1549,7932955736791659724953),(1550,4464494904245188182041),(1551,17115392637100354808231985657279463428),(1552,1878054926790713394),(1553,1878059874593038386),(1554,972895731106373785),(1555,118211795673241),(1556,1032507282617525124442947469353),(1557,1153058409375523029),(1558,14351949740946371952644),(1559,170978017976361),(1560,107605761522903003248869412),(1561,1085496718383702214),(1562,1531273906789957709),(1563,140754468692181),(1564,544968544220520489),(1565,12101424440460393652249),(1566,7600842276523323031684),(1567,1387155418031472669),(1568,1387155418434150429),(1569,1896069325031907378),(1570,1540282755446382614),(1571,84634547578176125953818644),(1572,544986138151395347),(1573,20106439628393494648384201385637363716),(1574,1333126515751460900),(1575,120960977616923),(1576,571993285255237832812925157508),(1577,196825936937063),(1578,17047150771),(1579,27808503967444253712728084),(1580,139652338720851),(1581,1814551801900633665442832065577921373622439878768470310916),(1582,819728255879184422),(1583,31057935743269785079670584613980085083178251894788),(1584,4382624606238784756812630467078546551874830340),(1585,812154862392879151370293911560),(1586,10330559504839807803400),(1587,128654940856372),(1588,14124629654013445671652665942165471236),(1589,12618072897658857078863),(1590,31132976130364993576517673),(1591,197368914526258),(1592,1531274456545533971),(1593,1121514518809600153),(1594,1121516718168400025),(1595,10441199443482421362692),(1596,14315236392935354400772),(1597,14499703833672449916932),(1598,1071985919501590694),(1599,1540282755445858323),(1601,98966449619093),(1602,1333094629511577608),(1603,193132549993065123368197554182),(1604,14352044296198253010978),(1605,124259512279187),(1606,128656552321223),(1607,128106796474565),(1608,11806425148020826218537),(1609,1121523315238387913),(1610,1540282755446382662),(1611,8117535783464169840788),(1612,1531274456948449348),(1613,1582191376212774491127563522457604),(1614,12101528030949210136644),(1615,13624737989),(1616,1612349146650714147),(1617,1333126515751460872),(1618,127008023134409),(1619,12544168821175362166809),(1620,1878059875398467634),(1621,213310087823369),(1622,188022327492615),(1623,17181638801),(1624,120960709206164),(1625,1139529467410686100),(1626,139098489659476),(1627,140751985180753),(1628,1531305792627163204),(1629,1080991466267156613),(1630,121510330695877),(1631,117661368910023),(1632,120411020501140),(1633,616564567463073759923684302996),(1634,12101446958458664722457),(1635,1441214007326769199),(1636,187473309876274),(1637,131952670646312),(1638,1342130966160039973),(1639,544968543817842708),(1640,4464494904794943995929),(1641,810733705035440277),(1642,12765570287955625025562),(1643,990910679573217349),(1644,120960776315013),(1645,8892389116999288766630),(1646,8539203950212026318532644777803780),(1647,1387141674135920659),(1648,75264192600692997936677000),(1649,1540278906216013846),(1650,1396146124410445846),(1652,819740354534367378),(1653,140203236384958),(1655,229253677752355),(1656,487326722305566030802094494510828831301702),(1657,17181941973),(1658,1387163115082653732),(1659,117570913933355202111471622),(1660,1441220603456757785),(1661,990910679237255323),(1662,855786745484386458),(1663,139649251450917),(1664,18740564061042717273276436),(1665,15348186521916783648809),(1666,1143997874074738711),(1667,170980635459634),(1668,8892375597402300137608),(1669,26297272829388478740840473),(1670,17115575191167699038926681480905146372),(1671,75264524574546076341141640),(1672,7859159753297432559769),(1673,540419908344620273069980401755046931382276),(1674,1153061703145193624),(1675,29621892683360896285032473),(1676,75263638756964139782283314),(1677,71939646596776407743168680),(1678,860289795624386715),(1679,1153058408301404313),(1680,245135098992517561557031370756),(1681,16107323517),(1682,1153058408234295449),(1683,1724175665335251888982071854546948),(1684,14124447072712326717601454937149063172),(1685,140754602647711),(1686,25234964626),(1687,1121515067961442473),(1688,16912629873),(1689,9445881510647661674559),(1692,26297272829387928985026585),(1693,136903493566597),(1694,66527634800690),(1695,1950088878576943126),(1696,544989437089210418),(1697,17249017989),(1698,139104932110420),(1699,1121524415085543584),(1700,37782141979269342450565145),(1701,140203772649571),(1702,17114833086),(1703,17114832959),(1704,3800452665383399792690),(1705,968389382095708310),(1706,12545227169837714227229),(1707,1531271707766693965),(1708,17114833134),(1709,15384994431772456689684),(1710,990912328840544404),(1711,139102919499909),(1712,1085495067975164037),(1713,544983389171138582),(1715,10404224882845128286229),(1716,136903627808901),(1717,1121517262420287541),(1718,16980582620),(1719,4612100382582012002324),(1720,75264524651094624347521176),(1721,17114800318),(1724,9408979005407665258629),(1725,140204713033918),(1727,4612231000715101093913),(1728,120960709206149),(1729,17181941979),(1730,17114833115)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2462923,get4 s2462923 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2462923 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa543fc810905bd 0x21d416688810616 0x104441b81f910d2 0x12b41e784570c7e) (w 0x13c00f802118ba 0x2124587805510f2 0x8e41d7884113fe 0x21340608b71075a)) (q (w 0x3416a88350d6a 0x125a256c83f10fa 0x104462ec40d08da 0xa0444481f907a2) (w 0x2c3c3418251099a 0x1ca43ee87871092 0xeb411c83af02ae 0x1ad442680c116e2))) (q (q (w 0x20fc00682d5106a 0x21ac256845b0026 0x10342368732899b 0x70c0fd82770822) (w 0xa5c38583c50b92 0xb740bc86a10532 0x2cf43b484cd05c6 0x12b40ab845b0e56)) (q (w 0x21ac43180130472 0x2c3c421880b00aa 0xeb442089ff1092 0x21340608b71075e) (w 0x20d441f887d0d6a 0x842256c00d05aa 0x133600e80210bfa 0x7c01085231715)))) (q (q (q (w 0x8cc02a8879009e 0x12bc3de4b8b85aa 0x143c41e4c818532 0x210c53e883f1aaa) (w 0x8cc35a884d0182 0x339e00682d5106a 0x38c43885171079 0x8cc14c82df01b2)) (q (w 0x33b641f887d001a 0x317a69ac50f0465 0x11e40e68733180e 0x66450282e309ee) (w 0x21ac431801301c2 0x301e254883f10fa 0x339c603852910e1 0x1fcc5c582771112))) (q (q (w 0x8e4449884314fa 0x21044ff8ced075a 0x12b44018d35111a 0x21340608b71075e) (w 0xb5441a82330d6a 0x2942119c83f001a 0x133410b81cb0616 0x34d444682330bfa)) (q (w 0xeb413a84ad1006 0x21344ff80c116e2 0x7401086b51082 0x20fc43e805510f2) (w 0xb5441a8683113a 0x2d5427b4055801a 0x94612883ac8467 0xb560d681a50571))))) (q (q (q (q (w 0xc6a128c25d04a1 0x13c17a82fd01e6 0x7bc17e44ad80aa 0xde451a807c899b) (w 0x1441c983990736 0xbf2341c05500a6 0x13dc446483f8396 0xbf41f084fb01ae)) (q (w 0x129c02a804f0bd6 0x21f613781ee89f7 0x1f2528c1a30b49 0x1bb25aac3990736) (w 0x144c5824b718726 0x1a1c3734b8b81e6 0x99c14446878dda 0x301e33786ec8513))) (q (q (w 0x83a673c2cd10f1 0x33b60f48baf0512 0xff444684a909ed 0xbe42f580d707c2) (w 0xec269ac055009e 0x741be82f11202 0x14021d8c055003e 0x3382480c0f30a26)) (q (w 0x740108ce18bea 0x15546b64d3780aa 0x35b638086c69acb 0x29d2044c04f0111) (w 0x72c44684a907d6 0xbdc17a80d701e6 0x35d62d58055009e 0xcb26bbc35905a9)))) (q (q (q (w 0x147c66c8555196a 0x1ac44218aa7196b 0x3404487fb0992 0x361e37886e69afb) (w 0x22a26c4c3930fb1 0x2246be8d8b9af2 0x1fda6bec00d106a 0x19146a586690ba6)) (q (w 0x22a417a81cb0dda 0x21245148055009e 0x20d435a862b100e 0x1be444e4d4b801a) (w 0x1f433786e30c6a 0x22a402a839b0732 0x20dc31588071a96 0x1b226a5c00d1afa))) (q (q (w 0x1b226bec51d0dee 0x350e6a58d430a3a 0x1b326a5cb4f00a9 0x22041478d191496) (w 0x1fec1ac86f71a96 0x2224454800d0112 0x33c44544a4b9a86 0x34dc3fb85ab07d6)) (q (w 0x2a4c0088abf10ea 0x1f9c5248a231562 0xf4425484d50fc2 0x1fe4442888d0176) (w 0x1b1c29585270a22 0x292c41b86fd0d92 0x13c00680890ff6 0x292e6a1888900aa)))))) (q (q (q (q (q (w 0x14c00e802119d9 0x2f2a549c055009e 0x33441d78871032e 0xe4c440828f068a) (w 0xa2410782f11152 0x7c00e802106fa 0x2134060805500a6 0x1bb4454420f8cfa)) (q (w 0x72c2e9864505e3 0x180410782f50b56 0x1540278a930fee 0x21245148d431112) (w 0x3452588350d76 0x19ac69a420f8cfa 0xbd41c8838f00fa 0x201c3ec81cb0b7a))) (q (q (w 0x9fc311885103fa 0x83c3f98603037e 0x222402a804f0cfa 0x2ac44218add1a86) (w 0x1aec42088931092 0x83e0068a4b106a 0x135461f87151419 0x1a842d885af08b6)) (q (w 0xf445238b150d3e 0x6fc43588630026 0x1c5405d8c5a941b 0x21ac4318013057a) (w 0x8e41014715837e 0x4c05d803b18b6 0xf4c0df886b10c6 0xd5c395403b8796)))) (q (q (q (w 0x1c2c01d82bf06aa 0x1c5414982911416 0x1fdc42f83d30796 0x6fc50688030bde) (w 0x21ac4318013001a 0x116c61f8b3c9527 0x135426c86a3185a 0x29f443588630026)) (q (w 0xf942064abf95ba 0x1c8c5058039162b 0x218c0098729167a 0x1c8401c4bcb90d6) (w 0x116c1e384111416 0x2ec05e8bcb08ae 0x8f40dc8abf016a 0x1fdc1e885ab148e))) (q (q (w 0x21d42fe85f1110a 0x4c107889d1526 0x202c6a1888910c6 0x2ac44218add14fa) (w 0x20d435d8849161e 0x1cc2107c00d1496 0x132c38f80970352 0x2a4e077807c8e63)) (q (w 0x7c010820f19cd 0xb341bd420f809e 0x7c010805300a2 0xe4c6c3437b809e) (w 0xdee02a837b1152 0x128c44283d11939 0x35c5474bcb891e 0x15402784f715f6))))) (q (q (q (q (w 0x74251842c98b7 0xe4403e4c9d8046 0xbdc17c81eb07f2 0x13dc62d80d7112a) (w 0x1540278c9d07c2 0x210444984a9041e 0x3452588350d6a 0x316a03ecd431112)) (q (w 0x84c0f487f707d6 0x1f44428a0d10ea 0x202c53e8add1126 0x12a435a88431082) (w 0x350c4448055003a 0x1fec1078a4b106a 0x84027801f058e 0x35d203ec37b001a))) (q (q (w 0x2ec15b88710762 0x291c0dc81c1157e 0x85c3fb82750b56 0x283443a821303d2) (w 0x202c53e8add0182 0xf4435d8843109a 0x222402a801d0042 0x3452588351a86)) (q (w 0x358440143b1841e 0x1fec03e883d0762 0x34010837b058e 0x1f6107804f003e) (w 0x12a435a8a3318b5 0xfdc1fc888d0fee 0x7424d842d07c2 0x20d46a188890046)))) (q (q (q (w 0xb1e107800d1496 0xeb21bdcb5500a9 0x21d4060821704ea 0xdf435a8c39109a) (w 0x292c41a801d0042 0x2243fd8345041e 0x21c224dc881001a 0x21d405d81e51526)) (q (w 0x210c56e88510576 0x126c35d82f705ea 0x13c1d88803058e 0x20d46a1888900aa) (w 0x1fec1a2828f1496 0x1f4440800d0112 0xbd40e58afa80fb 0xfdc1fd837b0fee))) (q (q (w 0x154027800d07c2 0xb1e287842e8113 0x226011801d0112 0x1bb430e83930455) (w 0x154029807b0902 0xdec2cd86e48903 0x188c32288070902 0x10b4217848f182a)) (q (w 0x340088023003a 0xbdc1fc837a885b 0x13dc62d80d7112a 0x2234254842d07c2) (w 0x15402788a90112 0x21044498d431112 0x1fcc35d8849105e 0x20d4107807d1976))))))) (q (q (q (q (q (q (w 0x339a03ec00d1496 0x8403e88850762 0x282a03ec04f003e 0x218c00982930522) (w 0xf142d785c88113 0x2bec20481fe841f 0x2c743508a4686f7 0x2dc15f43b1837e)) (q (w 0x36c68640b786c2 0x1424552442d81be 0x126e07d82fc8903 0x13c03b80fb0999) (w 0x360441d459b80aa 0xd0c36985550ab2 0x12b45df81ee941b 0x2cf20f7c5cb009e))) (q (q (w 0x12b622c83cb0112 0xafa525c86b0026 0x1fe444480bb15fe 0x6fc0f783091ad2) (w 0x1f402a804f055e 0xcf20f7c00d0fe6 0x1ac44218aa7141a 0xc0c4348835106e)) (q (w 0x1f4c03e8055009e 0x359441b4a0d801a 0x2ec255879d09a6 0xc246b487f91112) (w 0x2a2442186bb1142 0x1fec0f7879915ba 0x1f4c03e8055141a 0x1442e5859b0292)))) (q (q (q (w 0xe4c45441ef801a 0x57a0f7c05503de 0x156c098819b0172 0x1c7c14e870b0e56) (w 0x4c25583d30796 0x2a920afc86b10c6 0x57c41d8a0d8a0e 0x1fe43588841109a)) (q (w 0x341818301106a 0x220402a85ab00fa 0x12ac6b4883a82bf 0x30e43c8871f1142) (w 0x2a4e0068851051e 0xdec41d84811005 0x21243de8ab10956 0xa6c0e786b11086))) (q (q (w 0x21e4181815f106a 0x15400685c71526 0x57e44085ab00fa 0xeb21bdc0371629) (w 0x7d421c89ef0706 0x218c57d873903a6 0x180a21cc5ab10d6 0x1206215842f0946)) (q (w 0x200c287843907c2 0x1ca459e8a0b06f6 0xef405c80b308b6 0x283444484ab09aa) (w 0x2c3c060885f036a 0x212c426880b14fa 0x1fe435888431092 0x4c1818301106a))))) (q (q (q (q (w 0x21ac4318023003a 0x22042e5807d00aa 0x1fcc3e981ef02be 0x136c454415f801a) (w 0xed4444810b055a 0x2ac40608203141a 0x210c424884d14fa 0x8f4358889d106e)) (q (w 0x1fe431c86410472 0xc0c180815f106a 0x1f402a8a9310f2 0x1f4c0f788810b56) (w 0x27b20afc00d0fe6 0x22040af82ad868a 0x2f042e8415f83de 0x13f427f83e105da))) (q (q (w 0x7be26080550b56 0x1f43cb8a291152 0x22245bd88030a2a 0xa3c2d582ad1ad2) (w 0x210c35d88a1001a 0x10e6440885115ba 0x1b9c0a385950a99 0xdc63182ed01f6)) (q (w 0x1440f7850f110a 0x21245148b0f0982 0x1fe43588a0d1112 0x21e418188350602) (w 0x1543f9815f0872 0x57e454800d00fa 0x4400686f31a61 0x166c37386ed05d2)))) (q (q (q (w 0x15400685cb0726 0xd5c525415f82be 0x217c15f82bd047e 0x7be0df880b15ba) (w 0xf2c01d80890e29 0xba60f7803b88b2 0x22aa0afc15f1151 0x128c68744398ad2)) (q (w 0x745e58d0e8b37 0x1e452847158046 0x10cc21586bf080a 0x22ae0288023003a) (w 0x18d4454804d106d 0x22ac24786850c8a 0x172c38a801104fe 0x1f418d815f111a))) (q (q (w 0x2ec0f7882d0f96 0x343f987fb0ff2 0x1c561f58cc4809b 0x1c5440185270099) (w 0xc6c05d81ef0f96 0x22343f9807d0ff6 0x13600687f902be 0x8040de82771165)) (q (w 0x36c0cd8c1f03fe 0x4c087811301be 0xf2c2d5886b10c6 0x120238ac4a909aa) (w 0x1102240c023003a 0x1ce43df84510c1a 0x74c60f89ef0796 0x2bec2e880df01b6)))))) (q (q (q (q (q (w 0x21ac431801309ee 0x21044498a5f1096 0x16ac35888491452 0x2234254800d0fe6) (w 0x4c216460d82be 0x159a216c86b10c6 0x4341e9819b18f6 0x1f04059870909aa)) (q (w 0x218c00989ef1a1a 0x73c21684a910d6 0x7e41d947bf83a6 0x1efc0cc81870222) (w 0x74c0e7842d188a 0x212c569884314fa 0x224c52f884d0182 0x1ac44248a291082))) (q (q (w 0x12a400687f30b56 0x1efe306815f111a 0xebc37682ad1b11 0x340cc81871152) (w 0x31a45ec47c180aa 0x4c13d827703f6 0x34324f6c86b10c6 0xecc0fe8261036a)) (q (w 0x44405c80b313da 0x21ac4318013021a 0x57c446800d0fe6 0x9ec0de81fc941b) (w 0x22a418a889c9497 0x66c4598a938c96 0x202c62287c1141a 0x212c569884314fa)))) (q (q (q (w 0x224c52f884d0182 0x191430684a91082 0x22342d58a290ba6 0x1fe43df8a4b02be) (w 0x1ac44248ab10a62 0x1540268303106a 0x1f0600687f300fa 0x1a62459c6451525)) (q (w 0x22742b18bcb1132 0x9d413f89ed0e12 0x6d40ff81fd020e 0x37c06d88b3085a) (w 0x1efc2e986450f82 0x28a44498a5f0c1a 0x202c53e8ab1161e 0x1ac442188491082))) (q (q (w 0x1fe40268303106a 0x1fcc2d5807d00aa 0x22342548531001a 0x291c01d404d82be) (w 0x2b740f78ab110be 0x6fc42188491016 0xc0441a87fb0d62 0x10e4444804d0612)) (q (w 0x1fcc2d5807d00aa 0x2b74174403b801a 0x6fc421885f148e 0xc0441a87fb0d62) (w 0x16ac03e80550612 0x3112174c00d0fe6 0x41c4f6842d8b1a 0x2cc05c81ff03fa))))) (q (q (q (q (w 0x4cc1c18188820f 0x10b606f842c8313 0x173c60a84db1139 0x12542aa88371152) (w 0x1f6c384879d09ee 0x307c39980b301b6 0x21ac431801303a6 0x297c417884314fa)) (q (w 0x1fcc2d588491452 0x224c21684b1001a 0x57c44686b11082 0x27bc2ad87288873) (w 0x292c0838c4d0e12 0x297c21684390ba6 0x210453e8a291126 0x4c35888431092))) (q (q (w 0x2234258886b10c6 0x291c17487f902be 0x217c1e583d30b56 0x13da083c00d0fe6) (w 0x1a1460f85cf01b6 0x9fc52f842d03fa 0x443f78817105a 0x2ec24784a303de)) (q (w 0xc0c29387fb1156 0xf2c40181071142 0x218c009885f148e 0x172c03e805510d6) (w 0x223425887f30b56 0x3417487f902be 0x31842ab8728820f 0x27bc39987150172)))) (q (q (q (w 0x218c00981d303ee 0x7de0da81bd10d6 0x984100810b0765 0x4c0598d0d04ee) (w 0xc9221cc86b10c6 0x98412d82ad053a 0x21a44f78a0b1102 0x155c41b8729167a)) (q (w 0x10e4384879d0ab6 0x7dc57d85d307e2 0x2b4c0608a5f085a 0x29f43c78a291126) (w 0x2124420884b109a 0xc0c41a86b11086 0x6fc0de81b510f2 0x4c17487f9020e))) (q (q (w 0x1f402a886b10c6 0x12c400687f30b56 0x7ba083c15f111a 0xc243fd87f90176) (w 0x212435d88a10606 0x15400687751562 0x15546b541ef80fa 0x6fc05d8b39057e)) (q (w 0xc0c18487fb0ff2 0x1e6c42486bb1142 0x20444098a231512 0x1f402a81ef020e) (w 0x57c446800d0fe6 0x15f43698836820f 0xb3c27383430aaa 0x13c011801f0042)))))))) (q (q (q (q (q (q (q (w 0x32d418d41ef801a 0x210c55381ef0ff6 0x20ec69d88350d62 0x3401d87d3020e) (w 0x2834444403b80fa 0x12040fc851b0ba6 0xfac27888030222 0x29f440585cb07c2)) (q (w 0x212c5698ab11086 0x28a4420889314be 0x16ac0af888d1092 0x61c1da84a70fe6) (w 0xc6c1678343075e 0x7c010807d0206 0x2134060803b009e 0x41e00688350d62))) (q (q (w 0x13dc0e580d705f9 0xebc1be810715f6 0x129c0af888d00aa 0x213406088411126) (w 0xd0c00688350d62 0x1f4081831b059e 0xec027801f0042 0x1ca41e4885e820f)) (q (w 0xdf41d6827b03ea 0x36c4f782fd183e 0x13dc0e581d301ae 0x21ac431801315f6) (w 0x210c4058055009e 0x224c52f884d0182 0x1ac44248a291082 0x1fcc2d5815f111a)))) (q (q (q (w 0x7be01d84a7001a 0x2224026c04d098d 0x7de40184810a36 0x66c0f783e107d6) (w 0xb3c1a181070332 0x7c01081030636 0x22342e5807d009e 0x3441a803b02be)) (q (w 0x1fec65a883a820f 0x1f402a830105d2 0x2ac44218aa71016 0x3441a86b11092) (w 0x2cdc1f081f683df 0x7bc3fc810709e6 0x20d435888411126 0x57c44685cb001a))) (q (q (w 0x132083c03b094e 0xc2401d815f0992 0x3402a807d020e 0x136251889c8077) (w 0x337440186351156 0x20dc2aa8b3110b2 0x20ec28e8d4519b2 0x1fec3fc81bf0076)) (q (w 0x57c08383030612 0x218c009800d0fe6 0x172c03e805510d6 0x15542be832c8077) (w 0x35dc0ef4107801a 0x1c9c6bc876f106e 0x297459b858d1152 0xb4c43588630962))))) (q (q (q (q (w 0x57e00687fb00aa 0x297c59b818500d1 0x1dc45ac84b319c6 0x337c16a81df0eda) (w 0x1f4c6af883706b2 0x2bec2e8825f02be 0x223428d888507d6 0x4c0838d8119b2)) (q (w 0x16ac169886b10c6 0x1fec18287f903e6 0x210c56e8aa705fe 0x210444988491452) (w 0xec18388350d62 0x41e006805500fa 0xafa0afc4010a09 0x311a0f7c3550382))) (q (q (w 0x1ca4505872301b6 0x21ac4318013167a 0xf40cd811283ef 0xf2c0448721167a) (w 0x1a8c26a83d307a2 0x22605d886b0026 0x1c443fe8d5b0acd 0x2afc435801307a6)) (q (w 0x218c00981b91896 0x22461f8d7f10d6 0x2b4c56e80bb03de 0x1ac44218a7d1096) (w 0x1fe4083888903e6 0x1fec1838835060a 0x15403e803b05fe 0x7bc04482bd001a)))) (q (q (q (w 0x2b4c08388890176 0x210c4258a7d15ba 0x20d43fc87fb0d62 0x7cc183830505fe) (w 0x1f402a800d0076 0x20f41fd82c68077 0xf2c40181f70bee 0x6e455f83d307a2)) (q (w 0x2b7404482bd187e 0x8c00e800d14fa 0x34b2044c8750176 0x3402a807d060e) (w 0x212c5698088820f 0x225443a81071086 0x12b426a40898076 0xaf415f86a306ae))) (q (q (w 0x21ac0098a7d15ba 0x7e629386c483ef 0x1454217425b8dfa 0x17cc011801d07f6) (w 0x19140e58c7c858f 0x188c34281fd100e 0xec44a800d04fe 0x123c02682d5837e)) (q (w 0x1dd4011801d0866 0x200c2f981f7105a 0x7cc18d800d07a2 0x225403e82af0206) (w 0x2ec04481bf0076 0x341e888030a4e 0xabc08181f30636 0x2212026c08900fa)))))) (q (q (q (q (q (w 0x1e5c1638a23163a 0x1a8c25482bd107a 0xec20fbc1bf001a 0x1352163c3d11506) (w 0x7cc18d81f7009a 0x22403e82af0206 0x13601d88950176 0x1a841ab84ad0b91)) (q (w 0x288c3cd82bd057e 0x6fc02687e70fd6 0x2ec43580130112 0x128c16a8010809b) (w 0x149c2f98433091e 0xc6c0fb82c71006 0x2ac442181070fe6 0x7bc3cb8add105e))) (q (q (w 0x8c00e800d009a 0x40c01d889500fa 0x2ea200ec0bb055e 0x7ac14386970946) (w 0x35a42f68c330bca 0x195c02a80530636 0x17c457740238b7a 0x201c32b85bd0046)) (q (w 0x3431a862b113a 0xec44a807d00aa 0xabc6c54023855e 0x20ec0818023106e) (w 0x35ea00ec00d003a 0x201c1be88a90cd2 0x2204156862f075a 0x30401d889510d2)))) (q (q (q (w 0xc0c41a86bb109a 0x21e417f87f304f6 0x3402a807d003a 0x8c32088368047) (w 0x72c5894023801a 0x3446581fd1006 0x2262518696809b 0x41e01d88950bde)) (q (w 0x1ab430d832f09f5 0x7fc0e582cf06f2 0x9d40838885006e 0x18d444e8657009a) (w 0x14c028801f0042 0x224c4248ab1009e 0x18ac40385bd1082 0x20d417f87f30d76))) (q (q (w 0x15400e88790606 0x2254006883700fa 0xbac178404d8076 0x171c20683e10bd6) (w 0x7ec2de8849161e 0x9fc44e8657009a 0x1fcc35d862b100e 0x21e4181883505fe)) (q (w 0x20dc03e8055003a 0x14601d8895001a 0x195c02881071005 0x225413a827f113a) (w 0x1fcc31588070076 0x15400e887905fe 0x146006883700fa 0x195c2f78d1b020d))))) (q (q (q (q (w 0xbfc0298635113a 0x15403e801d10f2 0x14e01d88950b7a 0x1f7401b8c5d1875) (w 0x171c0298729110a 0x14467c86350c7e 0x4c3158807009a 0x3044248b0f10d6)) (q (w 0xbfc3f986bb109a 0x7443c8303106a 0x20dc011807d00aa 0x1bc43724013801a) (w 0xec44a865f0d06 0x13c00f8021059e 0x7e009801d10f2 0x9fc3118d330759))) (q (q (w 0x22a400f86f30022 0x4c4348881055a 0x1fcc35d884d0182 0x21e418182ff106a) (w 0x225403e800d003a 0x201a009c0550076 0xec44a86231786 0x2b745a187d90726)) (q (w 0xc2441a86bb1086 0x1fec18287f3037e 0x1f400988710602 0x1bb200ec00d00aa) (w 0xe4c00e889d0cbe 0x2d0c3ec803b112a 0x20d435d884315ba 0xc143f981bf0612)))) (q (q (q (w 0x4c43883010ff6 0x22a4006805500fa 0x16f433680a8801b 0x7605d82c68027) (w 0x149c601401f8952 0x8e2fc81f88043 0xee0dc82910579 0xa3c41c806f0fb1)) (q (w 0xcc018828b051a 0x6d4503404d801a 0x31342e9404f837a 0x11e427a405183a6) (w 0x110439c405389ee 0x285202aca5f07e2 0x1b5a03ec3d30796 0x19a42f540a98de6))) (q (q (w 0xa3454c41078b7a 0x7ee121822a83ef 0x51a0ffc57d16ed 0x142c46342ad82ca) (w 0xba6054882685ab 0xb5600686ab05a9 0x2fda174c57d05d1 0x27f427942f193f6)) (q (w 0x23c04585a2865b 0x176006805c86ab 0x29ba1e4c00d1425 0x342c1442f801a) (w 0x120600685868873 0x2192256c00d118d 0x3401a44c7801a 0xce0068032806b))))))) (q (q (q (q (q (q (w 0xc203ac00d00e9 0x340384031801a 0x1ce006807280e3 0x3142278c00d1879) (w 0x341b844fb801a 0xdc613e8a10801b 0xbd417c819501fd 0xa3416e45838d56)) (q (w 0x183614688ae8b0f 0x1a0e474800f0ff1 0x1c2a38ac5c319e9 0x25e2391cc81052e) (w 0x20e23dfc98d172e 0x17923e0c8f1001e 0x1f762f887db83ce 0x16723fcc5071089))) (q (q (w 0x17223fec4a30a36 0x12ac4f5481199ea 0x10e41b586d8905b 0x12dc40f48638dae) (w 0x12ec28584de903f 0x21a62e187bc90cb 0x20e2435c5f514f5 0x1c4c41548718556)) (q (w 0xd941b3805c90eb 0xbe443e82f690f3 0x22061b48bba90fb 0x22162fd83070d8d) (w 0x22262e486a10579 0x1ab2446c0cb09c5 0x1c3414f48958546 0x1ef43cf8a20853f)))) (q (q (q (w 0x22760a285509133 0x12e0258a2f06a9 0xcfa1aacab311e9 0x82417b48a1828a) (w 0x1bcc48d420985fa 0x1fc047808b0b46 0x8e611c83ac80ff 0x3344454c0bb1601)) (q (w 0xb3404f842e9157 0x22be1b486de885f 0x2eb2459c35b0759 0x232e48d88c780fe) (w 0xdc2ee48f580d6 0x27b62628a248bbb 0xafa506c47d18d5 0x20142c74a138176))) (q (q (w 0xe4c1aa4a158e26 0x38447883558dce 0x2d9414b82ee944b 0x134c3698459047e) (w 0x224c51284f7076e 0x29f447484d11082 0xd5447888f50952 0x23c04585a30aaa)) (q (w 0x232c48d8843154e 0x2cea1aac07f122e 0x2db2025c3550096 0x1cda1aac08f0116) (w 0x244c29488f90952 0x1ac0258caf0a56 0x12a41de404b86aa 0x6740be8c7e80d7))))) (q (q (q (q (w 0x231c0254355817e 0xdc613c83708097 0x1b4a025c04b1235 0x232e1ae88c78ac6) (w 0x23f2474c18309e9 0x22c2d1804b0f9a 0x208459e404b811e 0xd6414682ba8117)) (q (w 0x245c5d5804a811f 0x55c1d7404b80fe 0x12e025891a80ff 0xef23e6c6391679) (w 0x101421848f187a6 0x23e61468a2091eb 0x195247ec7bd0fdd 0xa34170487590ea))) (q (q (w 0x245e1bf87049227 0xd8a48dc4c10a09 0x34fc40d43638f5e 0x32c18582cc8f5f) (w 0xa84217887c944b 0x3cc18082f8885f 0xe4c17a4a2f8542 0xd645c84a6f854e)) (q (w 0x2a4e14a82e09507 0x2b923a8c7510fd5 0x3c2634a998096 0x2afe58b8aa58096) (w 0x2b96025800f0fed 0x100257fc0a719d1 0x9a41154b01890e 0x2c562838cb29627)))) (q (q (q (w 0x12b23eec6630fb9 0xa3c5164b178d4e 0x2c760158c1e945b 0x1f259dc02d1a19) (w 0x64027407d8032 0x1c8e3508722809f 0x1722a2c4ab0a89 0x26e25aac04b02c6)) (q (w 0x18ac31a89b70cb2 0x13c602584f096cb 0x13c25b6c0fb09fd 0x1bdc371427184e2) (w 0x2ea60ca8a3c972f 0x2eae025800f106d 0x19da50eca1d1441 0xd144c64bad84e6))) (q (q (w 0x2efe33886e49777 0x2eea5e5c66f0dc5 0xe645df4bbb872e 0x2f660f282f4977f) (w 0x2e425fbc3cb0fa1 0x3c0184c1f837e 0x18d44af4c398096 0x1b9c5d486e2987b)) (q (w 0x29c0a34ba98096 0x312e31a8988988f 0x154c2a58167028d 0x316e0df893a98a3) (w 0x253a62ec4610895 0x13f2630c951052a 0x26c09b4c638a22 0x31a612082868137)))))) (q (q (q (q (q (w 0x12942ce4c6b8d2a 0x3a6074807098f7 0x23d4025820d0081 0x23d62478692841b) (w 0x1a7263ec1950159 0x19943714c7f8bfa 0x14f40c08d66993b 0x6ac6444caf8a86)) (q (w 0x5443128b3d04a2 0x236c193832508b6 0xd2c14a8ab30c7a 0x27fc421878f154e) (w 0x54642680c11082 0xf3e24983cf0815 0x32261cd839911dd 0x34f2471c8e30d61))) (q (q (w 0xa546074cb3852a 0x32d60c9854c981f 0x257265dc3f709f9 0x5a40d14cd98c4a) (w 0x311e0c88c4699bb 0xffa673c6750dd9 0xaac3fd4ce980f6 0x33c607c82fc99db)) (q (w 0x1742b7813b0a99 0x112209dc04b088a 0x9ac1154cf9890e 0x34661bf87d09a1b) (w 0x1f6268dcd0d0c39 0x8aa696c04b001e 0x34c630f861904da 0x172699c7230e55)))) (q (q (q (w 0x34d6025857b0afe 0x138c273851b07b1 0x34ee28884fe9a6f 0xae23e4c7c909ed) (w 0x1e6c16e81fd0746 0x202440989ff0efa 0x7542d581bf0b92 0xcec13686ec8747)) (q (w 0x27c07e4813872a 0x12ec26180d09a7f 0x311a6a1cd3f09fe 0x246c2a58d4582ce) (w 0x352e24484c10aa6 0x356e125817306f1 0x2a8a43cc04b10f1 0x130c07e4d5f8e02))) (q (q (w 0xe5c51e84fd0a06 0x3f602586e70dc6 0x12920a8c1510d65 0x11962d085a508ca) (w 0x3586372827105f9 0x5226b2c6f90dcd 0x204c136834102ca 0x1bb427e848b1872)) (q (w 0x2a7428380f901f6 0x2fea409c4bb054e 0xa3c4f54d678496 0x12ec28684e49ad3) (w 0x15d42b8805c9ad7 0xd42f445758096 0x35d602584f1001e 0x17bc33083f90bd1))))) (q (q (q (q (w 0x176025805c9aef 0x10a51ec04b1479 0x12c02040438096 0xf2602583c88083) (w 0x2e9a21cc04b0871 0x12c2404ba78096 0x3e025800e8903 0x3227dc04b09f5)) (q (w 0x12c431400d8096 0x8e611f82388097 0xb3a431c6ff0095 0x20f25c4c2c91712) (w 0x12026bcc4bb097e 0x1bc426d86d906d6 0x3606353861a9af7 0xdb61b6836b00b9))) (q (q (w 0xeba345c68b0b41 0x15f40544d89832e 0x5461bf81509b17 0x326c6c0410855) (w 0x363e36c86d70b0a 0x364629085f915f9 0x2f922c1c0330b05 0x142c4224be586d6)) (q (w 0xc2418380409b27 0x2be429686049b2b 0x111402e4d9795c6 0x2ca46ccc54b027a) (w 0x36642a64d9b897a 0x1a36346824c9b33 0xbe26cec5590a85 0x199461c4d9f83d2)))) (q (q (q (w 0x358a6d0cb610dca 0x19d461c4da38952 0x2aa45594da58ce6 0x147c69a84e29b4f) (w 0x36ae24183fe9b53 0x2f6615082ff17b1 0x2acc1938555189d 0x7ac27d8504989f)) (q (w 0x176c353850483d7 0x20f227dcd75154a 0x3c01a4dad801e 0xbfc5d74daf87fa) (w 0x130c0384db18542 0x36ce07d85e10a0a 0x30e26dac7690e55 0x209a6dbc6610cc6))) (q (q (w 0x130c2824db98986 0x66c6324dbb81f2 0x36f6007882698cb 0x1a626dfc4350a79) (w 0xf0c2a24dc184ce 0x126e1cd849a8a8b 0xbea6d2c0fb1b49 0xbf26e1c39b01de)) (q (w 0x370a6e2c39b01ea 0x5c40674dc3860a 0x142465d40cf89ca 0x1b8c1cd8a3c82e3) (w 0x3cc28985030dce 0x445638c909977 0x3224696800f0fe6 0xdf41c983990736))))))))) (q (q (q (q (q (q (q (q (w 0x13ea648caeb0dce 0xe6c37080750062 0xcc17e44fb8732 0x369401a85050d56) (w 0x33c227dc4fb0dda 0x36ec15486ed0bc2 0xe641cd8dae8bc3 0x32422f0cdbb0bc2)) (q (w 0x178427d86e30cbe 0x17861cd86ec89f7 0x35aa604c1311811 0x30241934c918196) (w 0xe363d8838c99e3 0x13fc1fe80f11871 0x71416847b189fa 0x119c240800d1ad7))) (q (q (w 0x143464880cb09c6 0x35e4286888c9b77 0x371e14e871e8a1b 0x26ca58cc4a31631) (w 0x37263dd84d10956 0x372e27380af199d 0x1b6242dc2a310b5 0x193c2e94dcd86de)) (q (w 0x2ec26e8c1d31b9f 0x29a43ad49fb93f6 0x29a61f584a90816 0x374e4e985591381) (w 0x375602e84450c31 0x375e41d8cd10d05 0x27926ecc9f305b9 0x25726edc9df0c6a)))) (q (q (q (w 0x276a6eec95f0c46 0x22fc6efc9e10c46 0x1084211859c9bc3 0x280e1468a029bc7) (w 0x1b7a6f2c4bd0d59 0x1b7a6f3c54f0662 0x188c4db4de986da 0x37b646189e89bd7)) (q (w 0x37be4e783eb1335 0x258c1d1c28d0745 0x37c64e9894b12f2 0x251a6f9c6f90b39) (w 0x1724315895d037e 0x2604254897e9beb 0x26a42d989a69bef 0x26ac25489b89bf3))) (q (q (w 0x4ac0b480d29bf7 0xa3c1d440d38252 0xea621184e282d3 0x153a6fec163028d) (w 0x18d44f14dff8326 0x186a701c9e91c03 0x152a702c27304d6 0x188c4f14e0786ee)) (q (w 0xea41ec4e0993ba 0x38360c98b289c17 0x274c4de82f113c1 0xf6a178c99f13b6) (w 0x16c1bc44138826 0x118c1ef437980b2 0x131403943df8842 0x38460508dfc9c1f))))) (q (q (q (q (w 0x383e1bb8e0f0a95 0x229600788a507b9 0x152c709c4c500e9 0x3854452854e9c2b) (w 0x383c1bb8dff06ee 0x3c4698baa9c2f 0xddc6ff8e151c33 0x387631180109c37)) (q (w 0x13144134e1f900e 0x388e00780109c43 0xddc6f38e0f1c35 0x117c7054de79c2e) (w 0x64c70884bd0a96 0x383e6f38e0b9652 0x262270bc30b0595 0x152a70dc9870c46))) (q (q (w 0x3e401a4e2597f2 0x141c713c4ff108a 0x316e62d89509c53 0x152a715c2a10599) (w 0x1d45fc4e2d993e 0x2ca40a28e2f8a96 0x379e6f384bd1c1e 0x3072707c07b0739)) (q (w 0x2d8a60ec963051e 0xe9c4904b63851e 0x6000886e9c63 0x38ba437c4c51139) (w 0x89468d489d93da 0x16c6984d1b84e6 0x22942a883dd0d4e 0x37fc68d8e1506ee)))) (q (q (q (w 0xa3c51848a586ee 0x28c64c789650d66 0x153464f8e110751 0x22921d4c4bd0a96) (w 0x1532452cde71c16 0x346e0c98071098a 0x153c35383390c3d 0x17cc33c4e0b8a96)) (q (w 0xddc70546798bf2 0x42705c8a51bce 0x172431a81b10d1a 0x288c42487169c2b) (w 0x379430a86e31c2a 0xf040838ae50b56 0x89c01984bd0a96 0x2eac01a83371b36))) (q (q (w 0x383459483310dbe 0x22944f6807300ea 0x22944f688271bce 0x21e416743379c16) (w 0x26f403589e48e2f 0x2c8c19b48a5935e 0x379e31a89de9bcb 0x154a469c00f11a5)) (q (w 0x9cc6e04e0b988e 0xcdc2b48de49b83 0x2794500894a866f 0x28064c6897913a6) (w 0x64c03882a90159 0xc047154de5832a 0x385631289de9c1b 0x2482717c2730dc5)))))) (q (q (q (q (q (w 0x3322719c98101c2 0x12a43dd85b3051e 0x27644dd89d112c2 0x12b271ac9ad1316) (w 0x12a44de4e37854a 0x15bc02e4e39935e 0x1ab415280709c77 0x38fe0ca8c389c7b)) (q (w 0x2faa38bc2a30e2d 0x28f43714beb8cde 0xaac2564e4197d2 0x17f41ec4e438d5a) (w 0x391e113861e9c8b 0xf725e7cbcf1355 0x28e2724c4670ad2 0x152a51cc6d30c56))) (q (q (w 0x392e64f83d908ce 0x26344bc837f1401 0x1be4724859c9403 0x393e0df89629c9b) (w 0x4a2728c5071609 0x4b6096885d17b6 0x51a42ec1bf1271 0x31825edc54f19f6)) (q (w 0xdfc4bc4c619692 0x274c59b899e99f7 0x7544fd4e53937a 0x5060a080709cab) (w 0x2fe272bc3510651 0x7141644e598912 0x1bb472c854a9cb7 0x108c2628bda9cb3)))) (q (q (q (w 0xf6c1ef837700b2 0x2f6e25e8b2307ba 0x1c272ec635139d 0x2e7c4af4e5f8552) (w 0x2adc4994b9f9312 0x39864de89af12c6 0x398e0078d231755 0xddc2cf818b0751)) (q (w 0x152c2a684230842 0x187a732ce491c96 0x3992733c61904da 0x27c0184bdb97b6) (w 0x39a614a87bc9ccb 0xef2735c29512ed 0x25aa736cb1102b6 0xdfc4ba4e6f86fe))) (q (q (w 0x36d66da81c29ce3 0x2c42739ca730c72 0x2cdc4b84e758176 0x19643744e7792d2) (w 0xc9c12c82229cf3 0x37bc5ab42598652 0x24aa73dc92f12ea 0xb22502c9b5140a)) (q (w 0x2ca273ec2a105fe 0x31644d84e7f8282 0x3a06602898e98b3 0xc266cccd912bd) (w 0x78c61d4e83814e 0x13c461c82fa9d0b 0x3a2628f888c9d0f 0x2542745c4c10a95))))) (q (q (q (q (w 0x2e72746c34b06b2 0x369c3584e8f83aa 0xb2418780d09b4f 0xdfc4b84e91859e) (w 0xa8418188569d27 0x2514428895a9d2b 0x3a6630a86ac9d2f 0x278c4a6884712f5)) (q (w 0x3a6e4f4898f13aa 0x201c74ec6250021 0x339c0a18bab1d3f 0x21bc675854f1786) (w 0x4a40578b1099d7 0xc2c01888351076 0x167c25381430346 0x180c437854b0a9e))) (q (q (w 0xf7402c83df0782 0x2f6c1bb83db084a 0x1cc402a87228253 0x1ef451488930fae) (w 0x6f43958049167a 0x210c42488411096 0x12a453985631622 0x20f42d5806b0d62)) (q (w 0x9413187b3106e 0x1fcc41a883b0fee 0x15618e85310c16 0xf7c02a8df31bd9) (w 0x3a2c09483db0bfa 0x22bc43783dd089a 0xf045ed82af06ee 0x4a60388e6280ab)))) (q (q (q (w 0xddc4378bc3104d 0x37b20decbdb066e 0xcdc1bb81bd19d6 0x1542f78bdb115e) (w 0x35cc413405587b6 0xcdc1bb805510de 0x108c1ed405597b6 0x227202acb2300aa)) (q (w 0x21e402e833b044e 0x138c06682a307ae 0x15425e8e4b097a 0x392a0dec33717b6) (w 0x15425e81bd0846 0x21e45e28716837b 0x6f423384dd0aea 0x2f6c19b82a300aa))) (q (q (w 0x6f619a854e80ab 0x276219ac623100d 0x13764f284258c56 0x37847338beb0251) (w 0x12f41bb84c50d4e 0x104c1ef84c5104e 0xf7c7264413897a 0xf7e25e83db0846)) (q (w 0x209a211ce4f1295 0xf7e262841307be 0x187a209c4c51c3d 0xddc3538413037a) (w 0x2f6c1ef86df097a 0x6f65ed83df10c6 0x25344b283a312f5 0xf7e0de8e0686ef))))))) (q (q (q (q (q (q (w 0x2ca40a28e59104d 0x6f45ed833707be 0x104e19b8bc287bf 0x209c398c2ab0d59) (w 0x104c5ed85bd037a 0xdac36f441387be 0x6f45ed8d99107b 0x1acc0df886690df)) (q (w 0x20d43fd87f70fe6 0x2f6c20983c113da 0x1cc731405580aa 0x111c0a180551c8a) (w 0x152c2a6886f08be 0xf7c0de8bdb13da 0x35cc33c8c9e80ab 0x1cc03a8227160e))) (q (q (w 0xcdc4f6854b1b32 0x15602a81bd17b6 0xccc4138e990dd9 0xcdc02a89ed0a96) (w 0x1561ef81bd17b6 0xcea0dec6f516c1 0x384489433390f2 0xf7e1ac8b7a866f)) (q (w 0x168a209c45b0da5 0x19e6126868d0d1e 0x276a345c68b0b3d 0x7c496468d8b5a) (w 0x251c4db895d1352 0x34442b468f9332 0x1a2e28e868a8ff7 0x25a2433c56900a9)))) (q (q (q (w 0x25f449e89971d1e 0x22765158e8e90df 0x2c1e01a80310a05 0xcca5e2ccfb1319) (w 0xcce38b82a30486 0x26a25edc49d0919 0x3a42675c9d900d6 0x26da67dc8790546)) (q (w 0x219c1ee4ceb99d6 0x137a02ac05508ce 0x30e40af43dd8ad2 0x219e580850482bf) (w 0x2f42703c56b1c75 0xa9c4384bd19c0a 0x387e007883490e3 0x109e2d184270b41))) (q (q (w 0x5144f68cfd1c0d 0x228615588a09c77 0x26f2722c6650dd1 0x23ba726c99f07d6) (w 0x2b9441a87f31406 0x15d45944a038f82 0x103c22984969c9f 0x74c129440d881a)) (q (w 0x1c4c3ef840c84a7 0xfac16d8bb2881b 0x141420d84fe85b7 0x114e2da85d08837) (w 0x2a7a5d9c0eb0061 0x31c6ae4e5980f2 0x3a662b487fc9ccf 0x3a866ae85231905))))) (q (q (q (q (w 0x1672751c28d0f79 0x68a752c4a30a1e 0x3aa60c58ea782c2 0x140a5bbc56d16ed) (w 0x90c0e34eab81ae 0x12f428d83dc9d5b 0xd861b088c687bb 0x11a213dc27b1165)) (q (w 0xac2ea48b3888a 0x1fc36948c7805a 0x3044218aa706ba 0x15ac234407f909a) (w 0x89c02e4eaf888a 0xf4c22d88a49d63 0x3e45834eb3935e 0x130475bc4ff1d6b))) (q (q (w 0x4f47584eb98a1e 0x21e4151833d0676 0x3aee00686de9d63 0x37f275ec00f0fe5) (w 0x2ca47338d5d0282 0x20c04283b29bfb 0x366e2ba8d9a9ccf 0xf7275fc2ab1c75)) (q (w 0x7141264ec180aa 0x9361b28285044e 0x391a757c4a11d5d 0x3a2a3c6a70a8e) (w 0x31f61558e3b18fa 0x13fa71dcab30fb1 0x34da583cb0701da 0x15a454b8e7f1c22)))) (q (q (q (w 0x14ba69bc4bd00b6 0x2d546ae4e478342 0x15d4727854b088a 0x1547574575897a) (w 0x393e15a84d496ab 0x6e459e8c2d0e3e 0x11c42c44e7f86c2 0x12f426f447188f6)) (q (w 0x23fc1f5840e9d87 0x255a040c0870102 0xeb2762c981051e 0xad45884ec7868a) (w 0x886110843c9d93 0x1ef2765c4a10d31 0x30c64058add1862 0xcf2766c28f0e3d))) (q (q (w 0x29dc5c84ecf84d6 0x22844134ed18b92 0x279a769ce07044e 0x3b4c4c74ac5958a) (w 0x27a42aa8ded1566 0x3b564f688269da7 0x3b4e56288591da6 0x282c1e583f1077d)) (q (w 0x297c14e829b0882 0x3ae44df8c590e0e 0x27fc4498e8f12f6 0x210c42488411452) (w 0x14c42fe894d0d66 0x26c42d588e5114e 0xe0c09c44419656 0xa6c0d383250652)))))) (q (q (q (q (q (w 0x39fc0e14005800a 0x210c4208a7d000a 0x7cc1e8871d0d62 0x1da422086071342) (w 0x232c59e872b0ea6 0x229c48c85311362 0x27542d589e711ca 0x18fc1a5862b0f5a)) (q (w 0x2b1442c898f0c82 0x34dc2ba400593d2 0x3b4c461800500aa 0x1f0c4f4444193d2) (w 0x1546fe45759daa 0x141ba86d30aaa 0x216422083430aea 0x165bb89e9158a))) (q (q (w 0xdd66168dc71415 0x24ca220c49f0b39 0x160a2bac9211566 0x1ffc2b34583898a) (w 0xad42e447c38092 0x34de31a89e896ef 0x22ca6e3c0051c05 0x51403a48b3893e)) (q (w 0x15dc1b686d89bfb 0x39fe11388a08aef 0x1f4275ccc831651 0x22cc6f44ed3870e) (w 0x10aa76ac56d00aa 0x5e40ce4ed7893e 0x25ec5a38b6b1db3 0x159c03589bf1716)))) (q (q (q (w 0x1ca402487610ffe 0x28c405a807d0c6e 0xd145a18c4105ce 0x40c76a898f051e) (w 0x229c48c86cf0a62 0x2b741ee89b111ca 0x30442089ff1086 0x3aec4b286b5109a)) (q (w 0x278c2b680551166 0x263c1a28a308acf 0x24d476a80bb0fff 0x26c475d89650ace) (w 0x15b402a83dd1166 0x144f38dc70c02 0x159c31189dc8acf 0x1f2002c00513c6))) (q (q (w 0x171c26a4567816a 0x2cf401d82bd185a 0x196418a48b38c6e 0xc25c5c0051463) (w 0x38ec41b4dc781da 0x3b6e37c80049dab 0x3b7630d86a90681 0x1a9c0a288311141)) (q (w 0x3b7e32c86e29063 0x3b52770ce111ab9 0x106c4334ed5801e 0x38440c9868690cf) (w 0x1722771cb291aba 0x219c2a94ee5899e 0x2eaa433c1950326 0x1a1c3338ee78736))))) (q (q (q (q (w 0xe643724ee98dc6 0x327c7714eeb8cce 0x12f42b48e990a96 0x57a64fc0051db6) (w 0x390464e86670a1e 0x130437386e310ce 0x23bc0b48d2c9dc7 0x1a1c333837d0326)) (q (w 0x1e3c0978c9d0dc6 0x31840268c8882d3 0x131438f8c9d0d0e 0x21040b4854d094e) (w 0x210c5538a390aaa 0x3c723814682d3 0x199c0c98df30b46 0x327437186870d12))) (q (q (w 0x210c5538a390aaa 0x3b6c64f8ee30d62 0x385a0a3c0051716 0x37cc2d1852f023e) (w 0x3274225868906f2 0x15342a786ab0dc6 0x28e42aa8169028e 0x2a9c3038b8b121e)) (q (w 0x3b6c77186b11086 0x53a08fcc9f000a 0x267c4de81478e6a 0x2124514811f13a6) (w 0x1476d8ee30d62 0x1640b08a9e823f 0x37cc2948c9d1a2a 0x28e20b4c4a3084e)))) (q (q (q (w 0x3274774452f965a 0x15542978a01193f 0x1408f85fd02d2 0x1ba208fcedb1716) (w 0x1e403d8665073a 0x36b40a788028a5f 0x19143338ae5001e 0x47c2b684da9a2b)) (q (w 0x76c16e411f800a 0x267c1e888a49c8f 0x1c7a774c62b135e 0x1b8a776c5d505b2) (w 0x1a1c1cb8c9d1a2a 0x47c35888491452 0x34560028edb1dc6 0x12a43178e6d0f85))) (q (q (w 0x3bbe4de8eb307a2 0xe5c64e800f1405 0x1a1c1be83950726 0x3b6c68a85fd000a) (w 0xe4c3434a03823e 0xe4c6d08d609a2b 0xce40e286789ac3 0x1174374887900ba)) (q (w 0x181c0d185a30d12 0x3a242a58143027a 0x12f42b48a971d32 0x280c76d811f000a) (w 0x37341e488ae8673 0x39b4320808a8cf3 0xf442ea825f0ca2 0x22e25483eb029e)))))))) (q (q (q (q (q (q (w 0xf2c4658d330e0d 0x5a42aa864119d6 0x18fc52f808b1332 0x21045538a291126) (w 0x25cc25488431092 0x26a44db86b113b6 0x273448488d5112e 0x3b8c5c5890f0cfa)) (q (w 0x3b6c50186790672 0x22e002811f1a2a 0x206482808111ed 0x228c4d78eef133d) (w 0x212458780810c56 0x14c42fe86b11dd2 0x280c33c83391dc6 0x22c002811f1db6))) (q (q (w 0x1c8c6aa872a91ef 0x1914374886106fa 0x25e44528b7d0796 0x26bc4de894b1d66) (w 0x228c470891513a6 0x28a44ff80c10c56 0x2124420884d14fa 0x381c11786b11086)) (q (w 0x23dc30381690aaa 0xce47718b8b121e 0x345476d8a030cf2 0x22e0458005023e) (w 0x210c0ea829509dd 0x21044ff88491452 0x5a61538d60823f 0xd2c3c783530649)))) (q (q (q (w 0xe6464e8e1e8673 0x3b7c21244ef8736 0x1437c808b13ca 0x181e3788ede884b) (w 0x227c71a8a5f17ed 0x1fbc3cf891111ba 0x262c14a87bd102e 0x16ac4dd89ad0952)) (q (w 0x15541e48dcd13a2 0x3b8c61b860709b6 0x1bc4277897706fa 0x1a1c0458425000a) (w 0x3b6c64e4425800a 0x10941ca83971c3e 0x14343808b000a 0x10967708b288117))) (q (q (w 0x2ca46ae81931c21 0x201c532880289df 0x36b40078ae50c8a 0x154a303cc9d0dc6) (w 0xe64303446188c2 0x63c1ce46078736 0x1ba60c58e108cf3 0x15a454b8d5d0b46)) (q (w 0x23de75f8070914b 0x28ac5b94905872e 0x2ca61f58a039d1e 0x2e2e25e856913ed) (w 0x258a5cfc635173d 0x2e7c4d789bd1672 0x210c53e8aa70aea 0xb3c20f81270d62))))) (q (q (q (q (w 0x12342ca85990836 0x15542cb8c471c22 0x9144fb855300ae 0x1a9c35481fb0456) (w 0x1e430086190c3a 0x111c002866f00f6 0x1382115c08b1716 0x15a454b851b1c22)) (q (w 0x12a4419441f897a 0x26344d789bd12f2 0x22c1158de0891b 0xea61d484248457) (w 0x13860458ec10c01 0x15d66fd8e6912e9 0x312a419c00f1a45 0x2bfa5c5c6d30696))) (q (q (w 0x15342cf8c470342 0x210c5538b8a8343 0xe640d085550d66 0x106c5f48c39082e) (w 0x14260850f10ce 0x15d20d0c08b0c02 0xe6c20bcc4b0c6a 0xe6420b4b9f8b56)) (q (w 0x210c2d58b9f1066 0x1bb40d086b10dda 0x14270822b0116 0x210c2d584168343) (w 0x143c6298be8882f 0xc25cfc8491452 0x20cc72f82091b8a 0x19c43228bb10396)))) (q (q (q (w 0x21245148b9f082e 0x68437086b10c8a 0x8ac04586010c06 0x39746f0800509c2) (w 0x1c144bc41a18116 0xdf44338bab0732 0x35c2e886450dda 0x143c5f484ff07c2)) (q (w 0x212451489d30982 0x2eaa382c84113fe 0x1f0a5cfc5e10732 0xf2c0358e7305ce) (w 0xa543e88d550012 0x1bb41be8b9f12f2 0x16ac48a88e11146 0xbd417f8c1c973f))) (q (q (w 0x2fde6e18e5f1266 0x2eaa60ec2951a31 0x258a5fbc67117ee 0x2fdc33b8d6917b2) (w 0xfc40e58c1d12f2 0x191437085d10ba6 0x27840f98531173e 0x263448a88e11146)) (q (w 0x297c25489d30b56 0x1c144de8eb30952 0x28a44ff88930182 0x21044268a7d15ba) (w 0x180c30088431092 0x26bc4c6808b0456 0x274c2d5800509c2 0x30e20d0c6b10342)))))) (q (q (q (q (q (w 0x219c20d8a3d1a96 0x333a115c2730982 0x1b8c00244e1868a 0x9cc77346e18342) (w 0x19bc6f047058dce 0x2f6611586e6973f 0x378c213818b083d 0x20ca20fc569152e)) (q (w 0x109e37382730736 0x107c21384171cb9 0x1b845cf86b117b2 0x1404586010342) (w 0x109e2468840882f 0x21045cf87050919 0x16ac3718bd90d62 0x68420f841713a6))) (q (q (w 0x68604580050c02 0x352a20bc3f717d1 0x19bc5f9441f8916 0x1b860a08552891b) (w 0x19da5ecc7610339 0x3fa5f4c07900ee 0xd144af4bf78602 0x33ae0e28e7c988f)) (q (w 0x1f0268ac5ab0e0d 0x16ac4ad4d1986fe 0x185470582089a47 0x5dc3c14d338d52) (w 0x5de1d683af049e 0x93e71e86150dc1 0x21ea30acea11d85 0x361400246e198ee)))) (q (q (q (w 0x2d0c69641a18342 0x59402e478391de 0xe6437641658496 0x31de03c8e0e90f7) (w 0x1b9a5b7c37f16dd 0x352e2a58489175a 0x352a6aec4890a9d 0x352e6ac856d0de6)) (q (w 0x1b9c1568d5d1759 0x2fa46a584c50daa 0x352e379856d1ab2 0x35764ba8e8f1291) (w 0x376a621cc431375 0x126b0c1a10116 0x33326d0cd611ab2 0x1eb41934dc38efe))) (q (q (w 0x38c05a8d009bc7 0x382e31189d89a03 0x35322b3c0bd0acd 0x22c30080050456) (w 0x397c356422b9b42 0x19bc70f839b1a66 0x8222bcc5790ce2 0x2d9c0bb42099cbe)) (q (w 0x2d8c1928d01017a 0x315c3d687b9102e 0x310c25482ef06fe 0x15cc2bc89ad12ee) (w 0x19142d585310aaa 0xd1414786390c16 0x277c30189bb1316 0x258411589d10116))))) (q (q (q (q (w 0x6846d080051ac2 0xdfc3d68b628af3 0x8244d689771886 0x32d409781910c2a) (w 0xa3c11585790a9a 0x1804301898b12c2 0x387c4e885ab0116 0x368400286710cde)) (q (w 0x82602a8d610342 0x822115c1410a99 0x19c43378e1f049e 0x160d08da1000a) (w 0x68400284c51069 0x22c0d089df1c16 0x22e07082e0800b 0x6862a58d450aa5))) (q (q (w 0x1f0a104c41f1759 0x1a24452424f82b6 0x82437345798dc6 0x2ca449f42098dc6) (w 0x21ba30ac99112d6 0x1a94514861314a6 0x18546fb48358e76 0x26f230ac8350952)) (q (w 0x18ac4e9483596ca 0x233c4bc48a5939a 0x259a621c2951653 0x310c49d897d1c62) (w 0x20d445286150d46 0xe740c785a50a56 0x1bd448785fb0bf2 0x185634486670c8a)))) (q (q (q (w 0x185464f839b11a5 0x199c64e8ee30dce 0x15e400286f50dc6 0x15e600286f500aa) (w 0x2c1427e8b010341 0x185628881a18982 0x138a127c24f09a9 0x2a5c28e868b0dd2)) (q (w 0x1eea345c4bd0ad2 0x2dea127ca7d049e 0x15e46f646e9868a 0x147402a84de8af3) (w 0x25ea41ac4bd0ad2 0x399443e4c579406 0x21f618182a11d2a 0x6fc38f8809148d))) (q (q (w 0xa5468b4c9f851e 0x32e653e8cb8996b 0x2dea680c52b1815 0x345e4a08957051e) (w 0x4b25c3cb87102d 0x4b6065830f0a4a 0x16ac4a6887d18ad 0x259262bc9bf07d6)) (q (w 0x185462c8c57193e 0x26842fd894d1362 0x290c2d5898f0bf2 0x1434580050af2) (w 0x15e452189d48d17 0x38aa2bcc0050d16 0x340a345c1b1015e 0x315e4a489750aea)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18791727109),(2,1117020816129351866),(5,15089733908562725355524),(6,139101912670389),(7,113261375897747),(8,16107323504),(9,129208119943343),(14,3136315827835799674905),(15,3210116314929519992857),(16,140754200355017),(17,140754200436937),(18,1196039),(23,1196169),(24,1237138),(25,1368210),(26,1630354),(28,145138219417609),(29,169328347734036),(30,145140367032329),(32,11275534473),(33,13423018121),(34,13423149193),(36,15089778950057228369924),(37,17181941947),(38,140197530869811),(39,188186834760201105790816354310),(40,108209781791925588034134052),(41,1540278906820091926),(42,15638159557),(46,13691617436),(52,14942214005766452543494),(53,544986138285875268),(54,1121528814340014256),(55,9408681751339450286230),(56,1302674),(57,1433746),(58,1695890),(62,210470662604424519479910858758),(63,207266330951709),(64,1477307135977652241),(68,1085498367650898096),(69,11437373169107428753433),(70,16107577515),(71,1387177408398270484),(77,10404224894390134603803),(78,124824616366432827151122451),(84,17114833116),(91,11363757328497979400217),(95,10182836931263069331474),(96,3547457),(103,65289853518029061671288978),(104,954848893111279762),(105,534854176828936405283429826696),(106,954862087519273109),(115,10256777031044749778962),(116,10671562903),(126,77380661267709588615381144),(127,963857191877664914),(128,8670825501388973662362),(131,1148547113099509926),(139,544968543817728020),(143,113945058969358580081680425),(144,1612420065151172646),(148,1135039061318549650),(150,616558824954601489610138919048),(157,8670956118424228823199),(160,14698143899),(163,13209021818475291271241),(167,1612349146651091017),(168,37783396483962196598063108),(170,175926021586973),(175,69521167673662057521463454),(178,112162870960283),(180,77380661380294631497326750),(184,968391031967572169),(187,435579043755315770397467999636953747382290),(196,130869688371029469389119510),(206,1297054836638056472),(208,8486488680986473726138),(209,88521290514584),(219,170980971003954),(221,1144045709810909342),(222,1148554810351902895),(225,10773132750418941878306),(227,11544101029),(228,12080996517),(239,10846928735012546469922),(240,10847144907794660253730),(241,3088713),(245,69823399128553068216696982),(246,100067236446375),(247,169328347815956),(248,126456052433063),(251,544968543952085028),(252,140754200363209),(253,102266259726501),(255,16980517077),(260,633902377990606257510164390074),(262,38552277366826182375814960732941197464),(263,195717969240100),(272,4036884103174352600383045021661798129329340455),(274,1071985917487866029),(277,120960977617055),(281,1400667318371532822),(282,11585118262331840020525),(283,11807303349947760787501),(284,21475344429),(285,175926021562405),(294,8892389092256921264297),(295,567611592883692314841124123678625142800388),(296,175925887361063),(297,10920936397035444445192),(300,6369414459848786694579663816376346),(301,139104932921545),(305,1196037),(312,131405465313438),(317,1441220604396412969),(320,11216124826914795126824),(323,97318457409704),(324,131954214576300),(335,1338782651207984607975840436764676),(342,851282594758877330),(352,9408897926320587399322),(355,3136315827835799674900),(362,1121514519010893970),(365,886468435344656942433586110519),(371,169328347856941),(372,16980287634),(375,1878051627853299762),(376,623994323983120708371173310585),(377,7010587006258583486614),(394,17114734830),(400,544996034964373574),(406,544987237797478470),(409,7527127368819182772372),(410,15704670321),(411,11437373169107630080025),(412,1032513932521261816584677580850),(422,1387141124380270633),(423,1387159816480661533),(425,130857656139819),(426,6937297221330591185111864796446741),(432,1711436583582212125),(433,2515206976177037316018260806860804),(438,139101912670395),(440,2292105426830165765949484571869188),(442,8377598313280522735265044985069572),(443,9371765743543955284036),(444,138552223965370),(445,99135717566478937183559705),(454,14905252970223303507998),(465,463908148705927209),(466,1121523315305283753),(467,31133049957880832020783129),(468,8597173650677491515550),(472,13134464626585258762260),(478,544986138151632964),(479,126034132625999394608021571),(483,1531274456545730627),(484,139103053766828),(487,1477242805352472646),(490,11953868503918762827842),(492,13691846853),(493,14228717765),(494,120410819076292),(495,37782547807641712839770153),(506,12027664488512367419458),(511,117661570236615),(512,126457663258823),(513,126458200129735),(514,126458200178887),(518,54500619650197871383622213826284421126),(521,208915598516284),(523,986407080080040137),(525,1049456924771819670),(527,1076480721894891706),(529,1135006073419169829),(530,8117553797861740069022),(531,933482959843973777847433003106),(534,12617982821817884336153),(535,569516497928940579173858312344),(540,16980353196),(542,7343049350197241128486661276581930),(544,1153042465383096521),(553,1612349146650951747),(560,995415928266662042),(562,9445813948410941210784),(568,1477241706377764937),(575,125732343947000001010942022),(576,139103053717676),(582,1148547112764137679),(586,1513254010252525640),(587,1513271052884099148),(589,9408807852129016660127),(594,1080978823360118984),(598,118761685926034),(611,130857387704466),(614,69520245214845787197210774),(621,140204713058524),(622,138555110015096),(624,544967994062028820),(631,8117553797861740110010),(632,113261375971486),(636,12617996332615760011289),(637,77077544364569200979935353),(646,8117535783462223683670),(663,9445881516149314109622),(674,31606021166182012653198222890172974050588663791620),(675,8670965130571822882989),(690,230284051237417362433687814148),(691,25692219556204164505796614),(698,1032514536209345353748117733435),(699,1153060607660613819),(700,9298244508768351772858),(705,8080637790615867154584),(707,1396149973036736550),(708,1477227412391010374),(717,9187564034978299281544),(733,27808503967444253712728089),(750,10920981438528873594905),(751,1148557009912471767),(752,140203705950367),(771,59488145739655786590361790121736921271),(774,31133308234820810900430901),(777,3547447),(778,9187514497032605204666),(801,307042983576775559181114671108),(828,860289795624386721),(833,927837191354384408),(835,140203907686590),(837,828762948897120277),(838,138554169589859),(839,579420623739227657459282935914),(845,77380661380308926557708457),(850,237501088940082),(874,140754468692156),(880,222852178285380721557119303684),(884,29621818855846157352321065),(885,1153061708514181295),(897,12618036865013211799574),(898,77380661429852370615328892),(899,544989436820758578),(900,1531274456680013844),(901,14647012050793696116740),(902,14794586003383372529668),(903,14942159955973048942596),(904,14794631044877875544068),(905,15089787958356128956422),(906,169331434946613),(907,918837140468826260),(908,1531274456948449353),(909,1153058409375244457),(910,544989436686442532),(911,227055728476210),(913,1032561981787847661557481783300),(914,3252489),(915,14610172612439680614406),(916,14499483139698522718212),(917,14610163604140780027908),(918,14794640053176776130566),(919,14942204997467551956996),(920,124258908332179),(921,14351918195407746891782),(922,17181958255),(923,544986138151632969),(924,129660910084843282132140099),(925,233103042428978),(926,118210788769875),(927,231453774987314),(929,3252501),(931,3186967),(934,140754199945369),(935,1612420071593664610),(936,2793753),(937,3186971),(938,3219739),(941,235302065684530),(942,3514711),(945,31133049971391630902894617),(948,3252517),(949,3186983),(951,3252519),(953,31133455732189664775536648),(955,1711436583985127484),(956,1477228511432826888),(958,3547433),(959,3186987),(961,93094889006653313203290148),(965,3285297),(966,3383643),(967,3416379),(969,1396149973036736534),(970,3449141),(973,3547445),(974,1531292598890307604),(976,3449143),(979,544969643463589910),(980,3383611),(981,3416411),(983,1616822506151526422),(984,8523368657784919146649),(985,1196049),(986,2629943),(989,1531274456680013892),(990,229254751731762),(991,93701049016916505224691750),(992,927841590474686518),(993,307037240588836579333829165060),(994,3252549),(995,3252551),(996,26297162202974379978555414),(998,14315182349739825954820),(999,100063678734341),(1000,421967250557172199599835663569578553819140),(1001,14630928474),(1004,12483444794),(1005,8781695141208057569449),(1006,1085494518957334697),(1009,3615976216347537866788),(1010,3449173),(1012,544986138554310729),(1014,140754468430005),(1017,11275485224),(1019,15436234854),(1020,14430150854),(1021,524942193923226597285241749650),(1022,1153054010523689161),(1023,9371783757939310239764),(1025,13422968904),(1027,15704670314),(1029,3416421),(1030,3449189),(1031,544987237797502998),(1032,13135468926553853173796),(1033,77077064749239777877254327),(1034,1387141674538803236),(1036,127008023158985),(1038,3416427),(1039,14647124667723489001476),(1040,3187055),(1043,2080914),(1046,544989437089194034),(1047,3481969),(1048,8670992152168043602067),(1049,1080977171944816765),(1050,136904835817685),(1051,16912629884),(1052,12215009334),(1053,14228275284),(1054,139102986395821),(1055,855784546460942375),(1058,118761685950662),(1059,4612194981814089474089),(1063,11806425146921314607145),(1064,169328750534697),(1065,209463542431794),(1066,1531274456545697812),(1067,828761849185239188),(1069,1139513522209980564),(1070,819747494782476325),(1071,195719982514212),(1072,1032550203062307902870994173993),(1073,16980517051),(1074,1121517267924459716),(1075,70428415481232585808928927),(1076,229253677727781),(1077,1121523315305259177),(1078,17114800191),(1079,93700237423229859704143944),(1080,12550823990),(1081,16107151365),(1082,274854729019061305799199555590),(1084,112162871140533),(1085,140203705950383),(1086,1121522763334852776),(1088,1139515171880214698),(1090,1153058409979240617),(1092,13135468926553383272468),(1094,8117540287063797440665),(1096,8892389116449197318345),(1097,3383639),(1098,124258908332213),(1100,29621892683356498238521369),(1102,1616848895034712105),(1104,986391685037899923),(1106,138554170458214),(1108,12544168813477774123033),(1109,102763159162152673310318617),(1110,124259109609619),(1111,139102986395829),(1112,8043600154838470156311),(1113,3791545930403322106763063441053969913460342788),(1115,13209012797537443446854),(1117,131957099831408),(1119,16108044413),(1121,17047568509),(1123,196819494387719),(1125,208915598581789),(1127,128655075287094),(1129,1053955574180593789),(1131,1441220604195168304),(1133,1396149973305188390),(1135,229255087276082),(1137,66527366365234),(1139,1531274456545771597),(1140,12617996332616565383199),(1141,33249260510082084213694514),(1143,927840490963058740),(1144,544986138151632973),(1146,1153054011731804241),(1147,120409275457695),(1148,11437373172956055117849),(1150,188572821504050),(1152,968389381894627481),(1153,981897980142665818),(1154,140202430914719),(1155,272377942098592433878585532469),(1157,140204444573927),(1159,15705358435),(1161,1396146124611698710),(1163,170428262178838),(1165,120410953269398),(1269,66527030820914),(1270,120960977428627),(1271,14462598659850004201478),(1272,1582191371073917402547305542893572),(1273,2089281327771555914135819929124868),(1274,1040450275608510665),(1275,1058466873409683663),(1276,3375225),(1277,66527836299302),(1278,2809977),(1279,3383607),(1280,76171477256712379035877500),(1281,3800470670434516787241),(1282,846820508001719015980996902967),(1283,1541626551262151142884897198227460),(1284,115708633757849303062952939926953771712516),(1285,14351864145614343290884),(1286,1540292101295194191),(1287,544986138285875220),(1288,1582216129875072045039775274549252),(1289,11363577188362316185625),(1290,28715308981086772334297094),(1291,3800452668132514504777),(1292,1878051627853299732),(1293,129208120131762),(1294,215420307399717210549720915988),(1295,11437445230550093021225),(1296,11437373172956055093273),(1297,3481957),(1298,7859128224800700661913),(1299,140203705983135),(1300,3481959),(1301,2941239),(1302,4612095892726682656793),(1303,968374537346662553),(1304,17114734827),(1305,3088727),(1306,140204713058511),(1307,195726290993188),(1308,1711496513744511068),(1309,140204444623086),(1310,131404995747998),(1311,136903627808918),(1312,140754468577483),(1313,140204444623083),(1314,140204444156057),(1315,1603335349118509092),(1316,3383655),(1317,162730741145638),(1318,255045269358160792482652389396),(1319,1387177408666705956),(1320,9445705857618616221848),(1321,13208364209366475923529),(1322,136905372795096),(1323,136905372786904),(1324,1121496924677259414),(1325,2531449),(1326,1540287703517159503),(1327,108211478892380371997573199),(1328,1333127614860410916),(1329,3473529),(1330,13208364211565834723401),(1331,544975691784421384),(1332,255045269985485213823152980018),(1333,103366957998188231062380569),(1334,9408924972109151125670),(1335,1148520721666203814),(1336,13208364209366475857993),(1337,66527030706212),(1338,31133455808773400576704534),(1339,2924853),(1340,3800335553099242700820),(1341,1121523865061073065),(1342,3416405),(1343,140754603090151),(1344,1751954682080706564),(1345,1387177408398270500),(1346,72846340961487381033566376),(1347,17181958207),(1348,3514709),(1349,1932090974889607188),(1350,824258248953872534),(1351,828762948696719399),(1352,3407993),(1353,1396148323769171990),(1354,140204713058535),(1355,14698586266),(1356,113262516822174),(1357,2547833),(1358,14430150806),(1359,8634067138824441004186),(1360,2548021),(1361,1153058409979502793),(1362,8781690634858308944030),(1363,3416445),(1364,3121529),(1365,68727597662268),(1366,1153061708514517182),(1367,169881123831858),(1368,3481897),(1369,208915598639163),(1370,1121500773102297238),(1371,12544177830023884349465),(1372,186931338715141),(1373,186922815889413),(1374,1139515171880214682),(1375,71939646596776409353797790),(1376,855787295844245658),(1377,1121515067961417897),(1378,28254912760),(1379,2629753),(1380,66524614721568),(1381,3449209),(1382,8117540287063797637321),(1383,1040450275608436886),(1384,1153058409979510985),(1385,3514649),(1386,1607825203843858440),(1387,8781708652557031366857),(1388,118761685434451),(1389,968389381894693023),(1390,3416373),(1391,1153058408301519029),(1392,1153058409979633880),(1393,1153058409375244441),(1394,1035941175671111782),(1395,1040432131384615062),(1396,93090719587568061463805988),(1397,140754603008207),(1398,140754603040999),(1399,8781695141208057634985),(1400,196819494158374),(1401,1612345297286537254),(1402,196819964190790),(1403,3121493),(1404,1153058408301502617),(1405,66527366266918),(1406,1148554810352271576),(1407,100065961246871),(1408,126457461932231),(1409,23892639749),(1410,120411020517526),(1411,118761685926041),(1412,1071984270165958695),(1413,15704498181),(1414,972895730905194646),(1415,3481929),(1416,544982289659494420),(1417,102266125508775),(1418,139102651064468),(1419,124809067028626),(1420,1153054009248186521),(1421,124258908332215),(1422,2089281327771039405301756061679620),(1423,140754602614943),(1424,1153058409979224233),(1425,14832795845),(1426,136903760986184),(1427,70126220762173494508462216),(1428,138554170064950),(1429,3187019),(1430,3121273),(1431,11363577188362316300313),(1432,208915598639157),(1433,544986138151632916),(1434,1387141674136051732),(1435,12618036868861838114889),(1436,12544200349122673680409),(1437,2089303612203088261587729672962052),(1438,14315015698961427202052),(1439,8523251546600273944726),(1440,8781690634857973596329),(1441,169328750534692),(1442,1121517267924459668),(1443,1441184320042999840),(1444,102266795630643),(1445,1396163716932083743),(1446,1544788553761251383),(1447,140754602647735),(1448,1860040527677153333),(1449,140754200363223),(1450,1085496718450712781),(1451,12617964804669589348377),(1452,14499438098204019703812),(1453,1261037034668236822),(1454,215427259202817858582060670998),(1455,112712626946228),(1456,1153061708514156719),(1457,1414164371814653978),(1458,1148549310981316694),(1459,1612349146650828835),(1460,130857656180938),(1461,1396148323769270294),(1462,972895731106373791),(1463,1697889498803093526),(1464,140203705983159),(1465,13208332681418425950249),(1466,4464526443738177118233),(1467,13134523170631635591189),(1468,11437373171306787651609),(1469,29621818855846707108134953),(1470,13208364209366475661353),(1471,11363577184513824161817),(1472,1616842849465811012),(1473,29622077164319030540410921),(1474,1153058408234393753),(1475,888906238060421012554649059364),(1476,614082641722238621718240624804),(1477,1711499812279394396),(1478,140754602025023),(1479,17181941821),(1480,1387141674270367780),(1481,1387141674136125481),(1482,65289853400927223680278664),(1483,17114800366),(1484,4612100382582012002345),(1485,3615931166055666696233),(1486,170428262178854),(1487,1148556459552661711),(1488,12617996334815924117529),(1489,68727597662261),(1490,8634062628077853696147),(1491,1076469725167837367),(1492,140754602746007),(1493,1135020367473262716),(1494,8855513644349823500479),(1495,8523251547150365376681),(1496,196819964190758),(1497,12282175639),(1498,981901272838471763),(1499,131955623436372),(1500,124259512541362),(1501,77078319019720707825705013),(1502,767592950577887103354531102742),(1503,1153061708111470767),(1504,17114316911),(1505,140203505017022),(1506,1135009372893577279),(1507,7822104082230603603991),(1508,70729171056983362579579052),(1509,140754603040975),(1510,1153058407294771353),(1511,131957100544084),(1512,8670987631525918818479),(1513,1396146124410462255),(1514,950363987597811866),(1515,1540282755714834502),(1516,1765429197884588056),(1517,1085498365973184710),(1518,1071985919434211494),(1519,1396176911071592495),(1520,1711436584051974173),(1521,1071985919098740941),(1522,9335110951675620638893),(1523,963886874597425235),(1524,1080995317913796767),(1525,9408897943914786971846),(1526,70125667467947571359850649),(1527,129208120205519),(1528,1153054011328946352),(1529,1071985919098839247),(1530,8781690634858913194150),(1531,64684357468948181596430482),(1532,128656686538949),(1533,12081004709),(1534,441397847418904617),(1535,1878054926186668085),(1536,1153058407294886041),(1537,1153058409308422345),(1538,139650191056955),(1539,140203504820414),(1540,15121510078609214046209153087049875460),(1541,1153058408301519001),(1542,1153058408100192409),(1543,1878059873988993079),(1544,66524413337641),(1545,1441214007326769193),(1546,1657386792661942313),(1547,15121652085187000624538223610226065412),(1548,140203907727550),(1549,7932955736791659724953),(1550,51509674140279809521450803599419424772),(1551,1387141674270367785),(1552,1878054926790713394),(1553,1878059874593038386),(1554,972895731106373785),(1555,118211795673241),(1556,1032507282617525124442947469353),(1557,1153058409375523029),(1558,14351949740946371952644),(1559,170978017976361),(1560,15385025956970049716260),(1561,1085496718383702214),(1562,1531273906789957709),(1563,140754468692181),(1564,113261375897751),(1565,12101424440460393652249),(1566,131953475952692),(1567,1387155418031472669),(1568,1387155418434150429),(1569,1135035761172111411),(1570,1540282755446382614),(1571,1080962874132111419),(1572,544986138151395347),(1573,131953878605882),(1574,1333126515751460900),(1575,7708093141928742799308539774328882),(1576,8080619771269689360530),(1577,196825936937063),(1578,17047150771),(1579,39881180834144246624989111109590728763),(1580,139652339761235),(1581,837768498012176421),(1582,128657693196491),(1583,31057935743269785079670584613980085083178251894788),(1584,102266796671027),(1585,136903627784390),(1586,1261054626854281224),(1587,128654940856372),(1588,97318457401512),(1589,77380144857964061526417576),(1590,31132976130364993576517673),(1591,197368914526258),(1592,1531274456545533971),(1593,1121514518809600153),(1594,1121516718168400025),(1595,113812272791734),(1596,14315236392935354400772),(1597,77380107883402326869377224),(1598,542281213413427155603989627027),(1599,9445818447612186329257),(1600,1878054926387961875),(1601,98966449619093),(1602,1333094629511577608),(1603,193132549993065123368197554182),(1604,9408767324130752495668),(1605,124259512279187),(1606,128656552321223),(1607,128106796474565),(1608,968391031027835033),(1609,1121523315238387913),(1610,1540282755446382662),(1611,8117535783464169840788),(1612,1531274456948449348),(1613,1582191376212774491127563522457604),(1614,140754603090127),(1616,1612349146650714147),(1617,1333126515751460872),(1618,127008023134409),(1619,12544168821175362166809),(1620,1878059875398467634),(1621,213310087823369),(1622,188022327492615),(1623,7018411948854286449054533474811925),(1624,120960709206164),(1625,544994384287326263),(1626,29621892683360896553508889),(1627,140751985180753),(1628,1878082963934691396),(1629,1153061706769293465),(1630,121510330695877),(1631,117661368910023),(1632,120411020501140),(1633,616564567463073759923684302996),(1634,12101446958458664722457),(1635,1441214007326769199),(1636,187473309876274),(1637,131952670646312),(1638,1342130966160039973),(1639,544968543817842708),(1640,4464494904794943995929),(1641,810733705035440277),(1642,12765570287955625025562),(1643,990910679573217349),(1644,1080992565509988404),(1645,8892389116999288766630),(1646,88521290481813),(1647,1387141674135920659),(1648,9187518980837935972488),(1649,1540278906216013846),(1650,1396146124410445846),(1651,140203236245679),(1652,117661167575215),(1653,846777347407716521),(1654,102816418258996),(1655,229253677752355),(1656,28682984419982309845688739230674320646646179872772),(1657,17181941973),(1658,1387163115082653732),(1659,117570913933355202111471622),(1660,119860459299015),(1661,616558220159672806966648078482),(1662,855786745484386458),(1663,139649251450917),(1664,140754199961753),(1666,1143997874074738711),(1667,170980635459634),(1668,8892375597402300137608),(1669,26297272829388478740840473),(1670,105015844110507),(1671,75264524574546076341141640),(1672,7859159753297432559769),(1673,540419908344620273069980401755046931382276),(1674,544992185599828018),(1675,4340881364374100580632849967185979),(1676,7600878309168632029243),(1677,120960977461407),(1678,860289795624386715),(1679,1153058408301404313),(1680,245135098992517561557031370756),(1681,126455917600820),(1682,1153058408234295449),(1683,1724175665335251888982071854546948),(1684,14124447072712326717601454937149063172),(1685,140754602647711),(1686,927843789497942074),(1687,1121515067961442473),(1688,1058470170803519660),(1690,14832804012),(1691,17047715953),(1692,26297272829387928985026585),(1693,136903627784342),(1694,66527634800690),(1695,819742003801809045),(1696,544989437089210418),(1697,65289927178883674611581077),(1699,1121524415085543584),(1700,37782141979269342450565145),(1701,77078356133926475786838202),(1702,17114833086),(1703,17114832959),(1704,3800452665383399792690),(1705,968389382095708310),(1706,12545227169837714227229),(1707,1531271707766693965),(1708,17114833134),(1709,1135028614817333413),(1710,93700606277036640299704379),(1711,136905372655817),(1713,544983389171138582),(1714,17114734782),(1715,12685050021),(1716,544989436485001269),(1717,6936804533563641110676),(1718,136905372795064),(1719,4612100382582012002324),(1720,75264524651094624347521176),(1721,17114800318),(1722,8781695141206715383966),(1723,1085494517682479270),(1724,14295916630),(1725,1148557009375371451),(1726,140204444393656),(1727,4612231000715101093913),(1728,130857656017066),(1729,17181941979),(1730,17114833115),(1731,140204713058494),(1732,175932665479228),(1733,17114833109),(1734,65289669010057028514939032),(1735,140754468642997),(1736,1148554810352115913),(1737,136903627808966),(1738,136901614297225),(1739,77380440014875341092094105),(1740,8670960626972128403628),(1741,1058466323251028140),(1742,104576695492558151838416922),(1743,8523224525002509721750),(1745,544983389372465174),(1746,9408915964910835785879),(1747,68727597662267),(1748,959382180894810260),(1749,117661771563207),(1750,963883581633183830),(1751,1040449724778659998),(1752,1040435979809628329),(1753,8818584116956870533279),(1754,1541591888941272553707278082113540),(1755,1085498917339250839),(1756,17047412947),(1757,626462647500465537906331951257),(1758,139651802579102),(1759,12766061181414587195474),(1760,1153054009718202543),(1761,1751958532250755109),(1762,9408663734191356371091),(1763,14429659287),(1764,12544767872495180750916),(1765,544758000333977082968624504882),(1766,140754468380845),(1767,13208350698567593484326),(1768,13208350698567593484329),(1769,9298194960917522522197),(1770,8781708649257690824860),(1771,35228720495529514725713124226270404658),(1772,421967250374600801396843684066801486004228),(1773,138555110064248),(1774,131957100281908),(1775,138554573144188),(1776,16913400042),(1777,15495544278082228994074),(1778,945860937390481556),(1779,136355548995704),(1780,139102986535099),(1781,128657222672470),(1782,17047716074),(1783,8855473093253559672903),(1784,76170812957749643903467588),(1785,1148550410896343248),(1786,107603031832668792911839300),(1787,963886880972759098),(1788,1053968770869780564),(1789,1080981572541087827),(1790,120410416308379),(1791,990912328102305951),(1792,17047617661),(1793,17047716080),(1794,129207784431791),(1795,14832853164),(1796,17047617770),(1798,824258248618221716),(1801,14698569935),(1802,1117024657372807275),(1803,6936791021115222990996),(1804,1135035762783666334),(1805,131957100331066),(1806,16107323499),(1807,1117005968963780728),(1808,17047445715),(1809,1080977171944816752),(1810,8634067138824709456069),(1811,972895731307921591),(1812,118211795894455),(1814,990912328639250629),(1815,140754602680495),(1817,7896044216645155479575),(1819,972895731106357427),(1820,1135024768069632083),(1821,1711470122781089884),(1823,113262516879511),(1824,77380661281220939132428446),(1825,1017932277471658171),(1826,1153061708514320574),(1827,11437445230550093021219),(1828,14832853189),(1829,120410617741509),(1830,9298122893429356421191),(1831,102761830983068566870712357),(1832,120410953392278),(1833,846827157684301983855143534674),(1834,544996034964021289),(1835,94905288791508336031121434),(1836,8634067138824306417818),(1837,6936804533563976687785),(1838,131956831395942),(1839,12282388639),(1840,841875396936855634204349661252),(1841,1135039061318549662),(1842,1237141),(1843,21475344401),(1844,1878054926186668087),(1845,1116992771199557683),(1846,544982289659494429),(1847,954863182198333499),(1848,1080963973643755579),(1850,4464494916890578559001),(1851,846820507485345285507434299446),(1852,1153061708514549950),(1853,6937178365188342412731275467743314),(1854,846777347407683748),(1855,8670956106328527184019),(1856,139650460467263),(1857,1269911),(1858,13909205359683929710617),(1859,7600914343464887763102),(1860,990909030104211609),(1861,120960977658058),(1862,102266662002749),(1863,1396172513293557801),(1864,616558219569349973360910762130),(1865,1035927976698961979),(1867,11364230276286700634171),(1868,1153054010456580297),(1869,76776087785532469097709736),(1870,131951194251371),(1871,131957100003453),(1873,1878054926186635317),(1874,1153054010523705545),(1875,88521290506392),(1876,10805797016),(1877,118761685827607),(1878,11476992165),(1879,1085496717511073988),(1880,8670956115124821647541),(1882,118761685704855),(1883,118761685926071),(1884,8117553797860666048661),(1885,139102986535093),(1886,927837192025522216),(1887,120409275457683),(1890,963872586918969395),(1891,1441185969578876976),(1892,36573142359167619555549221),(1893,1153054011731583152),(1894,1860040527677186101),(1895,6936818042713390014618),(1896,3615868116210773565476),(1897,421967250557172199599577386624103122780164),(1898,114857250950246710709043292),(1899,7969916788280345002120),(1900,1297054836503805975),(1902,8781708629464334024858),(1903,140754603090155),(1906,13134523184377678299157),(1909,1153061708514123951),(1910,1022646675111050293410137563159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2462923 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142bc887d1d35 0x16ac31a8c56993f 0x2b7c37186451896 0x18142938c9f0dee) (w 0x380262bc579000a 0x30e452c4c9f8af2 0x1fba681c39b04e2 0x24bc4ba8b570aea)) (q (w 0x26244dc8dfb1bde 0x19bc68185758c6a 0x1bdc52286e30ce2 0x17fc1868c9f1ae6) (w 0x142bc85ab18ae 0x327e2bc8e0298af 0x18146cb85271b19 0x160c2df86ac9a07))) (q (q (w 0xc345228c770542 0x2eb451e84851a06 0x35cc37b86e317d2 0x315c02a8c9f000a) (w 0x18dc12745838af2 0xf440a788170c72 0x22745be424f8952 0x252c56f89790b7f)) (q (w 0x93c4cf85ff0a4e 0x27a437b86e30c8a 0x27844d789bd0b56 0x160c4c688a3122a) (w 0x160e2bc80050a62 0x22764d883d11341 0x1afc62bce6510ad 0x106c27e8e371752)))) (q (q (q (w 0x142bc86050a2a 0x9cc0af46bf8982 0x82437188671796 0x219e0d086bd0dce) (w 0x142bc86bf0bfe 0x160e2c18c9f0982 0x140d086bd0411 0x15a428e84de8413)) (q (w 0x20d42c146bf897a 0xa3c4b24583800a 0x267c12789bc9a07 0x228c48a89e1135e) (w 0x15d62d585749a67 0x2efc5e5839b02bd 0x8240d086bd0dce 0x3ad20afc4c1000a))) (q (q (w 0x13040af841b0a2a 0x241c4af415f800a 0x26244dc8dfb1336 0x191431a82098b56) (w 0x257a35ec6451a66 0x26246fd894917fa 0x1c12483c6350b56 0x1af42ff8907173e)) (q (w 0x14c40af86f70dc6 0x327c00285830af2 0x8243228b9682bf 0x142c185790c6a) (w 0x1cd41274209993e 0x26bc4cf89bd0dee 0x824451891513c2 0x327c00285790a62))))) (q (q (q (q (w 0x142ff89068413 0x75461787be920f 0x26344a5897912c6 0x1410485ff120e) (w 0x160c0af8c610af2 0x1304433800482bf 0x160e37b8ba88413 0x82420d851509fa)) (q (w 0x1464f815f0982 0x38b435f415f8af2 0x14104c4bd0ad2 0x62c1d4441b82be) (w 0xf742108d47152e 0x140af841b0ad2 0x1b8c337870482bf 0x274c2bc8e5c8317))) (q (q (w 0x18ac4e6415f82be 0x106e37e8d828753 0x2e0a002c15f000a 0x25944d0894d18b2) (w 0x10862d58bfc82bf 0x35722bcccc909a1 0x26244e7895f185e 0xf442bc48679292)) (q (w 0xc4436549078b56 0x342617c51917fb 0x23d2068c0a102c6 0x53c53488f58c8a) (w 0x592534c5ab07a2 0x34416582cd06f2 0xa546838e8e82cb 0x1e4462c871e993f)))) (q (q (q (w 0x16ac49a80bb0576 0x146b64cc98696 0x33261478cc89a67 0x12a4637cc6f14d1) (w 0x35162d58923124e 0x24d44bd83eb1969 0x32d662c89a1137e 0x351648f82951a89)) (q (w 0x26c43158a431351 0x358600286c49abb 0x205c5108a6912d1 0x12a42d587bd0f3e) (w 0x35cc521837d1886 0x16ac65a8c438e02 0x1c04293852b1a8a 0x2d965b28a3a9a8b))) (q (q (w 0x149c2958d45196a 0x35162d58d5d000a 0x68c03c820d0d39 0x128c2d2859d02da) (w 0x2bf465a820d8e02 0x343a65ac5ab000a 0x2c642ce81231c92 0x21ba687c7010946)) (q (w 0x1e7c40b8d0f14d2 0xc3c1888c610f7a 0x1c0400284a9196a 0x26fa534c5ab1aba) (w 0x34cc6a28a6916ca 0x229652188a494d3 0x2542534ca6913aa 0x1fbc1868a7d156e)))))) (q (q (q (q (q (w 0xfac1d38b571276 0x149c1064b6587a2 0x144908b6512fa 0x25f2106c981130a) (w 0x2544630893b07be 0x14ac18783111a1e 0x37dc4b385ab041a 0x34cc6ae8a69130a)) (q (w 0x205c0268ca8841b 0x181c3478c89001e 0x290c64e83990736 0x25921efc7011ae6) (w 0x357425483df1992 0xc1c29383030612 0x2c921efcd33041a 0xc1c6ae83df1a2e))) (q (q (w 0x34cc10683030696 0x1c0400286c50b56 0xf04293859a87bf 0xa3c00e8d0b132e) (w 0x256c4a2892b0952 0x35741a583df136a 0x365418483070606 0x25f21efcd33041a)) (q (w 0x24ec490801d03f2 0xc241ef8df712a2 0x141068303060e 0x8366998d5d0e02) (w 0x16740b6818d0345 0x18542518d0f0b4a 0x834260851109fe 0x25f20c6cd330e02)))) (q (q (q (w 0x24ec490820d803a 0x166e37b8e0087bf 0x181e293818d1ac2 0x2de230ac6f70d89) (w 0x18d44334a69852a 0x14ac3668311061e 0x181c0c680050aea 0x3a6c2958bfc96cb)) (q (w 0x145b286f70aea 0x1b1a2bac607031a 0x1af43714b658606 0x38040028b650a62) (w 0x6342ba859b031a 0x15d60c68e5d0c0e 0x181e2938615131d 0x1af614a83511a15))) (q (q (w 0x166c2ba85111ac1 0x160c631418d831a 0x15d6260851109fe 0x278464e87051885) (w 0x14ac4cf8933049e 0x1b8c32286c50a4e 0x263400285310dee 0x274c4d789151146)) (q (w 0x16ac637424f831a 0x93c4f445838952 0x27a2127c18d137a 0x6360c6824f0aea) (w 0x153a127c3110d8d 0x28722bac5a31d4e 0x2f1c4d1459b8176 0x2de63a98138943b))))) (q (q (q (q (w 0x2f1e15d8ecd0f21 0x632621c6fb1b05 0x341c5344c6f9b06 0x29a44b54c89852a) (w 0x25c265ac9a3124a 0x243c3de4a05940a 0x63437e8c6e9993 0x31be32489ee831b)) (q (w 0x343e32582510ba5 0x282c32581d90ba5 0x7663948b3d13de 0x1432676c2a319d9) (w 0x12ec0b8450d89d6 0x34ce1478e5682e3 0x2daa355c6ab1c6d 0xe4c4094d45851a))) (q (q (w 0x357625d8dba9027 0xcca6b6c5b31ba1 0x12ec714433380b6 0x363625d8e269b07) (w 0x22ca63ec14518f9 0x38c6ec48b38c72 0x1b5a6cac2df01ca 0x1bfc6cbcdcd0872)) (q (w 0x36ee1548dc49b43 0x35726cec4ab1b39 0xa342cd4d5d8616 0x371637e8cf28b37) (w 0x134a689c5b71a25 0xe0c5b14dd1817a 0x14a42518bec9bb3 0x14a40cf85a097db)))) (q (q (q (w 0x31c41178a088b43 0x28262aa8e0709a6 0x244e48985cd09ed 0x93a705c5fb0d29) (w 0xd1468b4e0f8bf6 0x3c4014d179326 0x21445508e8e9007 0x1bae37a86ea9543)) (q (w 0x382a708c00f1075 0x2cbc49a4e0b8506 0x1bae1cc86ea9c4f 0x2dca423c8471281) (w 0xf2426d4e29902e 0x7c21e4c6f11b9a 0x7c610b821304ca 0x2ff2132c5670571))) (q (q (w 0x2ff629684db8bfe 0x1cc15581450581 0x37364828baa8583 0x2cea2bbc5770dad) (w 0xfc42294e2b870a 0x38b613f894c88a7 0x25d2116ccfd0459 0x21c40374e3196e2)) (q (w 0x1be2788c390f82 0x21e2438cc9d1755 0x1a9c4188553088a 0xa643854e35828a) (w 0x38f64f688069c6f 0xcea724c6f51641 0xcc17c4e579d5a 0xe446de42f98062))))))) (q (q (q (q (q (q (w 0x2bfc2a94e73871e 0x25cc31189749d2b 0x154c62e854c9d37 0x34be1838d2e98bb) (w 0x2ad652c8a991569 0x13f427f8b011d29 0x18ac4ae4ea18982 0x267c1e88df09d4f)) (q (w 0x3b42804eb3935e 0x3ad61468c6c81db 0xd2760cecf067d 0x130415186ad1c6a) (w 0x30be2fd8c2e9d87 0x26344a58e8f12f1 0xa0c0f282149d9f 0x3a1e1cf8e8683cb))) (q (q (w 0x3b6e01a80310a09 0x225c46a89091421 0x3b8e37e85769dc3 0x35ba773c39111ed) (w 0x3ba661e8d6f851a 0x3afc2a984471ce5 0x37b47108827028a 0x1e4c61e4e739dc6)) (q (w 0x35c36988590f42 0xd0c77480af015a 0xdf42aa88311c6a 0x51475f89ed0d5a) (w 0x38844f488270556 0x3b8c7398ded12f6 0x36667038d989063 0x2e4271ac28d165d)))) (q (q (q (w 0x18143624e738f22 0x632774c52b1a3e 0x1d8c75e48319062 0x384457287c10d06) (w 0x2f523b1cdad1006 0x3aa40d1854d02d6 0x164c68d416b8b46 0x346a5eac7010d3a)) (q (w 0x1b145ea82851c0e 0x23dc41887010bf6 0x29562fd8a5497ab 0x5ac703828517e1) (w 0x2f541d08dbd093a 0x1c042fd824f110a 0x19746f6424f9062 0x218c3808e0b0cbb))) (q (q (w 0xcea127c831049e 0x2f5614382410492 0x20c4380852b0d89 0x384400f88ee9c17) (w 0x1a0c75e8dad1006 0x252c00f89329ddf 0x26f44d7899f12c6 0x1a4c32d88c2803f)) (q (w 0x1c047738eef093a 0x218c1278e0b003e 0xc4c363401f9062 0x20c43808e0b003e) (w 0x2fc43b1401f849e 0xa8c1278bd511ee 0x1c0400f8ae316ca 0x31ac19f47639062))))) (q (q (q (q (w 0xa8c34984a110f2 0x381c43c8e7e97e3 0xf6c68d80711d5e 0x1e40a18bf10cf6) (w 0x7c5b287630742 0x7e12788310e02 0x5ae0b5852b0b39 0x25944a683591d69)) (q (w 0x27544d889a112f6 0x3fc26643db9d66 0x23dc1ed82a71a02 0x218c12787011d7e) (w 0x100c5ed44cd9062 0x68c19f8d470a92 0xa1c12480570482 0x3b9c777849d0d32))) (q (q (w 0x90638082a71a02 0xf6a201c9ed00e1 0x218c127801f0482 0x57c4d842419062) (w 0x196c2ba890f0aaa 0x34047738eef0912 0x7c12086890e02 0x1c20afc831049e)) (q (w 0x14ac06a854718fa 0x351c2d2856f1c0e 0xe8403c818f0cf6 0x1334120868902be) (w 0x356418801f0e02 0xe841438e7f00e1 0x2d5443c8eb10d32 0x9065ea869882bf)))) (q (q (q (w 0x2e943fd44cd8546 0x15ac2b7852b0d86 0x13340c78d470b4a 0x1336151870100f2) (w 0x57c26683a10481 0x3a420afc2a30e02 0x381c7568227174a 0x50c201833f0ade)) (q (w 0x12746de88790546 0x21f400f815f0942 0x57e418824f01aa 0x21e40388e7f1c0d) (w 0x19ec0c78b551a8e 0x906344807911ee 0x15bc43c8e5719f5 0xe8475f816b0ad6))) (q (q (w 0x21f40af86890482 0x1c0400f80d50546 0x1ca00fc24f1062 0xf6a06ac01f1d7e) (w 0x20c443180d5071e 0x1ca06ac01f049e 0x37b41148edd028a 0x21e4450807282bf)) (q (w 0x99c34a8ded16aa 0x354380815f04d6 0x19744188863003e 0x6344188863003e) (w 0x1b6c220836c803f 0x380c29386fd0ada 0x3c74f40d5803e 0x5ae0c785a482bf)))))) (q (q (q (q (q (w 0x149c06a870115a1 0x169200fc18d003e 0x31d42008ea9093a 0x2c042a987010a22) (w 0x3562608c631abe 0x4642d2849d0801 0x357c36480d51d42 0x144427f8c630e02)) (q (w 0x7c41880d58982 0x9063808e0e803f 0x2912127c3eb0c19 0xe547314267861e) (w 0x35cc5cf826b872e 0x63477186f70dc6 0x290c70c43db803e 0xe5c1ca83db193a))) (q (q (w 0x63477186f71ae6 0x122c2f3401f803e 0x9c42f1418d8bca 0x7449a42718bce) (w 0x26c44d08965129a 0xcc01a85e687b7 0x2a6451e85e48807 0x1314201427184e2)) (q (w 0x27b42308ba48883 0x1cc40384461828a 0x131c3368e62899b 0x131c009800e898f) (w 0x388400f8ee3099a 0x131c7718de0898f 0x1b1429383fe898f 0x151e113861a899b)))) (q (q (q (w 0x151c6cc84c10999 0x1c042f686571866 0x11042308402899b 0x7c26385ed099a) (w 0x37843358bf28807 0x131e771801f0806 0x266a266c3fd18c5 0x37ec4978949003a)) (q (w 0x24d22a4c95f1356 0x26fc4b2897b11f2 0x183624e86928aeb 0x196e2f687010cc2) (w 0x100e00f8403098e 0x7c20185bd1bc1 0x118441344c79dc6 0x131c2de86a70cb6))) (q (q (w 0x1792201c01f0806 0xd02136c26904da 0x37ec279422d845a 0x31641ed43419372) (w 0x1c4155822c88c3 0x57c5d5407780ee 0x35cc5758ee3072a 0x100c00f890b0dee)) (q (w 0x196e1ca8ce6898f 0x327432ec65f1ae9 0x131c2f686f5037a 0x35ca263c403003e) (w 0x131e20184c7072e 0x1f6a33dc6fd0d89 0x17b432e466d8cda 0x3843d78b728cbb))))) (q (q (q (q (w 0x1b12398c3eb03aa 0x1ebe29087638bfe 0x12f42b48e250d7d 0x1fee74b89848fb7) (w 0xe9e39886a3074d 0x152a418c5251a3d 0x1f6c37184890ad2 0x228652187db897a)) (q (w 0x9aa568c51d1ac1 0x398a5aac6e30cde 0x34ac4508b55180e 0x1f6c56882c10aee) (w 0x1f6e1838d7c8aef 0x34b2450c0c309c9 0x16ac1d34ad19a32 0x2dcc0df8b8696ab))) (q (q (w 0x154a5b2c5ab051a 0x2e7e2238b879bfa 0x2e961c38b3b14e9 0x15da5cfc4bd173d) (w 0x322c3fb45778dee 0x28ea3fbc5a90b66 0x90c19f4bd58cbe 0x90e151871706ca)) (q (w 0x1852277c4ef0dcd 0x82429085770be6 0x15de32f83148a43 0x37845edc6f3186d) (w 0x2a640834bf18aee 0x27dc5e1819307fe 0x12f45f88569152e 0x1fe405380349533)))) (q (q (q (w 0x2a6654c8e51152e 0x85a5f8c2850d2d 0x3aa210bc285038a 0x15a46f985a30a3e) (w 0x112a2d1c6f9152e 0x152c2d184a1093a 0xbc2225c4bd0ad2 0x2a645ed844b0c56)) (q (w 0x31d62b48e3c98d7 0x31d263ec38713e5 0x2fe42774c6b98d6 0x378437c85a3093a) (w 0x15a42a58bdb18d6 0x112c4ef44ef897a 0x13bc4ec89e50c4a 0x2c043fc8bdb0a42))) (q (q (w 0x2a6425e85690a96 0x13be18082f68897 0x20f2290c1cb15e1 0x53c4c045738ae6) (w 0x2e7c2b98dcc8b47 0x15ce2258d9b0582 0x15ca212ce4b0849 0x12f44fb82c11066)) (q (w 0x15a4212844b0ad2 0x168c4be4425897a 0x267c57989bc8ae7 0x2a5c0a084248b47) (w 0x3172212c44b1462 0x397c17e444b890e 0xf761ee84248ff3 0x5840d1811b1981)))))))) (q (q (q (q (q (q (q (w 0x1264243859f0862 0xf745fc805500f2 0x15a428d8a970a96 0x25e202ac425097a) (w 0x26f44998963066e 0x58657a89d28237 0x4a219bcccb1295 0x12f42b489f700e6)) (q (w 0x330202ac05517b6 0x2a5c28d80550142 0xfc1084055884a 0x112c2a9412983ce) (w 0x15437c8e9883cf 0x16b47664055884a 0x1a8c63e8d9487bb 0x345c4ab4425896a))) (q (q (w 0x26a431589ae8897 0x109e21386b0907b 0x2ec2412c70b1049 0x2a3475e4a978c96) (w 0xd1c3944a8d91de 0xeb411883229533 0x114c60e4231868e 0x21244208a2913fe)) (q (w 0x2fdc17e43238d76 0x332217ac2a105ea 0xb642ea4af3852a 0x16cc2134b9f9ac6) (w 0x1b8416f442793b6 0x27fc3188633064e 0x210c420807f0f1e 0x25ac1a586b9052a)))) (q (q (q (w 0x23ec4d7897f1352 0xd2c62746e1910e 0x2f6e553878f11f7 0x1c1a47dc29511f5) (w 0xf445884bf7851a 0x30761cb8e2297f3 0x23bc25483dd100d 0xf766d6800f1a5a)) (q (w 0xb40148da31191 0x282c0718052989f 0x3bc2774c6b8e66 0xe6c71144ef8542) (w 0x31f60ee8bb098eb 0x176416e83f10e45 0x322e18582c88bb3 0x87418f8c1303bd))) (q (q (w 0x2c3b687d7087a 0x326c14e829b16b2 0x2e38f829d0536 0xc7e4bf8e6f0dc1) (w 0x10f61cd800f05f1 0x27aa370c4a70f79 0x38c672476d8d1a 0x1cac59e870b18d6)) (q (w 0x263414a876c98d7 0x109e21389d28edb 0x16f41cb8bf31549 0x1ba64dcbc30cd2) (w 0xb4c1c98c0711ee 0x1d6409c823091ef 0xb7c071870d18d6 0xe6c5524139852a))))) (q (q (q (q (w 0x8c65e186690b7a 0x210a552c28f0655 0xce635c82950672 0x31f2665c29511c5) (w 0x2cb471d4c7d8c96 0x2b7413284d0965b 0x3c76d426594fa 0x64c0f3891a99cf)) (q (w 0x354a67dc4c1032a 0x1d7427b40f181e2 0x28741198cb49a2f 0x8ce4d1897f12d6) (w 0x287651085ad1a0d 0x8c265ac5f50e35 0x1be46f04d1b97de 0x3b4a6a9c6f31a8f))) (q (q (w 0x16d42db8c6b00ce 0x27926afc4a90e0e 0x35d64ec8d619c2a 0x1e3c4c488fb12e9) (w 0x2a444c48e71154e 0x38bc37348fb8982 0x377a6a9cd531b33 0xb726cdc6f30df2)) (q (w 0xeca584c7bd1612 0x321e13f81d1190e 0x1db6254876d12f1 0x1c8c3c087d50441) (w 0xfcc254881d0f7a 0x8862d985d307e2 0x167c65086271411 0xc1429481191296)))) (q (q (q (w 0x121417a80ff12c6 0x3afc33b8be905fa 0xe4c5b882a714de 0x14c418e822112f2) (w 0xbc447088a3122a 0x26bc19083f10952 0x18a44218a7d137a 0x212451485d30396)) (q (w 0x191c2d980550d62 0x3fe4f089db13a6 0x3fc4c683230015 0x207451480c10ba6) (w 0x210442683f307e2 0x12a419088431092 0x26bc29889bd0d62 0x2384451891500aa))) (q (q (w 0x276c4e986470b66 0x27b419a400b93c2 0x1b9c2b68d53183a 0x396207fca9515d6) (w 0x15b40c98dff1482 0x290454f42218dce 0x3c36a82ad0a9e 0x15b46a98aeb01fe)) (q (w 0xcc436a40ff8442 0x15b46ac84890a9e 0x27fc3e842ad8dce 0x210414683f307e2) (w 0x9435888ef0642 0x1bc1e487b304c6 0xab457286771b5a 0x15b46a989ed121e)))))) (q (q (q (q (q (w 0x1b9c1be8d590c8a 0x27e2178c0ff0442 0x28d41e48e1107ba 0x15407f82f11a96) (w 0x30e207fc2211aa6 0x3fc48d8e8b0912 0x15b43738221147a 0x1db207fcd531ab2)) (q (w 0x1b9c5d58705072e 0x26f44d78aeb0dc6 0xc8600582f180aa 0x3fc1908d2b10e1) (w 0x2a190cd531b36 0xc842138b1f10e2 0x366c07f805505e2 0xe4c57f400b9aa6))) (q (q (w 0x107c48d85530a26 0x339c51e84891c82 0x130437386e319f6 0x2e6a98d9b0016) (w 0x3fe00586f9117d 0xd046b181850b1d 0xc861f88b9e85e3 0x1cac6af87230d42)) (q (w 0xc8e55388cb0952 0x682198c00f100d 0x197c74e41a1882e 0x34ac57586e3001e) (w 0xfc416c8d62866b 0xb6625487230bb2 0xd0631886330e55 0xc8439143c99196)))) (q (q (q (w 0x21245538a290792 0x9435c87071086 0x16cc25487b304c6 0x36b4708806f001e) (w 0xb62190c05515ca 0x39416b87130c9e 0xfc41788d63100a 0x32a42d983c90e46)) (q (w 0x26e46fd89cf12ea 0x2a9c48688d91136 0x210451489ff1126 0x26ac35c88431092) (w 0x14c4190846b193a 0x189419a8b4f1a56 0x354c005805501fe 0x225c31f832285af))) (q (q (w 0x28a4421890911aa 0x210444989ff1092 0x273402a89a90d72 0x210c31d832285e3) (w 0x224c4ff88491452 0x26da190c6b91082 0x32744eb863d05e2 0x2bac5a789730016)) (q (w 0x3fc6a98d2b0662 0x144c74a42d785ae 0x28f472084891236 0x130437386e319ce) (w 0x354c6958b4f05ae 0x197c45f42d781fe 0xbc600580ff0dc6 0x32a2191caf31309))))) (q (q (q (q (w 0xf2419185b305b2 0x30455d8cad1cce 0x2a9c51489ff1126 0x2124420884d14fa) (w 0x233c25486b91086 0xc7c371864506fa 0x1b9c02a86cf0a62 0x32a42538bda85b3)) (q (w 0x25b414a837f1522 0xb6616c8981136a 0xd0451484530e15 0x212403f829d0536) (w 0x943fb86b50e0e 0x19141be87b304c6 0x38440078dad15ca 0x2c7c37186e71a5a))) (q (q (w 0x1546a982f105b2 0xb6600582d701fe 0xbc64908e3512a1 0x15846af865f1399) (w 0x224c55982350dc6 0x2104553878f13fe 0x1ae44eb807f1086 0x235444b815106fe)) (q (w 0xa5402a89a91212 0xcc44c38b1f12e6 0x3fc6a982d9136e 0x339a0a8c00b05ae) (w 0x54426086e719f6 0x37820a8c0ff1aa6 0x2c36782d7993a 0x2792005c0ff02a2)))) (q (q (q (w 0x1bcc6b040ff8c4a 0x54600589d90df2 0x2764371865f1c29 0x387c0a8822113ca) (w 0x35d216cc00b1aa6 0x354c70f81510442 0x160c4ce42218016 0x29a4498819f1632)) (q (w 0x2744654879f000a 0x26ec25489d905b2 0x25dc14a8055135a 0x544695898b163e) (w 0x8840058d531c3e 0x88467d86e68443 0x2c6a98e1f02a2 0x2bac1568d4a8443))) (q (q (w 0x8840a8867d01fe 0x277a07fc00b13b2 0x88400580ff193a 0x18f4190400b82a2) (w 0x4401a891b1b5a 0x1f043d98263004a 0x384461c800f15ca 0xb0464d89051756)) (q (w 0x11bc60a40ff80aa 0x17dc4a58c87141a 0x17941f083ff09e6 0x35540e580e5020e) (w 0x30453487bf16d6 0x29f441789ff1126 0x210c4248841109a 0x263425482950d6a))))))) (q (q (q (q (q (q (w 0x26f44d7891511c2 0x18d42de866912f2 0x15407f8bc306fa 0x54600586f90de6) (w 0x16542a68e051a39 0x27fc5b580d7160a 0x263414a86b11082 0x2f0c2de86f312f2)) (q (w 0x3fc0a886350982 0x54600586f90de6 0x26244f0833912e9 0x19a42de837d02a2) (w 0x1be437980ff1786 0x116c03541518016 0x2834229813908b2 0x38c59d8c95142a))) (q (q (w 0xb7c0ee81db01ca 0x224c0608d550f7e 0x29f43c78a2913fe 0x210c4248841109a) (w 0x12a4358837f052a 0x245445188e1131a 0x25e44e989bd135e 0x1002110c6350273)) (q (w 0xab6582891b0a1e 0x2634359829516dd 0x48609086ec85b3 0xab406b863505b1) (w 0x1bcc07f85310442 0x20e218fc0550df2 0x2acc2aa854d014e 0x25e44b38a91154e)))) (q (q (q (w 0x88426082ad063e 0x1bcc07f80550a62 0x15846af42218df2 0x27fc4498ab3046a) (w 0x210403f8aa70f1e 0x26e418fc6b51086 0x25d4738829511f6 0x243446c889b139e)) (q (w 0x8844c489e11356 0x1be400580ff02a2 0x23da0a8c0550de6 0xe6411842218582) (w 0x19c443d42319786 0x311406b87f88643 0x297c2e98a150396 0xe6c0ba84a90a62))) (q (q (w 0x20da191c5e10c8a 0x1bcc2e981cb1b76 0x28a42d585e10c8a 0x274c5d586b11092) (w 0xcd637983210462 0xce661c84f11519 0x2c0a886350669 0xab407d8ce6866b)) (q (w 0xab619082310982 0x3042e982510645 0x21343508a291126 0x1ad468a88491082) (w 0xd2c37686451c46 0x243446c89cf18ea 0x26e44c489e11356 0x8c419082ad066a))))) (q (q (q (q (w 0x1be400581510442 0x2e1a0a8c0550de6 0x346a110c4471c26 0x61464a423180f6) (w 0xf2c1f081d91b46 0x1ac1178beb07a6 0x2442aa8e070b2e 0x2fcc3538c510a96)) (q (w 0x111c337846b00f2 0x245402a89af0442 0x16ac37988e11146 0x26f44d7837d1aaa) (w 0x2124514884314fa 0x213406088411126 0xe7411889d30d62 0x1ec1108079180e))) (q (q (w 0x3a2a0ecc0550de6 0x8c40ec81a10b2a 0x1e4603839d088e 0x54431a807b0442) (w 0x1a9c4fb41a18016 0x2a9c5598555091a 0x26244f086b11086 0x1bcc0a882210342)) (q (w 0x3fa0a8c00b0df2 0x19f46c282c111ee 0x154c2878b008343 0x34740eccb051236) (w 0x13043738d9901ae 0x62c4bc813905b2 0x18d457680550a62 0x76209ccd850342)))) (q (q (q (w 0x366467381950326 0x4e20d0c4c10dce 0x3fa09cc00b02a2 0x361416088f71dbe) (w 0x2fb450a8e5281ff 0x24cc07281dd14be 0x29a45b587bf0b56 0x101451489ff1126)) (q (w 0xa5435a88491082 0x26f44bc8a010952 0x23840c589d3131a 0x14c44f089af122a) (w 0x3fc00281390342 0x54457680551b0a 0xa5418f40058016 0x273c4c489751ce2))) (q (q (w 0x243446c889b1372 0x68402a8edf1356 0x388a07fcaed01fe 0x2efc58f86e30cb2) (w 0x62c07f80048317 0x2f2c00581510272 0x379a002c00b02a2 0x1437989e50df2)) (q (w 0x19646c28dda81ff 0x1407f800b0dc6 0x106c5ea8de0800b 0x1402a801f1216) (w 0x5ec0bc82de800b 0xd642ac85ba8017 0x34ec5d48c6280ab 0x4e603e84d481ff)))))) (q (q (q (q (q (w 0x27fc6a280d71609 0x263c1a28b2f0f22 0xa3449a89b10806 0x35ba0a8c96512f6) (w 0x19ec4f483590ab2 0xc4449a80bb1396 0x25944d8830712f6 0x5444df417b861a)) (q (w 0x24d44c783450b36 0x25944bd89b10622 0x5ec2018e81061a 0xe9400f4151860e) (w 0x1604006417b82a2 0x365a0d0c6d70317 0x12ac4e541d98dfa 0x8c625f88268443))) (q (q (w 0xab604b8159140d 0xaf2160c4850b49 0x26ca058c2930162 0x135216cc4ab0952) (w 0x135218fc9b118b2 0x17d436343238d16 0xd0637e804a866b 0x27c21e4c28d1059)) (q (w 0x34ba1eec3e507d2 0x25ec15f8cff0a4e 0x1e544d88e350176 0x27a4431898e882f) (w 0x389a20fc359068a 0x1e543f289351152 0x6fc67a8a46884f 0x20342138241129a)))) (q (q (q (w 0x101c44e89b10f2a 0x155436f441f883e 0x12ac1a187e509a2 0x27a44c784031396) (w 0x101c44e8359068a 0x2b2c4d886b713ce 0x25ec60f894c891b 0x14ac37e8d011a3e)) (q (w 0x22743ca848d084e 0x278c69b89b1080e 0x18dc3e6441f883e 0x107e20f8ac4884f) (w 0x123629284bf1141 0x1394067809f147d 0x16141ec40cf8976 0x364a279cd3f09c6))) (q (q (w 0x12ec27980790802 0x13ce0678a3f0a16 0x20c42fa830d060e 0x142c3d78c2b0d92) (w 0x154e72d805c8a9f 0x153a279c50b09e5 0x1e469f454f8dfa 0x29ea2c7ca3f0802)) (q (w 0x1c045a945d98bf6 0x189e60288da8c4b 0x1a4a319c2d91769 0xf444cf463b8cc2) (w 0x193e3ce84d50c8f 0x19de4e4862b1385 0x18ce31982d91345 0x2f542f68c331bd9))))) (q (q (q (q (w 0x36ac31d468b9b42 0x1b14293868b07fe 0x18ee2f687010c4a 0x1a2e62c80050c65) (w 0xeca35cc6fb0fd9 0x35dc61c46d584ee 0x195c67c86188e0b 0xd2454c476d9866)) (q (w 0x1e5628e8cc08f03 0x33543e6c475087d 0x1e00380951b3a 0x1ef23e8c09705dd) (w 0x1f4405f82b31502 0x116459e87110e8a 0x1ddc268823f02b2 0xace5538a7d0956))) (q (q (w 0x68a3e8cd7909c5 0x16742d287d582da 0xaec0578de48fcb 0x2b741a2828f0fef) (w 0x201635182ba8ff3 0x1efc4c6829512f1 0x201e2878ace8f7f 0x1ef2406c0371909)) (q (w 0x179a40ec4b30b72 0x15f42714827962e 0x22862fc8d0890e3 0x3a1a256c4bb0959) (w 0xbe600782f9054e 0x1b5a454c309148a 0x36b42dd88cf8aaa 0x28b41a288370bbe)))) (q (q (q (w 0x5a402689030fb2 0x1a0c00780050dea 0x13c452c88ef1152 0x149c45048e19872) (w 0x3bba47bc8031143 0xd401784eb1142 0x22a461c84f114b2 0x20ec47082f9060e)) (q (w 0x144441348a1801e 0x3c01a84f10bda 0x23bc1638802904f 0x3af461c84f114b2) (w 0x3c41d89030956 0x36b4413801f1546 0x22a434180bb1142 0x30e42788a5911de))) (q (q (w 0x20ec47082f9060e 0x12b2163c701001e 0x12c45cd42f98a16 0x5a402689030fb2) (w 0x16ac6de800f000a 0x22145708ebd15ca 0xbe46d687010a3a 0x2964477800f058e)) (q (w 0x1c7a0b4cc3909e2 0x23d461d42c78956 0x2b9434181d51762 0x5a43e0863b15c6) (w 0x3c75e883b07a2 0x1f9c58787e11492 0x6fc1ac8810895b 0x288c3cd84ad11de))))))))) (q (q (q (q (q (q (q (q (w 0x156426887e70fd6 0x20ec2558ebd07a2 0x2b8457244ad801e 0xd143418c6d0a56) (w 0xa54007883b003a 0x23ba408c1690f82 0x1f6440888279b42 0x3af4256883710c6)) (q (w 0x12b6007883b0956 0x23bc63085a90dd1 0x100c31d8a850fb2 0x12b43e98005003e) (w 0x20ec0b480351d7a 0x146de44ad801e 0x1a0c3f08ca68dd3 0x1b1c14683110e3e))) (q (q (w 0x179c59085a911de 0x1f04007803509e2 0x36b23e9c4ab02d2 0x1f0414685830c4a) (w 0xf443e98ae502d2 0x1ba4481800f1076 0x2c844774583895a 0x12b638084ad0b06)) (q (w 0x1f641d186b911dd 0x177c6d683eb1406 0xf440b487c1106e 0x16ac2fd8ebd1076) (w 0x3c25685ed15ca 0x290c19843a39b7a 0xe8e6de83a30c56 0x12b63de804d11dd)))) (q (q (q (w 0x2dcc3418817025a 0x1f0401781f3074e 0x1448184b102d2 0xe8c17c8dad07d6) (w 0xe9e32e8ae5001e 0x160e5ab828d11f9 0x20c4724868311de 0x1f042d583a70fe6)) (q (w 0xfac25881690dea 0x3c1d182f91b5a 0x14481865d15ca 0xd401788f71b7a) (w 0x30e42814169801e 0xbe6288800f006a 0xe8e08386230661 0x5a4008803509e2))) (q (q (w 0xe145d243a7801e 0xb8c0d486a10532 0x1dec3d281fd05c2 0xa5c715465d83aa) (w 0x1ae617082e30532 0xecc3428197196d 0x1b9c371837d0c8a 0x1e8c3d0882f0f72)) (q (w 0x13dc27a858d0d72 0x1ecc131865d0eba 0x1448184b10dee 0x4417c8dad04fe) (w 0x2b940ea800f02d2 0x6fc0fe465d874e 0x1ba60ea87a31562 0x23bc3748a870b0d))))) (q (q (q (q (w 0x1974070868315f2 0x36b413f86f703aa 0x441d38ae505f2 0x23ba32ec00f02d2) (w 0x1bc52c87d90842 0xe9c572865d1072 0x12c40078c3909e2 0xbe46d680051206)) (q (w 0x294c5c68792874f 0x1fc43fa8a290c26 0x3842d583eb09ee 0x17d43e0880315ca) (w 0x1b2436283070bfe 0x36b400289030962 0x20c4069465d85f2 0xabc32e86830622))) (q (q (w 0x34e007802f1872 0x34c477830d0d91 0x1bdc00783a70fe6 0x28a433f8a5281a7) (w 0xf445ab87c90fe2 0x32d457285ab07d6 0x38400781690022 0x36b461c8ab50f82)) (q (w 0xe8c57243a785f2 0x1f041d38ebd16aa 0x30e427888ef156a 0x1bdc0b48011006a) (w 0x36b400289030962 0x3c28e883b05f2 0x149c401852b0d06 0x2e3c685416981a6)))) (q (q (q (w 0x200c17c8dad07a2 0x15441b800f1076 0x20ec3418169009a 0x34c28e852b0a4e) (w 0x3c00286f71206 0x34e6de82f91b5a 0x13c408385ad0661 0x140a0b4c00f006a)) (q (w 0x3c01a8c390a1e 0xe8e2ac8aaa85f3 0x157415c823d1679 0x2cc402683590abe) (w 0x31e21d3c7b304c6 0x98c369855f0aba 0x1ac44218aa70f66 0x387c6de80051206))) (q (q (w 0x150a32ec00f01a6 0x2cf4097855d08a2 0xd0c1ad835d1582 0x1ccc1d388ef0cba) (w 0x13c40838ae514ba 0xd43d98263004a 0x1448184b1001e 0x210c3d58add154e)) (q (w 0x36f435888411126 0x2f22228c0d31c3e 0x8b40a4805706ce 0x15e00788ef19da) (w 0x32a437c8aad15c9 0xcc402b804d02be 0x1bc1c2838708a2 0x240c258837d001e)))))) (q (q (q (q (q (w 0x1ac44218dbd000a 0x2b9202bc0d31c3e 0x1343de81690b56 0x210c02b8ad10672) (w 0x34c70f800f0d62 0x1448184b103e6 0xba46eb40579b7a 0x34641a282fb060a)) (q (w 0x20dc1be8c3909e2 0x1340698e1f00ae 0x244a0afcdbd001e 0x29744f78b5901c6) (w 0x27fc44985b50b6e 0x1ad442188410f7a 0x12c43d98263004a 0x34c70f80051206))) (q (q (w 0x36f4037800f009a 0x2b940b489ea85d3 0x240c25882e902d3 0x1340698e1f000a) (w 0xe141c38dbd001e 0x3c0af87d900de 0x59c457415f9b7a 0x23bc0078abd0292)) (q (w 0x52419c8ad08293 0x3c02b883702be 0xdf46de800503e6 0x5266a78dbc80af) (w 0x15c6d68c391539 0x335423a8d9c80af 0xe141c3812f0e66 0x1bc22c8ac1167a)))) (q (q (q (w 0x13441a1835b11de 0x1ddc4658ba31c76 0x15c41d84ab0ab2 0x210c53e8aa70f56) (w 0xdf40a48bab0d62 0x3c3d98263004a 0x1448180d31c3e 0x18443de40579b7a)) (q (w 0xee423a8723087e 0x1cac3a98b2b195e 0x1bc11f8459167a 0x232c71d8ab30da6) (w 0x2a9c3d5879d09a2 0x94358884314fa 0x387c00787b304c6 0x1448184ab01a6))) (q (q (w 0xeec50541499b7a 0x161c62487bd035e 0x941b18b3d009a 0x21044ff87b304c6) (w 0x1ad44218a7d09a2 0xb720afcb3302b2 0x1c2c4f7872303ae 0x2540c087570eaa)) (q (w 0xf1c2278543195e 0x12ac53e84d10f56 0x1bcc21c86da82cf 0x6be1a18dbd045e) (w 0x200c2c582f91b59 0x940af83cd02ce 0x15c00787b304c6 0x134442089ff0292))))) (q (q (q (q (w 0x56435a884314fa 0x12ac0698e1f1666 0x6bc6de80051206 0xc740078149106e) (w 0x1c441e6880282b3 0x36b4657875905f2 0x1ecc131858b08ea 0x1448184ab001e)) (q (w 0xee4391415f9b7a 0x1d4c3998caf17a6 0x57c0b38b3d0e56 0x3c3d98263004a) (w 0x29f426887ab00ae 0x36f400289030956 0x2e444138e2282bf 0x5f40af823b04fa))) (q (q (w 0x5641d783ad02a6 0x52441b8057063a 0x240c2558b33001e 0x210c56e8dbd000a) (w 0x2134060884113fe 0x5660698e1f0d6a 0xb4c0ac839d1a99 0x3c0a488371b7a)) (q (w 0x3046c481248293 0x1a0c057884d060a 0xd146688b330d6a 0x1bc3ec8339009a) (w 0xbc61c81491072 0x387c02b81f3001e 0x1448184ab01a6 0x12ac471402f9b7a)))) (q (q (q (w 0x387c0028903024b 0x12ac0b48dbd01a6 0x387c6de80051206 0x5fc088414981a6) (w 0x4dc05f803d0332 0x282c3ab87450e42 0xee41e887230e1a 0x13442a0853d029a)) (q (w 0x212c53e87ab15a6 0xa5c59986b51086 0xc740a4804d0532 0x7cc0078263004a) (w 0x36f400289030956 0xbe0698e1f005e 0xbc3ec82950291 0x994421402f801e))) (q (q (w 0x1341a28b330d6a 0x20e403787d90672 0x3c3d98025005e 0x12ac0698e1f03e6) (w 0xbe6de80051206 0x156441b86f3119d 0x3c0028903005e 0x15f441d402f9b7a)) (q (w 0x36f2017c00f005e 0x1ef2017c02f0152 0x1c5439581b9103e 0xd6403f855d0572) (w 0x9402682371746 0x210c56e87b304c6 0x174a088c84d0182 0xeb4140825104aa))))))) (q (q (q (q (q (q (w 0x77423e86508293 0xee42ea85d10a7a 0x1ef414c8a0b076e 0x1eac0e1881f14e6) (w 0x5662d588210ed2 0x1bc0ac82971c8d 0x5241a586d10fb2 0x1e1c0838ae50b56)) (q (w 0x1cac59e87290662 0x18fc11c862b0c6a 0x1ecc131802509e2 0x28a442181f3006a) (w 0x30442089ff1092 0x1fc0078111109a 0x1ac46de80051206 0x34c70f802f1756))) (q (q (w 0x27f4381402f80ae 0x282c655825280af 0xb6c07080e31676 0x175c65088931562) (w 0xb8416e81830b6a 0x212451485d30d42 0x44642089ff03aa 0x297408f8d130e4d)) (q (w 0xe241c582951126 0x21044ff81d511b6 0x47c54e8dac823f 0x1ecc13180251872) (w 0x14481802f1d7a 0x1f640698e1f0d62 0x2cb470f411f801e 0x9620a4c00f01a6)))) (q (q (q (w 0x1ef43bf85b51812 0xe9c1a681b31952 0x944778783009a 0x1448187b304c6) (w 0x3af43c78add154e 0x3c3ec834b005e 0x1a0c0cc873282b3 0x9ec1808277167a)) (q (w 0xdf421e83ad075e 0xd2c0ac82f50542 0x29740a4855d0abe 0x20e454e8dad0962) (w 0x30e427887d9023e 0x3c3d98263004a 0x14481802f1d7a 0x30442088931086))) (q (q (w 0x34c70f86b1109a 0x192c67b8b3c823f 0x2974088863d1826 0x2a7437c8dad0022) (w 0x30e4555855d0abe 0x3c3d98263004a 0x210444980051206 0x1bc358884d0182)) (q (w 0x3af40698e1f023e 0x1be47114011805e 0x212455881fd04fe 0x7540698e1f0d62) (w 0x2e22088c02f1d7a 0xd640d888ef19da 0x34c00883430222 0x47c03782d3005e))))) (q (q (q (q (w 0x2a40c586d88023 0x16ac25681118de6 0x171c2684149801e 0x1bc08f41598ab2) (w 0xa1c7658832823f 0x445c4836510f2 0xa545be87d90c8a 0x56441d811f05a6)) (q (w 0xbc75e8a7d0362 0x1ef402688ef0516 0x1448181491756 0x4600780d30b56) (w 0x11ec1db88250ca1 0xa6414b805115e2 0x5662d581d516fa 0x47c41d85591da9))) (q (q (w 0x217c31a815900de 0x2ac451480110c56 0xbc75e8263004a 0x2eac3de8aa71016) (w 0x16ac00289030292 0x34c70f8a63001e 0x12ac54e883a8023 0x210c00884b11b5a)) (q (w 0x34c70f800f0d6e 0x4661c80051206 0xdc20640259b7a 0x2b9408388d280df) (w 0x36f40078035004a 0x2e3c15c411f89e2 0x136378804d037e 0x363c2aa87191075)))) (q (q (q (w 0x1bc402688ef0dae 0x29f456e811f106e 0x29b440186b71086 0xbc75e80d31c3e) (w 0xd40128ae509e2 0x36f40028903001e 0x36f408383311c3a 0xd40128ae509e2)) (q (w 0x1bf43f6400f801e 0xbe1e88922804b 0xd627f85150801 0x2a430e85810891) (w 0x9142b68659146a 0x13636b84390db2 0x3a08fc8511285 0x16ac16341498736))) (q (q (w 0xabc18986c882b3 0x1bf429387630206 0x26540ac899682bf 0x59e467885482b3) (w 0xc4c2fa801f02b1 0x25a45348b250d92 0x27fc08184c902ce 0x5a6288867a82b3)) (q (w 0x19ea0b3c6fd02cd 0x25a40ac8a69164a 0x2ec157816712fa 0x1e64544879113fe) (w 0xd0c0258b49165e 0x5660af86fd0db2 0x29e20afc67908c9 0x21c426f80af0782)))))) (q (q (q (q (q (w 0x3a0b3c1bf0afa 0x12c4475417f9796 0x6be28f88708317 0x29420d9c7d50b39) (w 0x167454e857f01f6 0x8ee1808c1a83af 0x94e4c0829512d9 0x273c4ba8e551291)) (q (w 0x264c00e89a284c7 0x24aa132c9271282 0x9de4c2897114d2 0x16ac496890b1255) (w 0x16f466d42878b5a 0x198c330800e858f 0x2dfc53b83b085b7 0xba605d81bf051a))) (q (q (w 0xbd60f485f1058d 0x33e217cc15d1165 0x16f467c84410276 0x195c34a413b9866) (w 0x1ed431342fb8be2 0x117409d433191ae 0x195c2de86190d26 0xce617d82850be2)) (q (w 0xa0c19c860d001d 0xbee2f8865705f6 0x17c419cc5bd0ed9 0xa0c0078bef00b2) (w 0xd3409d8618869b 0x17c432b85bd00b2 0x1e744d8413b850a 0x14a46828d62869b)))) (q (q (q (w 0x26fc1ff84b10866 0x2bc1a6438987c2 0x3dc27f80ad0a0e 0x210c53e83891b72) (w 0x178c01980790d6a 0x117c019813f0556 0x81c1988619131e 0x25ec4f485f10396)) (q (w 0x272c02e827505ea 0x195c2de813b1baa 0x16f42f885e5050a 0x2f8c00740338cae) (w 0x16f409d805d0066 0x1a4414182850cae 0x15646e440338dfe 0xce4220822a815b))) (q (q (w 0x1a5c2cb849d001e 0x16f43ee86570b7a 0x279c17d80330be2 0x3dc250869681ef) (w 0x195c4f382fb0066 0x1cc00740338be2 0x1314038c07100ea 0x178c10285ea80e7)) (q (w 0x3342bf84e280eb 0x3de37c8c9c819b 0x1e7209dc5b51841 0x3a3c4c7420595ee) (w 0x81e4ea897b129a 0x2dfa115cdef15e1 0x31403842ab851a 0xe5c1ca800e818b))))) (q (q (q (q (w 0xcc657586e705f7 0xcfc19d81930741 0x94644897c8673 0x343c0ef40259246) (w 0xac40d68db5051a 0x349c3b785c91b6a 0x155c2ad86390e56 0x96a1a6c1ad0b56)) (q (w 0x161436b425b8bfe 0x4021c4c36d0df6 0x119c2724101871e 0x1a9c43c82c309c6) (w 0xede1ac8a12874f 0x350a1ddc4c300e1 0x58c068850b10fa 0x1a9c243862082c7))) (q (q (w 0x2f2c36084ff0a06 0x64c57f800f0cde 0xf1e19d833f0672 0xe845e586c109fd) (w 0xd456d43a180f2 0x28419e83a1001e 0xb3c1dd80711cca 0xa8c18183c71d5a)) (q (w 0xcfc0c98162806b 0xb241658ead0676 0x34201ac2a3006a 0xcec1c78aff147e) (w 0x58e1518ec10452 0x3b0c02d84490449 0xcf603d8501038e 0x16c11284c70891)))) (q (q (q (w 0x360419e81c70a16 0x9cc57f8163059e 0x8a4760833b071e 0x1ab203dc2a300f6) (w 0xd40b1c5bd0776 0x2fd201ac2a300f6 0x341c46d407b8cd6 0xa8c19f41c7852a)) (q (w 0xafc0ae8d26844b 0x2ec01d85c70162 0x22ac35182f8867b 0x2ec31c833d1622) (w 0x1ad44218add14fa 0xcf637e8d0085f3 0xafc14983571a4d 0x7be0f782bd0076))) (q (q (w 0x37b21d0c7011109 0x1a5a1e3c2f51b42 0x3c14181e50832 0x7a42f885e91aee) (w 0x2fc45fd821287ff 0x3ac1ff8dab0086 0x36dc01885e901f2 0x17c45d78d9f032a)) (q (w 0x1bfc34a40eb83d2 0xe7a0cac5f10416 0x654108828310c6 0x10c0f485f105b6) (w 0xbd44ee862b13d2 0xf1c62a80eb060a 0xe443fc898e832b 0x259435b8843032a)))))))) (q (q (q (q (q (q (w 0xf1c075830713ce 0x27d20cac6a718aa 0x12ac4df89b10a12 0xaec3c88ecd0962) (w 0x317414783451396 0xe440c980af131e 0xa0c044420b9bca 0x35dc10582db001e)) (q (w 0x7a42f886a7032a 0x259417a89dd0b5a 0x1b843fc4089878e 0x8c44d84195851e) (w 0x129c38f87911c4e 0x1fda105c345051e 0xd14147871f0f22 0x11fc22b8c088463))) (q (q (w 0x305c25b85390a76 0x79e0f389ca87ff 0x87c10d821d07fe 0x1e443d48327064a) (w 0x277448c88e5114e 0x82c11887f707c2 0x263c1478345032a 0x9c43228ba70326)) (q (w 0x2242f385e5031a 0x16b40f485f106fa 0xc144b282f513ba 0x22662a83c701d6) (w 0x79a0c6cd170eb5 0x358c25381958962 0xb6c07d8191137e 0x279c2f385e507c2)))) (q (q (q (w 0x64662a82fd01ae 0x1054272868b1ac5 0x33a45fd8211083a 0x35c1168cfd0506) (w 0x26fc053809f0d4e 0x17a41f089e701f2 0x64401880f51b6e 0xbd41e380eb060e)) (q (w 0x17c462a808905fa 0x6540c6409f83d2 0xf8404f898f051e 0x29c4df8db70bd2) (w 0x1a9c01880f901ea 0x22417e80d70322 0xf1c4b280eb060e 0x7a44ee85ad18aa))) (q (q (w 0x140a018c5f105ea 0x1b246ac82ed147a 0x1bdc37385110736 0x36641988aeb02be) (w 0x860108d4d0a22 0x22606483010595 0x185204fc2a500e1 0xbc49240a78a22)) (q (w 0x1ef40d685d4805f 0x18ac4a340c98b6e 0x1640b68c7a81d7 0x164c34e405988ca) (w 0x1b142c0805d0492 0x1bec36b86d902e6 0x253c5c9893881eb 0x287c15d893682bf))))) (q (q (q (q (w 0x5b663087fb02be 0x263a0b9c2211361 0xbc44bf41919a06 0x2cbc4d4419592ce) (w 0x79e63385ad125a 0x28d46c38eeb0291 0x8465aa89848417 0x25444bf820d1275)) (q (w 0x8761328956841b 0x8864ac84ab12a9 0x8b637d83890db1 0x25ac48f801d12d1) (w 0x7a118c94f1272 0x10844aa4249986e 0x9964bf893f134e 0x25f449e8421132d))) (q (q (w 0x10844da427192a6 0xa0e4c089571282 0x263c4a6842113a9 0x310c31982db92ca) (w 0xbb607a85fb0bda 0x243c192865906a5 0x1e445bd87a90b52 0x25143fd8e93068a)) (q (w 0x112a178cc6112b6 0x318417885ab1aa2 0x18cc13282710c66 0x25f46a8898484cb) (w 0x318417682651302 0x3d42f685f90bf6 0x9964318c430c66 0x28a42d58c610e75)))) (q (q (q (w 0x256408f898285db 0x205c56e82ed0962 0x24dc258824e823f 0xfac2d58b731286) (w 0x310c132822d023e 0x108208fc0f50bf6 0x24e44b3896f0962 0x310c2fd811f129e)) (q (w 0x47e132822d01ea 0x1b5c30f85551b7d 0xc942d4890f0432 0x1e443d4878d0e3e) (w 0x1fec74984b1068a 0x47c4ad89851382 0x17b462185fb0df6 0x9941168c6101ea))) (q (q (w 0x250455089b4823f 0x47c4c0895712da 0x8b407a85ed0bf6 0x12c40db411f84ca) (w 0x264c4ca899710de 0x9941168c61023e 0x3d42fc85ed0bf6 0x102442f411f9886)) (q (w 0x7545b981bf190a 0x2ac43cf880b0b56 0x25340dbc7a31452 0x93e2ef80f50bf6) (w 0x26841278b8f02bd 0x17ec2fc811f0bbe 0x1e7c56e86fb01ea 0x8b4523896a82bf)))))) (q (q (q (w 0x57c49c8c61037e 0x47c2ef89a1049e 0x16ac07a85fb0bf2 0x177c4b2879f1016) (w 0x22741bb415f823e 0x177c2fc8207045a 0x3d42fd85ed023e 0x47c2ef89d502be)) (q (w 0x272a08fc0f50bda 0x27020afc9bf0962 0x250c494896f0e62 0x1a8c34f84b1132a) (w 0x6dc6c78956840f 0x25044da89811d1e 0x13ca0dbc99312da 0x310c10381b71b1e))) (q (q (w 0x17e42f685fb045a 0x323a103c6fb01ea 0x45427184e50b0a 0x1bec3648a3f108a) (w 0x2d9208ac52501ea 0x25644b789c109da 0x4b4258811f1286 0x81c2928115036e)) (w 0x17ec02285ed0df6 0x129c62180f50bf2 0x115845a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18791727109),(2,2089179),(3,57495804322383866304505198210952896531),(5,1396146124410331167),(6,139101912670389),(7,13825851550),(8,1148531166355374183),(9,129208119943343),(14,3136315827835799674905),(15,136904634491092),(16,77380661434361470082932951),(17,140754200436937),(18,42041886181919998962259732082186584119),(23,954873082366435352),(24,1144046812006899881),(25,9372063014658963726505),(26,616565171888968467605315977368),(28,145138219417609),(29,169328347734036),(30,145140367032329),(32,11275534473),(33,13423018121),(34,13423149193),(36,15089778950057228369924),(37,17181941947),(38,1153061709319905515),(39,188186834760201105790816354310),(40,108209781791925588034134052),(41,1540278906820091926),(42,37782289562238477230555161),(43,4464575984433589985302),(44,9445813948410941210781),(46,13691617436),(52,14942214005766452543494),(53,544986138285875268),(54,1121528814340014256),(55,446469076174420962374633225212215601266694),(56,146),(57,1794259),(58,8781690634857772032165),(59,1053946778959995034),(61,8671010170416655884454),(62,210470662604424519479910858758),(63,207266330951709),(64,1477307135977652241),(68,6936800029964349186201),(69,11437373169107428753433),(70,16107577515),(71,1387177408398270484),(77,10404224894390134603803),(78,124824616366432827151122451),(79,1482931),(83,140204444549335),(84,17114833116),(86,102766738411498663056154692),(88,1387137824704372755),(91,11363757328497979400217),(95,10182836931263069331474),(96,3547457),(98,14295474325),(100,15386196902770717016099),(102,972894631594729629),(103,75263602232841539679584408),(104,116558635663509),(105,136903023509662),(106,1121528813803233495),(115,10256777031044749778962),(116,10671562903),(117,128654135762984),(118,7969961829224420679827),(120,968389382095757465),(122,139104932995304),(123,17114734799),(126,77380661267709588615381144),(127,1153061709051257042),(128,8670811988391068295322),(131,1148547113099509926),(136,17114833077),(138,9335174030109695197267),(139,544968543817728020),(141,767598994579597709721581092902),(144,13209017279141536088102),(146,544992185868263474),(148,574474001110883039772300050585),(150,616558824954601489610138919048),(156,56493914028713421065495267738692747270),(157,1878057675569782834),(160,14698143899),(163,13209021818475291271241),(164,1148531167496429742),(167,1612349146651091017),(168,76775977069031534984896681),(170,175926021586973),(172,9335173997665511186457),(175,139652608213075),(176,13209003790334295916614),(177,129208120172722),(178,623985859731288791164556370072),(179,626462949731920397024813793321),(180,139104932921559),(181,1153040265822855327),(182,51513832388332054626825689175821877268),(184,118211795869897),(185,139652608196691),(187,435579043755315770397467999636953747382290),(189,76775977069033184520994985),(191,1153061708111397022),(196,130869688371029469389119510),(197,33249260510084283572494386),(198,3615953696699328118806),(200,139650460450867),(202,762635144131242374202502119482),(206,1297054836638056472),(208,140754468446389),(209,88521290514584),(215,1139527817807208596),(217,9445705857618817564824),(221,1144045709810909342),(222,1148554810351902895),(225,10773132750418941878306),(227,3615931167705336832038),(228,12080996517),(235,77379222417167141540651160),(236,16980582581),(239,10846928735012546469922),(240,10847144907794660253730),(241,3088713),(242,72846340749794557503545480),(243,762641794182471923899885387826),(245,69823399128553068216696982),(246,100067236446375),(247,6247192628587318910587235498770436),(248,70126183868684796863742088),(251,544968543952085028),(252,140754200363209),(253,102266259726501),(255,16980517077),(258,1715940183612497940),(260,136903896244424),(261,1153061709319905463),(262,524947029810981503733324005401),(263,195717969240100),(264,569508636331949270198009536537),(267,72846340749793457857699976),(270,529902417262090702789009915986),(272,981901279079587892),(274,846779546430947482),(277,886437612163912209989687238694),(278,1139547611097374907),(280,524947029663407551148345409590),(281,529902416745590867123740753990),(282,11585118262331840020525),(283,11807303349947760787501),(284,21475344429),(285,7932955736241769693337),(288,136905372278937),(289,7527113854721228750996),(292,1153060609539752155),(294,8892389092256921264297),(296,175925887361063),(297,963872587053187123),(300,6369414459848786694579663816376346),(301,139104932667561),(305,72544035498899156155367534),(307,140204444131481),(309,9408974516653190013115),(310,1044962122311000235),(312,69520614163239159378624584),(315,93700237360177263883894871),(317,1441220604396412969),(320,11216124826914795126824),(321,69521130672073223246102610),(323,1148554804378492952),(324,131954214576300),(335,1338782651207984607975840436764676),(341,11363577185613537116185),(342,12629004750034642023317240070635831300),(345,69288544809297669760874730286313684996),(352,1153052910743576736),(355,1085496718383702182),(362,1121514519010893970),(363,1153061709252739279),(364,119861129420883),(365,9371981919625409790034),(371,169328347856941),(372,3136275285543548690457),(375,1878051627853299762),(377,7010587006258583486614),(378,1085496718316200105),(380,2454451364601392108476928763150340),(381,140201558532283),(394,17114734830),(399,12544930002089819013140),(400,140203504623791),(401,841854844054084389118438572069),(406,544987237797478470),(408,140754603008187),(409,855786745685713044),(410,1153058409308160169),(411,138554572603432),(412,76773726363573865208463530),(414,139104932520089),(416,16980582587),(422,2194800034577685302439424401989650783882141682244998184964),(423,1387159816480661533),(426,6937297221330591185111864796446741),(432,1711436583582212125),(433,2515206976177037316018260806860804),(438,139101912670395),(440,2292105426830165765949484571869188),(442,8377598313280522735265044985069572),(444,138552223965370),(445,99135717566478937183559705),(454,14905252970223303507998),(464,136905372393641),(465,563016479982395452),(466,1121523315305283753),(467,68614510215940685220487349),(468,128658296512614),(472,13134464626585258762260),(475,11363757346091306352665),(477,1761491),(478,544986138151632964),(479,126034132625999394608021571),(484,4464553468634677567541),(487,1477242805352472646),(490,11953868503918762827842),(492,13691846853),(493,76774611865835098239860818),(494,17115291237433247915540746219387142148),(495,495232236963554792860790767669),(506,12027664488512367419458),(512,126457663258823),(513,1144051209248342203),(514,126458200178887),(518,54500619650197871383622213826284421126),(521,208915598516284),(523,1042422289055269142750961246233),(525,16980582619),(527,1896155095327383605),(529,1135006073419169829),(530,51509674140281321121478704853852225540),(531,1747458779705901060),(534,12617982821817884336153),(535,569516497928940579173858312344),(540,16980353196),(553,1612349146651091011),(560,76774685706865584528228504),(562,9445813948410941210784),(568,1477241706377764937),(576,139103053717676),(582,1121513418358202515),(586,1513254010252525640),(587,1513271052884099148),(589,9408807852129016660127),(594,1080978823360118984),(614,1121523315238387919),(621,1121515067961319577),(622,138555110015096),(624,544967994062028820),(631,855784546662342809),(636,12617996332615760011289),(637,77077544364569200979935353),(646,990910129817165977),(656,196823789396038),(663,9445881516149314109622),(674,31606021166182012653198222890172974050588663791620),(675,1071985919098577069),(676,594275904210652220758072426608),(679,1139547609352544425),(681,61662153604879651886669980),(690,230284051237417362433687814148),(691,25692219556204164505796614),(697,108206756962795046262595642),(698,93701122929993593388204094),(699,17114734823),(700,3615976216347537866802),(705,29621892683360896285057049),(707,1396149973036736550),(708,1477227412391010374),(711,5050889508714959228580376672927893),(717,26297272802366881110859801),(720,1153042464376086681),(721,108208158978402740492623910),(733,27808503967444253712728089),(735,4058747620857750151209),(748,1121528812863398057),(750,10920981438528873594905),(751,1148557009912471767),(752,140203705950367),(771,1121523864054480954),(777,3547447),(778,140204444549336),(786,136905372795095),(793,119861130461267),(797,136905372786869),(801,307042983576775559181114671108),(803,1135017065582338117),(807,102767992727026588422127636),(813,140203236221103),(822,8671014676765800259753),(827,138554170359898),(829,139104932921560),(835,140203907686590),(837,14363033683),(838,138554169589859),(839,579420623739227657459282935914),(845,77380661380308926557708457),(850,237501088940082),(853,118761685688499),(860,51509674140277693495343519041086160900),(862,309511307094174456653900324889),(863,136903896244420),(874,1441185968773472288),(885,1148554810351870127),(898,72846303932862655343345815),(899,544989436820758578),(900,1531274456680013844),(901,14647012050793696116740),(902,14794586003383372529668),(903,14942159955973048942596),(904,14794631044877875544068),(905,15089787958356128956422),(906,169331434946613),(907,918837140468826260),(909,1153058409375244457),(910,544989436686442532),(911,227055728476210),(914,3252489),(915,14610172612439680614406),(916,14499483139698522718212),(917,14610163604140780027908),(918,14794640053176776130566),(919,14942204997467551956996),(920,255045269985431156882185461785),(921,14351918195407746891782),(922,17181958255),(923,544986138151632969),(924,129660910084843282132140099),(926,118210788769875),(927,231453774987314),(929,3252501),(931,3186967),(934,140754199945369),(935,1612420071593664610),(936,2793753),(937,3186971),(941,235302065684530),(949,3186983),(951,3252519),(953,31133455732189664775536648),(955,1711436583985127484),(956,1477228511432826888),(958,3547433),(959,3186987),(960,14499483149046451929092),(965,3285297),(966,3383643),(967,3416379),(969,1396149973036736534),(970,136903896244372),(973,3547445),(974,1531292598890307604),(979,544969643463589910),(980,3383611),(981,3416411),(983,1153058408100339881),(984,8523368657784919146649),(989,1531274456680013892),(990,229254751731762),(991,11438116335072815579174),(993,307037240588836579333829165060),(994,3252549),(995,3252551),(998,12175328522440708546626),(999,100063678734341),(1000,990910679572709462),(1005,1148554808472821929),(1009,3615976216347537866788),(1010,1153040265822584984),(1012,544986138554310729),(1021,11364230279586041364582),(1022,1153054010523689161),(1023,9371783757939310239764),(1026,1387154318989631508),(1027,127008023060630),(1029,3416421),(1030,10920801283548662513689),(1031,544987237797502998),(1033,9408821380522433798327),(1034,1387141674538803236),(1036,127008023158985),(1038,1878059874324602930),(1039,14647124667723489001476),(1040,3187055),(1046,544989437089194034),(1047,3481969),(1050,136904835817685),(1054,138554170310740),(1055,855784546460942375),(1058,118761685950662),(1059,529889116310761553898064273463),(1063,11806425146921314607145),(1064,169328750534697),(1065,209463542431794),(1066,1531274456545697812),(1067,828761849185239188),(1069,1139513522209980564),(1070,819747494782476325),(1071,195719982514212),(1072,1032550203062307902870994173993),(1073,16980517051),(1074,1121517267924459716),(1075,72544035516921255206125680),(1076,229253677727781),(1077,1121523315305259177),(1078,17114800191),(1080,1139529467276443796),(1081,16107151365),(1082,274854729019061305799199555590),(1084,112162871140533),(1085,140203705950383),(1088,1139515171880214698),(1090,1153058409979240617),(1092,13135468926553383272468),(1094,8117540287063797440665),(1096,8892389116449197318345),(1097,3383639),(1098,124258908332213),(1100,29621892683356498238521369),(1102,139652205445189),(1106,9408974521603341467750),(1110,124259109609619),(1111,139102986395829),(1112,8043600154838470156311),(1115,13209012797537443446854),(1117,131957099831408),(1119,16108044413),(1121,17047568509),(1123,196819494387719),(1125,208915598581789),(1127,17181941853),(1133,1396149973305188390),(1135,229255087276082),(1139,1531274456545771597),(1140,12617996332616565383199),(1141,33249260510082084213694514),(1144,544986138151632973),(1148,11437373172956055117849),(1152,968389381894627481),(1155,3800443657084633423922),(1157,140204444573927),(1159,15705358435),(1163,170428262178838),(1269,66527030820914),(1271,14462598659850004201478),(1273,2089281327771555914135819929124868),(1277,66527836299302),(1279,3383607),(1280,76171477256712379035877500),(1281,3800470670434516787241),(1282,846820508001854151458145681490),(1283,1541626551262151142884897198227460),(1285,14351864145614343290884),(1286,1540292101295194191),(1287,544986138285875220),(1288,1582216129875072045039775274549252),(1291,3800452668132514504777),(1292,1878051627853299732),(1293,129208120131762),(1294,32341975777489413881610265),(1296,11437373172956055093273),(1297,3481957),(1298,7859128224800700661913),(1299,140203705983135),(1300,3481959),(1301,2941239),(1302,4612095892726682656793),(1303,968374537346662553),(1304,17114734827),(1305,3088727),(1306,140204713058511),(1307,195726290993188),(1308,1711496513744511068),(1309,140204444623086),(1310,131404995747998),(1311,136903627808918),(1313,140204444623083),(1314,140204444156057),(1315,1603335349118509092),(1316,3383655),(1317,162730741145638),(1318,255045269358160792482652389396),(1319,1387177408666705956),(1321,13208364209366475923529),(1322,136905372663977),(1323,136905372786904),(1324,1121496924677259414),(1325,2531449),(1326,1540287703517159503),(1327,108211478892380371997573199),(1328,1333127614860410916),(1330,13208364211565834723401),(1331,544975691784421384),(1332,1396163717200535577),(1333,103366957998188231062380569),(1335,1148520721666203814),(1336,13208364209366475857993),(1337,66527030706212),(1338,31133455808773400576704534),(1342,3416405),(1343,140754603090151),(1344,1751954682080706564),(1345,1387177408398270500),(1348,3514709),(1349,1932090974889607188),(1351,828762948696719399),(1352,3407993),(1353,1396148323769171990),(1354,140204713058535),(1355,1612350795918204966),(1357,2547833),(1358,14430150806),(1362,11584834533905645518874),(1363,3416445),(1364,3121529),(1365,68727597662268),(1366,1153061708514517182),(1367,169881123831858),(1368,3481897),(1369,208915598639163),(1371,12544177830023884349465),(1372,186931338715141),(1374,1139515171880214682),(1375,71939646596776409353797790),(1377,1121515067961417897),(1379,2629753),(1380,66524614721568),(1382,8117540287063797637321),(1385,3514649),(1386,1607825203843858440),(1387,8781708652557031366857),(1388,118761685434451),(1389,968389381894693023),(1390,3416373),(1391,1153058408301519029),(1392,1153058409979633880),(1395,1040432131384615062),(1396,93090719587568061463805988),(1397,140754603008207),(1398,140754603040999),(1399,8781695141208057634985),(1400,196819494158374),(1402,196819964190790),(1404,1153058408301502617),(1405,66527366266918),(1406,1148554810352271576),(1407,100065961246871),(1408,126457461932231),(1409,23892639749),(1411,118761685926041),(1412,8458532399486750099253676430778418),(1413,15704498181),(1414,972895730905194646),(1415,3481929),(1416,544982289659494420),(1417,102266125508775),(1418,139102651064468),(1421,124258908332215),(1422,2089281327771039405301756061679620),(1424,1153058409979224233),(1425,14832795845),(1427,70126220762173494508462216),(1428,138554170064950),(1431,11363577188362316300313),(1432,208915598639157),(1433,544986138151632916),(1434,1387141674136051732),(1435,12618036868861838114889),(1436,12544200349122673680409),(1437,2089303612203088261587729672962052),(1438,14315015698961427202052),(1439,8523251546600273944726),(1440,8781690634857973596329),(1441,169328750534692),(1442,1121517267924459668),(1443,1441184320042999840),(1444,102266795630643),(1445,1396163716932083743),(1446,1544788553761251383),(1447,140754602647735),(1448,1860040527677153333),(1450,3800421132487614603289),(1451,12617964804669589348377),(1452,14499438098204019703812),(1453,1261037034668236822),(1454,215427259202817858582060670998),(1455,112712626946228),(1456,1153061708514156719),(1457,1414164371814653978),(1459,1612349146650828835),(1460,130857656180938),(1462,972895731106373791),(1464,140203705983159),(1465,13208332681418425950249),(1466,4464526443738177118233),(1467,13134523170631635591189),(1468,14351972229807048187922),(1469,29621818855846707108134953),(1470,13208364209366475661353),(1471,11363577184513824161817),(1472,1616842849465811012),(1473,29622077164319030540410921),(1474,1153058408234393753),(1476,614082641722238621718240624804),(1477,1711499812279394396),(1479,17181941821),(1480,1387141674270367780),(1482,65289853400927223680278664),(1483,17114800366),(1484,4612100382582012002345),(1486,170428262178854),(1488,12617996334815924117529),(1489,68727597662261),(1492,140754602746007),(1494,8855513644349823500479),(1495,8523251547150365376681),(1496,196819964190758),(1497,12282175639),(1499,131955623436372),(1500,124259512541362),(1501,77078319019720707825705013),(1502,767592950577887103354531102742),(1503,1153061708111470767),(1504,17114316911),(1505,140203505017022),(1506,1135009372893577279),(1507,29621708116834919939194900),(1510,1153058407294771353),(1511,131957100544084),(1512,8670987631525918818479),(1515,1540282755714834502),(1516,1765429197884588056),(1518,1071985919434211494),(1519,1396176911071592495),(1520,1711436584051974173),(1522,9335110951675620638893),(1523,963886874597425235),(1524,1080995317913796767),(1531,4464553466435654311989),(1532,544982289659535380),(1533,12081004709),(1534,136902687924377),(1535,1878054926186668085),(1536,1153058407294886041),(1537,1153058409308422345),(1540,15121510078609214046209153087049875460),(1541,1153058408301519001),(1542,1153058408100192409),(1543,1878059873988993079),(1544,66524413337641),(1545,1441214007326769193),(1546,1657386792661942313),(1548,140203907727550),(1551,1387141674270367785),(1553,1878059874593038386),(1554,972895731106373785),(1555,118211795673241),(1556,1032507282617525124442947469353),(1557,1153058409375523029),(1558,14351949740946371952644),(1559,1121528812796190873),(1560,15385025956970049716260),(1561,1085496718383702214),(1562,1531273906789957709),(1565,12101424440460393652249),(1566,131953475952692),(1567,1387155418031472669),(1568,1387155418434150429),(1569,139104932995291),(1570,1540282755446382614),(1571,1080962874132111419),(1573,131953878605882),(1574,1333126515751460900),(1575,117655865040903),(1577,196825936937063),(1579,828761849185239191),(1581,837768498012176421),(1583,31057935743269785079670584613980085083178251894788),(1584,102266796671027),(1585,136903627784390),(1586,1261054626854281224),(1587,128654940856372),(1588,97318457401512),(1589,2096685877392242706142127185866464887001560304371078578180),(1591,970579147049783329211019296774),(1592,1531274456545533971),(1593,1121514518809600153),(1595,113812272791734),(1596,14315236392935354400772),(1598,1612350795918270511),(1599,9445818447612186329257),(1600,1878054926387961875),(1601,98966449619093),(1602,1333094629511577608),(1605,6936791021115223081113),(1606,128656552321223),(1608,968391031027835033),(1609,1121523315238387913),(1611,8117535783464169840788),(1612,1531274456948449348),(1614,140754603090127),(1615,3800470677031586553897),(1616,1612349146650714147),(1617,1333126515751460872),(1618,127008023134409),(1620,1878059875398467634),(1622,188022327492615),(1623,7018411948854286449054533474811925),(1624,120960709206164),(1625,544994384287326263),(1626,1153058409308135593),(1628,1878082963934691396),(1629,1153061706769293465),(1630,121510330695877),(1631,117661368910023),(1633,616564567463073759923684302996),(1634,12101446958458664722457),(1635,1441214007326769199),(1636,1878129702909657138),(1637,544992185264070711),(1638,1342130966160039973),(1639,544968543817842708),(1641,810733705035440277),(1642,12765570287955625025562),(1643,990910679573217349),(1644,1080992565509988404),(1646,88521290481813),(1647,1387141674135920659),(1648,9187518980837935972488),(1649,1540278906216013846),(1650,1396146124410445846),(1653,846777347407716521),(1655,229253677752355),(1656,28682984419982309845688739230674320646646179872772),(1657,17181941973),(1658,1387163115082653732),(1664,140754199961753),(1669,26297272829388478740840473),(1670,105015844110507),(1671,108210667280679874568093743),(1672,7859159753297432559769),(1680,245135098992517561557031370756),(1681,126455917600820),(1682,1153058408234295449),(1683,1724175665335251888982071854546948),(1684,14124447072712326717601454937149063172),(1685,140754602647711),(1686,927843789497942074),(1688,1058470170803519660),(1689,11585118260682169860122),(1690,14832804012),(1691,17047715953),(1692,26297272829387928985026585),(1694,66527634800690),(1696,544989437089210418),(1698,1396148323769294870),(1699,141304358994154),(1700,37782141979269342450565145),(1702,17114833086),(1706,12545227169837714227229),(1707,1531271707766693965),(1708,17114833134),(1709,1135028614817333413),(1710,9335020892327054221465),(1713,544983389171138582),(1714,17114734782),(1715,12685050021),(1716,544989436485001269),(1717,6936804533563641110676),(1718,1612347497383321641),(1720,75264524651094624347521176),(1721,17114800318),(1724,14295916630),(1725,1148557009375371451),(1726,140204444393656),(1727,4612231000715101093913),(1729,14430150839),(1731,140204713058494),(1733,17114833109),(1734,118761685950647),(1735,140754468642997),(1736,1148554810352115913),(1737,136903627808966),(1738,51509674140279809521464314400583319556),(1740,17181958319),(1743,8523224525002509721750),(1744,16980517045),(1745,544983389372465174),(1746,9408915964910835785879),(1747,68727597662267),(1748,959382180894810260),(1751,1040449724778659998),(1752,1040435979809628329),(1753,8818584116956870533279),(1754,1541591888941272553707278082113540),(1760,1153054009718202543),(1761,1751958532250755109),(1762,16980582613),(1763,14429659287),(1764,12544767872495180750916),(1765,544758000333977082968624504882),(1767,13208350698567593484326),(1768,12544200348022960726045),(1769,9298194960917522522197),(1772,1414162722144378906),(1774,131957100281908),(1776,16913400042),(1777,15495544278082228994074),(1780,139102986535099),(1781,128657222672470),(1782,17047716074),(1784,76170812957749643903467588),(1786,107603031832668792911839300),(1787,963886880972759098),(1788,1053968770869780564),(1792,17047617661),(1793,17047716080),(1796,17047617770),(1798,824258248618221716),(1803,6936791021115222990996),(1805,131957100331066),(1811,93096659740909767536058418),(1812,15348154993968733937705),(1814,139649251942449),(1816,9408920472356874223670),(1817,7896044216645155479575),(1818,11363577188362450542617),(1819,119988322814695694584037380),(1820,1135024768069632083),(1823,113262516879511),(1825,1017932277471658171),(1826,1153061708514320574),(1828,1148554810351853737),(1830,9298122893429356421191),(1831,102761830983068566870712357),(1834,544996034964021289),(1838,131956831395942),(1840,841875396936855634204349661252),(1842,1237141),(1844,1878054926186668087),(1845,1116992771199557683),(1846,544982289659494429),(1848,1080963973643755579),(1849,1855516035516899364),(1850,4464494916890578559001),(1851,846820507485345285507434299446),(1852,1153061708514549950),(1853,6937178365188342412731275467743314),(1854,846777347407683748),(1856,139650460467263),(1857,1269911),(1858,13909205359683929710617),(1860,990909030104211609),(1862,102266662002749),(1863,1396172513293557801),(1869,131957100298294),(1873,1878054926186635317),(1874,1153054010523705545),(1875,128654941069364),(1876,10805797016),(1877,118761685827607),(1878,11476992165),(1883,118761685926071),(1884,8117553797860666048661),(1885,139102986535093),(1888,846779546229661850),(1890,963872586918969395),(1891,1441185969578876976),(1892,36573142359167619555549221),(1894,1860040527677186101),(1895,93701049016916508178088039),(1896,3615868116210773565476),(1899,7969916788280345002120),(1900,1297054836503805975),(1904,579387977797812130688010534940),(1906,13134523184377678299157),(1908,9445854494003337691289),(1909,1153061708514123951),(1910,1022646675111050293410137563159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2462923 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25044da816712ad 0x270208fc6a3094e 0x12c44a1895902ce 0x3d42f685fb023e) (w 0x147435184a71886 0xf6208fc6fb1b1e 0x33c11686d916be 0x3d42fc8c0d15be)) (q (w 0x45408f850b0df6 0x18cc2ef8172822b 0xb6a08acc43022a 0x3d42f685fb10c6) (w 0x9c208fcda1022a 0x17e408a85fb1b42 0x6de43180f50bda 0xa0c3c888eb0ff5))) (q (q (w 0x290c322890f0e3e 0x17b42fd8c611476 0x4562ef811501ea 0x3bac3438a350291) (w 0x3d608f80f50df6 0x218c07a8da10229 0x1d6a07ac11f036e 0x1bbc1984115851e)) (q (w 0x19bc338800e823f 0x1b146b886c8836f 0x119402c81a2840f 0x156c50c874a80b3) (w 0x63c23241a398ca 0x6ca02cc059045b 0x25fa0d9c2c1090a 0x814598424f87be)))) (q (q (q (w 0x3d40108604840b 0x25d2010c6fd02d2 0x278a0b4c0f5067a 0xe5c00742658dee) (w 0xa0e188833484e3 0xa942ca81650a99 0x14201841b098a 0x7c43585f50e36)) (q (w 0x38220b2c071061a 0x149c52b42a5800a 0x25ea176c2a5003e 0x27a444e89bf0d7a) (w 0x26c44b2898f126a 0x2c9c1238bfa85e3 0x10c178830719c2 0x14201841b05da))) (q (q (w 0x5960b2801f0bea 0x59415285f50c49 0x14ac1d24165803e 0x5960b28311003e) (w 0xa963ca85691d71 0xbb60b2851d0d95 0xbb4188830d0549 0x5960b2883502ca)) (q (w 0x30bc067850b0bb1 0x6c467042a58a16 0xbc61dd8c7285db 0x3b603885db01d9) (w 0x146444685991729 0x994362430f861e 0xb521a9c51904cb 0x2dec1e089ab091a))))) (q (q (q (q (w 0x311c0df85ad1da2 0x2624630895f13ae 0x47c57c8aed0d5a 0x266c17889750dde) (w 0xeec0768c9313c6 0xd4c2fa89490a32 0x278c57688ba81db 0x278c37b80ed13c2)) (q (w 0xd641468b9881db 0x1b3c4858de0823f 0xbc6133895e85ab 0xb544f082d302d1) (w 0x6fc38f8e7282d3 0x16b41788353851a 0x5a44ba890b13ae 0x271425886d90686))) (q (q (w 0xa0c4a489b9000a 0x3b437b82d513c2 0x14b457c40ed93c6 0xd0443341698dfa) (w 0x5a437e8bcd1802 0x219a0b4c9e101da 0xa0e07689e304ce 0x278c14183091489)) (q (w 0xb5613389e28507 0xa0c4f183931ae5 0x1e7c56e8c1e8507 0xb544af83590b0e) (w 0x273c141897503aa 0x21b40b4894901da 0x32120b4cbfd13c6 0x16ac614428383aa)))) (q (q (q (w 0x32c70642d5851a 0x12ec1878b8485e3 0x38a2096c045025a 0x1812184c5b31952) (w 0x2912076c16901da 0x278c07681698622 0x2c32076c52b04ca 0x19ac55f42658a1e)) (q (w 0x12a4196430f801e 0xc3e336830e865b 0x1c21bbcdd3134d 0xe540bf4389915a) (w 0xe9637b8d73072e 0x26f44da88471301 0x5fa1e3c9b912da 0x248a0bfcbbf0736))) (q (q (w 0x39dc27a8b3701c2 0x34ac06943df940a 0x16340728c4481a7 0x155c1e683bc87ff) (w 0x2f044f444038956 0x1bcc0d98d58882b 0xfdc28b85028833 0x2460488070883b)) (q (w 0x1c2154c2a900e1 0x12fc03840a18142 0x29605280708843 0x1c2051c0a300e1) (w 0x51403840ab8156 0x30e0618070828b 0x1c207cc0f900e1 0x31c038413f827e)))))) (q (q (q (q (q (w 0x31e3348b6880e3 0x40211dc2a10475 0x144094101854e 0x2261508088887b) (w 0x5ea03bc13f00ed 0x27c62b413f800a 0xab600b82ac82f7 0x68a1efc4eb07bd)) (q (w 0x12cc21241a38172 0x11062898c24884b 0x112e25284831089 0x782227c5db0801) (w 0x318402a44518ee2 0x84449d445d92a2 0x248422e8e490c76 0x1474295897d12fe))) (q (q (w 0x144c18afd0046 0x260407a898d05a6 0x5fc3734211814e 0x30c2232c6f308bb) (w 0x1e7223ac69f0d46 0x34b2159ca7d0566 0x2cca23fc39b0cca 0x19c21f44838172)) (q (w 0x150429e8007026e 0xaa417e40078956 0x116c478448583d2 0x129607a8e1a891b) (w 0x82e1058c611a79 0x2dd45a48cbb1241 0x1b5c2d685550f7a 0x260c4bf84ab0de6)))) (q (q (q (w 0x25443598843000a 0x12944c589870222 0x1a6a256c6f319e6 0x368410544b78bfa) (w 0x260c258898b0de6 0x12b44c08e1b000a 0x27aa105c4a5130e 0x11d467744a598c2)) (q (w 0x312c4c644ad8372 0x1a842e682e0897f 0x5a60b4898e8987 0x26343158a43130d) (w 0x1bdc77444c581ea 0x652276c4c5098f 0x1e6c1a1846503b2 0x188c3f586d9130e))) (q (q (w 0x25fc1e884ab09a2 0x1bbc27688cf0dde 0x13144c48c4b131a 0x131600f898312fa) (w 0x24ec1a981a112a1 0x1b644b385ff0686 0x149c10584650d8a 0x26140d0c6ef0b56)) (q (w 0x25fc00f89830956 0x8c62544ed898a 0x13b44c684c50dee 0x13b63808c0a898b) (w 0x281a262c4c5131d 0x2b7432080b719be 0x297406f840c816f 0x12c43e587ef09ee))))) (q (q (q (q (w 0x83c05b44f187d6 0x335a05bc80b0c7e 0xd4c7688555094e 0x68208fce8d023e) (w 0x3d40b384c7094e 0x316c4b3811f131a 0x99c606895118c2 0x14744c2893b0b56)) (q (w 0x47e262898f0dee 0x59e2628dc5097d 0x1bdc54e8ba91b25 0x25f45aa89668343) (w 0x259a133cd910dd6 0x2d5437386e308fe 0x59c6c8826712fa 0x13144c281a11302))) (q (q (w 0x24844c786f71276 0xc34630411f823e 0x1b941be8a211afa 0x28a430985730c8a) (w 0xfac27b87f10fea 0x260c4c08e330962 0x5a44908985000a 0x47c3d7897d12ce)) (q (w 0x12fa0b3c4c5131e 0x47c26281670a9e 0x8420b3c98f0dee 0x259c0b386f50bf6) (w 0x47c3ed811f131e 0x35ca08fc4c5131e 0x144c7416782fe 0x26340b4c5591306)))) (q (q (q (w 0x84629381a18cf6 0x31840708b8f16b9 0x1b1c106830712ce 0x13240b4898d0dfa) (w 0x8444be84a912a2 0x5a60d0852b1242 0x2604053c0a7131d 0x844c7416982d2)) (q (w 0x261c485898e8043 0x8364c481a18c46 0x5a608f81690bda 0x43e26a8751021d) (w 0x13a108c0db0166 0x17743bc8c3b0926 0x99e01b8ab1161e 0x155c4c6841b1305))) (q (q (w 0x338c02743538ac2 0x106e4c088f3117a 0x202c31c8d210b91 0x1fc420d85dd0eea) (w 0x22f4087815b04ce 0x18ec4c4887f11e6 0x1d3449080370422 0x13246fb83d1023e)) (q (w 0x43e0b483531302 0x80442b8cb90ee9 0xc0c1508a590396 0x43c06b80e112ce) (w 0x37dc3a68921006e 0x24ec13f89810992 0x47c0b4863b1312 0x1bdc4c7410f87a2))))))) (q (q (q (q (q (q (w 0x1ab2087c97d021e 0x1cc100c5bd013e 0x26342ac898302ca 0x5a40878cb50dfa) (w 0x21ac010410f823e 0x2ee2010c11f0a22 0x133427e844f013e 0x26342ac89830982)) (q (w 0x43c28880a70042 0x181a010c11f02d2 0x8608f80210be6 0x29e28e8a570419) (w 0x8608f802112fe 0x47a087c4630895 0x147452b40a7814e 0xedc176819482cb))) (q (q (w 0x1fac3cd824f1d1a 0x25444c08df71672 0x2484021863b0a22 0x29c4bf8021023e) (w 0x149c29580f5131a 0x8452b811e8043 0x26240d0811e8043 0x31c469440a78042)) (q (w 0x2ba208fc70909a2 0xa344f541698b8a 0x1ac45548360832b 0x104405d80388343) (w 0x2cf422d845709b2 0x7040dc8c2d0e42 0xf4434f8a73037e 0x5fe0bf86e48383)))) (q (q (q (w 0x31fa106c46707b1 0xff427e4211850a 0x18ac496424f8a0e 0xbb63808c0c84cf) (w 0x26a21a9c62b1331 0x15645c143b78c56 0x106e00f86770c66 0x3b82225c62b136d)) (q (w 0x13f2227c62b0c82 0x156415944638776 0x11fe2ac87e88567 0x37b2249cb230b39) (w 0x12a636788bf0cbe 0x22fa25fc0f90a09 0x1b3c6f684a9062a 0xa345578e348953))) (q (q (w 0xea625483a8898b 0x1ff2266c55f17c1 0x1c0445f44f39a6a 0x206c3be880c8a13) (w 0xea41f5890f0baa 0x37d228ac4a901d6 0x99c60683b707a2 0x205c40585090a2a)) (q (w 0xea41f5890f0baa 0xeda284c4a9055e 0x3ac48786cf0836 0x13ac45f82ed0952) (w 0x123c322806c85db 0x80c2078a5304ea 0x2dc3ba87cb102e 0x22fc31581bf1212))))) (q (q (q (q (w 0xfac254890f1616 0x99c01b83590752 0x142401581cf05da 0x22fa036c3a901d6) (w 0xea2036c06d0742 0x1dca0e7c559142e 0x162c2c6844f03a6 0x19dc0d881a3039e)) (q (w 0xedc00f8633085e 0x99c075851d006e 0x1c043a6888515be 0x243c31f88bf0d9e) (w 0xea41f584eb0952 0x1b60368ea70606 0x37b47248ea31d4d 0x9041338b570fde))) (q (q (w 0xfac254890f117e 0x1b3c0368b290752 0x1d3475341cf8962 0x205c13387bd051a) (w 0x73c0758b7316aa 0x243c45f84b10e02 0x2ca41d483eb0952 0x37b2036c6cf00da)) (q (w 0x1b3c0368677000a 0x12a406a88be80db 0x2b7a06ac06d0896 0x8120e7c8bf0e02) (w 0x33c1db80bb0ab2 0x19dc036844b04ce 0x73c75386cf01aa 0x112a0e7c8bf09da)))) (q (q (q (w 0xbb603682058a22 0xf6425084670b39 0x73c45f87010743 0x3aa0e7c2ed080e) (w 0x22fc76881bf0482 0x1b3c0e78b29121e 0xa0a176c3590952 0x2bc5588a4d0812)) (q (w 0xa94272879701d6 0x171c1db8a830976 0x22fc17683c107a2 0x1b3c0e78b29121e) (w 0x12a4036844b0a32 0x1c0457c42a58752 0x22fc28c82a51d4e 0xdea152c06d0896))) (q (q (w 0xa643f38a0b161e 0x2cf4176c4d1052e 0xf4448388d51212 0x15e2207c62b0c82) (w 0x68c20742ed85da 0x18fc1db84ab0ab2 0xea406a86771616 0xdc36781cf1652)) (q (w 0x103e152826701d6 0x1bd40de8c9d01a5 0x280c1f0884481a7 0x22fc6f680d30042) (w 0x1b422583a9121e 0x12a436781cf1652 0x318a069c40f01d6 0x12a42aa8b450b1e)))))) (q (q (q (q (q (w 0x176406941bd8976 0x1b42258511117e 0x21640de8b3081a7 0x243c262873f076e) (w 0xa341ac82670952 0x6f63678b291d4e 0x142c10386f51bd9 0x34c0de84ab076e)) (q (w 0x35433b81cf054a 0x22fc367806d0896 0xc04688406d880e 0x3565d484fc81a7) (w 0x6f62ea825f0ba1 0xfa422781dd1651 0x17442e981750736 0xdf4322800f00fe))) (q (q (w 0x35943718d99193a 0x18fc35d88491452 0x1b426e83a9121e 0x22fc37c86cf0952) (w 0x157c55541cf9186 0x37b4002835d0cee 0x34ac51c42078d9e 0x156435b8843154e)) (q (w 0x1994279800f076e 0x1be434d82110d26 0x37b400286770946 0x73c1a985fd0d9e) (w 0x3c40074211917e 0x9d434c40f182e2 0x2df40ea864503fa 0xb3c06981b11652)))) (q (q (q (w 0x2aac51c83430546 0x2a9c07583a9121e 0x21245148ab11086 0x128c25482110d66) (w 0x22fc37c81cf06a6 0x5c606586cf1bda 0x5c413ac5550b39 0x1be40e783530946)) (q (w 0x5c63678ded117e 0x5c475382751661 0xd4c45f84a30df2 0x210c5538ded039e) (w 0x113a0b8c6cf0d66 0x18fc02f806100c6 0xedc291817080bf 0xd4c58582670566))) (q (q (w 0x37b40028677039e 0x212451488c71086 0x243c1d486cf0d66 0x186103805f0952) (w 0x13d2031c1d701f9 0x3f6258858d01be 0x1440d88b4f1711 0x112c52e80fd089e)) (q (w 0xd0c75382a300c6 0x18fc5558b311472 0x19dc35783a9121e 0x2a9c0758207000a) (w 0x21245148ab11086 0x84435988411126 0x1be425181030952 0x146c3678ded117e))))) (q (q (q (q (w 0x9d40e7835300c2 0x22fc25186f90a36 0x1b3c6f681cf06a6 0x14423b865080c3) (w 0xab40d48ca10c56 0x1d4c4108caf0772 0x2ccc3de823f167a 0x12ac3bb8ab3077a)) (q (w 0x17c03083b70ab2 0x1eac5588a29118e 0x1acc4218849154e 0x19dc103821101d6) (w 0x19f43678ded000a 0x243c585863f117e 0xd4a02fc3a90952 0x22fc37a81cf0046))) (q (q (w 0x37b4367805f09ba 0x9c4373405f8d9e 0x149c2ff861480c3 0x28b438d894e80c7) (w 0x247c4b7896b1272 0x2ec4d240eb92f2 0xf845de41719252 0x73e352818d0c26)) (q (w 0x26644968a6b12e5 0x84673d89b8840f 0x1b8c33283411bc1 0xe5c1ca800f0dee) (w 0x2d32133c3a51ae6 0x273c4ba82110b56 0x14743458e688423 0x1fbc13380a70a22)))) (q (q (q (w 0x53c33f840a84eb 0xab61e883eb054b 0x28a413a896b12d2 0x147429387f1161e) (w 0x233c4bc42758b56 0xf4453e86351b92 0x1f2c40b82a486a7 0x25a41e883eb06a6)) (q (w 0x2cc32742a592d6 0x2a241f8802513e6 0x1d6c0c682e512a6 0x248c2c680e111f2) (w 0x51c4418991132a 0x1f2c40b808114be 0x16ac6b9837d0f3e 0x9d4152829507be))) (q (q (w 0x14ac293868b0422 0x1437b85110a3a 0xa543de8267014e 0x84437b85ab054a) (w 0x14743458267014e 0x14288852b0a4e 0x155436b8376804b 0x51e4d38a7d1b92)) (q (w 0xf440a3879f04ed 0x140128997134e 0x1474293852b0dee 0x2292012c51104ce) (w 0x2d5c01c414781ea 0xe61f582950612 0x1c9401c862b12f1 0x297c0c28727081a)))))))) (q (q (q (q (q (q (q (w 0xfac27b81bd0102 0xe665683df0b56 0xe44918a6912d1 0x1fbc40b8a43040e) (w 0x19f4345879f0f96 0x39a44b4403981ea 0xa545218cc88103 0x940a380390d16)) (q (w 0x14ac2938267014e 0x2b20c2c5110a3a 0x25ac4b7897907a2 0xe453e8081030a) (w 0x9407a81470b56 0x1a2c293852b000a 0x144413380a70a3a 0x1bdc0b382d6804b))) (q (q (w 0x941cc839b001e 0xa3c0c540399ae6 0x26444d28df912aa 0xd142dd4081934e) (w 0x2b64918953051e 0x23ac4e68623139d 0x2b46ee890f051e 0x76436b80810aaa)) (q (w 0xe407a86e30c8a 0x1bdc002802502ce 0x147434585270a56 0x9613380a70a22) (w 0x14dc10d821f0a89 0xc9426984d50a66 0x1ea43c68a8916c6 0xd1459787910f32)))) (q (q (q (w 0x23fc4ab8ec50176 0x76401cc8c91116 0x14ac4938167136e 0x264c00289b31346) (w 0x99c05380250a4e 0x14743458d7306fa 0x26f2040c6f70a22 0x1bdc0b3808100da)) (q (w 0x144401285271326 0x26d42ac890680db 0x7644de408184a6 0x149c4c9868b0102) (w 0x14744d180051366 0x1444012826700da 0xf44545811480db 0x255c040c0bb0b56))) (q (q (w 0x268c49389b500da 0x149c29580251326 0x29c288851d0d16 0x16b40e7402584ce) (w 0x24bc4ba89d701c2 0xd140f3406d9372 0x73c3cf8c6715ba 0xdf434580e11442)) (q (w 0x24b2056ce9b18c2 0x94485852b0c46 0x1b0c05680a6822b 0x1b0c03681151bd6) (w 0x144428e868b0a56 0x3184012890b1ae6 0x2874347406d84ce 0x152408a8231043a))))) (q (q (q (q (w 0x14ac37b806d066a 0x144428e868b0a4e 0x944858d7306fa 0x73a036c26718c2) (w 0x2b64ab8c6701c2 0xdf45dd859b1379 0xd142cd8204828f 0x8cc1ce80ad028e)) (q (w 0x144428e868b0a56 0x318448580a706fa 0x178c1f080f504ce 0x17b432f85e504de) (w 0x2b66b9802500da 0x25a44a7801d01d5 0x1bdc00280ad12d6 0x147434585270a56))) (q (q (w 0x3d413380a70a22 0x2b6012806d0bda 0x2b448f8287038d 0x197c2f685e50396) (w 0x1474345852b00da 0x29c6b9837d0a22 0x24ca036c02504ce 0x15e4497855901ea)) (q (w 0x24a4492802f022a 0x1a2c293852b000a 0x26da017c5110a3a 0x264c4d989a30072) (w 0xe663080a71132 0x25a44a783d11a71 0xbc01c896d12d6 0x149c002806d0b52)))) (q (q (q (w 0xdf4288851d0d16 0x9448580a71ae6 0x3a017c26718c2 0xe61cc839b15d6) (w 0x946b986f7005e 0xbc31d8de0805f 0xbc0ec80251216 0xbe61e8962804b)) (q (w 0x273c25885ab193d 0x18d44e289751292 0x1405386cf078e 0x1bdc1dd80fe80db) (w 0x1f9408c86c8815b 0x1bdc03c84990582 0x38fa075cb97004a 0x3ac37380ff84e6))) (q (q (w 0x16fa075cb970dee 0x25e44e9894b0b56 0x29c6f0816700da 0x8c5cb80ad0c8a) (w 0x1bdc01280631806 0xf0431a8df080db 0x48c3a680ed0856 0x1264160848b0fca)) (q (w 0x1b41c9826b072e 0x8c3648d73172e 0x9403186f71806 0x106208ac34100db) (w 0x2eb45f48c771a02 0x5b208cc0250dee 0x1ef438f879f0f22 0x29435685a918c2)))))) (q (q (q (q (q (w 0x1a2c09380af0146 0x16842d2857d0852 0xe741898343031e 0x45408c81670db2) (w 0x300c031806d03b2 0x1bdc30a86c90046 0xdf407580ad004a 0x18e5cb8d7304e6)) (q (w 0x131c02c80790365 0x1bdc0128063172e 0x1a240b5800e80b3 0x1b9c13980590cca) (w 0x2e5c01286f70c2a 0x3c03c822c80b3 0x197c33a86731ae6 0x2e5c01286f700b2))) (q (q (w 0x192c637402580c6 0x18e69b80ec80b3 0x18a036c5bd1c85 0x43c4324063804a) (w 0x2c542be811d0b4e 0x272a051c6fd0a22 0x15b42d885af19e2 0x3a041a286d716f6)) (q (w 0x18e431b8341014e 0x246445388e50dfa 0x1eb4012897b051a 0x25944a689b1083e) (w 0x349419e80251342 0x1bf436480a30dfa 0x28e076851100c6 0x28c57c86fd00c5)))) (q (q (q (w 0xeec44a40638a22 0xf6403884e48147 0x29628884bb0af6 0x29605280711961) (w 0x2b625d85111985 0x3ae6588e65147d 0x28fc66983d909c9 0x294075857b0afe)) (q (w 0x29625d80630a22 0x254a075c02512c9 0x144b240ed8a1e 0x2a6c4b0411592b2) (w 0x2a544b2411981d6 0x282c3148b3c823b 0x3640e685b90346 0x2e744f58403006e))) (q (q (w 0x25541108953122e 0x2a74403895118c2 0x257400780ff072e 0x2bb45758d991ab2) (w 0x21dc45a86f31a9a 0x14c448e894f11da 0x24dc08e895f12ca 0x46408a80eb12c2)) (q (w 0x476379833081ff 0x255c534895112ca 0x46448e894f01fe 0x2574318872881ff) (w 0x72c0e8810713de 0x22d4171807f04f6 0x213406088ed10ee 0x1be466c412381c2))))) (q (q (q (q (w 0x48c1be86e71786 0x3f402983e112ca 0x224c07084b11ac6 0x7b403d41239082) (w 0x19a42de8a27001e 0x255c32d862b12ba 0x24dc08c86b30246 0x45407f8963129e)) (q (w 0x1ee48e80eb12c2 0x1ddc06b8a9d12a9 0x1ec4a88e8d122e 0x48c4ab8843154e) (w 0x46407f89630d66 0x24740758961022a 0x1ee4b2894f126e 0x25943508bc116f9))) (q (q (w 0x75417182e106fa 0xf74076850281ff 0x19142eb8b6707c2 0xdf44b283850dda) (w 0x3b64768877116a 0x1e7462f81050da9 0x141208cc27b0ab2 0x11ec08c89550976)) (q (w 0xa5c2ea8b7d07c2 0x3b403f82dd0d42 0x7544768877116a 0x2134060884314fa) (w 0x3fc06e80d901ae 0x2124514884113fe 0x358c07e86b881b3 0x3644ab80e10962)))) (q (q (q (w 0x25840ea88ed10ee 0x454420889313fe 0x256c4a7891d0d66 0x24dc075896100f6) (w 0x3b672a894e81b3 0x256c07686451ab1 0x24dc075896100f6 0x1ee4b280d912c6)) (q (w 0x3661368c690d2d 0x2bba075c1b110bd 0x163439340ed8bee 0x17dc59340ff8b16) (w 0x46606f8188822b 0x202c53e83230b91 0x51e07c85008247 0x25ea0b3c20d09c9))) (q (q (w 0xb2a045c9bf0116 0x1c04011416b80e2 0xe441c7800e8047 0x5cc16d416d8676) (w 0x946e28e02830b 0x19ec70141898046 0x8e01185270be6 0x9241a081890309)) (q (w 0x17e401182af1c06 0x1c4167402383f2 0x62615183a7030b 0x8c4b281d91c05) (w 0x34da011c1f90bf2 0x1c044f1818b8dfa 0x88c55240238046 0xdcc76c822f0296))))))) (q (q (q (q (q (q (w 0x1c3c0b7875f0f0a 0x38c0cb81271416 0x7340e883ab01ae 0x25ec74089bf1a8a) (w 0x24d419e852b00c6 0x1edc10785dd03fa 0x288c55889ff0f52 0x21443cb879115ba)) (q (w 0xd0c4b2827f037e 0xd0436c81d9014e 0x239431a89e90dfa 0x26844a68045114e) (w 0x19f4704860b0046 0x1a84309808a808b 0x7545ab8a750fea 0x26fc4bd80e107d6))) (q (q (w 0x1a7c351873080c7 0x18e4bd89bf00c6 0x1144f1863b08c1 0x22e011852b0a22) (w 0x292427886a10379 0x2ce43f08a7d00aa 0xfac01b891911ca 0x278c07a89e90ab2)) (q (w 0x6c42d587e280ab 0x2594181842f113a 0x18c4e5855900aa 0x24d404589d5003e) (w 0x144429589bf0d16 0x27a401189a1129a 0x26c402289e301ea 0x22745c088b680ab)))) (q (q (q (w 0x26844ea89bf07d6 0x272c2ac81730046 0x26c407a89e9003e 0x278c380805515be) (w 0x18fc63c408b808a 0xdc2d581a305da 0x22c5c28935113a 0x229c4728adf12f6)) (q (w 0x8c4d0894d1232 0x5cc4ea80550e02 0x27a400f89cb0ab2 0x26c402289e301ea) (w 0x34045a8897a8117 0x6fc2d5885f1012 0x8c4a6889d07b6 0x1144f189d50e02))) (q (q (w 0x22c4b2801f02e6 0x278c380805515c2 0x102445b4055808a 0x3b443ba88170506) (w 0x34044bd835905aa 0x147407a89e90e02 0x25340df80231342 0x278c0b289d50b56)) (q (w 0x22e02a84bb008a 0x8c04583a1019d 0x278c02a851d0e02 0x217a045c965008a) (w 0x6f427840cf95aa 0x1e5c56e8a290297 0x205c0a5418d87d6 0x63415c8291016e))))) (q (q (q (q (w 0x33c1e086bf1396 0x229c472803706b2 0x6fc07a89e91232 0x27544df83eb0b56) (w 0x2a0a05bc9e302ca 0x25ec45b881715ba 0xfac05b89351a02 0x25940df808b137e)) (q (w 0x275407a89e90e02 0x1144f1805502ca 0x22e01189a1129a 0xb0c010803500bd) (w 0x364c1f080ad1406 0x18c61586c90b56 0x2b7c4bd812d126a 0x59428e89d50116))) (q (q (w 0x3d438089e900aa 0x8c4d0804513c6 0x36430d4021929a 0x25d453489b88047) (w 0x5bc02e4035925e 0xee465740458496 0x1c4439587590e16 0x18e14d871e80ab)) (q (w 0x11e429e408b8b62 0x13a2056c3f508e6 0x1c416640b78aaa 0x2cc2067c1c50542) (w 0x2b1c1da40b7816e 0x366042808306a2 0x4b648880251231 0x182c02f40d981b2)))) (q (q (q (w 0x17ec0a886cc8297 0x207c0d38d3282cb 0x35454e416f8a6a 0x5bc43440d58a0e) (w 0xd44369878f051e 0x2b74527416f954e 0x65e7418504831b 0x3642af816f0e55)) (q (w 0xd44369845b0032 0x5be0c68aa7047a 0x14d4001814b04b1 0xaec265856502de) (w 0x1cbc3c2878f15ba 0x116c2e187bd047a 0x6455383510da6 0xe14780d9031a))) (q (q (w 0x2a9c1a8834f0da5 0x1aea001c00315ba 0x17d409f40d99d0a 0x160c4bd413f803e) (w 0x841888307126a 0x147452a80208297 0x57c1f5814a82df 0x2944ea85ab137e)) (q (w 0x1b1418685f512ca 0x14744d080210d92 0x3802052c20902de 0x1bf40afc9e902de) (w 0x20449a40a5814a 0x764774898f12ca 0x62c31a89e90682 0x26c400f817313c6)))))) (q (q (q (q (q (w 0x2064ea89a1014a 0x6c452485210425 0x52c55b87e30fc2 0x24d402189650ab2) (w 0x9042fd8b2113d2 0xfac04080f50e02 0x268444e89b10042 0x5cc4e589d50b56)) (q (w 0x59200fc0a5003e 0x34da040c0210e02 0xc1c4b2893502b2 0x26c4010830d0622) (w 0x278c0c586c9014a 0x7c4df85110102 0x1bf4363401f814a 0xa346a489be81eb))) (q (q (w 0x24d44b2851112f6 0x90459080810062 0x27a469b89e30e02 0x29444e89b101ea) (w 0xc6010801f0bea 0xd144f48341131d 0xa344df8d0b06b2 0x259449a851112f6)) (q (w 0xc341888151060e 0x227400f85f50062 0x7e05289b10042 0x7c2938ac312c9) (w 0x96c0af40318042 0x24d2040c021003e 0x1ddc42c841709b6 0xd644d8813f1396)))) (q (q (q (w 0x8412d89e90062 0x7e00f85270102 0x8602e8d351599 0x1b4c1ae863f0e5d) (w 0x157c2ae872e8063 0x16f444840318062 0x29612284388103 0x32c51281c51b51)) (q (w 0xfdc23140f58842 0x52e0018a90827f 0x20bc37987350d09 0x21c35988491232) (w 0x18d448a4087810a 0x2462043c90d010e 0x20c1d9837d1aca 0x19940304083810a))) (q (q (w 0x1be4030c31516c2 0x21c5638082810b 0x21e1be85868107 0x2842041c0830259) (w 0x560418015004e 0x38da096c56111cd 0x28cc6564151852e 0x27c07a41598d6e)) (q (w 0xac0168afa82bf 0x94472416591ba 0xec20b2c16502df 0x313c46e41738176) (w 0x62e27588c502de 0x299a0c6c3bb1949 0xb40c688c107a2 0x23740b288d1004e))))) (q (q (q (q (w 0x62c46488c502de 0x3ec43d800e804f 0x9c54e824f1b4a 0xb6472816511a2) (w 0x12c40b7815911b9 0x14466802d1192 0x129c0ac402d91ca 0x5660b788dd1af2)) (q (w 0x2362016c027005a 0x286c04288d50c46 0x245c14588bd11ca 0x2344015802905c2) (w 0x2a6c01688b902ca 0x9a014c16f11ba 0xc3a013c02902b2 0x262a014c5f70b7a))) (q (q (w 0x34d4658402b9cd6 0x56632c817e805b 0x27ca0b2c027053d 0x20c58e416f8106) (w 0x62e0418b3c82ff 0x1caa0d9c0830e51 0x20c02441cd8106 0x73e04187108093)) (q (w 0x1a6013808300d1 0x74601380830e59 0x76601380830e25 0x79e04180270e65) (w 0x7e601380830e4d 0x7f6013808313dd 0x1c2a102c0271415 0x9c5ac4207804e)))) (q (q (q (w 0x836013870c8413 0x1592108c0270e1d 0x9c616421d8106 0x8860418b3a843f) (w 0x1f6013808300f9 0x13e0138083009d 0xd8a116c027103d 0x9c54042318106)) (q (w 0x9c0418c088467 0x92604187c28483 0x94e04180270acd 0xdc212cc02706e9) (w 0x190a12dc0270106 0x20c6ca42678106 0x9c0418c6a84d7 0x9ce041842484db))) (q (q (w 0x1ba13ac0831b69 0x4e2037c0270106 0x349a09cc083004e 0x21d213bc0270106) (w 0x7ba13dc083004e 0x109a0f7c083004e 0x20c17c42838106 0x20c1a64287804e)) (q (w 0x20c3c0429f804e 0x9c0418058854b 0x20c013811e80b3 0x9c04182b2823f) (w 0x9c04180fe8567 0x9c04181c081ff 0x9c04180548383 0xc6041803080ab))))))))) (q (q (q (q (q (q (q (q (w 0x9d2013c02702a1 0x62a041ca47047a 0x3bb427b4151840a 0xb0e015871e8583) (w 0x3534338866f04e1 0xa3442e42719ab2 0x279c4fd89d4859b 0xb5e43c8ec085ab)) (q (w 0x75a16dc52309d1 0xe640a441d78a0e 0xb9603884e28293 0x34a176c30b1ad5) (w 0x12ec64b40d38542 0x67c074812685f3 0x292444982c081d3 0x1dbc0ef41278d46))) (q (q (w 0x9400f42c183f2 0x9435889c6804b 0x84c12382148607 0x17241e080b68427) (w 0xd6415f8cf5015e 0x85633f8588816f 0x1b9a108c21108a1 0x2f40a842478292)) (q (w 0x9a40f64307816a 0x9a65148c5283db 0x1f7a184cd3509d1 0x1eea186c4950092) (w 0x4da187c3d30aae 0x12fa188c095029a 0x5241fe83138776 0x36cc154849a862b)))) (q (q (q (w 0xc8e3398675001e 0xc5619183150dd9 0x4aa155c1bf0555 0xb7a095c19f01de) (w 0xeec0a3419f8126 0x6cc5ec414787f6 0xcc60ea87a68647 0x62a0a3c50f028d)) (q (w 0xafc148820506be 0x2c605d8b7f0162 0x135415881690f79 0x2ec56e8a7d09a6) (w 0x337c0d4820482d3 0x18f40c581690576 0x134c2b1856115ba 0x13541e580bb14fa))) (q (q (w 0x269405d8a7d111e 0x5a41e580b082d3 0x134c2b18561111e 0x2ec53e84d515ba) (w 0x2c1d740b1934a 0x30442089ff070e 0xe1416e400b909a 0x12ac654416983ba)) (q (w 0x16f444a42b1935a 0xcd61508a1a85bb 0x16ac57881bd0581 0x1aec0f1806e8677) (w 0x175438f81ad0582 0x1a4414865307d6 0x78e4498a0d1492 0x3a2160c0690719))))) (q (q (q (q (w 0xfc094800f0186 0x4a621082e481d3 0x138c1eb80c500b9 0x1a5a062c42109be) (w 0x39b405f42e58cae 0x61c40740bf89aa 0x522072c0e505be 0x1d2219ecd87146a)) (q (w 0xd0607382810f16 0x54c76c820d0ec9 0x2d1c53481a501c6 0x25bc40e8b9d122e) (w 0x1bfc026833d1386 0x21044ff888f1396 0xaec5a1884d0182 0x2724147834515ba))) (q (q (w 0x1364c188430006 0x27245a3833d12dd 0x210c42680030182 0x83601289c70d66) (w 0x271c19e814b1391 0x4141a0414b804a 0xeb412881f50126 0xaec5ce8917046e)) (q (w 0x2b744ff80c11686 0x2104426804d0016 0x25bc1bf83031086 0xa3c18e820d0296) (w 0x1364e589c5068a 0x69c04a862302ed 0x2d0c3c7832516c6 0xaec0a9804d046e)))) (q (q (q (w 0xebc147884315ba 0xd14181884d0182 0xdf46a689ca809b 0xc4e4804d0127) (w 0x2d3a026c3031086 0xe1c0fe40958de6 0x52e04289ca820b 0x1ef20d3c63f0365)) (q (w 0x218c4c141f5896a 0x36844ac420d809a 0xc0e2de8b1a8577 0x8721a0c6351391) (w 0xd360ad845b047a 0x272a1a7cd8b1395 0x2bac12343518152 0x20fc4fd42478de6))) (q (q (w 0x2a9c209821c86a7 0x8e21afc84300fe 0xd7e426835f0182 0x218c4c1804d0575) (w 0x19dc1be8e788577 0x260c1a58ab306be 0x1acc4218aa70296 0x27244e586f9111e)) (q (w 0xd7e6d08025138e 0x271431a8d8b1391 0xd7e4d289cb06be 0xd041a7c34f1349) (w 0x2e8c1a68cce86c7 0x2d3c4b781f7051a 0x260c1b189c50df2 0xd3c4e48359009a)))))) (q (q (q (q (q (w 0x223c4e5835f12b2 0x21a21a6c025138e 0x2b740478b910996 0xd3435a8ba31086) (w 0xd641468025138e 0x23c10689c8811f 0x2645bc408f938a 0x8d4193800b0316)) (q (w 0xd2c1bf8295122e 0x232c0a5863f1306 0x2a9c4478da11392 0x21044ff88430f1e) (w 0x944e3834d0d6a 0x23e4e2808f12b2 0x1f9204cc2bb1389 0x27220a5c4a30a1e))) (q (q (w 0x2ddc58840998132 0x1be422e805e841b 0x2714047896f0132 0xeec220408f9396) (w 0x60c0c38c448133 0x23c04983408307 0x8d631a808e8127 0x47a15dc637011d)) (q (w 0x223c31c824919de 0x3046aa823505b2 0x1ad44218a7d109a 0xd34049808f1366) (w 0xb6615d8025138e 0x1c241b780af05d9 0x2722176c5550872 0x260a1a7c23506a2)))) (q (q (q (w 0x1c5c4b788b1122e 0x27fc17681c51cfa 0x10e41b785811082 0x8d44e482d912b2) (w 0x26cc2aa8709015e 0xbb64218a7d069a 0x2cc085804f0405 0x250c13f83b306aa)) (q (w 0x7343b0874305da 0x1c2411783cb0366 0xd3c2aa843900d6 0x2724049888f1aaa) (w 0x210c53e82d9046a 0x210444988491562 0x23c358884d0182 0x944e3834d1366))) (q (q (w 0x42e14e82068127 0x2722049c2bb0125 0x374086422f846a 0x10e445742358332) (w 0x89c21c42bb838a 0x8bc08889ca85b3 0xbb631189c2845f 0x92216ec3bb05b9)) (q (w 0xf440e083bd08b6 0x2c3c4218a7d0c72 0x2fe20e0c6b31092 0x2b7461f80bd0d46) (w 0x2c21a7c6b31086 0x2644948171100a 0x132404a89c906b2 0x2b7402689830126))))) (q (q (q (q (w 0x8bc4ac86b31086 0x944e3808f069a 0x9c417640b19396 0x272c1a68d7f1392) (w 0x271c047804d1306 0x25644b7828d004a 0x3aac3c94171845e 0x35645f4837d147a)) (q (w 0x144c1a082711a9a 0x2c44b781711252 0x1acc42089ff0cfa 0x1344c189cb0126) (w 0x271c047822f12b2 0xeec3d8408f804a 0x24c0b889290a26 0x260c4e5808f0cb6))) (q (q (w 0x2c61178959009a 0xe4c27d8da5167d 0x23c05882a716e2 0x256402689831396) (w 0x944e38093045e 0x121c0cb8224809b 0x744400408f8c2e 0x1ef406b873c8127)) (q (w 0x27fc421828d0f26 0xa4c10340b19082 0x65e26184f682e3 0x245a117c0cb1c2d) (w 0x1d0c05f42ed81ae 0x2c421a0c1cd04ee 0x10721a6c69f0b8a 0xd4611d814901e6)))) (q (q (q (w 0xa8400680890aa5 0x25e04b819e8113 0x1dc07c81eb05f9 0x7d203bc2a71436) (w 0x5b20cfc2210526 0x187c30d83390912 0x1204062416d97a2 0x10ec21b8150818b)) (q (w 0x7e00f89e682a3 0x378a053c0a71315 0x7ae14781330e7e 0xa0a0ddc1b70375) (w 0x1402641f58466 0x357443c8d5a86ab 0x3244233822f144a 0x134c05c8276845f))) (q (q (w 0x3f40f1435f89a2 0x28a44498a65037a 0x393435b88491082 0x26f425885b3133e) (w 0x3914333800e83c7 0x32740a443639832 0x35921b7c97906c6 0x25e41b783718736)) (q (w 0x12dc332801086df 0x78c25183710dc6 0x29fc0ac89d313b6 0xb4c33e89330df2) (w 0x94002804d13ca 0x19440ec882a800b 0x19141a989e48023 0x13720acc9d3004a))))))) (q (q (q (q (q (q (w 0x2146f041d9804a 0xd4e3228b7083c7 0xeec2438dc70a09 0x8a65138229001e) (w 0x9b21b8c5ab1a81 0x1942136c5af0b62 0x332c4bc4373837a 0x8bc286437593a6)) (q (w 0x2634608894a845f 0x4a21bbc02513ca 0x59e210807102ce 0xdce1f8837308a5) (w 0x8840b7838505c5 0x26a1c6c3f105c7 0x26e29e85430302 0x6c443806b1115))) (q (q (w 0xe5601286028303 0x18021ccc0250c11 0x944e8439d804a 0xe9601289608743) (w 0x27921d3c0251359 0x944ef43a9804a 0xec601289768757 0x276218bc025062d)) (q (w 0x9444f43b7804a 0xc6e012831a878f 0x2e2218cc0250631 0x9450043db804a) (w 0xce012803287bb 0xb0a015c0250055 0x9416a42c3804a 0x9601282b085ab)))) (q (q (q (w 0x2eba0bbc1ab02ed 0xaa408a82130512 0xaa46cf411583d2 0x4540f287048357) (w 0x79615485f71b3e 0x452109c54b0099 0x6aa08ac03f0bee 0xfc0f240f381e6)) (q (w 0xfc294812b03d2 0xce51880328257 0x3ca0d5c7cf078d 0x16f433640f3860a) (w 0x93e25d824e83cb 0x222078c4bb01e1 0x1ac41d440898602 0x90e02d82428513))) (q (q (w 0x9da13ac01904e9 0x5c18342778036 0x8628d80208563 0x4620c0c181078d) (w 0x6c0f741198b1a 0x68e25581a283df 0xea2131c2630755 0x1564003430786ea)) (q (w 0x15600b8054800f 0x132136c6a104d9 0x13040264375897a 0x1ce039804c87bf) (w 0x1321f4c4450099 0x15a402643f5888e 0xff62b5804c87ef 0x132201c56d0099))))) (q (q (q (q (w 0x50c02644098ade 0x4f609e804c8287 0x132206c5710099 0x5040264145828a) (w 0x103e2a6804c8283 0x1122026c5510099 0x16c75d44138a62 0x4660cc811880b7)) (q (w 0x75a20bc4ab0c9d 0x1a8409341d79976 0x26e351809a824f 0x9b2067c2ff019d) (w 0x9bc11d426d8d3e 0x4fc007426f945e 0x115c342413f8a1e 0x106e1478bc68833))) (q (q (w 0x107625588530eed 0x12c44aa8a9d12ad 0x1934538441f8956 0x9446e744258b66) (w 0x18ac4b144278b66 0xcf4630442992ba 0x2144a8442f863a 0x25746548ddd085e)) (q (w 0xe944ad86b31086 0x86c3c48280885f 0x76c19283ad045a 0x109c1bf8e8f173a) (w 0xcf44a88343129e 0x12ac4aa8d7b0db2 0x27fc060842f0d46 0x2104426878f1452)))) (q (q (q (w 0x21dc35988431092 0x19f44ae83a512b6 0x10a41aa8ddd0de2 0xa0631a89628437) (w 0xbe10d8a31005d 0x12e01786f30095 0x35c3de841f06a9 0x12c4a88c61122e)) (q (w 0xbc6918465129e 0x1acc42089ff1086 0x81a017c21b074a 0x1bcc576404b812e) (w 0x377401782810437 0x196c00742818cfa 0x10a2127c24f144e 0xa044af8a31152a))) (q (q (w 0xe8c4d5402f805e 0xa061a586350756 0x17ac12282eb0591 0x2dc42438d0d03f6) (w 0xa842f08bc3001e 0x16f4334861b018e 0x351c0fdc02f0642 0xe45568de0848b)) (q (w 0xeaa01cc1fb048a 0xe20fdc3b70c46 0x19cc6ac42459a9a 0xe601c82450292) (w 0x3c37680fb02b1 0x5246b241598292 0x8542e840f781ee 0xf844cf8b0f1452)))))) (q (q (q (q (q (w 0x1adc28282651092 0xeec1d485ab01f2 0x274c0ac8d83135e 0x3dc01782a113c2) (w 0x27ec4e741598072 0x126c0e586350756 0x37841508645036e 0x15646d342458222)) (q (w 0x312c6c1828084cb 0x5641aa824516e2 0x3dc01c802f0222 0x4441908de082b3) (w 0x56607b802f02b2 0x62c2e3821f09a9 0x2ec61f8b7f0076 0xb3c17f8eac848b))) (q (q (w 0x220455e80d10596 0xeec58340d186d2 0x7640ff81fa8503 0x92c022830885d7) (w 0x7646d081fa808b 0xc8654a801e8613 0x62c2e883ef03cd 0x8f4307862d0562)) (q (w 0x7740ed8b91064a 0x205c3c880bd0f5a 0x7ac20d873f038e 0xe842d980250586) (w 0xedc1e384ab0642 0xdfc01582eb074e 0xc241d283450762 0x100c36b4025814e)))) (q (q (q (w 0x7ec0ec86ff004a 0x17c43183a8804b 0x22ba012c1fb004a 0x102402e402b8806) (w 0x100428141c787fa 0x76419e801e83bb 0x18c12c4025804a 0x7660a2840e80c7)) (q (w 0x2632012c02503f5 0xfa410941eb83c6 0xb0e1fa821283f7 0xbae02e813d081d) (w 0x18642a383e900b9 0xc8628982808613 0xe8e3548145067d 0x1c7a0b5c6a902d5))) (q (q (w 0x2d41198a73056a 0x39b40c58111005e 0x225c1aa84ab1622 0x21046f086390c6e) (w 0xe1408242b58d62 0x139c22f8212820b 0x320c20743a586ea 0xfbe1ba83a5076f)) (q (w 0x23a21fac19b04b5 0x19245384187830e 0x1084356441b8b56 0xf5c16d441f8542) (w 0x109e6c5801e85b7 0xb6a217c0711629 0x15f436f42db8196 0xe962c283a4886f))))) (q (q (q (q (w 0x161421dc51b0251 0x29a44df4445801a 0x111e49a897b131e 0xe92224ce711311) (w 0x2f5a1d2c00d00e2 0x26844df83e70b16 0xf9e35d88411126 0xeb41d7819907e9)) (q (w 0x278c49a83e7075f 0x2b4c0608001074a 0x109c35d884b109a 0x10dc006844d0686) (w 0xe961d2843687eb 0x66e0f3819b0505 0x4c4107810b0651 0x9fc12d81c30446))) (q (q (w 0x1e140cd83b504fa 0x1a40fc808b0ece 0xe0c1c084b103ce 0xf9c4c789a1137e) (w 0x210c3c7880b1082 0x24d435d884d0182 0x212c569800113c6 0xe94704860b0d76)) (q (w 0x109c157842f07ea 0x3422683690686 0x10dc2228da1086e 0x42e0d4827480d3) (w 0x4a2034c11100d1 0x161403481318a3e 0x2c52006c437001a 0x1a61ba857d076e)))) (q (q (q (w 0x66e2be83ef06d9 0x21044ff8437088e 0x1a600680690d66 0x26fc2d6828d1a81) (w 0x6a64b289dd12f6 0x333c0e1c28d1d35 0x2bc6ee86df0686 0x342be81a9162a)) (q (w 0x13844c741a980d2 0x2d6c226818a841f 0x3841c2836d03ce 0x15d431c80fd07ce) (w 0x278c4bd89bf088e 0x1a421b8965126a 0x4420889313fe 0x3435a884b15a6))) (q (q (w 0x333c16682be8003 0x1b41ce81f100f6 0xd0c1ec8d6716be 0x1acc4218add0dbe) (w 0x2bc021800d062e 0x2c5428384bb09be 0x7c2be81a90002 0xdac062400183fe)) (q (w 0x108427140438dbe 0x27fc021844680d3 0x146c2be86b31082 0x83c4b2406d8002) (w 0x2c54057804318c2 0x146c006857d00da 0x1a2000c01f0002 0x1b7c1a18ccf015e)))))))) (q (q (q (q (q (q (w 0x25ec146851f0afa 0x7c000800d12ca 0x10e25d80d48003 0x62be80a90001) (w 0x1a64f183af1269 0x1b62be819b0dbd 0x16ac68782c100d1 0x24d44ea83e701fa)) (q (w 0x212451489e3137e 0x213406088411126 0x1ac4421880b1606 0x1b7c1a1836d089a) (w 0x4169857d0606 0x34704806d063a 0xd146e540698842 0x344b28191131e))) (q (q (w 0x2592036c0690afa 0x316006807b8ffe 0x10dc5af83d900d9 0xa0a036c00d00d2) (w 0x170c6a040d5840a 0x25940c8898f1686 0x1a403683751af2 0x34358884315ba)) (q (w 0x1a406181ae80d3 0x37a2034c01f0842 0x15f428d84df07ae 0x21c4057807a80db) (w 0x34034806d0a36 0x452006c421003e 0x43c2cf4069860a 0x141c25d84df00da)))) (q (q (q (w 0x31400f406d8afa 0x2db466e806d015e 0x3458a85070976 0x40068c270002) (w 0x62be80a903fe 0x361f481450099 0xe4407c8daf0a09 0x8b2036c077071e)) (q (w 0x97416a40778372 0x24e049859080f7 0x2a663e8a2b02d1 0x112452e813b04d5) (w 0x3164dc89cf12ea 0x331a07cc90f13d5 0x4cc6ec410f8702 0x4ce1488170822b))) (q (q (w 0x34209dc07303b1 0xf7c10941698476 0x156c24141718806 0x6a60bc880e8337) (w 0x116c04141af8b1a 0x20e350828d052e 0x100c0b883e91bd1 0x7fe201813a83e3)) (q (w 0x1a12107c4ab1869 0x96c31c8223861a 0x9ae0f3828284bb 0x286a080c101001d) (w 0x100c1ef840f0156 0xfa409e805c8157 0x10e41ef8171081e 0x20c5258230827b))))) (q (q (q (q (w 0xeb45ef825f051a 0x83c1ff825b04f6 0x182c36785cb03fe 0x210c53e880b114e) (w 0x210444989ff1562 0x11c418e884d0182 0x20e3588849161e 0x9f64ea83eb0429)) (q (w 0x26fc39b8e6d0106 0x1ac44248b0f0d16 0x208432a40839362 0xd3c146828317be) (w 0x172c2de80a312ca 0x44d888a70c16 0x161c11840a392f6 0x8541d681550b9e))) (q (q (w 0x275411c86370d02 0x1b3c4bd80830146 0x30442089ff114e 0x2c3c238831d109a) (w 0x44d886b11092 0x195441082828107 0x2adc19183b28147 0x9e445789650c72)) (q (w 0x7fc10780a300ca 0x304453860b0b96 0x21245878471109a 0x29f444e8e6d137e) (w 0x1cdc2aa86b11086 0x268400089b10d16 0x212458789bf04fa 0x44d889a10d62)))) (q (q (q (w 0x1c7415b83ac80cb 0xa0c05a82330d02 0x2fe473682dd12ca 0x30445381ff0956) (w 0x44d886b1109a 0xecc0cc80148147 0xeec480893502aa 0x19fc10a841107c2)) (q (w 0x192c31c86370d02 0x20c03280a313aa 0x11c444e884d0182 0x26c43588849161e) (w 0x9aa00ac9a10002 0x1a2c4df8e6d0306 0x19613089b1114e 0xaa041c34f0505))) (q (q (w 0xd3c73689650956 0x25942558e748147 0x2f9449a80d1027a 0x4144bd82a71202) (w 0x8541f080a30366 0x1941dd86390c6e 0x229c238801506fa 0x21044498849161e)) (q (w 0x22744d889a10d62 0x6bc0ce40158002 0x1d9438e82b71592 0xa0c05a81cf0466) (w 0x22bc4b28639156e 0x39b42aa81ff041e 0x1a2c4df831f0e6e 0x1ac44218a7d114e)))))) (q (q (q (q (q (w 0x444e89b11342 0x1c7415b800a81a3 0x39d43a3823301ce 0x25943c9828d0506) (w 0x229c4bd8097115e 0x13ac358884113fe 0x1cdc2aa8e6d17f2 0x24d2005c0011362)) (q (w 0x259473a81058132 0x12ac005813d85ba 0x2e00089b103fe 0x2bc158885b12c9) (w 0x6c40d2821f17f2 0x1c741f280a30316 0x2bd45d886390c6e 0x28a445389d50b56))) (q (q (w 0x278c4d086b11092 0x268400580d08147 0x9aa005c001113a 0xadc1da40d187ce) (w 0x96c3b2871d033a 0x2d41f381cf0466 0x259431c8ab70506 0x15540ff820f115e)) (q (w 0xc7c39b8e6d0306 0x29f4453868b137e 0x30442088931086 0x26c44d086b1109a) (w 0x6ce0058001113a 0xb840d281bf03c1 0x1dac11980e70e3a 0xa0c73a80b50e8e)))) (q (q (q (w 0xe141c38965051a 0x27fc453897b115e 0x2fe427586b11082 0x26c439b85551cda) (w 0x7fc255813d0002 0x28c2e5800b0366 0x278c4d08e09002a 0x2e000889d1362)) (q (w 0x7044b280730669 0x278c4d088a70d9e 0x2fc1198740802b 0x210c53e81c113d6) (w 0xd02051ce6d0d62 0x96c0458ec70c72 0x394051820f07ce 0x29f414a8a69012e))) (q (q (w 0x30442089ff1086 0x28e73686b1109a 0x81c11983e3077d 0x34c40e68091086a) (w 0x259402d86390506 0x39b44df85bd114e 0x29f410787370aaa 0x263c345808b1086)) (q (w 0x16e4d886b11082 0x3b1c08a83e704b5 0x25ec00a820f00b6 0x26fc18f8e6d0146) (w 0x29f445386cf0d16 0x213406088430f1e 0x26c44f189a10d62 0x16e4c78001113a))))) (q (q (q (w 0x95c24880dd03f9 0x16241e78935054a 0xf8428983270656 0x103c28284ff025e) (w 0x1e3c453840307be 0xa544248b0f1086 0x27fc48b80d7173a 0x7d2051c6b11082)) (q (w 0x2fe473689eb012e 0x229c14a80a30956 0x25e358884113fe 0xc92051c2a102c5) (w 0x2d0c14182791b86 0x25940c88ec7068a 0x2ac2558e6d0146 0x182c02d809712f6))) (w 0x1e3c56e88a71c12 0x1ac442680c11086 0x22744d889e31342 0x16e005898f0002))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072789),(1,229256563482677),(2,631425591254474176301477593212),(3,31608652914097814383393942218866687913352927346709),(5,9372085532104995594361),(6,8670960622023990534234),(7,13825851550),(8,4132570630348928827422),(9,129208119943343),(10,345768926495400383360979819125077728469020),(14,3136315827835799674905),(15,2080888),(16,959382182841122972),(17,596759038692835039703073423528),(18,1917048),(19,1787965339641208836),(20,1058472919515340958),(21,139100771754074),(22,118211795583124),(23,17114234932),(24,14943574136288721600516),(25,132506923622569),(26,93700606421159527641382971),(28,140203236188212),(29,169328347734036),(30,145140367032329),(32,11275534473),(33,140754602877141),(34,7969952818726497132709),(36,1842014031989407748),(37,983018085378861543176353783812),(38,990907380299677786),(39,2804202359321729925138),(40,108209781791925588034134052),(41,1540278906820091926),(42,3858154158378456506668893356065914181950545938),(43,4464575984433589985302),(44,1765473183786131486),(45,76776124679021167211651134),(46,13691617436),(47,1917053),(48,140754603090107),(49,1022656044101626319253721800708),(50,56829649081746895438128801055630721087),(52,8855477597407708258457),(53,544986138285875268),(54,1040449725516964023),(55,6652907672143294846633571762028569),(56,14295670933),(57,1728602),(58,8781690634857772032165),(59,14647124667724764323844),(61,1144040756571791407),(62,3136257270044453732370),(63,207266330951709),(64,1085496718316462281),(65,117270269123638359694417924),(66,17114734779),(67,1396220891536728102),(68,9334971336238478729369),(69,227054654545955),(70,16107577515),(71,4766928346623489481426420320657589),(72,19),(73,427889248835059742),(74,140204712616119),(76,14429905049),(77,856739739850376759401481920540),(78,124824616366432827151122451),(79,1482931),(80,1269909),(81,1058472920454979765),(82,139103053521067),(83,12483231802),(84,508963386433093679),(85,1139539913844908122),(86,7018520887577743580537522093613122),(88,113949191490397101273571381),(91,940942035619001954950856482852),(96,3547457),(97,14295441557),(98,4650170931684035953315684097867242204419211268),(99,140203505017034),(100,15386196902770717016099),(102,972894631594729629),(103,959367338091978921),(104,42207329797038850311736064883091013636),(105,959370087005331609),(106,4169261416927341985796),(108,4464472393944639283225),(114,93696215524059499268030495),(116,38552297649235483722220972984954552473),(117,195724143550532),(118,8781690634857973473449),(120,968391031363322009),(121,1040449723704877209),(122,959366238378991769),(123,17114734775),(124,1053968764762734642),(126,1540281106178498585),(127,1783477685348655150),(128,8670897558983346995354),(130,139652406632472),(131,1148547113099509926),(133,22971509263769393049149468),(135,1441214007192543279),(136,17114833077),(139,544968543817728020),(140,15975290243231277899801),(141,767598994579597709721581092902),(142,140204712976571),(143,6896247072506069346547671505321988),(144,13209017279141536088102),(145,1032497610104032958599930724420),(146,544992185868263474),(147,15237474523479162675251),(148,120960776315061),(149,8523301086746266378393),(150,1531292598487629901),(152,120960574726297),(153,1787965339506991108),(156,841824919413230137012828405778),(157,14765482074),(159,118210990293150),(160,10671579226),(161,102815008776282),(162,12550627418),(163,127008023060663),(164,140201558532279),(165,9445818451460476879000),(167,1612349146651091017),(168,264946674236677399775751061508),(170,175926021586973),(172,140202162446388),(175,117110136447129),(176,13209003790334295916614),(178,163425616602537183590800834564),(179,118761551626421),(180,626462647463481979415767195826),(181,1022434226019434677),(182,76775460533160478512660650),(183,255039224581488759049782706180),(184,139102650974298),(185,13134464626585258762265),(187,435579043755315770397467999639702526451730),(189,101167217836183),(191,255039224581425708654999519236),(192,117661972004869),(193,1540278907021287455),(194,959370086871089316),(195,1540278906819960863),(196,68614510215939585574609060),(197,1747438439814627332),(198,15503909065),(200,139650460450867),(202,544989436484968501),(203,846844682422695425173577195542),(205,4464521940138549551129),(206,1297054836638056472),(207,69288098611140460453352136186829979652),(208,563016479579480093),(209,409874297281257480),(211,1769983375986360324),(212,4464535452037144649759),(213,12214247429),(215,4464521941238262538271),(219,140203773485214),(221,1076489516377096350),(222,1612345298024710191),(225,1080992565643616307),(227,14832468058),(228,12080996517),(230,1783467236833591300),(231,1805985234970443780),(232,220457316237342),(235,9445881501856065781943),(236,120960373448794),(238,8486475169637231820950),(239,10846928735012546469922),(241,140204645892283),(242,1058473471284469929),(243,213860246470686),(245,1148556459149066298),(246,100067035119783),(247,11363577193310118510612),(248,1139539912770936922),(250,508961185597636612),(251,544968543952085028),(252,217708537167902),(253,1058466872805662810),(254,215509513912350),(255,16980074586),(256,129208120131765),(258,1751936541212688388),(259,1787965338231652356),(260,1769950939722170372),(261,1148557008905388090),(262,881449881593178787760650494003),(263,186923084324941),(264,252559716987521837669936152580),(265,120960373571674),(266,12101573080139958919238),(267,72846340749793457857699976),(269,140204713009383),(270,28110846098317549125206020),(271,1751946989861617668),(272,255041944849009797557095907332),(273,61146779990761728292828561327259877380),(274,846779546430947482),(276,631421359792749110810803265689),(277,886437612163912209989687238694),(278,1787979085415464964),(279,7933059317933486186649),(280,307032101584111000490510352388),(281,213861655527428),(282,1261038134314082324),(283,11807303349947760787501),(284,21475344429),(285,968378385771700377),(288,225328059175747842285173432324),(289,842272647731691668),(290,6896781861998245549019748106444804),(291,140204712976567),(292,37480131907816965250711556),(294,8892389092256921264297),(295,9408911461311208661179),(296,175925887361063),(297,382843905034723349),(300,1022656044101626310457158811652),(302,7464206541841031285745672782053380),(305,8855473083361713324142),(306,563016479982395451),(307,37480832956149360251600900),(308,233659576467559),(309,4169315466720074498052),(310,56830784611920710303703909464086380548),(311,968374537346736281),(312,140204713009339),(313,767553957406898157617884225540),(314,22971509232241996432949276),(315,3136257265096450080786),(317,4095654622004349616158),(320,14497276057),(321,213312839319556),(323,36574175426384689040138244),(324,25234997372),(335,32705069103504498339286810189331334589155639443460),(340,1499315),(341,11363577185613537157145),(342,108210962428585053182926921),(344,25692477869176789232009237),(345,15385147557460670873604),(346,631421964218342042129538916420),(349,1139513522210021541),(352,2877975834164675854366),(353,1058466872805679194),(355,1085496718383702182),(362,139653412667430),(363,7527113854721564467354),(364,1139539913173590187),(365,8117526771866264838297),(369,3456755716564354671502463074563354994669666308),(370,8892389116999288619184),(371,169328347856941),(372,3136275285543548690457),(373,8117513260516687315034),(374,170434436227127),(375,1878051627853299762),(376,959367338091905177),(377,7010587006258583486614),(378,1085496718316200105),(380,990910129816936596),(381,140201558532283),(385,1058472920119468215),(387,9298194941127789527099),(388,8781708649255543210074),(390,24483625881584896529629188),(391,1531273906924200013),(392,1270046982769172501),(393,14430027959),(394,140203236450487),(396,101717040758936),(397,101716906541208),(399,12544930002089819013140),(400,1761433),(406,544987237797503046),(408,4464575970687882436630),(409,855786745685713044),(411,138554572603432),(412,76773726363573865208463530),(413,886396200846194710691126198302),(414,140204713058487),(416,3791291394540506469262222596737340354397880324),(422,544989986441961492),(423,544982289055391773),(424,9408807862024956977305),(425,140200283398255),(426,2089050),(431,6896247071901495585128682184916996),(432,1711436583582212125),(433,1153061708514181278),(439,9445881522198909255734),(440,544992185868279858),(441,7424248313858473830319408588374083),(442,14295916634),(443,1135009371954053173),(444,138552223965370),(445,99135717566478937183559705),(452,15168348341),(454,421967250557172201110734589084246200172548),(458,131957033582760),(460,131957033337000),(464,15436021862),(465,1022420482056863834),(467,14228062292),(468,16912449656),(469,16107110512),(471,792315780175081872368882360324),(472,12214796342),(477,1761491),(478,544986138151632964),(483,983045),(484,4464553468634677567541),(487,1477242805352472646),(490,11953868503918762827842),(493,64382236690005368275009700),(494,9298194943330705801340),(495,14430134362),(500,129206375243866),(507,14832803930),(510,14832738394),(511,12617982821817884532767),(512,126457663258823),(513,16980353114),(514,126458200178887),(516,14832345178),(518,121510330736730),(519,120960373178458),(521,113263389532251),(522,138551216799855),(523,12544920987185862844436),(524,1657386792661917744),(525,1612350795918467145),(526,4612127421224354021426),(527,124259109626037),(528,1745107),(529,1135006073419169829),(530,1612347497383583817),(532,138554170048564),(534,12617982821817884336153),(541,120960574890165),(542,1148536116775182519),(544,118211594346649),(547,11438125357665502019736),(553,1612349146651091011),(562,140204713009335),(570,1878047779428147236),(575,563016479982395465),(578,1040435979809530006),(582,66526158405709),(585,1153040266091430085),(587,1513271052884099148),(594,6863008549516302106706),(598,229253879078947),(607,118211594469559),(614,1711436583984865309),(631,855784546662342809),(633,1153054010053828780),(636,12617996332615760011289),(646,990910129817165977),(663,9445881516149314109622),(675,1071985919098577069),(699,17114734823),(707,1396149973036736550),(721,108208158978402740492623910),(803,1135017065582338117),(837,14363033683),(838,138554169589859),(853,118761685688499),(899,544989436820758578),(900,1531274456680013844),(906,169331434946613),(907,918837140468826260),(910,544989436686442532),(911,227055728476210),(914,3252489),(923,544986138151632969),(924,129660910084843282132140099),(927,231453774987314),(935,1612420071593664610),(937,3186971),(955,1711436583985127484),(959,3186987),(967,3416379),(969,1396149973036736534),(974,1531292598890307604),(981,3416411),(989,1531274456680013892),(990,229254751731762),(991,11438116335072815579174),(994,3252549),(995,3252551),(998,12175328522440708546626),(1000,990910679572709462),(1010,1153040265822584984),(1027,127008023060630),(1029,3416421),(1034,1387141674538803236),(1036,127008023158985),(1040,3187055),(1046,544989437089194034),(1047,3481969),(1054,138554170310740),(1058,118761685950662),(1063,11806425146921314607145),(1064,169328750534697),(1066,1531274456545697812),(1067,828761849185239188),(1069,1139513522209980564),(1071,195719982514212),(1072,1032550203062307902870994173993),(1073,16980517051),(1081,16107151365),(1084,112162871140533),(1092,13135468926553383272468),(1097,3383639),(1102,139652205445189),(1111,139102986395829),(1115,13209012797537443446854),(1121,17047568509),(1125,208915598581789),(1133,1396149973305188390),(1135,229255087276082),(1159,15705358435),(1163,170428262178838),(1269,66527030820914),(1277,66527836299302),(1279,3383607),(1286,1540292101295194191),(1287,544986138285875220),(1293,129208120131762),(1296,11437373172956055093273),(1300,3481959),(1303,968374537346662553),(1304,17114734827),(1307,195726290993188),(1315,1603335349118509092),(1317,162730741145638),(1325,2531449),(1326,1540287703517159503),(1327,108211478892380371997573199),(1328,1333127614860410916),(1332,1396163717200535577),(1335,1148520721666203814),(1337,66527030706212),(1342,3416405),(1351,828762948696719399),(1352,3407993),(1353,1396148323769171990),(1354,140204713058535),(1355,1612350795918204966),(1358,14430150806),(1363,3416445),(1365,68727597662268),(1368,3481897),(1372,186931338715141),(1385,3514649),(1387,8781708652557031366857),(1388,118761685434451),(1389,968389381894693023),(1390,3416373),(1395,1040432131384615062),(1400,196819494158374),(1402,196819964190790),(1405,66527366266918),(1407,100065961246871),(1408,126457461932231),(1409,23892639749),(1411,118761685926041),(1412,8458532399486750099253676430778418),(1415,3481929),(1417,102266125508775),(1432,208915598639157),(1434,1387141674136051732),(1440,8781690634857973596329),(1445,1396163716932083743),(1447,140754602647735),(1455,112712626946228),(1459,1612349146650828835),(1464,140203705983159),(1466,4464526443738177118233),(1467,13134523170631635591189),(1470,13208364209366475661353),(1471,11363577184513824161817),(1477,1711499812279394396),(1486,170428262178854),(1488,12617996334815924117529),(1489,68727597662261),(1496,196819964190758),(1497,12282175639),(1499,131955623436372),(1504,17114316911),(1505,140203505017022),(1506,1135009372893577279),(1511,131957100544084),(1512,8670987631525918818479),(1518,1071985919434211494),(1519,1396176911071592495),(1523,963886874597425235),(1531,4464553466435654311989),(1532,544982289659535380),(1535,1878054926186668085),(1543,1878059873988993079),(1545,1441214007326769193),(1546,1657386792661942313),(1548,140203907727550),(1553,1878059874593038386),(1561,1085496718383702214),(1567,1387155418031472669),(1568,1387155418434150429),(1573,131953878605882),(1574,1333126515751460900),(1577,196825936937063),(1581,837768498012176421),(1584,102266796671027),(1586,1261054626854281224),(1598,1612350795918270511),(1600,1878054926387961875),(1605,6936791021115223081113),(1606,128656552321223),(1608,968391031027835033),(1612,1531274456948449348),(1615,3800470677031586553897),(1616,1612349146650714147),(1617,1333126515751460872),(1618,127008023134409),(1620,1878059875398467634),(1623,7018411948854286449054533474811925),(1625,544994384287326263),(1630,121510330695877),(1631,117661368910023),(1634,12101446958458664722457),(1638,1342130966160039973),(1639,544968543817842708),(1642,12765570287955625025562),(1647,1387141674135920659),(1650,1396146124410445846),(1653,846777347407716521),(1655,229253677752355),(1690,14832804012),(1691,17047715953),(1694,66527634800690),(1696,544989437089210418),(1702,17114833086),(1706,12545227169837714227229),(1707,1531271707766693965),(1713,544983389171138582),(1714,17114734782),(1716,544989436485001269),(1718,1612347497383321641),(1729,14430150839),(1734,118761685950647),(1744,16980517045),(1745,544983389372465174),(1747,68727597662267),(1751,1040449724778659998),(1752,1040435979809628329),(1760,1153054009718202543),(1763,14429659287),(1768,12544200348022960726045),(1776,16913400042),(1782,17047716074),(1792,17047617661),(1796,17047617770),(1811,93096659740909767536058418),(1814,139649251942449),(1816,9408920472356874223670),(1818,11363577188362450542617),(1820,1135024768069632083),(1830,9298122893429356421191),(1831,102761830983068566870712357),(1838,131956831395942),(1840,841875396936855634204349661252),(1846,544982289659494429),(1848,1080963973643755579),(1854,846777347407683748),(1856,139650460467263),(1860,990909030104211609),(1869,131957100298294),(1874,1153054010523705545),(1876,10805797016),(1878,11476992165),(1883,118761685926071),(1885,139102986535093),(1891,1441185969578876976),(1892,36573142359167619555549221),(1894,1860040527677186101),(1895,93701049016916508178088039),(1899,7969916788280345002120),(1906,13134523184377678299157)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2462923 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x100c0b883e91d75 0x39b40318282812f 0x259404b80bf8956 0x1a0410a8ec707ca) (w 0x21340608841114e 0x28a415689bf0b56 0x39e3588849161e 0x25c12c808312c9)) (q (w 0x2fc3588841114e 0x2bd45d883e5034a 0x1c7415689bf01ce 0x382402d89d50b56) (w 0x28a45878841114e 0x278c4d086b11092 0x263c000889d1362 0x34400a405b8016))) (q (q (w 0x278c453868b1cda 0x3a04000889d1362 0x564c783810706 0xa0c05a82331059) (w 0x39b405189650322 0x5405584ab17f2 0x278c4d088a71c12 0x3a04000889d1362)) (q (w 0x25a00ac00b00b6 0xd3c73689650956 0xab40f389bf0506 0xe0400a89d50836) (w 0x2c4c7805b0706 0x2c3c4538e09113a 0x268435888491452 0x2e00089b113c6)))) (q (q (q (w 0x29f43de8e4f148d 0x2c00f40159016 0x22bc16c816c8017 0x355202dc2a306d2) (w 0x9dc0fc80838306 0x25e1e582930266 0x2dd2051c2a302d1 0x18e414382450d46)) (q (w 0x94c66740ab8c6e 0x116422d87ba816b 0x34620c8222817f 0x355414140e78c72) (w 0x161c31c8230822b 0xe1412f83ad02aa 0xffc107827b04f2 0x182c36785cb03fe))) (q (q (w 0xffc015412f863a 0xa5c09389650442 0x229c3838bf71902 0x192c09ec893003e) (w 0x229c09789d50b56 0x4be44989ff14fa 0x58e0c181af0765 0x304c52581bf0461)) (q (w 0x98412f8c4d1aaa 0x253413f816304f6 0x16f40ff80ed041e 0x229c30586cf0b96) (w 0x5a6322831d003e 0x60e1b482bb1cf9 0x33bc04b8b77063d 0x202c34588a70e0e))))) (q (q (q (q (w 0x2104449884314fa 0x26c4358884d0182 0x18e404bc01f137e 0x2104449868b141a) (w 0x16ac00f89bf0d62 0xb0408a41a58c96 0x9fc0b181af83ce 0x25940158183129a)) (q (w 0x5a44ea864b034a 0x229c506812f12f6 0x2ac44218a7d0d16 0x30442088931092) (w 0x26fc4d886b1109a 0x2592015c31d003e 0x156c384805b017a 0x7fc2de80011362))) (q (q (w 0xec772853e817b 0x8144b281370372 0xfb402d826d0ea6 0x18e414180e308e6) (w 0x9742c58053065a 0x7fc1ff820f017a 0x229c00584070b7a 0x1eac56e8a7d1016)) (q (w 0x27fc424882f1086 0x26c435888411126 0xc7400f800113c6 0x16ac63e813c80b7) (w 0x210c345805b13aa 0x1ac442088491452 0xac00f89bf1362 0x40058e0913c6)))) (q (q (q (w 0x58c0148e2c80b7 0x1212097c01f02ea 0x3054007894d0722 0xcb406b846d0026) (w 0x974235858b00a6 0x7fc05e820f025e 0x29f4453800b080e 0x224c424882f1086)) (q (w 0x1ac442680c11082 0x7c00089e31362 0x9441ab80d08027 0x259404b80bd84f2) (w 0x30445384070306 0x1a2c52f897b109a 0x21044498a290b56 0x1ac4424882f0c72))) (q (q (w 0x6ba04bc01f137e 0x9fc0e980d10106 0x297c31c8097129a 0x4c4ea82d50b56) (w 0x101c015805b12f6 0x1a2c4538e090016 0x28a4417884314fa 0x30442088931092)) (q (w 0x26fc4d886b1109a 0xc7400f800113c6 0x3945ef826a8027 0x3a044bd8d55052a) (w 0xae4c7801f114e 0x924120829d0139 0x4241e583d304ee 0x2bc49a831f141e)))))) (q (q (q (q (q (w 0x6d416482cf0602 0xecc52583430362 0x328c0878c4d1aaa 0x1a2c453838104be) (w 0x21245588a7d1082 0xa8413f884d0182 0x210c56e885112ca 0x7c4df89b10d62)) (q (w 0xe0c410811480b7 0x253402d827b0caa 0x1b3c2e585bd01da 0x210c53e88a70c16) (w 0x2834322884d0182 0x1ac442088930d16 0x16e00f89bf1362 0x11a421584430809))) (q (q (w 0x22401f8581093e 0x31944b289350a52 0x1941e082831882 0x79c3928115007a) (w 0x29f4453840703f2 0x212c569884315ba 0x1a2c506884d0182 0x26c435888411126)) (q (w 0x2754325801f137e 0x62a032c1f300b6 0x20e1e9806380c6 0x16ac17f81230796) (w 0x2760c88706812f 0xe0c6aa8239012e 0x210434588a700ca 0x2134060884314fa)))) (q (q (q (w 0x7c4df89b10d62 0x263c02d89d50b56 0x54c0ab8a0e80cb 0x6a204bc349076a) (w 0x9ac1c183b302fa 0x1944a6827f012e 0xac02d89d50c96 0x1a2c453800b141a)) (q (w 0x224c4ff884314fa 0x1ac442680c11082 0x44f189bf1362 0x972015c98f003e) (w 0xa54072805b8c6e 0x229c740897b1aaa 0x3b5a032c98f003e 0xf842948089007e))) (q (q (w 0x27546328af5126a 0x25343928db1007a 0xdf41c0827f03f2 0x355404b89650782) (w 0x101c02d8c411cda 0x39a01ec01f114e 0x20c091408984fe 0x114c11c809d05fe)) (q (w 0x253401489d50b56 0x5d41c18d550112 0x2c2038065007a 0x2b7453e868b114e) (w 0x2124514882f1086 0x212c569884113fe 0x26c4358884d0182 0x7c00089e3137e))))) (q (q (q (q (w 0x3824009802b131e 0xa541368706807b 0x229c740897b1aaa 0x2592032c98f003e) (w 0x1a457389350156 0x1a600f89e3114e 0x20e236846f0659 0x1a44ea85ab14bd)) (q (w 0x1940418c15129a 0x14c31c863701ae 0x2c015803d00ce 0x2b7453e868b1c12) (w 0x2124514882f1086 0x304420889313fe 0x26fc4d886b1109a 0x4c00f800113c6))) (q (q (w 0xe441c7813e8027 0x634009402b8146 0x53426b403d8016 0x8242ad83cb0a82) (w 0x29f402c809304d6 0x192425588430f56 0xc2c11a893480a7 0xaec42d82c9015e)) (q (w 0x1661b4884b15a6 0x9fc19881790765 0x14c1c38059129a 0xa2c146829712ca) (w 0x30442187bd1902 0x16ac25588a7109a 0x1acc4248a2918fa 0x25ec4d881f109d6)))) (q (q (q (w 0x44f1803d13aa 0x322a02cce090026 0x259449a83690576 0xa2c146829f06be) (w 0x28a453e87bd1902 0x12ac453884d0182 0x210c40586390b56 0x2df45b3894d1092)) (q (w 0x278c4bd805905aa 0x26c435988491452 0x382400981f10002 0xf601e89d50b56) (w 0x41456e8a7d0155 0x16645386b31086 0xf44d8802b12ca 0x2c009800113c6))) (q (q (w 0xf61fd8bdc8057 0xa544218ad90f79 0x27542d580d7131e 0x245c2878645007a) (w 0x263c4bd8b9d0396 0x1acc42089ff0056 0x1a60058e090026 0x275457a83e10a05)) (q (w 0x245c06b8069100e 0x2124514850f12f6 0x4c359884113fe 0x1a6015898f0016) (w 0xeca041c3df1d6d 0x213406081990d02 0xe7a044c3830d66 0x22449a823b04de))))))) (q (q (q (q (q (q (w 0x259414e805302ea 0x13ac02c808b0f7a 0x229c35988411086 0x12ac32585ab131e) (w 0x26c44f1850f0106 0x6344ea802b0002 0x14e005801300d2 0x9fc60a846d01a1)) (q (w 0x24d41af855b053e 0x1ef40c8829d145e 0x29f442084ab0116 0x263c453884d0182) (w 0x18e45148af50b56 0x212441788431016 0xf7c27e40598396 0x2bd41f080590107))) (q (q (w 0x6344ea805305aa 0x101c01589b100d2 0x212451489e30a1e 0x2c00980010d66) (w 0x355c186400b803e 0xae05f818a8027 0x298408485cf1b45 0xed411e819d0406)) (q (w 0x79c3af802b068e 0x29f413f809702c6 0x3044248ab11086 0x21044498a5d109a) (w 0x2a015c64b0d6a 0x50c207405390c6 0x1a6754840e80b3 0x8dc072848d00c9)))) (q (q (q (w 0x1a2c4df897b12ca 0x14c7408c611362 0x2b744ff88930182 0x210c420884d14fa) (w 0x2c6d080010d66 0x14142898afe80cb 0x3a9458080830113 0x1b72041c171081e)) (q (w 0x22427e409796be 0x5c42078097191a 0x1bfc6d0840307be 0x263c2558cb28113) (w 0x2244d8897b13ba 0x14c032800b0002 0x100c1ef80828113 0x29436c40838dfe))) (q (q (w 0x16f430d86ff0dae 0x22600580890cae 0x259425585ab0329 0x20c4d8897b13aa) (w 0x40328da10112 0x3742032c01f0016 0x9dc041c4ab0ab6 0x202c53e862f0b92)) (q (w 0x34f442182910526 0x6fc25585ad0d6e 0x310410f818a8113 0x12b404bc62d0c5e) (w 0x1aec4218add0f7a 0x16b4453819112ca 0x3fc66a409d931e 0x9dc10382410ab6))))) (q (q (q (q (w 0xfc439c40a38796 0x56c2d6804f02a2 0x28c2e484d509a2 0x18bc31684ab0b5a) (w 0x14c6d0809c814b 0x44d8800b13ba 0xf341e18062813b 0xdec22a80628157)) (q (w 0x68c05580d909a2 0x45a031c4ab006e 0x2ae05d8cdf0272 0x61c160826100f5) (w 0x26fc05f826680f7 0x310471382e70132 0x14c4c78191068a 0x1adc4218a7d15ba))) (q (q (w 0x182c032867d0d9e 0x259400089b1114e 0x7c04e800b1b42 0x14e0d588768017) (w 0x5c00c888910ed 0xc4466a40178036 0x12ac53e87ab09a6 0x4623e80108033)) (q (w 0x1964eb8c0f12e9 0x213c19381350421 0x2a04cc295021e 0xf2c06a409d8222) (w 0x9d40158c14817f 0x2fc2e486390026 0x1bc403040138b56 0x454a8bce8057)))) (q (q (q (w 0x2a42030c00b0436 0x2d40fb406580ca 0x3a6c0328623056a 0xd141aa84ab18c2) (w 0x82c04e8a95005e 0x2c030821b023a 0x21040e1871e80c3 0x1292032c90f0d6e)) (q (w 0x43458065010a 0x243c04e800b005e 0x2c44b5406580c2 0x12ac0e187bc8163) (w 0x122c35b88430162 0xd54000802b05f6 0x184487809d005e 0x35341be86f30dc6))) (q (q (w 0x2c2015c00b00ca 0x269c359884904d2 0xac630882d121e 0x3534371837d0c8a) (w 0xd54000890f00ca 0x274005802f0de6 0x2645ce402b80c2 0x25c44c2834506fe)) (q (w 0x1962d885af0b56 0x27fc421878f0f7a 0x31442680c11082 0x210444989ff0d16) (w 0x1adc421880b1606 0x16ac03289ce8163 0x2b6c62989a680cb 0x1943de84a70956)))))) (q (q (q (q (q (w 0x353437181bb0c8a 0x2c0c1388c610162 0x1e3c51489ff0182 0x2124420884d1016) (w 0xac51886b71086 0xbc37983550002 0xae030809d0016 0x210c3de84ab179d)) (q (w 0x243c19e83550002 0x254105828f048e 0x274017802b08ca 0x94015c6b70016) (w 0x33343bf828280c3 0x1eb440a8325187e 0x1cfc1bf83450f22 0x29c05485ab0e3e))) (q (q (w 0x86c13883ab0742 0xa34030860b1462 0xf1c04e802f0762 0x401583a70956) (w 0x92000c00b06aa 0x2c015800108ca 0xac41a682bc8003 0xb9c67785af0017)) (q (w 0x210c56e8a7d041e 0x832015c6a10d6a 0x33bc4f5829304ee 0x29f4041880b0056) (w 0xae31c86b51086 0x35a2030c2290c35 0x12ac5f340658962 0x5600a88428107)))) (q (q (q (w 0x254a04ac15d0491 0x27648e8937198a 0x257c4e7828d11bd 0x17dc56b40a792ea) (w 0x103c0a1800e8153 0x1554207400f8586 0x2d652d82aa8163 0x2b74256809717fd)) (q (w 0x25e2d686b71086 0x7ba05fc0011bd9 0x24cc2118e610176 0xd6405540c58002) (w 0x3141b0868b126a 0x210c56e8aa714fa 0x2fc4b282f50d6a 0x652055c01f1362))) (q (q (w 0x44bc868d1c72 0x2fda05fc96500be 0x2d44bd40c584da 0x2fc49a8033129a) (w 0x7c4d889650156 0x2d600084288157 0xbd404e83e10625 0x1ac44248b0f016a)) (q (w 0x276055814712aa 0x29f426a84a700d9 0x1ad404b8843131a 0x276c49986470176) (w 0x51c02f80011146 0x267c0b9894a80db 0xc0a04bc0011266 0x11d400e40b58776))))) (q (q (q (q (w 0x316c49d892112fa 0x2d440580970006 0x1b417a86b71086 0x2d44bf401d828e) (w 0x210c31580031352 0x27400e89af0d6a 0x38d200ec0010156 0x18b43178855012a)) (q (w 0x1ad44218a7d15ba 0x129c2558ca5133e 0x24cc14680bb13d6 0x228c4bc89db0d1a) (w 0x74055805f0002 0x504058406d92ca 0xeec20b84d91b5e 0x17c40f28a7d1866))) (q (q (w 0xba435a894b1086 0x24cc323899f0176 0x206000808112f2 0x1f40c5856109b1) (w 0xd344f584af043e 0xf7c356828b16fe 0x1e7432083610076 0x210c53e8aa715ba)) (q (w 0x16f405d80530d6a 0x259400e8081126a 0x20f200ec0ab00da 0x744d8403b8002) (w 0x2cd200ec577003e 0x172412484cf02ba 0x202c53e8add023e 0x210c316862f0522)))) (q (q (q (w 0x108c35b80891a7a 0x1b600088a31296 0x2fdc4bc83050255 0x5435a407d8002) (w 0x1b403e8647133e 0x276c3468e390002 0x44b2801d137a 0xf7c583401580be)) (q (w 0x4289894b0112 0xf241ef84fe80db 0x1b407989791b8e 0x428989db0d1a) (w 0x1f6159884280db 0x259400a805f00d9 0x1cc50d4015803a 0x44f4406d8552))) (q (q (w 0x2262ac8ba28103 0x1b204acb4b0189 0x29f455c81030566 0x5400e86b71086) (w 0x4b404a40158102 0xd844df868b12f6 0x2a9c4ff88930c82 0x1ad4421884114fa)) (q (w 0x54040896500a6 0x15dc4d8801d0642 0x9200ec01f002b 0x5400e80259462) (w 0x29cc11e810a802b 0x14e03e86b0803b 0xa4c13b8ec914e5 0x18fc0c5821f13d6)))))))) (q (q (q (q (q (q (q (w 0x210c25686410342 0x27542d5807d8d76 0x259400a8081114e 0x128c034859e812b) (w 0x25e2034c3df0a1e 0x3b34146898d169e 0x1adc42188410f7a 0xd5425586f9005e)) (q (w 0x2545188015121e 0x60402940158002 0x2241aa40978ab2 0x5604a8015005e) (w 0x544d88a310075 0xf141f2840a802b 0x62c3ef8205092e 0x27ac67782930092))) (q (q (w 0x1ac44248b0f1086 0x9400a801e8077 0x4b40054015802a 0x1a8434f85b10b5e) (w 0x202c00b807c8017 0x29f456e86410016 0x204005c6b51086 0xac4f0401792ca)) (q (w 0x2c00083550956 0x2e00a8017005e 0x540058bb7135d 0x18d41d5400b8002) (w 0x2c1d48015002f 0x17bc011400b8002 0x5632b85bd0946 0x8e0ad815d057d)))) (q (q (q (w 0x4cc1e2851b1341 0x2dc38a82b90b92 0x73456e81bf06b2 0x229c405863f099a) (w 0x1acc4218aa70c82 0x2c00089e9129a 0xcc6f6402b92ca 0xae01589e30002)) (q (w 0x263a03ec00106ed 0x1acc42180030276 0xac4b2800b07ee 0x469b800113d2) (w 0x1be402189bc8057 0x2144c680650002 0x4518868d06aa 0x210476681ea80cb))) (q (q (w 0x2c03289e08113 0x196000802b005e 0x2565188085130d 0x12c43de828d1c61) (w 0x93c1ac89b90e2a 0x2544eb89890cd2 0x210c56e80030c56 0x2c01783550d66)) (q (w 0x2f0a032c0650056 0xe641fc809585f6 0x29840e581070bca 0x276c2de866900fa) (w 0xbc4a584230c46 0x46a04ec0010cfa 0xfe407485e50396 0x17dc40c80ed1682))))) (q (q (q (q (w 0x25e2055c0010a36 0x72c0f48bc3010e 0x25e2043c001020e 0xc544c680d7122e) (w 0x21c65f824f153a 0x186c0e4808d0156 0x378406385bd0cd2 0x21e000802f0016)) (q (w 0x272044c0010111 0x2ac433e802b010e 0x1acc42089ff1092 0xe5c5e1402b80ca) (w 0x18d401540298052 0x297401d402b80ca 0x1a8c10e89bf1342 0xae401185070a36))) (q (q (w 0x18d41ac8b31016e 0x25342d581bf0c7e 0x224c581864113aa 0x21044058aa715ba) (w 0x2c26486b31086 0x8e4b280810056 0xcec14682730f79 0x210c2d5819f15f6)) (q (w 0x21044ff88491452 0xac4ea403b8d66 0x2bec0de81de80cb 0x1ef4146813307e2) (w 0x210c2d584b119de 0x21e35988491452 0x1ef41468d8312f5 0x141c05b81b9045a)))) (q (q (q (w 0x7343b88087137e 0x2b740f984cd0062 0x18fc2d5880b0c82 0x2363598843154e) (w 0x1554046837503b1 0x25940018b31131e 0x210c4058aa71606 0xac00580650d66)) (q (w 0x17a011c0810046 0x44e980659462 0x23600089d31cba 0x26f425880890d75) (w 0x451885ab06aa 0xac017808d0086 0x10e01186f90016 0x2760a4849d03ad))) (q (q (w 0x8c518805f0085 0x29e31a80a68087 0x1bb2001c0031895 0xc6c07780ab836e) (w 0xe4c1538a6f05fa 0x37840e581d512f2 0x252c211807d14c2 0x1f600089e1005e)) (q (w 0x5d41f980bd0075 0x6dc0a785d302c2 0x25e41c986ed1782 0x224677898d051a) (w 0x26f42588d690f7a 0x28a441785ab06aa 0x2c0c42680c11092 0x210c40589e10c72)))))) (q (q (q (q (q (w 0xee00081f30d66 0xdf43c98d8d12f1 0x35c1f08af5082a 0x12ec2838a9d09fa) (w 0x28a4558807d0076 0x1acc42089ff1092 0x8c017808d0086 0xee000800b0056)) (q (w 0x146c09983c51335 0x6fc42f80b70572 0x1dc053407d86b2 0x26e4283843d016e) (w 0x18fc0e6807d010e 0xc32080310ee2 0x2c0c01d84cd0c6a 0x210c4058aa715ba))) (q (q (w 0xbc04680430d66 0xac005802306aa 0x2e206800c8007 0x2632006c641034d) (w 0x44a540238002 0xbe00089bc8057 0x274a01dc001133d 0x44f040438002)) (q (w 0x1f600089ae80ef 0xea2043c0011265 0x44bc40898002 0x29e00089da811b) (w 0x1efa058c0011145 0x41bc40b58002 0x2ee00083dc816f 0xa2205ec0011bc1)))) (q (q (q (w 0x476740bf8002 0x3460008336818b 0x168a06ac00102c1 0x434640d98002) (w 0x39e000864681cb 0x1052074c001082d 0x472640ed8002 0x3ce000836e81df)) (q (w 0x78a002c0010009 0x418340ff8002 0x60008bc4820b 0x1640a282c30201) (w 0x94001801e80b3 0x2c0425f41018006 0x1692084c3df0426 0x3ec0ee410b8a1e))) (q (q (w 0x328c2eb407980f2 0x1be037803703a6 0x1e61b1850700f1 0x52c085818f1ac9) (w 0xf7c0fd40fb8946 0x4461ef84408217 0xbaa08ac7cd000d 0x42e1ef81c70216)) (q (w 0xc0448101002d 0x4a200bc2af0007 0x40600181c51a6a 0x369c2aa80710fa1) (w 0xc28384eb131e 0x340fe41178102 0x44403481088237 0x18d42aa855913c6))))) (q (q (q (q (w 0x45c4d8898f1b4e 0x5dc46d40698102 0x19043158325064e 0x1e3c64089ff0182) (w 0x210c420884d00fe 0xd2c14a841d0d66 0x26c44c7897b0b56 0x204740811713aa)) (q (w 0x10ec001406980d2 0x13e432680108213 0x76c0b782210ba2 0x28845498ce50716) (w 0x27fc44984b50966 0x212442087bd1452 0xa5407086b71086 0x25340e582f28023))) (q (q (w 0x26841f5803715e2 0x44c08680d70212 0x55c223893506fa 0x874744807f02b6) (w 0x15544df88a706ea 0x21044ff88491452 0x190422d884b15a6 0xde00184c913aa)) (q (w 0xdcc0c5829d0409 0x157c41487bd0116 0xdc01884b114ba 0x28a403489bf114e) (w 0x116c42088931092 0x263c31586351b4e 0x210c2d58aa70c82 0x96201bc9d50d66)))) (q (q (q (w 0x340c5882306e6 0x26c4045856314be 0x18ac32080370d16 0x28a4449845b0c6a) (w 0x1acc6d388491082 0x229c4df898f0b56 0xde040806913aa 0x141c60c874f09f9)) (q (w 0x1be425d80f11b82 0x14bc20040698946 0x3dc28f86f9108a 0x2966b680a481e3) (w 0xda07dc6f901f5 0x14c492406580ca 0x44e07e806e821b 0x1e637c809d00f1))) (q (q (w 0x2761f58a5d0225 0x236c16f80dd02dd 0xd4400140dd852a 0x85c27984928227) (w 0x17f4294803f0866 0xc18586f90946 0x3c4416807c807f 0xa5401f8371005e)) (q (w 0x8c1aa80f7011a 0xdc51880a70b66 0x23201fc0650086 0x19f401780050022) (w 0x28c405385b30162 0x109406e4005810e 0x308c51489ff0972 0x210c42488411952))))))) (q (q (q (q (q (q (w 0xec14a837f0d6e 0xd5400280fb01e6 0x1be451880a70162 0xdc011803f010e) (w 0x3c2002c0650086 0x28a403e802f00d2 0x327c3d184ab0962 0xd5407b808d018a)) (q (w 0x28c405385b30046 0x10c002802b006e 0xe6c3f2403f80ca 0x146c0e580d705fa) (w 0x88403e8af109ee 0x224c08c8d6d014a 0x202c53e87ab1452 0x2124420884b109a))) (q (q (w 0xa2c14d829d1086 0x4407c86bb011a 0x128c07d802f0962 0x16cc058867d06aa) (w 0xac37c8a31014e 0x1ba008c0870086 0x1e401780ef0232 0x109403180c500fa)) (q (w 0x2c3c514862f13fe 0x21044268a7d1562 0xec35d88431092 0x2c433e83550022) (w 0x28c405385b30046 0x10c002802b006e 0x16032803f010e 0x4644d80531355)))) (q (q (q (w 0x297414e83730409 0x20a411689b90e3e 0xc40c581cd02b2 0x26242d586410c56) (w 0x15745818893139e 0x5c1aa8b8b0abe 0x18e1768a9c807f 0x18d44c4803512ea)) (q (w 0x35040ac89b8806b 0x262401f85ab0536 0x210401b8355139e 0x28a44218aa71016) (w 0x5c00286b31092 0x4c4001403f8c6a 0x2e2c2aa803f006a 0x210c4208aa713fe))) (q (q (w 0x2eda01ac0050d66 0x210c5538b8b0ab2 0x1401b83550d66 0x224c0cb4035806a) (w 0x3d405d403f93fe 0x49403e40658006 0x1aac046829500ca 0x10c01183550226)) (q (w 0xc2898037006a 0x324465e850c80d3 0x564082406f8006 0x1f400b83550956) (w 0x8c034806f00f3 0x112034c037006a 0x2dc405885f0782 0xbc406988430362))))) (q (q (q (q (w 0x10c04f80650d66 0x1160018529006a 0xd24736810f0145 0x1c1c14e8013008e) (w 0x12c42d5830f0116 0x4e00b889314ba 0x29f43d5882f0182 0x2124420884d1016)) (q (w 0x11403e80bf1086 0x1dc0588355080e 0x1401b80430046 0x11601a8069005e) (w 0x3641508301151d 0xbc2588043020a 0x2124514800306aa 0xec02b86bb01ae))) (q (q (w 0x1a401784b1008a 0x10c011803706aa 0x360c0464045806a 0x1e454e80d7122e) (w 0xdc35d884113fe 0x1ef2023c0350046 0x1adc4218841007e 0x33c0668020807f)) (q (w 0x196001851b0842 0xfc4110817f152d 0xdf40aa828280d3 0x35c0e581e705fa) (w 0x1a427b8af1037a 0x212451480b104fe 0x213406088411126 0x10c2d582a10d76)))) (q (q (q (w 0xd0c67540698006 0x8840668021021e 0x1a4015833b0842 0x16ac04589eb053a) (w 0x212451488410162 0x10c35d884d0182 0x12c4001851b011a 0x1aec420889314ba)) (q (w 0x4641aa804300ee 0x27fc5348355109a 0x8604386bb1082 0x304010801300f9) (w 0x202c53e87ab105e 0x210c4248841109a 0x8c05884070d76 0xd5400280770086))) (q (q (w 0x114023802f006e 0x1a419d4013806a 0x2974064808d0086 0x37c0708a291126) (w 0x210c424884101b6 0x1403b86bb00ae 0xbc01b83550962 0x3bc01d8045010e)) (q (w 0x11c01a80430026 0x4e00a805e800b 0xc69a82db00b9 0x186c58982c6802b) (w 0xb9414286570b7a 0x17c25180050bde 0xce01980048043 0x8600280210025)))))) (q (q (q (q (q (w 0x7b430d40359c02 0x16f418a80a9007a 0xe401a40378cd2 0xc9201ec017000a) (w 0x39c44ba8219052a 0x312c36886350c36 0x2a9c3c78b8b008b 0x16f401086b31086)) (q (w 0xf401a80050cd2 0x7b42f5402180be 0xc1008004806b 0x1b4002403d87be) (w 0x186430d8cbf006a 0xcc01086570b7a 0x3802019c03d000a 0xce019803586aa))) (q (q (w 0xf600185bd0711 0x11fc4bf4047800a 0x9944d8405792fa 0xcc010804700ae) (w 0x112019ca310043 0x19a45c585bd0072 0x107c0014045802e 0x1e3c0228020808f)) (q (w 0x143598843154e 0x204010c05f0066 0xe600b80388067 0x27fc255806300f9) (w 0xbc42188410f7a 0x28c40728d410d66 0xe4046829506aa 0x8401180050066)))) (q (q (q (w 0xcc01b80bc808b 0x2f0a01bc045000a 0x17dc584805786fa 0x19a41aa802f0962) (w 0x38c1a481f480bb 0x448b8c1300c7 0x1ef4072805d0056 0x2c401b802f0962)) (q (w 0xe4046829506aa 0x210c01180050066 0x2134060884113fe 0x8402280770d66) (w 0x7340258bf8806f 0xf8454e83cf00fa 0x2640838349068e 0x1ef404580e50b5e))) (q (q (w 0xa541aa80b10b96 0x212458788430f1e 0x35c0e5884d0182 0x1acc42089ff122e) (w 0x12e01c808d00ee 0x12c2558a9d00f9 0x2d4000891701ae 0x8c01c808d06aa)) (q (w 0xdc01d884113fe 0x8401980450d66 0x18c04c4037800a 0x16bc05a8001122e) (w 0xbc2588d410116 0x1e3c4ff80c1006e 0x1acc4218841109a 0x23414a804500ee))))) (q (q (q (q (w 0x2c400285cb0072 0xcc1aa80210046 0x1611780028003 0x2bec64083e5009d) (w 0x202c0ea85ab10be 0xfa416b402187a2 0x3e039804d001e 0xa8c1268145038e)) (q (w 0x402f80238006 0x14c4d840338102 0xcc0818037914e 0xc00082a301ea) (w 0xc0442b40338102 0xc06580010546 0xee03980588073 0xc1518145001d))) (q (q (w 0x21e41138224801f 0x51400783fd038e 0x116001800100be 0x34c12583670029) (w 0x401b800305e2 0x4a00ac0450206 0xf0407540138066 0x32c16d84e90e2e)) (q (w 0x6c4028404b8006 0x15ec31587170ca2 0xc423d88290096 0x16ac3208b7d116e) (w 0x202c5538ab11452 0x229c4a6897b13aa 0x4c35988431092 0x14a433e80010196)))) (q (q (q (w 0xc0198015008a 0x4e0818045006e 0x230c26885550075 0x29f444e89b10d16) (w 0x44401c86b11086 0x5601980130002 0xe44d0847f1361 0x560098033002a)) (q (w 0xc1fb83751d11 0x147c0b38002806f 0x195c18440398026 0x8420489d50b7a) (w 0x232c029863f001e 0x26844d8897b1186 0x2a9c01c88a7129a 0x4c00a86b31086))) (q (q (w 0x20401981030002 0x560e3800e8027 0x4c010c0850001 0xce18580028027) (w 0xa01cc3010005 0xb14001403b85fe 0x12e1b28002808b 0xa026c2a30005)) (q (w 0xb4400140538596 0x176164800280b3 0x8c2031c8790005 0xf6c0014069802e) (w 0x1be38b800280db 0xa039c3330005 0x5ec0014079849a 0x26612180028117))))))))) (q (q (q (q (q (q (q (w 0xa04fc4ef0005 0x1c400140a3844a 0x296069800280e3 0x592053c1890005) (w 0x3d400140a9802e 0x2de0af8002816b 0xa05dc1290005 0x5c1a0408f811e)) (q (w 0x31600b8158817f 0xa065c16b0005 0x5c00e4003830a 0x18740478412802f) (w 0x1cc0c981bb0c36 0x29475680bd0132 0xb42bd804b00de 0x2d401b82f90976))) (q (q (w 0x4c000804d0186 0x12c1d1816c803b 0x13405e810b044e 0xde000801306aa) (w 0x4c08186350021 0x380200ec01d006e 0x40c04b40378026 0x2edc01b8355003a)) (q (w 0x4c000804d016a 0xd6009803480df 0x95413081550399 0x11ec1f88651004e) (w 0x16ac0ea88290baa 0x190431f803110c2 0x273c4ba89b904c6 0x2a9c05e860b1292)))) (q (q (q (w 0x30431a807390e6 0x21044268a2913fe 0x4c35988431092 0x7601a806f003a) (w 0xe41c98bb305ed 0x40268037003a 0x4c0818010803b 0xe4c04f80aa8023)) (q (w 0xf405e403781fe 0x7400980110073 0x202008c635006a 0xd54040401d806e) (w 0x7400040358022 0x44040401d8022 0x39c28b8280806f 0x1c7c14b80bf1cda))) (q (q (w 0x23405881031902 0x18dc4218a7d1082 0x1f425580770c72 0xd4000804d000a) (w 0x4c00e80110d66 0x19a403080c6800b 0x142d485ab0086 0x4401b8001017a)) (q (w 0x88409340058026 0x2dc03e83ff00c3 0x31f438f82970532 0x23403b80b10b56) (w 0x210444988491452 0x12c4009801d0d66 0x1be01a8011005e 0x2bc197807500b1))))) (q (q (q (q (w 0x2f0c074861b197e 0xa433480c700fa 0x1bc02185bd007a 0x405e8037000a) (w 0x44359884314fa 0x1601a80330026 0xc74609815500d1 0x1dc13f80b10002)) (q (w 0x2df2014c0110026 0x2f0c02185ab01da 0x18e4014837d0102 0x23403b80bd0c6e) (w 0x213406088491452 0xac009801d0d66 0x2002c011000a 0x17c70080118046))) (q (q (w 0x13402280028027 0xb4080805d0002 0x141c05d401d8a0e 0xd0c00e40298aaa) (w 0x1e402680291556 0x6f200ec00100be 0x7f43e283d507d6 0x1fc00681cd002e)) (q (w 0x1c7c414807b06e6 0x16ac0188a5d01fa 0x24d425886410c7e 0x7cc002831d137e) (w 0x17c000860b0992 0x210c4058b03154e 0x2104449801d05a6 0x4c35988491452)))) (q (q (q (w 0xa5c14c838c801b 0x162c2c6803f1ac6 0x24d45d080e10962 0x2754006897b137e) (w 0x27fc4498b03003a 0x1acc42188411016 0x367008013000a 0xb454e8aff0131)) (q (w 0x400280c500e2 0x1940e5822a8027 0x273c000803b14de 0x49a00bca311372) (w 0x38414b829905c6 0x20a41b9801712ea 0x224c52e80fd0062 0x1ef45538a2913fe))) (q (q (w 0x12c442188491082 0x16ac00989b90d62 0x24bc44d89cf0c82 0x1400683551462) (w 0x482006c05f0c16 0x29bc1c985a90396 0x5e000803b008e 0x26a006c6350019)) (q (w 0xd0c029401d887e 0x26c43ce8777015e 0x1ac44218a7d154e 0x34000804d0076) (w 0x17544b840298022 0x6b43e38297015a 0x1cdc17785c10796 0x2cc22c835f039a)))))) (q (q (q (q (q (w 0xacc3ce8c991196 0x15642558777047e 0x1eac5148b031362 0x21244058a7d154e) (w 0x4401486b31086 0x4670084eb001a 0x1d6400384790039 0x2406482ef0fae)) (q (w 0x116402a8049039e 0x232c1ad84d10166 0x1e743bb89d5021a 0x418e80830ab2) (w 0x28a43d58aa714fa 0x210c4058b031092 0x26c401180050d62 0x34008860b0002))) (q (q (w 0x2eda003c05f1c02 0x2600680071462 0x1d6465783b90229 0x116402481cf0fae) (w 0x6c53e87ab0f3a 0xef4421835d06b6 0x418e86b11556 0x24006c4ab0ab2)) (q (w 0x17c00383550c16 0xce4756806c800f 0x2aac1a180cb17a2 0x1418c8001009a) (w 0x155405d4009800e 0x262838d8d0012 0x18c0518ead0005 0x1341ba800b028a)))) (q (q (q (w 0x26fc04e89a08007 0x2e002894d126a 0x2c3c55885550212 0x275444988491452) (w 0xc33e86b31082 0x460008009000e 0x2840d88a3709c9 0x16a435380cb014e)) (q (w 0x34d4113816d067e 0xd0c005851b0212 0x2ac402680111556 0x224c4248a29161e) (w 0x21044ea88431016 0x1c001867d0d66 0x28a001c0010012 0x42c004c04b044e))) (q (q (w 0x26c2005c001028a 0x182c0058011801a 0x240e3400b8006 0x260008145001e) (w 0x1442168a5d0235 0x13c5588a291126 0x2e405988491082 0x1aec2d583d30796)) (q (w 0x26fc2ac806b141e 0x253445389d5126a 0x2400280071362 0x17c70080030016) (w 0x22a004c0210007 0x140628a9d0632 0x6d462686508017 0x244054400f9942))))) (q (q (q (q (w 0x29744f58373001e 0x1cc4dc82d30962 0x273c2d580311052 0xc7431a80d10c82) (w 0x182c004800106aa 0x21245148ab1154e 0x304420889313fe 0x210c4058b03109a)) (q (w 0x1c001800b0d62 0x2e0068bb6800f 0xc1aa860b000e 0xf4001c05f0012) (w 0x195c2a38014800f 0x4400180010b7a 0x380402f860b000e 0x17a004c021000f))) (q (q (w 0x2a001c003007a 0xc00383550c16 0x204001c05f0012 0x260008085000f) (w 0x31f414b829900c1 0x12c407e808d13d6 0x2c4009802f002e 0x210444988491452)) (q (w 0x1dc00280870d66 0x2041aa80430b56 0x10c2005c0030012 0xf84077848f0a36) (w 0x28a441780d5182a 0x10c03b86b31092 0x1402080030056 0x2e004800b072a)))) (q (q (q (w 0x23401383f1024d 0x2c325835303f2 0x12c407e8a5d13d6 0x2c40008013005e) (w 0x21c35988411126 0x10c2d58077000a 0xc004808106aa 0xd7a005c0090072)) (q (w 0x320414b806902ba 0xdf40468239075e 0x19c0db86ed16e2 0x4058831d02ea) (w 0x21c53e820f0956 0x362d58355000a 0x9ac3ac855b0031 0x232007c1d10126))) (q (q (w 0x465148c7d018a 0x2c4000831d001d 0x44275884306aa 0x2c03e86b11092) (w 0xc003800900ee 0x320414f853c801f 0x23423c847303aa 0x192406280d513f6)) (q (w 0x1eac40580b1001e 0x27ac00688491452 0x10c1aa84ab0b56 0x1ac4421884d0182) (w 0x1f4003800900ee 0x66a007c0030016 0x192c13540118956 0xbc52e82ad00b6))))))) (q (q (q (w 0x20bc058800f001a 0x224c4248a29161e 0x4442680c11082 0xd5425585ab13d6) (w 0x1f435888430086 0x2403b8005010e 0x2f4001800b000e 0x15c1d7400d8012)) (q (w 0x18e403b80b100d2 0x340008011063a 0xd544218a7d041e 0x21c358884d0182) (w 0x1c0048077000a 0xe001800b00fa 0x4001846b0129 0x2405e800d000e))) (w 0x7a001c0890003 0x1600080250002 0x18d400280010755 0x6))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h32 h44 h48 h50 h52 h54 h58 h59 h61 h63 h64 h81 h97 h111 h112 h114 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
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
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462923 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z976 u28 28) u52 52),(R Z1795 u97 97),(R Z2694 u114 114)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3912,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1186,(R u71 Z1988 71),(R u54 Z2863 54)⟩,⟨⟨Z526,Z3996,Z526,Z526⟩,Z1404,(R Z2220 u123 123),(R u112 Z3307 112)⟩,⟨⟨(R u7 Z701 7),Z4080,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1536 32),(R u112 Z2369 112),Z3521⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3818,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1025 u5 5),Z1837,(R Z2752 u125 125)⟩,⟨⟨(R u65 Z399 65),Z3934,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1246 121),(R u112 Z2051 112),(R u57 Z2927 57)⟩,⟨⟨Z569,Z4018,Z569,Z569⟩,Z1434,Z2263,Z3351⟩,⟨⟨(R u112 Z778 112),(R Z4112 u63 63),(R u112 Z778 112),(R u112 Z778 112)⟩,(R Z1585 u96 96),(R u112 (R Z2484 u111 111) 112),Z3575⟩⟩,⟨⟨⟨Z188,Z3858,Z188,Z188⟩,(R u70 Z1086 70),(R Z1876 u5 5),(R u54 (R u50 Z2771 50) 54)⟩,⟨⟨Z446,Z3955,Z446,Z446⟩,Z1296,(R u121 Z2102 121),Z3097⟩,⟨⟨Z619,Z4038,Z619,Z619⟩,(R Z1480 u125 125),(R Z2299 u61 61),Z3412⟩,⟨⟨(R u50 Z863 50),Z4134,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1693,(R u54 (R u50 Z2547 50) 54),Z3629⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3896,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1130 7),(R u70 Z1940 70),Z2838⟩,⟨⟨Z484,Z3975,Z484,Z484⟩,(R (R Z1346 u28 28) u59 59),Z2165,Z3246⟩,⟨⟨(R u70 Z661 70),Z4060,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1500,Z2346,Z3470⟩,⟨⟨Z921,Z4163,Z921,Z921⟩,Z1746,Z2639,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,(R u1 Z17 1),(R u1 Z17 1)⟩,Z986,Z1803,(R Z2699 u114 114)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3918,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1213 u96 96),(R u71 Z2000 71),Z2891⟩,⟨⟨Z532,Z4005,Z532,Z532⟩,Z1411,Z2251,Z3320⟩,⟨⟨Z709,Z4086,Z709,Z709⟩,Z1545,Z2380,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3824,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1045,Z1844,(R u54 Z2757 54)⟩,⟨⟨(R u65 Z408 65),(R Z3938 u63 63),(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1258 121),(R u57 Z2067 57),(R u121 Z2943 121)⟩,⟨⟨Z577,Z4023,Z577,Z577⟩,(R Z1453 u61 61),(R u112 Z2267 112),Z3373⟩,⟨⟨(R u1 Z800 1),Z4118,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1601 32),Z2488,Z3589⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3862,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1097 70),(R (R Z1900 u69 69) u97 97),Z2812⟩,⟨⟨Z459,Z3959,Z459,Z459⟩,(R Z1317 u122 122),Z2117,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z628 u69 69),Z4044,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1484 32),Z2311,Z3427⟩,⟨⟨(R (R Z896 u81 81) u114 114),Z4138,(R (R Z896 u81 81) u114 114),(R (R Z896 u81 81) u114 114)⟩,(R u50 Z1699 50),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3652⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3900,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1148 71),(R Z1952 u118 118),Z2843⟩,⟨⟨Z501,Z3980,Z501,Z501⟩,Z1351,(R Z2169 u122 122),(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R u70 Z670 70),Z4065,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1514,(R u112 Z2356 112),Z3491⟩,⟨⟨Z933,(R Z4167 u63 63),Z933,Z933⟩,Z1752,(R Z2645 u123 123),Z3713⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3782,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1000,(R (R Z1825 u44 44) u52 52),(R u54 Z2706 54)⟩,⟨⟨Z368,Z3922,Z368,Z368⟩,(R u57 Z1225 57),Z2017,Z2905⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4009,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1421,(R u112 Z2255 112),Z3327⟩,⟨⟨(R u71 Z723 71),Z4102,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1572,(R (R Z2407 u48 48) u63 63),Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1060 6),Z1850,(R u54 Z2761 54)⟩,⟨⟨Z424,Z3944,Z424,Z424⟩,Z1274,(R u57 Z2076 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z590,Z4029,Z590,Z590⟩,Z1457,Z2276,Z3380⟩,⟨⟨Z845,(R Z4122 u63 63),Z845,Z845⟩,(R (R u32 Z1611 32) u64 64),(R u57 (R u50 Z2497 50) 57),Z3611⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3868,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1116 7),(R u54 (R u6 Z1915 6) 54),(R Z2830 u63 63)⟩,⟨⟨Z469,Z3967,Z469,Z469⟩,(R Z1321 u122 122),(R (R Z2138 u44 44) u58 58),(R u54 Z3178 54)⟩,⟨⟨(R u6 Z642 6),Z4049,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1488,(R Z2327 u125 125),Z3439⟩,⟨⟨Z903,Z4155,Z903,Z903⟩,(R u50 Z1707 50),(R (R Z2615 u52 52) u59 59),Z3661⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3904,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1155 71),(R u7 Z1968 7),Z2847⟩,⟨⟨Z507,Z3986,Z507,Z507⟩,Z1365,Z2188,Z3292⟩,⟨⟨(R u70 Z677 70),Z4071,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1526,Z2360,Z3505⟩,⟨(R Z950 u81 81),Z1760,Z2680,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3789,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1004,Z1832,(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3930,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1232 57),(R u112 Z2042 112),(R Z2909 u118 118)⟩,⟨⟨Z559,(R Z4013 u63 63),Z559,Z559⟩,(R Z1426 u96 96),Z2259,Z3335⟩,⟨⟨(R u32 Z745 32),Z4108,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1578,(R u112 Z2477 112),Z3569⟩⟩,⟨⟨⟨Z162,Z3839,Z162,Z162⟩,(R u54 (R u6 Z1073 6) 54),Z1863,(R u54 (R u50 Z2766 50) 54)⟩,⟨⟨Z434,Z3949,Z434,Z434⟩,(R (R Z1291 u28 28) u58 58),(R u57 Z2083 57),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R Z602 u5 5),Z4033,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1468,Z2289,Z3386⟩,⟨⟨(R u50 Z854 50),Z4128,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u1 Z1647 1),(R u57 Z2505 57),Z3616⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3876,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1124 7),(R u54 (R u6 Z1924 6) 54),Z2834⟩,⟨⟨Z477,Z3971,Z477,Z477⟩,Z1336,(R (R Z2143 u44 44) u58 58),(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨(R u6 Z650 6),Z4054,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1494 32),Z2335,Z3446⟩,⟨⟨Z911,Z4159,Z911,Z911⟩,(R (R Z1742 u97 97) u114 114),(R Z2620 u59 59),Z3682⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3908,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u32 Z1172 32),(R u7 Z1976 7),Z2857⟩,⟨⟨Z516,Z3992,Z516,Z516⟩,(R Z1372 u123 123),(R (R Z2195 u44 44) u59 59),(R u112 Z3298 112)⟩,⟨⟨(R u7 Z691 7),Z4075,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1531 u96 96),Z2365,Z3512⟩,⟨Z957,Z1778,Z2690,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3756,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z977 u28 28) u52 52),(R Z1796 u97 97),(R Z2695 u114 114)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3915,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1196,(R u71 Z1991 71),(R u54 Z2875 54)⟩,⟨⟨Z527,Z3998,Z527,Z527⟩,Z1405,(R (R Z2221 u111 111) u123 123),Z3317⟩,⟨⟨(R u7 Z703 7),Z4081,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1537 32),(R u112 Z2371 112),Z3522⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3820,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1027 u5 5),Z1839,(R u54 (R u50 Z2754 50) 54)⟩,⟨⟨(R u65 Z402 65),Z3935,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1249 121),(R u112 Z2054 112),(R u57 Z2928 57)⟩,⟨⟨Z570,Z4020,Z570,Z570⟩,Z1449,Z2264,Z3352⟩,⟨⟨(R Z786 u96 96),Z4113,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1589 32),(R u112 (R Z2485 u111 111) 112),Z3577⟩⟩,⟨⟨⟨Z189,Z3859,Z189,Z189⟩,(R u70 Z1089 70),Z1881,(R u54 Z2777 54)⟩,⟨⟨Z451,Z3956,Z451,Z451⟩,Z1307,(R u121 Z2106 121),Z3098⟩,⟨⟨Z622,Z4039,Z622,Z622⟩,Z1481,(R Z2301 u61 61),Z3415⟩,⟨⟨Z866,Z4135,Z866,Z866⟩,Z1695,(R u54 (R u50 Z2548 50) 54),Z3632⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3897,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1139 71),(R u70 Z1944 70),Z2839⟩,⟨⟨Z490,Z3976,Z490,Z490⟩,(R (R Z1347 u28 28) u59 59),(R Z2166 u122 122),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4061,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1506,Z2348,Z3471⟩,⟨⟨Z924,(R Z4164 u63 63),Z924,Z924⟩,Z1748,(R Z2641 u123 123),Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3776,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z988,(R (R Z1820 u44 44) u52 52),Z2700⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3919,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1216,(R u71 Z2003 71),Z2902⟩,⟨⟨Z538,Z4006,Z538,Z538⟩,Z1415,Z2252,Z3321⟩,⟨⟨(R u71 Z714 71),Z4087,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1546,Z2393,Z3548⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3825,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1051 u69 69) u81 81),Z1847,(R u54 (R u50 Z2758 50) 54)⟩,⟨⟨(R u65 Z411 65),Z3940,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1261 121),(R u57 Z2070 57),(R u121 Z2944 121)⟩,⟨⟨Z578,Z4026,Z578,Z578⟩,(R Z1454 u61 61),(R u112 Z2268 112),Z3375⟩,⟨⟨(R u1 Z804 1),Z4119,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 (R Z1608 u28 28) 32),(R u57 (R u50 Z2490 50) 57),Z3591⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3863,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1100 70),(R (R Z1901 u69 69) u97 97),Z2813⟩,⟨⟨Z463,Z3960,Z463,Z463⟩,(R Z1318 u122 122),Z2124,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u6 Z635 6),Z4046,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1485 32),(R (R Z2323 u111 111) u125 125),Z3433⟩,⟨⟨Z898,(R Z4139 u63 63),Z898,Z898⟩,(R u50 Z1701 50),Z2594,Z3653⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3901,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1150 71),Z1958,Z2844⟩,⟨⟨Z503,Z3982,Z503,Z503⟩,Z1353,Z2170,(R (R Z3262 u111 111) u123 123)⟩,⟨⟨(R u70 Z673 70),Z4066,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1516,(R u112 Z2357 112),Z3498⟩,⟨Z942,Z1754,(R Z2646 u123 123),Z3715⟩⟩⟩,⟨⟨⟨⟨Z35,Z3783,Z35,Z35⟩,Z1001,Z1828,(R Z2726 u61 61)⟩,⟨⟨(R u1 Z370 1),Z3927,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1226 57),Z2023,(R Z2906 u118 118)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4010,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R Z1422 u96 96),(R u112 Z2256 112),Z3328⟩,⟨⟨(R u71 Z726 71),Z4103,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1573,(R u112 Z2472 112),Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3833,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1063 6),Z1851,(R u54 Z2762 54)⟩,⟨⟨Z425,Z3946,Z425,Z425⟩,Z1275,(R u57 Z2078 57),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z596,Z4030,Z596,Z596⟩,Z1460,Z2280,Z3382⟩,⟨⟨Z847,Z4123,Z847,Z847⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u57 Z2499 57),Z3613⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3873,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1118 7),(R u6 Z1918 6),(R Z2831 u63 63)⟩,⟨⟨Z472,Z3968,Z472,Z472⟩,Z1322,(R (R Z2140 u44 44) u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u6 Z644 6),Z4051,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1490,(R (R Z2328 u111 111) u125 125),Z3441⟩,⟨⟨Z905,Z4156,Z905,Z905⟩,(R u50 Z1710 50),(R (R Z2616 u52 52) u59 59),Z3663⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3905,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1156 71),(R u7 Z1971 7),Z2849⟩,⟨⟨Z510,Z3987,Z510,Z510⟩,Z1369,(R (R Z2191 u44 44) u59 59),(R u112 Z3293 112)⟩,⟨⟨(R u70 Z679 70),Z4072,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1528 u96 96),Z2361,Z3508⟩,⟨Z951,Z1763,Z2681,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3792,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1013,Z1833,(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u1 Z385 1),Z3931,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1234 57),Z2043,Z2910⟩,⟨⟨Z564,(R Z4014 u63 63),Z564,Z564⟩,(R Z1427 u96 96),(R u112 Z2260 112),Z3337⟩,⟨⟨(R u32 Z751 32),Z4109,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1579,(R u112 Z2478 112),Z3570⟩⟩,⟨⟨⟨Z163,Z3840,Z163,Z163⟩,(R u6 Z1074 6),Z1869,(R u54 Z2767 54)⟩,⟨⟨Z437,Z3950,Z437,Z437⟩,(R (R Z1292 u28 28) u58 58),(R u121 Z2093 121),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z610,Z4034,Z610,Z610⟩,(R Z1476 u125 125),Z2294,Z3388⟩,⟨⟨Z856,Z4129,Z856,Z856⟩,(R u1 Z1650 1),(R u57 Z2506 57),Z3619⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3879,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1126 7),(R u54 (R u6 Z1925 6) 54),Z2835⟩,⟨⟨Z478,Z3972,Z478,Z478⟩,Z1339,Z2156,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u6 Z651 6),Z4057,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1496 32),Z2336,Z3458⟩,⟨⟨Z913,Z4160,Z913,Z913⟩,(R (R Z1743 u97 97) u114 114),Z2623,Z3689⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3909,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u32 Z1174 32),(R u7 Z1977 7),Z2858⟩,⟨⟨Z519,Z3993,Z519,Z519⟩,(R Z1373 u123 123),Z2211,Z3301⟩,⟨⟨(R u7 Z694 7),(R Z4076 u63 63),(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1533 u96 96),(R u112 Z2366 112),Z3514⟩,⟨Z963,Z1780,Z2691,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3757,(R u1 Z15 1),(R u1 Z15 1)⟩,Z981,(R Z1798 u97 97),(R Z2696 u114 114)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3916,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1202,(R u71 Z1994 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z528,Z4003,Z528,Z528⟩,Z1409,(R (R Z2222 u111 111) u123 123),Z3318⟩,⟨⟨(R u7 Z704 7),Z4084,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1539 32),Z2372,Z3524⟩⟩,⟨⟨⟨Z88,Z3821,Z88,Z88⟩,Z1034,Z1841,(R u54 Z2755 54)⟩,⟨⟨(R u65 Z403 65),Z3936,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1252 121),Z2060,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z574,Z4021,Z574,Z574⟩,(R Z1450 u61 61),Z2265,Z3353⟩,⟨⟨(R u1 Z795 1),Z4114,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1590 32),(R u112 (R Z2486 u111 111) 112),Z3578⟩⟩,⟨⟨⟨Z190,Z3860,Z190,Z190⟩,(R u70 Z1091 70),Z1886,Z2806⟩,⟨⟨Z454,Z3957,Z454,Z454⟩,Z1309,(R u121 Z2109 121),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z625,Z4042,Z625,Z625⟩,(R u32 Z1482 32),(R Z2302 u61 61),Z3417⟩,⟨⟨Z882,Z4136,Z882,Z882⟩,(R u50 Z1696 50),(R u50 Z2551 50),Z3635⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3898,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1142 71),(R u70 Z1946 70),Z2840⟩,⟨⟨Z493,(R Z3977 u63 63),Z493,Z493⟩,(R Z1348 u59 59),(R Z2167 u122 122),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u70 Z667 70),(R Z4062 u63 63),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1512,(R Z2351 u48 48),Z3472⟩,⟨⟨Z929,Z4165,Z929,Z929⟩,Z1749,(R Z2642 u123 123),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R u65 Z21 65),(R u65 Z21 65)⟩,Z994,(R (R Z1823 u44 44) u52 52),(R u54 Z2703 54)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3920,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1220 57),(R Z2005 u111 111),Z2903⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4007,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1416,Z2253,Z3323⟩,⟨⟨(R u71 Z717 71),Z4088,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1560 u63 63),Z2395,Z3553⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3827,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1053 u69 69) u81 81),Z1848,(R u54 (R u50 Z2759 50) 54)⟩,⟨⟨Z417,Z3941,Z417,Z417⟩,(R Z1263 u81 81),(R u57 Z2072 57),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z579,Z4027,Z579,Z579⟩,Z1455,Z2269,Z3376⟩,⟨⟨(R u1 Z806 1),Z4120,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u57 (R u50 Z2493 50) 57),Z3593⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3864,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1105 u118 118),Z1905,Z2818⟩,⟨⟨Z466,Z3961,Z466,Z466⟩,(R Z1319 u122 122),Z2126,(R Z3103 u123 123)⟩,⟨⟨(R u6 Z638 6),(R Z4047 u63 63),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1486,(R (R Z2325 u111 111) u125 125),Z3436⟩,⟨⟨Z900,Z4153,Z900,Z900⟩,Z1704,Z2610,Z3656⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3902,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1152 71),(R u7 Z1965 7),Z2845⟩,⟨⟨Z504,Z3983,Z504,Z504⟩,Z1354,Z2181,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u70 Z674 70),Z4067,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1517,(R u112 Z2358 112),Z3500⟩,⟨(R Z945 u81 81),Z1757,Z2678,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3784,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1002,Z1829,Z2738⟩,⟨⟨(R u1 Z373 1),Z3928,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1229 57),(R Z2033 u48 48),(R Z2907 u118 118)⟩,⟨⟨Z556,Z4011,Z556,Z556⟩,(R Z1423 u96 96),Z2257,Z3331⟩,⟨⟨(R u71 Z729 71),Z4104,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1575,(R u112 Z2473 112),Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3835,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u54 (R u6 Z1067 6) 54),Z1852,(R u54 (R u50 Z2764 50) 54)⟩,⟨⟨Z431,Z3947,Z431,Z431⟩,Z1277,(R u57 Z2080 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z599,(R Z4031 u63 63),Z599,Z599⟩,Z1462,Z2283,Z3384⟩,⟨⟨(R u50 Z849 50),Z4126,(R u50 Z849 50),(R u50 Z849 50)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u57 Z2502 57),Z3614⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3874,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1120 7),(R u6 Z1920 6),(R Z2832 u63 63)⟩,⟨⟨Z473,Z3969,Z473,Z473⟩,Z1333,(R (R Z2141 u44 44) u58 58),Z3200⟩,⟨⟨(R u6 Z647 6),Z4052,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1492 32),Z2329,Z3443⟩,⟨⟨Z907,(R Z4157 u63 63),Z907,Z907⟩,Z1715,(R (R Z2618 u52 52) u59 59),Z3665⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3906,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1163,(R u7 Z1973 7),Z2850⟩,⟨⟨Z512,Z3988,Z512,Z512⟩,(R Z1370 u123 123),(R (R Z2193 u44 44) u59 59),Z3295⟩,⟨⟨Z686,Z4073,Z686,Z686⟩,(R Z1529 u96 96),Z2362,Z3509⟩,⟨Z952,Z1768,Z2682,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3803,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1019,Z1834,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z391,Z3932,Z391,Z391⟩,(R u57 Z1235 57),(R u112 Z2045 112),(R Z2911 u118 118)⟩,⟨⟨Z565,Z4016,Z565,Z565⟩,Z1428,(R u112 Z2261 112),Z3339⟩,⟨⟨(R Z761 u48 48),Z4110,(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1581 u96 96),(R u112 (R Z2482 u111 111) 112),Z3572⟩⟩,⟨⟨⟨Z164,Z3841,Z164,Z164⟩,(R u54 (R u6 Z1076 6) 54),(R Z1874 u5 5),(R u54 Z2768 54)⟩,⟨⟨Z440,Z3951,Z440,Z440⟩,(R (R Z1293 u28 28) u58 58),(R u121 Z2096 121),Z3095⟩,⟨⟨Z616,Z4036,Z616,Z616⟩,(R Z1477 u125 125),(R Z2297 u61 61),Z3390⟩,⟨⟨(R u50 Z858 50),Z4130,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u1 Z1653 1),(R u121 Z2525 121),Z3620⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3881,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1127 7),(R u70 Z1935 70),Z2836⟩,⟨⟨Z480,Z3973,Z480,Z480⟩,(R (R Z1344 u28 28) u59 59),Z2161,(R (R Z3208 u118 118) u125 125)⟩,⟨⟨(R u6 Z653 6),Z4058,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1497 32),Z2337,Z3467⟩,⟨⟨Z916,(R Z4161 u63 63),Z916,Z916⟩,(R (R Z1744 u97 97) u114 114),Z2626,Z3690⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3910,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u32 Z1178 32),(R u7 Z1978 7),Z2859⟩,⟨⟨Z521,Z3994,Z521,Z521⟩,(R Z1374 u123 123),(R (R Z2217 u111 111) u123 123),(R u112 Z3302 112)⟩,⟨⟨(R u7 Z695 7),Z4078,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1534,(R u112 Z2367 112),Z3515⟩,⟨(R (R Z973 u28 28) u52 52),Z1789,Z2692,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,Z983,Z1799,(R Z2697 u114 114)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3917,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1210 u96 96),(R u71 Z1997 71),Z2890⟩,⟨⟨Z529,Z4004,Z529,Z529⟩,Z1410,(R u112 Z2250 112),Z3319⟩,⟨⟨(R u7 Z706 7),Z4085,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1540 32),Z2374,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1039,Z1842,(R u54 Z2756 54)⟩,⟨⟨(R u65 Z405 65),(R Z3937 u63 63),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1255 121),Z2064,(R u121 Z2942 121)⟩,⟨⟨Z575,Z4022,Z575,Z575⟩,(R Z1451 u61 61),(R u112 Z2266 112),Z3372⟩,⟨⟨(R u1 Z798 1),Z4117,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1595 32),(R u112 Z2487 112),Z3579⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3861,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1095 70),Z1892,Z2807⟩,⟨⟨Z457,Z3958,Z457,Z457⟩,Z1316,(R Z2112 u97 97),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z627 u69 69),Z4043,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1483 32),Z2307,Z3422⟩,⟨⟨(R (R Z894 u81 81) u114 114),Z4137,(R (R Z894 u81 81) u114 114),(R (R Z894 u81 81) u114 114)⟩,Z1698,(R u54 (R u50 Z2560 50) 54),Z3645⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3899,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1144 71),(R u70 Z1949 70),Z2841⟩,⟨⟨Z496,(R Z3978 u63 63),Z496,Z496⟩,Z1349,(R Z2168 u122 122),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨(R u70 Z668 70),Z4063,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1513,(R Z2353 u48 48),Z3488⟩,⟨⟨Z931,(R Z4166 u63 63),Z931,Z931⟩,Z1751,(R Z2644 u123 123),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,Z998,(R (R Z1824 u44 44) u52 52),(R u54 Z2704 54)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3921,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1223 57),Z2011,Z2904⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4008,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1417,(R u112 Z2254 112),Z3325⟩,⟨⟨(R u71 Z720 71),(R Z4089 u63 63),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1571,(R (R Z2406 u48 48) u63 63),Z3559⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3829,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1057,Z1849,(R u54 (R u50 Z2760 50) 54)⟩,⟨⟨Z421,Z3942,Z421,Z421⟩,Z1269,(R u57 Z2074 57),Z3052⟩,⟨⟨Z580,Z4028,Z580,Z580⟩,Z1456,Z2273,Z3378⟩,⟨⟨(R u1 Z808 1),Z4121,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u57 (R u50 Z2496 50) 57),Z3602⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3866,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1113 7),(R u6 Z1912 6),Z2819⟩,⟨⟨Z468,Z3962,Z468,Z468⟩,(R Z1320 u122 122),Z2135,Z3158⟩,⟨⟨(R u6 Z641 6),Z4048,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1487,(R (R Z2326 u111 111) u125 125),Z3437⟩,⟨⟨Z902,Z4154,Z902,Z902⟩,(R u50 Z1705 50),Z2613,Z3658⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3903,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1153 71),(R u7 Z1967 7),Z2846⟩,⟨⟨Z506,Z3984,Z506,Z506⟩,Z1360,Z2185,Z3291⟩,⟨⟨(R u70 Z676 70),Z4068,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1525,(R u112 Z2359 112),Z3501⟩,⟨(R Z947 u81 81),Z1758,Z2679,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3786,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1003,Z1831,Z2745⟩,⟨⟨(R u1 Z376 1),Z3929,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1231 57),(R Z2035 u48 48),(R Z2908 u118 118)⟩,⟨⟨Z557,Z4012,Z557,Z557⟩,(R Z1424 u96 96),Z2258,Z3333⟩,⟨⟨Z739,Z4107,Z739,Z739⟩,Z1576,(R u112 Z2475 112),Z3568⟩⟩,⟨⟨⟨Z161,Z3837,Z161,Z161⟩,(R u6 Z1069 6),Z1860,(R u54 (R u50 Z2765 50) 54)⟩,⟨⟨Z433,Z3948,Z433,Z433⟩,Z1286,(R u57 Z2081 57),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z601 u5 5),Z4032,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1466,Z2285,Z3385⟩,⟨⟨Z850,Z4127,Z850,Z850⟩,(R u1 Z1644 1),(R u57 Z2503 57),Z3615⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3875,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1122 7),(R u54 (R u6 Z1921 6) 54),Z2833⟩,⟨⟨Z474,Z3970,Z474,Z474⟩,Z1334,(R Z2142 u58 58),(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨(R u6 Z648 6),Z4053,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1493 32),Z2334,Z3445⟩,⟨⟨Z909,Z4158,Z909,Z909⟩,Z1730,(R (R Z2619 u52 52) u59 59),Z3670⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3907,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 Z1168 32),(R u7 Z1974 7),Z2855⟩,⟨⟨Z513,Z3991,Z513,Z513⟩,(R Z1371 u123 123),(R (R Z2194 u44 44) u59 59),(R u112 Z3296 112)⟩,⟨⟨(R u7 Z688 7),Z4074,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1530 u96 96),Z2363,Z3510⟩,⟨Z954,Z1777,Z2683,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3817,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1022,Z1835,(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3933,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1237,(R u112 Z2048 112),(R u57 Z2926 57)⟩,⟨⟨Z566,Z4017,Z566,Z566⟩,Z1433,(R u112 Z2262 112),Z3341⟩,⟨⟨(R u112 Z772 112),Z4111,(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1584 u96 96),(R u112 (R Z2483 u111 111) 112),Z3574⟩⟩,⟨⟨⟨Z187,Z3854,Z187,Z187⟩,(R u54 (R u6 Z1077 6) 54),(R Z1875 u5 5),(R u54 (R u50 Z2770 50) 54)⟩,⟨⟨Z442,Z3952,Z442,Z442⟩,(R (R Z1295 u28 28) u58 58),(R u121 Z2100 121),Z3096⟩,⟨⟨Z618,Z4037,Z618,Z618⟩,(R Z1479 u125 125),Z2298,Z3401⟩,⟨⟨(R u50 Z860 50),(R Z4131 u63 63),(R u50 Z860 50),(R u50 Z860 50)⟩,Z1661,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3623⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3895,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1129 7),(R u70 Z1938 70),Z2837⟩,⟨⟨Z481,Z3974,Z481,Z481⟩,(R (R Z1345 u28 28) u59 59),(R Z2164 u122 122),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨Z656,Z4059,Z656,Z656⟩,Z1499,Z2339,Z3469⟩,⟨⟨Z919,Z4162,Z919,Z919⟩,(R Z1745 u114 114),Z2627,Z3696⟩⟩,⟨⟨⟨Z315,Z3911,Z315,Z315⟩,(R u32 Z1181 32),Z1979,(R u54 Z2862 54)⟩,⟨⟨Z522,Z3995,Z522,Z522⟩,Z1403,(R (R Z2219 u111 111) u123 123),(R u112 Z3304 112)⟩,⟨⟨(R u7 Z697 7),Z4079,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1535 32),(R u112 Z2368 112),Z3517⟩,⟨(R (R Z975 u28 28) u52 52),(R Z1794 u97 97),Z2693,Z3749⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
