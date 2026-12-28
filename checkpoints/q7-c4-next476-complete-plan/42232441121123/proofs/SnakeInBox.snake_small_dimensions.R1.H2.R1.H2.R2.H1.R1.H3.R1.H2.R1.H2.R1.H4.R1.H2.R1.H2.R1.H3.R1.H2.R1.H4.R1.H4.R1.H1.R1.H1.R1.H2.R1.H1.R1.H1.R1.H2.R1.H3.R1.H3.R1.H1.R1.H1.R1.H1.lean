import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s2440986 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138550948364346) (lf 286739) (lf 286739)) (lf 12685025453) (lf 132505178595533) (lf 139104060407996)) (node (lf 47832447049751) (lf 104465954168982) (lf 139103053717661) (lf 3522841)) (node (lf 12684894365) (lf 4228341815) (lf 13355938164705535279146) (lf 3293515)) (node (lf 10846928735012546469922) (lf 118211393151171) (lf 132507192058031) (lf 3424633))) (node (node (node (lf 147339658756124) (lf 136353669906516) (lf 147339658756124) (lf 147339658756124)) (lf 91277957943850287122169894) (lf 186922681647172) (lf 141304291885304)) (node (lf 963870386419859607) (lf 16711622839) (lf 69825364451415) (lf 3408169)) (node (lf 6375858207) (lf 105015911309487) (lf 7315742797) (lf 3473751)) (node (lf 10920724719606218145828) (lf 129207314784459) (lf 1657386792662171696) (lf 3408255))) (node (node (node (lf 1812127763) (lf 128658296356966) (lf 1812127763) (lf 1812127763)) (lf 7583703081) (lf 1540282755446358038) (lf 3514795)) (node (lf 32437673631771) (lf 94902964506261946789871642) (lf 1925315) (lf 3408183)) (node (lf 1335331) (lf 4094042145) (lf 139104396091597) (lf 3424613)) (node (lf 1400875) (lf 13758980293) (lf 9445818464106941382832) (lf 138548666662936))) (node (node (lf 117108257235091) (lf 12617973924) (lf 52232909905995) (lf 3293455)) (node (lf 981871590655615122) (lf 4094124061) (lf 16040911015) (lf 3522881)) (node (lf 3020234789) (lf 1630403) (lf 69826572574767) (lf 3342703)) (node (lf 1417261) (lf 6375989323) (lf 140754200363192) (lf 116560447045686)))) (node (node (node (node (lf 1335443) (lf 1785946) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 16107839692) (lf 210015244632126)) (node (lf 87421443301523) (lf 3825655849) (lf 1135028616763637916) (lf 3277083)) (node (lf 14832607389) (lf 4228309039) (lf 15906726059) (lf 3244369)) (node (lf 100617059377319) (lf 126457663250626) (lf 140203773485263) (lf 3539321))) (node (node (node (lf 13691617436) (lf 126458199326806) (lf 13691617436) (lf 13691617436)) (lf 11745452199) (lf 121510599237781) (lf 3162371)) (node (lf 10330428900450345598996) (lf 12416524441) (lf 69825364418639) (lf 3195179)) (node (lf 10671579287) (lf 140200551866527) (lf 7584194637) (lf 3391835)) (node (lf 128104447402149) (lf 981897982156300482) (lf 141303419363561) (lf 3539327))) (node (node (node (lf 82814444134824463330082835) (lf 139653412798566) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318457409704) (lf 14497276102) (lf 3211529)) (node (lf 50031738707987) (lf 11584834533905444192282) (lf 23891640356) (lf 3522871)) (node (lf 2886000675) (lf 1441185969377509408) (lf 1080994218401956012) (lf 3408231)) (node (lf 10994520702001000833058) (lf 14832771277) (lf 2039929) (lf 1376296))) (node (node (lf 10537345173) (lf 103366442385556) (lf 1558295504352788506) (lf 3195157)) (node (lf 1286173) (lf 8389107757) (lf 136905372803303) (lf 3227973)) (node (lf 11611185315) (lf 5167947843) (lf 69826438324303) (lf 3457393)) (node (lf 3288703013) (lf 7449862223) (lf 25502392428) (lf 128655075131446)))) (node (node (node (node (lf 1122313) (lf 2031736) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 5704933395) (lf 17181958382)) (node (lf 118208171548823) (lf 66524279136297) (lf 8523604059) (lf 3195173)) (node (lf 2214846487) (lf 8523341855) (lf 15772246187) (lf 3391829)) (node (lf 127005875298467) (lf 58829979639883) (lf 9372026984762366017742) (lf 3391869))) (node (node (node (lf 1433759) (lf 138552827412566) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 118761551593620) (lf 3227907)) (node (lf 119307280507029) (lf 1116994424628641944) (lf 23623090256) (lf 3457325)) (node (lf 2214846489) (lf 1144019321196232862) (lf 8389501005) (lf 3375457)) (node (lf 128104447385737) (lf 1679437) (lf 141303419347121) (lf 1245208))) (node (node (node (lf 84672462880915) (lf 139653681234026) (lf 84672462880915) (lf 84672462880915)) (lf 3691405347) (lf 119311441764505) (lf 3244301)) (node (lf 102814874558611) (lf 105015911211163) (lf 61029808136231) (lf 3522875)) (node (lf 11476967587) (lf 5570601027) (lf 62129856929895) (lf 3391851)) (node (lf 102815948431523) (lf 15906611405) (lf 25233924152) (lf 126455112319016))) (node (node (lf 954848893111279762) (lf 11437260579666835947542) (lf 120960977551514) (lf 3162391)) (node (lf 2214830101) (lf 12685107357) (lf 136355549880550) (lf 3211591)) (node (lf 30239321546787) (lf 117111747289283) (lf 110620845065368920025317422) (lf 3391859)) (node (lf 7315234853) (lf 16040714443) (lf 208915598770236) (lf 139650191573046)))) (node (node (node (node (lf 1376393) (lf 119860995244116) (lf 1376393) (lf 1376393)) (lf 4228243499) (lf 6107586627) (lf 141304359002361)) (node (lf 118209782145171) (lf 8120639513) (lf 6376054815) (lf 3211559)) (node (lf 4228112411) (lf 69823216705583) (lf 68727060930667) (lf 3539285)) (node (lf 1035927981531652258) (lf 12175328519692063703115) (lf 1974385) (lf 3506557))) (node (node (node (lf 1204243) (lf 131956025983066) (lf 1204243) (lf 1204243)) (lf 3288719401) (lf 52232641470487) (lf 3350935)) (node (lf 7969822186296669536392) (lf 33539064487979) (lf 23622975520) (lf 3309873)) (node (lf 270365) (lf 4228358177) (lf 132507057873101) (lf 3514795)) (node (lf 8560081976655523119240) (lf 5436448837) (lf 9445818464107210014928) (lf 126454038577176))) (node (node (node (lf 46731190542357) (lf 138555109113976) (lf 46731190542357) (lf 46731190542357)) (lf 11289668611578869858322) (lf 119311374647448) (lf 3162383)) (node (lf 120407194820755) (lf 103366643761306) (lf 1612349146650951718) (lf 3408193)) (node (lf 1400995) (lf 13356277955) (lf 69826572574823) (lf 3342701)) (node (lf 129205167055019) (lf 5436465223) (lf 141303956185273) (lf 138549740404776))) (node (node (lf 30238650343447) (lf 105015777091735) (lf 121510733455517) (lf 3326231)) (node (lf 10537361557) (lf 16980091053) (lf 1925227) (lf 3162443)) (node (lf 56628540153895) (lf 56630687883331) (lf 132507192090831) (lf 3539315)) (node (lf 11611234469) (lf 5436465229) (lf 139104127525053) (lf 126456320278586))))) (node (node (node (node (node (lf 548883) (lf 139650460008506) (lf 548883) (lf 548883)) (lf 15906250925) (lf 14027440332) (lf 2089087)) (node (lf 10256632915856673923090) (lf 101167352037526) (lf 1135028616763703500) (lf 3162395)) (node (lf 14832378013) (lf 4228341807) (lf 1630362445917274154) (lf 3342667)) (node (lf 10847144912193109418018) (lf 127008023044291) (lf 140203907735759) (lf 3449251))) (node (node (node (lf 1417373) (lf 138552693194836) (lf 1417373) (lf 1417373)) (lf 11879702699) (lf 186922681647124) (lf 141304291885296)) (node (lf 963870386419851410) (lf 101717107875993) (lf 52232909938719) (lf 3424553)) (node (lf 10805829787) (lf 105015911309471) (lf 7315742765) (lf 3490135)) (node (lf 10920724719606218145800) (lf 120410416439491) (lf 13577312605488510795824) (lf 3441023))) (node (node (node (lf 3422740499) (lf 131956831289446) (lf 3422740499) (lf 3422740499)) (lf 11216124826914795126824) (lf 1540278906820018198) (lf 3547567)) (node (lf 32437539397651) (lf 11584834534455804051498) (lf 1925283) (lf 3424567)) (node (lf 2617548835) (lf 1441185969646010416) (lf 139104396091565) (lf 3457381)) (node (lf 58827831877675) (lf 14832738507) (lf 9445818463007429755056) (lf 139648178307096))) (node (node (lf 10537312403) (lf 12617973908) (lf 1558297154224275530) (lf 3326223)) (node (lf 981886983952629915) (lf 8389107771) (lf 15503777959) (lf 3547567)) (node (lf 1315075283132653602) (lf 1663171) (lf 69826438324327) (lf 3375473)) (node (lf 3288703019) (lf 7449731147) (lf 140754200232120) (lf 117659958689846)))) (node (node (node (node (lf 1597587) (lf 1884262) (lf 1597587) (lf 1597587)) (lf 8707709976289488486564) (lf 5839167571) (lf 210015244501054)) (node (lf 100615582834835) (lf 3825655833) (lf 1135028616360984732) (lf 3391773)) (node (lf 8117414157133615939732) (lf 4228309023) (lf 16040943819) (lf 3260753)) (node (lf 127005338443943) (lf 126458200121538) (lf 140203773485231) (lf 3187075))) (node (node (node (lf 647199) (lf 128657222615126) (lf 647199) (lf 647199)) (lf 12819226795) (lf 119311307415701) (lf 3187075)) (node (lf 10330428900450345598984) (lf 16711622825) (lf 69825364418591) (lf 3244331)) (node (lf 12819095707) (lf 140200551833775) (lf 7584194605) (lf 3490139)) (node (lf 101716705222821) (lf 1053955576194228418) (lf 141303419363505) (lf 92369177608216))) (node (node (node (lf 10134659219) (lf 131957099724906) (lf 10134659219) (lf 10134659219)) (lf 131953275027628) (lf 14497276054) (lf 3227913)) (node (lf 10404224882845128286226) (lf 105016045559979) (lf 23891312676) (lf 3359035)) (node (lf 3422871587) (lf 1441184869865881632) (lf 1135037413930401964) (lf 3424615)) (node (lf 10994736874783114616866) (lf 15906513101) (lf 3080313) (lf 116559507521576))) (node (node (lf 117108525703317) (lf 1499191) (lf 121510733373595) (lf 3227925)) (node (lf 2214830107) (lf 8389107741) (lf 132506789404841) (lf 3293509)) (node (lf 11611218085) (lf 5704818755) (lf 69826438324271) (lf 3482023)) (node (lf 4094042157) (lf 14027448523) (lf 208915598770236) (lf 131953610063926)))) (node (node (node (node (lf 17716936713) (lf 2064508) (lf 17716936713) (lf 17716936713)) (lf 4228259887) (lf 6107619411) (lf 140754603065534)) (node (lf 118209782161559) (lf 66524279136281) (lf 6376087583) (lf 3227941)) (node (lf 4228128799) (lf 34638576148527) (lf 1071986469458493610) (lf 3424597)) (node (lf 127005875364007) (lf 58829979607107) (lf 9372026984762366017710) (lf 3416479))) (node (node (node (lf 1695903) (lf 139652339056726) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 120960574849172) (lf 3260675)) (node (lf 119307280507017) (lf 1531963) (lf 23623090208) (lf 3457327)) (node (lf 270367) (lf 1144019320927797406) (lf 8389500973) (lf 3408225)) (node (lf 128105521225897) (lf 5436448843) (lf 141303419314385) (lf 116558433779736))) (node (node (node (lf 1220629) (lf 136355548954736) (lf 1220629) (lf 1220629)) (lf 3691405331) (lf 136903762043033) (lf 3260685)) (node (lf 120407060603027) (lf 104466222637226) (lf 196819964190790) (lf 3277117)) (node (lf 1351843) (lf 5033746499) (lf 69826572574827) (lf 3441003)) (node (lf 129204227498147) (lf 8707854109071898132676) (lf 25233924152) (lf 128654135607336))) (node (node (lf 1237015) (lf 11437233557518980268054) (lf 14698496154) (lf 3211543)) (node (lf 4093911069) (lf 16980091067) (lf 131957033582760) (lf 3227975)) (node (lf 56627600613411) (lf 13691822274) (lf 110621361578709332567638062) (lf 3424627)) (node (lf 7315365933) (lf 16040714439) (lf 141304224653533) (lf 1523770)))) (node (node (node (node (lf 368669) (lf 126458065109076) (lf 368669) (lf 368669)) (lf 4228243495) (lf 6107586579) (lf 141304359002353)) (node (lf 118209782210711) (lf 66524279021593) (lf 8523604047) (lf 3227943)) (node (lf 6375596059) (lf 69823216705567) (lf 62129722712141) (lf 3359063)) (node (lf 1384489) (lf 120410416455883) (lf 62129856946257) (lf 3539325))) (node (node (node (lf 1543675923) (lf 136354072559706) (lf 1543675923) (lf 1543675923)) (lf 7583703087) (lf 47834326425623) (lf 3416479)) (node (lf 7969822190145161576584) (lf 33539064487963) (lf 1925351) (lf 3227955)) (node (lf 270361) (lf 4228325425) (lf 132507057873069) (lf 3539297)) (node (lf 8560118005452542083208) (lf 7315529805) (lf 9445818464107210014896) (lf 128653061865496))) (node (node (node (lf 1243008891927830546) (lf 139654620758136) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 12685090965) (lf 136354006220952) (lf 3211535)) (node (lf 120409073901723) (lf 104466155389082) (lf 15638257863) (lf 3440961)) (node (lf 1351717) (lf 13624713411) (lf 62129856897103) (lf 3244399)) (node (lf 129205167022243) (lf 6376005711) (lf 141303956054201) (lf 139649252048936))) (node (node (lf 47830836387863) (lf 101717107859607) (lf 139103053766861) (lf 3408153)) (node (lf 12684861595) (lf 16980091037) (lf 61030211084363) (lf 3195211)) (node (lf 56628003266595) (lf 56630687948871) (lf 132507192090799) (lf 3252619)) (node (lf 12684992683) (lf 7583965263) (lf 140754468831452) (lf 128655343566906))))) (node (node (node (node (node (lf 548899) (lf 1736788) (lf 548899) (lf 548899)) (lf 12684992677) (lf 131955422773452) (lf 69826438225983)) (node (lf 10256777031044749778962) (lf 104465886920854) (lf 995415378645057692) (lf 3195163)) (node (lf 12684861589) (lf 4228341791) (lf 1630363545428901930) (lf 3178833)) (node (lf 100616656707747) (lf 127008023109831) (lf 140203907735727) (lf 3473785))) (node (node (node (lf 1679517) (lf 139652204838996) (lf 1679517) (lf 1679517)) (lf 12819243183) (lf 186922681532436) (lf 141304291852528)) (node (lf 1253401) (lf 136901614297257) (lf 69825364451407) (lf 3457321)) (node (lf 10805829783) (lf 140200551866551) (lf 68726792478797) (lf 3539287)) (node (lf 10920724719606218129416) (lf 129207314800843) (lf 1657386792661942320) (lf 3473791))) (node (node (node (lf 5570224147) (lf 136354877866086) (lf 5570224147) (lf 5570224147)) (lf 132503030849705) (lf 1540282755446259734) (lf 3383707)) (node (lf 50031738724379) (lf 11584834534455804051482) (lf 128658297077922) (lf 3473719)) (node (lf 2885984291) (lf 1441185969646010400) (lf 1135039063399416012) (lf 3506533)) (node (lf 58827831894059) (lf 15906480331) (lf 679987) (lf 100066832859176))) (node (node (lf 117108525670547) (lf 12349374612) (lf 1558297154224275482) (lf 3522835)) (node (lf 981886983818403986) (lf 68723570860077) (lf 131407143297191) (lf 3490115)) (node (lf 95119098552483) (lf 1613893) (lf 61030076833871) (lf 3408241)) (node (lf 3020251173) (lf 6375989319) (lf 136904768684216) (lf 119858981978166)))) (node (node (node (node (lf 1597603) (lf 1917034) (lf 1597603) (lf 1597603)) (lf 1433647) (lf 6107603027) (lf 1720444884026638398)) (node (lf 118207768879251) (lf 8120639543) (lf 6376087639) (lf 3490077)) (node (lf 1302559) (lf 8523341879) (lf 16040943787) (lf 3342673)) (node (lf 127005875314855) (lf 1663051) (lf 140203773452495) (lf 3219847))) (node (node (node (lf 647215) (lf 131955757547606) (lf 647215) (lf 647215)) (lf 16040452267) (lf 120960776315076) (lf 3195139)) (node (lf 84122774184073) (lf 16711622809) (lf 105785658223678075989245982) (lf 3260715)) (node (lf 12819095703) (lf 140200551833759) (lf 68727060930637) (lf 3318163)) (node (lf 128104984289445) (lf 1053962173263995074) (lf 141303419347177) (lf 100065759117336))) (node (node (node (lf 10403094675) (lf 136355146301546) (lf 10403094675) (lf 10403094675)) (lf 131953275027624) (lf 14430027926) (lf 3178765)) (node (lf 10404368998033204142098) (lf 105016045559963) (lf 195720318058532) (lf 3391803)) (node (lf 3422904355) (lf 4765294659) (lf 1135039063399170220) (lf 3457383)) (node (lf 102816082665643) (lf 14832738501) (lf 25233924152) (lf 117659019165736))) (node (node (lf 14295441557) (lf 30239992635415) (lf 14765744330) (lf 3277077)) (node (lf 1946378261) (lf 11658900734477227884572) (lf 136904835915945) (lf 3342661)) (node (lf 94569275629730) (lf 5704884293) (lf 69826438291535) (lf 3539313)) (node (lf 7315267629) (lf 14027448519) (lf 25502392380) (lf 136351656640566)))) (node (node (node (node (lf 17717067785) (lf 2080894) (lf 17717067785) (lf 17717067785)) (lf 7449485359) (lf 5839151171) (lf 17181958334)) (node (lf 100615985488019) (lf 3825541145) (lf 6376054863) (lf 3309861)) (node (lf 6375612447) (lf 34638576148511) (lf 1941613) (lf 3473749)) (node (lf 819750800968704162) (lf 12175256455500821782594) (lf 8855513644349823500462) (lf 3441021))) (node (node (node (lf 1695919) (lf 126458467762266) (lf 1695919) (lf 1695919)) (lf 8781505959783715651750) (lf 1761367) (lf 3293443)) (node (lf 119309428007063) (lf 34638710399019) (lf 193520355377184) (lf 3178801)) (node (lf 2214830105) (lf 4228358201) (lf 110016824881924623630434348) (lf 3440993)) (node (lf 6789194545579406164104) (lf 5167996997) (lf 141303419314353) (lf 117657945423896))) (node (node (node (lf 46730922074131) (lf 138554572243056) (lf 46730922074131) (lf 46730922074131)) (lf 3959840803) (lf 136903762026649) (lf 3293453)) (node (lf 120409073885339) (lf 104466222637210) (lf 196819964190758) (lf 3350935)) (node (lf 11476983971) (lf 5570617411) (lf 62129856929871) (lf 3457387)) (node (lf 129205167038635) (lf 1695823) (lf 25233924152) (lf 131952670539816))) (node (node (lf 30238247673875) (lf 11437260579666835849238) (lf 121510733455565) (lf 3227927)) (node (lf 4093878293) (lf 139100906021037) (lf 136355080093864) (lf 3293511)) (node (lf 30239724216359) (lf 14228693186) (lf 110621361578709332299202606) (lf 3473779)) (node (lf 90673421238059478307651620) (lf 1071971074416656582) (lf 141304224653501) (lf 116560715481146)))) (node (node (node (node (lf 630813) (lf 128657088397396) (lf 630813) (lf 630813)) (lf 7449468967) (lf 1744981) (lf 141304358969585)) (node (lf 819742003801809042) (lf 12416639145) (lf 8523603999) (lf 3309863)) (node (lf 4228112407) (lf 69823216672815) (lf 62129722712109) (lf 3408215)) (node (lf 26940786663461) (lf 129206509478091) (lf 62129722499121) (lf 3359103))) (node (node (node (lf 1812111379) (lf 138553095848026) (lf 1812111379) (lf 1812111379)) (lf 3288703017) (lf 52232641372183) (lf 3449251)) (node (lf 7969822190145161560200) (lf 34638576115755) (lf 1892547) (lf 3277107)) (node (lf 10805821596) (lf 4228325409) (lf 139104127639757) (lf 3375461)) (node (lf 8560118009301034123400) (lf 7315497029) (lf 8892402629997261095088) (lf 131951596797976))) (node (node (node (lf 86321931657363) (lf 139654889193596) (lf 86321931657363) (lf 86321931657363)) (lf 12416491669) (lf 136354006204568) (lf 3244303)) (node (lf 120409073868947) (lf 1548349) (lf 15638257831) (lf 3473729)) (node (lf 2751766563) (lf 1614019) (lf 62129856897071) (lf 3285391)) (node (lf 837765199746654370) (lf 7449747535) (lf 136904835801273) (lf 102266795671606))) (node (node (lf 47832447000599) (lf 105015642742935) (lf 139103053766813) (lf 3424537)) (node (lf 14832345243) (lf 1135011022429847708) (lf 1630363545496281162) (lf 3244363)) (node (lf 56628540137507) (lf 1468220762757849154) (lf 140203907735783) (lf 3375481)) (node (lf 15906218155) (lf 7583965261) (lf 140754468831420) (lf 131953878499386))))) (node (node (node (node (node (lf 141841429446674) (lf 1753174) (lf 141841429446674) (lf 141841429446674)) (lf 15906218149) (lf 16107839694) (lf 210015244632158)) (node (lf 10256777044239291965458) (lf 1515577) (lf 1135028616763703452) (lf 3244315)) (node (lf 14832345237) (lf 8523341883) (lf 15906726091) (lf 3211601)) (node (lf 127004935774371) (lf 117661570228418) (lf 140203773485287) (lf 3506553))) (node (node (node (lf 1679533) (lf 119861129461846) (lf 1679533) (lf 1679533)) (lf 16040468655) (lf 121510599237829) (lf 141304157634800)) (node (lf 18143619768341) (lf 136901614297241) (lf 69825364451359) (lf 3162411)) (node (lf 12819112095) (lf 140200551866543) (lf 8389533805) (lf 3359067)) (node (lf 92919941079177) (lf 129207314768067) (lf 1657386792527724592) (lf 3506559))) (node (node (node (lf 3422773267) (lf 138553901154406) (lf 3422773267) (lf 3422773267)) (lf 132503030833321) (lf 119311441649815) (lf 3178761)) (node (lf 50031738740763) (lf 11584834534455803985946) (lf 23891640388) (lf 3506487)) (node (lf 3422855203) (lf 1441185969645944864) (lf 1135039063399415980) (lf 3359079)) (node (lf 58827831861283) (lf 14027432133) (lf 24830951474) (lf 102265856147496))) (node (node (lf 14295408787) (lf 12617810068) (lf 1558297154224209946) (lf 3178773)) (node (lf 981886983952621714) (lf 68723570860061) (lf 1071984270166769830) (lf 3178821)) (node (lf 11342749859) (lf 46734412128323) (lf 61030076833839) (lf 3441009)) (node (lf 7315234859) (lf 7449731143) (lf 2072701) (lf 126456051843126)))) (node (node (node (node (lf 13020446866) (lf 1966192) (lf 13020446866) (lf 13020446866)) (lf 3288719403) (lf 5704933443) (lf 141304358887615)) (node (lf 100615985504407) (lf 31339772715033) (lf 6376087631) (lf 3178789)) (node (lf 2214846491) (lf 8523341871) (lf 131407411765419) (lf 3375445)) (node (lf 100617059360931) (lf 58829979623499) (lf 140203773452463) (lf 3375485))) (node (node (node (lf 148439304618014) (lf 136353804124246) (lf 148439304618014) (lf 148439304618014)) (lf 12819226791) (lf 120960776315028) (lf 3219847)) (node (lf 101715094462613) (lf 136901614182553) (lf 6376005665) (lf 3309867)) (node (lf 1318945) (lf 860289795624386718) (lf 68727060930605) (lf 3342687)) (node (lf 128105521160357) (lf 1053962173398212802) (lf 132507057856721) (lf 102264782405656))) (node (node (node (lf 10403111059) (lf 138554169589866) (lf 10403111059) (lf 10403111059)) (lf 3959873587) (lf 136903762043093) (lf 3195149)) (node (lf 87421711769747) (lf 103916399583387) (lf 1892455) (lf 3440955)) (node (lf 11208532131) (lf 5033730115) (lf 1957999) (lf 3359083)) (node (lf 129204361732267) (lf 15906480325) (lf 25233924152) (lf 119858042454056))) (node (node (lf 14295474325) (lf 11437260579666835947558) (lf 14765744282) (lf 3326229)) (node (lf 4093878299) (lf 12685107373) (lf 136905372803241) (lf 3162439)) (node (lf 1368103) (lf 1459212463857246274) (lf 69826438291503) (lf 3359091)) (node (lf 4094009381) (lf 13893198023) (lf 208915598770236) (lf 138550679928886)))) (node (node (node (node (lf 1245321) (lf 117661971955796) (lf 1245321) (lf 1245321)) (lf 3154468903) (lf 5839151123) (lf 17114710206)) (node (lf 118208171532435) (lf 8120639529) (lf 8523604055) (lf 3326245)) (node (lf 2080595991) (lf 69823216705591) (lf 7584194667) (lf 3490133)) (node (lf 1035923583082487970) (lf 12175328513094859710530) (lf 9372026984762097385646) (lf 3473789))) (node (node (node (lf 13825851550) (lf 128657491050586) (lf 13825851550) (lf 13825851550)) (lf 1450033) (lf 52232641470535) (lf 3326211)) (node (lf 6789122479188201341064) (lf 34638710399003) (lf 193520355377184) (lf 3244337)) (node (lf 2214830105) (lf 4228358193) (lf 139104396091627) (lf 3490145)) (node (lf 8560118009301034123428) (lf 7315497035) (lf 141303419117745) (lf 119856968712216))) (node (node (node (lf 46731190509587) (lf 139654083887216) (lf 46731190509587) (lf 46731190509587)) (lf 3959840787) (lf 136354006221012) (lf 3326221)) (node (lf 102815008776339) (lf 855787295844155546) (lf 196819494158374) (lf 3375425)) (node (lf 1368227) (lf 11880072519325024026691) (lf 62129856929839) (lf 3178861)) (node (lf 102816082649251) (lf 5436465227) (lf 141303956185305) (lf 136350717116456))) (node (node (lf 47830433718291) (lf 105015777091751) (lf 139103053766869) (lf 3277079)) (node (lf 10478020867438799962132) (lf 139100906021021) (lf 136355549880488) (lf 3342663)) (node (lf 56628003282983) (lf 1630279) (lf 140203907735787) (lf 3506547)) (node (lf 11879686315) (lf 1712209) (lf 141304224522429) (lf 117660227125306)))) (node (node (node (node (lf 630829) (lf 131955623329876) (lf 630829) (lf 630829)) (lf 7449600047) (lf 46734814781461) (lf 141304224751857)) (node (lf 963857191877664914) (lf 12416639129) (lf 52232909938767) (lf 3375401)) (node (lf 6375596055) (lf 69823216672799) (lf 8389501035) (lf 3424599)) (node (lf 26940786663433) (lf 120410282221763) (lf 1657386792662171728) (lf 3383707))) (node (node (node (lf 3422724115) (lf 139652607492186) (lf 3422724115) (lf 3422724115)) (lf 7583703085) (lf 1540282755446358086) (lf 3482023)) (node (lf 1269787) (lf 32439015923739) (lf 1892515) (lf 3359031)) (node (lf 10805821592) (lf 4094107681) (lf 139104127639725) (lf 3391845)) (node (lf 8560118009301034107016) (lf 14027432139) (lf 9445818464107209818288) (lf 136349643374616))) (node (node (lf 10268876947) (lf 12684927125) (lf 1794139) (lf 3260687)) (node (lf 837756402579759250) (lf 4094124077) (lf 16040911047) (lf 3506497)) (node (lf 3020202019) (lf 13624729795) (lf 69826572574799) (lf 3309935)) (node (lf 1053937981860438178) (lf 5302214727) (lf 140754200363224) (lf 1490998))) (node (node (lf 47832446984211) (lf 104465954168998) (lf 139103053717709) (lf 3490073)) (node (lf 10805813397) (lf 1564735) (lf 1630363545496281130) (lf 3260747)) (node (lf 56628540203047) (lf 1468229558850871362) (lf 132507192058063) (lf 3408249)) (node (lf 11879686309) (lf 1513271052884099148) (lf 140754468700348) (lf 136351925076026))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f1242fc28704c1 0xa342e94861852e 0x218e03684308ba7 0x17343b7879f0ef9) (w 0x18f43ca48658b8e 0xba434c5e910cf 0x1e3432d486b8cb6 0x21b6003802f0c5a)) (q (w 0x1822437c17d02fe 0xe942364871862e 0x14fc29e802890e7 0x21de3c5870490eb) (w 0x21e6322877d0b95 0x132243bc8770cb1 0x1e7c35f487b82b6 0x1744137877d10fb))) (q (q (w 0x18a43c5864c90ff 0x1a440c0070042 0x154426a48838c52 0x84317864e910b) (w 0x21d2327c65b0c5f 0x11ec014465b85ee 0x1c6c322870e910f 0x9ba444c4410846)) (q (w 0x1f4138488b82f2 0x223e31f8742911b 0x185a448c0dd08dd 0x14c21148938652) (w 0x225e3b5874c912b 0x9bc26a86c58d8a 0x20403f886e9133 0x1cfc3c9877e9137)))) (q (q (q (w 0x227e30d8610913b 0xd9426548a18b06 0xca419380369147 0x229e1e285fa914b) (w 0xda454c61d0c21 0x1e7c3a748ab8466 0x22b628f84fc8e9f 0x22aa457c51709fd)) (q (w 0x83c0e448b187e6 0x22d6227844a9167 0x171a453c3c3114d 0x1e7c3a348b7881a) (w 0x1a243ae86ac9173 0x22ee15082828d5b 0x127c45ec37b087d 0x1dec379449f8826))) (q (q (w 0x22fe3c187a28de7 0xfa426948c18e3e 0x1752461c37b087e 0x231e32288c58efa) (w 0x1a6a365c6450d95 0x1e0c3b3469b8ef6 0x22e43be48c98f02 0x1e72466c4d31197)) (q (w 0x23463be88cf8f3e 0x1564469c5d50c12 0x235e15585e491ab 0x1c5246cc7930e21) (w 0x1c5a3a1c7430ed6 0xa7414146418c82 0x236e46885ce8e2f 0x173a46ec585006d))))) (q (q (q (q (w 0x237e388863b0efe 0x178a470c4910c15 0x113c2f248e3889e 0x18ec3c885ec91cb) (w 0x23a63c9879091cf 0x23b62f688eb8efe 0xe0c22648ef8baa 0x23ce2be861291e3)) (q (w 0x11ca47ac3710859 0x18fc35248f7874a 0x1a9617185ec8c7f 0x168247cc2a10501) (w 0x23ee3ce86450ec6 0x182a47ec2f305a9 0x181a47fc6450f3a 0x182a480c43f07ce))) (q (q (w 0x1322481c5cf11a2 0x1e3434249058a4e 0x182c1f486088d0b 0x18f43c085cc920f) (w 0x1a0a485c6db1213 0x18f43c046838f16 0x1b5e3cf86d6921b 0x22fc30446bf8d7e)) (q (w 0x19fe39c867e921f 0x1cfa488c5430051 0x236c303473f8f26 0xf761ee860691b7) (w 0x178a489c49b096e 0x13a42ef49158542 0x246631e8734922f 0x1cc248dc22f006d)))) (q (q (q (w 0x63438b491d919e 0x21e643c879c923f 0x163430849218c12 0x249624b860a9247) (w 0x1352493c32505a9 0x156426949298ab2 0x24b624684b29257 0x2442497c8670e25)) (q (w 0x8bc19849118a82 0x1a8e3c186a29263 0x135a499c56d0c0d 0x231646286450e8e) (w 0x179249ac0dd05b5 0x1c4421249378542 0x149c2f447118c76 0x24ee1ac83889273))) (q (q (w 0x24f6209848d08c9 0x18e601786390cc5 0xf72331c5410051 0x149c2f543dd87b6) (w 0xbec17c8662927f 0x250645c873c8cc7 0x1c7a4a1c79f0e35 0x230421f471f8f06)) (q (w 0x251e186860a928b 0x15dc4544949892e 0x253622985e49297 0x17a44a7c8cf0f1d) (w 0x254e15685e092a3 0x18224aac2ad0bc5 0x23643bf4957861a 0x173c388877e92b3)))))) (q (q (q (q (q (w 0x256e18b89248e23 0x182a4aec54f1241 0x1dfc2e5495f90f2 0xa0a4b1c63b12c3) (w 0x22742e54965830a 0x221e23e888692cf 0x1134027847d01bd 0x6f24b4c47308da)) (q (w 0x1e74438496b831a 0x25b62f6878f0c8a 0x17fc2fe84811221 0x53c13d826492df) (w 0x1be63c586f884f7 0x25c61c9838f1101 0x119423180c50192 0x1d7a4b9c1c3038e))) (q (q (w 0xbc2b886610e5a 0x258e4b187908ae3 0x25de28c89758bd2 0x131c4bcc8690e81) (w 0x1e1c320842292f7 0x25fe28f85e892fb 0x1dfc4c0c63b0f22 0x220a4c2c5cb1307)) (q (w 0x259c26348838c56 0x26264348780930f 0x1082326c64d0041 0x4ec054498b881a) (w 0x263e0b784d4931b 0x1cc22649918a9e 0x265634781629327 0x18a600386290c56)))) (q (q (q (w 0x18ae099830b0691 0x141427f83b70729 0x7bc0f4834a876f 0x7bc0f48342932f) (w 0x193e327802e9333 0x4ec1a5499b8272 0x18b63c6862c933b 0x1b0a4cfc517098d)) (q (w 0x9824d0c26f121e 0x93c2e349a385ba 0x269e28f85ea934b 0x26a6274861f0bc1) (w 0x26ae290836d098d 0x26b620784111101 0x9c24d7c17909ad 0x13524d8c07d0602))) (q (q (w 0xa8413049b38ac6 0x219e4338740936b 0x269a4dbc24f04e1 0x24bc2f749b990ce) (w 0x181a497c40b0846 0x1d0426449bb892e 0x26ea31ec7950c7a 0x158c26949bd8aa6)) (q (w 0x191439e84c8937f 0x190c37049c18f3a 0x1312370c3450c87 0x17424e1c0090016) (w 0x186c2fd49c58532 0x272609d8344938f 0xc1c47049cb860e 0x273e1d58472939b))))) (q (q (q (q (w 0x13224e8c40b10c9 0x25e4264496792ce 0x2756205842293a7 0xa0a4ebc2ab0bc1) (w 0x153c30849d9854a 0x27762a9860693b7 0x10824efc48d0961 0x9042d049e18816)) (q (w 0x279603e844093c7 0x1df24f3c05304c5 0x102c44449e99286 0x27ae09d84b29113) (w 0x1c6c32287310965 0x27b603e813b0882 0x17b24f7c2410345 0x24643c049f185ba))) (q (q (w 0xa6409d85cf0966 0x279e16e89e69233 0x27ce38e87930ee1 0x27d6322876f0b8d) (w 0x251a4fbc17d09a9 0x17424fcc6450f3a 0x1e0c3a549fb92fa 0x1b0a4ffc7a313fb)) (q (w 0x28063d186c38f06 0x1cc2501c17909a9 0x27e43be4a0593f2 0x21e43034a078b96) (w 0x282e22989549413 0xac2506c50d05b5 0xce42594a0f80da 0x284e03382669423)))) (q (q (q (w 0x2ea50ac55109a5 0x1e4449c4a17854e 0x23a43994a198c76 0x23e250dc4b30bda) (w 0x282250ec2ff00e6 0x26242e64a1f8ab2 0x288e4a786069443 0x253c2f64a258bd2)) (q (w 0x19143c78938944f 0x1e7c3b146458f3a 0x1e3a3cec79d1453 0x149c4c44a2b9172) (w 0x18ec3c885e8945b 0x172c28a89888c77 0x13240ad89b48f23 0x28be47585f09313))) (q (q (w 0x260e14689830b9d 0x131a518c5770c2d 0x3744e74a3386ca 0x14642f44a358016) (w 0x1cde39c8736946f 0x12ca51cc5631411 0xcf42ea491d923a 0x28f625989251477)) (q (w 0x172a51fc49113d5 0x1cd451f47818f02 0x12e23c0c7810f06 0x1d342694a3f8276) (w 0x1c8621f87210ed6 0x172a3a6c8cd0b95 0x197401748cd945a 0x9c444d826e8cbb))))))) (q (q (q (q (q (q (w 0x29061838608945b 0x25662e589590841 0x1dca3b4c76b0ed1 0x22fe2e38607117e) (w 0xcba521c7690db9 0x231c3a34a4585e6 0x186c2be8610918f 0x29262c38610948f)) (q (w 0x273e005804f139d 0x234a4c9c3771325 0x1b22469c30d051a 0x3cc25946c98dc6) (w 0x293628884729497 0x181a33ec7830cf9 0x293e39187390f4e 0x1d923a0c7830e81))) (q (q (w 0x1c4a528c59f0c76 0x1c4a434c42110d2 0x9042d347138f06 0x295628a85e894a7) (w 0x275252bc6190c21 0x14ac2644a59814e 0x297617f861694b7 0x20c32f875d0ced)) (q (w 0x189c3084a5f805e 0x271c33185fe94c3 0x171c4f9843e94c7 0x299e1ad83aa94cb) (w 0x279232cc78b0cb1 0x11324f9c9a513e6 0xf242fd4a69825a 0x10ba2d7c5af0806)))) (q (q (q (w 0x15042014a6b889e 0xeaa536c5bb0b82 0xc9c3094a6f86be 0x246c2734a718b0a) (w 0x113423d8a6e94e7 0x4ac096846f08e6 0x18444a58585006e 0x29be450861d0c2a)) (q (w 0x113453ac3610711 0x29de09688a1148e 0x1dbe3cf876f1349 0x132439e87f30fbe) (w 0x1214083826702b6 0x269628a85f90a82 0x29de4508a77006d 0x202253cc4ef13ad))) (q (q (w 0x25bc40248b7916e 0x22dc53189110212 0x9bc36087930ee2 0x16bc2df82ff14de) (w 0x161430e88a114da 0xa240bc8a77044a 0x1dc63b885c6916f 0x29ee12788b70f91)) (q (w 0x17142ff896f1349 0x1f1c48888b705f6 0x29b42d785bf14f6 0x29dc2c282250656) (w 0x18744508a6f114a 0x202c53b832b0fbe 0x89453684ef148e 0x228430e8a770b0a))))) (q (q (q (q (w 0x9ba2d7c61d0c2a 0x269612788b78602 0xf2c2014a6d8512 0x29be17187fa8797) (w 0x98453bc10500e1 0x18742ef4a7b84ca 0x12dc1ec843e94fb 0x11fc0144a7f892a)) (q (w 0x8b40ef4a818902 0x1d2e487874a9507 0x1e5439a8a4b0bd9 0xd1436b871a921f) (w 0x1b5e145813b13ca 0x82407d88a70051 0x17fc38dc46f08da 0x8c2a448a788ee))) (q (q (w 0x6441424a85804a 0x93c18b82c4950f 0x2a2e0c6827e9513 0x151a377c78b0ddd) (w 0x1d922a2c545004e 0x16842f5854791d2 0x2a3e2098818951b 0x20723a3ca290e8d)) (q (w 0x76c1694a298a32 0x28262488a089523 0x21de1ff8877005d 0x1244549c5630c0d) (w 0x2a5e2c38616952b 0x17aa54cc1f905a5 0x23044f24a9b929e 0x2a7e0b781b6953b)))) (q (q (q (w 0x2072550c15505a5 0x17144f24aa38a2e 0x1ba63bd86e8954b 0x1a375c72d0dd5) (w 0x23a438e462d8c5a 0x2aa6209843e954f 0x1956010872d0ca9 0xc7c555c49d0c15)) (q (w 0x87c10e826e955b 0x2ac60fe81de955f 0xb4a32cc659005d 0x14ec0144ab383aa) (w 0x104c40b4ab58a72 0x1d463c98750956f 0x1d52517ca2f0b9d 0x1e7430447558ed6))) (q (q (w 0x240e24889029573 0x77a55dc1f70495 0x299a55ec16702d6 0x78c4594a678782) (w 0x274e29389d29167 0x1a318c631000d 0x18d400346338c66 0x1e31b80068c6b)) (q (w 0x8231bc6530041 0x195c01046518ca2 0x194e32f802e8043 0x122017c661005d) (w 0x1a3407b40498cca 0x3de34580f68caf 0x8820fac6b103e9 0x1aec12c42218d66)))))) (q (q (q (q (q (w 0x96635e82588cbf 0x171a1abc6e506ad 0x1dcc2e346618eea 0x1a2e3bb85c68ccb) (w 0x7d22e3c7790b8d 0x1dac11041f58ed6 0x1a3639c87228443 0x195a358c7390e55)) (q (w 0x1ce41ab46578e72 0x1a06371868086af 0x122359c6e30da1 0x1e7c39340498dc6) (w 0x1af63c986cc8d77 0x3da366c7930e51 0x1e4c3b840f78f26 0x19963c186648da3))) (q (q (w 0x1a9a338c78b0ce1 0x1e3433446a78f16 0x1a463c686908cd3 0x1bea354c78d0d51) (w 0x1dec32546e38f1a 0x19ae3bd866a8c97 0x1a4a33ac77b0ce9 0x1dec31846938ef6)) (q (w 0x197e3bd865e8c63 0x1c2a372c75d0dfd 0x1d7431946fb8eba 0x18de3ae86368c67) (w 0x1bd2329c75d0ca5 0x1cb438046f58e5a 0x18d639686348dff 0x19ba017c72d005d)))) (q (q (q (w 0x1b5433c466f8daa 0x1a5e36a86968cf3 0x82003c6d5000d 0x88c55d40218daa) (w 0x1b560b084c88447 0x5e413786bf0685 0x1c0612783010512 0x1c2e09d82950695)) (q (w 0x1c8e18082890685 0x994131820502d9 0x1ca600480670e4f 0x10b2395c0990501) (w 0x1eb2396c431020e 0x1eaa39cc2950512 0x1ce639c87c50516 0x1fc23aec15304c1))) (q (q (w 0x1dae3ed8849135e 0x212a3b8c3170c15 0x1f723b9c5270a3e 0x147c2634775928e) (w 0x1de62a884fc8eef 0x182a3bdc51f10a1 0x1dd63ba8783860e 0x1eaa3c5c51f0fd1)) (q (w 0x1eb23c6c2930522 0xa6e3c687c50536 0x1e361fe83fb0c9d 0x9ba0e7c1cf0a25) (w 0x123441f4793849e 0x125c413479f9066 0x1e7e3cf89af8922 0x205a55dc4130881))))) (q (q (q (q (w 0x1fda55fc819091a 0x1b443bf4ac1891a 0x2b1631886fc9587 0x1bda563c36d0841) (w 0x2b261ef837f000e 0x1dc4565c6d10f41 0x2b3e33a865c959b 0x7d2568c5230da9)) (q (w 0x25cc27f41f58a46 0x1c02569c6bb0e9e 0xc043f847018482 0x2b5e335865095ab) (w 0xa0256cc0c91101 0xa9c2f14adb80e6 0x7d256fc45515bb 0x58416f823d0386))) (q (q (w 0x2b8627485e083eb 0x22fa053c0a70965 0xc5c13848bf8ac6 0x2b96335868695c7) (w 0x1ea2573c2390c9d 0x4242424ae98c86 0x2bb639b84b095d7 0x26ca577c2410b49)) (q (w 0x9043854af182f2 0x68c0a1818295e7 0x24c1404183834a 0x2bd612083428347) (w 0x21b257bc6590dcd 0x1b4257cc17702e6 0x24c2254afb8832 0x2bfe2a889e295fb)))) (q (q (q (w 0x1dc2580c44f0bbd 0x1d62581c5cd11a2 0x18c23acc5350042 0x1cc45a4b058836) (w 0x103c2088882960f 0x2c2e1eb83969613 0x17ea586c56b0c11 0x17f2453c477114e)) (q (w 0x1c6c2fd4b0f90ea 0xff42cf471b8bfe 0x4e42594b118a52 0x2c5603e87aa9627) (w 0x199258bc40b0881 0x1ab40e54b19881e 0xf7425846ad819a 0x2abc56780849637))) (q (q (w 0x1041624acf84e2 0xd9c2104b1d959e 0xdb42124367881e 0xb12212c6590c9a) (w 0x68258fc2dd017e 0xda590c215043a 0x114c56e4b23870a 0x2c96205883295bb)) (q (w 0x9c4593c0730895 0xd9c3264b298d82 0xd9e32c865d0c62 0x2cae20784110c59) (w 0x21aa596c497162d 0x15c3164b2f8dc6 0x10841b6836b0c9a 0x19644358b2b13f6)))))))) (q (q (q (q (q (q (q (w 0x2c6e24d8b1a9663 0x251625489451265 0x2402599c3e7087d 0x225c33044a98952) (w 0x2bf62298afc9203 0x110259ac1130965 0x1ed259bc4170082 0x110259cc44f08aa)) (q (w 0x178a59dc03b082e 0x12544354b3d88aa 0x1040664b3f8242 0x843814117822e) (w 0x253c3054b41872e 0x272617189c89687 0x21fa5a2c8e90d49 0x14cc2f5487f82f2))) (q (q (w 0x95c0664b4785ca 0x2722163c2c3058e 0x93c5714b49860e 0x2d2e29986d495c7) (w 0xb942f581e70585 0x2d3635e86d883cf 0x12c25a7c0c508c9 0xd641b94b5187fa)) (q (w 0x2d5629585a096a7 0x11b25abc6bb0e61 0x114c50b4b598be6 0x1bc41be4a178126) (w 0x2d76205843e96b7 0x27225afc415087d 0x1b025b0c79b0c86 0xec0424b6391d2)))) (q (q (q (w 0x12c408a84b896cb 0x2da6321873a96cf 0x2dae181830510d9 0x2db61ad83c106e5) (w 0x1e4a5b7c17309a9 0x4ec1a44b7182f2 0x296458b4b73852a 0x17aa52cc71f0e26)) (q (w 0x17b2172c2e50a5e 0x14b42f44b7585ce 0xb961728b750c9a 0x1792296c2951691) (w 0x843864b7789d2 0x2dee2a9860896f3 0xc645bec5610c11 0x2e063b4859e96ff))) (q (q (w 0x1f2a5c1c88f0cc1 0x19043454b858816 0x1ace359879a970f 0x2e263c786bb08c5) (w 0x2e2e0a281e50395 0x181a5c6c40d08c9 0x12944994b8f894a 0x63415281ba894b)) (q (w 0xf94090886a9723 0x2e5625f800e9727 0x4a404e4b97897a 0x2e6e2c686169733) (w 0x84c49487470b41 0x2e762ac85270436 0x58a5cfc44f0891 0xdf25d0c6550d2a))))) (q (q (q (q (w 0x25ec1f2834d092e 0x48429386390dee 0x181c1f28609173a 0x9fa5cec5590c8a) (w 0xcdc2d04ba38542 0x27f447487670bd6 0x18245ce84d30e92 0xcde29385590c8a)) (q (w 0x131a322c32d013d 0xed41b74b839706 0x2e9619282d2973b 0x4d617581350695) (w 0x2ac25d3c73f0ec9 0x2ea616a82d90456 0x85e10b81490391 0xb6a5d5c2e30e01))) (q (q (w 0x1b025d6c2d503f6 0xbec0144baf8da2 0xdec4364bb185f2 0x1b41314bb386f2) (w 0x14cc17485f0976b 0x2ee6095832e976f 0x22025ddc9f50f1d 0x27aa5dec36d06d6)) (q (w 0x4f25dfc7990e6e 0x2f0605e80b9024a 0x178a391c2410e45 0x24409e4bc3855e) (w 0x26525e2c0bd0172 0x24344e249959612 0x2f1e09d83450db6 0x10ca5e4c30d04dd)))) (q (q (q (w 0x2abc3044bcb88ee 0xb8c2f54aaf863a 0x2f3e09984b2979b 0x2f462af849b0c0d) (w 0x27525e9c0f513a9 0x3c65e9834501e2 0xd0a5eac3b913c1 0x2aaa079c34901e6)) (q (w 0x204220431b8636 0x2cd624c8b349557 0xb745ebc9630bd9 0x2f6e1a7839497b3) (w 0x1b4a5eec5310bd1 0x2fc16a46d38c6e 0x1244305846505fe 0x173c4f4844297bf))) (q (q (w 0xc7c03c827093d3 0x2f8e01e80ca97c3 0xc7c138811f0c15 0x2f962b48658863f) (w 0x27925f3c553115d 0x23ac2e94be9891a 0x2fae1b5863091d7 0x28a5f6c4ed0bc9)) (q (w 0xc9c16d4125824a 0x8cc1994bef83b2 0x2fce1f284d297e3 0x189a5fac1d905b5) (w 0x10342114bf78aee 0x2fee47386d897f3 0x99a48bc61f122d 0xf6c1ff4bfd85e6)))))) (q (q (q (q (q (w 0x10443684bff8972 0x23a436c4c0184a6 0x301611781969807 0x1852603c3250c2d) (w 0x92a2d4c6170b52 0x4543054c09844a 0x162430b41138226 0x2e462768b90822b)) (q (w 0x302e209848d0881 0x182a606c61b0c29 0xc443274c0f8942 0x304e11d878c9823) (w 0x110260ac8e913e1 0x8dc2de4c178942 0x158c3044c1987ee 0x305e2098c169837))) (q (q (w 0x17b260ec09b0509 0x123421f4c1f85d6 0x4a404f4c218826 0x309604d82809847) (w 0x2202613c07d0151 0x30ae0b08c2982ba 0x2c860bb8b2109a9 0x21ac0d081ed0c5d)) (q (w 0x1b546144af995f2 0xf942204c298992 0x2c8457c4c2d8886 0x12c257ccc2b1852) (w 0xc443064b21892e 0xaac0b64c2f8956 0x382618c26304ce 0x155432e4c3381fa)))) (q (q (q (w 0x30de0fc81dc986b 0x242261cc2f91501 0x37a484c7a3051a 0xa645e34c3b81f6) (w 0x30f6100824a978f 0x172a61fc3c10751 0x12843034c419586 0x31161b984329887)) (q (w 0xdca623c06f085d 0x2e043c24c49879e 0x42407e82d69703 0x2d7e1a68b5e85af) (w 0x1fda625c23f0c9d 0x1ee25b8c82916e2 0x9bc138817900fa 0x4b404f4c4d96e2))) (q (q (w 0x31461fe8b20989f 0x1b961cb86e50d11 0x314e033806f01c1 0x31562e6889d133d) (w 0x315e60082510c61 0x316640088b70fdd 0x241c089821510d5 0xbec2ff4c5b8c12)) (q (w 0xbdc4884c5d90ea 0x32a62fc5ff0bf6 0x87c43b4c618d12 0x182c58d84b10232) (w 0x233c39b836d171a 0x1e1c50489590d9a 0x12442e5877f0efa 0x32c12a86d098c7))))) (q (q (q (q (w 0x194c32e86890c62 0x46401e80ed043e 0x118c5c6860b07c6 0x106458241198d9a) (w 0xf440848028960b 0x319e227842c98cb 0x1682634c0d908dd 0x232612085cd1192)) (q (w 0x235a635c8b909a5 0x18e43b04c6d89da 0x31be10480288ec3 0xbc617782f10051) (w 0x4146374c7184c2 0xa02082c26504c2 0x13f2637c283180a 0xbcc1694c738a2e))) (q (q (w 0x13bc15285e098eb 0x31e617187dc98ef 0x28a63dc06d085d 0x28e05e80bb0096) (w 0x312212cc63304b1 0x1cfc38e4c4986ba 0x31fe1ae837298fb 0x6e2640c5c50845)) (q (w 0x3742384c838332 0x268e0ad89a2990b 0x21a2643c13b1239 0x149c4bd48698a32) (w 0x3226033843292f7 0x116a5bccb7907fd 0x147c2644c8b80da 0x323e06e82d8991b)))) (q (q (q (w 0x22762e5889d0995 0xd0a648c05313a9 0x13c2374c9383da 0x9940258a7a992b) (w 0x326628b8966992f 0x11b264dc2410695 0xc344464c9d874e 0xf6c1f4859e993f)) (q (w 0x3286174834287b7 0x328e187856f0c11 0x12a64a188cf0951 0x1102599c3e91665) (w 0x2562652c07b0956 0x8fc2d04ca78816 0x8ec625452f8a5e 0x32a614682749897))) (q (q (w 0x1102655c05313f5 0xe22656c60b023a 0x12444a34caf86be 0x1962659c9511963) (w 0x2ae44f14cb58472 0x1d2c26a4ab98aa6 0x32de18681790e97 0x173265cc52b0c99)) (q (w 0x53c0b64cbb852e 0x269c4d184c8997b 0xc4430549a38a3e 0xa02660c49d197f) (w 0x7ac1214cc3853e 0x33161dd84b883d7 0x331e0f681f30695 0x2492664c36d12b1))))))) (q (q (q (q (q (q (w 0x11545bb4ccb8622 0x333e39f84c6999b 0x56c4b34cd18efe 0x135266ac51719a7) (w 0x335e2b786090436 0x2e8a66cc6d10e39 0x50c2644cdb85fe 0x337e27985e099bb)) (q (w 0xd141a582130485 0x338e18089b699c3 0x99a672c18504fd 0x1b4c1764ce780da) (w 0x1b4e179860085db 0x1c8a674c15102d9 0x33ae1718bcd1806 0x1b4676c2a904c9))) (q (q (w 0x33c624d893299df 0x31ba391c2e30e45 0x33ce53d8c970012 0x33d6049829f0505) (w 0x33de22288c11249 0x266a67cc32504fd 0xc5c3c9499b8266 0x33f624a843e99f7)) (q (w 0x1a0605486810e31 0x208c42e8b2d1061 0x308e0278c228e33 0x30da5ccc04f1731) (w 0xfbc6574c3782a2 0x2e761a78b9c995f 0x121a564c3531591 0x164a241c483004a)))) (q (q (q (w 0xa2243c591006a 0xa2c64f459181f2 0x327e11880368b27 0x110267fc2250379) (w 0x2ecc21f4d019136 0x341611985949a07 0x1842683c58b0c25 0xcac6834d098b12)) (q (w 0xb6c0aa81969a0f 0x62413f4d0b854a 0x24064808a149a1b 0x10161f583bf0809) (w 0x11b407e83c90915 0x2722202c40508e6 0x37a687c28b0602 0x149c3fe4d11809e))) (q (q (w 0x3456011848a9a27 0x11cc23680fd01bd 0x3466096832e9a2f 0x102c5ddcbbb0bd1) (w 0xeaa68ec5271a37 0x93c5dd4d1f8786 0x87c1f185709a43 0x1aec305860708c6)) (q (w 0x158c65b4d23919e 0x349e4a787829a4b 0x12bc32b4d29979a 0x32402b8b4f05ce) (w 0x2cac31688b3072a 0x1e3443586a90dc6 0x5140f283fb041e 0x13242cf85a106d6))))) (q (q (q (q (w 0x1e6428f897b1356 0x1aec3b487950e82 0x1d5445788ad0f1e 0x25fa0f2c97f0f2e) (w 0x61c0dd42e79446 0x22b64a78bcc8caf 0x4cc3c64d2b9482 0x34be02380ca9a5b)) (q (w 0x27e62f489f90f1d 0x2de2044c089001d 0xdb407a837b0a66 0x10fc2f485ed1642) (w 0x23a439b89e113aa 0x1e843d387130e3e 0x34c624b840b0f46 0x3a699cbbf0bd1))) (q (q (w 0x93c5614097812e 0x1842561c5d10816 0x46c5f14d358b06 0x1dfa5f1c46908c6) (w 0x5f40b14d37968a 0x4ac2374d3982f2 0x34f606a82d89a77 0x318a688c1291a21)) (q (w 0x318e504840d0ab2 0x27a69fc58f0c2d 0x350e1c38d418016 0x1226a2c0990509) (w 0x18bc31680570186 0x30e62e85fa8093 0x11f462ecbb1161d 0x8ac0ee4d4788f6)))) (q (q (q (w 0x184c6a4c4c303bb 0x28b26a5c5770a26 0x353e1808d4d851a 0x2d526a4cd490a25) (w 0x12c3934b55847e 0x354600488bb0542 0xd346a9cc570ca1 0x135c13785290a56)) (q (w 0x22e443e84c90996 0x684350869f0e7e 0x2ed4130882302b6 0xd0c16e80f302f2) (w 0x9045b987c1055a 0xb4c11686168343 0x12c04e469f864e 0x355607e8d108d43))) (q (q (w 0x355e239844d08da 0xe7c2364d5987e2 0x2de26adc029110e 0xbf26aec4b11626) (w 0x35861028d5f8212 0xa346b1cd370b99 0x359e18688569acb 0x35a61e783d10865)) (q (w 0x99a6b5cc9f0509 0x2ec42fe8d6d840e 0x35c625e800e9adf 0x30632880c10cb9) (w 0x40e0368103085d 0xa26b9c4510861 0x144a6bac47908ea 0x303c42e4d778a6e)))))) (q (q (q (q (q (w 0x10444374c0f907a 0x4ac6194d79881e 0xda619c2d905a6 0x7726bdc5790af6) (w 0x234452041dd85a2 0xbd40e882d29afb 0x35fe07080290256 0xa2412881711791)) (q (w 0x324e0f98c9282e3 0x360630489070ae1 0x1b4a6c1c2970f99 0x283c1334d858b5a) (w 0x24e44164a0f84c2 0x36261c7864e9b0f 0xbde17b82f50051 0x362e16c812b01c1))) (q (q (w 0x36362ff86630bf5 0x2dca6c7c16704c1 0x145c4154d918482 0x36561958d3e9b27) (w 0x30e62fe8c390bf5 0x3a6cbc96f0cc6 0xa643dd4d99830a 0xa6414687ac9b37)) (q (w 0x367e14e81049b3b 0x254a6d0c2f51565 0xe840144da389e6 0x3696237846d01aa) (w 0x82a6d3c40d13f5 0x28f22dac5b50b5a 0x1e6448688cf0e6e 0x28f624b87950f1e)))) (q (q (q (w 0xcd419f891d1249 0x28444924335892e 0x1df43c388cf0e6e 0x28f42f683350b9e) (w 0x6341414335892e 0x98c03489109423 0x160c01b45f98bf2 0x2f962b58be4947b)) (q (w 0x36a62c6858f006d 0x64c6d5c32b04fd 0x132428b882c9b5b 0x1c4011816c9b5f) (w 0x34326d9ca7b1b63 0x7fc1254db5853a 0x28f26dbc1bd0376 0x2fec4e44a3d8b0a))) (q (q (w 0x242c6c84bfb85c6 0x36e631386149217 0x11326ddc2e10f19 0x36fe0c98dbd9646) (w 0x2a2a546c2411519 0x13942264dc1853a 0x26422644e58136 0x371648c87c29b87)) (q (w 0x30726e3c099172d 0x26c6d44c1d865a 0x37261c1800e9b53 0x372e01b83810899) (w 0x10b2558c1591561 0xda6e6c4330162 0x37461958dcf865a 0x32a670c6b919c1))))) (q (q (q (q (w 0x36c01b4dd38d06 0x1ace35982c49bab 0x38a6ebc61b1b2d 0xa5c57a4dd981f6) (w 0x2b660628ad895eb 0x35ca6edcd2d0691 0x5ac1344d7380da 0xf345408bb11bbb)) (q (w 0x11446b9806d085e 0x37862288c7a9bbf 0x195a6f1c25713e9 0x1034413465782ce) (w 0x17f26f2c9e10842 0x13526f3c2f90a86 0x2aa6f4c1770ace 0x4c609884b3023e))) (q (q (w 0xc4e189831510d5 0xb6a18ac8c709a9 0x34f2463c12d0252 0x267c4154d3d85e2) (w 0xaa40384deb905a 0x213a6f6c26104ce 0x125c4174def9932 0x213443488209be3)) (q (w 0x172c46889bc9be7 0x37ce6f988529beb 0x1ee44de8ae91b21 0x212441487d11082) (w 0x215c24b882c9bef 0x37ee24b88289bf3 0x37f642e84971061 0x363a6ffc2ab04c1)))) (q (q (q (w 0x102c3fa4d8f8556 0x102c4164e018fee 0x267c4274e03903e 0x3e406f4e0590aa) (w 0x382619b87fc9c0f 0x382e01980350661 0x18246fc85591bf5 0x27fc5784e0d8c16)) (q (w 0x383e6ce85cc95e3 0x1dcc427851710a9 0x384e19480369c23 0x178a574cae90a59) (w 0x9c17e4e158c46 0x1dcc2f54e17804a 0x20bc2058df28ee7 0x381a6f9c82110b2))) (q (q (w 0x5e44424e19809a 0x38761ae83749c37 0x98a70fcb6d08d9 0x31543fe4e218552) (w 0x211a711c7fb0ffe 0x1e0a712c84f0ac6 0xe040074ae995d2 0x13c2714c0991c4f)) (q (w 0x37fa715c6210b7e 0xd41974e2d82d6 0x1fdc4f287ae9c5f 0x2dc43e64e319c02) (w 0x15643fe4b718fc6 0x38a42244e338ff2 0x114c5cc4e298896 0x306a71ac44d0892))))))))) (q (q (q (q (q (q (q (q (w 0x73c6a449ff93fe 0xb4423841cf8466 0xbc41334e378a26 0x3f409580de9c73) (w 0x27844174e3b88e6 0x19043c285cb1042 0x1f0271ec745111e 0x1dfc47485ed178e)) (q (w 0xf341b94bc78b96 0x39061e68c7e9c7f 0x188c48a4e439c3e 0x391e028800e9c8b) (w 0x391a724c4c3001d 0x992725c12d0256 0xa644854e4d853e 0x237e46f89e09217))) (q (q (w 0x393e3fb807d0f5d 0x99a728c29d04c9 0x1c2729c1070212 0x39561338261053e) (w 0x395e411840b1061 0x38ee00583a71c75 0x1fda43fc29110fd 0x130c7234e599376)) (q (w 0x397624b882a9cb7 0x214a72fc16b0415 0x37ac653884d133e 0x267c40e4e619c7a) (w 0x38f671e8e61103e 0x398611582250415 0x212a731c60f07e9 0x2102732c8430ac6)))) (q (q (q (w 0x399673285590aa6 0x399e2f6897f14dd 0x2002734c3070ff5 0xf342364e6b860e) (w 0x1b42736cb6d06e6 0x49405c4e6f8872 0x1fba05cc0bd0e52 0x1f82092c801062e)) (q (w 0x39a44924e71862e 0xc043f74e739056 0x39de0fd82669ceb 0x1f7273cc0d91c91) (w 0x6bc1334e7b861a 0xcdc3f54e7d84c6 0x3a060b582609cff 0x165a06cc0d9001d))) (q (q (w 0x1dc43f345978062 0xac43934e838ff2 0x3a1e025800e9d0b 0x3a1a718ce310fb9) (w 0x2ec43004e898986 0x1b42746c3a11d17 0x93c3f64e8f849e 0x3a4e18087e09d23)) (q (w 0x3a74ac3010fd5 0xc045b84e9781a6 0x1f2a5b8c7f70fc6 0x1ee274cc7b315e6) (w 0x98274dc82913ca 0x125c3fb4e9d853a 0x39665208e589d3f 0x216a592cb251049))))) (q (q (q (q (w 0xc1c3fc4df19be2 0x2b5656a88029d43 0x3a82751c04f001d 0x182c752ce690ac6) (w 0x20ac4f0881c9d4f 0x3aae18387f29d53 0x213c3e9852d0f75 0x1a943fe4ead8ff6)) (q (w 0x17b42f48a6f0a32 0x3ac604780369d5f 0x112430b83f30711 0x29b60bc8a6c9d67) (w 0x253e352894f1481 0x1c2693cd270d49 0x3ad61338261055a 0x1c9a75bc3010fcd))) (q (q (w 0xa841328eb982a6 0x29b45b186a49d77 0x3af62938cea96c7 0x1fa442087010fa5) (w 0x3b060c9827e9d7f 0x1f643f78559196d 0x1c9a761c84710aa 0x2cb44144ec5897e)) (q (w 0x206c43488409d8f 0xc343f64ec99086 0x207469287e09d97 0x1f8a766c81b0f96) (w 0x20a43e6882b1a4a 0x3b3e66b864e9a4b 0x213a3bbc9b90eed 0x1f64423885515fe)))) (q (q (q (w 0x1cfc3cb87650ee6 0x1dce70884c7111e 0x26e61788a991c71 0x1f4a54cc1db05b5) (w 0x1ee264dc84b1936 0x1f43404ed18276 0x3b4e18687e68d03 0x21726b3cd670fd5)) (q (w 0x210a76ac8550aa6 0x37da76bc81b10d2 0x37de42488431da6 0x23ee4ee855311f5) (w 0x1fa276cc2f50c01 0x3540144edb861a 0x3b76236846f0782 0x1f4a76fce650c0d))) (q (q (w 0x23ea770c7d10ac6 0x251c3f44ee38a2e 0x218614688609dcb 0x359a773c1890469) (w 0x3ba63058ee513ba 0x3b92753cea70c0d 0x2e8a775c6070ac6 0x278c3ec4eed832e)) (q (w 0x3bc622a8c7a9ddf 0x386461d80231861 0x24643e04c3b81be 0x3b4676884b29de7) (w 0x1f244058a6d0fbd 0x3bde3618ef58fe6 0x17a44094ef98f46 0x3bf644787971df7)))))) (q (q (q (q (q (w 0x200c70d86c514d9 0x21243ed88510fe2 0x17b417188028d8b 0x39d673a88009dff) (w 0x1f82780c16b04c9 0x3ad2781c7cb02f2 0xc1c56a4f0585e2 0x3c265d88e549e0f)) (q (w 0x2042785c97f1081 0x36c2394f0d8b96 0x234460d4f0f806e 0xb6411581de91a3) (w 0xf0c1788f1185aa 0x9c68a4f1388e6 0x3c561d180369a2b 0x38e278bc3a3001d))) (q (q (w 0x322c2194f1988ea 0x32bc2264c8b885a 0x4241e1848a9e37 0x2eb416a84731aea) (w 0xa278ec0dd1122 0x11bc23680d5073e 0x37478988909e3f 0x3c866ba84329e27)) (q (w 0x39724a8c9510c11 0x233c47f8dfb1836 0xc8c190803691ff 0x3c5e78b846c9cbb) (w 0x216a791cd7508dd 0x3994304485b9d96 0x359c2ac8ed29d97 0x3c826b3c60b0c0e)))) (q (q (q (w 0x22c0074f2180de 0x2a361718a8c9e4b 0x3c9e3fe88710fd5 0x1eaa794ca410fe9) (w 0xdf2795c2970532 0xd561f2843706aa 0x268e39f88e91345 0x2cc2796c3e117b5)) (q (w 0x4e425c4b31893a 0xdb429884c69e5f 0x3cce5e985ec9e63 0x33a2608cc1f1821) (w 0x8f46504ce983f2 0x32861d083d2847b 0x2f7279ac8871b49 0x23a460f4bdd91d2))) (q (q (w 0x7540144f378efe 0x5dc2b784d49e73 0x21ac60f862e82ef 0x12e279dc49b093a) (w 0x14cc79d4f3d87fe 0x225c46785e919ae 0x1e143be88e917ba 0x3cc43174f3f8efe)) (q (w 0x12e41dc84c69e83 0x1dfc39f813b198a 0x3ca7a1c7870e6e 0x196431786b50486) (w 0x3d16304856f10d6 0x47a1805b0849 0x23647a28b31003a 0x190c3be88cf0efe))))) (q (q (q (q (w 0x126c43586690f12 0x35479c4001893a 0x7617882d505a6 0xffc1b683bb098d) (w 0x12c408986590e0a 0xf6426946698966 0x10cc73c8e069663 0x381e2378c9d1912)) (q (w 0x36927a2c2571765 0x219c5db4f479aea 0x37400748679696 0xffc09984b49e93) (w 0x349c3ff4f4b90d6 0x3d3e1ff84b09e9b 0x3a608c30f1821 0x3d4e2618f518982))) (q (q (w 0x3d5606d8bad1e45 0x21347abc56305cd 0x1c1c7a54f59908a 0x2c4c258862f07b2) (w 0x3d6e5d885fe9e97 0xbbc12381d51cbd 0x34f669e80289cbf 0x144c2bc857b1e1d)) (q (w 0x38aa2bdcd3d0742 0x143e1d2850f0806 0xa428780d508e5 0x16fc2bc8dd48a1f) (w 0x143c1d083c908e6 0x76431084f51cbe 0x143e27a8e5f0af6 0xa4178810704d1)))) (q (q (q (w 0x98416784728af3 0x6cc2bd85790742 0x13d472f850f035a 0x6b627a8e5f1b4a) (w 0x1dfc4748a551025 0x1fca0d6c1ad0b96 0x1a943fc41b38d4a 0x5940e9820a8a1f)) (q (w 0x3cfc3fc41d3801e 0x394c0d782628af3 0x34dc2bc457b820e 0x6b640985cb035a) (w 0x172c3bf88e91df5 0x25fc79f88408af3 0x172c409877f11d2 0xbbc74041ad835a))) (q (q (w 0x75464781d294ab 0x34de29d8e5e83a7 0x19a20d6c1ad1021 0x233c39b8cd71266) (w 0x1df43c3873f112e 0x20142cc877f0f0a 0x19a640581ad0b96 0x1e0a6d2c1130965)) (q (w 0x397e3f98e2b90f2 0x3d1a334c6691021 0x19a627a86691a6e 0x216279fc1ad1cbe) (w 0x3cfc33481ad1e9a 0x181c2b1880c8cd3 0x6b440588791e7f 0x3d5c4064f4d8cd2))))))) (q (q (q (q (q (q (w 0x3d347ac88589eaf 0x74a0d6c1ad0cd2 0x130479a82f5048e 0xa3400041d38a6e) (w 0x2ec40b58e9d0fbe 0x18140f0819b0b32 0x3aac30440018ade 0x11ec44380010cd3)) (q (w 0x11b2000c77d119e 0x20140008e8d9d1a 0x202c2e581d30a6e 0x423b8e8c8003) (w 0x125c40340018a6e 0x6b400084f49d1b 0x331409d805a8003 0x3c027844c9e9b))) (q (q (w 0x600088109eb3 0x397a7aeceab0c15 0x40d684f503a6 0x74e3c187f68003) (w 0x2562000c0011021 0xdf41aa8e5f86d6 0x127410d86390dee 0x26fc4d984970936)) (q (w 0x233c40688051836 0x3cfc3c288970efa 0x172c3be88cf1016 0x361438d421b88ee) (w 0x6b60d680010436 0x233c10dceab1835 0x172a6c2c5cb0efa 0x6b46c248d191a2)))) (q (q (q (w 0x20444058001101a 0x6b600480708003 0x11ba6c2c40b0fc1 0x25bc2fd891101f6) (w 0x734169496f88ee 0x8ae11582d49e7f 0x16d27afc3a105e1 0x20522dac1d102d2)) (q (w 0x16b430040018002 0x1c1c0998f3c9ec3 0x3cf6326862f0cb2 0x135a7b0cf610bfd) (w 0x378c4414f6386ee 0x3d963268de39612 0xdba7b3c41100b5 0x27ac3e14af795ee))) (q (q (w 0x20b419b88309ed3 0x207c19b88229ed7 0x3fc08082629edb 0x3dbe52a8d7481ff) (w 0x9ca50fca1f108d 0x9ce4f4837910de 0xd84262815314f5 0x27a614e84491386)) (q (w 0x31d26a3cd470185 0x1a443a4f7185fe 0x3a7a7b9c6011c42 0x42784f759482) (w 0x3dde3a88c728003 0x255e52089570fb9 0x3de610282010369 0x17f27bdc3a7001d))))) (q (q (q (q (w 0x323a7bec47b05ee 0x196c2ff4f7f83aa 0x11b27c0c87508fa 0x2b141ca4f83878a) (w 0x166c5b3886a9f0b 0x8442d04b678aba 0x225c3b4855d09aa 0x7760ee84728423)) (q (w 0x3a7c3c05f001d 0x34d401b4f89811a 0x144c0ee85a89f17 0x15dc24584c30742) (w 0x4242bd41dd9a2a 0x6cc40941dd83ba 0x40ee84f48af7 0x3e3669a8e1283bb))) (q (q (w 0x7747c7c61b1a8d 0x16cc30941dd8002 0xa41d08ca11c6e 0x13d27c8ce430aee) (w 0x7740008f911a6e 0x76c4488f7a9f23 0x8c00e8d3d1c6e 0x42bb8f91004a)) (q (w 0x3e1c13241db83ba 0x130c0b582a90982 0x3dee1d0846c9c6f 0x77427a8e370052) (w 0x398416e8bc69c6f 0x16a417f8d3b006e 0x77427a887302d6 0x2f1e0008f8f1c6e)))) (q (q (q (w 0xe8465085b31a95 0x390c0008bc70052 0x1fda0edc1db03ba 0x39e42374bc78d4a) (w 0x2f1e5e388309a97 0x13042618e9708dd 0x3e320edc1dd03b6 0x15ec06a801d17de)) (q (w 0x1dfc4748539156a 0x3e3c0ed85ad0b96 0x19c7a8401d8002 0x130c0eec26703b7) (w 0x200271bc16b0b5b 0x367447687ef136e 0x33b4728807305fe 0x11ac03380511462))) (q (q (w 0x7ec2608513001e 0x21f47c78e3705ba 0x34dc2bb84c30efa 0xa469b8e0702d6) (w 0xe8423a846c91db 0x23b6721800111da 0x23b44dbc0231e41 0x7472184f50b96)) (q (w 0x2ad462489b691db 0x323a00ec01d11da 0x1842476c0dd149a 0x38642194a318aee) (w 0x1dfc474857a949b 0x186c71bc5cb1c0f 0x3c6c2394e618002 0xdc74bc12d0256)))))) (q (q (q (q (q (w 0x399a7c6c5851e43 0x172c3bf8f8f91d2 0x3e4e409801d1f23 0x184a7c6cd351f19) (w 0x221a7cac5850656 0x198c7b04f979bce 0x39847c98f97138e 0x25fc40946638002)) (q (w 0x2032730c8e9138f 0x1dfc4e3c8e9138e 0x186c00e85cb1ec3 0x9b44fa401d8002) (w 0x34547894f9389ae 0x23743084f979122 0x198c2d483291a6a 0x322a000c001003a))) (q (q (w 0x25fc418401d9c3e 0x23761bc8d528cc7 0x3d926a9c54f1405 0x44084f9984aa) (w 0xcb41958f8a8003 0x3e6e2c286129f17 0x28c27cec49910dd 0xbbc2da4a318c36)) (q (w 0x3e7e1cd846c8b6b 0x3862526ca4d08dd 0x3e8623784330256 0x1fd478187930fc1) (w 0x3e961e184729f47 0x3a7d3c0fb05f9 0x21527d4c3291e3a 0x102c3b74def9bde)))) (q (q (q (w 0x200441188310fde 0x3eae09586168edf 0x3eb67018e8f0fd5 0x134a7d7c9391085) (w 0xb8c6894fb1869a 0x23a4689c5e90bda 0x4b405d4fb38efe 0x93c6a740bb824e)) (q (w 0x3ed61bc889a9a9f 0x8cc6e74fb786f6 0x3eee00084f09f73 0x11ba515ca2b09a9) (w 0x13c4e784730786 0x273e1f98d58809f 0x16526acce7908e5 0x3afa73cc0330062))) (q (q (w 0xa7c04f4a6f94de 0x212c57787d29d7f 0x3ef60b58e9c95df 0x3e627dfc8870bee) (w 0x27443fb4f9986d6 0x43c3564fc18fea 0x83e1a18345041e 0x1ab610280fb0051)) (q (w 0x11ca7e1c55118e5 0xcc00583a301be 0x3f1e19686169f8b 0x38ba7e4c32b0c2d) (w 0x3f0c40d4e2f8066 0x20a42a8882c9f87 0x3f364168c731f97 0x1ff27e7c28d0fd1))))) (q (q (q (q (w 0x341430a4fd19932 0x3f5623b8a4c9fa7 0x1f1a7ebc13b0f75 0x1aca7ecc7fd13c6) (w 0x93c1718bcd0602 0x1a5e34b81628d67 0x37b27edc74f0ec5 0x364237416582ca)) (q (w 0x355423940d9993a 0x273c6824d5588da 0x3f7e45080369fbb 0x3f763088fdd0c29) (w 0x5fc44d804910d5 0x134c26a89f706f6 0x2e0c44b836d06d6 0x93c20586610b8e))) (q (q (w 0x3f8612787de8093 0x1e547334fe38fe6 0xcb47f2c8131dee 0x34d43088585006e) (w 0x3eec277861d0c2a 0x20742b188249fcf 0x20342b188149fd3 0x3fb66578d549fd7)) (q (w 0x39c43fa4fef8892 0x3fc6005809c9ce3 0x20947f4851f1a55 0x34ae41187f5103a) (w 0x20327f9c15b1919 0x399c3c788cf0436 0x33ca10dcfe7102a 0x86c4094fe795fa)))) (q (q (q (w 0x5bc66d421b9016 0x1d243d089b31836 0x3a347ab4cdb9302 0x22d47f68b9e9eaf) (w 0x31bc2608e869fdb 0x98a7fac4c31d76 0x3a1c1d0848b0212 0x38d42608d5508de)) (q (w 0x3fd27fbc4c3089a 0x3fbc2254ff58542 0xbf40b682609fdf 0x11cc23680fd1a2a) (w 0x130c7fa8ff7195e 0x13bc7f785dd1fef 0x1f327fccfbb0436 0x3a346934b85970a))) (q (q (w 0x3fe67fc87f31ff7 0x1b415684550171 0x3a3457487b08173 0x647fa80b90f92) (w 0x3fe47f684ef0fe6 0x2054409821b1f76 0x86e10d8fbb1296 0x212a574cdfb1a4d)) (q (w 0x203a66dc33719b6 0x14c1324ff9866e 0x24144ea815b1ffb 0x344c3ca87410e26) (w 0x400610d84f29fff 0x2edc2ae82eb0f19 0x18ac4f18a53127e 0x90436d87670f2a)))))))) (q (q (q (q (q (q (q (w 0x3ffc40750038512 0x3f843324fff900a 0x201a7f0cbcd0f2a 0x40041558fff9ffe) (w 0x4016409821b1f76 0x1f2a704ce091005 0x1d1c5014a8d951a 0xcdc40a474793c6)) (q (w 0x1c9a803c21b101e 0x342445550099d0e 0x18547ee86111d2e 0x3eec10d8fef0bae) (w 0x3a5e80290071157 0x204a7eec2a11fcd 0x27fc4424e979d2e 0x22ec47c816f05fe))) (q (q (w 0x1fac5788f269fcf 0x35d2578c84b0faa 0x3c0664480671e02 0x3fd42608e6d001e) (w 0x2052802c2a10986 0x113c7224cdb99b6 0x401466d88129c8b 0x341c2c48dce99b7)) (q (w 0x3a802c6150c22 0x175c218900780ce 0x130c2608e6d200a 0x37446aa88f8a017) (w 0x27a806cfc506c6 0x2e8c132832d00da 0x13140ab81531176 0x270c72189b7201a)))) (q (q (q (w 0x86c66d88ab2016 0x22ae7dd82a11d2e 0x336e732855110a1 0x18543088e2f1a09) (w 0x13047808e48a017 0x403e7dd82ab1c93 0x3d5c40a50119c86 0x3a5c8088fed1026)) (q (w 0x3de27abcfbb2002 0x37a808c75d02ae 0x3de423981990062 0x3c8088e8106c6) (w 0x175c43180172022 0x3c044db8d752016 0x3eec1558e43201e 0x3a5c45590011eae))) (q (q (w 0x175c30a40df8436 0x390c06f842d1f42 0x37e74b8fbb1eae 0x165a10dc3d10a99) (w 0x156442e454d8066 0x370c007459790aa 0x32742368caf0986 0x11b46578e349157)) (q (w 0x28a45464e9788de 0x37e06f880a9453 0x187c6f388871b19 0x364428b87ba951b) (w 0x1ea43b4864313c6 0x3c061838a410f4a 0x145c4f18ba70991 0x145c55c4ba790a2))))) (q (q (q (q (w 0x2e9e7808ba69eaf 0x1f4c52085171381 0x3b8a5d3cba70fb6 0x1f1c3fd84970482) (w 0x2e9a771c7f71006 0x2e9e7718cf302b6 0x3c0640e8b2d1055 0x13ca7bcc51713c5)) (q (w 0x40067dd80df151a 0x982578ce6515e1 0x2a34407500f840e 0x3c22809cfbb01be) (w 0x11ec23e888702d6 0x175c6a3871b1386 0x3c267dd80df1fde 0x367a650cca11d15))) (q (q (w 0x328428a853d10f6 0x4b41988035080e 0x13540b788bb1746 0x29043d1874113fa) (w 0x351c7df8a8d0ab2 0x367e7bd8bb09943 0x3eec40a8ca10fe5 0x3efc64e837501be)) (q (w 0x404c80080df1a8e 0x201c4ca84409943 0x33740e184c91d1a 0x1d4440284d5115e) (w 0x1e843a0871f13fa 0x1fcc28b8a410f46 0x203440a8fe700e6 0x404c6508f7b99b6)))) (q (q (q (w 0x66c06f8a8d1e12 0x3a02650cfbb2002 0x3a5c23d88871762 0x3c267dd82ab01be) (w 0x201c3ef8fb7162d 0x201426984d51d1a 0x29043d1871f13fa 0x20547dbc7f30ab2)) (q (w 0x3286650880a9fcf 0x40047848fe71015 0x1082650cca12026 0x3dd47744b87970e) (w 0x3c267328ef70f46 0x17f27bac09918dd 0x11ec4438bb1040e 0x402c1508cf2a003))) (q (q (w 0xfc423690011b46 0x351c52b86151a0a 0x3eec6508619151a 0x3a748054da381be) (w 0x11ec8008bb11b46 0x351c68283f108da 0x186430a8a57151a 0x328665080df1f76)) (q (w 0x368e2eb8e430859 0x37c65088a708ee 0x125c69340df9f76 0x1f7469889489943) (w 0x2122809c8031002 0x2ba63fc884715d2 0x204a650cca1102d 0x27227fdc8151ff6)))))) (q (q (q (q (q (w 0x404c3fa50158516 0x2ba41508ffb0fee 0x1a9477b8794a027 0x1fcc15082ab1026) (w 0x2d842874ef78bc2 0x211c4248ea10f72 0x37c77b4b618ff2 0x3fee7fd87f29def)) (q (w 0x90c0f681e90991 0x190c32c83470d6a 0x12742b7819b0e82 0x4ec3ca879b07d2) (w 0x349c183894f1fee 0x34ac3d982e30d4a 0x176c2cc8823104a 0x7b67fd84531dee))) (q (q (w 0x22ec11780330661 0x370c04c872b0712 0x98c08380710016 0x171444a82629a57) (w 0x11347438c30912b 0x130c2398caf074e 0x225416280bf1fd6 0x1e543c787130d96)) (q (w 0x7b417186a5129e 0x357c7fd85db060e 0x20544098ef71a2a 0x7b67fd8fef0fe6) (w 0x1ee4695828b0fcd 0x357c2ed845316c2 0xab45b04ff79a2a 0x3fdc2f28b61850e)))) (q (q (q (w 0x405e15785e49fef 0x3fdc574501988a6 0x7b677b81ed01be 0x1c2574c2a11a55) (w 0x3e9a695c04d01f2 0x9941318ebb02d6 0x3a5c77bc46f1a56 0x3e9e06f85e508a6)) (q (w 0x98c1328e170d59 0x3e9c7fd46ad9a56 0x1b042c94ff783da 0x404a7fdc24f0da2) (w 0x1eaa809cff70b32 0x190c5a487ad14da 0x1a943ca879b0d86 0x1fc45b187daa037))) (q (q (w 0xa8474b4b63a036 0x7b68098ff703da 0x7b431180df0bc1 0xaac1568b629fef) (w 0x2d8e70482870542 0x217415082ab1d85 0x7b47fb8b6116c6 0x93c4e487ac83db)) (q (w 0x1f7450187c696c3 0x3e8c20589f516c2 0x1b0c4fe864316e2 0x399c3ca878f0f36) (w 0x2ebc5364b639016 0xab45b14ec3849e 0x153c4a582a10556 0x3c842f0828705fe))))) (q (q (q (q (w 0x34d4454858501be 0x204c0f6861d0c2a 0x3a4c80a87e083db 0x18c2458ef696c7) (w 0x3a747288a7b1c2e 0x241474c815b16c6 0x1e543cd87410c86 0x1ecc17185270bd6)) (q (w 0x2d8e0f687f5103e 0x33cc6ff8d151abd 0x56c68787e31dee 0x380c20589050f6a) (w 0x190c3ca87410cca 0x7b45b18d130f36 0x8146af846e9def 0x1ab4211805304ca))) (q (q (w 0x1c4c77b85c5112a 0x7b45b18d130f2a 0x24140ad826096c7 0x3e9c68a8d5f101e) (w 0x344c3ca874116c6 0x3ffa5b1c7f303da 0x17940f68b6308a6 0x343c3ef4b6381be)) (q (w 0x344c3cd86430f62 0x2d8c3f982ad0542 0x190c68741ed83da 0x7b44094b638f36) (w 0x93c14589b083db 0x3bde15085e09363 0x1792790cf6d1049 0x1afc4d84f6d855a)))) (q (q (q (w 0x1f843d989c90d7f 0x1f843d9828b102e 0x49c09f4fa39d26 0x38bc30b4fa78216) (w 0x18447c686149fef 0x1a946018b489f1b 0x3ffe54681ec9693 0x3ffc6a382a12015)) (q (w 0x7b406f86190bc2 0x3b8e77187fca027 0x2bc642b8af11085 0x1b147328ef90cd1) (w 0x404c06f89d715e2 0x19a606f8ef71ffe 0x126024849913e5 0x1fc47df82a1174d))) (q (q (w 0x215c66d85170092 0x200c3e18851164a 0x78441988251092 0x321c5204049910e) (w 0x26f2578c7bd1bf2 0x1ecc40e8497190e 0x3ed426a4ba7902e 0xfec09d87b90f5a)) (q (w 0x2cb459084b3087e 0x27f438f840b092e 0x29043d387370f46 0xf7c1a7886c9643) (w 0x1e403a817f199e 0x93c145817d04e2 0x1354495851718e6 0x20a441587e30f6a))))))) (q (q (q (q (q (q (w 0x1b0c4fe87511642 0x3c1c52087a30f42 0x98c4e1807080f3 0x1e45d3486d8542) (w 0x3b8a03cce6515e2 0x12443680791c5a 0x1262fb888708fa 0x9bc5f0849b10dd)) (q (w 0xa2c58c8c010966 0x1ef43f5813b049e 0x1b0c3d08843103e 0x29043d387370f46) (w 0x5ac0dd40799cca 0x176c00b8ef510db 0x24ac0b783770892 0x27f43618af19252))) (q (q (w 0x1e44058a410f46 0x1fcc40a8e651e0e 0x404c06f804915d2 0x7b42fb88871ffe) (w 0x1c4c44a40498cd2 0x37e452088bf0f46 0x210c40f8e031096 0x20547f38e650ffa)) (q (w 0x93c3324079855a 0x1e441487e70816 0x399452087a3100a 0x2c46374079902a) (w 0x1794130826302d2 0xab42fb88871f7e 0x1e47408ee295d3 0xab4574894d055a)))) (q (q (q (w 0x37c44385f70092 0x7b43348fff2026 0x1e61e285488093 0x1fc41278baf1361) (w 0x20cc40187c3164a 0x180403c846c8cd3 0x1e67ff81ed0092 0x1ef46fc86d70fd5)) (q (w 0x1f8236bce03105a 0x2c6640b87b31362 0x329428b821110d5 0x95c3d687e90c5a) (w 0xde4332824f04aa 0x24ac38f840b06f6 0xa2c4e54ba793fa 0x1f9a643c7e30f6a))) (q (q (w 0x102c5d38dfb1d36 0x1b5c58c8c87174f 0x1c7c321807905ba 0x1e8c3d287a90d86) (w 0x19a47328f071482 0x26f203ccfff2026 0x1f743fd8497153a 0x1fdc70087fd0f5e)) (q (w 0x2a7638f8ba68daf 0x349449482ab153d 0x27f43d28a9d1052 0x80c7d68a410f46) (w 0x1b0c7458b19040e 0x1e43d187a1004e 0x19a473286d71482 0x404c0248fff01be))))) (q (q (q (q (w 0x54c132407983da 0x34ac1b184c50cd3 0x1e4150846f08da 0xd8c26240798092) (w 0xa8475d826502ce 0x11bc2368d2b1d2e 0x2122024c04900f2 0x1e8203cc8571fce)) (q (w 0x3f9c3fe8f271f5a 0x3ffc80980791cca 0x102c1278aca8daf 0x206c41487e71482) (w 0x1e473286d70ff2 0x3dea03cd0131ffe 0xc1c40685171572 0x205440587f3101e))) (q (q (w 0x1e67ff901300f2 0x1e436bc2ad1299 0x2052024c0df0092 0x15645904079a026) (w 0xb844d68664929b 0x93c4fb8b1105be 0x2c644a687e3190e 0x1b0c4fe87690c86)) (q (w 0x29043d187a50f52 0x2ec4131494d8ab2 0x11bc2368d2b0742 0x351c1508ff51f7e) (w 0x3a6a4d6c1ed0092 0x1f9c3d1840b0e3e 0x383440d88291bf6 0x203c4d68f07129a)))) (q (q (q (w 0x25367ff901300f2 0x3dca4d6cfb7101d 0x26b45748ff51b3e 0x37c6a387f3129a) (w 0x3ffc0f6804900f2 0x3efc455494d9016 0x203a455cd471fea 0x37c57849ad9ffe)) (q (w 0x29043d189fd0d86 0x3fbc229880b0ab2 0x3a5c44389ad00f2 0x1244a68d471156) (w 0x3032024c7f303da 0x2a4a03cc61b1f16 0x5fc26a41ed892e 0x18324a6c5671157))) (q (q (w 0xe624d6c30f0ade 0x1a341ab843f092a 0xe662ad886a86af 0x5ee2ae817b09a9) (w 0x340a54ec499179d 0x36da54fc133095e 0x2ae667281850656 0x7c44cb84af0b4d)) (q (w 0x5ec44144af83d2 0x169e317864d10d6 0x30fa574c20918c9 0xed45ed435b86b6) (w 0x2c661da8f2c95e3 0x3c1a590c4770859 0x38ec64e4ba78566 0x30fe2678cda97b7)))))) (q (q (q (q (q (w 0x35ba4dcc0271371 0xdec4a24c65804e 0x3966bf80e4928b 0x3ba2643c4c11ab1) (w 0x166461f4ca58c06 0x333e2068468987f 0x396a66dc2a91bbd 0x247ba4d038982)) (q (w 0x232614b88c89a4b 0x3832072c00901c9 0xe8c7314d478c06 0x35fe29390029adf) (w 0x4620d0c2890341 0x1d543304119881a 0x10541bc8a649b3f 0x377e2a8881c94cb))) (q (q (w 0x38363ef87010f91 0x200271dc61d1f35 0xf2c2dd4e099c12 0x149c42b43cb8b82) (w 0x31cc4d583948b77 0x398e1958e3a9cb7 0x2efc3524e9b806e 0x2eae5d587cc9dc7)) (q (w 0x16a774ca9d1765 0x220c09d8f078cce 0x95c12a8b130966 0x1cdc4f089d516be) (w 0x1e64389871f0cca 0x3c9e20586a50f2a 0x23a436889f11129 0x226c442489591b2)))) (q (q (q (w 0x29de4e18a7693e3 0x16a796cf870e4d 0x298a7b9c13b0272 0x298e30d8de7110e) (w 0x1d541088b2f1cb5 0x3dd628b8551111e 0x2b327bdc0491021 0xa245e44acd849e)) (q (w 0x39fe73f87ee9f17 0xa1254fca9f0965 0x17f2685c2811a16 0x11ec23e82f71222) (w 0x19327cdc61f18be 0x26b4617865916aa 0x1cd43b387a318a2 0x2d56205872106f6))) (q (q (w 0x134c588837906dd 0x31461688512985f 0x11b42398d150436 0x86e08a83a50b12) (w 0x3ea4787c3a71e1d 0x3ed606d8a990062 0x2fbe7a980dd17dd 0x3d4e01b83291f69)) (q (w 0x16827becf7d0bf5 0x1547ce4fb78476 0x279461684d506d6 0x1c7c4fe84c7184e) (w 0x1f420587410cfa 0x16434089d493cb 0x1a0609d8a9d0f1a 0x12ca616cf2f0c5d))))) (q (q (q (q (w 0x229430a4137826e 0x18747cecd351e5f 0x1684521834a9fcf 0x3ffe19486149487) (w 0x263e152898f19f1 0x77a801c37909a5 0x1d842b95013975a 0x4547da80368ec3)) (q (w 0x2bc427e501597de 0x125424c86390e06 0x407644a87a0a037 0xbc401480d51e21) (w 0x40864978846a03f 0x206a497c92f0fdd 0x3dfc0074f219e42 0x202a7bfc2f31e6a))) (q (q (w 0x3fe640988151ff2 0x33a40b68205191d 0x408e09d87c2840b 0x21743ec8cb70fdd) (w 0x3d7c2395025908e 0x23b67a880dd11da 0x3d4626185c91ef6 0x9c0118ce91e09)) (q (w 0x1832782cf1105b2 0x221c78f4f5f9cca 0x3dec1798dff02d6 0x409e7a884c50b92) (w 0x1322814c8cf1d95 0x223c81488510a2e 0x37e44ea870f0e2a 0x3d5c3e548899112)))) (q (q (q (w 0x40a640f8825103a 0x3aec03980531111 0x40a40ad82a118de 0x3ad46748c7505fe) (w 0x270c1798f0501aa 0x3d4481385c91ef6 0x399465b87c89113 0xab46fb87df102a)) (q (w 0x3d7e24b8f5e9bef 0x21443f88e1b0fb5 0x22e47af884910ae 0x14c4ea870f119e) (w 0x40a44448df70e4e 0x3ad46748c7505fe 0x270c8138f0501aa 0x3d442e48f7b05e6))) (q (q (w 0x222612f82d890a3 0x1d72428c8511ff1 0x17247bd82f30542 0x27047af4df790a2) (w 0x56c0a88c7505fe 0x1b4c28a8a851d6a 0x3dec1798f510012 0x3ad24e0c8510b92)) (q (w 0x2423e888702d2 0x1f6c61f87469e0b 0x145442488570fe2 0x37dc78286d31382) (w 0x17247bd82f31b1e 0x2152428c8511ea2 0x151c4f149c19dde 0x21447fc4c3f92fe)))))))))) (q (q (q (q (q (q (w 0x7f46478eb490a3 0x17fc54288872002 0x37de17986190bfa 0x792777c2530c61) (w 0x268c2a88733153a 0x12e20f2c813101a 0x8ec11f87350d02 0xa2c09d8a4313ca)) (q (w 0x792340c7ef0f82 0x37dc407880b0556 0x17247bd8f5110a2 0x223c482881283cb) (w 0x98c02984230e2a 0x223e1928ce48e2b 0x301a0f2c1e51009 0x33e40f281970462))) (q (q (w 0x17247bd88510542 0x21441508cf902ae 0x1f624f2c5c91ef6 0x1f6267cc5510e8e) (w 0x1e542f8884f1c36 0x108c38787131172 0x24be810840b125e 0xb74130815b0e29)) (q (w 0x38443938053125e 0x17247bd88511bee 0x279420581e51ea2 0x213c2a886808e2b) (w 0x3c167eb8c9a8d03 0x230c7828a9d1ee9 0x1c7c4fe87370c86 0x1e543cb87990f36)))) (q (q (q (w 0xdac20586810be2 0x1c2a340ce110ee6 0x1ee451b82411806 0x1a0442087d1108e) (w 0x213c67c87ee8d03 0x1d047a0886a8ee7 0x35fc24a84990aba 0xba417589ed0e8e)) (q (w 0x102c3dd87d30fd2 0x33e639b8a9c9807 0x1e641b583fb1eea 0x28dc4348a510f2e) (w 0x1dcc2058c030aa2 0x94c128888290d3 0xdb41b5864d1a36 0x211c76482e905d6))) (q (q (w 0xab434088690fce 0x384422f8715050e 0x17247bd88511bee 0x279420581e51ea2) (w 0x37a477484d68e2b 0x27f439b825304a2 0x5e43ca87991a36 0x212c3f587d512fe)) (q (w 0x2946708884310aa 0x300e132874110f5 0x24bc2f880530f2a 0x1d0c211492f8ee6) (w 0x98c0ad8053120a 0x102c49782dd04c2 0x21a434047738ee6 0x38443b98287055a))))) (q (q (q (q (w 0x155c61a468194a2 0x1cdc31889e3153a 0x1e5c3cc82530ed2 0x3b5c4bf836b1a36) (w 0x21043f387d1108e 0x294438a81410d02 0x384422f840b13ca 0x17247bd88511bee)) (q (w 0x30fa340c1e51ea2 0x207441187cb0aa2 0x794340881b103e 0x3dec4288df71c22) (w 0xeda0f2cf510b92 0x193432f86f9029a 0x2c4c02183790ca2 0x1d4439b8b2d087e))) (q (q (w 0x1e8c3d087a70e3e 0x181c45f85230a42 0x37f44278e25128a 0x10fa340c40b10ba) (w 0x1c7439989ad1e96 0x14cc24b88951a62 0x102c340877b0a62 0xde40a682588d03)) (q (w 0x2cb421f84ff0086 0x1e8c3d0871f0ea2 0x213c71288bf03da 0x1c56205885d1bfa) (w 0x2754029887b04c9 0x17a43ca87410e26 0x187434087150ee7 0x2a34155826b18ee)))) (q (q (q (w 0xacc7a881e50b32 0x214622f85c91ef6 0x1e845968a1d1249 0x212442388950e3a) (w 0x31dc30e885110d3 0x102c0f282ab151a 0x10fc58988dc90a3 0x1e843d3871f0e6e)) (q (w 0x22fc29185210f46 0x21746fe884f1292 0x407477248dd8816 0x23743bd851f092e) (w 0x1bf246ec40b0d02 0x13f41bc839518ae 0x1c7c3a88ac7087e 0x22fc3d187a10e26))) (q (q (w 0x1fbc4a48e25128a 0x102c42e8dfd109e 0xe5458c88bc917f 0x23743b988be872b) (w 0x3dec159845f0ee7 0x214415585990b92 0x22f60f28a8d1ea2 0x22fe6fd851f13f1)) (q (w 0x212442087e7108e 0x7945468f51117a 0x187453c485190a2 0x208c24b82e6917b) (w 0x206c4128fe9103a 0x2a347a888bd10a2 0x50412c42e783ca 0xdac029803f0e4e)))))) (q (q (q (q (q (w 0x1e5438989e113aa 0x1a0438a8d1b0bd2 0x21a4150826b08be 0x17247bd82b30542) (w 0x3d4420582e70b32 0x4092340c1e5151a 0x3b9238ac85d1c4a 0x147c3bd84971a62)) (q (w 0x125c0f68ee490a3 0x1f0c02c8c2890d3 0xdac01f88690fb6 0x233c4f08ac713aa) (w 0x1e543c787410e26 0xab44288d1b0bd2 0x1dce38a840b0ee6 0x212442088bf0fcd))) (q (q (w 0x117c34087150ee6 0x3d442e48f7b0566 0xb9c0f28a8d0b32 0x7942e48f7b1fce) (w 0xa844d187a08d03 0x3f9c4128ecd03da 0x1a0440d881d1046 0x3d440f28a8d05ce)) (q (w 0x2faa0f2c5c91ef6 0xb9e210825304a2 0x1b822e4c7130cca 0x18bc3cd813905d6) (w 0x2ab44a3886b1e76 0x7944034681861a 0x1b8606a848a83cb 0xa0a38acabd19d1)))) (q (q (q (w 0x26419188f71236 0x130c007872b01ba 0x3df23b9c2a50982 0x24c4b248519f02) (w 0x22fe11381bc90d3 0x23762248caf08d9 0x11ca476c4c311d9 0x112c1af88f79732)) (q (w 0x145c3f549058892 0x5ac6ad492f8fd2 0x38846ff800f00d2 0x251615782f30eba) (w 0x1f424b2c4f31ed9 0x25924f2c8431ef2 0x27fc4df4945928a 0x27fe1908d0c92cb))) (q (q (w 0x7944a288ed13d1 0x17dc13c82d293d3 0x13cc46e85df0bca 0xd8400781590896) (w 0x27a60f289e90892 0x11cc23780331a3d 0x112c4828b99013a 0x23b40f2894513d2)) (q (w 0xfd423d8408920b 0x11ac38d494588da 0x5646db82d90bae 0xd8c17b800f030a) (w 0x26c01b89450736 0x27fc2298017089a 0x36644ec4945854a 0x25144f4c44706c2))))) (q (w 0x27409689b8928b 0x2592528c453089a 0x1f7c405880d061a 0x1c41bb8a5092cb) (w 0x3a5c23e888712ca 0x25960f284531386 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1117025214377279707),(3,224854557343762),(14,1117013668565532885),(16,224855228514332),(23,222656339492894),(36,1121522765751025850),(39,1053962723153600659),(60,140204713058487),(68,873787398823288983),(75,968380583385489559),(81,534854781291855223646099546248),(83,1585318747558830101),(92,75263528436841001277137032),(93,7969853728537095381128),(96,119686534176229797346508827),(97,140754468823260),(108,1058466873409290399),(111,128108541468858),(114,9335034398176925941915),(120,102770500975310554949681181),(121,1441185969377509405),(123,15384854791045540691988),(127,12349350045),(129,972894628306198681),(130,130305819607204),(137,210015244001311),(138,140203504820414),(139,1270064574820999191),(140,8458710629300250970653264991240213),(146,9297996782744386895935),(152,12987768866575594233864),(154,11806479187917081387033),(155,193520354959385),(178,64080005194562716258500754),(184,1396185707164540963),(187,1612358492499599401),(189,1612350795918204963),(193,6004321182253668927820097734909960),(208,6490995070208541939826002567290921),(209,968378385838825625),(214,954852741670437013),(217,25502892157),(231,8707921659766834151599),(233,14094276344897459699798),(237,129206911778965),(238,1058463023038234786),(242,1121522765751042260),(243,114859537981652103437107245),(245,11216124833512066236456),(246,1720444883825385559),(250,1914088669464338473),(258,8080516169785152913555),(263,3568263526443546791099684667418792828747341842),(264,1914091971288031279),(267,1342104577746755623),(269,631425591217675283540328702139),(272,128452426897000134244384806),(273,16107577515),(277,846779546028302490),(286,11806479191216153272361),(300,2435231456198285082642),(313,3456780219553411539566404727101804398355070994),(317,824250551969702036),(333,819747501359702073),(355,6369374840931900075437192479227932),(363,995399983804268701),(370,1747605571018563643),(371,14648246065133437509683),(374,4575134837390646280220),(376,13691756731),(379,139101912670395),(393,1765453939111059511),(394,544996034964029478),(397,210015244214303),(399,115463853326510728799469599),(410,69827377963095),(411,69827377897575),(426,179226771349575),(427,71286544731605811105251309416549482563),(429,119860593516741),(435,6896229738623997239905925789351954),(458,56831190270017210751710125986941542466),(460,14462756321575989264414),(475,896368328881499156793367478314),(485,9445818464106941366448),(493,1657386792527847503),(494,210015244394575),(514,1135039062191276241),(530,841824919265624663074185379860),(577,138553297944788),(579,1144046262788374758),(591,1540287703517159503),(594,1720444883556851791),(596,1860056470931521615),(599,111232981829712046639652901),(626,8818584116956870533279),(647,1711494314721255526),(662,11806488233050225582105),(663,1657393389933281325),(674,138554573168874),(675,3121521),(678,1144046262788341919),(696,33854018603831621241389086),(700,16912425068),(701,25503432890),(712,112161730027669),(713,11437553330685045260313),(715,9372081028500267327591),(723,59485244978699422901676454855594704914),(724,140203907686590),(726,129206911991972),(727,1148557009912471767),(730,9482711949502561231011),(733,1144046255204180077),(739,28991701042),(740,1896233701886017591),(745,25233924151),(764,9335137999114189865113),(788,2435168398105980977170),(789,1441182670775517215),(790,216058464321554),(791,216059135492124),(792,218257487577106),(793,220456510832658),(794,222655534088210),(795,220457182003228),(796,224855362748446),(797,27985420396),(798,25569361956),(799,3481897),(800,3514709),(801,3547457),(802,77076917067184301919101074),(805,3252489),(806,213310356422684),(807,2878034374362090684444),(808,217708402933788),(809,220457316237342),(810,222656205258780),(811,8560329682881567023240),(812,213860246470686),(813,1139541013624758459),(814,217708537167902),(815,14646976032994008252434),(816,28454830130),(817,1711506411228061782),(818,28253503538),(820,12349366420),(821,3252501),(823,3350805),(824,3186967),(826,3252503),(828,3350807),(830,3449113),(831,3514649),(832,7748194943146726485874696465530924),(833,3186971),(834,3219739),(837,28723265586),(838,3514711),(840,3219749),(841,3252517),(843,1841996439535001634),(845,3252519),(847,140200350539951),(848,819742003801809045),(849,3449129),(850,25502392379),(851,3186987),(852,3219755),(854,9298113878537547243672),(856,3514715),(857,563009331009085466),(861,3383643),(862,3416379),(863,1445703313101611033),(865,3449143),(866,628944270603760678959393521777),(868,3547447),(869,3383611),(870,3416411),(872,27985068082),(873,139104060407995),(874,195720317870121),(875,136904768675993),(880,76170481083007097946726555),(881,3219787),(882,10441334570166161858626),(884,3252549),(885,3318085),(887,3187015),(889,3252551),(890,3318087),(892,3187019),(893,3285329),(895,3318091),(896,4169428064409286533161),(901,1441184869328953369),(904,544982288719872020),(905,3449173),(906,128654538793125),(907,100616656699542),(908,103372529658065006959230998),(909,140754468700379),(911,3449175),(912,4058747618660606165062),(913,11806479219253901189161),(915,101166345371796),(916,117110337765523),(917,968378385838825619),(918,118761551593629),(923,3514721),(924,100066833662009),(927,3416421),(928,3449189),(929,2924885),(931,4169459615997909983273),(933,572017632728301606),(934,66527836299334),(935,3383659),(936,3416427),(938,3481963),(940,37480832969676653955743772),(942,12617973923),(944,38085295888491167932071966),(948,3481969),(949,108208232837426736717086790),(951,124830888998110492875997308),(952,1720444882952609847),(953,75264303227131838059700393),(954,1720477324451766366),(955,68726657941564),(956,13355951675504417628234),(957,1144042956669296749),(960,69827109281817),(961,210015244501051),(965,1053942376752324662),(966,4169328977519896150044),(968,15905824889),(969,11437260581316170539046),(974,3137905),(975,139652608213087),(1064,1153060608600137915),(1069,1144050657008746559),(1071,12617809977),(1072,100066833408057),(1073,118761551593625),(1074,66525956866098),(1075,8388976681),(1076,7932928714643200041113),(1077,215509513912350),(1078,8560118007651766681736),(1079,31132717844420014532444178),(1080,1720444884026351671),(1081,129207382008015),(1082,139104127639708),(1083,4132435506966810705950),(1084,3137657),(1085,23892107372),(1086,3383607),(1087,4464575970687882510377),(1088,2804202360970796040210),(1089,213859441066002),(1090,1612350796187099174),(1091,139103053766828),(1092,842266599880867989),(1093,93695551328666912121307177),(1094,93694961032856553415655449),(1095,9408681751889541669027),(1096,120960977428627),(1097,140203705983135),(1098,1878102208072556626),(1099,3481959),(1100,33249260347935453385998374),(1101,31133049939862585220587543),(1102,8120729636),(1103,140204713058542),(1104,140204713058511),(1105,23892369444),(1106,140201558532283),(1107,140754468692181),(1108,140204444623086),(1109,1612349146650828847),(1110,210564866211899),(1111,1630365194897940522),(1112,131404995747998),(1113,1342104578082299938),(1114,136903627808918),(1115,11437247068867953836070),(1116,3383655),(1117,136901479940246),(1118,140204444623017),(1119,72241877839982844467003528),(1120,3137879),(1121,13209409044479287640143),(1122,544992184458739750),(1123,102815747006615),(1124,544997684701659177),(1125,3088743),(1126,8389599345),(1127,3383679),(1128,572023680311025726),(1129,69827109437495),(1130,4686017992406457630776),(1131,136904768684201),(1132,3416405),(1133,572023680512278584),(1134,1035948875272880343),(1135,544983389372448824),(1136,210015244476478),(1137,1153058408234655928),(1138,1121523864994226360),(1139,27985420348),(1140,3416445),(1141,25569468471),(1142,15772377275),(1143,68727597400120),(1144,127008023011478),(1145,1153061708514517182),(1146,990910679573176515),(1147,986399381283602583),(1148,136901949841558),(1149,4685981960860928294960),(1150,139100973129882),(1151,15238064573655093862462),(1152,4169446102448839639090),(1153,572023679236948024),(1154,5132066196407472402194291093889170),(1155,210015244378174),(1156,25703686199),(1157,544997681479884825),(1158,3449209),(1159,230905831211037),(1160,139104396091548),(1161,1720568580225490976),(1162,140754200232119),(1163,1139547611097522392),(1164,8120942617),(1165,113262516822174),(1166,25703464992),(1167,127005875314838),(1168,69827109437502),(1169,140754603008207),(1170,210015244443710),(1171,1148521271623344282),(1172,1612358493171146790),(1173,1612358493171146822),(1174,193520154107936),(1175,1080992565644075062),(1176,1144019321196175518),(1177,1720444883556876367),(1178,986392784549527699),(1179,136904768684215),(1180,25502392433),(1181,126457663250629),(1182,190221619224602),(1183,208915598811196),(1184,2941285),(1185,3383639),(1186,344407132413726161063275455679566712217746),(1187,210015244501047),(1188,210015244443703),(1189,140204444623083),(1190,1612347497383387183),(1191,69827377872955),(1192,572025879535648830),(1193,140754200363161),(1194,140754200232089),(1195,1720477324451766382),(1196,66526158405700),(1197,1720444882482847799),(1198,131400163336254),(1199,69827109306430),(1200,3407993),(1201,3121273),(1202,42041886266114733447355572941978255487),(1203,8121057316),(1204,76472638732914563931914398),(1205,70126220762173494508462216),(1206,4686036005152813965367),(1207,1153060609002791125),(1208,32342123319906909152313362),(1209,104576031423285595711430699),(1210,8389599340),(1211,68727597834347),(1212,23958888556),(1213,8389533764),(1214,207263646760980),(1215,25502392427),(1216,27985420395),(1217,68727597785143),(1218,8389599339),(1219,8121057348),(1220,1603418369159520364),(1221,186923084324932),(1222,1261038683667218452),(1223,886442146336653531891991691367),(1224,196828621758567),(1225,14428987415),(1226,3136320315491635994658),(1227,1441182670104338464),(1228,1441185969377484837),(1229,351322555464122401),(1230,1441184869865881625),(1231,195720653922372),(1232,38387453335714659312222246),(1233,229260523446379),(1234,1396148323836420134),(1235,208915598762044),(1236,1139547611097522360),(1237,195720251088973),(1238,1720444883556876335),(1239,119861129764959),(1240,1396163717200535577),(1241,1612358492768493606),(1242,136901815623844),(1243,120410819035293),(1244,104466155413652),(1245,210015244632151),(1246,1720444884228071511),(1247,1612358492768493638),(1248,111230473644515311555035244),(1249,15705358483),(1250,25233924121),(1251,27986460906),(1252,11806479191216354689049),(1253,11806488197316097802265),(1254,210015244476475),(1255,1076480721894891706),(1256,544983389372350514),(1257,8389533732),(1258,186922815889428),(1259,140754200363177),(1260,1121496923871953046),(1261,17181958255),(1262,1720444884228071518),(1263,193520154107984),(1264,186922815889476),(1265,1657386792662171689),(1266,111230030877621545312542822),(1267,12348530709),(1268,75263639126321989644787858),(1269,23623090201),(1270,423386199232012313),(1271,10920981429183024775176),(1272,7261382444898742603541810717843479),(1273,3468379744108913549337),(1274,27716632626),(1275,1612349146650828835),(1276,572025879401316407),(1277,544982289659396116),(1278,3449191),(1279,842274297670394025),(1280,3137847),(1281,1612349146650828841),(1282,194072325898295),(1283,69827109306423),(1284,69827109437531),(1285,140754200223897),(1286,1076489516310028442),(1287,9150544430646875717796),(1288,1040432681274646678),(1289,117110606168211),(1290,1612350796187099206),(1291,9187446923243293974664),(1292,27985420401),(1293,68725785460768),(1294,136901479096343),(1295,76170812710020874918305886),(1296,68727597793336),(1297,209465488818270),(1298,572025879535648862),(1299,25703718972),(1300,579420017652666564848669851707),(1301,209464347910182),(1302,6287802019077125185725624383627314),(1303,563016481123041336),(1304,140204713058539),(1305,23892369516),(1306,8634062628077853696147),(1307,208915598811243),(1308,572023680311025758),(1309,206716306710561),(1310,140203907735710),(1311,23622975513),(1312,210015244632123),(1313,34156213174231239150141472),(1314,9334912792741924946078),(1315,140204713058535),(1316,140754603040999),(1317,193520355221533),(1318,8117553797861740069022),(1319,188574767890526),(1321,1657386792527724585),(1322,102816686645417),(1323,140204713124078),(1324,15532581896262875619353),(1325,195720653414436),(1326,17114710079),(1327,23576045938027306682605586),(1328,1148556460089540846),(1329,140204713058523),(1330,463922444504686642),(1331,128656686538949),(1332,118210789105823),(1333,1121517267924459668),(1334,1396172513293557801),(1335,4746653355894328137726661757845563),(1336,1153061708514156719),(1337,71939646596765414036332702),(1338,15436726471),(1339,8634112170971282735253),(1340,140754200436905),(1341,954864287079399570),(1342,1148554810352271576),(1343,12988048106798344429600),(1344,139103053717676),(1345,1076488965346123938),(1346,131957302050973),(1347,1040435979809480854),(1348,11585127268431583174682),(1349,1040435979876753577),(1350,139104932995291),(1351,981901272838471763),(1352,1058450378654703779),(1353,1720444883825385566),(1354,1720444883825385563),(1355,140203505017022),(1356,1058450378587398298),(1357,210564866211900),(1358,23623032863),(1359,58492968653664808338704589555314737170),(1360,855787295844130979),(1361,1053958868621434964),(1362,12617996332614753345561),(1363,3121495),(1364,1540282755714834502),(1365,12617996332616565317663),(1366,210015244181535),(1367,115463853326510728799469615),(1368,130307832791211),(1369,1058450378654703789),(1370,132507057873052),(1371,963886874597425235),(1372,631421964144838831098360520840),(1373,1540282755714834454),(1374,1053937981793312933),(1375,981902380738797652),(1376,963872581214756922),(1377,4464503925738496786487),(1378,181973603860498),(1379,186922681647181),(1380,459408398442840082),(1381,25703366706),(1382,572008835225968695),(1383,421968579764885573702909716409178833223698),(1384,195720250761257),(1385,1022571721894742166133526904891),(1386,1144016572148334655),(1387,152287461081116),(1388,27505866598602031528951835),(1389,104465954168855),(1390,1153058408234410137),(1391,1153058408100192409),(1392,1153058409979633848),(1393,11437553315291949621270),(1394,2318613),(1395,23576857608285046507290652),(1396,15906611389),(1397,995415378645057725),(1398,28790472784),(1399,111230030895635943822016592),(1400,1486237360290619461),(1401,1441214007192395801),(1402,11806461204855593074729),(1403,25390320246294220619759646),(1404,3992318001811002084079546990054010034137038866),(1405,229254281846834),(1406,136903627563161),(1407,13577312604388932247593),(1408,1153058409375523029),(1409,4686017981958144327735),(1410,218259165700130),(1411,136903627808791),(1412,213860716535842),(1413,12175328514744127152194),(1414,1720444883825049647),(1415,1153060608599883932),(1416,202317723713613),(1417,23623090205),(1418,6198790603742216781847),(1419,1540282755446382614),(1420,1486240109874995269),(1421,210030344265807),(1422,234991013062446315211711203635423632230905448923070487),(1423,11585406543835483824178),(1424,1139531116745236676),(1425,1040449724778659998),(1426,1144031967324389459),(1427,14497275927),(1428,125736255201669285199405106),(1429,216059739791394),(1430,1540300897388240918),(1431,181974409265182),(1432,1612349146651041871),(1433,1540292101295194191),(1434,193519885475871),(1435,1540282755445907475),(1436,1121515618521759768),(1437,1540282755445858323),(1438,1153058408100200601),(1439,1765463286570541102),(1440,32039412254177979615510556),(1441,209465488687166),(1442,27985420347),(1443,208915598368813),(1444,572025876112670745),(1445,195721458720809),(1446,2629947),(1447,12765570287405265018909),(1448,193521630560333),(1449,13691838661),(1450,8518926504459893216379604709318684),(1451,2892123),(1452,1157564208361726154),(1453,1765458338164301890),(1454,1540282755446382662),(1455,1540282755446251587),(1456,792336636875809024012833980467),(1457,1715940181464768537),(1458,10256777031044749778965),(1459,118487717339029338749460558),(1460,2892097),(1461,2877989347712672481298),(1462,1663173),(1463,1612349146650714147),(1464,767592345487607844760214749240),(1465,1441185968840581145),(1466,208915598368797),(1467,1121528813870317752),(1468,4132435506966810689564),(1469,1720444884228071486),(1470,1720444884227702831),(1471,1720444884227678255),(1472,1697919189308506192),(1473,59379131383858),(1474,963886879764799528),(1475,46734747664434),(1476,1715923141182242890),(1477,1342130966160039973),(1478,1558297154224300058),(1479,1720444884026613839),(1480,9187518980837935972488),(1481,1765463285496799278),(1482,15503736978),(1483,1892498),(1484,100065961246871),(1485,140203236384958),(1486,178126521458757),(1487,136903627808966),(1488,2804103279580172009500),(1489,136901949841574),(1490,1148521271623344298),(1491,139650191056955),(1492,8744810636617775857818),(1493,529889116310761553898064273463),(1494,104466155413658),(1495,20871528498),(1496,16980213949),(1497,31133049908326391303356434),(1498,117110606332057),(1499,25502392365),(1500,860289795624386715),(1501,68726725165106),(1502,3136257265096450080786),(1503,25569247257),(1504,7969822187946138304648),(1505,1153058408301404313),(1506,65289927187889774153334920),(1507,1711506411228708950),(1508,11437553313642615029798),(1509,1139531116543770772),(1510,208915598770235),(1511,23623090207),(1512,210015244656719),(1513,1531271707766530077),(1514,1531271707766693965),(1515,8389599292),(1516,12684599417),(1517,1058466322043101370),(1518,27985420365),(1519,115465181766875636000579666),(1520,93696436745360302324047897),(1521,856739739813442738857416294421),(1522,1751970081485447198),(1523,1630372891680661546),(1524,12617982821817683206169),(1526,1121523315305283753),(1527,1148547112294113455),(1528,1144045709810909342),(1529,1612349146651156559),(1530,1058450378587496602),(1531,9482775010346799063275),(1532,186923084324884),(1533,562984042241654809),(1534,139100771614868),(1535,12988021098945347944480),(1536,229253879095315),(1537,231459546890348),(1538,1035932928931324066),(1539,140203705983159),(1540,131954214576300),(1541,188022595969046),(1542,140204713058494),(1543,115461787854213491823665214),(1544,114852638899377333298782252),(1545,4169328979169163591708),(1546,27985944701),(1547,1540300897656692758),(1548,8892402629997260054577),(1549,1720444883825385534),(1550,1148536114761744543),(1551,25502392349),(1552,188022595969094),(1553,117658147291287),(1554,968378385838825631),(1555,84628017358724685541613588),(1556,107598382784731776127565842),(1557,2804202359321729925138),(1558,1770108172972425260),(1559,7464813197139103896687627454808133),(1560,1121499672852316308),(1561,8154442768665032343698),(1563,102266259726501),(1564,140754468831445),(1565,9187316307309093937298),(1566,131954080358574),(1568,8120844338),(1569,1720444884026613847),(1570,990909029701664916),(1571,120960776315037),(1572,1941701),(1573,4169315483214023999516),(1574,51512250320768887432064321741725777961),(1575,963875333819523218),(1576,71939794188730202729177243),(1577,981901827359596693),(1578,544997684500004920),(1579,15386372533259505950771),(1580,767598993546580010801077567526),(1581,14463967798669093511201),(1582,1153060608600015004),(1583,1153060609002799291),(1584,14757656484240582467602),(1585,572023680042491989),(1586,140754468315284),(1587,1121517267924459716),(1588,120960977199251),(1589,227056533954630),(1590,136904701575337),(1591,8486331036854419472534),(1592,112162736898212),(1593,1630365194897940554),(1594,139100973129898),(1595,1153058409979240617),(1596,837769594638147638),(1597,120960776315033),(1598,2924887),(1599,1671365),(1600,186922681393172),(1601,4706088535477877643381044008992904),(1602,990912328102273171),(1603,129207314759839),(1604,120960574849171),(1605,1117013668229980356),(1606,195721459228708),(1607,986391685037899923),(1608,186926976655445),(1609,1441211808303480877),(1610,120960977133715),(1611,954864287079399575),(1612,66528037658660),(1613,792354169325653143197533536288),(1614,129207382008003),(1615,131405465313438),(1616,7896161296496068296763),(1617,210015244574767),(1618,14094393464879741657182),(1619,66526292648004),(1620,11437526295343385591830),(1621,671102870636609592),(1622,115465033918152339079446559),(1623,15436701895),(1624,210015244476471),(1625,572025879401291831),(1626,1751943139289276446),(1627,572017632728244265),(1628,1747458785142210588),(1629,25233924137),(1630,94569275646117),(1631,210015244501023),(1632,25636626463),(1633,104465886814358),(1634,193521361985568),(1635,1441211807900737568),(1636,66526158405709),(1637,210015244443679),(1638,9187564043225441697945),(1639,1558295504554115098),(1640,25300926532),(1641,11073953900),(1642,90717830389867),(1643,1720571878760570927),(1644,23019012146),(1645,1139528917520294041),(1646,195720317820963),(1647,9445854494003337560232),(1648,1000352269940497351730329354272),(1649,1396148323836420118),(1650,855785096552456355),(1651,117110606168217),(1652,11476992165),(1653,4612194984562868543529),(1654,92919739654292),(1655,117109331099801),(1656,210015244574799),(1657,69521056876091378421235864),(1658,118209782268057),(1659,4685896380920652873750),(1660,28790415391),(1661,11437553315291949621286),(1662,1540278906820091974),(1663,70124745022643199228035208),(1664,6936839128509930937077255054483495),(1665,129202952257684),(1666,8855513644349823500479),(1667,1153061708111470767),(1668,140754603040975),(1669,616563659809352239834249511062),(1671,1441220604195168281),(1672,102265051635863),(1673,208923316928637),(1674,138553297895597),(1675,986399381552087186),(1676,860289795624386711),(1677,563009332888379442),(1678,563012081667448882),(1679,1053963822665654466),(1680,563009332552622135),(1681,8376949636931952490052127621267486),(1682,8486470648993630453907),(1683,69827377741883),(1684,572025879401316411),(1685,116558635663509),(1686,4169328977519896174620),(1687,10404224894390134603803),(1688,115759333264106998689620053),(1689,68726725263385),(1690,140754603090127),(1691,1085496715363328169),(1692,10773362440047520178213),(1693,120960977461407),(1694,986400481130938538),(1695,140203236245679),(1696,963877533245440151),(1697,7896134314482937823383),(1698,968378385771577491),(1699,14094393462682865885246),(1700,71939794188730202729169068),(1701,1058466873409552543),(1702,6287846589754574833312759177207858),(1703,767559398163400248207123898423),(1704,1121496923804844179),(1705,1612420065150820393),(1706,120410080755863),(1707,986406529451737274),(1708,1058466322512887967),(1710,12987012282732071452716),(1711,1135028614817333420),(1712,1135028614817333413),(1713,68727597391928),(1714,68727597391927),(1715,115461787800176897257627742),(1716,130306423758996),(1717,8818471513222290849942),(1718,130304745775252),(1719,636378257294296660728056668351),(1720,15503474834),(1721,118211795779737),(1722,121510733455532),(1723,9335137999664885350570),(1724,31132976175410885589000222),(1725,132507192090782),(1726,207266465562683),(1728,945824577541351404649922805790),(1729,963862687354896441),(1730,954863182399823926),(1731,1711499814158442582),(1732,264946674347497482404600463388),(1733,65893504672012992762839186),(1734,140754468872412),(1735,136901815509155),(1736,1441214007326613529),(1737,1053959968133062742),(1738,140203236188335),(1739,140754468872405),(1741,1053925883809447993),(1742,100065759666233),(1743,24361189426),(1744,1139539911093215405),(1745,9482747978301795164373),(1746,1720568580225613855),(1747,544985588395606036),(1748,9408915964910835785879),(1749,1148519072331587750),(1750,1148544910922014895),(1751,13135162762046695194660),(1752,64079267288767121828520082),(1753,64079857598088279416283282),(1754,104465886994601),(1755,72544109294885952004866184),(1756,1148556460089540798),(1757,34155143051405231082799134),(1758,1040449723100807318),(1759,8523364136590219919510),(1760,127006345191593),(1761,118210789040275),(1762,1143997876692525150),(1763,127008022913175),(1764,1040449724778561682),(1765,968381133946601622),(1766,990909029164458135),(1767,1148531167496429742),(1768,140201558532279),(1769,14351828114618972332050),(1770,986401580642582683),(1771,140204713058517),(1772,981888635099136155),(1773,6490650872100448527294598884982812),(1774,846777896626626708),(1775,8634031051746929598548),(1776,120960709206169),(1777,15238762551872810606626),(1778,1531343734435389508),(1779,140754468872365),(1780,1612347497383321641),(1781,13135162773048992120900),(1782,7822266256902535217298),(1783,9298240005711365873700),(1784,1144050659156230239),(1785,623996742056138880913352097860),(1786,572023680713711703),(1788,1144046261109653599),(1789,1035945570563047519),(1790,1144052858179518559),(1791,136901815509156),(1792,963886880972759098),(1793,1080981572541087827),(1794,13135216819544397938756),(1795,25302106298),(1796,9372081028504428011578),(1797,139651869827258),(1798,6715371509696994705467),(1799,206720401080441),(1800,138554573144173),(1801,1148531167496462510),(1802,9372081033455855141048),(1803,138552223965370),(1804,102265185853589),(1805,13208377722364716572713),(1806,1736901),(1807,14765744325),(1808,103365435662484),(1809,74962256307206961366515768),(1810,9298212981914779746415),(1811,968387732694122642),(1812,972895730905047202),(1813,69827109306427),(1814,136901815541929),(1815,113812272791734),(1816,846815672224806747541147992122),(1817,8855473085557985108026),(1818,1121514518004285595),(1819,16912957561),(1820,112162736734356),(1821,1148554810351927471),(1822,9150666053127730004036),(1823,14832672962),(1824,1810629),(1825,1794245),(1826,76776087826070365248594103),(1827,873787398487720084),(1828,8670956120073026601129),(1829,873803341943267476),(1830,100616321048724),(1831,7896044216645155479575),(1832,100616656683156),(1833,14832402589),(1834,7822266264599116611730),(1835,1135024768069632083),(1836,1720492717882990702),(1837,60154788164160925385088920266708992066),(1838,113262516986039),(1839,66526158405699),(1840,27986460779),(1841,1148554810351870127),(1842,1080992568865448047),(1843,208922914275453),(1844,1053944575909773375),(1845,1135009369202589759),(1846,14698455234),(1847,1878053277254696983),(1848,7822257256847622438975),(1849,14094366432287129591914),(1850,1135009372893577279),(1851,95119232762004),(1852,1080995317913796767),(1853,837769594772381754),(1854,128105722486932),(1855,9298239977124264730678),(1856,103366442459305),(1857,115460902113240587350884446),(1858,9150404808061968646292),(1859,106663500767381),(1860,129205636620437),(1861,139104060408012),(1862,14362337375),(1863,229253677801527),(1864,1116992771199557683),(1865,954863182198333499),(1866,1080963973643755579),(1867,9187514497582629576886),(1868,96721887745345894692323388),(1869,9408961006404063649950),(1870,103366375317668),(1871,963872583362273338),(1872,1035930177400258623),(1873,106663500800151),(1874,8634112156673470488639),(1875,14094366441083222614110),(1876,12544839930097271914564),(1877,12483289151),(1878,792357796103193085969385381994),(1879,1711499815501119613),(1880,927842140230459543),(1881,9408875424267852333246),(1882,9187433415193459392658),(1883,1035927976698961979),(1884,101166345396372),(1885,136901479956628),(1886,563012079788154921),(1887,7896039730094670012562),(1888,1040435979876753583),(1889,463915845555773481),(1890,127005942415508),(1891,103371644043164846922571798),(1893,14094393464882962882622),(1895,7748766872050261587590893558546460),(1896,1585393522872991838),(1897,1035927978377003071),(1898,9372081028500267327595),(1900,1139540462862295213),(1901,1053942376886517823),(1902,990912327766728876),(1903,14094393464882962882654),(1904,8634112146777865838632),(1905,68725785452569),(1906,14094366414690983952478),(1907,71938096854073946102120617),(1909,14094366414690983927902),(1910,75264118629069118711857314),(1911,1787965339641208866),(1912,136903963353241),(1913,1134990677303566430),(1914,1396242340805787816),(1915,140754200363191),(1916,1725005113603834024),(1917,25503432812),(1918,23959928940),(1919,1711507508860797053),(1920,103371791617164167521058838),(1921,7822239234750920949799),(1923,1747412050193326098),(1924,5152326321277028183816853574189183),(1925,1711496516697301094),(1926,3080440),(1927,8670956116224668819630),(1928,8633923006041897058458),(1929,8634062617630345543827),(1930,986399931912011934),(1931,990912328437612690),(1932,8154447286008555012244),(1933,126458267263126),(1934,1135027515372822675),(1935,990912327632511148),(1936,9372081028507381694548),(1937,120410818838682),(1938,873798943896707223),(1939,563001636306985019),(1940,14094267337698205089876),(1941,92369178271801),(1942,873799494055248025),(1943,140754602803387),(1944,195721459048525),(1945,14021056788617881100317),(1946,1139539913039372460),(1947,25301065757),(1948,1058458075168858268),(1949,114852638899386679147479084),(1950,106389604548082433777827868),(1951,855787295844196525),(1953,25300672537),(1954,255041944849068353699174432798),(1955,1058466323251028140),(1956,986394983572717723),(1958,106395655219750747506909202),(1959,12988021098945280852044),(1961,77078319217912082282799278),(1962,986405429134712991),(1963,572019282264178729),(1964,968382784556253339),(1965,140754468700364),(1966,210019204194398),(1968,25302106346),(1969,196825936879654),(1970,1022564164927593287154443501596),(1971,10182985580287610781717),(1972,1585406717012721758),(1973,9298239994716450775126),(1975,8154447286008555176105),(1976,139100771663935),(1977,151734819397650),(1979,1878063174403317834),(1980,1657386792662163497),(1981,1035948325047058552),(1983,9335110967619009077410),(1985,130306893635789),(1986,27203708975719462916603922),(1987,106663500783765),(1988,968380583385440407),(1989,11437553313092523597862),(1990,9445881516150857883863),(1991,229263879389309),(1992,128655343722617),(1993,124834799207883084621340695),(1994,1153061708514123951),(1995,76170960698353013254013075),(1996,1022564164927606797953795457052),(1997,1139547611097424059),(1998,140754603090107),(1999,120960977592525),(2000,8117553797861740110010),(2001,64685353588608617151103035),(2002,121510733389978),(2003,66497967581803813602001044),(2004,77078319145840743074250911),(2005,140203705753755),(2006,126039372095867352752455739),(2007,1711499815232184422),(2008,1612349146650943555),(2009,207274049486973),(2010,631425591033135778060893118623),(2011,1657386792662171695),(2012,1148549310444986551),(2013,136355080093915),(2014,103366375350441),(2015,9482765986103167475881),(2016,64685353606605968733831218),(2017,109416273132223097295503434),(2018,986402130935365788),(2019,140203705950367),(2020,140203705950383),(2021,8855473100950074122326),(2022,109416642148224890116423754),(2023,1053942376483864633),(2024,8855274891438910292004),(2025,77380661375809176966316238),(2026,9335038906726570475678),(2027,128653061865505),(2028,111230030679463161708249146),(2029,3023211),(2030,75264118741675052918702244),(2031,1148557009375051934),(2032,819723858906595387),(2033,12483739699),(2034,9298212981918739644584),(2035,140204444623035),(2036,9371999948312939389012),(2037,139653681111143),(2038,9187514497032605311162),(2039,1035948325315731642),(2040,878301993499820183),(2041,195724143730795),(2042,1121525515268055208),(2043,1148548760756240566),(2044,139654890127590),(2045,4685864852973743955993),(2046,12349374485),(2047,140754602647711),(2048,1153060607660613797),(2049,1612349146651091011),(2050,140754603040951),(2051,117111008805013),(2052,873799494055248023),(2053,77380661375806427918450870),(2054,77078208465376850505818268),(2055,130304745865389),(2056,828757450534707336),(2057,70729171052472615656767642),(2058,9408974513905283350715),(2059,1121523865060974745),(2060,1121523864993865881),(2061,7342504655975492637847592796463150),(2063,8634062626977201094818),(2065,139648178307105),(2068,76775645036643205490835518)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2440986,get4 s2440986 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2440986 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x145c528c9e30f91 0x13240ad8fdc97d7 0x145c5f587670e82 0x39940f2880d101e) (w 0x241440a8487128a 0x259447681e51386 0x23b44e18905102a 0x11cc68f846e890f)) (q (w 0x121e2438ff88ecf 0x11c2482c099001d 0x13cc2f2494586c6 0x121c02449658542) (w 0x3aec0a98db0890f 0x2fae1508cf31a4a 0x13240e189950da1 0x30d63a88517115e))) (q (q (w 0x4ec3f9891d0f05 0xa2c3f04c3f8f62 0x3ebc4234d0d8f66 0x349618682709a3f) (w 0x11242258caf11ed 0x356e769860a91ef 0x187c63b4d7f9dd6 0x36c638683fe9b33)) (q (w 0x202c4098a2b0bd9 0x16ac16e81bd02de 0x1c41fa82630a9e 0x407c012839b0802) (w 0xdc64b816b02ce 0x270c4f4844d0136 0x13bc63b87730bca 0x2bf400b82a513fe)))) (q (q (q (w 0x27a62438d9903ca 0xc8c48d80dd1c4d 0x3c6c140818508e6 0x31de15289d9089a) (w 0x35fa6ccce3508e5 0xd846cc4df7919e 0x59c2628e2786c6 0x406447689c314f6)) (q (w 0x13bc0f289e90556 0x34ac44449e9890e 0xa846798ebb19d2 0x1304796488995fa) (w 0x32dc3ef4e358986 0x20544058feb0f92 0x22241568e35196f 0x92271ac1e513d2))) (q (q (w 0x89e2e185b9044e 0x176c2ee83d10792 0x54c0ac8a7b1a7a 0x23dc68a8e27098a) (w 0x270c4448f9b1d2e 0x23b471a89e903ca 0x8ac16c4487890e 0x170e27790188457)) (q (w 0x211a243c4870091 0x28043ba49e98a1e 0x29ee7f4881a9403 0x23dc22583811f11) (w 0xfc46cc4d3d8892 0x3ffc1928d051162 0x186452b88510c2a 0x13244a0898e9163))))) (q (q (q (q (w 0x175c12581bf02b6 0x202c78b8e291a2a 0x27fc04d80371c22 0xa9463b877319ca) (w 0x22c41928f1d0c2a 0x2bf400b8c070a9e 0x22240f284870092 0x39e23b9c1e50092)) (q (w 0xcc44983291f6a 0x134c4e387489113 0x122c1e18d9906ee 0x153c116880b05ae) (w 0xdc1938bef0c2e 0x22c444487731d2e 0x25060f284870092 0x27430883f30899))) (q (q (w 0x3aca4c7c4530bae 0xab43ae8473059a 0x23dc69e8caf0702 0x270c444898f0892) (w 0x22c44a0821b0ee6 0x263e0f284870092 0x185c1668d2b04cd 0x3c1f9847302a6)) (q (w 0x274713844d1e36 0x86c4e1898f0dae 0x22c43b988891282 0x1260f284870092) (w 0x121c024861d1f19 0xcc787404983ca 0x39fc3f341e58062 0xcdc3de421b8fe2)))) (q (q (q (w 0x3dac41444878f72 0x22266c287e28ee7 0x3a458ce090ff1 0x22440eb81cd1e3e) (w 0x263e54d860a9283 0x1f024e3c1fd191d 0xa944ff4a9b890e 0x17c269ec03718ef)) (q (w 0x2a2a2f8ce110c7a 0x250463a463d854a 0x1244488b969283 0xcc78a846c9b0b) (w 0x2eb44434e09806a 0x3c06e8f1d1122 0x38a602484bd097e 0x1f8271acb970091))) (q (q (w 0x28d273fc8171292 0x361406e8a359f4a 0x361602484bb1c6a 0x98274bc1d105b1) (w 0x354213bc4e704ee 0x9dc2768d5189ba 0xbdc64781f90666 0xd40198e29110e)) (q (w 0xfbc1f888910786 0x12f400780dd08e6 0x9de6c28049097e 0x122c0ef8109191d) (w 0xf0c13b8c8f9a2a 0x3c06e889108e6 0xd425e84bf0976 0x224213bc0491b0a)))))) (q (q (q (q (q (w 0x203251ac0dd146a 0x20326c2c80f0aa6 0x404c16d4e29991a 0x3b3618687ee9d93) (w 0x181a76bcce905b1 0xc47644a27944e 0x24d649a800e9dd3 0x34fa74cce99103d)) (q (w 0x295c6474eeb864e 0x11cc2c683a50736 0x2406e8891006e 0x2e5c02482771dd6) (w 0x3fc09e4c8f8092 0x3c161c384e681ff 0x3c3e06d83291dd1 0x323c1948a97097e))) (q (q (w 0x3f1254bc04904ee 0x323e239846d01fa 0x1c9a78dc3a71a2d 0x4ec5214db39b66) (w 0x1ee43e88a438482 0x1ce453785191c1a 0x1fcc409880f05c6 0x30ec6ba89449e3b)) (q (w 0x6d40a9816b001e 0x251600b80310556 0x255261dc2330c29 0x1544405495588aa) (w 0x251478e880f14de 0x270c45388130fe6 0x2554193832b044a 0xc461d86131236)))) (q (q (q (w 0x25bc2778fe4928b 0x29be4b78fe492ab 0x38ec11289550795 0x25145388e630b0a) (w 0x3cbc45e8a6e928b 0x18541968e9a92ab 0x1654308495592aa 0x3bda4a2c94512aa)) (q (w 0x34d4805895581be 0x1d1c3e44a6f928a 0x210a538c80f0fbe 0x38445384c3b93a6) (w 0x38ec61d88469c77 0x1514126820b02b6 0xaac52a420b914e 0x2f0e22a8bc2849b))) (q (q (w 0xb34168824d0415 0x11cc6ba8a6f064a 0x18442a783f108da 0x251401a8d350c2a) (w 0x144a4a2c94b0417 0x340a537cb6d1892 0x34647d0812b0852 0x2f6c2c58e6d065e)) (q (w 0x82c27985df0c22 0x162c01b4945928a 0x25164a286149877 0x405430885891149) (w 0x3fd4105894510a2 0x37c4eb48518416 0x9347a3494590a2 0x82e4a2820b10a2))))) (q (q (q (q (w 0x1fe43f386bf0e45 0x1c8e3dc87d11052 0x1ff435fc6bf1a1d 0x21463de87eb105a) (w 0x1c8c3f982e31c19 0x390c431472390a2 0x246c67f486388aa 0x6624a2ce2f065e)) (q (w 0x4ac6db8f232022 0x37c15589450062 0xdc64f88be99ff 0x34d64e18d16917f) (w 0x37c45f811507e2 0x130c0cc48bf8c2e 0x22fc0188e791b6e 0x33fc30b80df0556))) (q (q (w 0x187400b8723117f 0x22fc3ec47238416 0x1b6c05581a10022 0x1f436386c30cfe) (w 0xc0409d828b1362 0x21543f787c11062 0x18643918801108e 0x218c7f6820b0c3a)) (q (w 0x20342a88a708023 0x18644058e11101e 0x44476820b0c3a 0x10bc2eb81bc8343) (w 0x1684029816f046e 0x1d243b280a9110a 0x1f42a889a30cf6 0x201c406813b0516)))) (q (q (q (w 0x187470880170f62 0x9346ba82ab0c32 0x1f7c0d08011101e 0x19ee405820b0c3a) (w 0xaac6ba8da31b6d 0x2fbc2618199049a 0x187400b81a10cf6 0x4643180110416)) (q (w 0xe9423984c11e91 0x113c43188f68343 0x82c30c88130022 0x22ec322827e8023) (w 0x301430b46458542 0x11b233dc1970462 0xd744db900d1ede 0x55c00783630cf6))) (q (q (w 0x4415089c30c8a 0xc9480a464590c6 0x39b42138c9c8cf7 0x19ec06f85e51c92) (w 0x3fd410580110c32 0x4415080110c8a 0xc941b08eb28417 0x2e7c22780111fda)) (q (w 0x3c545ca40118416 0x36b46118ec88417 0x109e19284bf0502 0x12e02584dd0505) (w 0x10c4025900d1729 0x12e00885e50e5a 0x248c30a8fb90c21 0x36da26ec0110bae))))))) (q (q (q (q (q (q (w 0x82c68b4645831a 0x1ca4806800e8417 0x178430e8645136e 0x4425f8d9509ba) (w 0x218c21380170096 0x12ec1508e430022 0x1ca45cb404b8022 0x13760088bed084f)) (q (w 0x284448842900a1 0x35c400580dd1f52 0x186430e8db7030e 0x4477584ed0bc2) (w 0x61e213801080a3 0x218c00b84dd00a2 0x15f445440518096 0x19ee428885489bb))) (q (q (w 0xe1a363c61d15c1 0x3fda391c4e7097a 0x12f43b347298b1a 0x22fe30b812b10a3) (w 0x1f7c3d88d0f0fe5 0x204c733879b0c86 0x13b42f0861911db 0x440258863030e)) (q (w 0x32146b8405180a2 0xbbc0fc82d8830f 0x248c79749b79c72 0x4402885db14e3) (w 0x33fe0338b9695c3 0x426b8c1390689 0x2b846d1c43119fe 0x176c45388ec95c3)))) (q (q (q (w 0x2b84028804b08aa 0x11d463f404b9b46 0x14625f8b6d030e 0x12c00884bd1cd9) (w 0x61e25d80108097 0x12e00884bb0095 0x12fc0c38a35001d 0x445cf8383070a)) (q (w 0x1d9c0128d10830f 0x12ec476cd550756 0x2e7c1c28383030e 0x46008804b116a) (w 0x2162025c4771915 0x16f20c3c84d0a3e 0x189c7974a358806 0x44570ca610b1a))) (q (q (w 0x355625f8f169a23 0x12e008804b1a21 0xc942c68f55006d 0x271a688ceeb180e) (w 0x65412385bd0412 0x11cc1f583ef09ce 0x35d425f800f01ba 0x22446aa43eb806e)) (q (w 0xdc25e83eb138f 0x12c2be86170652 0x12e0288eeb1a22 0x1d9a028c8911729) (w 0x11dc530858d1baa 0x4477584bd00a2 0x16cc1fa803680a3 0x19c4db43eb89b6))))) (q (q (q (q (w 0x12fc1f5846b001e 0x746ba8475097a 0x3bac2d486110652 0x4402580510afa) (w 0x2e042e5404b8976 0x15e440843eb8a2e 0x16a623b846b9c22 0x1c8e2c7818b0e45)) (q (w 0x3c324b7c61b12dd 0x4400e4b819c0e 0x16a600885a9003b 0x442d4896f1701) (w 0x44313404b8096 0x1ca439145a98c22 0xfbc273496f865e 0x25bc195818d006e))) (q (q (w 0xcc45f496f8c2e 0x1ca41178f049703 0x355625e8617065e 0x189a235c01108d5) (w 0x12a6d1c6150afa 0x31a45cb404b8976 0x1442368b6d149a 0x14423b846a80a3)) (q (w 0x3c8c23a89b680a3 0x11445cc86a108de 0xdc1c2844d0892 0x15f47758d111126) (w 0x3e82235c0510096 0x15f430b846d16da 0x355a634c05108d6 0x11d425e84db0756)))) (q (q (q (w 0x1ca46e1820a8757 0x284a105c035070a 0x2e5c2de82070412 0xdc20183ab044a) (w 0x31a423a8d750416 0x11ac028857d0c2e 0x1442be8b810096 0x3594423404b8976)) (q (w 0x75c45282d280a3 0x260440641d7806e 0x293419389408413 0xd42368a670062) (w 0x189c7e986108757 0xd402580110756 0x11ae19386168757 0xc452689418b0a))) (q (q (w 0xeac236803514ce 0x301c5b68fd48757 0xdc5cc83f114c2 0x237422684510252) (w 0x32bc2378011003a 0xeae1d5804b08da 0x28f46038b6d1499 0x113422881291732)) (q (w 0x32bc1d5801d11ba 0x76025846d08de 0x11dc1d5ce110af1 0x160c6ea48dd803a) (w 0x284e6038bad0b0a 0x74400b8c83141d 0x1b40e681f903ee 0x284c17889b905a6)))))) (q (q (q (q (q (w 0x73602580110002 0x2ed2509c97f1019 0x3d842e78e0f050e 0x23740e6832505e2) (w 0x7423b84751aea 0x7423b8812839b 0x91c0b581be803b 0x7347c8801c91bb)) (q (w 0x740088810803b 0x736185886e803b 0x39b251ece791f55 0x299e23b8fd5193a) (w 0x2fbc2c5803114c2 0x3b625c0c011003a 0x16a4634c4770a7e 0x3d4a2d4c01d1e8e))) (q (q (w 0x3d1c63485a90b12 0x1443f345a9803a 0x130c0d040518ff2 0x16a65c085a88343) (w 0x299a5c0c8cd101d 0x130c409847701b2 0x280c3ea40d9803a 0x16a45c080d894cf)) (q (w 0x7fc1238a0e81b3 0x14ec20185bd0402 0x3d1c0d08c07004e 0x44000801d0aee) (w 0x2ad451a45a98096 0x39b47d0847908ea 0x293251acbdb044a 0x185a526cc9d1cda)))) (q (q (q (w 0xdc00e8577146a 0x16a402580110002 0x32746a54a3581b2 0x19c61b8e7698d3) (w 0xe94647800f0a26 0x2ad451a84c3006a 0x15dc52684791aea 0x16a606c85a9003a)) (q (w 0x16f410081ff03b9 0x11d455a84c30806 0xcc63484791aea 0x3642bb80010b52) (w 0x204400e804b0022 0x7a469c40118022 0x762a888850b42 0x99a025c3b90961))) (q (q (w 0xa2c61340d999a6 0xc9c79f41dd8276 0xfbc1af87668403 0x28d62c58a608b53) (w 0x293601983a51a2d 0x35b2613c4d3108d 0x26743d74c6995d2 0x9161228ee6933b)) (q (w 0x63e195818f0509 0x11ca641c1df1749 0xa143f64c8f8b52 0x2214039816f1136) (w 0xdec38e8749162e 0x1544205872106f2 0x9bc66e80069137 0xa34127830100fe))))) (q (q (q (q (w 0x1f240c987169a23 0xe41278c2b0fbe 0x26ac5cb86d106d6 0x1dfc39f8c99133e) (w 0x1cdc58987f30b96 0x2c5c039840b0f0e 0x1c5e2e5877d1286 0x26646158cdd1329)) (q (w 0xc0460086d104de 0x34e639f828d049e 0x3374376823f0d2d 0x221461789e30b42) (w 0x145c64c899f0aa2 0x1cfc40e881f1036 0x1e1444b87690efe 0x230c4f846978b96))) (q (q (w 0x1de24f8c7f90fba 0x1c3f38703072a 0x1b4412b824f04aa 0x259a1cac75113e2) (w 0x169c5d9852b02be 0x57e1bc808100fe 0x171414681cd1459 0x24643dc41cd882e)) (q (w 0xa1414f816f110a 0x1e1444b832b0502 0x1df44a1844100e6 0x20c220bc40b0b96) (w 0x13b439149f1946e 0x30be00888048e47 0x2f1a331c8e90cc5 0x1df4474894316ba)))) (q (q (q (w 0x3e8c4114d4b8efe 0x26144114dad8fea 0x8941e54dd5903a 0xdac6158c8c8797) (w 0x38367d687fc9c0f 0x214c51b88e91135 0x213442c8821105e 0x38ee376836e9137)) (q (w 0x1cfc2638d110096 0x1e1c39b887d0efe 0x250c21f8415088a 0x352c2e54d118efa) (w 0x156c20a8d4e9c93 0x2045d98c6b087e 0x1e4c138817d00fe 0x17543be887d1286))) (q (q (w 0x1f84749828d049e 0x2ecc12889d0882b 0x1104146807f0102 0x1fe43fb87dd087e) (w 0x353c3ef40819c02 0x1fba635c37b06f2 0x39de6a78e638d4a 0x1e4c0a48b37041d)) (q (w 0x190c0f382c3058a 0x23a435e887d1286 0x3cdc3bf877d0f12 0x3a4c14685d3049e) (w 0x208c3fa87e105c6 0x12c6d841e7902e 0x278454e84b10c72 0x352c46c873706f6)))))))) (q (q (q (q (q (q (q (w 0x1f742e9877f0f0e 0x23ac3f3420f8ff2 0x23a443e8e769a97 0xde42e5877f0efa) (w 0x83c0288e4906f6 0x1f8a107c599041a 0x83c475cbc711d6 0x2c5a0f3c4f903ce)) (q (w 0x1e1444b88c302be 0x1df44a18b5d0816 0xa344e8415f8b96 0xee41748ad6841f) (w 0x269c59d84b100b6 0x250c39b890f13c2 0x1e1c48688d911d2 0x174c4fd877f0efa))) (q (q (w 0x243e205828d1232 0x2b5e28b84bb1039 0x2b5c688843b0da1 0x1dfc3be887d04e2) (w 0x2b5e146824f0b9a 0x1df443e8e6f04e1 0xa342e78ad70efe 0x1fd440f87e1049e)) (q (w 0x291c77580111042 0x2b5e69f832b05fe 0x1fca1afc35f1a2d 0x1fa2561c28d1586) (w 0x2b0c3f584bb0e2e 0xcac5238eeb1022 0x18ba38bcad71a7e 0x14ac4b34ac385be)))) (q (q (q (w 0x1ff4563862f095e 0x1e143b4877f11b2 0x12be2e787890c86 0x312c31782df0685) (w 0x19b402d89fa9b63 0x78c1604e498ca6 0x3922160c2df0686 0x3c443584af1362)) (q (w 0x1e2446c887d0c86 0xa342e7877f0efa 0x12be24a84990816 0x1fa24d8c0f11b61) (w 0x17c25d826519aa 0x2b1c4d882871b3a 0x1dfc3c488d90c86 0x1fac3ee886b0b96))) (q (q (w 0x8345ca8039095e 0x1264205832b05fe 0x2b1c4d84b95892a 0x1dfc3c488d90c86) (w 0x2e5440849b18816 0x12f456b8a470e2e 0x208238bcd3f1dd6 0x7346804ad78d2e)) (q (w 0x3d120e6c37906f6 0x10dc1db86d1038e 0x1d4444b8a152006 0x15442e5877f0f0a) (w 0x21f48018d4e886f 0x17543c2877d112e 0x161444f4b95851a 0x11ac1168c74913f))))) (q (q (q (q (w 0x153c80d446b864e 0x93c3f38fc9082e 0x1fe44cf85170da2 0x1d4439f820d1082) (w 0x335620585cb0efe 0x24bc26389ab0729 0x102c2208417039a 0x1df44a1887d0e7e)) (q (w 0x28541bc88850efe 0xe562e58785112e 0x3374464801d0301 0x1c0c21b8fd10a2e) (w 0xbc31c86950d3a 0x154444283950932 0x1dfc3b4873f041a 0x250c22f8cd51186))) (q (q (w 0x172c3c288970efa 0x4438b846b1ef6 0x35aa20bcc2f0816 0x1cc3f48fc90656) (w 0xd42208b1302be 0x1e1c39b820d0062 0x57e205877d1286 0x3f3c3f483011361)) (q (w 0x9fc75f8284886f 0x270c64f832b1363 0x21ac21b8d019f92 0x1fec563815f0932) (w 0x117c66a88c3082e 0x23641068031006a 0x250c3c288970efe 0x11ac7bd85cb0efa)))) (q (q (q (w 0x4421a8c2f0816 0x34047d6415f8e2e 0xc401a815f0ffa 0x11ac7bd85cb0efe) (w 0x57e00884350e2e 0x21f421f8c6b0101 0x102c2e5877d1286 0x30bc7bd858b1f92)) (q (w 0x83400884350e2e 0xd5e1b583568103 0x105e1288c571766 0x2b1c1468fc11802) (w 0x236420584350fba 0x353c00184ae886f 0x1f7c257c4950602 0x18e432e8703086e))) (q (q (w 0x1e1c0408499092a 0x172c3be877f10fa 0x162c7e484f91016 0x30bc2358f7b02be) (w 0x117c10680110e2e 0x26c402782848103 0x20644f8080809f 0x21ba0afce8f0fcd)) (q (w 0x10f403f84d706ae 0x1dba1abc4990816 0x1dfc3be88e91cce 0x61c2058d20887b) (w 0x20843ff88590fda 0xcac25d843d0b96 0x20421a8d3f1dd6 0x25dc40f47178022)))))) (q (q (q (q (q (w 0x12645554977903a 0x9b613684d69557 0x212a635cf0b108d 0x36e266ac84f127e) (w 0x28dc4204d01864e 0x3402690c843108e 0x7bc4b34d4f8102 0x23645e9864d03e6)) (q (w 0x185a6b5c5cb0efe 0x352c6354db98b0a 0x25064a08d4e98d7 0x2044118a3512ed) (w 0x35943f049778022 0x25dc2c28fc9146b 0x4404088230fea 0x406c1ca49779282))) (q (q (w 0x213c42a8e050aa2 0x38443a8873f041a 0x38442f485cb0efe 0x172c3bf88e91a3e) (w 0x172c3b7877c872b 0x2334706476f886a 0x1dbc2e5877f086a 0x117c1ca858b1f92)) (q (w 0x1c5c4a080110102 0x10f42e5439592ee 0x12643b08b94887b 0x1d8640087ef092a) (w 0x9ce62b835704e5 0x197414680570e06 0x2edc3ee8f3d0c72 0x1e1444b88e90d4a)))) (q (q (q (w 0x12543c3873710fa 0x2754205877d0932 0x23644f0836b06da 0x1d841abc5cb0efe) (w 0x10f427c81e700a2 0xe542cc85851f92 0x834301845f12ee 0x250421a80110102)) (q (w 0x45c16041e78e2e 0x1c0c5788778872b 0x12643cb86390eaa 0x37cc51b8519092a) (w 0x213421a88531136 0x2ecc67e476190b2 0x1c7c2e48aab0cba 0x346c3ca825304a2))) (q (q (w 0x2134205818712fe 0x16147e487ed10b2 0x20845f783270ec2 0x1c5c0f388451ef6) (w 0x834008845f0102 0x36e42358d008103 0xb843264187864e 0x337405f8de3058a)) (q (w 0xdb41b587930ece 0x1af443e86431332 0x145c64c8c550e7e 0x173c3bf877d0f12) (w 0x1f8c25e828d049e 0xd469f82ff0656 0x1fdc4158011102e 0xfac1eb8e5a83cf))))) (q (q (q (q (w 0x1bf44168fcb1f9a 0x3004368840f0c62 0x117c3f1824f13ee 0x1dfc3a8873f1f96) (w 0x205c2e58785112e 0x11ae414882b0022 0x5bc235832b009d 0x172c3c28897110a)) (q (w 0x20b43fb81e71052 0x20401880351056 0xdac69c404f830e 0xb14170828d18aa) (w 0x93c28b8c991356 0x2fc35e873f0fbe 0x1e24321877d10fa 0x20342e5877f0fe6))) (q (q (w 0x12f43b3880f100a 0x4469f82ff0656 0x9c20f3c187006a 0x225c43e8a151326) (w 0xa342ea87850efa 0x1fd474987e1049e 0x31ca235c0111036 0x28541bb8969071a)) (q (w 0x1dfc3a88eb70b93 0x3e1238bc785112e 0x9bc0a183fb06d6 0xfac62a89ab18e6) (w 0x93c1468c011932 0x1dfc3a8873f0fce 0x17243b0c77d10fa 0xc422f854f0e2e)))) (q (q (q (w 0x1e1444b877f0ea2 0x3da38bc46b0fe6 0x1934060813905c2 0xdac20f8b090c62) (w 0x1b4413789990286 0x326462a89ab0aaa 0x1d84127828d1802 0x21f43bf873f0fce)) (q (w 0x3063c486430efa 0xbfc06085510b91 0x117c3f987170c2e 0x1d44235820d0062) (w 0x3063c288970efe 0x30207bc00b06bd 0x172c0c3804f03ce 0x113407b83888183))) (q (q (w 0x1df443e827100e6 0x93c2e5830101ef 0x3043fd8fcf0fd2 0x13c0f38031006a) (w 0x3dc2e540c1830e 0x1fac74a824f051a 0x79c01880c10ffa 0x30601a8187009e)) (q (w 0xe342a78f770efd 0x3f2464f8d451a2e 0x61c02780c10656 0x117207bc0350062) (w 0x50e22684490126 0x153c00884d306ee 0x225c420835f9f92 0x79c2e5878501ee))))))) (q (q (q (q (q (q (w 0x210a07bc04f0182 0x172c3c2889706be 0x13c0f380c101ee 0x30644f84bb009f) (w 0x3de0188f1b001d 0x201a0f3c50716b1 0xe2422640818102 0x1124046845c86bf)) (q (w 0x130c07b8389089a 0x20430b8bdb0022 0x227c027858b0182 0x61c71b8035030e) (w 0x2062e987e0809f 0x1c9a027c04f1021 0x12fc3918d550bb2 0x163c69f86110656))) (q (q (w 0x1d9c0188e19006a 0x13c0248a97097a 0x12425d80350022 0x1c9a060c011009e) (w 0x176c00b84bf128a 0x112c70c85d708a6 0xcac01a88ed0ece 0x2a5c69f84bd0c22)) (q (w 0x4402480310b1e 0x12425d804f0182 0x23f2027c011009e 0x13c060c03701b6) (w 0x34aa07bc6170b1a 0x6bc0d882630146 0x35406e813d1bda 0x1f7c0ee87b08147)))) (q (q (q (w 0x3c343c3867f100e 0x9840c3c0530552 0x28c16c871517fa 0x291c02784f705e6) (w 0x4422b80f70652 0x31c40c389b68147 0x3c4c06e847b02d6 0x12f425f800f138e)) (q (w 0x11cc2d484e6830f 0x2e5c00480dd032a 0x3dc1948037030e 0xda051c0a3009e) (w 0x13c05181878b1a 0x1ec2051c0f70652 0x163406040f78276 0x13c0518c07064a))) (q (q (w 0x3062aa83ea8147 0x145c1f58c130b41 0x10e421d8d10835f 0x1df44fa887d04e2) (w 0x93c14685cd0a2e 0x1fd440e8e930fc2 0x2ccc435441f902e 0x3c40d7862f0aae)) (q (w 0x1e143b488d90816 0x1cfc4d5877d1286 0x190c64c89990efe 0x201c0d7c5cf0f12) (w 0xdc30b82ff021a 0x140221cc04f0e52 0x1c0c0b18af1028a 0x8ec32e86390d26))))) (q (q (q (q (w 0x16844f183fb03d2 0x145c64c8c5507d6 0x1e143b4877f0ea2 0x117c21c854f0b9e) (w 0x13c3948037021a 0x10e614687de8477 0x28c20f880d0476 0x12545ae423b8022)) (q (w 0x8ee11d8810883f 0x1ff43f5824f041d 0x8ec40f882d10a6 0x83e0518a470022) (w 0x2d7211dc0f31ec9 0x8424c86f706fe 0x3c40d7836b1332 0x1fec7118fd1158e))) (q (q (w 0x23643fa8e010fee 0x190c3be89430efe 0x6d20d7c5cf0f12 0xa7464b80ad187a) (w 0x247c0c68e511d3a 0x3cc2ab8d2c815b 0x9044648a530692 0x56c4cc80ad0f96)) (q (w 0x1da440e85171932 0x173c3c486430f0a 0x59c64a800e8877 0x247c7df80ad1c12) (w 0x2b64918a470022 0x26ac4e889991f31 0x1cfc3be8c9918aa 0x23643c4864301e2)))) (q (q (q (w 0x8ea22bc5cf0efe 0xdac12081f502ba 0x37ac3e68c991356 0x1cfc3be878508ae) (w 0x173c3c486430efe 0x56c00981a482bb 0x194414f864b04c2 0x2b1c16e82df0f76)) (q (w 0x2bd4485840b01e2 0x5743e9882b0482 0xbfc0d7843b015a 0x13c1ea858d0c2e) (w 0x83c0518a47099e 0x1e1431f877f11b2 0x442e787890c86 0x145c6e08fd882bb))) (q (q (w 0xfec57b41a58ff6 0x31cc1f58b11069e 0x207421d8c550606 0x1e143b4877f0ea2) (w 0xaf44e841af8b9e 0x173c3bf8751115e 0x8ec7bc87cc8477 0x153c3c287691b82)) (q (w 0x326a11dc5cf0c2e 0x14ac3c6813917a6 0x37043e98aef1192 0x2364181823b1056) (w 0x190c3c287690efe 0x185c2a7810d0f12 0x2cba11dc5cf065a 0x22bc1fd8af1038a)))))) (q (q (q (q (q (w 0x1d4462a83eb18e6 0xfae2e7810d0efe 0x1eec21dc08f1985 0xfac6e087d31216) (w 0x153c0d281af0476 0xdc086832d0c2e 0x173c3c2876902ba 0x28c523804f08be)) (q (w 0x1eaa0aec011041e 0xdc6e08281011e 0x23e14386170b1a 0x1f24056c0ad006d) (w 0xa6414b808f065a 0x23e107804f02ba 0x126458b8111096d 0x1e1c39b877d1286))) (q (q (w 0x370419680ac82bb 0xd2467c86de815b 0x1d0c4d541a58266 0xad438541af958e) (w 0x22bc21d87bf1b22 0x1d943b687510c86 0xcb430b854f13c6 0x36c211dc2410a2e)) (q (w 0x1644ea43eb81e6 0x7d40c1862f0026 0x1b6c36e87130d46 0x1974325869b07d6) (w 0x69420581af10d6 0x3f6c45741838482 0x145c2ab81c513c6 0xfae02f8b96834b)))) (q (q (q (w 0x17dc7cf445784c6 0xa543df84571762 0x29740d28183050e 0xdc1ea858d1246) (w 0x13c05687d70476 0x20843ff826b099e 0x23c417884d0022 0x2562047c20f0146)) (q (w 0x21ac28286e315e2 0x2dca0c1c303057a 0x29fc0c180f115ce 0x43421d87bd0276) (w 0x373c30b854f006e 0x6bc416829713a2 0x7d43bf875111b2 0x1cdc3be89430f0a))) (q (q (w 0x32ec3c486430f0e 0x193472f88828307 0x163430b82ff01e2 0x23640fa86430306) (w 0x1e240d7825704aa 0x32ec4e8877f0f0a 0x380c05687d5052e 0x20b442987fd1096)) (q (w 0x28c107808f103e 0x291c008804f08be 0x28e2cc8ad6811f 0x16842cf8bd51895) (w 0x56c6558bfc815b 0x334a0c1c40b1932 0x60c146885f125e 0x442cc869705e6))))) (q (q (q (q (w 0x14742d04183811e 0x224c01b41a5847e 0x1bd434a41af8b2a 0x32641b5801d06fa) (w 0x28542cc8deb0a2e 0x1da444b81af07aa 0x172c3bf87850e7e 0x60c40b87e31052)) (q (w 0x16640478011009e 0xb424a84148307 0x1fd43f08551172a 0x57c3fc402d9036) (w 0x57e2e5877f0816 0x1a4428b801d1931 0x2214555817f10d6 0x1df44a188971186))) (q (q (w 0x172c3c287690816 0x18c437e8e5a803b 0x1f74368825704aa 0x154480188c3003a) (w 0x1d4444b894302be 0x1dfc3c2877d0e7e 0xb6016840b0b96 0x1cfc44b89f71869)) (q (w 0x172c43f877f0f0a 0x3f2c414824f0602 0xb440b87f70fc6 0x23c008845f0306) (w 0x2b1c20b402d8b32 0x102c42086d11802 0x21ac32e86e311b2 0x210422f855d02bf)))) (q (q (q (w 0x250c555877f0f0e 0x207420585cf0efa 0x57c3bf41838022 0x1df44a18aab0f0e) (w 0x117c0c188ab0816 0x173c3c288971082 0x107a0afc011103a 0x250c0af818386f6)) (q (w 0x3f3c42085cf0efa 0xb440e882b0fd2 0x207a016c08f0022 0x3f7a0afc01114c6) (w 0x210c107c61b1ffe 0x2ecc13684428477 0x225c4e8825304a2 0x1df44a18aab0f0a))) (q (q (w 0x225c4a6840b0b9e 0x315a11fc5cf0f0a 0x9b626c826f06f2 0xb411d823f02bd) (w 0x57e146804f011e 0x13c0af820f0fd5 0x298c421415f805a 0x1dfc5318e0c8477)) (q (w 0x8fe14680110b9e 0x57c11f8a630fd5 0x298c416415f805a 0x212a0afc02d02be) (w 0xb6016815f14c6 0x13240ad8c9117f9 0x236400888210a2e 0x447bd882f0e7e))))))))) (q (q (q (q (q (q (q (q (w 0x167c28d862e82bf 0x6944a6878d10d6 0x2af47b8423f8aa2 0xe41298ded145a) (w 0x400c11f8bb301d2 0x154450a894d13ee 0x2aac70d87d705e6 0x1b0438e87490eca)) (q (w 0x21143f6884d02be 0xf5441788210816 0x447bd8599035e 0x57e027808f005a) (w 0x5ac0b388871e2d 0xbcc710805f04c2 0xa2c14487bf0fae 0x16640d7815f050e))) (q (q (w 0xb47bd87ed009e 0x214a0afc08f0022 0xb47bd815f041e 0xb6047804f0022) (w 0x39540aa81f903bd 0x23f406a80dd1362 0x39e40afc2f318ea 0x4460381af864a)) (q (w 0x1664016808f009e 0x8fe7e38036841f 0x126432e42bd8b2a 0xdfc72d8b5d0aae) (w 0x1c31886f10e06 0x95c12a836b0c5a 0x210420586d1133e 0x1df44a187510e7e)))) (q (q (q (w 0x1fe422f85cb0efe 0xaf41ea80111036 0xaf220ac599009e 0x2bd40c044178b32) (w 0x1c0c1db81c50572 0x95431680070d32 0x166434b42b984ae 0xae220fc011011e)) (q (w 0x27d412b825516d6 0x221480187f30573 0x1d443be840b0aa2 0x1e243218785112e) (w 0x9ac1ea85cb0efe 0x26444d8446b88be 0x11ac40644d98c2e 0x10540278417083e))) (q (q (w 0x1056016808f041e 0x278c66e89950571 0x37ac28b8c9906d6 0xae641581a50b32) (w 0xae220bc0f31bb5 0x190c44282bd07aa 0x1cfc3a88769112e 0x1dfc3c2877d0f12)) (q (w 0x3f2c41487f70b96 0x83c20a88171056 0x44027845f0b32 0x83e016826b011e) (w 0xae660688a11b9d 0x298c15e4415903e 0xc940af42bd809e 0xaf40198011009e))))) (q (q (q (q (w 0x13620afc02d011e 0x172c3c288971386 0x107e0168033011e 0x61474e8c3d036d) (w 0xa747df8f1702ce 0x5761ff815c836f 0x1c340ae8de906cd 0xa5c0fa80f10042)) (q (w 0x190c3c2889711b2 0x1b4412a82570f12 0x1dfc39f89ab0816 0xfc468b415d8b96) (w 0x5743ea81b70c22 0x37c1ea80331386 0x4420a88a10ffa 0xaf40af841f05fe))) (q (q (w 0xb4107823b009e 0xae442540df811e 0x37c15c882c82bb 0xb4027820f02ba) (w 0x301c03c81ae81bf 0x13c016808f1ef6 0x2b84016c0df0022 0x1664008843d011f)) (q (w 0x743f740df805a 0x172c3bf88e9146e 0x3cc4108864e803b 0x335454e82eb05d2) (w 0x102c461801d109e 0x166470880a31a42 0x225c3bf88e90e7e 0x1cdc3be89430f0a)))) (q (q (q (w 0xb406f85cb0f0e 0x27c4415401d8022 0x172c3bf88e9003a 0x25fc411401d805a) (w 0x23a400880a3903a 0x443f085d30efe 0x172c730877e81bf 0x223403f805a82bb)) (q (w 0x19443368c5704e2 0x2b1c5db836b0c6e 0x3c447488d90816 0x3f3c75489d502bf) (w 0x190c0ae884f0fd2 0x1df43c488d910fa 0x185c17f85cb0efe 0xb404780df0afa))) (q (q (w 0x260c415408f8022 0xb404788310fc6 0x23e008802d087a 0x5fc184856704d9) (w 0xba41b385250ca2 0x21f42f68c1f0bd2 0x94446c88e9112e 0x1df424a849904a6)) (q (w 0x243c4e8877f0f0a 0x210c42a85cb051a 0x207c416884b0fd6 0x5760088dd481bf) (w 0x1974371805704e5 0x1e1c1848b3f0c9e 0x2aac43e8785112e 0x2b1c4fd877d1286)))))) (q (q (q (q (q (w 0xdac4748bb70816 0x173c3bf88d913c2 0x2edc6ae815f051a 0x27844fd8981158e) (w 0x225c474840b1186 0x1df44a1887d0f0a 0x1e2432187870e6e 0xa342e7877f11b2)) (q (w 0x6be635845f1026 0x6bc3f789850fd1 0x23c016801d02ba 0x36c19482d482bb) (w 0x6de1fb85bc835f 0x4cc3158c190971 0x2464042827483eb 0x1964256830902fe))) (q (q (w 0xdc1ea858303ea 0x193433a872f035e 0x145429286510042 0x307c2f482dd05d2) (w 0x21f439b8643134e 0x1e1c3c488e91802 0x174c146877f0efa 0x20c43f1882b1052)) (q (w 0x180c22f815d102e 0x7406f8001009e 0x10f40478011005a 0x1d9a00ec011005a) (w 0xdc78780db001a 0x18543138583010b 0xb40278c07064a 0x25bc236401d803a)))) (q (q (q (w 0x38da047c617065a 0x185a00ec02d003a 0x74408402d9b46 0x11cc2f98c50803b) (w 0x184401b83a508da 0x37e02788930c2e 0x79406d8a991efd 0x16240aec8a5006e)) (q (w 0x144a06fc04f01be 0x11b479a85f303aa 0x13c70941af874a 0x37e06f801c83cb) (w 0x6be2c481af0c21 0x37e06f90150039 0x37a0fac04f006d 0x37e00e81a103ca))) (q (q (w 0x21ac32e86e3086d 0x2d720f2c3010612 0x2e540bf84d1095e 0x21f43c381e50f26) (w 0x1df44a181830efe 0x72107c28d0b96 0x3244681423b8976 0x34642e5877f11b2)) (q (w 0x37c00e804f1772 0x2e52136c617185e 0x1f8440d84d306f6 0x225c2c3854f0fea) (w 0x9ce00885cb0f0a 0x79443782531a99 0x1fe40c1900309aa 0x1e1444b87870efe))))) (q (q (q (q (w 0x1df44a18aab10fa 0x202a0f2c40b0b96 0x1df44a18aab041e 0x1f7c2e581e50816) (w 0x9cc2a784f908be 0x9b42c3801101be 0x8fa0f2c01d1462 0x142c6ac420f809e)) (q (w 0x13c01b84c1047f 0x201c00e81e5041e 0x386461b826683cb 0x21cc23985130bee) (w 0xe94308803303ce 0x37c0f281e78b12 0x27820f2c04f003a 0x236443e864302be))) (q (q (w 0x1dfc3be878913f6 0x20043ee85d3051a 0x28d43fa420f8816 0x24fc1ab426d9046) (w 0x19643178d6b1626 0x60c107830910d6 0x250c39b836d176e 0x1df43c38ca711d2)) (q (w 0xdc2e9810d0efe 0xd9a107c8010fba 0x21ac03f8685072a 0x3c4138817f02fa) (w 0x2aac1278301116e 0x250c3218e630306 0x236447486bd10fa 0x173c3bf877d0f12)))) (q (q (q (w 0x258c73140f18816 0x9b410780f1051a 0x83e1278c4081e3 0x3c647580f100a1) (w 0x3c2136c55d1155 0x13e4027845f0476 0x440f280df003a 0x185c5fb861481e3)) (q (w 0x3c40f28dcf0477 0x3522078c04f003a 0x11cc68a80d3156a 0x16240088a4d10e6) (w 0x184431380d3874a 0x7940788589022a 0x3dea078c0df003a 0x37c00880f10976))) (q (q (w 0x13c042401d803a 0x303425e8594810b 0x113206fc04f0c2e 0x21406f88ed09be) (w 0x7430b8c0d0b2a 0x35146e440df809e 0x36a4272844d150e 0x4ac647844c81e3)) (q (w 0x28dc40941e5825a 0x79406f802c84e7 0xb600e804f006e 0x153c1bb874d00a1) (w 0x37c30b802d010a 0x74027803703ca 0x1124048845c805b 0xdc008802d089a))))))) (q (q (q (q (q (q (w 0x1172016c01d009e 0x112c0f280110876 0x13c01b802d0136 0x14625d802d803a) (w 0x13c01b8caf190d 0x8fa042c051005a 0xdc0428d57074e 0x7430b804f02ba)) (q (w 0x1441af4085805a 0x4b4016815d17b6 0x740278037010a 0x4ac0968d0280a3) (w 0x11cc1d0848b020e 0x8ec008812b08de 0x13c01b802d00a2 0x4422e8fee805b))) (q (q (w 0x11340468b9680a3 0x11ec4db4085870a 0x2e643508891110e 0xcc3948085013a) (w 0x740168385089a 0x2466e18b96811b 0xb400e8385011a 0x1f540b2800e811b)) (q (w 0x11f42fb80dd02f2 0x11cc26b8a15110e 0x2034405861108da 0xddc1f983ef0702) (w 0x98a06fc0111142 0x112405a80b105e6 0x1e1444b80df089a 0x7404687df0b96)))) (q (q (q (w 0x117447b40df805a 0x23400e80df0022 0x273c197861681bf 0x74019804f01be) (w 0x1c44dc40df805a 0x370c443847d0126 0xfc41f9846d089a 0x740088325180e)) (q (w 0x50a0aec0df005a 0x37c0ae8d3507de 0xb400e8033011a 0x6bc0f3408d8022) (w 0x236016804f011a 0x82a06fc9cf1fed 0x3e5c00741438066 0x12f425f815d8022))) (q (q (w 0x54c6f64165811a 0x122c1e885bd0492 0x35406e82cd02ba 0x11b423980011a2a) (w 0xe041f6861714c2 0x7402783f307de 0x594008808d005a 0x11cc20086e08003)) (q (w 0x3c78b83a31ade 0x298430886690022 0x2c405a808d0c2e 0xcc0b289c3013a) (w 0x4224844d005a 0x160c1d54001803a 0x684046802d0002 0x160c3134001805a))))) (q (q (q (q (w 0x41928c070c2a 0x207a000c08d005a 0x406f40dd919a 0x34d206fc01d005a) (w 0x34c0a1803307de 0x34e4e7861714c2 0x34c226809300a1 0xb406f808d0286)) (q (w 0x1d9a000c001003a 0x4408401d81b6 0xb62728c1c8003 0x16a028cb630d49) (w 0x248c0fa408d95ca 0x4024861901a7 0x102c40340df8022 0x20346cf84fc82bb))) (q (q (w 0x3ad20b2c80502ba 0x11f4800800b05f2 0x248c38d8767110e 0x440248a570b0e) (w 0x186430a80df0256 0x61c30b40df8002 0x40088049009e 0x34546af8c30830f)) (q (w 0x386468b846d0012 0x12f41c38c8f07de 0x454b80df0092 0x13b404741a18022) (w 0x3aec0088a970092 0x4454b846f1c32 0x6be0838c30811f 0xdc1fa839b0916)))) (q (q (q (w 0x12fc0478d151abe 0x61c197860f0342 0x37c30e8405152e 0x440008049009e) (w 0x440698048811f 0x50c01b40d38002 0x12402780d3011e 0x13e0088001152e)) (q (w 0xcc00888bf0091 0x34e000804f011f 0x38443ef86b31025 0x11cc1b187668287) (w 0x2a5c3f98143017e 0x187406f804f0066 0x23e20c3c0110002 0xcc02488510252))) (q (q (w 0x61c0088001009e 0x3ad2069c0d30c1e 0x28a441141879ca6 0x79e0c88ba28343) (w 0x5920fac4ed13ad 0x153c3ef87f3049e 0x18442be8e11065a 0x37c239838d0092)) (q (w 0x13c06986150256 0x34e0088001152e 0x50c05f8e270ecd 0x37c0198a970fe6) (w 0x13c069808f0afa 0x3c400880010092 0x13c06981e5011e 0x13e00880010092)))))) (q (q (q (q (q (w 0x1f8440f8ceb0f95 0x13a047c8230fea 0x400880490976 0x460e382c28003) (w 0x13e26988cb0ba5 0x131a069c3250c29 0x37e28c89ab1c0e 0x1efa078c58b1f91)) (q (w 0x68440f41438516 0x6862a98c7282cb 0x9da0f2c41317d1 0xa2105c83f19fe) (w 0x98c638806f040e 0xae6206883e847f 0xab422a81030179 0x56c265410380de))) (q (q (w 0x59c0c281ba857b 0xd7e3b9883286af 0xdee206840b104d 0xf4424243878846) (w 0x297c001837e872b 0x1bdc2058b17087e 0x39c4814439b8c72 0x2ec07f43a3904a)) (q (w 0x2e8c13d87268177 0x2ec05e40b18162 0x17940d481b104fe 0xa9c036845519de) (w 0x2f627685e08177 0x2e8213dcae91871 0x168466e81e9033a 0x14a465c43a78992)))) (q (q (q (w 0x2c23f83728757 0xfce350809d085e 0xfcc019893b173d 0xaac2f143f3889e) (w 0x1b4c1984405889e 0x11fc1e7803519ca 0x2d4c1ac893b001e 0x107e7408028882b)) (q (w 0x26404d84150891 0x18642ec84ed116a 0x3a0204cc44f080a 0xfca20aca810bee) (w 0x26627688b50132 0x176404c841518cd 0x349204cccdb080a 0xfce36d86c3160e))) (q (q (w 0x266227809911ad 0x4f2202c4910fc9 0x98a080c1010246 0xaac6c78123a00e) (w 0x105627788d6827b 0x1fbc3d68b490fb9 0x2e9c3c944378fe2 0x11ae4f587b4887b)) (q (w 0x1f92245c37b151d 0x1dec42e4495861a 0x1e4c72782748933 0x12be3c587ee895b) (w 0x134656a8ba71cf5 0x5bc273854f12ad 0x199436487a3095a 0x12b6268824f0b8e))))) (q (q (q (q (w 0xdee245837b102d 0xb64169812b17e1 0x136663c87ee8917 0x137e592800106f5) (w 0x125c49288c116b9 0x13966d684d1102a 0x1e8c38f84ad1c61 0x1f7c40a8497124a)) (q (w 0x12b626884e506ee 0x1ed44198b490fed 0x2ddc14384ad1062 0x12b62748459122e) (w 0x1f7c7338acd1001 0x24943d088e90976 0x205440384d1092e 0x12b625682ad1352))) (q (q (w 0x126c24e86c3159d 0x253c69382890f2a 0x17142058411178e 0x328472b8e0109be) (w 0x395c700888909be 0x13941478b4889cb 0xdec7008a8d1cae 0x134426f8889170a)) (q (w 0x3f476b428f895a 0xbcc2fe89111ca6 0x2492256c61f18be 0x12a45638bb71822) (w 0x27b43f087f10fde 0x1ccc47487350e26 0x4ec2598731119e 0x13de4a387e289cb)))) (q (q (q (w 0x1cc446784e51066 0xdec3cf813b0966 0x13961478a97095a 0x28a280c97f1039) (w 0x2dc029880917f2 0x12cc039812f0976 0xdec15680190882 0x23a43d1871f0e26)) (q (w 0x28e3d387370f42 0x1ce44f0815f0845 0x190c05187b30f82 0x1e843d487130d86) (w 0xdec4a4830d0f46 0x12b427288150fbe 0x201c1478a970f3e 0x34345a487f48147))) (q (q (w 0x2c720afc7b3104a 0x1b2c693811f120e 0x1e3c1278ae3119e 0x1a9421b8b4912da) (w 0x10d4268873905c6 0x1443e1411f8d86 0x2b1a028c11f0fe2 0xbac34083670822)) (q (w 0x2dcc1a2823d0472 0x233c3218aad120e 0x5c409d878f0f36 0x200c3e387af0e72) (w 0x57c0288e670fba 0x204c361871309a2 0x1443ca857a80a3 0x28c36b8a970976)))))))) (q (q (q (q (q (w 0x2474658405189d2 0x20f409d8491023f 0x57e3e087ef10ba 0x12743268cb50f9d) (w 0xeec66384910936 0x17a425984b90692 0x23a439b8643183e 0x8e63d087a70f52)) (q (w 0x4ec11c8cb11011 0x12ec2574239861a 0x12cc39988e90bd2 0x1ce409d8239080a) (w 0x1eea11cc4e90dae 0x1edc659851f0976 0x13a436b82390f5a 0x1b5c028815f102a))) (q (q (w 0x1f7a028c4e90146 0x1cc4467815f9962 0x4ec40a84910966 0x13a436b87b11012) (w 0x28e0518051151a 0x1ec411ccaa50b25 0x125c3d186c30e3e 0x1c7c11c428f9292)) (q (w 0x8e64a487a30d86 0x1afc4014437892e 0x21746fe8238895f 0x20fc76e84328473) (w 0x2244007420b8416 0x3212283cf1f09cb 0x142e5cb8c8916da 0x20c460788c10889)))) (q (q (q (w 0x8e611c87ee888b 0x12ca28dc13b0f59 0x1264699451d81ee 0x198c39944998f86) (w 0x126467b846b1056 0xddc647879f088a 0x1cc61185ab09ce 0x284417f84bb037a)) (q (w 0x26a43638dc1031a 0x2ddc22784e90bc2 0x11162138ccd002e 0x20cc3f18a0508d5) (w 0xb74260813c8933 0x24944bf85ed1db6 0x1ccc39888e9119e 0x146e658851a827b))) (q (q (w 0x146c24a8d750a15 0x3f5a24ac775124a 0xb744bf826303b6 0x12543d088e90bda) (w 0x195c46e813d0966 0x111424c8017084e 0x1b1c5bb8ccd089e 0x8e43e0413d89d2)) (q (w 0x12564f385ec8473 0x1ccc33e88e903ba 0x1f0c09d84b30e6a 0x126411c813d0fe2) (w 0x113c66689a90d8e 0x12ba09ec44516ee 0x125c3f887c30416 0x2d2428387f683bb))))) (q (q (q (q (w 0x20cc3f18b390516 0x37f422f8d7503ba 0x26a4363813d0f3e 0x195c46e8b77089e) (w 0x333400b84e9084e 0x10d422c413d888a 0x115c0eecb77027a 0xe6a105c5ed05ba)) (q (w 0x2c211ccb35061a 0x8e473f88f91516 0x26ec492821f05fe 0x1c7c46787371636) (w 0x82c3ca878f0f32 0x7740528435099e 0x1b1c40a8b77027a 0x15ea058c9a91026))) (q (q (w 0x98a0eec7b1177e 0x12cc0298733182a 0x1ec4404813b17f2 0x204c36b81dd152e) (w 0x201c27489a9027a 0xfac23541dd8162 0x3f5a105c8d90e66 0x82c36b84bb12fe)) (q (w 0x1e542f682dd04c6 0x26a405888130e26 0x236439984b309d2 0x12ec28041dd83ba) (w 0x4ec259873311d2 0x208c40b86d70f66 0x4f427480b103ba 0x124441e40b19352)))) (q (q (q (w 0x124440a41dd90ba 0x1b1c54b88090417 0x205209ec0b1027a 0x1b1c05882399d1a) (w 0x1f7c4b587c88163 0x14b46878347046e 0xc1c36b80170276 0x1a943cd864305c6)) (q (w 0x2c436b87b109d2 0x2c609e87f309d2 0x204a09ec2e11585 0x1b1c40a89a90162) (w 0x180c26889c88163 0x2ce459487ac8737 0x24945b0839b0f6a 0x1e6c47488cf0c86))) (w 0xe6e30184d10f1e 0x1f5c4bb1ccd 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2089179),(3,224854557343762),(8,94904624722236330264117283),(14,8634062628077182607519),(16,224855228514332),(22,9408915964910835785887),(23,222656339492894),(36,136904634491092),(37,193520355352645),(39,544996034964144183),(40,628949711471172944512136167592),(60,140204713058487),(64,1693470020338655316),(66,127008023109785),(68,873787398823288983),(70,1274534089319424018),(71,623994323171265793150015078484),(72,127008023036087),(75,968380583385489559),(76,1139547609352544425),(81,76775977109572177968414888),(83,1585318747558830101),(86,61151384105179070044943191091162890268),(88,136905372786872),(92,75263528436841001277137032),(93,1121513417485918361),(94,1153058409308160169),(96,544997684500103247),(97,140754468823260),(105,140754602647735),(108,103364026114156),(110,1080980467191062612),(111,881451091072499805440369197074),(114,9335034398176925941915),(120,140203504623791),(121,1441185969377509405),(123,1245217),(127,12349350046),(128,12684894363),(129,1121513415740956808),(130,130305819607204),(137,210015244001311),(138,140203504820414),(139,1270064574820999191),(140,8458710629300250970653264991240213),(143,572008835829915680),(145,959373385875783842),(146,9297996782744386895935),(152,12987768866575594233864),(154,11806479187917081387033),(155,193520354959385),(158,216059135631419),(161,1116976278525124663),(174,14361993299),(175,210018935758939),(178,623994323983039618283073077307),(184,1396185707164540963),(187,1612358492499599401),(189,1612350795918204963),(193,1540287703248707663),(195,9187473960785855938706),(199,1148518522038804630),(208,1630372891680661578),(209,968378385838825625),(210,1657386792662163501),(214,954852741670437013),(215,9187473947590642647197),(217,25502892157),(219,8892402629997260832849),(230,6937351643847034716768312593145895),(231,8707921659766834151599),(233,14094276344897459699798),(235,9408767322481753350302),(237,129206911778965),(238,1144052858447954015),(242,1540281106178695193),(243,1121523313560445091),(245,11216124833512066236456),(246,1720444883825385559),(250,140754200354985),(256,1148521271623278765),(258,8080516169785152913555),(260,27986313341),(261,17046429787),(263,66525956890679),(264,1914091971288031279),(267,1342104577746755623),(269,9372081028507381448758),(272,128452426897000134244384806),(273,16107577515),(275,77380144848956864553386152),(277,103366643802266),(284,17047404639),(285,1148556460089499838),(286,11806479191216153272361),(287,8744716069821761413304),(290,72846562137745039782396073),(294,136901748433065),(300,2435231456198285082642),(310,1612350795918270511),(313,208924121636971),(315,1144051209248342203),(317,1153060607660564669),(327,83571407249463),(333,819747501359702073),(348,1144034160575946835),(350,23892107332),(352,792376528107145132633334587418),(355,6369374840931900075437192479227932),(363,995399983804268701),(370,1747605571018563643),(371,14648246065133437509683),(374,4575134837390646280220),(376,13691756731),(379,139101912670395),(393,1765453939111059511),(394,544996034964029478),(397,210015244214303),(399,115463853326510728799469599),(410,69827377963095),(411,69827377897575),(426,179226771349575),(427,8560118013149324796040),(429,119860593516741),(431,9372081028507381710934),(435,6896229738623997239905925789351954),(445,119861130461267),(451,1531343734435389460),(458,1067474622353146012),(460,14462756321575989264414),(461,63309534146666606214462911276086943800),(465,628946084140181149283106750548),(467,911231467481445200318402191388),(469,213312839983132),(475,896368328881499156793367478314),(485,77380144857964063674065071),(493,1657386792527847503),(494,210015244394575),(501,208922712948861),(505,794832768786544435389847232562),(514,981884782848499766),(522,136905372663977),(523,792315780285699283117016465452),(527,918837690426007708),(530,841824919265624663074185379860),(531,127007888703656),(539,69824827285529),(540,12214804537),(541,104465886863513),(542,93701122785810777024946214),(555,127006210982041),(565,1585384726779904086),(577,138553297944788),(579,8855473066866287550488),(581,9372022453122037629098),(586,208919558332437),(591,1540287703517159503),(594,1720444883556851791),(596,1860056470931521615),(598,1139547611097161896),(616,139650460467263),(620,1135009372893061174),(622,140204444623079),(623,117661972283475),(626,990912327565402274),(635,14094276342698436444246),(645,1040452474900226235),(647,1711494314721255526),(654,23623565406),(663,1657393389933281325),(674,138554573168874),(675,3121521),(678,1144046262788341919),(696,33854018603831621241389086),(700,16912425068),(712,112161730027669),(715,9372081028500267327591),(723,59485244978699422901676454855594704914),(726,129206911991972),(727,1148557009912471767),(730,9482711949502561231011),(733,1144046255204180077),(737,1121528812796190873),(745,25233924151),(760,9298240005711432482852),(764,9335137999114189865113),(788,2435168398105980977170),(789,1441182670775517215),(790,216058464321554),(791,216059135492124),(792,218257487577106),(793,220456510832658),(794,222655534088210),(795,220457182003228),(796,224855362748446),(797,27985420396),(798,1121523313560445097),(799,3481897),(800,3514709),(801,3547457),(802,594281345077744705445953872008),(806,213310356422684),(807,2878034374362090684444),(808,217708402933788),(809,220457316237342),(810,222656205258780),(811,8560329682881567023240),(812,213860246470686),(813,1139541013624758459),(814,217708537167902),(815,14646976032994008252434),(816,28454830130),(818,28253503538),(821,3252501),(823,3350805),(824,3186967),(826,3252503),(828,3350807),(829,76171182036749605644992624),(831,3514649),(833,3186971),(834,3219739),(837,28723265586),(838,3514711),(845,3252519),(847,140200350539951),(848,819742003801809045),(850,25502392379),(851,3186987),(852,3219755),(854,9298113878537547243672),(856,3514715),(857,563009331009085466),(861,3383643),(862,3416379),(863,562997786136993817),(865,3449143),(866,628944270603760678959393521777),(868,3547447),(869,3383611),(870,3416411),(872,27985068082),(873,139104060407995),(874,195720317870121),(875,136904768675993),(881,3219787),(882,10441334570166161858626),(884,3252549),(885,3318085),(887,3187015),(889,3252551),(892,3187019),(893,3285329),(895,3318091),(896,4169428064409286533161),(901,1441184869328953369),(904,544982288719872020),(905,3449173),(906,128654538793125),(908,103372529658065006959230998),(909,140754468700379),(911,3449175),(912,4058747618660606165062),(915,101166345371796),(917,968378385838825619),(918,118761551593629),(923,3514721),(924,100066833662009),(927,3416421),(928,3449189),(931,4169459615997909983273),(933,572017632728301606),(934,66527836299334),(935,3383659),(936,3416427),(938,3481963),(940,37480832969676653955743772),(942,12617973923),(947,1053962723153952922),(948,3481969),(949,108208232837426736717086790),(952,1720444882952609847),(953,9298240003518382465110),(954,1720477324451766366),(955,68726657941564),(956,13355951675504417628234),(960,69827109281817),(961,210015244501051),(965,1053942376752324662),(966,4169328977519896150044),(968,15905824889),(969,11437260581316170539046),(974,3137905),(975,139652608213087),(1069,1144050657008746559),(1071,12617809977),(1072,100066833408057),(1073,136903896244377),(1074,66525956866098),(1075,8388976681),(1076,7932928714643200041113),(1077,215509513912350),(1078,8560118007651766681736),(1079,31132717844420014532444178),(1080,1720444884026351671),(1082,139104127639708),(1083,4132435506966810705950),(1084,3137657),(1085,23892107372),(1086,3383607),(1087,4464575970687882510377),(1088,2804202360970796040210),(1089,213859441066002),(1090,1612350796187099174),(1091,139103053766828),(1092,963886880704323638),(1093,93695551328666912121307177),(1095,9408681751889541669027),(1096,120960977428627),(1097,140203705983135),(1098,1878102208072556626),(1099,3481959),(1100,33249260347935453385998374),(1102,8120729636),(1104,140204713058511),(1105,23892369444),(1106,140201558532283),(1107,140754468692181),(1108,140204444623086),(1110,210564866211899),(1111,1630365194897940522),(1112,9372081028507381481530),(1113,1342104578082299938),(1114,136903627808918),(1116,3383655),(1117,136901479940246),(1118,140204444623017),(1121,13209409044479287640143),(1122,544992184458739750),(1123,102815747006615),(1127,3383679),(1128,572023680311025726),(1129,69827109437495),(1130,4686017992406457630776),(1132,3416405),(1133,572023680512278584),(1135,544983389372448824),(1136,210015244476478),(1137,1153058408234655928),(1138,1121523864994226360),(1139,27985420348),(1140,3416445),(1142,8634062628077182599319),(1143,68727597400120),(1144,127008023011478),(1145,1153061708514517182),(1146,990910679573176515),(1148,136901949841558),(1149,4685981960860928294960),(1150,139100973129882),(1151,15238064573655093862462),(1152,4169446102448839639090),(1153,572023679236948024),(1154,968380584794800279),(1155,210015244378174),(1156,25703686199),(1157,544997681479884825),(1158,3449209),(1160,139104396091548),(1161,1720568580225490976),(1162,140754200232119),(1164,8120942617),(1165,113262516822174),(1167,127005875314838),(1168,69827109437502),(1169,140754603008207),(1170,210015244443710),(1171,1148521271623344282),(1172,1612358493171146790),(1173,1612358493171146822),(1174,193520154107936),(1176,1144019321196175518),(1177,1720444883556876367),(1178,8080547707078648873122),(1179,136904768684215),(1180,25502392433),(1182,190221619224602),(1185,3383639),(1187,210015244501047),(1188,210015244443703),(1189,140204444623083),(1190,1612347497383387183),(1191,69827377872955),(1192,572025879535648830),(1193,140754200363161),(1194,9445854488505041240247),(1195,1720477324451766382),(1196,66526158405700),(1197,1720444882482847799),(1198,131400163336254),(1199,69827109306430),(1200,3407993),(1201,3121273),(1202,9187559539076259831976),(1203,8121057316),(1205,70126220762173494508462216),(1208,32342123319906909152313362),(1209,104576031423285595711430699),(1210,8389599340),(1212,23958888556),(1213,8389533764),(1214,207263646760980),(1215,25502392427),(1219,8121057348),(1220,1603418369159520364),(1221,186923084324932),(1222,1261038683667218452),(1223,4686036004055584063548),(1225,14428987415),(1226,3136320315491635994658),(1227,1441182670104338464),(1228,1441185969377484837),(1229,351322555464122401),(1230,96720928442545886531616816),(1231,195720653922372),(1232,38387453335714659312222246),(1233,229260523446379),(1234,1396148323836420134),(1237,195720251088973),(1238,1720444883556876335),(1239,119861129764959),(1241,1612358492768493606),(1242,136901815623844),(1243,918837139931873428),(1244,104466155413652),(1246,1720444884228071511),(1247,1612358492768493638),(1248,111230473644515311555035244),(1250,25233924121),(1253,11806488197316097802265),(1254,210015244476475),(1257,8389533732),(1258,186922815889428),(1259,140754200363177),(1260,1121496923871953046),(1261,17181958255),(1262,1720444884228071518),(1263,193520154107984),(1264,186922815889476),(1265,1657386792662171689),(1266,111230030877621545312542822),(1268,1711506412302450790),(1269,23623090201),(1270,423386199232012313),(1271,10920981429183024775176),(1273,3468379744108913549337),(1274,27716632626),(1275,1612349146650828835),(1276,572025879401316407),(1277,544982289659396116),(1278,3449191),(1279,842274297670394025),(1280,1400721750908461150),(1281,1612349146650828841),(1283,69827109306423),(1284,69827109437531),(1285,140754200223897),(1286,1076489516310028442),(1287,9150544430646875717796),(1288,1040432681274646678),(1289,25503285373),(1291,9187446923243293974664),(1292,27985420401),(1293,68725785460768),(1294,136901479096343),(1295,76170812710020874918305886),(1296,68727597793336),(1297,209465488818270),(1298,572025879535648862),(1299,572025879535534140),(1301,209464347910182),(1303,563016481123041336),(1304,140204713058539),(1305,23892369516),(1307,208915598811243),(1308,572023680311025758),(1309,206716306710561),(1310,9408920470160737034395),(1311,23622975513),(1312,210015244632123),(1313,34156213174231239150084121),(1314,9334912792741924946078),(1316,140754603040999),(1317,193520355221533),(1319,188574767890526),(1320,1657417029433278572),(1321,1657386792527724585),(1322,102816686645417),(1323,140204713124078),(1324,15532581896262875619353),(1325,195720653414436),(1326,17114710079),(1327,23576045938027306682605586),(1330,463922444504686642),(1331,108207716049331009153196087),(1332,118210789105823),(1333,1121517267924459668),(1334,1396172513293557801),(1335,130857655902378),(1336,140754603008187),(1337,71939646596765414036332702),(1338,15436726471),(1339,8634112170971282735253),(1340,140754200436905),(1341,9371999958215322099796),(1342,1148554810352271576),(1343,12988048106798344429600),(1344,139103053717676),(1345,1076488965346123938),(1346,131957302050973),(1348,11585127268431583174682),(1350,139104932995291),(1352,1058450378654703779),(1353,1720444883825385566),(1354,1720444883825385563),(1355,136903896236219),(1357,9298240003514221715480),(1358,23623032863),(1359,58492968653664808338704589555314737170),(1360,855787295844130979),(1361,1053958868621434964),(1363,3121495),(1364,1540282755714834502),(1366,210015244181535),(1367,115463853326510728799469615),(1368,130307832791211),(1369,1058450378654703789),(1370,132507057873052),(1371,963886874597425235),(1372,631421964144838831098360520840),(1373,1540282755714834454),(1375,981902380738797652),(1376,963872581214756922),(1378,181973603860498),(1379,186922681647181),(1380,459408398442840082),(1381,25703366706),(1382,572008835225968695),(1383,421968579764885573702909716409178833223698),(1384,195720250761257),(1385,1022571721894742166133526904891),(1388,27505866598602031528951835),(1389,104465954168855),(1390,1153058408234410137),(1391,1153058408100192409),(1393,11437553315291949621270),(1397,995415378645057725),(1398,28790472784),(1400,1486237360290619461),(1401,1441214007192395801),(1402,11806461204855593074729),(1404,3992318001811002084079546990054010034137038866),(1405,229254281846834),(1406,136903627563161),(1407,13577312604388932247593),(1408,1153058409375523029),(1409,4686017981958144327735),(1410,218259165700130),(1411,136903627808791),(1412,213860716535842),(1413,12175328514744127152194),(1414,1720444883825049647),(1415,1153060608599883932),(1416,202317723713613),(1417,23623090205),(1418,6198790603742216781847),(1419,1540282755446382614),(1420,1486240109874995269),(1421,210030344265807),(1423,11585406543835483824178),(1424,1139531116745236676),(1425,1040449724778659998),(1427,14497275927),(1428,125736255201669285199405106),(1429,216059739791394),(1430,1540300897388240918),(1431,181974409265182),(1432,1612349146651041871),(1435,1540282755445907475),(1437,1540282755445858323),(1438,1153058408100200601),(1440,32039412254177979615510556),(1441,209465488687166),(1442,27985420347),(1443,208915598368813),(1444,572025876112670745),(1445,195721458720809),(1446,2629947),(1447,12765570287405265018909),(1448,193521630560333),(1450,8518926504459893216379604709318684),(1451,2892123),(1453,1765458338164301890),(1454,1540282755446382662),(1455,1540282755446251587),(1458,10256777031044749778965),(1459,118487717339029338749460558),(1460,2892097),(1462,1663173),(1463,1612349146650714147),(1464,767592345487607844760214749240),(1466,208915598368797),(1468,4132435506966810689564),(1469,1720444884228071486),(1470,1720444884227702831),(1471,1720444884227678255),(1472,16107151481),(1473,59379131383858),(1475,46734747664434),(1476,1715923141182242890),(1477,1342130966160039973),(1478,1558297154224300058),(1479,1720444884026613839),(1480,9187518980837935972488),(1481,1765463285496799278),(1483,1892498),(1484,100065961246871),(1485,140203236384958),(1486,178126521458757),(1487,136903627808966),(1488,2804103279580172009500),(1489,136901949841574),(1490,1148521271623344298),(1492,8744810636617775857818),(1493,529889116310761553898064273463),(1494,104466155413658),(1495,20871528498),(1496,16980213949),(1497,31133049908326391303356434),(1498,117110606332057),(1499,25502392365),(1501,68726725165106),(1502,3136257265096450080786),(1504,7969822187946138304648),(1505,1153058408100077721),(1506,65289927187889774153334920),(1508,11437553313642615029798),(1509,1139531116543770772),(1510,208915598770235),(1511,23623090207),(1512,210015244656719),(1515,8389599292),(1516,12684599417),(1518,27985420365),(1519,115465181766875636000579666),(1520,93696436745360302324047897),(1521,856739739813442738857416294421),(1522,1751970081485447198),(1523,1630372891680661546),(1525,75264118741675052918702232),(1526,1121523315305283753),(1528,1144045709810909342),(1529,1612349146651156559),(1530,1058450378587496602),(1532,186923084324884),(1533,562984042241654809),(1534,139100771614868),(1535,12988021098945347944480),(1536,229253879095315),(1537,231459546890348),(1538,1035932928931324066),(1539,140203705983159),(1540,131954214576300),(1541,188022595969046),(1544,114852638899377333298782252),(1547,1540300897656692758),(1549,1720444883825385534),(1550,1148536114761744543),(1551,25502392349),(1552,188022595969094),(1553,117658147291287),(1554,968378385838825631),(1555,13209003790334295916614),(1556,107598382784731776127565842),(1557,2804202359321729925138),(1558,1770108172972425260),(1560,1121499672852316308),(1561,8154442768665032343698),(1564,140754468831445),(1565,1148549312391266462),(1566,131954080358574),(1567,102264782970974),(1568,8120844338),(1569,1720444884026613847),(1570,990909029701664916),(1571,120960776315037),(1572,1941701),(1573,4169315483214023999516),(1574,51512250320768887432064321741725777961),(1575,963875333819523218),(1577,981901827359596693),(1580,767598993546580010801077567526),(1581,14463967798669093511201),(1582,1153060608600015004),(1584,14757656484240582467602),(1585,572023680042491989),(1586,140754468315284),(1587,1121517267924459716),(1588,130306960367764),(1590,136904701575337),(1591,8486331036854419472534),(1593,1630365194897940554),(1594,139100973129898),(1595,1121499123834806441),(1597,120960776315033),(1598,2924887),(1599,1671365),(1600,186922681393172),(1601,631420149132809441467375648930),(1604,120960574849171),(1605,1117013668229980356),(1606,195721459228708),(1607,128657558921370),(1609,1441211808303480877),(1610,120960977133715),(1611,954864287079399575),(1612,66528037658660),(1614,129207382008003),(1617,210015244574767),(1618,14094393464879741657182),(1620,11437526295343385591830),(1622,115465033918152339079446559),(1624,210015244476471),(1625,572025879401291831),(1627,1144042963649085608),(1629,25233924137),(1630,94569275646117),(1631,210015244501023),(1632,25636626463),(1634,193521361985568),(1635,1441211807900737568),(1636,66526158405709),(1637,210015244443679),(1639,1558295504554115098),(1640,25300926532),(1641,11073953900),(1643,1720571878760570927),(1644,23019012146),(1645,1139528917520294041),(1646,195720317820963),(1647,9445854494003337560232),(1648,1000352269940497351730329354272),(1649,1396148323836420118),(1650,855785096552456355),(1651,117110606168217),(1652,11476992165),(1654,92919739654292),(1656,210015244574799),(1657,69521056876091378421235864),(1658,118209782268057),(1661,11437553315291949621286),(1663,15503892629),(1666,8855513644349823500479),(1667,1153061708111470767),(1668,140754603040975),(1669,616563659809352239834249511062),(1670,954863186761908281),(1671,1441220604195168281),(1673,208923316928637),(1676,860289795624386711),(1677,563009332888379442),(1678,563012081667448882),(1679,1711506412973899878),(1681,8376949636931952490052127621267486),(1683,69827377741883),(1684,572025879401316411),(1685,116558635663509),(1687,10404224894390134603803),(1688,115759333264106998689620053),(1689,68726725263385),(1691,1085496715363328169),(1693,120960977461407),(1694,9187406393047214530718),(1695,140203236245679),(1696,963877533245440151),(1697,7896134314482937823383),(1699,14094393462682865885246),(1700,71939794188730202729169068),(1704,9187528014426409336979),(1705,1612420065150820393),(1709,14094348400292474437726),(1712,1135028614817333413),(1713,68727597391928),(1715,115461787800176897257627742),(1716,130306423758996),(1718,130304745775252),(1720,1441185969646010397),(1721,118211795779737),(1722,121510733455532),(1723,9335137999664885350570),(1724,31132976175410885589000222),(1725,132507192090782),(1726,207266465562683),(1727,14094366441082954178654),(1728,945824577541351404649922805790),(1729,963862687354896441),(1730,131957099847791),(1731,1711499814158442582),(1732,264946674347497482404600463388),(1733,65893504672012992762839186),(1734,140754468872412),(1735,136901815509155),(1736,1441214007326613529),(1737,1053959968133062742),(1738,140203236188335),(1739,140754468872405),(1740,9187464955236808442038),(1741,1053925883809447993),(1742,100065759666233),(1744,1139539911093215405),(1746,1720568580225613855),(1747,544985588395606036),(1749,1148519072331587750),(1751,13135162762046695194660),(1753,7822248241954135670930),(1754,104465886994601),(1755,72544109294885952004866184),(1757,34155143051405231082799134),(1758,1040449723100807318),(1759,8523364136590219919510),(1760,127006345191593),(1762,1143997876692525150),(1763,127008022913175),(1765,968381133946601622),(1766,990909029164458135),(1768,140201558532279),(1769,14351828114618972332050),(1771,140204713058517),(1772,981888635099136155),(1774,846777896626626708),(1775,8634031051746929598548),(1776,120960709206169),(1777,15238762551872810606626),(1778,1531343734435389508),(1779,140754468872365),(1783,9298240005711365873700),(1784,1144050659156230239),(1786,572023680713711703),(1787,15238064573652946378846),(1788,1144046261109653599),(1789,1035945570563047519),(1790,1144052858179518559),(1791,136901815509156),(1792,963886880972759098),(1793,1080981572541087827),(1794,13135216819544397938756),(1797,139651869827258),(1799,206720401080441),(1800,138554573144173),(1802,9372081033455855141048),(1803,138552223965370),(1806,1736901),(1807,14765744325),(1808,103365435662484),(1809,74962256307206961366515768),(1810,9298212981914779746415),(1812,195728774242340),(1813,69827109306427),(1814,136901815541929),(1815,113812272791734),(1817,8855473085557985108026),(1818,136903896236178),(1820,112162736734356),(1821,1837514832556367938),(1822,9150666053127730004036),(1823,14832672962),(1824,1810629),(1825,1794245),(1826,76776087826070365248594103),(1827,873787398487720084),(1829,873803341943267476),(1830,100616321048724),(1832,100616656683156),(1833,14832402589),(1835,1135024768069632083),(1836,1720492717882990702),(1838,113262516986039),(1839,66526158405699),(1842,1080992568865448047),(1844,1053944575909773375),(1845,1135009369202589759),(1846,14698455234),(1849,14094366432287129591914),(1850,1135009372893577279),(1852,1080995317913796767),(1854,128105722486932),(1857,115460902113240587350884446),(1858,9150404808061968646292),(1859,106663500767381),(1860,129205636620437),(1861,139104060408012),(1863,229253677801527),(1864,1116992771199557683),(1865,954863182198333499),(1866,1080963973643755579),(1867,846779545894019226),(1868,96722920961181204741783612),(1870,103366375317668),(1871,963872583362273338),(1872,1035930177400258623),(1873,106663500800151),(1874,8634112156673470488639),(1875,14094366441083222614110),(1877,12483289151),(1878,792357796103193085969385381994),(1879,1711499815501119613),(1880,927842140230459543),(1882,9187433415193459392658),(1884,101166345396372),(1885,136901479956628),(1886,563012079788154921),(1888,1040435979876753583),(1889,463915845555773481),(1890,127005942415508),(1891,103371644043164846922571798),(1892,8633932013241286017178),(1893,14094393464882962882622),(1894,1135007170179334207),(1895,7748766872050261587590893558546460),(1896,1585393522872991838),(1897,1035927978377003071),(1898,9372081028500267327595),(1901,1053942376886517823),(1903,14094393464882962882654),(1904,8634112146777865838632),(1905,68725785452569),(1906,14094366414690983952478),(1908,8633932013240480686234),(1909,140203236221103),(1910,75264118629069118711857314),(1911,1787965339641208866),(1912,136903963353241),(1913,1134990677303566430),(1914,1396242340805787816),(1915,140754200363191),(1916,1725005113603834024),(1917,25503432812),(1918,23959928940),(1919,1711507508860797053),(1920,103371791617164167521058838),(1921,7822239234750920949799),(1923,1747412050193326098),(1924,5152326321277028183816853574189183),(1928,8633923006041897058458),(1932,8154447286008555012244),(1936,9372081028507381694548),(1937,120410818838682),(1938,873798943896707223),(1939,563001636306985019),(1940,14094267337698205089876),(1941,92369178271801),(1944,195721459048525),(1945,14021056788617881100317),(1947,25301065757),(1948,1058458075168858268),(1949,114852638899386679147479084),(1953,25300672537),(1955,1058466323251028140),(1956,986394983572717723),(1958,106395655219750747506909202),(1959,12988021098945280852044),(1963,572019282264178729),(1964,968382784556253339),(1965,140754468700364),(1966,210019204194398),(1969,196825936879654),(1971,10182985580287610781717),(1972,1585406717012721758),(1977,151734819397650),(1985,130306893635789),(1987,106663500783765),(1988,968380583385440407),(1989,11437553313092523597862),(1991,229263879389309),(1993,124834799207883084621340695),(1994,1153061708514123951),(1998,140754603090107),(2003,66497967581803813602001044),(2008,1612349146650943555),(2009,207274049486973),(2011,1657386792662171695),(2012,1148549310444986551),(2013,136355080093915),(2014,103366375350441),(2017,109416273132223097295503434),(2020,140203705950383),(2023,1053942376483864633),(2027,128653061865505),(2032,819723858906595387),(2033,12483739699),(2035,140204444623035),(2040,878301993499820183),(2041,195724143730795),(2042,1121525515268055208),(2044,139654890127590),(2045,4685864852973743955993),(2046,12349374485),(2049,1612349146651091011),(2050,140754603040951),(2051,117111008805013),(2052,873799494055248023),(2055,130304745865389),(2059,1121523865060974745),(2060,1121523864993865881),(2065,139648178307105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2440986 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1c1f5839b0fe5 0x179c3018051055a 0xe6e05882ab0542 0x142c03382051e31) (w 0x81625e84bf001e 0x12ca1f5c51f1965 0x1cdc4bf84459fae 0x32c43d087a711d2)) (q (w 0x34ca24cc8090922 0x101624c84050f16 0x1edc3d683eb0f75 0x81415684bb080a) (w 0x179c30180510736 0x14605882a10556 0x2052102c0230911 0x1222028c4dd00a2))) (q (q (w 0x35cc63d839b879a 0xfae22a810310c6 0x1f92202caed0f4d 0x125c24687f10002) (w 0x12be1f083968933 0xc01e8ccf171a 0x16c01f86d08007 0x3d41de86370cda)) (q (w 0x17b42f4842103e6 0x140647488d9081a 0x141e1c8856509f9 0xb6411585091561) (w 0x142e1788e390b22 0x3fa28dcdc7123d 0xab450b81a3024e 0x40c0368bc481ff)))) (q (q (q (w 0x28a292c44f055a 0x181a051c0b10542 0x1084211836b0232 0x1ccc3988713119e) (w 0x27ac248840d0e6a 0x282c3d888150922 0x14b602c84228233 0x3164400824f0fdd)) (q (w 0x15ee71f84308acb 0x29aa2c3c8971ec5 0x38522c9c431079a 0xaac0584595882a) (w 0x16ae3d18cb08b53 0x293a2e3c48d13d9 0x18022e4cc170942 0x80c12545d990ea))) (q (q (w 0x192e02584208407 0x17f2331c5171019 0x27cc3ef466985f2 0x19f63f988070f62) (w 0x1a0646786bb17bd 0x382348cd8b18e9 0xbcc63a82d90646 0x1a5e26081de8d27)) (q (w 0x5440078ce918ee 0x2a5c02f869303f2 0x98c0348261176a 0x1a42349c2f3055a) (w 0xccc16a469185e6 0x1a5a34cc0e10456 0x186434986990062 0x1a440a8800f03f2))))) (q (q (q (q (w 0x9845da8a9700d2 0xbcc156826300be 0x17f41e885fe8d27 0x1a440fc80290d26) (w 0x98c54b806900be 0xbcc1568bb504c2 0x41c0a88c3080bf 0x7f45408029030e)) (q (w 0x17f42ff83d11866 0x8c0d7469385e6 0x2ea40268c64835f 0x240d78b0f0052) (w 0xbcc2fe85ff07a2 0x1a6623b82768d2f 0x17fc34b86930002 0x1c4618469385e6))) (q (q (w 0x61c0a881f9035e 0xa8425e8cb6830f 0x7e40e88261001e 0x61c540824d03aa) (w 0x17c17986991866 0x2c820c3c6930c32 0x8fc34885db18fe 0xbcc013802303fa)) (q (w 0x6be0c386d30d26 0x10b421783cf0b21 0x314a0e8c2d90bb6 0x744131823f1f06) (w 0xbcc63a82d90256 0x1a4c0d781870da6 0x77c11481bc83a3 0x5c0a88ce90a7a)))) (q (q (q (w 0x176c2eb8261047e 0x187c111805f05e6 0x311c43a41518d26 0x15241e7842c83fb) (w 0x1a4c369861f03fa 0x61c36981d102a2 0x54c0b64151835e 0x8c2854153840e)) (q (w 0xaac0a98eb5004a 0x5440c386d305e6 0x2a1428482d882a7 0x54c13180711a56) (w 0xbcc0c386d302a2 0x1c6349861f00be 0x20dc3f4841313d9 0x104c23241518f76))) (q (q (w 0x1344dc8c3082a7 0x1c400482f311fa 0x186434c8890830f 0x98a038c0710d26) (w 0x1cdc28e41af8542 0x182c0fec7a703a3 0x88c24888088447 0x1c40c382ff102a)) (q (w 0x17e02f86930c32 0x215a0c3c0350665 0x4fc08542238d8a 0x4fe6ef881e8217) (w 0x87e303821f0c15 0xa7452a8a810da5 0x10b614f81a2847f 0xda285cd490c2d)))))) (q (q (q (q (q (w 0x1fc229ec5810afe 0x1174225457f851a 0x1646103816c8b03 0x1822349cb890bd1) (w 0x3bb218cc56f0632 0xa846378031025a 0x1c4c1c388048d2f 0x139664e84e4870f)) (q (w 0x2892032c065001d 0xf5c37246998922 0x2a7425880cb0d47 0x1b1e2ac8c428d8b) (w 0xb64169812b0665 0x204c19b880a8dbf 0x12545fc46e1901e 0x1cd4399871311d2))) (q (q (w 0x1b962068808892b 0xe9a334d00f0cd1 0x25cc45943a78a56 0xe5c28b88fb115e) (w 0xf7c31886ab0dfa 0x1d445c68463008e 0x181c0a587a10d9a 0x24a42ac892b0cca)) (q (w 0xdac1b689fd081a 0x1ac084842e8deb 0x1c5e1908bf480d7 0x27ba391c3cd0861) (w 0x2ebc3c9472982de 0xda4317472f849e 0xcc0c343698c5a 0x156c598859e830f)))) (q (q (q (w 0x1d0e27690188b3f 0x1f2c3f08f031f15 0x1db630c86148ec3 0x98a031c063001d) (w 0x1a6034876f853e 0x16f22d5c6c30b55 0x2bac2fe477b8492 0x10143c1478b8bf6)) (q (w 0x17fc1ca85fc880b 0xc1416f8dba872b 0x3aac5bd47938606 0x22ea3d6c80f101a) (w 0x135a3dbcba3189e 0x302a3f2c6d10296 0x129c58c482795b6 0x72435786ff005e))) (q (q (w 0x29e411343e187c2 0x2ec430f80270792 0x89e30f85fb0bfa 0x209237fc2ab04c5) (w 0x21f477a42b98572 0x394c0ad84c90e7a 0x16bc22c48378146 0x17c53c8953106e)) (q (w 0x2a0448885150542 0x177c2f082270a86 0x25400742278c3e 0xdc2c288a8812b) (w 0x187c1138d8c8a87 0x16162098808844f 0x20122efc61f1b2d 0x206a41bc809081a))))) (q (q (q (q (w 0x206241fc835081a 0x2b745f548518922 0x177c277837b0c3e 0x21ce11384e9151a) (w 0x17143f085ab0ec1 0x16bc27788190572 0x2a342ef883f06f6 0xae6439822709d2)) (q (w 0xae42068a8d1011 0x95c12a8a9e8573 0x199439b840502ee 0x1e9c403871f13fa) (w 0x1fcc3c18a0b0f46 0x82c256880b0f92 0x13a427782b90c3e 0x89c5468809102a))) (q (q (w 0x1fcc46789cc82ef 0x12cc02f87310b57 0x5dc3d8820b0276 0x5de5468809102a) (w 0x116424689150cf9 0x2a3440482b90c3e 0x13bc20e84ad100e 0x16be11381770b5e)) (q (w 0x12b611384ef0959 0x160c2a18fb90875 0x9243c583c90b7e 0x89c2778f950bf2) (w 0x379c6c682ad151a 0xc0439742498c3e 0x92476187de8877 0x202c2d784ad0fe6)))) (q (q (q (w 0x89c27484ef0f92 0x20140bb841d0572 0x36220bbc61f1b2e 0x162461d42278722) (w 0xae654d87c28493 0x387a05ec2af0179 0x3c2411144ad88ee 0x55c25f81bb0f6e)) (q (w 0x3224745839f001e 0x5dc00085f504be 0x229c2ed85d718ce 0x11dc0388bcb08da) (w 0x12b45908455002e 0x81c2ed810480e3 0x180423683c50a92 0x2c84453847700e2))) (q (q (w 0x38d4038c177095a 0x945428e8a820b 0x1fac7018ffa840f 0x215c3fe882d0f7a) (w 0xf161528bec8447 0x22ec256cd3b1261 0x9dc64a800111f2 0x325408244e98002)) (q (w 0x20347ab87c88a87 0x88a2a4c81509a2 0x5dc111c5490896 0x16be000807104ee) (w 0x176c3938d2b08dd 0x1c6c27480090b5e 0x16be2a18071020a 0x1af43f98a890fbd))))))) (q (q (q (q (q (q (w 0x2dec40645bf8f42 0x16fe26888150b7e 0x4ec5448b4d068d 0x215c3fe87bd0fd6) (w 0x6f416e82370b7e 0x2fc02684e30dfe 0x5c22c846f089a 0x9dc08284e909a2)) (q (w 0xaac27685430002 0x1c402485af18da 0x2dec739410582ee 0x37e47018acc837b) (w 0x2b2c0de42378fd6 0x3f8c0dec4d1046e 0x1c40008277102a 0x1c413b87f302ee))) (q (q (w 0x57440242378002 0x203a0aec071046e 0x5dc02487430a92 0x1c413b810502ba) (w 0x12b4141415d8002 0x45cb808b0502 0x1240008277054e 0x22e0ae810500e2)) (q (w 0x1fcc403840b0379 0xbe422b41058002 0x22c44380710092 0x4ec3de415d855a) (w 0x2c7058766837b 0x12fc6d9872b1a56 0x413b82a11d76 0x8de038815d0092)))) (q (q (q (w 0x13463285db1d89 0x9dc47687670446 0x22c443800102ba 0x1245cb84bd046e) (w 0x139a111c17700e2 0xe140ca8d9907e2 0x12425f8223006a 0x4120cac23700e2)) (q (w 0x41d188151fc6 0x413b8195020b 0x24da111c07102ee 0x1c40ca822308b2) (w 0x35446d9419582ba 0x19a2111c2a1097e 0x8de17c85dd0bae 0x112c2248b99191d))) (q (q (w 0x6541118105046e 0x5dc024800104ee 0x1c4045888702ba 0x22c44382f91c5a) (w 0x13b431189d680e3 0x2fb2082c5a90117 0x1f8a0aec455055e 0x408241958932)) (q (w 0x113c2ca410580e2 0x26fc1bb8b9e8447 0x40388ff8846f 0x113c20a4105820a) (w 0xd1e22a901684ef 0x2d3a1d1c10509e5 0x8445984930836 0x1bb435386591106))))) (q (q (q (q (w 0x6446d943f18dce 0xa8428d8ba30e56 0x17fc2408b0e882b 0x196c54085fa88af) (w 0x179224cc45705ea 0x1b472644ad88aa 0x6429280b889c7 0x13a600088388173)) (q (w 0x31ba292c4131881 0xdfa2a1c28302ae 0x13a46fc45498dde 0x1a42274c435091a) (w 0x2a0423b806703f2 0x102c2544067820e 0x1cac672800e820f 0x1fd45fd87b28b5f))) (q (q (w 0x27b43ef45bf9046 0x1fda2efc8070f62 0x1f8c41888291756 0x1ef474a8bfa8bf3) (w 0x2fea30fc8550ffa 0x1f43d8465b8602 0x19a63ef844100fb 0x217233ec13b0f81)) (q (w 0x1e0c71946919d9a 0x104c2e346a78c0e 0x20f424688308b8f 0x1fd409f81648ddb) (w 0x2404f413f9036 0x276004809c813f 0x382073c00901cd 0x2c07040098012)))) (q (q (q (w 0xe601c800e8017 0x3a026c04d001d 0x174007406180c2 0x35e06b800e80bb) (w 0x3a067c0cf001d 0x16a4051400f81a2 0x34606b8ee88147 0x10f2070c3a31f75)) (q (w 0xcdc698416584d6 0x10f63018d668747 0xe9a2f8c5e70be1 0x1864309401f803e) (w 0x12f425f8e86874f 0x19641d58a528e37 0x90431580f3082e 0x23642808bf8882f))) (q (q (w 0x18ae24e8da48a03 0x15862b0830f0c11 0x17a2395cbdd1d9d 0x1dfc47488df077a) (w 0x1644fd47618b9e 0x32c01583968ecf 0x103423284630006 0xae43180488007)) (q (w 0x1e8c38986f50841 0x1b1e248840d0d8e 0x9ee22b827b0185 0x27a37ac4c3200d) (w 0x4b46a0478b825a 0x1ede150827f1176 0x32fa40cc4bb00e1 0x15b45f944a7894e)))))) (q (q (q (q (q (w 0x30b45b3456d9266 0x266a2adc55b0b36 0xeee25884b30776 0x20f675181290015) (w 0x4a641e81290011 0xa46127829110c9 0x1b422a81031781 0x20f628f880c8207)) (q (w 0x12ac656483f9026 0x215e12886d08957 0x2c2439c0a30091 0x14f453940b18542) (w 0x221e2be88928a7b 0x391a446c2430691 0xaec6e948919e92 0x119408880430c9a))) (q (q (w 0x110452584b30da2 0x17b40f986cd0826 0x1e1c47489430e6e 0x225215dc77f0efa) (w 0x123415d4895881a 0x2ed244dc5cb0577 0x874269489f853e 0xbac47748a789ae)) (q (w 0x128c03d84409157 0x6408144a38826 0x115415385e509de 0x2eea45fc7df116f) (w 0x5e421d48c18826 0x232e74787de9193 0x38a2466c51915fd 0x15741cc48d782b6)))) (q (q (q (w 0x237607c81288733 0x237e42a8be7109d 0xfe624783f90961 0x29e24680a71815) (w 0x129c32c8be5171d 0x23b60318e4691d7 0x211a272c4c309c9 0x35a41b945978b2e)) (q (w 0xbbc16c48f78866 0x23ee6ba8f4903aa 0x2052487ccff1d75 0x154442749178002) (w 0x203248ec84710aa 0x203c497c80b0aa2 0x40e15681029263 0x32340ad8ffd17f1))) (q (q (w 0x1d0438988051012 0xab408185e90f2a 0xc2c3ef49338032 0x58416e878d136a) (w 0x3644385813502b6 0x1da43218c8d14a6 0x1e543cb879b0e82 0x24cc3d882951272)) (q (w 0x1f2470888130482 0x24c427681358aae 0x245a0b0c80d101e 0x20520b0c1611b0a) (w 0x584185c54f14ae 0x361418541619b0a 0x1e366c288148617 0x113c5358e410861))))) (q (q (q (q (w 0x203c09a880c922f 0xaac3c680010616 0x1c4c3ca8efa826b 0x14c7f982648617) (w 0xc2c37288130846 0x1864708880d100a 0x23942f0878d0002 0x384477e8161026a)) (q (w 0x4d42f0878d0c32 0x7fc604413582c2 0x634152896b04fe 0xa9c25641ff9722) (w 0x5c0ff890e8bc3 0x1b960b089310bc2 0x1194589803d01bd 0x1c4c35d873713aa))) (q (q (w 0x1e543c787990e82 0x2024409848d146e 0x203440288070f92 0x116405989d881bf) (w 0x2ce1e2818d03fe 0x1e3400080df101d 0x1b940598d8509be 0x295c0b08931026a)) (q (w 0x201a06fc78d0a9e 0x4d43c680010b0a 0x1c7c564843e82c3 0x1a4c3ca825304a2) (w 0x146424685e91182 0x133c40687df1012 0x24c43c680df0002 0x295c4098161101e)))) (q (q (q (w 0x4d4403854f0f1a 0x4d672e82d281bf 0x10ba0b0c1fb0a25 0x64081406180c2) (w 0x1b96248883883f7 0x12440ee83371069 0x3ac414041dd8dca 0xd3c5f146e59d82)) (q (w 0x18dc32886890c62 0x140c2ab81c88f1b 0x1abc318834f18e6 0xdca498c6550ca2) (w 0x302499c4310982 0x9544fa40c187f6 0xf7c1f28462926f 0x124c5e743df86fa))) (q (q (w 0x24fe7c48e469277 0x1de09b80770b4d 0xfee1fd848f0961 0x99c14380530e21) (w 0x992388cbb104c2 0x68a4a0c16b03b6 0x1b424a2ccf5180a 0x28c045435186a2)) (q (w 0x10c4035839a8117 0x1b45da8c7b10c6 0xb746ff406b855e 0x1e3c26485eb02b6) (w 0x14c432a42af8e7a 0xe6e2f685e905d6 0xdf2431cbff0965 0x2dbc0b984d707ce)))))))) (q (q (q (q (q (q (q (w 0x21747128c2682e7 0x25ae41e8a2092d3 0x25b62e5840d12f9 0x10fe21f8a190e39) (w 0x4d436f496f900e 0x35a4b9c0310066 0xca416a8a910982 0x247c38d826292ef)) (q (w 0x147c1cb497d853a 0x3bba28fc34f0dc6 0xa8c434498184a2 0xb24077811690d3) (w 0x1c1c43140ef8586 0x5d40bf87d08587 0x2b3c02286d082eb 0xc5c571831f07d2))) (q (q (w 0x11612788710ee2 0xc7e25e84bf012d 0x1ffa4c1ce831091 0xcb404f49859d22) (w 0x9fa04fc8bb1746 0x132a3c5c2830f16 0xcdc3ea49918e82 0x10dc15c49a78fa2)) (q (w 0x6646db443786be 0xa3e14788069353 0x26c612f825b037d 0x134a221cf930885) (w 0x20ea4ddc9f71766 0x20bc6f8848d0002 0xa7c7928c6e9077 0x3eda4e1c16902d6)))) (q (q (q (w 0xcc00e455d8aba 0x7541778972803b 0x36c7918001003a 0x2d40578430803b) (w 0x741b18472815f 0x15141e9401d81b6 0x13840cb40b5880e 0xa0430b8285053a)) (q (w 0x20d42e387e681b7 0x171c3f542ef8f72 0x101e3de882d1072 0x20b22e3c4471c8d) (w 0x401c21744e989d2 0x20e61548ddc906b 0x8124e3c1671ca1 0x160c3bd4205804e))) (q (q (w 0x17dc41c4583806a 0x18423bdc06d1502 0x1db430c81771a0a 0x273e56987629393) (w 0x35222a6c54d0661 0x2cbc1cb416182c2 0x275e0bb880e93a3 0x1a5e80386971a81)) (q (w 0x37424ecc90518dd 0x201a2a6c54d0b12 0x16263ef87b10d7e 0x1afe0e281c3044d) (w 0x4da062c0c5018e 0x110a063cb4f16ae 0x110e2e288b91286 0x5360a5814d0441))))) (q (q (q (q (w 0x341c308854d0c29 0x1222110c0d31296 0x15362278c670e5a 0x29ac45a835d1d11) (w 0x2c7c3472d98ce 0x25cc69580f90012 0x98c1308ce905b2 0x17f454283949173)) (q (w 0xba46638a2e872b 0x16841f88b9c93cf 0x15443bc84ff1622 0x27b66c3883087e3) (w 0xa0a35cc6550d71 0x27c615189ef9e4a 0x11dc17b80e51d2d 0x1faa072c47f1502))) (q (q (w 0x25345d949f3851a 0x109c2ee8430940b 0x13b454b8e4319fe 0x285624688068bbb) (w 0x8e611c80011012 0x205450bc0011011 0x1f3450cc497091a 0x28a65a287a0944b)) (q (w 0x191400b84550165 0x18741528d95078a 0xca400540b389da 0x98c16980f9009a) (w 0x237447c40f99e22 0x1fcc1e2c325124e 0x191616e82e3035e 0x4a20d7c3c5035d)))) (q (q (q (w 0x1aa443543c581f6 0x28b63b28a5091bb 0x12220fdc15d03f5 0x76416b85130786) (w 0x1532517c001064e 0x130c0ed454d98fe 0x113c1e68431146b 0x3844000872d0a9a)) (q (w 0x15360a78196879b 0x27dc2cf81a507e1 0x1d54108834d0d62 0x1a2c5c187490eca) (w 0xd3636886611202 0x27dc2cf862d16b5 0x134e3a4876509a6 0x21da330c3a90a25))) (q (q (w 0x1edc80443dd87ba 0x394453b89b48e5b 0x21de33e84b28f6f 0x2406253821f10d5) (w 0x1c4c21180ed08c9 0x27de3d086cd0f46 0xe4c1c781c31101 0x27d427e84ff04aa)) (q (w 0xb841b348818e9e 0x24ec1fd807505be 0x5fc0be8271068a 0x1b0436c87330c82) (w 0x1034465868b0876 0xa2c180824f04d6 0x82c08f43678276 0x202c0fa8619102a)))))) (q (q (q (q (q (w 0x2fec409813b06ce 0x204a08fc28b0602 0xa2c1808bfb13ae 0x4ec280411f823e) (w 0x1e843d387370966 0x10ee15688b886cf 0x10ea1eec3dd0969 0xe8c3d888070b86)) (q (w 0x1cdc370880b13d6 0x117c2f682dd0f4e 0x20543d088e90922 0x1fcc05185e7083a) (w 0x124449c880f1a4e 0x107440a87a111d2 0x2a5c0518d128747 0x202221dc41d0092))) (q (q (w 0x1e84474843b0746 0xe8c0af88148747 0xa2404587c882bf 0x343c3d884531652) (w 0x179c3ef8807049e 0x2a5c26887f30092 0x1e6c47489250c86 0x202454b843b09a2)) (q (w 0x205420e83a302be 0x37c5118a128117 0xf407680ca82bf 0x37c4a7881481db) (w 0x202454b84bb0fe6 0xe8e20e88150922 0xe8c40a84bb02bd 0x57e40a85e70dc2)))) (q (q (q (w 0x57e0af841d10e5 0x27ac589803d00b5 0x1aec39b842308ca 0x1e543c787990e26) (w 0x17b433583a3881a 0x12cc58d83390cba 0x87c25388950e66 0xa8424883670c16)) (q (w 0x22c40a815f1012 0x57e30e80d28117 0x14c3ca82a11805 0x179c18584231426) (w 0x20f40008809081a 0x325a19cc08b200a 0x284c3ca874111ae 0x26c0c48037022a))) (q (q (w 0x2bf420e828104fe 0x45619c85db0116 0x108c02986ad1c8d 0x1e5413e87131b96) (w 0xcac1968d131b6e 0x10742f38115064a 0x2ae40008809081a 0x187457e80170bae)) (q (w 0x45604583390bb6 0x56c3228ff50be1 0x18742ed811519e6 0x22c000841d0672) (w 0xce64b2811595fa 0x24146e883810891 0x271c0d488bb1746 0x1c4c21180531ca2))))) (q (q (q (q (w 0x103432285ed0f2a 0x179404580011012 0x6a608a8339054a 0x6a419cc61d1229) (w 0x22a08ac08b022a 0xc0c0a641a98672 0x220c07683970aae 0x199c34186f90cb2)) (q (w 0x43c1a783a31896 0x10841fd804b01d6 0x1c4c3cb8a1b0846 0x118c3cc87370f2a) (w 0x1e3c35d8465008e 0x962087c40d0bda 0x43c4fa414d95b2 0x8e420685ed0f1e))) (q (q (w 0x22c0008809022a 0x1912087c1a9101e 0x43c04581a98002 0x2d3c6f18f06821f) (w 0xe1c35d89371676 0xde42f687950f1e 0x1fcc473871d16ba 0x103420e880f02be)) (q (w 0x8e404580011012 0x454403880b014a 0x19cc28f821084b3 0xed4088808314be) (w 0x2c5c0c18b3b08c6 0x1c7c1c386bb0842 0x1e543cb878f0e26 0x107412c85ed1436)))) (q (q (q (w 0x22c0008809081a 0x202c052823904d6 0x22c0d48115100e 0x107422c810e8353) (w 0x1ec2087c1150352 0x11ac259879514b2 0x4563cc87370472 0x13740d784bb1d5d)) (q (w 0x408a85ed05ba 0x24208ac10f0116 0x1054048cdd1070a 0xb601680368353) (w 0x185a0d7c58d0b1e 0x4540d7c1af0122 0x22a08ac08b021e 0x20f452842598c2e))) (q (q (w 0x1da425d80df0607 0x2cc4078d130f2e 0x43c08a8afd0c3a 0x3744491808b180e) (w 0x2ce087808b04b2 0x2cc2c68dd10dc9 0x43c08a82a70116 0x37c27c86c48167)) (q (w 0x1194589803d076a 0x1cdc211842114a2 0xd4c38987690d76 0x1e543cb878f0f32) (w 0x202420685e90d26 0xc0a087c08b0002 0x344c3cb87691492 0x137440789db14e2))))))) (q (q (q (q (q (q (w 0xc0a08ac08b017a 0x96606f8a130a8e 0x203c153c4bb09da 0xce604581150c3a) (w 0x96640784bb04b1 0xd9e04581150c3a 0x346c21f82511591 0x20f43ef88070d26)) (q (w 0x133c20684bd0072 0x406425f84bb0472 0x4404833906ce 0x45430e880f0166) (w 0x137412c41158116 0x4e462542598116 0xf4c1fb84b90b46 0xbc427e83b1071a))) (q (q (w 0x1bfc1ea880d1276 0x34643b487550e6e 0x1e640298a691236 0x108c30b844d0f2e) (w 0x15141858a13101e 0x13741ba818b01be 0x179c24184bd09ce 0x2cc0008809081a)) (q (w 0x107404584bb107a 0x11320c5c25909da 0x163c2c68037063e 0x1ab20c5c08b0316) (w 0x111c37f8e4705e2 0xaac636865700a6 0x137418580b50846 0xe141c18375075e)))) (q (q (q (w 0x12ec41e80170316 0x1074241825909da 0x4404840d0bce 0x177a05ac1150116) (w 0x22c0008809081a 0x45405a82390166 0x124c1cb8692816b 0x134c381886b0aa2)) (q (w 0xdb4003862d0b3e 0x1da4108825306d6 0x2eec4bd814713fa 0x274c3ca879711d2) (w 0x45620689390a4e 0x1f7a0c5c65b0f55 0x20f47f042598166 0x2cc0008809081a))) (q (q (w 0xc2e0458fe70fe6 0xc7e20681790e5d 0x62c18f8bfb0f71 0x1ce430982ff04b2) (w 0x282c3f9830b0aee 0x2cc00088091fce 0x22c45e861d016a 0xc2e05a880a84b3)) (q (w 0x1e6218fc94b0115 0x3f9c04541d183a2 0x2cec5a78c288673 0x1ac43e48f3113aa) (w 0x1a2c39e870f0d1a 0x201c1278a6513ea 0x1fca1b3c83d081a 0xc7c3ef83670672))))) (q (q (q (q (w 0x22f400088090616 0x96405982390116 0x1e5c108865c84b3 0x24e42938d1d1302) (w 0x201c4b787df06f2 0x202c40783fb1276 0x202420682ab092a 0x2cc05a82390002)) (q (w 0x43a185c2590116 0x2024206896f0a4e 0x22c15982390002 0x203c40382590616) (w 0x3c9c403410f84b2 0x43e11c810f0fe6 0x20243ef81151015 0x2d4059808b0002))) (q (q (w 0x203a045c10f086a 0x284a045c08b04b2 0x9c2059c0df1456 0x3e1c762403b8076) (w 0xe5a05ac4bf097a 0x1d2411b410f958a 0x8de09c8a1a822b 0x259a12cc8bf0091)) (q (w 0x18aa138cc931332 0x1e1c39b877d119e 0xc7e1c784628617 0x9ba19cc42d102d) (w 0x1f6a184c17f0612 0x3b21b3c7cf0002 0xe4c1f843758d0a 0xd1a1c0c7790a0e)))) (q (q (q (w 0xadc579434789de 0x258c50942b79b22 0x1b4412b88808707 0x12a43b0864e870b) (w 0x27d21c3c5cf0efa 0xb4a1d7c36b1302 0x94413743b5878a 0x15b439543f799ba)) (q (w 0x2dfc32c82e4882b 0x10ee47a883485cb 0x21ba21fc5310c5d 0x1d65718be100ea) (w 0x4d41e2c3c505b5 0x114e179897c888f 0x23ca24ac4bd13dd 0x3ec00444b58c36))) (q (q (w 0x39624080e489a7 0x14441f78f5905b1 0x391a273c4c30982 0x141e8038267163e) (w 0x218a28fc06d1c41 0x2ef44ac45458276 0x249c09482808a8f 0x163614f832500d2)) (q (w 0x64439388f11f0d 0x18bc0f182c68b1f 0xc1c62d83410d0a 0x2ec4034841e83c7) (w 0x32042088ace858f 0x87413a434193f6 0x167e338865916ca 0x35c201dc03f0075)))))) (q (q (q (q (q (w 0x199c01d805b01ea 0x33142f4459f8b3e 0xa122d1c4b31e76 0x12f406889051b7e) (w 0xeda068c4bb097e 0x6060c08149000a 0x2e922e1c3bd0eb1 0x155c7db45d799d2)) (q (w 0xe3c2ba84fc8bb7 0x1d6c32883f90a42 0x1e1c39b877f0ea2 0x34e30c80d287f3) (w 0x24022bac05f1025 0x22c40245f1894a 0x17c315c8130c27 0x195e26089d88c8b))) (q (q (w 0x1304284800f05b1 0x19c6763881a8cd7 0x2c431181f5121d 0x11aa058c5e70c8a) (w 0x1e6438f8737182e 0x302c23546738f2a 0x1e9c346c71f0e6e 0x233440746ad8f46)) (q (w 0x3b7c3d287690f92 0x203440a88090922 0x1b961668e468d8b 0x10041fa472f91f2) (w 0x25469e8d7b073a 0x1bfc1c582f10e5e 0x130c37a8ff5122e 0x25632284c10162)))) (q (q (q (w 0x233c39b8a931da1 0x20544bf878f0f32 0x20f431d8733088a 0x9ac04a88bf0922) (w 0x205405888090c8a 0x19142f38e45012b 0x305c50e8d468717 0x1cd4398871f119e)) (q (w 0x4ec1c587730966 0x7743118adf090e 0x202440a8645012a 0x241204ac0b10bce) (w 0x182058c4c10986 0x2542ba406188aa 0x25419281e6812b 0x5541e28aa083bb))) (q (q (w 0x2541928ba302ab 0x3ec51e800883cf 0xa140c78aa11a16 0x57c19281dd03ce) (w 0xc9447c4009812a 0x2a0c30b415f812a 0x37320eec2db175a 0x7747518c2306ba)) (q (w 0x24141ae8c6683bb 0x1914004815f03ba 0x3fd2004c095064a 0x23e2004c0090976) (w 0x2541928ba302aa 0x65c25d81de82ab 0x3f409482850452 0x57e1928ba5124e))))) (q (q (q (q (w 0x8a40cb84bb1d91 0x2e8c47c812905b6 0xc94102815f0212 0x34c0aa8009012a) (w 0x34c04a4009812a 0x1e54346879881a7 0x8e449382dd0bda 0x13040588ea31e4a)) (q (w 0xa941408073111e 0x204c04a83250012 0x320a069c80901a6 0x3b24094802301f6) (w 0x31dc447828101a6 0x2541928009054a 0x2e7c12c8c228013 0x3b247a48361020a))) (q (q (w 0x9ac31e8ce50502 0x31dc15280090c8a 0x13bc27680e0812b 0x308c4368f2281a7) (w 0x21ec74e415584fa 0x204c23782cd107a 0x284447f873d00e2 0x20542f0801702aa)) (q (w 0x2406988e50002 0x25417f8645054a 0x2541268d74812b 0x262204ac0090c8a) (w 0x23fc4c7873d05ba 0x411c883d102a 0x34e00480711026 0x35042f088b701c1)))) (q (q (q (w 0xbfc13f8157098a 0x191400e854301a6 0x3b22069c0950012 0x2d0c50941559d82) (w 0x12f47a4815505fe 0x440a80d3097e 0x2403888130472 0x5565cf864481a7)) (q (w 0x136c4ec85b501c1 0x319c6ba815506c2 0x34c47288e31c86 0xa8404a80090c8a) (w 0x139426188fa812b 0x191400480950982 0xf0c1e084328013 0x25628882d905e2))) (q (q (w 0xbc2069c24917e1 0x38616c85131ad2 0x3840ea82cb1861 0x391c096809501a6) (w 0x130400484c30dea 0x3862278592812b 0x28422a872300c1 0x186424c415581c2)) (q (w 0xd6c1e1843282bf 0x35b401441dd8752 0xb340ee85131ad2 0x134007812b01a6) (w 0xb4426084c31e92 0x10ca0f3c009012a 0x35a4289425994de 0x3d240f38489073a))))))))) (q (q (q (q (q (q (q (q (w 0x4ac0698259001e 0x130c260804d0012 0x19820f3c09505a2 0x57c43a847f030e) (w 0x3c069825903ce 0x13042618f49009a 0x2404a82d10256 0x36842448258812b)) (q (w 0x96416b80950052 0xf0c28940d3812a 0x964069815f87a2 0x130402682da81a7) (w 0x25426180d303cf 0x966260893481a7 0x34e04a84c301a6 0x30c213fc1d51e8d))) (q (q (w 0x13040ea804d059e 0x391a152c0d30986 0x2401986f502aa 0xb5408480290982) (w 0x130c06981d5054a 0x33642204155812a 0x19cc2f642cb8826 0x22411c8617102a)) (q (w 0x28d472380e100e6 0xa44098155006e 0x7640ea81091502 0x1304069827f1012) (w 0xa9416a82dd0986 0x1ab44a34089812a 0x185c40a80090fbe 0x1304044806100e6)))) (q (q (q (w 0x130c069827f1012 0x34e2278239012a 0xa9406986f51c8d 0x22441a84c30982) (w 0x1222044c4c30982 0x75401384c304b2 0x34e04a8ab305ea 0x75406981e714d5)) (q (w 0x132069c4c3012a 0xa40708a0d0982 0x130c044809501a6 0x13040078a0c809b) (w 0x22404a84c3009a 0x22404a8a0c809b 0x18402f843681a7 0x12ec02680090fbe))) (q (q (w 0x35c12488151af6 0x22426180d30982 0x38617b848880c3 0x38423f8a271025) (w 0x18416e88150f3e 0x35c286824905a6 0x34c260800f1e92 0x2242a780950986)) (q (w 0x21aa026c645009a 0x1ccc28e406186d2 0x20f411c80898c76 0x17c6368813089e) (w 0x256322804d02ba 0x28b2069ccff122d 0x20aa070c4070c76 0x101c070851902a2))))) (q (q (q (q (w 0x13406f80090472 0x204c00084dd01a6 0x2432280b900be 0x8243d040e1812a) (w 0x20540268491194a 0x384409800900a2 0x284448410980be 0x12fc5808cff097a)) (q (w 0x424404801d0bba 0x2e407080510c46 0x204c00480950c8a 0x1a6440a401d80be) (w 0x28613b8644812b 0x37c409883d0129 0x363c07c4095809a 0x314a070c2ab009a))) (q (q (w 0xd1417f82db147a 0xa2c09d80e105ba 0x203427f87b10382 0x243ef824d122e) (w 0x204c04a80df107a 0x28402681051012 0x1d543228099003a 0x17a43cd86430f2e)) (q (w 0x264409804d107a 0x264227806b0c8a 0x299c4f240958c8a 0x1f7c41e8a51101a) (w 0x1d943a480df0012 0x7404a883d0c76 0x2542050c575009a 0x3f9c40a87df061a)))) (q (q (q (w 0x204c026883d0012 0x9d2070c0a102ee 0x18ec14486c1160e 0x1f7c2b181791db6) (w 0x5dc409883d0012 0x740708ee10c8a 0x1340508fe7102a 0x44c03040f9812a)) (q (w 0x131c0ce834901e6 0x1cc13a89790992 0x5c411e8253116a 0x1b0436c87a11652) (w 0x1914227883d0c76 0x15ac76981771026 0x3e414488410ad2 0x38477080090fbe))) (q (q (w 0x2847f38815003a 0x20a2030c095009a 0x354c3e6409585de 0x1cd44fe88bd1152) (w 0x8e400487df08d6 0x7440540a180c2 0x1aec29783f081c3 0x25ec12887550422)) (q (w 0x1e3c3b283910726 0x18ec349834d0f2e 0xcdc1b384131272 0x1f343e9805f1026) (w 0x1843ef8747144a 0x38420e804d0012 0x3e602680df101e 0x3e4084c05f1c21)))))) (q (q (q (q (q (w 0x13408440f9809a 0x54646e81c88213 0x250c334845500d5 0x17c4098239055e) (w 0x202400480610826 0x13407c81050212 0x3374297838082ab 0x1d043aa82110d76)) (q (w 0x1e3c059897b0eca 0x27b431d87950f2e 0x202406f841d1026 0x3e4082880f0212) (w 0x554026882b01c2 0x19a202fc05f00c2 0x104c31d80b90e3a 0x20f400480011012))) (q (q (w 0x5dc4098239009a 0x27e440a40b380c2 0x20f400487df0166 0x5dc4098239009a) (w 0x1f7a059c06100be 0xd1c0308009051e 0x2a9c33440f980be 0x440484130bd2)) (q (w 0x20f400480f9102a 0x5dc4098239009a 0x17c059834700c2 0xc3447f82ae8167) (w 0x243ef80a1102a 0x13441e80e1003a 0x17c1a381771026 0x11aa00ec0b300c2)))) (q (q (q (w 0x7431d80b90e66 0x204c41e82390166 0x134004805f02ee 0x1b02004c64500c2) (w 0x243f98a6d0412 0x1db471789c8803b 0x9ac004801d1026 0x13651a8916803b)) (q (w 0x17e416e861908ad 0x252c026882d0e02 0x9ac00487f3003a 0x2e40c5401d8336) (w 0x204c47184ef050e 0x9ac0bb861d14fa 0x17e22780090fe6 0x1de427f80c50589))) (q (q (w 0x1e5c3c787550d96 0x146418082e3179a 0x203440780991026 0x201c02f80df0f92) (w 0x1fcc0008809049e 0x201a00ec01d0012 0x6ca00ec01d009a 0x23a40bb88130012)) (q (w 0x93c22783171652 0x17e40a80090fe6 0x9ac02f80b90e71 0x2b8c58a8b7080bf) (w 0x1fcc3ef824f189a 0x7402f40618012 0x28621a82a10fbe 0x238c30e805f0fbd))))) (q (q (q (q (w 0x3fd4104405f8142 0x3fd475640b39026 0x17c05986d9022a 0x284471861d102a) (w 0x5dc00c83eb0012 0x245a487f280bf 0x24543ef40a1852a 0x28440a861d0cb6)) (q (w 0x17c3e887b9052a 0x243f9844f07d6 0x20140bb88130032 0x17e0bb88130116) (w 0x204c2a68231074d 0xb8c5d18815136a 0x1c2c17f830705ba 0x90400487f31b22))) (q (q (w 0xa8430c8cde8143 0x3fc05087b08167 0x17c40787c90032 0x13b400b81fe8173) (w 0x38604c8222818b 0x27e45d809f0e59 0x3e6393869718dd 0x5dc028c0511025)) (q (w 0x1f7c39c8ce28213 0x1c9436480090fe6 0x45648788091816 0x31430c82730cf5) (w 0x37c4068c43102a 0x1e8c08a81f50b52 0x302c38e871f11d2 0x3160048809086a)))) (q (q (q (w 0x1f6062807d0fbd 0x1cc03e891f121d 0x1f625d81fb018a 0x37c40988ad1cb1) (w 0x243f980711c22 0x10d425d8001102a 0x204a03ec10900fa 0x1e8447488191272)) (q (w 0x243f98a190f06 0x4051880f102a 0x12f47c340a380fa 0x6409380b7018b) (w 0x247c0c881930662 0x172403988bb11f2 0x24051880901be 0x5dc25d8815055a))) (q (q (w 0x2b343ef41098c32 0x186440a8109022b 0xdec50c80090fe6 0x42603e84350146) (w 0x20343e489cf13c5 0x243f980df0cc6 0xdec40484bb1432 0x5dc407807d0146)) (q (w 0x2f621a8109017a 0x2e343d882b70f91 0x1ccc39d86cd0c86 0x116463688050a3a) (w 0x1fcc05188091432 0x10d403e80bd0012 0x1f43158177101e 0x1fcc74985be80fb))))))) (q (q (q (q (q (q (w 0x28e409808b0012 0x1fcc30f8ebd0315 0x204c39c87df0012 0x42636b80bd80a2) (w 0x3bdc47281a90c45 0x49e36b80510542 0x1ecc7498d0d17f5 0x49c08482ab11ca)) (q (w 0x22c00487f30dae 0x13b405e41099026 0x149c04740bd8212 0x2405e8103101e) (w 0x6402888130116 0x207a047c10909da 0x22c31188e3054e 0x42404782a11026))) (q (q (w 0x243c0d4405180a2 0x6404780ff00a2 0x1f4403810909da 0x1f603e880680a3) (w 0x23e27f86bf09f9 0x294205ec0d300f9 0x46440240d38cc6 0x21c424881fc81ff)) (q (w 0x146c30c87df102a 0x1f400487f303ea 0x14425d80711012 0x18343ce80d28213) (w 0x186440a83070922 0x1c440480090fe6 0x1f430180fe81a7 0x1f243318a4281ff)))) (q (q (q (w 0xe5439c82dd0f62 0x34c07f88150352 0x12ec03888090212 0x2f403e805102ee) (w 0x12442068acc817b 0x294425d866281a7 0x205443887a50ed2 0x1d0c57e86190fbe)) (q (w 0x243f980bd1416 0x5dc407807d00a2 0x2461f407d80a2 0x37a05ec8090922) (w 0x1440bb807d0976 0x1f602f84f280a3 0x351a07fc0510dae 0x3fc40a81771df2))) (q (q (w 0x42600484d100a2 0x204c11c8a290ee9 0x243f988150212 0x3fe0288ff501fe) (w 0x201c40286c71015 0x204a084c815101e 0x2ec08481771a4e 0x124400487f315fa)) (q (w 0x2054028802b1012 0x22c22a88048177 0x46615688130b2a 0x3bc2084c1091011) (w 0x2b32093cbc30ef6 0x1f7c08c8127106e 0xac40484910176 0x1fcc40a805101fe))))) (q (q (q (q (w 0x18644ed402b8012 0x1fc4dd40ff8056 0x1d2408682cb04da 0x1f7c4658249049e) (w 0x440482210c22 0x3fc30c80090fe6 0x5dc407880b100e 0x282c000837b00a2)) (q (w 0x8e4015862b0c32 0xac31586191416 0x9a470b893280ff 0x186400c81b101ff) (w 0x12b422a806d167a 0xab4015807f0206 0x28d407f402b8012 0x744689407f8012))) (q (q (w 0x1fc227823901ff 0x204c30e80090056 0x8e400480fe80ff 0x46630e802b1026) (w 0x76c2188e41085d 0x5562f284f302ce 0x1fc0aa844f0231 0x162203fc61d00a2)) (q (w 0x1fcc03f82a1009a 0x1fe409802b0012 0x8e4030ca0100c1 0xaac150805f09a2) (w 0x20540048051050e 0x134439c80608233 0x3fd4030c8150012 0x55611c80510056)))) (q (q (q (w 0x8e451480091eb9 0x1fcc409807f102a 0x38402f415d8012 0x1fc311811902ba) (w 0x1f203fc02b00a2 0x1444718b010556 0x29e4370407d80fe 0x1fc028881502aa)) (q (w 0x22f407f407f80fa 0x3fe40982390012 0x177c28e8b690141 0x104c40787b10f92) (w 0x201c050c23900a2 0x252c07f80011012 0x1f603e802b00fe 0x26bc73686f51795))) (q (q (w 0x3fe0fe86a680ff 0x2440a84c100fe 0xac0bb827b0c32 0x136026805100fa) (w 0x12ca030c23900c1 0x1cdc3d9813b0472 0x243f986a50f32 0x2407f407d8116)) (q (w 0x12440488150922 0x401430c862a80ff 0x144026802b00fe 0x3fc0bb862a81ff) (w 0x22c68640ff809a 0x2012051c8130146 0x36443e44155809a 0x57446487d482bb)))))) (q (q (q (q (q (w 0x47c40586650db6 0xc042068177049e 0x28c3ef80090fe6 0x202407f87b102aa) (w 0x144015804d0092 0x1f7c01587b10516 0x2f440a402b81fe 0x5dc03880510166)) (q (w 0x5e444c404d8056 0x5dc06f83010f92 0x202c00487f3049e 0x14402687df0e72) (w 0x10d42c4404d8056 0x243f987df003a 0x10d405040719026 0x1b743b483028143))) (q (q (w 0x37c05088070172 0x13440980510056 0xac09f8071101e 0x202402880090116) (w 0x202c02688130002 0x144405407180a2 0x1844aa86c48143 0x14400488130056)) (q (w 0x28402680710c46 0x5e468787aa80c3 0x134412789a107e6 0x238c48a82870fbe) (w 0x188c0508061089e 0x37c09f8071102a 0xac02880090fe6 0x18602688130116)))) (q (q (q (w 0x1ea432189a31d59 0x2411c8ea70f42 0x18402f88150232 0x144015804d1026) (w 0x11941a78ad880e3 0x3f5c3bb83b908c6 0x11ac25984b10826 0x7840a082390fe6)) (q (w 0x24132806f05fa 0x1e3c35d88e70e66 0x53c4da82dd0bde 0x1f415080f9013e) (w 0x144000880900be 0x204c0308071107a 0x1c7204fc02b009a 0x742c28669168a))) (q (q (w 0x1c4000807d0472 0x27c00487f30fbe 0x134409806100be 0x404f809500a2) (w 0x144030805f00e2 0x1ec3a9808e803b 0x13620982cb0cca 0x1d8c26481a502c5)) (q (w 0x18d444086950e7a 0x104c026825504ae 0xde43d8880d018e 0x2864209872113ae) (w 0x1360cd80090fe6 0x30e428a88071016 0xaac30c85e308b2 0x37c02880011012))))) (q (q (q (q (w 0x17e015801d117a 0x204c11c8e110111 0x7401588bd00be 0x1b84331804c80bf) (w 0x2024405880f100e 0x205400e80df020a 0x136015805100be 0x5dc409883d1a51)) (q (w 0x17c40a8239009a 0x13601580090fe6 0x12404588511a4d 0x22f413b8813102a) (w 0x14400487f302ee 0x1fa02fc04d003a 0x2b4c398406181c2 0x10343d8880d13d6))) (q (q (w 0x1ee331880e80e3 0x202400487f300e2 0x37c00e8105100a 0x23a038c02b00be) (w 0x1d143a786410a5a 0x1ec440684c90e7a 0x1edc0ad807b081a 0xe5473c8233148a)) (q (w 0x204c30c8a570c2a 0x37c00487f30116 0x124c155804d00c2 0x414404805100e2) (w 0x201400e802b00be 0x203c1c084c680e3 0x70c0e381c51016 0x1d5435d880d09fe)))) (q (q (q (w 0x1e5c3c787410ed2 0x204c1e68bcd0f2a 0x184038841d0132 0x17c06f81051012) (w 0x1fcc00e82ab009a 0x7601580510012 0x115400c812700d5 0x45200cc01d0206)) (q (w 0x1fcc40a80bb0416 0x20dc404801d0012 0x13602880190092 0x1c3c54e8b130159) (w 0x286456987310ec6 0x282c4e4880707aa 0x20dc331804d0c32 0x243f98805101a))) (q (q (w 0x124404862b01be 0x74407801900a2 0x2602884f30056 0x22c40986190211) (w 0x2436b8953100a 0x14400c8049003a 0x204c00c86128013 0x119a004c00902ee)) (q (w 0x147c507401995b2 0xe3c0a6401d8012 0x2ef2015c0470726 0x11e210842300b2) (w 0x231c16984d305b5 0x77c01181288093 0x1384603404d9d92 0xc941428157032e)))))))) (q (q (q (q (q (q (w 0xc9414e828080a3 0x1341da405180a2 0x564024404d9d92 0xc940288001009a) (w 0x111c1168c068093 0x12401a83250002 0x131407d800a809b 0x8a40c982d305b6)) (q (w 0xc40268285031e 0x12619280010092 0x2b02026c0090c4d 0x50c3f640518d4a) (w 0x15ca02cc0091b3a 0x83c3f7405f914e 0x1ae29882ba80c3 0x14e417884c30cd5))) (q (q (w 0x106c3144071956a 0x1f63688afb1116 0x18c05f893f0f7d 0x1ffc3f686b31a1e) (w 0x190c26084c30f22 0x2428a85e90f36 0x99c07d8e4680ff 0x91411a8cbd00c6)) (q (w 0x1fc044c32b120a 0x1c429d8ab50aee 0x16c428484c10986 0x1cc283407f806e) (w 0x1034671815b1046 0x1af4368887d0992 0x174c3bf877d0e7e 0x1fbc1468301049e)))) (q (q (q (w 0x1fc42c88010112 0x15dc0008809006e 0x14ec55a85151462 0x142426084c300e2) (w 0x23b203fc0090b62 0x1172044c097019e 0x176004806500ba 0x3f4219806908b9)) (q (w 0x112c02e8e4701f6 0x185c71789051892 0x130c260808900fe 0x242bb8ab500e2) (w 0x1ffc5fd87be80bb 0x1842032c00910b2 0x259a02ec57700ba 0x9c40be824f00fa))) (q (q (w 0x200442387ef0aca 0x23a443e86430bd2 0x383c3bf877d0f12 0x202452e805900ca) (w 0x261446040658002 0x1fe0048859105e 0x2004418841300c1 0x19da030c07f12ea)) (q (w 0x2aec04183790c66 0x1c7409982571552 0x1e543c78665126e 0xb8c209863b1436) (w 0x2114417883b0bd2 0x2942bc88590ffe 0x1c402e806104d6 0x44048a310a2a))))) (q (q (q (q (w 0x20ec77140618012 0x2442c87ff0f7e 0x3bca044c97500ff 0x1fc044808b8dda) (w 0x28c4000805d00c2 0x17625d80710a2a 0xcba030c00909e9 0x130c32b407194d2)) (q (w 0x185c25d844d04f2 0x15dc30b80710aee 0x3a1c7c48e8480e3 0x130c603844d0982) (w 0x1c6004857700e2 0x144c2de81f70b05 0x15dc1f783ed09ea 0x1fe00484bb00ba))) (q (q (w 0x1fc044c4bb14e9 0x13d42de407180e2 0x73c26083a9077e 0x12ec0008327044a) (w 0x1c401a805d0aee 0x358c3d740718012 0x1fe48c8f2b0f82 0x1c62bb80710c2d)) (q (w 0x3762047c0091021 0x391c14082630256 0xa7426089050dea 0x301a04ac4c30002) (w 0x22543fa40978aee 0xa744b088e90d4a 0x440480951026 0x37847208d728133)))) (q (q (q (w 0x27c2a287ae813f 0x1c1c35287870e6e 0x17b417585330c5e 0x1dfc47485e90a62) (w 0x28604785990b96 0x2843fa85450a01 0x1a94175862f0e0e 0x17a42f685330a62)) (q (w 0x1dfc47487870e6e 0x166400088090b96 0x324c44640a1811e 0x1adc04f80650cfa) (w 0x5f42068b051046 0xa3413786d10612 0x20043f78e75049e 0x1df443e819b0aee))) (q (q (w 0x23a44f487890c86 0x440485cb0efe 0x1c404785990132 0x1960508a310976) (w 0x3ec204cc57b1069 0x19443af86310ae6 0x17a417485310736 0x170c4b340a18bda)) (q (w 0x5fc26580a104e2 0x391c0398ca902fa 0x38e4074800f02b6 0x1cfc01c85990052) (w 0x1e1444b877f11d2 0x1e24321877d10fa 0xb442e340a18b9a 0xf240af80a387ea)))))) (q (q (q (q (w 0xbfc1ea80a10786 0x13e45178617006e 0x1c469b88930c06 0x1f7c047809f00b2) (w 0x130437a8a310132 0x25c2bb805d0986 0x28c30b40a180ca 0x29bc1e381d9006e)) (q (w 0x284219837316da 0x224c26086f50132 0x28603285770986 0x28e1ce8e1d07a5) (w 0x98c73e81ab0b79 0xa403182f11c72 0x15dc02e84c30146 0x120c03880651a6e))) (q (q (w 0x1172031c0011462 0xfb4224844d1f12 0x18e00484c300c6 0x18a051c8a50c2d) (w 0x15dc03280a30982 0x12e40d581b680c7 0x1cdc73e826304ce 0x4ec477878705ba)) (q (w 0x1643dc88470b9e 0x27c05084c10dea 0x23c032809700c6 0x174518857700e2) (w 0x2f6428f40638976 0x1c6004884500cb 0xa5c65d806b1441 0x24643dc80710fa2)))) (q (q (q (w 0x21144238829091a 0x81462240718012 0x130c0ee816d073a 0x227c00e8ce90a26) (w 0x401c04c401d80da 0x23a4028807e812f 0x99a028c5cb0efe 0x130c8038e850bae)) (q (w 0x2f5c16e801d00a2 0x7600480011012 0xde402083b315f1 0xa5c09c846308ca) (w 0x230c6058a9d0962 0x1f6425984131842 0x1c400e88310dda 0x18fc36680011012))) (q (q (w 0x1df44a18785112e 0x1dfc39f87870e6e 0x17c801401d8b96 0x1ac4232404186f2) (w 0x104c0218b370d16 0x264439a40519576 0x2de437484b106de 0x12c202fcc2b0ca2)) (q (w 0x18ec34987330766 0xbac11b407f8a62 0x132c63e849e8133 0x1ba4615836f00be) (w 0x5f8ca2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089179),(1,3858478138927570461853956096910640642932310037),(3,224854557343762),(4,249),(5,981891931754954907),(7,873801142919995547),(8,94904624722236330264117283),(12,7017946483096730252812107825643554),(14,347129889769022321983157198412802273116281),(15,111234309995293599326330908),(16,224855228514332),(21,264946674236722445118947475483),(22,77077839584549568301686958),(23,222656339492894),(28,13020446739),(29,11437260579666835709971),(32,7424248318089935573413042875646019),(34,8458710684609197477786517288443928),(35,102761830983055371455897618),(36,140203437547703),(37,193520355352645),(38,17249042672),(39,544996034964144183),(40,1540282755714834451),(44,12215058489),(46,140203907719403),(47,1248981943073161187746598024305318307381346322),(48,15638249640),(49,140203907702999),(50,959359639631143033),(51,9335047913925221064853),(52,103366375219353),(53,1697925786311024727),(56,9298194958725948424283),(58,421971238565678108005770425815823846531097),(59,32705024220258639749952202582702138616600387067927),(60,140204713058487),(61,16108044397),(62,567642497698275535550672347684851690020898),(63,563001636575395917),(64,1693470020338655316),(66,127008023109785),(68,15772270791),(69,9298140915526326517881),(70,1274534089319424018),(71,120),(72,1148544913002455223),(74,77077691938538283733541033),(75,118761551577250),(76,8389378077),(78,819744752983539863),(83,12988048108997702787093),(87,959374485185831063),(88,129207046168727),(90,127005942415513),(96,66528037658703),(97,140754468823260),(98,127004465897621),(104,1040449724174786743),(105,572007186159853623),(107,873801142920011931),(108,103364026114156),(109,9408695262138063929494),(110,1080980467191062612),(114,1139532216055324835),(115,981886984288190619),(118,1270046982769172501),(119,777511577262194832877031866391),(120,140203504623791),(121,1441185969377509405),(123,1245217),(128,12684894363),(131,1860056470931546191),(133,66497856766231382523576468),(135,32039412254177979615428626),(137,210015244001311),(139,1270064574820999191),(145,959373385875783842),(146,9297996782744386895935),(152,12987768866575594233864),(154,927844889882189994),(155,193520354959385),(158,216059135631419),(168,23576193511987594215571486),(169,1558297154224316442),(175,1071985918763180202),(176,71939794188730202729193658),(178,11438125272444625674278),(185,108210888596563414812532771),(186,1035920276963319847),(189,1612350795918204963),(192,492783703919645825499044041838465598685223),(193,1540287703248707663),(195,139651869827254),(202,117659958763574),(208,1630372891680661578),(209,968378385838825625),(210,1657386792662163501),(214,954852741670437013),(215,140203236450487),(222,131951596797985),(230,6937351643847034716768312593145895),(233,14094276344897459699798),(235,9408767322481753350302),(241,63477005789809253169268664068215128092),(242,1540281106178695193),(245,11216124833512066236456),(246,1720444883825385559),(256,1148521271623278765),(257,131957301584046),(259,1139542662825345181),(261,17046429787),(263,66525956890679),(264,1914091971288031279),(267,1342104577746755623),(269,9372081028507381448758),(271,210015244501039),(275,32342123319908009335046172),(277,103366643802266),(285,1148556460089499838),(287,9335115467919631769769),(292,140203773485214),(310,1612350795918270511),(312,1441218405373247533),(317,140754468823253),(328,544980638848442409),(333,819747501359702073),(348,9372081028507381202968),(349,13909408041459914563660),(350,23892107332),(352,792376528107145132633334587418),(353,1765604575492538400),(355,9334971336788368760985),(370,945901042652929926597817360414),(371,14648246065133437509683),(374,4575134837390646280220),(376,13691756731),(379,139101912670395),(388,11437445227251558137903),(389,25301082143),(393,1765453939111059511),(394,544996034964029478),(396,1720444883556589615),(397,210015244214303),(399,12765628835850292445261),(410,69827377963095),(412,7822275271797632581716),(416,31060366573502569631088672052626427072082266488852),(424,229252805451826),(426,179226771349575),(427,8560118013149324796040),(431,9372081028507381710934),(442,1769946541407297557),(448,33618574564461274516257851983482099769365571665954),(449,15704498297),(450,8458787376444641308950487441563676),(451,172884214037657868051295385091934167220252),(460,1765473183786131486),(461,222676607017004),(465,1716023196941770837),(469,213312839983132),(471,15238798580670903394359),(475,896368328881499156793367478314),(477,12986998771933189095468),(485,77380144857964063674065071),(493,1657386792527847503),(494,7748752016770122276478515713146910),(495,104584111083676332833955906),(496,2576101250941131395784070798860322),(507,107605835413450544845873187),(508,65804432571768656159415965455785230364),(509,193521630535759),(514,69825297252411),(522,8458710699116307488826641302667292),(523,61150978456977323907737712248190500905),(527,918837690426007708),(530,841824919265624663074185379860),(531,127007888703656),(534,118210252169369),(540,12214804537),(541,990910679573176482),(542,14094393462680718401630),(543,1769983380348567580),(545,15237474523479162675251),(546,1585395721896280158),(553,1139537711868600489),(565,1585384726779904086),(581,9372022453122037629098),(586,8523224525001704358041),(591,1540287703517159503),(593,1540281106178498585),(594,1720444883556851791),(595,210015244476447),(596,1860056470931521615),(597,14094852773211485650975),(599,12175328522440708546626),(602,1148557009375518910),(616,139650460467263),(620,1135009372893061174),(623,117661972283475),(625,117110270623897),(627,8670938102376452030651),(628,131955757547615),(635,14094276342698436444246),(640,1878069770197835800),(645,77077802713590413867303084),(647,1711494314721255526),(653,127008022913193),(654,23623565406),(655,117110606209177),(658,66526561099826),(662,1531270608053313561),(670,72846340961476385917362334),(673,1035929081647267990),(674,1585451794304696345),(675,36573142359154424140759058),(676,1751956335375212610),(678,1035923583082487973),(685,106389641590207514667483180),(686,1657386792527913007),(688,210015244656687),(694,1720571878760570959),(696,33854018603831621241389086),(703,1144014369366941753),(704,1117010919316193430),(707,233659576410150),(710,9408821365677281960089),(711,571993284701876043548644810902),(712,130303403532450),(715,9372081028507380973679),(719,435612939495198313991628153483903323275285),(721,114860939943243538361581600),(723,59485244978699422901676454855594704914),(725,227061634424923),(726,129206911991972),(727,7932973754488771240105),(733,1144046255204180077),(745,25233924151),(748,1139539913106489500),(749,1657386792527945775),(760,14463967798671845343323),(790,216058464321554),(791,216059135492124),(792,218257487577106),(793,220456510832658),(794,222655534088210),(795,220457182003228),(796,224855362748446),(797,27985420396),(799,3481897),(801,3547457),(805,12988039103447581737037),(806,213310356422684),(807,2878034374362090684444),(808,217708402933788),(809,220457316237342),(810,222656205258780),(812,213860246470686),(814,217708537167902),(815,14646976032994008252434),(818,28253503538),(823,3350805),(824,103371644043211577844613142),(826,3252503),(828,3350807),(830,138548666662945),(831,3514649),(832,15237857384426896056402),(833,3186971),(834,3219739),(840,1144052856032034879),(845,3252519),(847,140200350539951),(848,819742003801809045),(849,10441334571815429300290),(850,25502392379),(852,3219755),(860,167680623869980),(861,3383643),(862,3416379),(865,3449143),(870,3416411),(872,27985068082),(873,139104060407995),(874,195720317870121),(879,9371792768990950310058),(881,3219787),(882,58639949758828816805052564),(884,3252549),(885,3318085),(887,3187015),(889,3252551),(890,129206912041109),(892,3187019),(893,3285329),(904,9334971325789091045444),(905,3449173),(906,128654538793125),(907,1058448729051619482),(908,103372529658065006959230998),(909,15503384725),(911,3449175),(915,101166345371796),(916,10921224654899990831112),(917,69293758047160790948467864244087668764),(923,3514721),(927,3416421),(933,572017632728301606),(934,66527836299334),(936,3416427),(940,37480832969676653955743772),(942,12617973923),(947,4464494916889773056025),(948,3481969),(949,108208232837426736717086790),(951,103366375186580),(952,1720444882952609847),(954,1720477324451766366),(960,69827109281817),(961,210015244501051),(965,7896035226495579611288),(966,470965917450376662092883498898317918773266),(969,508951292342149179),(982,1720507014755860607),(1010,15386196902770717016099),(1043,12618428731513885122647),(1052,846771849044107412),(1053,136353804124255),(1054,15704498285),(1055,16913350765),(1067,229253677768739),(1069,1144050657008746559),(1071,12617809977),(1072,100066833408057),(1073,1585451794304696352),(1074,66525956866098),(1075,8388976681),(1076,968374536541331609),(1077,215509513912350),(1079,31132717844420014532444178),(1082,139104127639708),(1083,1585405617501077598),(1084,3137657),(1086,3383607),(1087,4464575970687882510377),(1089,213859441066002),(1090,1612350796187099174),(1091,1148550411634303135),(1092,963886880704323638),(1093,93695551328666912121307177),(1097,140203705983135),(1099,3481959),(1101,4612231013911791067212),(1102,8120729636),(1103,117110606323865),(1104,140204713058511),(1105,23892369444),(1106,140201558532283),(1107,196819494158383),(1109,68727597367325),(1111,1630365194897940522),(1112,9372081028507381481530),(1113,1342104578082299938),(1121,13209409044479287640143),(1122,544992184458739750),(1127,3383679),(1128,572023680311025726),(1129,69827109437495),(1130,4686017992406457630776),(1132,3416405),(1133,572023680512278584),(1135,109417084915129651878133802),(1136,210015244476478),(1140,3416445),(1141,14353287334229856444462),(1143,68727597400120),(1144,127008023011478),(1147,1067474072261640340),(1150,139100973129882),(1152,14463967798671241338958),(1153,572023679236948024),(1154,968380584794800279),(1155,210015244378174),(1156,25703686199),(1157,544997681479884825),(1158,3449209),(1160,139104396091548),(1161,1720568580225490976),(1164,8120942617),(1165,113262516822174),(1166,9298240005718479437935),(1167,127005875314838),(1168,69827109437502),(1170,210015244443710),(1172,1612358493171146790),(1173,1612358493171146822),(1174,193520154107936),(1175,128658296414319),(1176,492747644837724536366595159594154544300050),(1179,227054654545955),(1181,23623065631),(1182,190221619224602),(1184,8670929082530800148642),(1185,3383639),(1186,69521167556555820678529177),(1187,210015244501047),(1188,210015244443703),(1190,1612347497383387183),(1195,1720477324451766382),(1196,66526158405700),(1197,1720444882482847799),(1198,131400163336254),(1199,69827109306430),(1203,8121057316),(1204,108208232936534519982293062),(1205,128651250049080),(1206,66526561083412),(1208,32342123319906909152313362),(1209,1144017671995867295),(1210,8389599340),(1211,1148547110213738655),(1217,115461787755116711727906910),(1218,1116994974384062515),(1219,8121057348),(1221,186923084324932),(1222,1261038683667218452),(1225,14428987415),(1226,3136320315491635994658),(1227,1441182670104338464),(1228,1441185969377484837),(1229,351322555464122401),(1230,96720928442545886531616816),(1231,195720653922372),(1233,229260523446379),(1234,1396148323836420134),(1235,8855473075662380572712),(1236,4868352778574653167605997198655624),(1237,195720251088973),(1238,1720444883556876335),(1240,8560140527299170836616),(1241,1612358492768493606),(1243,918837139931873428),(1244,104466155413652),(1246,1720444884228071511),(1247,1612358492768493638),(1248,111230473644515311555035244),(1249,8486376072851028746393),(1250,25233924121),(1251,100616656674964),(1253,11806488197316097802265),(1254,210015244476475),(1256,32039412254177979615526942),(1258,186922815889428),(1260,69521167601592367714730146),(1262,1720444884228071518),(1263,193520154107984),(1264,186922815889476),(1265,1657386792662171689),(1267,11806479223651746291744),(1269,23623090201),(1272,7158160952250988773529),(1273,1080963974248136761),(1274,27716632626),(1275,14130629348859973353501),(1277,544982289659396116),(1279,842274297670394025),(1281,1612349146650828841),(1282,7261367588408754991483283478659090),(1283,69827109306423),(1284,69827109437531),(1287,9150544430646875717796),(1288,1040432681274646678),(1289,25503285373),(1290,14362075227),(1291,2089050),(1295,76170812710020874918305886),(1296,68727597793336),(1304,140204713058539),(1305,23892369516),(1306,15772328085),(1308,572023680311025758),(1309,206716306710561),(1311,23622975513),(1312,210015244632123),(1320,1657417029433278572),(1325,195720653414436),(1327,23576045938027306682605586),(1332,118210789105823),(1334,1396172513293557801),(1336,140754603008187),(1338,15436726471),(1341,9371999958215322099796),(1343,12988048106798344429600),(1344,139103053717676),(1346,131957302050973),(1353,1720444883825385566),(1354,1720444883825385563),(1358,23623032863),(1361,1053958868621434964),(1366,210015244181535),(1367,115463853326510728799469615),(1370,132507057873052),(1371,963886874597425235),(1373,1540282755714834454),(1375,981902380738797652),(1379,186922681647181),(1382,572008835225968695),(1384,195720250761257),(1393,11437553315291949621270),(1400,1486237360290619461),(1402,11806461204855593074729),(1405,229254281846834),(1409,4686017981958144327735),(1410,218259165700130),(1412,213860716535842),(1413,12175328514744127152194),(1414,1720444883825049647),(1416,202317723713613),(1417,23623090205),(1425,1040449724778659998),(1427,14497275927),(1429,216059739791394),(1430,1540300897388240918),(1435,1540282755445907475),(1437,1540282755445858323),(1440,32039412254177979615510556),(1443,208915598368813),(1445,195721458720809),(1447,12765570287405265018909),(1448,193521630560333),(1450,8518926504459893216379604709318684),(1451,2892123),(1455,1540282755446251587),(1462,1663173),(1466,208915598368797),(1468,4132435506966810689564),(1469,1720444884228071486),(1470,1720444884227702831),(1472,16107151481),(1475,46734747664434),(1477,1342130966160039973),(1478,1558297154224300058),(1481,1765463285496799278),(1484,100065961246871),(1485,140203236384958),(1486,178126521458757),(1488,2804103279580172009500),(1492,8744810636617775857818),(1496,16980213949),(1498,117110606332057),(1499,25502392365),(1502,3136257265096450080786),(1508,11437553313642615029798),(1510,208915598770235),(1512,210015244656719),(1515,8389599292),(1516,12684599417),(1518,27985420365),(1521,856739739813442738857416294421),(1522,1751970081485447198),(1532,186923084324884),(1534,139100771614868),(1536,229253879095315),(1539,140203705983159),(1541,188022595969046),(1544,114852638899377333298782252),(1549,1720444883825385534),(1550,1148536114761744543),(1551,25502392349),(1552,188022595969094),(1554,968378385838825631),(1557,2804202359321729925138),(1564,140754468831445),(1566,131954080358574),(1568,8120844338),(1569,1720444884026613847),(1570,990909029701664916),(1572,1941701),(1573,4169315483214023999516),(1582,1153060608600015004),(1584,14757656484240582467602),(1585,572023680042491989),(1586,140754468315284),(1588,130306960367764),(1594,139100973129898),(1599,1671365),(1605,1117013668229980356),(1612,66528037658660),(1617,210015244574767),(1620,11437526295343385591830),(1624,210015244476471),(1629,25233924137),(1630,94569275646117),(1632,25636626463),(1635,1441211807900737568),(1636,66526158405709),(1637,210015244443679),(1640,25300926532),(1641,11073953900),(1643,1720571878760570927),(1645,1139528917520294041),(1646,195720317820963),(1648,1000352269940497351730329354272),(1650,855785096552456355),(1651,117110606168217),(1652,11476992165),(1654,92919739654292),(1656,210015244574799),(1658,118209782268057),(1661,11437553315291949621286),(1663,15503892629),(1668,140754603040975),(1673,208923316928637),(1679,1711506412973899878),(1681,8376949636931952490052127621267486),(1685,116558635663509),(1687,10404224894390134603803),(1691,1085496715363328169),(1695,140203236245679),(1697,7896134314482937823383),(1699,14094393462682865885246),(1709,14094348400292474437726),(1712,1135028614817333413),(1713,68727597391928),(1716,130306423758996),(1721,118211795779737),(1723,9335137999664885350570),(1724,31132976175410885589000222),(1725,132507192090782),(1726,207266465562683),(1727,14094366441082954178654),(1728,945824577541351404649922805790),(1729,963862687354896441),(1734,140754468872412),(1737,1053959968133062742),(1741,1053925883809447993),(1744,1139539911093215405),(1747,544985588395606036),(1749,1148519072331587750),(1751,13135162762046695194660),(1754,104465886994601),(1755,72544109294885952004866184),(1758,1040449723100807318),(1760,127006345191593),(1762,1143997876692525150),(1765,968381133946601622),(1768,140201558532279),(1771,140204713058517),(1776,120960709206169),(1777,15238762551872810606626),(1778,1531343734435389508),(1783,9298240005711365873700),(1786,572023680713711703),(1787,15238064573652946378846),(1789,1035945570563047519),(1790,1144052858179518559),(1792,963886880972759098),(1794,13135216819544397938756),(1797,139651869827258),(1799,206720401080441),(1800,138554573144173),(1803,138552223965370),(1808,103365435662484),(1809,74962256307206961366515768),(1810,9298212981914779746415),(1813,69827109306427),(1820,112162736734356),(1821,1837514832556367938),(1822,9150666053127730004036),(1827,873787398487720084),(1829,873803341943267476),(1830,100616321048724),(1833,14832402589),(1835,1135024768069632083),(1839,66526158405699),(1842,1080992568865448047),(1844,1053944575909773375),(1845,1135009369202589759),(1858,9150404808061968646292),(1859,106663500767381),(1861,139104060408012),(1863,229253677801527),(1865,954863182198333499),(1868,96722920961181204741783612),(1870,103366375317668),(1871,963872583362273338),(1872,1035930177400258623),(1873,106663500800151),(1874,8634112156673470488639),(1875,14094366441083222614110),(1877,12483289151),(1884,101166345396372),(1893,14094393464882962882622),(1897,1035927978377003071),(1898,9372081028500267327595),(1901,1053942376886517823),(1904,8634112146777865838632),(1906,14094366414690983952478),(1909,140203236221103),(1914,1396242340805787816),(1919,1711507508860797053),(1920,103371791617164167521058838),(1928,8633923006041897058458),(1936,9372081028507381694548),(1938,873798943896707223),(1940,14094267337698205089876),(1941,92369178271801),(1945,14021056788617881100317),(1947,25301065757),(1948,1058458075168858268),(1949,114852638899386679147479084),(1953,25300672537),(1956,986394983572717723),(1958,106395655219750747506909202),(1959,12988021098945280852044),(1965,140754468700364),(1969,196825936879654),(1971,10182985580287610781717),(1972,1585406717012721758),(1977,151734819397650),(1987,106663500783765),(1991,229263879389309),(1998,140754603090107),(2003,66497967581803813602001044),(2009,207274049486973),(2014,103366375350441),(2017,109416273132223097295503434),(2020,140203705950383),(2023,1053942376483864633),(2027,128653061865505),(2040,878301993499820183),(2050,140754603040951),(2051,117111008805013),(2052,873799494055248023),(2065,139648178307105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2440986 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a942328a9d0195 0x1c7c47486cd0e6a 0x17c1bc8c210e3a 0x219c04c864d0d06) (w 0xe202fc41300fe 0x20ec3eb805f0986 0x107400e8859105e 0x24000880900e2)) (q (w 0x1dfc15d863a803b 0x123402fc5cb00fe 0x2de425c40718826 0x123c17582e90e6e) (w 0x24645eb87871e86 0x1c43da85cb0276 0x1fe1cb846880e3 0x166404780710115))) (q (q (w 0x44048a3100c6 0xb745eb881280e3 0x7404780710a3e 0x18c02e85770b32) (w 0x762608a310976 0x118c234811b1a5d 0x12c1a78b0a80bb 0x199c6f284630df2)) (q (w 0x1e3c1d187130d76 0x173c19f85ed0f2a 0x1ccc3bf84b30962 0x28fa025c9190a02) (w 0xdb4280873716f2 0x1dfc3c382eb05d2 0x123c2e58bd712b2 0x17c40b404b8096)))) (q (q (q (w 0x1664409804b157e 0x180c26f80011012 0x28c4031801d011e 0x87c32c401d89f2) (w 0xa34581404b9982 0x18e00484f080bf 0x1efa038c0091089 0x24410408b8012)) (q (w 0x27e004845c8133 0x116a050c009105d 0x2442c40a38012 0x2ce0048620815b) (w 0x1fb205cc00910a5 0x2442640bb8012 0x31e0048624817b 0xac2065c0090fad))) (q (q (w 0x2450740cf8012 0x3860048e2281bf 0x322a07cc0091c79 0x2442d40ff8012) (w 0x416004823a8207 0x2612084c0090b01 0x2474241158012 0x26004883a8233)) (q (w 0x2b208dc06f11ed 0xe2208fc855143e 0x2022093c44d07da 0x11b4404412988e6) (w 0x5060498a10827f 0x2f20a1cd9b0179 0x27cc05c414d9f9e 0x5061518140829f))))) (q (q (q (q (w 0xb1a0aac29d06ad 0x9c4db4159853e 0x5b614f894482bb 0x16320b8c40d063d) (w 0x37bc05640018002 0x206040809882ef 0x5ca0c5c40d13ed 0x15645aa4173800a)) (q (w 0x64e1448416831f 0x20220cec3a11011 0x11ec40441a9874a 0x6c61cf88088357) (w 0x20220d9c4771011 0x11f440440d581aa 0x70e23c8808836f 0x20220e3c4751011))) (q (q (w 0x11c440441c99e92 0x38e22f80e2839f 0xeb20e8c45f0751 0x117c00541d988be) (w 0x39e22f80e68017 0x1720edc45f0909 0xa744a0405d8b8a 0x6e00d801e83bb)) (q (w 0x10b200fc497031d 0x284a0c7ccf5045e 0xa2406541df803a 0x1df2065c8610176) (w 0x77a0f3c77f070a 0x77e2e6877f11d2 0x9bc0be899900f9 0x132c294836e80fb)))) (q (q (q (w 0x220c373807d0992 0x21f439f826f02fa 0x2bec3c486430efa 0x1dfc368841b081a) (w 0x5ec31c41f58b9a 0xdf437886f70c5a 0x18e41d5821082f7 0x5ec37b86ef00ae)) (q (w 0x25641b5893b06fa 0x1cdc3c288971b4e 0x11a202bc5cd0f0e 0x1b342e28503057e) (w 0x2cdc23241f78ea2 0xdfc37b86790106 0xb2041c3d90826 0xb65cd86171a7e))) (q (q (w 0x2d20fdc4bb107d 0x12f414f8f251422 0x2a8c40f40b5897e 0x20b405387bc83fb) (w 0x2d7c099808283ff 0x2aec610892d13be 0x7fc6c9848d014e 0x108c0298727053e)) (q (w 0x1b3446c826b01f2 0x1cdc3be89430efe 0x285c0fe85cb0f0e 0x133c25f860309be) (w 0x3e625a802d1b82 0x4dc25b8a7f16f1 0x104c29185210276 0x212c41684e90f7a)))))) (q (q (q (q (q (w 0x123428b84448267 0x364c2ea87870e6e 0x1e1c4a187370266 0x109c14385d50efa) (w 0x370425a8a17016a 0x7ec25d80f9005a 0x2f428b80b8805b 0x12ec25a802d0173)) (q (w 0x228405c402d83f6 0x1ca424a40bd9ba2 0x242c3dd8013053e 0x247c25f87d3052e) (w 0x302c31780730c92 0x1b3431f8943169e 0x12343bf87850efa 0x14a46c985cb0826))) (q (q (w 0x24417f8a170a56 0x145c19287fb017a 0x203c01684bb03f6 0x7ec0168dd11142) (w 0xb6249864e8027 0x7441e80791025 0x5b47c388388123 0xfbc04f81610a16)) (q (w 0x1304482844d0896 0x185c6e88c070986 0xa742618196817b 0x183c60e809b0502) (w 0x26e80280bd0492 0xfbc07180230a15 0x4ac6e883250c1e 0x241472380db089a)))) (q (q (q (w 0x26c26084c30dea 0x1f4a011ca17200a 0x26e28b87bb1216 0x2f67eb85170379) (w 0x50c14c85170f79 0x1454011807a81b7 0x3844026900481f3 0x24400980f88257)) (q (w 0x180412d8e4681f3 0x74401283c301c6 0xa141148c750a26 0x130c260890513b2) (w 0xc401a8a170b16 0x1692099c32b1b6a 0x1da4321834b0f26 0x1fec3c287890482))) (q (q (w 0x145c04d85cd0fa6 0x2ef20a1c0b9017a 0x89c282416180aa 0xd2c18282b505c2) (w 0x190c055819f0692 0x1e1c3c487510cfe 0x175418a85230efe 0x210c3fe87d50276)) (q (w 0x1cc0a1884b0f7a 0x36ac1428c75050e 0x3f242a78231045a 0x36d409581330172) (w 0x3e4106832b031e 0x4c0488515142e 0x13a448c80b88123 0x24dc00c40ab8f7a))))) (q (q (q (q (w 0xc9426a87fd09f6 0x1cc141828102de 0x250c6108c0b06f2 0x1df414f86cd112e) (w 0x172c055877f0f0a 0x210c20985210a46 0x285c425882d09d2 0x2ae05c80910026)) (q (w 0x24dc5a78b410031 0x14a442087fb06f2 0x123420985170a56 0xf544a18c210d9a) (w 0x1cc1408dd1064a 0x1dfc3be89431816 0xa7c2e58019942e 0x36c2ea40f98172))) (q (q (w 0xde403b40db8172 0x21043dd811d14fe 0x14ac294809b017a 0xa746058c210a2e) (w 0x6444b89430e6e 0x36c3c2877d0f0e 0x364c209848d01f2 0x24450b80b90156)) (q (w 0x69c2a640138026 0x1cc7268283016e 0x250c4ea844100a6 0xa7c3bf877d11b2) (w 0x1de1e08e8a8033 0x42204dcb2d0141 0x28625e80b5120a 0x26e03980930135)))) (q (q (q (w 0xa7c67a80930b1d 0x3e1c38d81088157 0x12f401481c902ba 0x1b4c25f81b70356) (w 0xedc1a989be8173 0x2f643586e30a0a 0x98c133829d19d1 0xbcc63a88fd1a56)) (q (w 0xc438a897281b7 0x3304483886a81f3 0xb641158714823b 0x233c254804a8257) (w 0x50e10c81508097 0x5462318b570965 0x73a0cbc9371bc5 0x67409f419f81aa))) (q (q (w 0x15bc0bf874a837b 0x130c0e4417f863a 0x130409141fb8982 0x259c04c41238986) (w 0x2b64b680ac83fb 0x131a0ecc3c303b1 0x17543bf873f00f6 0x21f424681cc83ff)) (q (w 0x124446d41cd9286 0x30e41e78f5a840b 0x8260d980c701fe 0x836004828d0329) (w 0x84630184d112be 0x23a10cc2f91071 0x89419842218872 0x88e14181b5025a))))))) (q (q (q (q (q (q (w 0xdc421d85af030a 0x88c67242278856 0x3e40054223830a 0x8b648880c68453) (w 0x17fc300822f80de 0x401a118c28704c6 0x97c09f82230362 0x10cc5b6813e8363)) (q (w 0x8c41798bb10362 0x8841438cdb002e 0x6143c541b18366 0x5c03181be830b) (w 0xa40b58f2a837f 0x227c131826100de 0x23c11082871762 0x6ec0c48c3c8467))) (q (q (w 0x62600b8063037e 0x138c03682871d71 0xa5c3ed41bb8442 0x2dc0d389f0846b) (w 0xdc47928e470202 0x227c0dd81670866 0x88414384e300da 0x10ea05bc23308fe)) (q (w 0x40623f80a3030a 0x23c05b8f2b0466 0x17fa0c2c2870442 0xbcc11f81a7845a) (w 0x8cc23f80250442 0x6ee04780b71e56 0x35a412f8cff0311 0x3cac11880c70bf6)))) (q (q (q (w 0xa1c110808f016e 0x26c2116c23308fe 0xd8c1e985b30b6e 0x97c1118227200e) (w 0x89e6bd8d768447 0x16bc7238e4b01c5 0x271c2198371120a 0x8b42a08d8d0446)) (q (w 0x11fc01282310362 0x884143808f1e56 0x8cc0dd8185002e 0x9f46e54025816e) (w 0xcac04a8db7098a 0x18c0aa8325065a 0x946eb8287035e 0x2dc7958221002e))) (q (q (w 0x334c0df4095811e 0x6bc04a8db50496 0x946eb80270122 0x88404780b71e56) (w 0x3cac0808233050e 0x8840478233016e 0x33fc2194025850e 0x19c08c40279892)) (q (w 0x17dc5408d3701be 0x1122033c4c304f6 0x35cc228837306b2 0x180408d85d8812b) (w 0x8e0998022816f 0x8bc21941018976 0x46c1b289868237 0x23c2ff86010a2a))))) (q (q (q (q (w 0x205426888e08237 0x4ce2e7877d119e 0x5563be88cf0f59 0x3a9a0c2c5ab0ef9) (w 0x28cc07f41b18922 0x17543bf873f0a2a 0x6ee300808f004a 0x80c0dc81570331)) (q (w 0x66600584c482af 0xd4018822b03ae 0x59c4d441b9942e 0x16420abc15704ba) (w 0x55c06780df0eba 0x312403184330372 0x6ec6f08017004e 0x46c6eb82070c02))) (q (q (w 0x37e66885d4804f 0x37e06f836501fd 0xc453a86a10899 0x3bd400b8157006a) (w 0x21f42198cff00c6 0x28cc6f085d50efa 0x6ec2ea877f0e7e 0x375c0478025004e)) (q (w 0x9e08d86010a2a 0x2942018cc4901fd 0x6bc3b4880f125e 0x23c01285d50f0a) (w 0x259c0ad8e9d1bae 0x180428a80270062 0x2da013c08f0236 0x20ca013c0270982)))) (q (q (q (w 0x462018c48d0922 0x18e71c803582d6 0x371201ac03504cd 0x1df4467820b1afe) (w 0x23c0d98cff0b9e 0x18a05bc027004a 0x18e23f8a8101ca 0xd613381690069)) (q (w 0x9405b80630265 0x18e01381b3011e 0x3ac31b893718c1 0x118c232838f0056) (w 0x3f5c088886500a2 0x11ac25984131816 0x1dfc366826b0062 0x1e1c39b877d1286))) (q (q (w 0xae012808f0baa 0x1122028c1851029 0x10a4072900706c2 0x2dc0d88814816f) (w 0x7840d9802b19fe 0x18c2ea877d119e 0x23c01280271502 0x3a8c1908dbc8057)) (q (w 0x5744dc80f9097a 0x3e40cc826702d2 0x28c0b4805102ba 0x6cc015843104ce) (w 0x2a0403185d50902 0x31fc0128027011e 0x54a015c02708fe 0xbfc47088330062)))))) (q (q (q (q (q (w 0x1460ae89b9017e 0x200c3ed84130521 0x134447087f11066 0x1df436688cf00a2) (w 0x572028c5d50efe 0x2052031ce390452 0x2de3be88cf11c2 0x35cc1b980630265)) (q (w 0x1b444f821900a2 0x6cc04780250056 0x9c23f84811502 0x6cc50a851c8057) (w 0x9c2ea87870e6e 0x2632028c08f004a 0x1e1c33f87b1164e 0x14c21480510baa))) (q (q (w 0x1460478025004e 0x14401380351501 0xd400980d8806b 0xac6eb808f00a2) (w 0x30846d7882a80a3 0x2c0ec83f506ee 0x56c45283290c1e 0x38e40ae89b918ca)) (q (w 0x2fc49e880680c7 0x31fc25e80af1c8e 0x3bd425f806d176a 0x1b3443e894300c6) (w 0x17543bf877d0e7e 0x12040d9808f004a 0x86444f847f0812 0x375c028806d1502)))) (q (q (q (w 0x7fa031c0270056 0x1440318d7306ca 0x23c012802b1bae 0x82c4708f688057) (w 0x1df43c388cf0e6e 0x9403384d10b9e 0x9ec06381b3011e 0xaa028c0270056)) (q (w 0x31fc2184063946a 0x89a033c47f0146 0x2be4b9813509ce 0x38c22680330111) (w 0x241472380af0067 0x14413384c103f2 0x12040d9806300ce 0x9c0638a810986))) (q (q (w 0x89a028c02b04f6 0x25cc0c3800b03a2 0x4cc6d081d502ba 0x31c028806d113e) (w 0x12040d9808f004a 0x2a04015827b08fe 0x28c04b400b804e 0x130c01a81010982)) (q (w 0xac0138a810a7e 0x171423440358016 0x5d450a83ba80a3 0x1f7c4b3805104de) (w 0x2fc28983d5071a 0x574124803705fe 0x6cc4bb8da10402 0x1b410c889f03c2))))) (q (q (q (q (w 0x1df443e877f0d9a 0x2542ea87870e6e 0x23c012853f08fe 0x56c005802b0976) (w 0x2a0401a8ce703f2 0x227c25d8ef5004e 0x1df443e806d0432 0xac54080350baa)) (q (w 0x2e0478025004e 0x11aa013c1a70da5 0x31d4268402b8062 0x106431a403585fe) (w 0x1bac5ce84630836 0x132426381630d2a 0x18e18081f480a3 0x19e3de84e91231))) (q (q (w 0x1e2432180f70689 0xc043f940898baa 0xb7404480958fbe 0x2c1798025011e) (w 0x175413d81548113 0x23c0128815018e 0x1eba04bc00b05e6 0x44c09d813903c6)) (q (w 0x190c1a183452046 0x1df43c486bd119e 0x11fc0de40af8efe 0x1de03b813e81b3) (w 0x150423f8cff0866 0x52445940e39762 0x3a9475089b3017a 0x4ec489802f0d5e)))) (q (q (q (w 0xc1c73487af133a 0x38c40a8311061e 0x1d441d882dd015e 0x233c3c288970efe) (w 0x190c3c387370efa 0x9404785cf0f12 0xbcc5d8809701b2 0x238481140978016)) (q (w 0x1e244678643068a 0xcc72340af8efa 0x130c26086f5120a 0x2052019c2fb05e6) (w 0xbcc16e80af1d56 0x25c012808f0b9e 0x4c06f40978016 0x94051843b0986))) (q (q (w 0x375c5d8847f011e 0x28e0058089012e 0x1ec2057c1471741 0x6242a18073131a) (w 0x10cc029825f04b6 0x1e1c33f81ff06ca 0x28c01981af0b9e 0x22404b8a171bae)) (q (w 0x2ec423f808f004a 0x150403b40338016 0x378403682090866 0x2c5d8847f0066) (w 0x20cc127852480ef 0x1dc48187f11006 0xcc0478de1004a 0xbcc2688bb108fe)))))))) (q (q (q (q (q (q (q (w 0x74c41940898016 0x2dc17f8031104e 0x233c14f82f300ee 0x2242e7877d1286) (w 0x2ec423f80331bc2 0xc6012808f0016 0xd9415e8ced0f91 0x1dfc39f806d01fe)) (q (w 0x203c57a8de10baa 0x375c2ea87890c86 0x2ec423f80330062 0x9400582dd011e) (w 0xc600582f3012a 0x138c0ad88a30865 0x17543bf873f0062 0x2ec423f803300da))) (q (q (w 0x2e012808f0016 0x73a012c143115d 0x73a018c43316da 0x24b2019c19d03f6) (w 0xff44cd40778272 0x22625984b107f6 0x212204ac99b0971 0x34ac5d440979ab6)) (q (w 0x48401240a3835a 0x27745bd855307b6 0x2de21680da804b 0x168206cc40d158d) (w 0x269206fcc4b0756 0x364c41640e3851a 0x3ae1b084c481cb 0x2c17f80b71db5)))) (q (q (q (w 0x3e66be85ca81ef 0xd1207fc3bd13c1 0x3602080c34903d6 0x37d440b4111955e) (w 0x2054005881d103e 0x9e17980268233 0x125c291804b0c99 0x46e17985fc8097)) (q (w 0x31a425f80c50145 0xbcc01383d10052 0x31c08d800b150a 0x28e57881a0804f) (w 0x2774520849101c2 0x158443586e30aa6 0x5542e540c59982 0x1eba013c027102a))) (q (q (w 0x255c17f8299085a 0x154c5bd80c51482 0xbfc05b40c597a2 0x234c304882d0fd6) (w 0x212c3fe884303da 0x39943be88cf1482 0x135466e802481c3 0x6944de8dfb01ca)) (q (w 0x1dfc3a8873f11b6 0x29043c288970ed2 0x96732877d119e 0x210424b8b13003d) (w 0xcec2d0401f9056 0x18244de802501ca 0x24347328119003e 0x1df446787850ed2))))) (q (q (q (q (w 0x9c07087870e6e 0x267a00fc00b102a 0x1b8c3a8873f0146 0x33042b08bd110d6) (w 0x963be88cf0efe 0x282401280f71d95 0x38400f877d119e 0x20540138e650016)) (q (w 0x9406287fa804b 0x2c52080e1003e 0x1d4440a80271cca 0x172c3be88cf0efe) (w 0x2d44326401f811e 0x2c40240259626 0x6dc0d58c5c804f 0xdd448040a38186))) (q (q (w 0x2734248896d171a 0x1dfc36680a31982 0x31c40a855f0b96 0x30e013880f003e) (w 0x31c40a8a090145 0x23c43c80c3003e 0x30e0d581bc803f 0xbcc48880d51751)) (q (w 0x28205cc4bf0172 0x266426440a1897e 0xffc04a40c58a46 0x190c38289ab018a) (w 0x1e1c3c4873f0e6e 0x3562e780c78efe 0x39600f80e18b32 0x181424b800b102e)))) (q (q (q (w 0x126c24e856b17ca 0x8342298d828233 0x4d605a80da8267 0x182417f830d032a) (w 0x173c08c877d119e 0x46600584970266 0x126c2b5830701c1 0x1ed2070c49d17ca)) (q (w 0x38414c820d016a 0x46474f80f9092e 0x2c24b8817003e 0x85c568818081c3) (w 0x2f435486e30d3a 0x290407ccb93005e 0x233c26a8c1b1946 0x1df439f8751112e))) (q (q (w 0x234c3a6877f0f0a 0x3846fd85630b96 0x127424d84971056 0x1cc052810881c3) (w 0x233c43e8ae3008a 0x1ce2e6877f0efa 0x3943fa87e1051a 0x15ac5f2800b0142)) (q (w 0x39600580a10872 0x1fec3f4814d00e5 0x2c05c80a101ca 0x126c24b8605003e) (w 0x255a039c0e1093a 0x2c05c80a110f2 0x1ce0708073003e 0xbfc18380b70fe9)))))) (q (q (q (q (q (w 0x29ec46987e111a2 0x174a072c81d1036 0x2f943f3828d018e 0x127424d85630ad6) (w 0x3d0c43140c78c0a 0x1e1c39b87bb1fae 0x1274084c6390e1a 0xd0208cc5cf0936)) (q (w 0x190c08c80a50b3e 0x1df43c488d910fa 0x21042e7856f0efe 0x125c063814d0fd2) (w 0x31e302849d0936 0x24c43480eb0899 0xa6414b87b91dc2 0x158c2b58be501aa))) (q (q (w 0x3ae08485ca81ab 0x24c0b78f630899 0x225c075810999ea 0x21042b785cb0f0a) (w 0x126c30280c701aa 0x225c05e40c7893a 0x7043bf87850ea2 0xc3c76980350b96)) (q (w 0x85a06ac9211db6 0x225c0c080bd15a2 0x1e1418a873f0ea2 0x1c0c2e582990efe) (w 0x1fec3d7869d0d5e 0x10b401786390ff2 0xbfc183830f016e 0x31c06a826b1242)))) (q (q (q (w 0x384072801f0b32 0x126c24e80730016 0xbfc09a40738922 0x233c3c189250fea) (w 0x205c50387e10efa 0x34205ec5cb0016 0x1e0c30587f505fe 0x5043e540c78016)) (q (w 0x24344e28cbb0f66 0x1f8405e80c70f46 0x2f6039800b140e 0x10c52f813b07b9) (w 0x31e3688ac70087 0x13dc2b48889165a 0x181c10f89471982 0x23643be8943119e))) (q (q (w 0x3b943c387370efe 0x2c2e5877d119e 0x1dd2068c01f0b32 0x34400f800b0172) (w 0x2e62e5877d119e 0x2b1c02586d50c99 0x4d43e387f71c02 0x330417f8be51b82)) (q (w 0x1cfc005860b0c0e 0x2c4c3be88cf0f06 0x1dfc46c87870e6e 0x330408385708097) (w 0x20ac4678607043e 0x133c00f85990096 0x282025c0730efa 0x2f405c804b0016))))) (q (q (q (q (w 0x206a025c5cb00e6 0x1df2050c81d1472 0x31a05cc5cb1bee 0x236441486710816) (w 0x2a4c660821f1286 0x2dc46786070ad2 0x1dfc135860b05fe 0x1e1c39b877d119e)) (q (w 0x330402186d0816f 0x102c0c18043958e 0x2364135882b1e02 0x1e1c39b89430efe) (w 0x3a9c05b8841135a 0x7c2cc80a10172 0x233c039804b0016 0x3dc30540bd8efa))) (q (q (w 0x28405c8ea7016e 0x12c005801f0b32 0x2f43be88cf00e6 0x4d43f0404b8b96) (w 0xbfc005881b0fea 0x2a4c4a387830c16 0x3d3a050c77d119e 0x5c405bc7870e6e)) (q (w 0x23ac2b487050142 0x1dfc366801f0b32 0x1df4467821f0c0e 0x10346318d228143) (w 0x166400580a1103a 0x12c2538073003e 0x12e2e5877d119e 0x1b3421180ed1719)))) (q (q (q (w 0x12e025881480e7 0x28629189970991 0x2e6176865519c1 0x190c3bf873f0141) (w 0x84c32c40bd8f12 0x218c1a583450e0a 0x23a063c13901ea 0x1bec1ff404b8096)) (q (w 0x4ec35a810081a3 0x38665887e081ab 0x1f843fa849100bd 0x103446c807280bf) (w 0x1dfc51d84b280e7 0x129c34280730e66 0x39624888e10be2 0x3ce2075c4bb0095))) (q (q (w 0x1b4c16c81b70356 0x3de29b81fb05e6 0xfa4022865901a9 0x29b44ad83190636) (w 0x190c3fa8f290ee2 0x1df43c488cf10fa 0x204186828d0efe 0x442040c7e11036)) (q (w 0x1df424e88cf10fa 0x172c146824f1606 0xb9a06ac7e70ff2 0x35e45e441078b8a) (w 0x127432e81071882 0x257c46c887d0936 0x174c3bf877d02fe 0x18b2088c7dd051a))))))) (q (q (q (q (q (q (w 0x171412b82551cbe 0xd2409d80448233 0x1e24121887d0c86 0xa342e9887f0efa) (w 0x328c32c86b5092e 0x266a099c49d0936 0x5ac080871106da 0x5ac42f81e10336)) (q (w 0x225c32181730f8a 0x172c59587850f12 0x6dc01481e10266 0x1b440618bb11d16) (w 0x18e437b86590d6a 0x47408c849b093a 0x44429b84971946 0x20426884f901aa))) (q (q (w 0x1664075804b01ee 0x233c3ba800b003e 0x3dc2e5877f0efa 0x14d2040c01f0096) (w 0x1d5c4b3889d06da 0x259a06acb09132a 0xd12088cba10eb2 0x44208cc13905c2)) (q (w 0x5f408c80d5158e 0x200c138816514da 0x3ac42480f709a2 0x1e2446c887d0c86) (w 0xa342e9877f0efa 0x179c04088250fe2 0x13e400f85990016 0x6dc0cf40818096)))) (q (q (q (w 0x75401b80290352 0xbdc16a82d90646 0x6ac01940d58e2e 0x4f206ac1fb01aa) (w 0xa64088c9cb1e86 0x205c43581090f66 0x126c24b849d1946 0x257c44b88cf0c86)) (q (w 0x172c3c2877d0f12 0x2c3fa84bb1036 0x476025808101aa 0x5b2099c0c31d15) (w 0xd2409d87b902b2 0x4cc10a81ab0986 0x241c18d8dfb0ae2 0x233c32187831482))) (q (q (w 0x13e42e7877d0f12 0x6ac29b8132826b 0x1f443dc8159027b 0x1fe409a82970532) (w 0x35429b85990976 0x4d600f804b0102 0xd1405480f50c99 0xe409d8f43010e)) (q (w 0x42433a84c30f5e 0x3a7c32c865d0982 0x241c66089251946 0x1e1444b826b0c16) (w 0x1e1c33f877d119e 0xe63c4864304e2 0x19346648f431ecd 0x173c3bf88d9084a))))) (q (q (q (q (w 0x784043c6590cce 0x4cc0db81ab0052 0xc6c08c8319120e 0x1e2446786430072) (w 0x35429b85cf0efa 0x5ac4e18f2a8073 0x6ac2fb802904c2 0x14dc2608133036e)) (q (w 0x12c05184cf003e 0x12c0408039050e 0xe609a811d003e 0x20401c80d51d55) (w 0x59201cc8150096 0x20636186651af2 0x23642668f4d0849 0xb243608b8b0e7e))) (q (q (w 0x10446bc80cd19f6 0x1aa4326836d170e 0x196443586670d0a 0x1cd43d181190632) (w 0x78404086cf0db6 0x30c74581b70052 0x14dc27c849b093a 0x2ec081800b0132)) (q (w 0x1fcc0758071022a 0x205400f804b01ee 0xb040e540818072 0x1a1c35580ef022e) (w 0xc24589817d0c62 0x1cdc321816515c6 0x103c20886c30d7a 0x1e8c3d087a70f52)))) (q (q (q (w 0x13e4040860b159a 0x2ec081800b0132 0x1fcc0758071022a 0x205400f804b01ee) (w 0x6dc20f40718072 0x30c29b8bb11d16 0x12c03882870196 0x5b404f4071803e)) (q (w 0x2414014844b1f7a 0x3a2c26181b70982 0x14dc00480c31762 0xa7c2a140098976) (w 0xa40458fbd0136 0x2ec474581b713d6 0x1c7c00580990a6e 0x182c3d387370f46))) (q (q (w 0x12ec06a87f3060e 0x205400f804b00e2 0x2c004813d0072 0xe400f804b00e2) (w 0x1f0a01cc4910013 0xd409d8ce90552 0x259c3ac8271198e 0x2ff413180c702b6)) (q (w 0xdb402987370c86 0x25644fd87870f12 0x123c249828d0ba6 0xe441287f1081a) (w 0x13e42cc800b0bce 0x7c02582f30012 0x3846318096806b 0x2400584bb10f2)))))) (q (q (q (q (q (w 0x76a01cc0350096 0xb6424580fd02be 0x14c5fe8e2119d2 0x246414689fb0f86) (w 0xe441287f1081a 0x2c17986d3006a 0x2400f804b0a6e 0x1f7448488e0806b)) (q (w 0x2401a84d11006 0x1cc01d808c806b 0x1e84206818b0846 0xe63d186c30e26) (w 0xe4029828704c5 0x8ac199810d0846 0x11944f580bf11fa 0x1e9c38986cd0e6e))) (q (q (w 0x32c417987a30f42 0x2ec3f98491081a 0xd440a80990206 0x348a01ac0090016) (w 0x3842068c630616 0x12442e7877d119e 0x1f9a01cc4f90b32 0x17c1468c630976)) (q (w 0xe640a80390566 0x205404c80d30175 0x12c00580350072 0x39201ac009003e) (w 0xe62488d23139a 0x246449e83390f65 0xbfc3fa88fd017e 0x1b3424888e1139a)))) (q (q (q (w 0x17e3be88cf0efe 0x129c02f840d0071 0x2c2e7877d119e 0x7c02584f90b32) (w 0x172a01cc0350012 0xf8c0a8405f80be 0x181c072833d0ae2 0x103425388e1043e)) (q (w 0x1a8c07640718922 0x2e3449d84b1069e 0x192c211842108c6 0x1e9c38986cd0e6e) (w 0x103403887a30f42 0x17c2488e2b0922 0x13e400f85990016 0xe401a80090096))) (q (q (w 0x12941a789d0803f 0x192c2108463043e 0x1b344678d230e6e 0x1df43c3830b11b2) (w 0xe6248840d0efe 0x22a00fc01f1029 0x108c4f580530ede 0xbcc340870f0e62)) (q (w 0x103440a8491006a 0x24005801f0132 0x16c3378702806b 0xdac01e83d7072e) (w 0x2b1c5c6846313d6 0x1b3439b84230842 0x1e843d3818b0e26 0x1fcc4e684050f46))))) (q (q (q (q (w 0x124402584f9006a 0x7c04c840d102a 0x3dca004c0090016 0x1c2431988630cda) (w 0x364210810706d6 0x215c60086d10e6e 0x369c3bf878711b2 0x53c2e9840d003f)) (q (w 0x369a01ac81f0fd6 0xbcc5fe885f00a6 0xd40138c9902b6 0xf60058009142e) (w 0x12e2ed893b0cb9 0xf43ee80c1075e 0x1cfc3be8517133e 0x1e1c39b87850ed2))) (q (q (w 0x172c3bf8027081a 0x2c0048a17006a 0x1bf408386d0807b 0x4ac05f8469072e) (w 0x25641fd8bfd06d6 0x1fec4b682f300a6 0x1cdc366803d0fd2 0x9c06c840d0f0e)) (q (w 0xd42e5877f11b2 0xf60058009142e 0x310412b86310095 0x25641b583fb0a2e) (w 0x3a3c3f4405f881a 0x103401e893700be 0x1e143b4877f004e 0x172c3c387370efa)))) (q (q (q (w 0x2c0048a17006a 0xd62968160804f 0xf6004861b1f39 0x2c1427e821d07f1) (w 0x259c1fb897100fa 0x21f43a8873f018a 0x106c3c486430efa 0xa342e7877f0da2)) (q (w 0xb740088b0480bf 0x145429085fd0ca2 0x46436880c500be 0x1fd474980e3049e) (w 0x1af443e8643007a 0x1dfc3be87890e7e 0x2c3f0828d0b9e 0x285c30d85990c06))) (q (q (w 0x3f409540118012 0xbcc08d89111ca6 0xa3400f403d9b1a 0x7e20687dd0ba6) (w 0x184409c854f03cd 0x3643c3873710c6 0xdac12a86310e12 0x236436882570842)) (q (w 0xb0a02fca17081a 0xdac2a3862d0272 0x36421082570a46 0x1b4402f89370e6e) (w 0x1dfc3be878711b2 0x186c2cc801f0b96 0x440048a17081a 0x9c30d803d101a))))))))) (q (q (q (q (q (q (q (q (w 0x406d40118012 0x2400582f3064a 0xe4c0038e3a8003 0x24dc12b81f7071e) (w 0x267c3be8a171882 0x1e2e5877f0e7e 0x11840d28cdd00a1 0x3f0c2a889e3110a)) (q (w 0x1c26f81af1036 0x1b343a88769112e 0x172c3bf87850e7e 0x180c40e881f0fea) (w 0x197a003c013142e 0x25b40258147007e 0x7e3fe84c90182 0x2dc42181af09d1))) (q (q (w 0x71427f85570ace 0x65c316870510d6 0x24ec0fb83930722 0x9ac00f893704ae) (w 0x1d4439f877d0026 0x1e1c39b87850ed2 0x1dfc36888d901b2 0x1c2e58a17081a)) (q (w 0x1e40044007901a 0x40058009000e 0xfdc0b140078022 0x1674079401183fa) (w 0x4429483ab012a 0x64c24986590d1e 0x206c13682710112 0x92430b82ff0976)))) (q (q (q (w 0x1cfc14682f312ee 0x1e1444b87690efe 0x1e24321877d10fa 0x1e1c39b8a1707f6) (w 0x1c00e881f0b96 0x2c3f0800b0012 0x30842a480248023 0x20a41fd852b091a)) (q (w 0x166c06840139086 0x73402d83150cda 0x277c03b88c31676 0x103424681e51842) (w 0x156c027401f9286 0x20b41fd852b00ae 0x250c2648013003e 0x10841b5842301b2))) (q (q (w 0x296c2d34013881a 0x1f9c1fd8b131676 0x4c3f581950fc6 0x98c0ad82870976) (w 0x24ec1b5805317fa 0x1cdc06c84210846 0x1cfc46c88971286 0x1dfc3c2877d0f0e)) (q (w 0x285c20682f30b96 0x440048007003a 0x135c4c98ca88027 0xf5401d880b10de) (w 0x7e0298263050e 0x259c138855b0e99 0x7c3f587e700ae 0x98c0ad82871276))))) (q (q (q (q (w 0x190c211805317fa 0x236444b887d0e6e 0x1e1c3c4836d06d6 0xf543bf87850efa) (w 0xdc17f85cb12b2 0x10d425d869f0c2e 0xbcc4bb82490026 0x1c00e8a17081a)) (q (w 0x206a008c0110012 0xa3412780630976 0x285c40f87e10fea 0x3b403f4013803a) (w 0x93c08386870dfa 0x108c06c86cd0da2 0x103446c842106d6 0x83c3fe401f87f6))) (q (q (w 0x1cdc49d84f9003e 0x742e5877f0f0e 0x1f7c0048a17081a 0x24003800b0026) (w 0xd4c08740118022 0x12c423180c907fa 0x24dc2468c21127a 0xfec4a184df102e)) (q (w 0x3d0c16f802c8027 0x3a743d98e991232 0x21d40ad80e900d2 0x206c4b3855d0bea) (w 0x401425d80910046 0x1cdc32183fb0026 0x1e1c3c486cd0ed2 0x172c3bf87850efa)))) (q (q (q (w 0x180c005881f0fea 0x1c00e84f9142e 0x2e00880010012 0x19c259812f0031) (w 0x1e1c39b84e9105a 0x277c05380828027 0x20a42468c211816 0x4bc00c87ae803f)) (q (w 0x1fdc246892d014e 0x1e1c39b877d1286 0x10343bf88d90846 0x37c03b817a8033) (w 0x18b44358399114e 0x7c6f186d104ae 0x3644a186cd1276 0x2364210836b0846))) (q (q (w 0x64206893707f6 0x9ac07884bb0026 0x1e1444b87690002 0x1dfc3c387370efa) (w 0x1c00e80110b96 0x2c0048a17081a 0x3074073810a8027 0x1a414e8cbd0b22)) (q (w 0x14fc43a826304ce 0x12ec01185f50be6 0x108c0298013200a 0x10342e5877f11b2) (w 0x240038a170016 0x604780110002 0x2e64743815d1e21 0x262068ab6800f)))))) (q (q (q (q (q (w 0x2e0c7854d19e9 0x4624d856911b5 0xe1a009c5010efd 0x1df44a188cf0956) (w 0x7c405740198b9e 0x172a00fc89d098e 0x87c2b840138026 0x128462184a90956)) (q (w 0x8e4a188cf0826 0x1322012c30f1619 0x9e29985eb03de 0x402016c8ab0829) (w 0x44c1888f370d72 0x9c3c48643005a 0x1dfc5ee873f11d2 0x233c3c2889719ae))) (q (q (w 0x66c013c5cd0efa 0x2a540c089b28077 0x18e4381884f1c4a 0x211c2b6865d0d36) (w 0x6a4094403d8002 0xce0e38032807f 0x10fa025c5311441 0x4400404f8a66)) (q (w 0x14e00087d880a3 0xbf202bc0010a95 0x4418405b8002 0x18e000881280bf) (w 0x211a033c00110b9 0x442a40698002 0x1ce000882280e3 0x13203bc0010f81)))) (q (q (q (w 0x43f7404d8002 0x1f600080b280f3 0x1c6203fc001109d 0x470b40818002) (w 0x2260008e6a8107 0x3812045c0010249 0x4712408d8002 0x2560008dfc8123)) (q (w 0x3c8204bc0011a3d 0x410d40998002 0x27e00089c08137 0x412051c00102ed) (w 0x41af40a78002 0x2be00084d88153 0x1a42059c0011cad 0x433e40b78002))) (q (q (w 0x2fe00082b88177 0x165a060c0011239 0x476a40c38002 0x31e0008d60818b) (w 0x25a2064c00111bd 0x443b40cb8002 0x34600088b0819b 0x2b2069c001023d)) (q (w 0x229405340018002 0x71c01440a79a12 0x252402140ad8386 0x17c04a80b30102) (w 0x3092021ccf111b2 0xc6c20a40818646 0xa059c8e916ea 0x13405340d5895e))))) (q (q (q (q (w 0x200c2cc8026814f 0x16a06dc0d10ff2 0x24140ee8e4701f6 0x130426186f50246) (w 0x2f3441e805b853a 0x17343bf88e901b6 0x2c27140e18336 0x4ec79d84b28017)) (q (w 0x1ebc66b8bdd176e 0x358c47487f91006 0x233c3c387370016 0x1dfc3c288970efa) (w 0xf2070c0e10b9a 0x1d44135819b00b6 0xc6c3c288970efe 0x1442e6877d119e))) (q (q (w 0x44403b403d80ce 0xc6c435803d0016 0x233c321856d19ae 0x1e143be8789112e) (w 0x1a402880670b9a 0x358c06d400b81c2 0x2e2c44e403d8336 0x1abc344835101de)) (q (w 0xbc329804500ea 0x306c18d8cfb15c6 0x233c43e88e1120e 0x17343bf877d0d7a) (w 0x1e4045824f02fe 0xbe034805100ce 0x1f1c5a58aad0059 0x225c3fc87dd1006)))) (q (q (q (w 0x1cfc3be88cf0f0a 0x2ca016c5cd0efe 0x193a022c8e9168e 0xc6c1278aaf0936) (w 0x1f9c4c1804b16ea 0x225c4748b47008a 0x1df443e88cf0f0a 0xc4a022c5cd0efe)) (q (w 0x280c445862f07ce 0x93c0258b751696 0x21243f887db0ed6 0x225c474802d008a) (w 0x1cfc3be887d0f0a 0xbc01e85cd0efe 0x200a005c4350016 0x3cec1dd402d9ac6))) (q (q (w 0x225c66b856d0bd2 0x1cdc3be88cf0f0a 0x17a429885330f0e 0xb4017c77f11d2) (w 0x17343bf88e90a1e 0x4641388086805b 0xc6418d8cf10112 0x1df43c488cf0c86)) (q (w 0x14403380730b96 0x2e005802d00d2 0x1df446780950f05 0xb402880670b9a) (w 0x268c3fd400b8016 0x2e0ef800a805b 0x18a01ec0130f65 0x3ecc2e6400b8016))))))) (q (q (q (q (q (q (w 0x2e25d80630016 0x64448d8f871c95 0x25aa022c42d19ea 0x102c00c400b8016) (w 0x12e04a895e8033 0x172a005c00b00c5 0x23a42878eff005e 0x1e12017c5cb0efe)) (q (w 0xcc42e58a690b0e 0x63c67a842d02de 0x2c14c807700d2 0x19c044804b005e) (w 0x34622402f805e 0x20c03682870e4e 0x3cac44f84e3018e 0xa5c029400d8016))) (q (q (w 0x14614b87ca8097 0x2c14680af17ad 0x16c146807880b7 0xbe017805b8016) (w 0x382c04988f10089 0xa1c28d8f2b0346 0x350a022c02f0016 0x382c096853d016a)) (q (w 0x1b62758dc1123e 0x12c6c183350469 0x114005802f00da 0x1e41498076808b) (w 0x1d6042840280db 0x16e412384bb00ad 0x15e27580750b82 0x3e1c02b80831c41)))) (q (q (q (w 0x1644ae84bd097e 0x1f4108800b10c2 0x1142bf84d1005e 0x42404b402f8016) (w 0x12ec0164045805e 0x351a016c00b050e 0x23a444b88cf008a 0xc1c3bf87850efa)) (q (w 0xbc06888150b96 0x1dfc25d8f8e808b 0x11403180578b96 0xa6405f404580b6) (w 0x56c25d80a280b7 0x89400b81b500ae 0x370448f812d0662 0xbc143805b031a))) (q (q (w 0x5e005804500b2 0x2c00b800d10c1 0x12c14b89a6801b 0x15e14b87d4808b) (w 0x250c25582e50059 0x1df425488e9119e 0x360c2e5840b0efe 0x3402880570096)) (q (w 0xbc00b8235008a 0xbc02280ab0016 0x5c43082351e56 0x3e3c031400b8016) (w 0x2c00e85cb0efe 0x23a468980628017 0x2e00585cb0efe 0xc8c006c03f006d))))) (q (q (q (q (w 0x2f6400581fb05aa 0x5e00581fb0e2e 0x1444094402d8706 0x2c0fd8bd905b2) (w 0xfe0318383005f 0x2012022cbd9113d 0x19405280138026 0x25aa01fc063007e)) (q (w 0x1052025c861005e 0xb4025405185d6 0x61c1e5402d807e 0x33a416986df0916) (w 0x2c47782dd19ce 0x184022886100fa 0x12ec509403f807e 0x172c3bf88e9007e))) (q (q (w 0x4e052802d0026 0xb640d84a700a1 0xe0a009c01300c5 0x2e040318013003a) (w 0x57405680308027 0x210c299872a8063 0x4e0098062807f 0xb5403781c31f4d)) (q (w 0xcc0fd82f10052 0xa600580131a6e 0x210c2dd805b004d 0x20f40cd80130052) (w 0xa0437a86e4808b 0x130c05884c10246 0x1c1c2a24051853a 0x14c447782eb009e)))) (q (q (q (w 0x66c00980270f86 0x13e2e687870e6e 0x13c3f38cb11091 0x20f4005804500a2) (w 0x13e2e6877d119e 0x194400f86e906dd 0x27d43af80411e6e 0x14cc298839b093e)) (q (w 0x66c01d88330826 0x23a441e84f9083a 0x250c027877f0e7e 0x17343c288970efa) (w 0x8c424401f808a 0x13c00f80239052 0x20f427c85cd0efa 0x14402c401f808a))) (q (q (w 0x1ed201dc0130016 0xec29882991136 0x11441e8013003e 0x9e14c8026803f) (w 0xee005801d014d 0x25d4293883d003e 0x20438b800c803f 0x1e04412400d853a)) (q (w 0x1161cb805c8083 0x1c0c34486d106d6 0x307c1de80210c6e 0x7cc020840d1316) (w 0x2c15985e917ae 0x1dfc36688e911b2 0x106009803d0b96 0x9e41280271035)))))) (q (q (q (q (q (w 0x27fc01b83d50081 0x7c005829d0102 0x1eca01bc02f09f2 0x1f9a013c013004e) (w 0x1bcc12883df09ae 0x1944368836b0296 0x307c02a83bd008e 0x7cc2808bf91316)) (q (w 0x9c20685ed0bd2 0x236447486cd112e 0xdc707877f0f0a 0x66c0098599005e) (w 0x12e2020c435003e 0x182409d803f0b36 0xc3460f849d0936 0x4c05f85bb087a))) (q (q (w 0x23a42f4809b11d2 0x1df44678785112e 0x17343bf87870e6e 0xdc009804100b6) (w 0xc1f28044806f 0x1f9436887030d12 0x1e340108637000a 0x10842f48055077a)) (q (w 0x8c01e8c1f05d2 0xacc0048bf90bda 0x23a446c877d0016 0x1dfc3c288970d9a) (w 0x9c01780130b96 0xdc27c819b0b32 0x2df401f4003803e 0x332c2548c110032)))) (q (q (q (w 0x2f5c2dd80ff03e6 0x233c3c288970bd2 0x2364799840b0efa 0x2642e5877f11d2) (w 0xdc00180a900b6 0xe1c1801f0026 0x7c001801d01b9 0x2f8c1a780d4800b)) (q (w 0x8431b87030d12 0x1b345fc85e9077a 0xbac17488d911d2 0x172c5eb89590efe) (w 0x26206800b0566 0xc50b84f9000a 0x49c2dc40038706 0x35c55a8d7b00c2))) (q (q (w 0x13048038e47001e 0x1f400584c30162 0x23bc16e8122800b 0xc00980cf1e56) (w 0x16b2002c003000a 0x7ec17882d919d2 0x1ac015400f8066 0x17343c387371442)) (q (w 0x3c00180131e56 0x160058003000a 0x5e00180170095 0x7cc004802d1049) (w 0x233c00b8a2111de 0x1dfc3c2877d112e 0xc0098f2b0b9a 0x210a002c00509f2))))) (q (q (q (q (w 0x279c2d18ca30ac2 0x4c05f88150276 0x233c39b86431e56 0x1df43c3878911d2) (w 0x1400185cb0efe 0x3cac51040058026 0x1441e80030026 0x12414d8a20800b)) (q (w 0xec0024009907a 0xc009800b0012 0x7240184003800a 0x1667f84bf097a) (w 0x260058029001d 0x2a001c4bb0005 0xc5094005800a 0xe2e5877f11d2))) (q (q (w 0x1e1c39b84910199 0x4c03b82990b9a 0xc00e800f80ce 0x48407c40098012) (w 0x335c065856d1836 0x1cfc3a88897119e 0xc543bf87850efa 0xa6446985cd11b6)) (q (w 0xacc50b80670122 0x1fc00980770016 0x5e00180690012 0xa6403380910409) (w 0x66009800300ee 0x7e32c870510c5 0x2e409b8493091e 0xacc05d8f43017a)))) (q (q (q (w 0x1e1c39b819b0b32 0x225c4a687890c86 0x1dc14c85cd0f0a 0x1e4034807f0026) (w 0x2400b80190092 0x2812010c0030016 0x94c44b89430946 0x1e143be82510886)) (q (w 0x1dc20985d510ca 0x4022011c0030026 0x224c226809d1fe2 0x280c462854f06ee) (w 0x14c067889702f2 0x17c2e580210f0a 0x6402480790046 0x2c03480170532))) (q (q (w 0x2403f801300ee 0x1600280178006 0x6617f8dc1016d 0x3e001800f0009) (w 0x11341a282dd000d 0x3bac30b8b2305fe 0x17c44384bf097a 0x1e244a1864303ca)) (q (w 0x2ec03c8e0f0efa 0xa64007857d0092 0x2c0048017000a 0x16001801300ee) (w 0x32404a80b10509 0x5bc00d86a9042e 0x181c17f80b71726 0x158446a892b1252)))))))) (q (q (q (q (q (w 0x2c15980670186 0x1da43bf87510e7e 0x1df44678785112e 0x4c03b82990b9a) (w 0xe02003c06900e2 0x69444285db19ba 0x1fc03d80c1011a 0x1d44366873f083a)) (q (w 0x1e1444b87690efe 0x4c03b82990b9a 0x1c50b806900e2 0x1c01d8003000a) (w 0x12ec003c003000a 0x2dec00c809e8013 0x2403f807b018a 0x233c3c2876900ce))) (q (q (w 0x1dc14c85cd0efa 0xc00280710026 0x1345384009800e 0x2c00280070012) (w 0x1e0a283e0800b 0x66c00680b70201 0x193466386d48013 0x5cc595852d158e)) (q (w 0x1ad437b800900a6 0x196431c886b086a 0xa640058cd70086 0x225c3bf88d90e7e) (w 0x1e2432189430f0a 0x244c66084f90072 0x1cdc3be88cf0176 0x4c03b89c50f0e)))) (q (q (q (w 0xc033800500e6 0x2425d80688013 0x2714033803903f6 0x14039801300ee) (w 0x166400584f90006 0x37c1aa852c8013 0x34c061892b1622 0x12ec038806700d2)) (q (w 0x2f4432c86390dee 0x1da43bf88d91982 0x1c42b08785112e 0x27143be88cf0012) (w 0x14039801300ee 0x7a004c00300ce 0xa6405d8cc10022 0x1cfc4d587870e6e))) (q (q (w 0x2403f80250efe 0x1dc4e2877d119e 0x19c00280730026 0x1a006c5990006) (w 0x3240d089dd034a 0x1c405180c5011a 0x2403f8025001a 0x1cfc3a88769119e)) (q (w 0x27143bf87850efa 0x1dc00582b300ce 0x262a003c0130006 0x2ec00080a1006a) (w 0x1dfc42b88d90e7e 0x285c206807900fe 0x1b42e887890c86 0x2c003801d0092))))) (w 0xc03b800500e6 0x18026 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1974393),(1,1024121),(2,1745017),(3,2080889),(5,1523833),(9,1253497),(29,17114685561),(36,140203437547703),(56,16107143280),(57,14228095060),(59,10201563160),(60,12214829110),(61,16108044397),(63,15704490090),(70,1603413424443719748),(71,120),(81,131957099823140),(108,186923084324941),(152,12987768866575594233864),(471,15238798580670903394359),(814,217708537167902),(831,3514649),(923,3514721),(927,3416421),(936,3416427),(947,4464494916889773056025),(948,3481969),(1089,213859441066002),(1132,3416405),(1176,492747644837724536366595159594154544300050),(1291,2089050),(1557,2804202359321729925138),(1568,8120844338)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2440986 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x1d9a004c03b000d 0x4c432e400d881a 0x542d085550aae 0x220c61581e90c8e) (w 0xdac1d782531262 0x2346208079028e 0x1fc024807b0146 0x2c159800d0012)) (q (w 0x1df40008071081a 0x1e143b487510e7e 0x3643c387370cfe 0x1dc2e5877f11b2) (w 0xc00280730026 0x1dc14c8007142e 0x4780130006 0x0))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  intro h32 h36 h44 h46 h48 h50 h52 h58 h59 h61 h64 h89 h90 h100 h105 h111 h114 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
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
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2440986 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4088,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1097 70),Z2040,(R (R Z3209 u122 122) u125 125)⟩,⟨Z493,(R (R Z1371 u89 89) u123 123),Z2374,Z3439⟩,⟨(R u70 Z673 70),(R u32 Z1535 32),(R Z2724 u61 61),Z3668⟩,⟨(R Z919 u3 3),Z1783,Z2839,Z3860⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4120,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1132,(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R Z3313 u96 96) u112 112)⟩,⟨(R Z525 u67 67),(R u90 Z1405 90),Z2394,Z3509⟩,⟨(R u7 Z706 7),Z1571,(R u50 Z2759 50),Z3721⟩,⟨(R Z973 u52 52),Z1886,(R (R Z2881 u52 52) u64 64),Z3882⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4153,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u32 Z1181 32),(R (R Z2193 u44 44) u59 59),Z3337⟩,⟨Z583,Z1449,(R u121 (R u113 Z2531 113) 121),Z3574⟩,⟨Z792,(R u32 Z1601 32),Z2793,Z3778⟩,⟨Z1004,(R u70 Z1938 70),Z2910,Z4030⟩⟩,⟨⟨Z451,(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2287,Z3388⟩,⟨(R Z628 u69 69),(R u32 Z1484 32),(R u113 Z2633 113),Z3619⟩,⟨(R u50 Z858 50),(R u113 (R u65 Z1682 65) 113),Z2815,Z3825⟩,⟨Z1057,(R u7 Z1973 7),(R (R Z3100 u122 122) u123 123),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4104 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1103 70),(R (R (R Z2063 u72 72) u100 100) u112 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z501,(R u32 Z1380 32),(R Z2379 u112 112),Z3446⟩,⟨(R u70 Z679 70),(R u32 Z1539 32),(R u113 Z2733 113),Z3691⟩,⟨Z929,(R (R Z1795 u67 67) u100 100),Z2846,Z3864⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4126,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1148 71),Z2156,Z3317⟩,⟨(R Z550 u44 44),(R u90 Z1415 90),Z2399,Z3519⟩,⟨(R u71 Z723 71),Z1576,(R u50 Z2765 50),Z3735⟩,⟨Z981,(R Z1900 u69 69),Z2890,Z3886⟩⟩,⟨⟨⟨Z391,Z4157,Z391,Z391⟩,(R (R Z1210 u72 72) u96 96),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3352⟩,⟨Z599,(R Z1454 u61 61),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3579⟩,⟨(R u1 Z804 1),(R (R u32 Z1612 32) u64 64),(R Z2802 u114 114),Z3786⟩,⟨(R Z1025 u5 5),(R u70 Z1946 70),Z3052,(R (R Z4036 u36 36) u100 100)⟩⟩,⟨⟨(R u90 Z459 90),(R (R u90 Z1321 90) u122 122),(R (R Z2301 u46 46) u61 61),Z3413⟩,⟨Z633,(R u32 Z1496 32),Z2678,Z3635⟩,⟨(R u90 Z876 90),(R u50 Z1699 50),Z2820,Z3829⟩,⟨(R u6 Z1069 6),(R u7 Z1978 7),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z4072⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z4110 u36 36) u100 100),Z141,Z141⟩,(R u7 Z1116 7),(R u57 Z2074 57),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨Z507,Z1384,(R u48 Z2385 48),Z3489⟩,⟨(R u7 Z691 7),(R u32 Z1544 32),(R u113 Z2745 113),Z3708⟩,⟨Z939,Z1866,Z2853,Z3874⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4130,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1155 71),(R (R Z2167 u105 105) u122 122),Z3321⟩,⟨Z557,(R Z1426 u96 96),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3531⟩,⟨(R u48 Z746 48),(R Z1584 u96 96),(R u50 Z2770 50),Z3758⟩,⟨Z993,Z1905,Z2900,(R (R Z4020 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4161,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1231 57),Z2253,Z3375⟩,⟨Z612,Z1468,Z2613,Z3596⟩,⟨(R u65 Z824 65),(R u1 Z1649 1),Z2807,Z3803⟩,⟨Z1035,(R u70 Z1951 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4042⟩⟩,⟨⟨(R Z469 u66 66),(R Z1345 u59 59),(R (R Z2327 u105 105) u125 125),Z3422⟩,⟨(R u6 Z644 6),(R u90 Z1513 90),(R (R Z2694 u100 100) u114 114),Z3644⟩,⟨Z900,Z1724,Z2829,Z3835⟩,⟨(R u6 Z1076 6),(R u71 Z2000 71),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4076⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4114,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u7 Z1124 7),(R u57 Z2081 57),Z3291⟩,⟨Z516,(R u32 Z1394 32),(R u48 Z2389 48),Z3500⟩,⟨(R u7 Z700 7),Z1549,Z2755,Z3715⟩,⟨(R Z950 u67 67),(R Z1876 u5 5),Z2859,Z3878⟩⟩,⟨⟨⟨Z368,Z4136,Z368,Z368⟩,(R u32 Z1168 32),Z2183,Z3328⟩,⟨Z577,Z1433,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3550⟩,⟨(R u48 (R u32 Z755 32) 48),(R u32 Z1590 32),Z2782,Z3763⟩,⟨Z1000,(R u6 Z1918 6),Z2906,Z4026⟩⟩,⟨⟨⟨Z434,Z4165,Z434,Z434⟩,(R Z1237 u26 26),(R (R Z2271 u100 100) u112 112),Z3382⟩,⟨Z619,(R (R Z1479 u89 89) u125 125),(R (R Z2620 u49 49) u59 59),Z3615⟩,⟨(R u113 (R u65 Z837 65) 113),(R u65 Z1670 65),Z2811,Z3817⟩,⟨Z1045,(R u7 Z1965 7),Z3096,Z4046⟩⟩,⟨⟨Z480,Z1354,Z2362,Z3430⟩,⟨(R u70 Z664 70),(R u90 Z1525 90),Z2700,Z3661⟩,⟨Z907,Z1760,Z2835,Z3841⟩,⟨(R u70 Z1089 70),(R u48 Z2013 48),Z3204,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4089,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1099 70),(R (R (R Z2059 u72 72) u100 100) u112 112),Z3211⟩,⟨(R Z495 u3 3),(R (R Z1372 u89 89) u123 123),(R Z2376 u112 112),Z3441⟩,⟨(R u70 Z674 70),(R u32 Z1536 32),(R (R Z2725 u49 49) u61 61),Z3670⟩,⟨(R Z924 u3 3),Z1786,Z2840,Z3861⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4121,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1139 71),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R Z3314 u96 96) u112 112)⟩,⟨(R Z526 u67 67),Z1409,Z2395,Z3510⟩,⟨(R u71 Z714 71),Z1572,(R u50 Z2760 50),Z3722⟩,⟨(R Z976 u52 52),Z1889,(R Z2883 u64 64),Z3883⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4154,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1186 u8 8),(R (R Z2194 u44 44) u59 59),Z3339⟩,⟨Z586,(R Z1450 u61 61),(R u121 (R u113 Z2532 113) 121),Z3575⟩,⟨(R u1 Z795 1),(R (R u32 Z1609 32) u64 64),Z2794,Z3780⟩,⟨Z1013,(R u70 Z1940 70),Z2911,Z4031⟩⟩,⟨⟨(R u90 Z453 90),(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R Z2297 u46 46) u61 61),Z3390⟩,⟨(R Z630 u69 69),(R u32 Z1485 32),(R u113 Z2636 113),Z3620⟩,⟨(R (R Z866 u2 2) u26 26),(R u113 (R u65 Z1685 65) 113),Z2817,Z3826⟩,⟨(R u6 Z1060 6),(R u7 Z1974 7),(R (R Z3101 u122 122) u123 123),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4107 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1105,(R u57 Z2067 57),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z503,(R u32 Z1381 32),(R Z2381 u112 112),Z3452⟩,⟨Z682,(R u32 Z1540 32),(R u113 Z2738 113),Z3692⟩,⟨Z931,(R (R Z1796 u67 67) u100 100),Z2847,Z3866⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4127,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1150 71),Z2158,Z3318⟩,⟨(R Z552 u44 44),(R u90 Z1416 90),Z2401,Z3521⟩,⟨(R u71 Z726 71),Z1578,(R u50 Z2766 50),Z3739⟩,⟨Z988,(R Z1901 u69 69),Z2894,Z4015⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4158,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1213 u72 72) u96 96),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3353⟩,⟨(R Z601 u5 5),Z1456,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3589⟩,⟨(R u1 Z806 1),(R (R u32 Z1613 32) u64 64),(R Z2804 u114 114),Z3787⟩,⟨(R Z1027 u5 5),(R u70 Z1947 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4037⟩⟩,⟨⟨Z460,Z1322,Z2311,Z3415⟩,⟨(R u6 Z635 6),(R u32 Z1497 32),Z2680,Z3639⟩,⟨(R u90 Z882 90),(R u50 Z1701 50),Z2821,Z3830⟩,⟨(R u6 Z1071 6),(R u71 Z1988 71),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R Z4111 u36 36) u100 100),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u7 Z1118 7),(R u57 Z2076 57),(R (R Z3259 u123 123) u125 125)⟩,⟨Z510,Z1385,(R u48 Z2386 48),Z3491⟩,⟨(R u7 Z694 7),Z1545,(R Z2750 u125 125),Z3710⟩,⟨Z942,Z1869,Z2854,Z3875⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4131,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1156 71),(R (R Z2168 u105 105) u122 122),Z3323⟩,⟨Z562,Z1428,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3540⟩,⟨(R u48 (R u32 Z749 32) 48),(R Z1585 u96 96),(R u50 Z2771 50),Z3759⟩,⟨Z995,(R u6 Z1909 6),Z2902,Z4021⟩⟩,⟨⟨⟨Z421,Z4162,Z421,Z421⟩,(R u57 Z1232 57),Z2259,Z3376⟩,⟨Z613,(R (R Z1476 u89 89) u125 125),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3602⟩,⟨(R u113 (R u65 Z828 65) 113),(R u1 Z1653 1),Z2808,Z3805⟩,⟨Z1037,Z1952,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z4043⟩⟩,⟨⟨Z474,(R Z1346 u59 59),(R (R (R Z2328 u105 105) u111 111) u125 125),Z3424⟩,⟨(R u6 Z647 6),(R u90 Z1514 90),(R (R Z2696 u100 100) u114 114),Z3645⟩,⟨Z902,(R (R (R Z1742 u66 66) u100 100) u114 114),Z2830,Z3837⟩,⟨(R u6 Z1077 6),(R u71 Z2003 71),Z3198,(R (R Z4078 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4117,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1127 7),(R u57 Z2083 57),Z3292⟩,⟨Z519,Z1395,(R u48 Z2390 48),Z3501⟩,⟨(R u7 Z701 7),Z1550,Z2756,Z3716⟩,⟨Z951,Z1880,Z2862,Z3879⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4137,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1172 32),Z2185,Z3331⟩,⟨Z578,Z1434,(R u121 (R u113 Z2525 113) 121),Z3557⟩,⟨(R u48 (R u32 Z758 32) 48),(R u32 Z1592 32),Z2783,Z3764⟩,⟨Z1001,(R u6 Z1921 6),Z2907,Z4027⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z4166,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,(R u90 Z1307 90),(R (R Z2274 u100 100) u112 112),Z3384⟩,⟨Z622,(R (R Z1480 u89 89) u125 125),(R u113 Z2623 113),Z3616⟩,⟨Z845,(R u65 Z1673 65),Z2812,Z3821⟩,⟨Z1048,(R u7 Z1967 7),Z3097,Z4047⟩⟩,⟨⟨Z481,Z1356,Z2363,Z3433⟩,⟨(R u70 Z667 70),(R u90 Z1526 90),Z2703,Z3663⟩,⟨Z911,Z1763,Z2836,Z3854⟩,⟨(R u70 Z1091 70),(R u48 Z2019 48),(R (R Z3205 u122 122) u125 125),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4102 u36 36) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1100 70),(R (R Z2061 u72 72) u112 112),Z3231⟩,⟨(R Z496 u3 3),(R (R Z1374 u89 89) u123 123),(R Z2377 u112 112),Z3443⟩,⟨(R u70 Z676 70),(R u32 Z1537 32),(R (R Z2726 u49 49) u61 61),Z3689⟩,⟨Z926,Z1789,Z2841,Z3862⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4122,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1144 71),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z3315 u96 96) u112 112)⟩,⟨Z527,Z1410,Z2396,Z3512⟩,⟨(R u71 Z717 71),Z1573,Z2761,Z3724⟩,⟨(R Z977 u52 52),Z1892,(R (R Z2884 u52 52) u64 64),Z3884⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4155,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1196,(R (R Z2195 u44 44) u59 59),Z3341⟩,⟨Z590,(R Z1451 u61 61),(R (R u113 Z2537 113) u114 114),Z3577⟩,⟨(R u1 Z798 1),(R (R u32 Z1610 32) u64 64),(R Z2800 u114 114),Z3782⟩,⟨Z1019,(R u70 Z1941 70),(R u57 Z2928 57),Z4033⟩⟩,⟨⟨Z454,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R Z2299 u46 46) u61 61),Z3410⟩,⟨(R Z631 u69 69),Z1490,Z2639,Z3629⟩,⟨Z872,Z1693,Z2818,Z3827⟩,⟨(R u6 Z1063 6),(R u7 Z1976 7),(R (R Z3102 u122 122) u123 123),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4108 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1110,(R u57 Z2070 57),(R (R Z3236 u59 59) u64 64)⟩,⟨Z504,(R u32 Z1382 32),(R u48 Z2383 48),Z3456⟩,⟨Z686,(R u32 Z1541 32),(R u113 Z2739 113),Z3696⟩,⟨Z933,Z1852,Z2849,Z3868⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4128,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1152 71),(R (R Z2164 u105 105) u122 122),Z3319⟩,⟨Z555,(R u90 Z1417 90),Z2408,Z3522⟩,⟨(R u71 Z729 71),Z1579,Z2767,Z3756⟩,⟨Z990,(R Z1903 u69 69),Z2896,Z4017⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4159,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1214 u72 72) u96 96),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3372⟩,⟨(R Z602 u5 5),Z1457,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3591⟩,⟨(R u1 Z809 1),(R u1 Z1644 1),(R Z2805 u114 114),Z3789⟩,⟨Z1032,(R u70 Z1949 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4038⟩⟩,⟨⟨(R u90 Z463 90),Z1336,(R (R (R Z2323 u105 105) u111 111) u125 125),Z3417⟩,⟨(R u6 Z638 6),(R Z1506 u26 26),Z2682,Z3641⟩,⟨(R (R Z894 u66 66) u114 114),(R u50 Z1710 50),Z2823,Z3832⟩,⟨(R u6 Z1073 6),(R u71 Z1991 71),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R Z4112 u36 36) u100 100),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,(R u7 Z1120 7),(R u57 Z2078 57),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨Z512,(R u32 Z1392 32),(R u48 Z2387 48),Z3495⟩,⟨(R u7 Z695 7),Z1546,Z2753,Z3712⟩,⟨(R Z945 u67 67),(R Z1874 u5 5),Z2855,Z3876⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4134,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1158,Z2170,Z3325⟩,⟨Z563,Z1430,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3545⟩,⟨(R u32 Z751 32),(R u32 Z1588 32),Z2777,Z3760⟩,⟨Z998,(R u6 Z1912 6),Z2903,Z4022⟩⟩,⟨⟨⟨Z425,Z4163,Z425,Z425⟩,(R u57 Z1234 57),Z2265,Z3378⟩,⟨Z616,(R (R Z1477 u89 89) u125 125),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3613⟩,⟨(R u65 Z830 65),(R u1 Z1655 1),Z2809,Z3806⟩,⟨Z1039,Z1958,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4044⟩⟩,⟨⟨Z477,(R Z1347 u59 59),Z2360,Z3425⟩,⟨(R u6 Z650 6),Z1516,(R (R Z2697 u100 100) u114 114),Z3649⟩,⟨Z903,(R (R (R Z1743 u66 66) u100 100) u114 114),Z2831,Z3839⟩,⟨Z1079,(R Z2005 u111 111),Z3199,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4118,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1129 7),Z2117,Z3295⟩,⟨(R Z521 u67 67),(R u90 Z1403 90),(R u48 Z2392 48),Z3505⟩,⟨(R u7 Z703 7),Z1552,Z2757,Z3718⟩,⟨Z952,Z1881,Z2875,Z3880⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4138,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1174 32),Z2188,Z3333⟩,⟨Z579,Z1439,(R u121 (R u113 Z2528 113) 121),Z3559⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u32 Z1593 32),Z2787,Z3775⟩,⟨Z1002,(R u6 Z1924 6),Z2908,Z4028⟩⟩,⟨⟨⟨Z448,Z4167,Z448,Z448⟩,(R u90 Z1309 90),(R (R Z2275 u100 100) u112 112),Z3385⟩,⟨Z625,Z1481,(R u113 Z2624 113),Z3617⟩,⟨(R u50 Z849 50),(R u113 (R u65 Z1676 65) 113),Z2813,Z3823⟩,⟨(R Z1051 u69 69),(R u7 Z1968 7),Z3098,Z4063⟩⟩,⟨⟨Z484,Z1365,Z2365,Z3434⟩,⟨(R u70 Z668 70),(R Z1531 u96 96),(R (R Z2721 u49 49) u61 61),Z3665⟩,⟨Z913,(R (R Z1768 u3 3) u36 36),Z2837,Z3858⟩,⟨(R u70 Z1093 70),(R u48 Z2025 48),(R (R Z3206 u122 122) u125 125),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4103 u36 36) u100 100),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1102 70),(R (R (R Z2062 u72 72) u100 100) u112 112),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R Z500 u3 3),Z1375,(R Z2378 u112 112),Z3445⟩,⟨(R u70 Z677 70),(R u32 Z1538 32),(R u113 Z2732 113),Z3690⟩,⟨Z928,(R (R Z1794 u67 67) u100 100),Z2843,Z3863⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4123,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1146 71),Z2154,(R (R Z3316 u96 96) u112 112)⟩,⟨Z528,Z1411,Z2398,Z3517⟩,⟨(R u71 Z720 71),Z1575,(R u50 Z2764 50),Z3733⟩,⟨Z980,Z1895,(R (R Z2885 u52 52) u64 64),Z3885⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4156,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1202,Z2205,Z3351⟩,⟨Z596,(R Z1452 u61 61),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3578⟩,⟨(R u1 Z800 1),(R (R u32 Z1611 32) u64 64),(R Z2801 u114 114),Z3784⟩,⟨Z1022,(R u70 Z1944 70),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z4034⟩⟩,⟨⟨(R u90 Z457 90),(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R Z2300 u46 46) u61 61),Z3412⟩,⟨(R Z632 u69 69),Z1491,(R Z2645 u123 123),Z3632⟩,⟨(R u90 Z873 90),Z1698,Z2819,Z3828⟩,⟨(R u6 Z1067 6),(R u7 Z1977 7),Z3158,Z4071⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z4109 u36 36) u100 100),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1113 7),(R u57 Z2072 57),Z3246⟩,⟨Z506,Z1383,(R u48 Z2384 48),Z3488⟩,⟨(R u7 Z688 7),(R u32 Z1543 32),Z2742,Z3707⟩,⟨Z935,Z1860,Z2850,Z3873⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4129,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1153 71),(R (R Z2166 u105 105) u122 122),Z3320⟩,⟨Z556,Z1421,(R u48 Z2444 48),Z3524⟩,⟨Z739,(R Z1581 u96 96),Z2768,Z3757⟩,⟨Z992,(R Z1904 u69 69),Z2897,Z4018⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4160,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1229 57),Z2252,Z3373⟩,⟨Z607,Z1462,Z2594,Z3593⟩,⟨(R u65 Z821 65),(R u1 Z1647 1),Z2806,Z3801⟩,⟨Z1034,(R u70 Z1950 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4039⟩⟩,⟨⟨(R u90 Z466 90),(R Z1344 u59 59),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3420⟩,⟨(R u6 Z641 6),(R u90 Z1512 90),Z2691,Z3642⟩,⟨Z898,(R (R Z1715 u2 2) u36 36),Z2824,Z3833⟩,⟨(R u6 Z1074 6),(R u71 Z1997 71),(R (R (R Z3183 u46 46) u58 58) u61 61),Z4075⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4113,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u7 Z1122 7),(R u57 Z2080 57),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨Z513,(R u32 Z1393 32),(R u48 Z2388 48),Z3496⟩,⟨(R u7 Z697 7),Z1547,(R u50 Z2754 50),Z3713⟩,⟨(R Z947 u67 67),(R Z1875 u5 5),Z2857,Z3877⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4135,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1163,Z2181,Z3327⟩,⟨Z574,Z1431,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3547⟩,⟨(R u48 Z752 48),(R u32 Z1589 32),Z2781,Z3762⟩,⟨Z999,(R u6 Z1915 6),Z2905,Z4023⟩⟩,⟨⟨⟨Z428,Z4164,Z428,Z428⟩,(R u57 Z1235 57),(R (R Z2270 u100 100) u112 112),Z3380⟩,⟨Z618,(R Z1478 u125 125),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3614⟩,⟨(R u113 (R u65 Z834 65) 113),(R Z1661 u49 49),Z2810,Z3810⟩,⟨Z1041,(R u7 Z1962 7),Z3095,Z4045⟩⟩,⟨⟨Z478,Z1353,Z2361,Z3427⟩,⟨(R Z656 u46 46),Z1517,(R (R Z2699 u100 100) u114 114),Z3651⟩,⟨Z905,Z1746,Z2834,Z3840⟩,⟨(R u70 Z1086 70),Z2011,Z3200,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4119,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1130 7),Z2126,Z3301⟩,⟨(R Z522 u67 67),(R u90 Z1404 90),Z2393,Z3508⟩,⟨(R u7 Z704 7),Z1553,(R u50 Z2758 50),Z3719⟩,⟨Z957,Z1883,(R (R Z2880 u52 52) u64 64),Z3881⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4139,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u32 Z1178 32),(R (R Z2191 u44 44) u59 59),Z3335⟩,⟨Z580,Z1445,(R u121 (R u113 Z2529 113) 121),Z3572⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R u32 Z1599 32),Z2788,Z3776⟩,⟨Z1003,(R u70 Z1935 70),Z2909,Z4029⟩⟩,⟨⟨(R u90 Z450 90),(R u90 Z1312 90),Z2276,Z3386⟩,⟨(R Z627 u69 69),(R u32 Z1483 32),(R u113 Z2632 113),Z3618⟩,⟨(R u50 Z852 50),(R u65 Z1679 65),Z2814,Z3824⟩,⟨(R Z1053 u69 69),(R u7 Z1971 7),(R (R Z3099 u122 122) u123 123),(R (R Z4065 u36 36) u100 100)⟩⟩,⟨⟨Z490,(R (R Z1370 u89 89) u123 123),Z2372,Z3437⟩,⟨(R u70 Z670 70),Z1534,(R (R Z2722 u49 49) u61 61),Z3666⟩,⟨Z916,(R (R Z1769 u3 3) u36 36),Z2838,Z3859⟩,⟨(R u70 Z1095 70),(R (R Z2034 u8 8) u36 36),(R (R Z3207 u122 122) u125 125),Z4087⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
