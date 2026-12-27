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
private def s2462923 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 116561655005256) (lf 286725) (lf 286725)) (lf 7583703081) (lf 990910679573217476) (lf 3416479)) (node (lf 83418980840616371454885892) (lf 833265998702641304) (lf 139103053766869) (lf 3522871)) (node (lf 10537361557) (lf 4228259873) (lf 1117024664621465768) (lf 3375481)) (node (lf 126456052433063) (lf 15772278987) (lf 1153054011731804368) (lf 16643981329))) (node (node (node (lf 109961364504713) (lf 17047388244) (lf 109961364504713) (lf 109961364504713)) (lf 3959840787) (lf 118761685827734) (lf 3244303)) (node (lf 100615985504407) (lf 855787295844221098) (lf 14832836769) (lf 3490121)) (node (lf 6375596055) (lf 1613893) (lf 876621) (lf 1187845)) (node (lf 58827831877675) (lf 5436465223) (lf 3080313) (lf 136349643374616))) (node (node (node (lf 9961593105864873607174) (lf 136354877866086) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 846777897163571348) (lf 16711885001) (lf 3522847)) (node (lf 101715094462613) (lf 8389107741) (lf 15772475619) (lf 3539287)) (node (lf 2617548835) (lf 14430052551) (lf 61030076833839) (lf 1187847)) (node (lf 401453) (lf 62127843434569) (lf 141304224522429) (lf 102266661453876))) (node (node (lf 1712273) (lf 105015642742935) (lf 990912328639266970) (lf 3244331)) (node (lf 10404368998033204142098) (lf 4228341791) (lf 1071984270166999238) (lf 3539303)) (node (lf 1368103) (lf 128107668906183) (lf 140203773485263) (lf 12215001142)) (node (lf 7449468967) (lf 6107586579) (lf 17249067257) (lf 126456051843126)))) (node (node (node (node (lf 172037) (lf 128656283091016) (lf 172037) (lf 172037)) (lf 132503030833321) (lf 990909030104334484) (lf 3547567)) (node (lf 117110136348821) (lf 1531963) (lf 16980353237) (lf 3277117)) (node (lf 14832378013) (lf 175926021685280) (lf 1925227) (lf 3473785)) (node (lf 26940786647049) (lf 630859) (lf 1153054011328954544) (lf 2080785))) (node (node (node (lf 1286289) (lf 131955757547606) (lf 1286289) (lf 1286289)) (lf 102266796671155) (lf 119311441764505) (lf 3358995)) (node (lf 100066162573463) (lf 1548349) (lf 120960776274080) (lf 3178833)) (node (lf 10805829783) (lf 5704884293) (lf 1024113) (lf 12214255621)) (node (lf 10994736874783114616866) (lf 6375989323) (lf 141303956185305) (lf 100066832859176))) (node (node (node (lf 1433759) (lf 136355146301546) (lf 1433759) (lf 1433759)) (lf 1499191) (lf 1794139) (lf 3178789)) (node (lf 119309428007061) (lf 103916399665325) (lf 811045) (lf 3342685)) (node (lf 3422871587) (lf 127008023060679) (lf 132507192090855) (lf 14227767303)) (node (lf 11611234469) (lf 14027448521) (lf 16980345020) (lf 119858847760436))) (node (node (lf 1812127763) (lf 828762948696850582) (lf 68725718605909) (lf 3260721)) (node (lf 119857371906203) (lf 11732412989545260630046) (lf 1071983720075411622) (lf 3285391)) (node (lf 56628003282983) (lf 128107668971721) (lf 8855513644349823500462) (lf 13422960712)) (node (lf 11745452199) (lf 14698602707) (lf 17249050865) (lf 138550679928886)))) (node (node (node (node (lf 188423) (lf 17047289928) (lf 188423) (lf 188423)) (lf 3691421747) (lf 47834326425623) (lf 3178765)) (node (lf 1237015) (lf 11584834534455804051498) (lf 139103053717709) (lf 3408193)) (node (lf 1302559) (lf 1663173) (lf 130857655943338) (lf 3219847)) (node (lf 1333091880732491784) (lf 630853) (lf 203416228479026) (lf 102264782405656))) (node (node (node (lf 1679517) (lf 126458467762266) (lf 1679517) (lf 1679517)) (lf 29140480991253) (lf 119311441666201) (lf 3162391)) (node (lf 1253401) (lf 8389107771) (lf 1153042465383121056) (lf 3424597)) (node (lf 12819095703) (lf 116561924391109) (lf 1024077) (lf 14362001413)) (node (lf 129205167055019) (lf 7449862223) (lf 140754200363224) (lf 117659019165736))) (node (node (node (lf 1187857) (lf 138554572243056) (lf 1187857) (lf 1187857)) (lf 1396149973036711958) (lf 12765570287955625001034) (lf 3227943)) (node (lf 7969822186296669536392) (lf 139100906021021) (lf 1892455) (lf 3375461)) (node (lf 3020234789) (lf 1035945575865450695) (lf 140203907735783) (lf 15704342535)) (node (lf 12684992677) (lf 16174948553) (lf 17181958334) (lf 136351522422836))) (node (node (lf 29138736029715) (lf 136901614297269) (lf 68725718556749) (lf 3473717)) (node (lf 6241361947) (lf 140200551866543) (lf 136904835915977) (lf 3482023)) (node (lf 88858040197222780681601030) (lf 8560262142083443753096) (lf 1974385) (lf 14362484822)) (node (lf 16040452263) (lf 51132995624981) (lf 3187075) (lf 117660227125306)))) (node (node (node (node (lf 79790579942186610048679940) (lf 128657088397396) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3959873587) (lf 1540282755446259734) (lf 3293453)) (node (lf 47832447000599) (lf 105016045559979) (lf 52232909938719) (lf 3162439)) (node (lf 6375612447) (lf 1859783) (lf 8389533803) (lf 3539325)) (node (lf 8560118005452542083208) (lf 14832771277) (lf 15168323762) (lf 119856968712216))) (node (node (node (lf 385041) (lf 138553095848026) (lf 385041) (lf 385041)) (lf 1387137825643986964) (lf 14564368537) (lf 3490073)) (node (lf 1261025489527685140) (lf 4094074925) (lf 811043) (lf 3359063)) (node (lf 2214830105) (lf 56630687899719) (lf 62129856929895) (lf 16107044869)) (node (lf 3288703019) (lf 16040714443) (lf 1153058409375531192) (lf 131952670539816))) (node (node (node (lf 663569) (lf 17047715964) (lf 663569) (lf 663569)) (lf 101717107957911) (lf 12765570287405265141786) (lf 3457321)) (node (lf 50031738724379) (lf 1135011022429847708) (lf 1612345298024710182) (lf 3539301)) (node (lf 99517413531813) (lf 1477220814650114056) (lf 140203907735727) (lf 2080775)) (node (lf 7449485359) (lf 6107603027) (lf 141304359002361) (lf 109963377180726))) (node (node (lf 46731190542357) (lf 101716973658265) (lf 14832853205) (lf 3408183)) (node (lf 4093878293) (lf 860289795624386718) (lf 136905372803241) (lf 3473779)) (node (lf 127005338443943) (lf 14698520779) (lf 141303419363561) (lf 15704342545)) (node (lf 3288719401) (lf 1531274456545771540) (lf 3260675) (lf 131953878499386))))) (node (node (node (node (node (lf 286727) (lf 117661166649416) (lf 286727) (lf 286727)) (lf 91882494582086001678942224) (lf 8117540287063797563540) (lf 3449251)) (node (lf 99516339658901) (lf 1116994424628740264) (lf 139103053766861) (lf 3359035)) (node (lf 12684861595) (lf 4094042145) (lf 1080992019110232232) (lf 3408249)) (node (lf 1384489) (lf 129207314800843) (lf 1085498367650955440) (lf 16644186232))) (node (node (node (lf 109962438246537) (lf 119861129461846) (lf 109962438246537) (lf 109962438246537)) (lf 12282405043) (lf 118211594469526) (lf 3260687)) (node (lf 118208171548823) (lf 855787295844221082) (lf 17248788689) (lf 3162443)) (node (lf 6375858207) (lf 46734412161093) (lf 876589) (lf 10200743941)) (node (lf 58827831894059) (lf 6376005711) (lf 3080313) (lf 138548666662936))) (node (node (node (lf 1302673) (lf 138553901154406) (lf 1302673) (lf 1302673)) (lf 828761849185206420) (lf 14564270233) (lf 3178785)) (node (lf 119307280507029) (lf 68723570810925) (lf 1892579) (lf 3359067)) (node (lf 2885984291) (lf 15503794375) (lf 13503521126143666798638) (lf 12214255623)) (node (lf 368677) (lf 62127843418185) (lf 17181941980) (lf 109963242962996))) (node (node (lf 1543675923) (lf 7010591510958326464662) (lf 120410617757850) (lf 3260715)) (node (lf 120409073885339) (lf 4228309039) (lf 1071984270166999206) (lf 3391851)) (node (lf 30239321546787) (lf 128106595147913) (lf 140203773485231) (lf 12482723857)) (node (lf 7449600047) (lf 14430150867) (lf 17249067249) (lf 128655075131446)))) (node (node (node (node (lf 303109) (lf 131954818023496) (lf 303109) (lf 303109)) (lf 797232803100295312) (lf 990910679573102740) (lf 3383707)) (node (lf 98966516727957) (lf 33539064487979) (lf 14832803997) (lf 3309887)) (node (lf 12684861589) (lf 175926021586976) (lf 13355938164155175485482) (lf 3506553)) (node (lf 1333091880732508196) (lf 5436448837) (lf 811091) (lf 2080913))) (node (node (node (lf 1417361) (lf 136353804124246) (lf 1417361) (lf 1417361)) (lf 1482805) (lf 14564384969) (lf 3178773)) (node (lf 117658348617879) (lf 4094124085) (lf 140752254075040) (lf 3342673)) (node (lf 12819112095) (lf 14295834821) (lf 925773) (lf 12482723845)) (node (lf 102816082665643) (lf 7449731147) (lf 141303956185273) (lf 102265856147496))) (node (node (node (lf 1695903) (lf 138554169589866) (lf 1695903) (lf 1695903)) (lf 30239992635415) (lf 52233044189211) (lf 3227941)) (node (lf 101715631349897) (lf 103916399665309) (lf 6644342821) (lf 3277151)) (node (lf 1351717) (lf 14430101703) (lf 140203907735787) (lf 14362001415)) (node (lf 12684992683) (lf 16174948559) (lf 141304358887615) (lf 126455917625396))) (node (node (lf 3422773267) (lf 855784546461073558) (lf 51133398294557) (lf 3375413)) (node (lf 2214830107) (lf 105015911309487) (lf 136905372803303) (lf 3309935)) (node (lf 56628540153895) (lf 128107132035209) (lf 9372026984762365821102) (lf 14227767313)) (node (lf 12819226795) (lf 1761491) (lf 17249018097) (lf 17047142454)))) (node (node (node (node (lf 319495) (lf 117661971955796) (lf 319495) (lf 319495)) (lf 3959857203) (lf 1540282755446358086) (lf 3195149)) (node (lf 47830433718291) (lf 11584834534455804051482) (lf 139103053717661) (lf 3440961)) (node (lf 2214846491) (lf 1859781) (lf 129207784521898) (lf 3391869)) (node (lf 128104447402149) (lf 761933) (lf 1859795) (lf 109961363914776))) (node (node (node (lf 1679533) (lf 128657491050586) (lf 1679533) (lf 1679533)) (lf 33538661720085) (lf 136903762043033) (lf 3277079)) (node (lf 18143619768341) (lf 33539064504349) (lf 1859683) (lf 3473749)) (node (lf 855771900802187414) (lf 1630279) (lf 1024045) (lf 14630469637)) (node (lf 102266259734699) (lf 14027448519) (lf 140754200363192) (lf 119858042454056))) (node (node (node (lf 139273) (lf 17047617648) (lf 139273) (lf 139273)) (lf 1396146124410372118) (lf 104575551798932480008470554) (lf 3309863)) (node (lf 7969822190145161576584) (lf 139100905971885) (lf 61029808136231) (lf 3391845)) (node (lf 3557105701) (lf 1646665) (lf 132507192058063) (lf 16107044871)) (node (lf 846773498580123812) (lf 8855378520966094717072) (lf 140754603065534) (lf 138550545711156))) (node (node (lf 46730922074131) (lf 101717107875993) (lf 68725718556701) (lf 3506485)) (node (lf 2214830101) (lf 140200551866527) (lf 136904835915945) (lf 3359091)) (node (lf 88859811084653856798556166) (lf 1663051) (lf 7584211025) (lf 14630920282)) (node (lf 16040583343) (lf 46734814781461) (lf 3195139) (lf 119859250413626)))) (node (node (node (node (lf 79791760605864921497911300) (lf 131955623329876) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3691405347) (lf 118761685926086) (lf 3326221)) (node (lf 47832446984211) (lf 105016045559963) (lf 1576312102153994270) (lf 3227975)) (node (lf 2080595991) (lf 1728715) (lf 7584178253) (lf 3383707)) (node (lf 8560118009301034123400) (lf 14832738501) (lf 2039929) (lf 126454038577176))) (node (node (node (lf 647185) (lf 17047437402) (lf 647185) (lf 647185)) (lf 1387141674136010772) (lf 136903762026697) (lf 3522841)) (node (lf 1261021641035644936) (lf 4094074909) (lf 7181492323) (lf 3408215)) (node (lf 10625473221738958618640) (lf 56630687948871) (lf 62129856897103) (lf 16643981317)) (node (lf 3020251173) (lf 16040714439) (lf 2072701) (lf 138549740404776))) (node (node (lf 1187977) (lf 105015777091751) (lf 120960977617098) (lf 3506473)) (node (lf 50031738740763) (lf 1564735) (lf 1612349146650951718) (lf 3359079)) (node (lf 11544101029) (lf 1477224663142154248) (lf 140203773485287) (lf 10201735192)) (node (lf 3154468903) (lf 5704933395) (lf 141304359002353) (lf 116560447045686))) (node (node (lf 46732801155093) (lf 136901614280873) (lf 14832853197) (lf 3424567)) (node (lf 6241361941) (lf 1144019321196232862) (lf 132506789159081) (lf 3506547)) (node (lf 127005875314855) (lf 15772262603) (lf 132507192074449) (lf 15704662122)) (node (lf 7583703087) (lf 1531270608053633044) (lf 3293443) (lf 136351925076026))))) (node (node (node (node (node (lf 1161947396767268868) (lf 119860189937736) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 132503030849709) (lf 990910679573217428) (lf 3482023)) (node (lf 117108525703317) (lf 1116994424628641944) (lf 139103053766813) (lf 3391803)) (node (lf 14832345243) (lf 1441185969645944864) (lf 1117020816129196200) (lf 3424633)) (node (lf 26940786663461) (lf 15772377291) (lf 1153054011731607728) (lf 16912449553))) (node (node (node (lf 368669) (lf 126458199326806) (lf 368669) (lf 368669)) (lf 12550840499) (lf 14564384981) (lf 3293455)) (node (lf 118209782161559) (lf 846779546229620890) (lf 17248788641) (lf 3244363)) (node (lf 86441664369572614550798358) (lf 5167980613) (lf 8389484621) (lf 11274616837)) (node (lf 58827831861283) (lf 7449747535) (lf 3080313) (lf 17046896664))) (node (node (node (lf 1433745) (lf 17047535718) (lf 1433745) (lf 1433745)) (lf 846776247694688404) (lf 16711884953) (lf 3211553)) (node (lf 101715631349911) (lf 68723570810909) (lf 1925347) (lf 3391835)) (node (lf 3422855203) (lf 118211393167559) (lf 13503521126143398363182) (lf 12482723847)) (node (lf 499757) (lf 12396576851988690042896) (lf 17181941948) (lf 116560312827956))) (node (node (lf 1812111379) (lf 855785096552530086) (lf 1810525) (lf 3309867)) (node (lf 120409073901723) (lf 4228309023) (lf 1044962122311188646) (lf 3342701)) (node (lf 56627600613411) (lf 128107132035269) (lf 140203773452495) (lf 12483436602)) (node (lf 11879702699) (lf 14698586323) (lf 141304224751857) (lf 131953610063926)))) (node (node (node (node (lf 565253) (lf 136352864600136) (lf 565253) (lf 565253)) (lf 1080961229026328720) (lf 1761367) (lf 3178761)) (node (lf 116558702772373) (lf 33539064487963) (lf 16980353229) (lf 3350935)) (node (lf 14832345237) (lf 175925887369248) (lf 130857656139978) (lf 3539321)) (node (lf 1333088032240467976) (lf 6241787981) (lf 811059) (lf 98966247473176))) (node (node (node (lf 1679505) (lf 138552827412566) (lf 1679505) (lf 1679505)) (lf 33538661834789) (lf 16711885015) (lf 3227925)) (node (lf 117659959230615) (lf 4094124077) (lf 140752254009504) (lf 3375445)) (node (lf 10671579287) (lf 14295867589) (lf 925741) (lf 13422362629)) (node (lf 129204361732267) (lf 6375989319) (lf 141303956054201) (lf 109962437656616))) (node (node (node (lf 1695919) (lf 17047568490) (lf 1695919) (lf 1695919)) (lf 34638307581975) (lf 51133398278171) (lf 3162407)) (node (lf 6789122479188201341064) (lf 139100906021045) (lf 565285) (lf 3318163)) (node (lf 2751766563) (lf 15503909063) (lf 132507192090831) (lf 14630469639)) (node (lf 11879686309) (lf 14027432137) (lf 17181958382) (lf 128654940913716))) (node (node (lf 82814444134824463330082835) (lf 101717107974313) (lf 68725718605901) (lf 3391797)) (node (lf 1946378261) (lf 105015911309471) (lf 132506789404873) (lf 3342703)) (node (lf 56628540137507) (lf 7969930299079227113608) (lf 9372026984762097385646) (lf 14228267092)) (node (lf 16040452267) (lf 1794259) (lf 1157564759124410608) (lf 109963645616186)))) (node (node (node (node (lf 581639) (lf 119860995244116) (lf 581639) (lf 581639)) (lf 3557187619) (lf 1540282755446358038) (lf 3244301)) (node (lf 30238650343447) (lf 11584825526706189451290) (lf 9298154428528259072156) (lf 3522881)) (node (lf 2214846487) (lf 1663175) (lf 1071985919098699946) (lf 3416479)) (node (lf 101716705222793) (lf 13758980293) (lf 1859763) (lf 116558433779736))) (node (node (node (lf 112161730035856) (lf 131956025983066) (lf 112161730035856) (lf 112161730035856)) (lf 1387141674136125476) (lf 14564368585) (lf 3408153)) (node (lf 18143619768329) (lf 68723570860085) (lf 843875) (lf 3490133)) (node (lf 1318945) (lf 47834058006599) (lf 13429788193594112835628) (lf 15435874309)) (node (lf 128654538801323) (lf 16040730831) (lf 140754200232120) (lf 126455112319016))) (node (node (node (lf 270353) (lf 138555109113976) (lf 270353) (lf 270353)) (lf 1396149973036613654) (lf 12765570287955625000986) (lf 3375401)) (node (lf 7969822190145161560200) (lf 139100905971869) (lf 1612349146651181126) (lf 3424613)) (node (lf 3557138469) (lf 40136939708425) (lf 132507192058031) (lf 16643981319)) (node (lf 3288719403) (lf 1728595) (lf 140754603065534) (lf 17047126068))) (node (node (lf 46732801122323) (lf 136901614297257) (lf 12839352759550854397980) (lf 3522869)) (node (lf 4093911069) (lf 140200551833775) (lf 128108608430249) (lf 3391859)) (node (lf 88859811120685952352403462) (lf 1486237360290627659) (lf 7584210993) (lf 15435874321)) (node (lf 8781505959783715651750) (lf 51132995510293) (lf 3219847) (lf 126456320278586)))) (node (node (node (node (lf 110512261243017) (lf 136353669906516) (lf 110512261243017) (lf 110512261243017)) (lf 3691405331) (lf 118761685926038) (lf 3162383)) (node (lf 47832447049751) (lf 103916399648923) (lf 14832836817) (lf 3408201)) (node (lf 6375596059) (lf 1859787) (lf 7584178221) (lf 57349)) (node (lf 8560118009301034107016) (lf 990906280989769924) (lf 3080313) (lf 128653061865496))) (node (node (node (lf 385055) (lf 128658296356966) (lf 385055) (lf 385055)) (lf 103916265447603) (lf 119311307448473) (lf 3162395)) (node (lf 1261025489527685128) (lf 8389107765) (lf 6913024035) (lf 3473751)) (node (lf 10805829785) (lf 12027664488512367419398) (lf 62129856897071) (lf 16912449541)) (node (lf 368683) (lf 1071971074416656582) (lf 8389369917) (lf 17047027752))) (node (node (lf 1319057) (lf 105015777091735) (lf 120960977617050) (lf 3522857)) (node (lf 50031738707987) (lf 4228341815) (lf 131407277777095) (lf 3408231)) (node (lf 12080971941) (lf 1477224663142137864) (lf 131407411994831) (lf 11275477032)) (node (lf 4228243499) (lf 6107619411) (lf 17249067261) (lf 117659958689846))) (node (node (lf 46732801187861) (lf 136901614280857) (lf 16980353243) (lf 3473719)) (node (lf 6241624093) (lf 1144019320927797406) (lf 136904835670185) (lf 3539315)) (node (lf 100067236446375) (lf 129207314784459) (lf 141303419314385) (lf 16107044881)) (node (lf 3288703017) (lf 1531274456545656852) (lf 3326211) (lf 138550948364346))))) (node (node (node (node (node (lf 73733) (lf 126457259802696) (lf 73733) (lf 73733)) (lf 132503030849705) (lf 972894631594852500) (lf 3514795)) (node (lf 117110136316053) (lf 1116994424494424216) (lf 14832804045) (lf 3440955)) (node (lf 10805813397) (lf 175926021685296) (lf 1117024664621220008) (lf 3449251)) (node (lf 22542605918217) (lf 1679437) (lf 9445818464106941382832) (lf 16912621692))) (node (node (node (lf 9887797121271134814212) (lf 128657222615126) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12550856883) (lf 136903762043093) (lf 3326223)) (node (lf 118209782210711) (lf 855786745484361882) (lf 140752254075088) (lf 3342667)) (node (lf 10805829787) (lf 5704851525) (lf 8389484589) (lf 12080021509)) (node (lf 10994520702001000833058) (lf 5302214727) (lf 3080313) (lf 98967321215016))) (node (node (node (lf 1695889) (lf 131957099724906) (lf 1695889) (lf 1695889)) (lf 846777897163456660) (lf 136903761928345) (lf 3277089)) (node (lf 101715631349909) (lf 95509714816837451367415836) (lf 811077) (lf 3277149)) (node (lf 2886000675) (lf 127007486189767) (lf 13503516619794991923246) (lf 13422362631)) (node (lf 11879686315) (lf 12396716465226540220432) (lf 140754468700348) (lf 117659824472116))) (node (node (lf 3422724115) (lf 855785096552530070) (lf 51133398294605) (lf 3244337)) (node (lf 102265185861787) (lf 34638576148511) (lf 1071984270166769830) (lf 3162479)) (node (lf 30239724216359) (lf 128107668906181) (lf 140203773452463) (lf 13422362641)) (node (lf 12819243183) (lf 1745107) (lf 17249050873) (lf 136351656640566)))) (node (node (node (node (lf 73735) (lf 138551887888456) (lf 73735) (lf 73735)) (lf 1466419) (lf 52232641470535) (lf 3227913)) (node (lf 116560313417877) (lf 94902964506261946789871642) (lf 16980353181) (lf 3375425)) (node (lf 14832607389) (lf 1630405) (lf 130857656139946) (lf 3187075)) (node (lf 1333091880732508168) (lf 663629) (lf 679987) (lf 100065759117336))) (node (node (node (lf 1417373) (lf 17047404630) (lf 1417373) (lf 1417373)) (lf 33538661834773) (lf 14564384921) (lf 3277077)) (node (lf 117659959279767) (lf 4094124061) (lf 140751985574048) (lf 3391829)) (node (lf 12819095707) (lf 117111747322053) (lf 8389533741) (lf 14227767301)) (node (lf 129205167038635) (lf 7449731143) (lf 136904835801273) (lf 116559507521576))) (node (node (node (lf 113261375897744) (lf 136355548954736) (lf 113261375897744) (lf 113261375897744)) (lf 1396149973036711974) (lf 51133398212635) (lf 3211559)) (node (lf 7969714099905612644488) (lf 139100906021037) (lf 195719646969892) (lf 3514795)) (node (lf 3557072931) (lf 127008023109831) (lf 132507192090799) (lf 15435874311)) (node (lf 12685025453) (lf 16174948557) (lf 140754603065534) (lf 131953475846196))) (node (node (lf 1220629) (lf 101717107974297) (lf 68725718605853) (lf 3424565)) (node (lf 4093878299) (lf 140200551866551) (lf 132506789404841) (lf 3457393)) (node (lf 56628540203047) (lf 8560262142083443769480) (lf 9372022478413690945710) (lf 14362001425)) (node (lf 12819226791) (lf 1744981) (lf 3162371) (lf 116560715481146)))) (node (node (node (node (lf 40134926082057) (lf 126458065109076) (lf 40134926082057) (lf 40134926082057)) (lf 3557187603) (lf 1540278906820018198) (lf 3260685)) (node (lf 47830836387863) (lf 11584834533905444192282) (lf 52232909938767) (lf 3547567)) (node (lf 4228128799) (lf 1728711) (lf 925803) (lf 3441021)) (node (lf 6789194545579406164104) (lf 14027432133) (lf 1728691) (lf 117657945423896))) (node (node (node (lf 253969) (lf 136354072559706) (lf 253969) (lf 253969)) (lf 1387141674136125460) (lf 16711885013) (lf 3473689)) (node (lf 18143619751945) (lf 68723570860077) (lf 876643) (lf 3539285)) (node (lf 2214846489) (lf 56630151028807) (lf 1957999) (lf 15704342533)) (node (lf 1417261) (lf 13893198023) (lf 136904768684216) (lf 128654135607336))) (node (node (node (lf 401425) (lf 17047683192) (lf 401425) (lf 401425)) (lf 11437260579116744491030) (lf 12765561280206010400794) (lf 3408169)) (node (lf 1269787) (lf 851282596235411612) (lf 1612349146651181094) (lf 3457381)) (node (lf 88253503491431971867082756) (lf 1477224663142154308) (lf 140203907735759) (lf 16912449543)) (node (lf 3288719399) (lf 5839167571) (lf 17114710206) (lf 102266795671606))) (node (node (lf 29139004497941) (lf 136901614297241) (lf 12839492372788972978204) (lf 3359031)) (node (lf 6241394717) (lf 140200551833759) (lf 136905372803273) (lf 3424627)) (node (lf 100617059377319) (lf 1486246156383649867) (lf 1657386792661942320) (lf 15436226662)) (node (lf 1450033) (lf 1531274456545771588) (lf 3227907) (lf 128655343566906)))) (node (node (node (node (lf 92369178460297) (lf 138552693194836) (lf 92369178460297) (lf 92369178460297)) (lf 3959840803) (lf 972895731106496662) (lf 3211535)) (node (lf 84023517438318590189256710) (lf 105015911276699) (lf 17248788697) (lf 3457353)) (node (lf 4228112407) (lf 1017928978064261316) (lf 1024107) (lf 139269)) (node (lf 1400875) (lf 1695823) (lf 3080313) (lf 131951596797976))) (node (node (node (lf 647199) (lf 131956831289446) (lf 647199) (lf 647199)) (lf 846777897163571364) (lf 136903762026649) (lf 3277083)) (node (lf 1261025489527668744) (lf 8389107757) (lf 7181459491) (lf 3490135)) (node (lf 725166411895472272) (lf 12027736550504854511622) (lf 61030076833871) (lf 2080773)) (node (lf 3288703013) (lf 1712209) (lf 208915598639164) (lf 100067638165556))) (node (node (lf 1450129) (lf 105015642841239) (lf 120960977551514) (lf 3162411)) (node (lf 10404224882845128286226) (lf 4228341807) (lf 131407277777063) (lf 3457383)) (node (lf 12081004709) (lf 128106595147973) (lf 131407411994799) (lf 12080783412)) (node (lf 4228243495) (lf 5839151123) (lf 141304358969585) (lf 119858981978166))) (node (node (lf 83417800140907063963435012) (lf 136901614182553) (lf 14832853149) (lf 3506487)) (node (lf 10805813403) (lf 4228358193) (lf 1117024664621465800) (lf 3252619)) (node (lf 126455515512999) (lf 14698537163) (lf 132506789224625) (lf 16107315312)) (node (lf 7583703085) (lf 121510599237781) (lf 3350935) (lf 17047175226))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c0242dc17b09c9 0x16442cf86f30e36 0x217e301871690bb 0x187a430c61f0081) (w 0x1402085f30e22 0x21960b6816f10c7 0x216a433c3490835 0xe0c22d485b8b2a)) (q (w 0x21ae380859c90d3 0x21be35c886d8c16 0x1c04438c71b0ced 0x17bc387861090e7) (w 0x21de0028875804e 0x17bc002487980fa 0x21f629c84d690f7 0x184e01385f50c25))) (q (q (w 0x120c01a487f8c3e 0x140aa88749103 0x221630586ac9107 0x221e30086af07f1) (w 0x8da444c4c10b31 0x1ae2445c6010cda 0x2641284885910a 0x223e30286d6911b)) (q (w 0x1b7a448c2f30bad 0x225633e88938de2 0x225e04e809b10c9 0x1b4c44cc7150e05) (w 0x155c2ed85cc9137 0x1b6c38d8654913b 0x227e2ef85cc8cab 0x22861dd81f3009d)))) (q (q (q (w 0x228e1f184270839 0x1784452c4450b69 0x22a619384ce914f 0x19ac455c71b0db5) (w 0x8440b5823909b2 0x84c15a8234915b 0x18fc3748662915f 0xd641d0835c8cc7)) (q (w 0x22ce2f585b09163 0x9c413448b589d6 0x1c45848b78446 0x226433648b1801a) (w 0x104a45cc5a31133 0x22ee1ee84970676 0x135234dc6ff0d35 0x22f619d84130762))) (q (q (w 0x22fe30287090b4d 0x181c35048c18d3e 0x231636984ce9187 0x164245fc8bf0cb1) (w 0x182c34148c7841e 0x194637f86508d07 0x1c7402081750c42 0x1c22000c71f0002)) (q (w 0x133a0bac69f0de2 0xcdc26a471d896a 0x226e44d85a28e3f 0x22ac38048c9899e) (w 0x223c33848cb89aa 0x12d411c84cf111f 0x233e13d85b6919b 0x19ca468c7150d5d))))) (q (q (q (q (w 0x235635a88d38d9e 0xfec36b86f10d65 0x231630088c491af 0xfec46cc6070d69) (w 0x88c136826891b7 0x1c54336823891bb 0x168246fc5a30e06 0x238e30088e18e06)) (q (w 0x182433a48e58d5e 0x239e23c845c8ceb 0x98e111826d04c5 0x239a474c8b90469) (w 0x21b433b48e787ca 0x1c45f818c91d7 0x107245fc7250016 0x1b72476c3e3084a))) (q (q (w 0x21c433548ef8c02 0x2316462865691e3 0x23ce21683eb0839 0x1c0c47ac7150e25) (w 0x23e62d385bf11ef 0x100247dc5510b9d 0x9b445f48fd865a 0x19ac38d86f2917f)) (q (w 0x181432c48ff8b22 0x240e15885be9203 0x1cd2482c3d707f5 0xd64392833902f6) (w 0x180432b869d031a 0x1cb41eb83fb0d5e 0x16d421b84410e5e 0x2400388b704e2)))) (q (q (q (w 0x2412483c00d0016 0xa8a484c00d0012 0x13ac0bf490b859a 0x243e27e88ce921b) (w 0x244630187050b3d 0x1c1c34949138d26 0x1c3c31e49158e0a 0x245e30187048c7b)) (q (w 0x1a3e33b871b0d1d 0x108248cc32f0801 0x13dc2d8491b8692 0x247e3678638923b) (w 0x1a74369c7150da5 0x248e19983589243 0xfec492c3d50839 0x24a638a866c924f))) (q (q (w 0x16c2495c2710b69 0x178439f492d89d6 0x23760bd88dc925f 0x1732498c34909c1) (w 0x1b4c32b49338aca 0x12d44628190926b 0x1c9439c87350402 0x16c413a84f709e2)) (q (w 0x3400580070b6a 0x22dc0b08906918b 0x89c17782a2920f 0x24e60bd84e2926f) (w 0xce449dc4b509b1 0x24fe25a84d4927b 0x1c7242fc85f0d61 0x19724a0c00d0016)))))) (q (q (q (q (q (w 0x1b6c49d465d8c12 0x249a435c86b0c16 0x16da493c00d0012 0x244479494384e2) (w 0x163c1fd49458e62 0x25264a08734928f 0x24a5c3e90839 0x6340c881f90672)) (q (w 0x1cb439288b106b2 0x2c2da88c504ea 0x1a7c32c8729001a 0x2405f86370c0a) (w 0x1b5c4a04001800e 0x19c427586050e6a 0xc0c100823b0e72 0x1cba181c00b0012))) (q (q (w 0x12c4232848907fa 0xd7415e83bf0e7a 0x19b435786a10476 0x195c32d86010c0e) (w 0x1cb439283030322 0x16d42d888c504ea 0x340058009000e 0x409a892b0e4e)) (q (w 0x171439e40018e52 0x19cc11d82a9057a 0x1c9c48486b50c0e 0x2421b872f120e) (w 0x24449780010016 0x251404c8729012e 0x23b4493872e8003 0x1042ff86268607)))) (q (q (q (w 0x189e49184228bff 0x9ac1338161117d 0xf54313872c8c6f 0x1a7c18183fb0856) (w 0x1c2430086050d5e 0x24003859f0e06 0xc0e476872f001a 0xc0a313c3d50845)) (q (w 0x439d87310122 0x2410888de8607 0x88c31b465b8016 0x1cf429487388c6f) (w 0x1352350c5dd0bc6 0x1cd625d87258672 0x119424489030e79 0x1a842e683b5095a))) (q (q (w 0xbbc17a872b009e 0x1712350c72105ee 0xaa415e873d0bba 0x1a8431b87270476) (w 0x242405f872f026a 0x19b435787130c72 0x1c0c38586010c0e 0x2c00480070b42)) (q (w 0x439d80910e7e 0x618180990e52 0x2292181c2010321 0x1c6c35c463784fa) (w 0x136432a818c8d43 0x22962a5889e8cab 0x1cc2458c16104d1 0x130427048bf9212))))) (q (q (q (q (w 0x181436b84ce918b 0x9f42da48df8d66 0x12cc0b084e2920f 0x249e28f87369247) (w 0x1a7a460c8c106b1 0x23941fd492f8de2 0x25161a384e09283 0x17524a6c443095d)) (q (w 0x121444045d58ab2 0x116c24280e69103 0x16224a7c3e908c6 0x10b4257495180c2) (w 0x254e02e80610ee2 0x200a4aac5550b0d 0x66a4abc441085a 0xf9422e495982f6))) (q (q (w 0x2576471871292b7 0x16fa4afc07b046d 0x23641fc4961857a 0x25962c4877e92c7) (w 0x104a4b1c9630e15 0x17c443d49678672 0xf5c03d83f890f7 0x25ae2ce878292d3)) (q (w 0x8d24b6c611004d 0x1dc24b7c2130556 0xaac1844971884a 0x21b643686da92e7) (w 0x1ec482497589ae 0xf6423e8772920b 0x25de232876d07ee 0x55c4bcc077046d)))) (q (q (q (w 0x17c43088649004e 0x163c1f080050bde 0x19263a0872100a2 0x1d944bdc2ef0ba1) (w 0x25f610882130ec2 0xb343b082190ec9 0x16444be875f04da 0x10a43b9875b0c92)) (q (w 0xce43b889770902 0x1b6c26b84d50282 0x12dc2d187010c16 0x1abc0c186f50cda) (w 0x192615487830ed2 0x19240cb816112e9 0x13ec3c185c50b86 0x1e1c29b856f09f2))) (q (q (w 0x148426685850b12 0x11c022851f0a46 0x12dc030805f00b6 0x11e268814b0ef6) (w 0xdd22b7c5e30f15 0x11a1bac50b0712 0x84412840478ade 0x1926172809d0a17)) (q (w 0xc9c336c4370ed9 0x25de28b877e92eb 0x202023c77b008e 0x2f42f881390c56) (w 0x17c2a885828103 0x26420b497d80c2 0x6fe0df830692ff 0x17ca43fc87f0081))))))) (q (q (q (q (q (q (w 0x1dc05c47118e22 0xd5405d49818272 0x13bc4bb4983882e 0x1dfc4be878a930b) (w 0x1ddc3bd89850a2e 0x17642e14047808e 0x11402182cd05f6 0x261610c859092fb)) (q (w 0x170a4c3c2cd0eca 0xc742cc49898bca 0x1cc03c88769317 0x26363a0872100a2) (w 0x25d44c7c4410ed1 0x264628f878692eb 0x18402f851712c9 0x16b63bd85ad0b5e))) (q (q (w 0x231c1fd806f0485 0x231a4b2c4b707ae 0xffc3b9824307ba 0x1e1c3bf89890902) (w 0x1dec25b851f0a2e 0xffe3bd89650eda 0x2624232898d07f9 0x148428b87870efe)) (q (w 0x109c3ad876d0a3e 0x16b41ff87710866 0x1abc0a5877b12ea 0x1d7c0a681510dea) (w 0xffe023875d02a6 0x25d61fe85211319 0x9424c4c4650959 0x5ac26c499390e6)))) (q (q (q (w 0x265e1908408932b 0x1dfc23285e90959 0x1da4193851712ea 0x1dec030805d0856) (w 0x25c43b686af0eb6 0x1d740a8814d0ee2 0x10bc3bd8991008e 0x261c3b049718ee2)) (q (w 0x326064826f048a 0x170a4bac2210b21 0x145c3bf89878bd2 0x1dec28f878708ca) (w 0x14844c683f89333 0x1e1c064875b1332 0xf5c463814b0a3e 0x1d7c4b8876d096e))) (q (q (w 0x1d740a8814d02a6 0x1dec35786f5008e 0x1da4221808c9333 0x26644b28243064e) (w 0xa43b683d7118e 0x1abc0a5877b096e 0x1d740a9875f0dea 0x21d24b2c971008e)) (q (w 0x5c05f80050272 0x1c8402884350ed2 0x21d60a681510e82 0x2ba4bac3df12e9) (w 0x21c12180cd0446 0x266602e805b0086 0x2644cdc2dd04a1 0x83c1118761133b))))) (q (q (q (q (w 0xd6c1c58874933f 0x10243ac01706b2 0x58430f818f03f2 0x142f982690bea) (w 0x2643b08875066a 0x2fc05d80ab022a 0x5c4cf824300de 0x1d944ba84350ed2)) (q (w 0x1c840288043059a 0x19dc0a684b70e82 0x1a7c32c87010c16 0x181c31c87090c0a) (w 0x26643ad85a30e16 0x52c0a9875f081a 0x1d7437a877b1322 0x25c41ff8783008e))) (q (q (w 0x61c05d41f992ca 0x1bc3b0809904a6 0x8fc123820f0446 0x181c33b863903f2) (w 0x168c380870b0c16 0x1d7c0a589990eb6 0x1034023875d02a6 0x25941ff878312e2)) (q (w 0x5c21a876883f3 0x25922fac0bb0be7 0x17ce023875d0be6 0x17c43088521004d) (w 0x17c609c80050bde 0x17d404985f3017e 0x1d04390805100de 0x25940a681510ef6)))) (q (q (q (w 0x168c38586070c72 0x1e0c4b880470eba 0x2042f745f387fe 0x94c00285f5030e) (w 0x231c3b083df0132 0x17cc122820f0446 0x1dec25b87410e42 0x1d7c0a686f50296)) (q (w 0x19dc4b283ef02a6 0x181c31c87010c16 0x11c3ae85a30e16 0x2061ff878312e2) (w 0x61c240899706b1 0x94412787870822 0xf7416e851f0ee6 0x165c11288c70eca))) (q (q (w 0x9143b08769041e 0x1d6c043826f087a 0x52c3bd84b70102 0x25940a9875f0dea) (w 0x1a7c380860b0cee 0x7e42d187090c0a 0x1e0c4b880470eba 0x614183408187fe)) (q (w 0x163c3b282dd049e 0xaa40a580c9059a 0x26441378761047a 0x19dc0a9875f096e) (w 0x180c34987010c16 0x1dda064c5a30e0a 0x14dc2a8818789ae 0x1e2c3bf85db0b9e)))))) (q (q (q (q (q (w 0xc3416d8201030a 0x1442f8423d8612 0x25d411e87410e42 0x147c3c382cd0eca) (w 0x1b6c0a68151096e 0x180c34987010c16 0x1d7c15485a30e0a 0x204064875b02a6)) (q (w 0xffc3c1897103f2 0x1dec37a80470eba 0x1dda040c8e3008f 0x13e4279877f10fa) (w 0x16c0cb819d02c2 0x86412840c980be 0x2ec00b898e833b 0x2042d6878283f3))) (q (q (w 0x267c2168770847b 0x94404880cd0eb6 0x83c111876105ba 0x52c02e805b0486) (w 0x2fc0c48304819b 0x804486877e8313 0x16cc0c480b5031e 0x58416d82fb0bb2)) (q (w 0xaa416c88b704ce 0x24404c823f0ec2 0xac01481f9133e 0x1dc40a580450086) (w 0x1d94066806f085a 0x137c0c340458eba 0x17042c285b30a6e 0xb644be877f02c2)))) (q (q (q (w 0x8fc28b88b704ce 0x1bcc4c288c70ec2 0xc9c1fd86ad0c16 0x30c3b6876907ae) (w 0x1143ad843f088e 0x334037842d0ee2 0x17c01580290eca 0x1d740a9875f00c2)) (q (w 0xae25b814b0192 0x1e2a022c5eb0b09 0x2643b0826705de 0x11143ad81f90122) (w 0x90c037842d0ee2 0x54c3af802b044a 0x1e0c11e80c90eba 0x19e434886dd0102))) (q (q (w 0x11c30086350cae 0xae3bd84b70296 0x8ea023c6090d29 0x176c2e140819172) (w 0x32623e85c68187 0xfe2066c3d710b9 0x9ec2d9418787ae 0x7e644d88a88313)) (q (w 0xfda11ec5370b99 0x1db419383ff87ae 0x119422084370ed2 0x181435985a90b86) (w 0x22a433644118dae 0x145c3bf84f70ed2 0xac3bd84b70822 0xfda015c77b1322))))) (q (q (q (q (w 0x21bc20a4411864e 0x16b604c841489bf 0x1c022f8c8e5030d 0xc9c3b445f38d42) (w 0x137e1eb84de8beb 0xfda301c1530475 0xce41938413110a 0x1c5437a460587ae)) (q (w 0x18264c286078d76 0x182e30586f30b21 0x1b3c33f461f8422 0xaac14946398d7e) (w 0x12d40b684d68cb3 0x19fe260850c8cdb 0x1ec34ac9630b45 0x8d444788a88d3f))) (q (q (w 0x1c1c33d46b382a6 0x1b5e47786f48cf7 0x8e243ac16b09ad 0x22ac356487d80f6) (w 0x1abc208488587ee 0x10cc48344118c02 0x226e19084068c03 0xa0e14180870509)) (q (w 0x1712142c06f1135 0x84411a489b8552 0x14e425d84d4918f 0x23be0a9823491c7) (w 0x1dfa486c08701a9 0x19d411a49638a52 0x1c662df81530e32 0x1dea4b2c4b51329)))) (q (q (q (w 0x15442a587770976 0x254602f895092e3 0x25824bec2b50b7d 0x147c3bd498f92ba) (w 0x265e2f189629323 0x12fc2c849998f0e 0x1a8c146800506ee 0x24dc38787650bde)) (q (w 0x16b401387610c22 0x7141d380d700d2 0x1d6c1c482a901de 0x10e42df845108aa) (w 0xb42328787092a 0x1d0402880290e42 0x1c5437a86c50e26 0x1ae420a84130e06))) (q (q (w 0x1dcc1ee87010e36 0xb6c44d830881df 0x1a4c3ad80b30ba2 0x1ae420a87050e0e) (w 0x17d2146c7010e36 0xfdc14683898886 0x3bc244876d030e 0x168438187150d5e)) (q (w 0x1dcc1ee849f08ca 0x232c2ce40ef8f16 0x25c43bb8339051b 0x105a25fc5370aa2) (w 0x12fc2c245ef8672 0x1da4030805f12c6 0x127c21a84890f0e 0x188402044bf8f16)))))))) (q (q (q (q (q (q (q (w 0x94444b824e8beb 0x93612684da8c23 0xe2604c83890eb5 0x1d94351c2cd0b89) (w 0x94410882190ebe 0xfdc2e882db0712 0x1c5438d86af0cee 0xf742d087030e02)) (q (w 0x1dea1c4c7730f16 0x15442ad877f0a2e 0xc1c0eb80408d73 0x263437f82ad0c42) (w 0x110c002875b0bee 0x25d426b8769043e 0x12d419383290b22 0x61c1fb86b90eee))) (q (q (w 0x1abc37a86df0d26 0x1c1438a86f10e0e 0x1c842d087030e12 0x1d9429b874100a2) (w 0x1674208870280a3 0xb6c17780508823 0xe243b085cd0ba2 0x1e2c25f876d092a)) (q (w 0x119407784970932 0xf7424f8029005a 0xce449f40518ee6 0x14dc35c877701df) (w 0x1c6c36d878b0b9a 0x1da419383f70d5a 0x1e0c21b84410eda 0x1dcc23283dd00a2)))) (q (q (q (w 0x23941fb4051893e 0x1ad446982368713 0x18861ec8410897f 0x10ac3c1876d0ed2) (w 0x1443b88953084a 0x1463b98465093e 0x12ba349c3e30835 0x1bc437746b58bba)) (q (w 0x14a42b7877e8d73 0x1e1c030805d095e 0x17843c5456f80a2 0x1c1644986bc8ddf) (w 0x176c389c5510b99 0x15be244856e8e43 0x15bc24a86b50f15 0x174014802d00a2))) (q (q (w 0xb623e802980c2 0xff2028c32706ad 0x14a43c34495864e 0x156c2e6456f805a) (w 0x1d064cc85cc8d6b 0x1dfc3a0854b1321 0x1da23a0c7870ade 0x944218858f0822)) (q (w 0x24402187610152 0x97c4c5894e8ebf 0x106c211875f05de 0x1b7c33b84d50666) (w 0x1c2438086f10e36 0xb6c29b89710b3a 0x1db42e885cd0eee 0x1d0424085db0e42))))) (q (q (q (q (w 0xa41f4804308ca 0x1a02021c56f0efe 0x23ac12a425f8d2e 0x19de23c80288adf) (w 0x10e3b880430f15 0x10c3c186ef12a5 0x1a0638386d48087 0x25443bf85190f0d)) (q (w 0xac24f802d0ef6 0x89c2cc402b8086 0xac37785b08dab 0xac27589768057) (w 0x178435a402b8ef6 0x1bc61c2850c8dbf 0x1c1c35847418982 0x1d042a489628d63))) (q (q (w 0xac014847d0f0e 0x1d7427c85868057 0x14a429b80170efe 0x1b6c34e84d506b2) (w 0x1ab4357871b0e2a 0x17c25a832707ee 0x1d6c3b4833900c2 0x1bbc25784450882)) (q (w 0x174232876d07ae 0x10c015877700c2 0xb401484790f0e 0xae46f83f68053) (w 0x1b9a357c2130469 0x181c20946db8e1e 0x1c3c30e46078b22 0x164436b84d48c3b)))) (q (q (q (w 0x1b9e10986d78672 0x20f23a0c9350319 0x117a3aec4b5096e 0x108a3afc45d0636) (w 0xbdc2e847718262 0x103402180c28ee7 0x84c10887d68eef 0x1dfe21685b08ef7)) (q (w 0x225e0a983270055 0x13c2e8813111e5 0x1ddc44f85570ab2 0x15642c347778bbe) (w 0xbc42e74587840e 0x24841ac48cb8ab2 0x1c6c379898491a7 0x1bd637a85908de7))) (q (q (w 0x93a46fc4f90311 0x23ce10c88e585ba 0x232490c2b10fed 0x24d6121823f0216) (w 0xd249bc5df0b61 0xd24a7c48d091e 0x2282249c4930922 0x5ec132495185da)) (q (w 0x1a66387869892a7 0x105a4b1c4b509ad 0xf7440a49718b16 0x25de294881a92eb) (w 0xa824b8c97109a9 0x5841294985844a 0x14dc2eb498b89ca 0x267e2ad85d69323)))))) (q (q (q (q (q (w 0x16e24d0c0990f29 0x20624d1c4fd088e 0x6c415049a58a2e 0x23161a488c4934f) (w 0x104a388c7110009 0x1b3430c49a987ba 0x3ec11b4619804e 0x26b626084e89357)) (q (w 0x26be0f181e1049d 0x25c24d8c2c50b7d 0x187402049718672 0x26ce0d782a08c3b) (w 0x1b8a4dac3dd1025 0x1c1c33746e38e2a 0x26de00e80d48cdf 0x14324dcc3e90835))) (q (q (w 0x71c10649bb8706 0x83602f820c937b 0x82a09fc05d027d 0x1841e9420b80be) (w 0x17e02f89bc87a7 0x6a03fc00900fd 0x1641e3401b800e 0x660038018878f)) (q (w 0xcfa1e2c0590789 0x5419e433f802a 0x5c60098170867b 0x55a0b9c01302e5) (w 0x15409d41578016 0x80e02b82028277 0x242a04fc011013d 0x9fc4d1490b844a)))) (q (q (q (w 0x26f629c87349347 0x12432c01310c9 0x17e400245f78bee 0x17ee2fd80048bf3) (w 0x9a002c5fd0009 0x185401345fd8c2e 0x9e30d80268c2b 0x10230bc6230081)) (q (w 0x18a403640418c4a 0x496320812480db 0x164230dc6f90b21 0x1bec2c846238dee) (w 0x164637e85908c4b 0x18ea314c6cf0d7d 0x1a5c092463b8d2e 0x190638d86c2824b))) (q (q (w 0x1a12036c71b00d9 0x1c5436246858e2a 0x1afe38a86f48d2f 0x18c2311c7070c45) (w 0x1c3c32646318e1e 0x197e387865e8c9b 0x18b2307c6ff0c1d 0x1bfc325462d8dfe)) (q (w 0x17de37f85f68c97 0x17e2334c6e90cd1 0x1ba42fe45f98dd2 0x185e37486168bfb) (w 0x1022fdc6cd0bf5 0x1a3400240418d9a 0x9e3468026800b 0x6200dc00f0035))))) (q (q (q (q (w 0x14c00d4019801e 0x6602980188037 0xc1a02fc1e500bd 0xb740b5824f0d1e) (w 0xe1418f41e58432 0x1a3e16e83068d1b 0x56a361c21311dd 0x1b16121824103a2)) (q (w 0x1002366c153115d 0x1f7a086c407021a 0x8a367c7990132 0x130c270402380b6) (w 0x1ba6262859880b7 0x15e428646f587ce 0x21144b287ea8def 0x147c42346f98f7a))) (q (q (w 0x213237ec5290df7 0x147c3f146ff8a3e 0x106604c84188e0f 0x93a0d6c1ad0a21) (w 0xaac361470f8432 0x1c5625a86be8d87 0xca41fb471b8e06 0x164433a86c292cb)) (q (w 0x84c35f49bf8426 0x79610081e49383 0x270e13b84470b69 0x1faa4e2c4f10b61) (w 0x37443b49c785ba 0x272e13b85b49393 0x12dc35f49cd887e 0x274645c86c2939f)))) (q (q (q (w 0x15da4e9c201060d 0x29413349d58402 0x5a40b2886293af 0x276e052841c93b3) (w 0x8e24eec3e30852 0x1b4c49484cf050a 0x16c24efc153050b 0x9c37249e1884e)) (q (w 0xf842fb45358a6a 0x278e1ed887a8dcb 0x133a4f2c8f10d85 0xfce11c858b07e6) (w 0x25924f3c54909c1 0x12042e149e988ce 0x27b600b835c93d7 0xacc4f7c07d046d))) (q (q (w 0xf5c20a49f18426 0x38433181a893e7 0x7640f0818a8cc7 0x27de06b845c93eb) (w 0x20ba4fcc333127d 0x13b449849fb87ae 0x27f619383589263 0x1f324ffc079017d)) (q (w 0xebc2094a01896e 0x2816449861a9407 0x281e1ed807507f1 0x25b2504c43313b5) (w 0x14cc4b64a0b8c7a 0x1c00080ba941b 0xf7c20a40018012 0x196c3944a0f80c6))))))) (q (q (q (q (q (q (w 0x11d42fe86c68cb7 0x46c03480e088eb 0xadc0de82908237 0xade0cf850e837b) (w 0x1b1e10982b312f1 0xace10982b31355 0x5ac2cf88730e1d 0x21ce080808a8e53)) (q (w 0x6a20c6c1530319 0xf641fb49798cbe 0xb7c17088629357 0x12f40b284d69423) (w 0x7640f0818e9427 0x219e215886683b3 0x37406c846710ed 0x1afa22cc45908a2))) (q (q (w 0x4420b4a158976 0x1842574a17802a 0xf8c2024a1980ba 0x10c2564a1b8912) (w 0xfea021c05d00c2 0x23541fd4a1d80de 0xf9423c8404943f 0x288e18784069443)) (q (w 0xc1a4fec01713f9 0x23643124a2583f6 0x50c0dd81a8944f 0x226644c82368377) (w 0x28ae03d8a298b42 0x1002516c3d908a9 0x15242714a2f8642 0x1c410b82369463)))) (q (q (q (w 0x5ec13a81989467 0x9440ef8252946b 0x28e609680a8946f 0x11a411b88d507f1) (w 0x9c413248d5856a 0x12e410a86be9477 0x279e26089e6947b 0x170a441c14f1105)) (q (w 0x163411a4a3f8912 0x76c0a381a69483 0x79615881e4834f 0x290e15181cb054d) (w 0x19e2522c1530f79 0x1b7426b488b9116 0x292635f8678948f 0xf5c03d84bf07f5))) (q (q (w 0xb4c16a80349497 0x218e19d886285ab 0x9521b8c4f706e1 0x97c0c780bd0602) (w 0x1af436089010c76 0x26419c801712fe 0x1c1426c40bd82d6 0x21c1204255882e)) (q (w 0x4fc09585d08603 0x293609782f88e0b 0x1f4527c32910ed 0x294e27e85b694a3) (w 0x25fa52ac2ab1495 0x1a3a52bc6250c52 0xaf4525468f8402 0x296e25c887694b3))))) (q (q (q (q (w 0x16d252ec2010315 0x29862198a5f84fe 0x22a411c858b143d 0x21ea50fc153064e) (w 0x15540be4a638972 0x1742532c4e109ca 0xbcc2e84a6785b6 0x1afc26383f694d3)) (q (w 0x15244984a6b91a2 0x29b61fa82389263 0x1022537c3dd10b9 0x6c42874a718902) (w 0x55415c823494e7 0x29de2ee85d094eb 0x61a53cc4310839 0x61a53dc0fd01f2))) (q (q (w 0x29ec18480f701e6 0x29f62ee85cc94f7 0x3d618580f5060d 0x25fa46ac07b11a9) (w 0xf6446a4a7f8672 0x2a0625b885c91ab 0x181a541c25f04a5 0x2a1619c8607896a)) (q (w 0x1022344c5fd0d11 0x17cc20b4a8787ca 0x19406f4a898b42 0x291e0b58a469517) (w 0x12fe03d84bf12d1 0x1742546c4f90501 0x247c4c14a8f8bc2 0x8dc33586730d42)))) (q (q (q (w 0x260e03d83d71496 0x8dc337871712c1 0x2a4e15e8a2a9523 0x2ba54ac4f30b6d) (w 0x11f42e141298252 0x25ca54cc5dd152f 0x2454184497385ba 0x178c2e649158b42)) (q (w 0x27be15d89ee9537 0xbf254ec7150cf1 0x7a42874a9f83e6 0x2a8e0d882a69543) (w 0x6fe15c81bf0469 0x2a961ec846907f1 0x299a553c4690b7d 0xb341224a678bc2))) (q (q (w 0x2aae2f185d29553 0x2ab61ac83a1078d 0x2abe10e83db0d7d 0xc1a31cc639082d) (w 0x12ba0ebc1df03ae 0xbbc2eb41df827e 0x294217894a9563 0x175c2bc85d09567)) (q (w 0x79e0f3820c8af3 0x836052842f083d 0x16ca20fc4f31469 0x15342864a358bd6) (w 0x176c2e84ab58706 0x10dc2f085b4956f 0x287c2c688a89573 0x7c45504a1f82a6)))))) (q (q (q (q (q (w 0x1dc11d417f82fe 0xf441b84077858a 0x7f40a8818a9543 0x2aee24c89f283fb) (w 0x49606d82e10249 0x8ea55dc0971575 0x16c215cc2b902aa 0x2afe2f38abd8882)) (q (w 0x235e19388d7143d 0x2ab600b8aad13d9 0x2b06260855f14e5 0xf5c46bc07b11ad) (w 0x2b1622089c49587 0x8e2563c4f71579 0x21da564c14f042a 0x135a0a8c151029a))) (q (q (w 0x1052565c16913ea 0x220a566c417075a 0x17742e148838652 0x13042ad84e8959f) (w 0x23a610888e895a3 0x261a569c1c90365 0x40c0734ad58912 0x2b6643689bc95af)) (q (w 0x12b2209c86f0825 0x21fa56dc06100ba 0x84412741ff83fe 0x181e108860695bb) (w 0x17da56fc4c91481 0x1fa2570caaf0436 0x138a472c7fd11ca 0x2b8e277817982f2)))) (q (q (q (w 0x129a572c4250d25 0x2172573c3d1086a 0xb3c2e24ae987b2 0x1002575c5c3129e) (w 0x1afa576c3e3084e 0x13cc4674aef8992 0x2bce2ff86ec95e3 0x2bd616482cb0069)) (q (w 0x16ca4c2c2cd1309 0x8e257bc4f904ea 0x101257cc4cf0b1a 0x8942cc4afb810e) (w 0x1afc33c888c95fb 0xa43778ada95ff 0x1bbe48187648053 0x17425685dd0f15))) (q (q (w 0xc1a016c02d00c2 0x1ec4a341c18382 0x17224a3ca2b0ecb 0xe1422d4a2b859a) (w 0x2666016899895b7 0x2c0e0218b018f16 0x280a181c0170605 0x1ec11d4a038762)) (q (w 0x174417786ee960b 0x263410d8a6a8ddf 0xfe42df8391038a 0xf5c468875b07ee) (w 0x119437787611606 0x23d4030805d095a 0x1e1c580878b0e06 0xa44b546ef805a))))) (q (q (q (q (w 0x1744c440298dde 0xf5c20846ef80c2 0x11143c184430ed2 0x1bbc02180291432) (w 0x10e1eb83888053 0x1fc09d8119141d 0xa64cc80288ddf 0x1e2a0ffc1fb03fd)) (q (w 0x11cc2df40298052 0x1db23b0c2c10eb7 0x17425680290cee 0x3ec23a402980c2) (w 0xaf4108823680bb 0x1e1c4cb802880c3 0x3dc1844029805a 0xa6014878a805b))) (q (q (w 0x1b5233bc52d12d9 0xca41c4476987d2 0xdc4187836e8edb 0xdc6108888c86df) (w 0x151a3c1c6bf0d75 0x844129478795e6 0x10f404389b68f17 0xb740ce496b84f2)) (q (w 0x26361f484229313 0x1b82163c689058d 0x9e412146899506 0x88c49a4997810e) (w 0x2941378268926b 0xbbc13249998446 0xaf446349b7844e 0x286610c8252941f)))) (q (q (q (w 0x13a31dc63b0d6d 0x25164a2804f8052 0x286a541c1e90365 0x15545714a1b884a) (w 0x235610988d495c7 0x218a4ecc01313b1 0x2c4414863802a 0x54600581509107)) (q (w 0x1162570c58d15c1 0x152c414445987b2 0x2bce28f8529104e 0x13a580c0a70839) (w 0x17842e641f183e2 0x2c1e09888a09607 0x15a2445c88b1119 0xaac3fe4b0983e6))) (q (q (w 0x2c362b185ce9617 0x2c2a587c5610b99 0xbd45864b0b85e6 0x2c460bb8264961b) (w 0x1f3a589c153118d 0x2c1c2e64b158a52 0x1fe258bc0290ba2 0x54c3d54b198a52)) (q (w 0x1f0410c87be9637 0x2c7e216841a963b 0x82a035c06b01bd 0xf4c25341c7838e) (w 0xa40ca801e8417 0xefc2c0419586de 0x2c8e27d85889643 0x2a2a592c5570b99))))))))) (q (q (q (q (q (q (q (q (w 0x2a2e22b8451023a 0x25b40eb814712f1 0xa441c980f10a32 0x240c297870f0526) (w 0x1a1447a82b10432 0x11c38088710e06 0xc941ab40f18e1a 0x1c6c2ce41478786)) (q (w 0xf0e10c8a80864b 0x4fa38dc219139d 0x4b40734107820e 0x273e2b385d692f3) (w 0xa424182d50b89 0x2ca60f581b2964f 0x6ca595c2dd0c21 0x2cb6289850d03da))) (q (q (w 0xa4243848b0069 0x2cc6216841c965f 0x93c0c582ff0469 0x1b64438865d0cea) (w 0x12d40a984cf0da2 0x1d0438e42ff82d6 0xa840f685d68e83 0xf8c0464b3385e2)) (q (w 0x25e259ac0a9083a 0x263422d8b37820a 0xee459cc3e908c6 0x139458384e29677) (w 0x2a2134c02904d2 0x2c1e20d84230862 0x2cf60e8810f05b1 0x108257ac02915e9)))) (q (q (q (w 0x173417988a10152 0x167a054c0290ba2 0xe641e940f181e2 0x17421ccc4ab095e) (w 0x40c0744b3f8bc6 0x13c59981ed054e 0x29c2eb841b0776 0xf8c11388ed084a)) (q (w 0x40e109885c81d3 0x2d061f18429080d 0x13b42a9834709cd 0xd6014803489cf) (w 0x82450c0291141 0xa400f40218052 0x22060148880803f 0x25424a7c029129d))) (q (q (w 0xa424949518052 0xb5601482d48927 0x702014c02915d5 0x17a401441c1838a) (w 0x8fc141824495d7 0x171416784928507 0xd25a1c5db0186 0xb461688b45859e)) (q (w 0x2b3a5a3c57d0955 0xb740784b498912 0x170c24882d481e3 0x13dc49b4b4b8b8a) (w 0xb3c4d94b4d8876 0x2d3e21386929367 0x7e13b8275003d 0x2a225a8c46908ad))))) (q (q (q (q (w 0xfac2114a8987ae 0x15942b3804e96a7 0x2d5e47b890296ab 0x2d6621c8b2f0809) (w 0x2c46111826d1621 0x240c149846513ed 0x88c136895293ef 0x192e325861496b7)) (q (w 0x11424ffc13913fd 0x29c5aa437386e6 0x13c1a58b5296ab 0x13d41a1885a96bb) (w 0x101c086808a8687 0x216e17b804e821b 0xbdc4504b5f85ea 0x10bc21085d10b9a))) (q (q (w 0x2d7c2e840a5814a 0x9842744b619266 0x172c1a684c316ba 0x2d4a130c2f505ee) (w 0x9842eb8b55069a 0xbdc2eb426196c2 0x36606c89c896a7 0xa4a4e4c0871681)) (q (w 0x1a2c1744b4181b2 0xd3c051804e85d3 0x91a345c41b083a 0x124c16a8b5d82b2) (w 0x272404384050736 0x10a457d4b638852 0x884305442987ce 0x25361e8894c96cb)))) (q (q (q (w 0xffc1fb83d91045 0x2aa61128aa896cf 0x135a5b4c2d30b89 0x2dae0b485418a82) (w 0x258a56dc3ed15b5 0x230c312486d90da 0x230e19c83d706ae 0x2db642184691061)) (q (w 0x21525b7c865049d 0x1f325b8c84f0a52 0x212a5b9c7cf0a2e 0x1bf45bac8510a2e) (w 0xd941b384a696ef 0x2dee16885c896f3 0x20a45bec517104d 0x2e0637f885896ff))) (q (q (w 0x2e0e41f83391015 0x1f4c17fc21105fd 0x2e1642187bb0fd2 0x1eda5c3c5e3094d) (w 0x133c28f87cd02a6 0xd9c1af841a9713 0x1fc41eb87ee86bf 0x206425d88169717)) (q (w 0x206c1eb8828971b 0x1f344de87c2971f 0x39a4dec7cb0f8e 0x14a44294b918202) (w 0x143a5cac8591727 0x214a5cbc1f303d6 0x21425ccc84d0a2e 0x212c421882d15b2)))))) (q (q (q (q (q (w 0xcc16c4b9b901e 0xe5c19842d98062 0xfb422d436586ca 0xa7c2cc4b9d8622) (w 0x2e7e188845a853f 0x1fe25d0c2790481 0x13a5d1c7f70a2e 0x10945d2c6930696)) (q (w 0x2c6e58d87c0974f 0xbe2121c2230485 0x84c32c4ba9809a 0x2eae05e87908cb3) (w 0x2eb6426851910a5 0x2262000c0010e45 0x1ffc3ea859f0426 0x226657a82448e47))) (q (q (w 0x2ebe082812f01cd 0x2ec65d783ed08c5 0x207c416804310a9 0x2e741888bb09767) (w 0x2ed6294884e9763 0x1eea5d7cbaf08c5 0x1fa442188550e52 0x9bc12147298ffa)) (q (w 0x2ee628c884e976f 0x2eee3f78b8b0711 0x1f3a5dec1f30b99 0x2643c849bd937a) (w 0xf5c4164bbf8fe2 0x11fc01a4bc1903e 0xfb41c28bae9787 0x2f1e098804e978b)))) (q (q (q (w 0x173244cc2251131 0x144a5e4c9b91142 0xa7c2314bcb835e 0x2ec4189831107da) (w 0x212428b884e853f 0x206a5bfcb7f0086 0x2dfe5bf89a5934a 0x24820aec22502b9)) (q (w 0x1ca2490c5bf0a3e 0x1ca63fe87e905ba 0x3425d8c1530fa5 0x2c7206ac0d50252) (w 0xb743f441298ef6 0x14142a4867e963b 0xad414a45058622 0x2f3e0ac823e979b))) (q (q (w 0x99413582730155 0x20fa5e8c04f02ee 0x25f43e74bd38a52 0x24143d1497d8ff2) (w 0x2f56416881f0fa6 0x144a5ebc2370f9d 0x1afa5ecc50d03da 0x8643f34bdb8432)) (q (w 0x250407d838897bb 0x2f8616e87da97bf 0x55a5f1c2dd0fc9 0x1ec4a041578c96) (w 0x1f644b387e08c97 0x2f9e2a585d297cb 0x1f843f18ad90fb9 0x6a256cc7d90fca))))) (q (q (q (q (w 0x77614a829303ba 0x1e7c3f28b8312fd 0x20942d6879a97d3 0x88c136823e8b5b) (w 0x27ee4fd882097d7 0x1ffa5d6cbad10b1 0x5d44f649c7938e 0x2fb621c8afa93db)) (q (w 0x2fbe15882bd0f81 0x16725f8c16b11e5 0xb743f04b5796ae 0x1ed436187ca97e7) (w 0x1ef40f287ea97eb 0x21643ff884510a6 0x2b6656c87e697ef 0x2f662868bd90ad9))) (q (q (w 0x21545fcc51f1091 0x2ec65d887ba97f7 0x1ef43ea82ff0fd5 0x13b4277850485ff) (w 0x2ff62ef88ca8a0b 0x1aca0fac17703e9 0xcb45a24bff857a 0xe4c2df432d8b92)) (q (w 0x2d1e5a384a8968b 0x74a600c4b71095 0x1e720aec29d02ba 0x209c3e688191586) (w 0x2d1a14ec8090f6e 0x11e45ce4ac3886e 0x201c5f887d8968f 0x2fc2601c7ed0f5a)))) (q (q (q (w 0x13c41984c05912a 0x174c2be83bc980f 0x2c743fe457d8aae 0x174424f89b8963b) (w 0x2eee5ab8bba9813 0x11fc01a8bcb1701 0x2e741cd83130622 0x2e0437b8bd89817)) (q (w 0x39c0258127095e 0xd9c1b283131816 0x11fc18884630662 0x2e741cd8b4707da) (w 0x178c2ea804e8def 0x3945e58b770afa 0xd418884630626 0xfb418786f708fe))) (q (q (w 0x15f614f8b9d0736 0x2ece5d98bbb16e1 0x39c09384af0bc6 0x11fc37b8c090afa) (w 0x119414f832108c6 0xd9c1b28311061e 0x2e741cd83ed0662 0x2a3c37b457d968e)) (q (w 0x2e7423e829f0afa 0xd45e58b768afb 0xc4c19884ed08fe 0x2e741cd857d0622) (w 0x13b45bf46f7968e 0x119423c83210662 0x118c0828979131a 0xe6c18783ed0622))))))) (q (q (q (q (q (q (w 0xd9c2f684ae968f 0x141423c83650662 0x4140738127168e 0x1bdc1f6831108c6) (w 0x11f42be8b9d0736 0x3942314105973a 0x2eca1b2c3ed009e 0xd9459c84790642)) (q (w 0x15e44e78b9d08ca 0x175c188856509ba 0xd9e14f857d020a 0xcc41f6835f16fd) (w 0x267c2bc83670902 0x119414f8321020a 0x4162be8b9d0736 0x2e741cd8479180d))) (q (q (w 0xd92082c57d020a 0x13a0d5c1ab0696 0x11e4200429f86fe 0xd7e18a84228697) (w 0x269a1b3c47b1785 0x153c539437f972e 0x12b41b484aa89bb 0x212c471885086d3)) (q (w 0x38c1bc80348a0b 0xde61f6845d08b6 0x174a2f6c341063d 0xce441646f78aae) (w 0x11e45f648e3901e 0xe2c1e349a787ca 0x17fc355835906b6 0xce4126897086b3)))) (q (q (q (w 0x108c1b0841c849b 0xf1e10886be8717 0x10824c3c47d130d 0x7240ad4a738122) (w 0xf9421a834a82b7 0xb16162875a8393 0x13621a5c37d0739 0x16fa1cec0150026)) (q (w 0x1c0c47a82c1005a 0x1a32016c70d008e 0xb542e4468d898a 0x15402b830a8eb7) (w 0x13141c285ec9673 0x2d1e08281c88bdb 0x8240d7815903a5 0x13741b241d38592))) (q (q (w 0x13762628385156a 0xfea55ac47915b5 0xe940284b7f8462 0xce41ad43a5875e) (w 0x14e02c80530ede 0x2e763f882130f8d 0x25025d9c2ab060d 0x69c1ba4bbb8462)) (q (w 0x15402b830c834f 0x24a41f986be9787 0x153c0d643f38da6 0x2f2e109860a835b) (w 0x231a0f5c1eb0545 0x215a151c4cf111e 0x13743ff49119222 0x21642328b811206))))) (q (q (q (q (w 0x216456d86fe89bb 0x1376488871709ba 0x13725ecc46515b5 0x2d9443d44dd930e) (w 0xf34253498793c6 0x1e4448187a296cb 0x9c3648476980f 0x302e11884ce9813)) (q (w 0x2e52606c52910b1 0x2c9c2e14c0f89ba 0xd2e1e6834a964f 0x30460e881cf032d) (w 0x120e24182d10b89 0x1842609c87312b5 0xd2c5bd4c1585ca 0xdb260bc47d020a))) (q (q (w 0x45409d43cd879a 0x1fac4b9899b1833 0x11dc021882f1566 0x184c01386450d92) (w 0x1c8c03a88830a56 0xaac4b789f114ea 0x2c460b87ff0426 0x1cfc3c485bb0892)) (q (w 0x24a40e488210eb2 0x11c38088710e06 0x1d6c3ea85a10e1a 0x214c23e81050696) (w 0x1ffc155872288ef 0x1e9460b807b0d93 0x20843ad87d508ee 0x11f408281c90696)))) (q (q (q (w 0x137442b8c0f09fe 0xd2c28b884c8697 0x220a1a5c4dd10a6 0x13341fd447780ea) (w 0x25b4564823913c6 0x152c54d44dd8a56 0x1a32559c34b0e47 0x178c1a5468d87da)) (q (w 0x305e2a585cc981f 0x118a60dc3f5099d 0x4c4097835f86be 0x15e42ac885a983b) (w 0xbd42e74c1f8b9a 0x15640274c218ab2 0x173460e8b251847 0x13a612c3e90ba2))) (q (q (w 0x17342bc8559025e 0x2484232875f164a 0x1674559870311ea 0x3ba613c34b181e) (w 0x203c4168c29847a 0x1c244498c271086 0xd2c6078c250b3a 0x1c1407f875e984f)) (q (w 0xf441b48b870886 0x25764ae89208e0b 0x1ca45c3cb25183d 0x13ec382846512ba) (w 0x303c559834b184e 0x1c1423e80c28e0b 0xf7c43240c38696 0x92c30547058d7e)))))) (q (q (q (q (q (w 0x308c2e6424b89b2 0x30c2bc82f3164a 0x13a061c34b181e 0x14c3b3495d964a) (w 0xbd44ae40538eea 0x305c5fc476785ee 0xd2c2f180c310aa 0x1cec45e86108eeb)) (q (w 0x1aec33c87810eaa 0x1fec10c86bf0dba 0x12d4415881d07ae 0xb6c61289eb1082) (w 0xd2c2ed87670fce 0xd2c2bc80c30eea 0x13c6078b248187 0xd2c06182f105e6))) (q (q (w 0x2e42061c34b0af2 0x1dd64ad8a87025e 0x2e424adc12b05f1 0x2a1c2568ab3824e) (w 0x39a256c47911ce 0x2652073c12701fe 0xce407fcbf1112a 0xf9423c8868950f)) (q (w 0x25f6294897c97f3 0x207c41689690fa5 0x234447a8c0712fa 0xd8c067859d0e06) (w 0x127c252838b048a 0x128c4bc8b91077a 0x21a4231802f08ca 0x165456981b30396)))) (q (q (q (w 0x13fc28685110b26 0xd2c2b0804d0096 0xbe0618bf90706 0x239c21a8b910805) (w 0x1bca026c3e508f2 0x207c41687e907ae 0xbc5bb41b38ffa 0x2d1c27f402f8186)) (q (w 0x2f6c3f2438b8186 0xac458c43bd971e 0x23d45ec84a38b7e 0x2ddc061859d0e06) (w 0x6743f445958186 0xb6c60e804f05ea 0x24426a85370bae 0x10ac4dc841d0666))) (q (q (w 0x1c24449884307d2 0x13a0cec70110e2 0x1842379cb5305ea 0xb6c37987e90432) (w 0x1e143ab873d0bae 0x1bce10c8b2a8c23 0x15a40818b110fa5 0xccc37987e90d1a)) (q (w 0x184429b85cb09aa 0x1ff43c287570e7a 0x22f41eb8843096a 0x15f40ce882d07ae) (w 0x1c0444988710d42 0xbc28084ff0e12 0xe2c40f87fd0186 0x165442184b50696))))) (q (q (q (q (w 0x2cec027402f8b3a 0x7cc1f48c1d1142 0xe2e1558a28833b 0x15f62e881f310b5) (w 0x17422e5c56116ed 0x49c0264611833a 0x11e44738b7906d2 0x49e0d98700809b)) (q (w 0x1c042e5857d0365 0x12d42e686110b3a 0xbc02685951086 0xbe061834b09fe) (w 0x4ea026c3bb1675 0x1242b441b38c8a 0xee418f43698096 0xee42b4431f8776))) (q (q (w 0x184613780aa8b2b 0x1704434c15917d5 0x12d406645c19102 0x25f625a87ca9103) (w 0xc240ea81130cc5 0x282c08d4113860e 0xbc54c834a8237 0x75617a85d6805f)) (q (w 0x264a331c04b1751 0xee422f499385ba 0x3242e88ad71612 0x177423e8a7d06d2) (w 0x209c446879c9373 0x1f945f887b89417 0xbc0618b709623 0x2cac53e834a9657)))) (q (q (q (w 0x2d1e32f81ba9677 0x11da5bcc5171091 0x67453b447780fa 0x25a20cecb3b0696) (w 0x33c36e87a111a2 0xd8c4bc80e709aa 0x1a34231833306c2 0x1f4429b808f070a)) (q (w 0x120440e848508ca 0x13fc4158105096a 0x2cac0ce88410186 0x67656d802f1676) (w 0x1afc19986dd09a9 0x1f9c1eb868d0432 0x2b6c24085c1103a 0x67459385ed1056))) (q (q (w 0x13fc28087fb020a 0x14dc42084b50186 0xfb4595802f1676 0x30c017884f16f2) (w 0x30e04c8252805f 0x67622d8b3708c5 0x30221a5c04d1611 0x15ec256436181f6)) (q (w 0xd2c2e843638b9a 0x2a1c3d7434b8b9a 0x300a240c8010fb6 0x1644449825f0e4a) (w 0x12045c544858c36 0x20b2240c48507ae 0x147c421448595e6 0x1c1c3f444ad907a)))))))) (q (q (q (q (q (q (q (w 0x1f5a280c21909ff 0x14043d587ed1756 0x121425684810b1e 0xbe409584af088a) (w 0x177c3ae84f909ee 0x2e1c2bd85590a6e 0x177c2e68c250ba2 0x177c0828363005e)) (q (w 0xc540ce4363805e 0x12061f4894b0836 0xd841fd4485885a 0x2b0c559840486c3) (w 0xf9423c88e7086e 0x23441b083fe8ab3 0xd8e1b18b8086c3 0x11e421b81050801))) (q (q (w 0x3fc3f5410587ca 0x17b611186e88b83 0x54c30586d11151 0xfb42f649798426) (w 0x295e10c8a56950f 0x272a50ec8d11439 0x84c3594ab3888a 0x1b72561c7b10f8e)) (q (w 0x10fc06a4285850a 0x170206ac08704fa 0xce425a87bd150e 0x25e43ea45c1905e) (w 0x208424289fb0b82 0x13dc40884f90f7a 0xd8c45284b50ffe 0x15660178559005e)))) (q (q (q (w 0x15641b188a51089 0x1bc1214363805e 0xef452342438296 0xbea2acc7b90fca) (w 0x22dc51d8131172e 0x17b42c9822302fe 0x5fe017836317ee 0x2c6425a85290ab1)) (q (w 0x178449585cd0a6e 0xbc281844102fe 0xd8c5c9417f86c6 0x25fc1de86ba8ab3) (w 0x2e3c5c1879f0fca 0xef629487f91052 0x17342b1856110b6 0x156454785e1114e))) (q (q (w 0x12d40bf84fd04f6 0x2e520bfc02f06c6 0x2ebc22d455986c6 0x173458483b907da) (w 0x15640178a8f0bc2 0xd820bfc36302fe 0x3bc36e852d0a56 0x21d21b0c3d7064e)) (q (w 0x24ac3f485c1980a 0x203c27e84410f76 0x17842e6853706c2 0x207c41684b510b2) (w 0x1ff439e878510a2 0xd8c017844902fe 0x2084193881082ff 0x2c3c0f9804e8bdb))))) (q (q (q (q (w 0x17441a585cd183a 0xd8c1a5c4810b52 0x5fc2ac83e9005e 0x11e421b840082ff) (w 0x4140bf448187ca 0x84c3ea417f805e 0x203c1b0882c8b53 0x1cf43c28851103e)) (q (w 0xef625a83bc92f3 0x28ee5868b0f10b5 0x1b9c3e74a478ba2 0x1fe44148b8f1016) (w 0x14dc29486e7896a 0x1f3a4bcc53712f2 0x1fe45c787b9137e 0x15f2543c529096a))) (q (q (w 0xd8c2f085cd0b96 0x2c0a593c559005e 0xd8c29486e70a6e 0x1b9e2ac802f02fe) (w 0x20b42f0823d06c1 0x1e14428881f101e 0xd8c22486e70e7a 0x2a1a373c559005e)) (q (w 0x2392543c02f09fa 0x1fa43e9816b13ca 0x13f454387fd0f76 0x4a41b1802f0dce) (w 0xba0bfc17f164e 0x2c5a1a5c3e90696 0xd2c0bf46e78bc2 0x12020bfc3630ab2)))) (q (q (q (w 0xd2e1f28479173e 0x2f4a0bfc17f005e 0x5fe0bf884306c6 0x2a5a1b1c51f1079) (w 0x5fc01785598bce 0x5fe25a89be805f 0x2c424dfca2707ed 0x1fe441f87cf13ca)) (q (w 0xc9c4df49e58f72 0x9fc2db4a27896a 0x232588c433150f 0x14dc590408d8202) (w 0x12d419380ef1186 0x8645248bf08203 0x19ac4fd860a9187 0x12d43d2807b046e))) (q (q (w 0xbc51a4b218562 0x2c861098b20946b 0xf5c502ca050201 0x2c9e25a87930f2e) (w 0x1e943f5833914ad 0x295e4fd8811105e 0x2c9e3c78219164d 0x208428f88a51031)) (q (w 0x2cde01785b09657 0x1b7444681010fb1 0xf5c25a86bf0cf2 0x2a3c45282db0a02) (w 0x12d452b85018bd6 0x17ac2208445164e 0x2bce579889e964f 0x11042228b2714ae)))))) (q (q (q (q (q (w 0x2c9e25a8b2b005e 0x17ac1e881950b11 0xbc49b8a57032b 0x32c1b74a57896a) (w 0xdbe2f583d1129a 0x1b741b781011805 0x9fc09486bf0cf2 0xbc1eb8a5704fa)) (q (w 0x40625a8b2b0bd6 0x2c9c0808af3105d 0x22942564101946a 0x4060808845095b) (w 0x9ec46889050f81 0x2f44bf87ab0d76 0x65252bc3270672 0x1e4452b87ed0882))) (q (q (w 0x6563f887f5005e 0x4a43d58bff0fd9 0x9f413f836f0f82 0x1f5c25a8195088a) (w 0xbc08087f51716 0x2a3a080ca351656 0x1f520cac5eb0ece 0x9dc59581951642)) (q (w 0x65651a810104e2 0x201c19084411541 0xf5c10988d71496 0x20943e587b50f36) (w 0x9c459582b1032a 0x40400f827704ea 0x2af43f6401f946a 0x1f043d5879111ae)))) (q (q (q (w 0x9d413b801f1716 0x17ac017810104e2 0x7e2428a351656 0x1e44080c8d70fd9) (w 0x17845c941958f56 0x110400f8b3706df 0x28d62f085b0890b 0x27924cec2191339)) (q (w 0x16e413f827d0a52 0x7c01783bd088a 0x11145434a57890a 0x295c2f083bd17ee) (w 0xef6242801f005e 0x173252bc2710b65 0xbc52b844912f2 0xef41b7801f1726))) (q (q (w 0x7c5e98485003e 0x110451a87fe877b 0x86415a8a4a890b 0xef42168b3692f3) (w 0x2c7a00fc01f06de 0xfa4216841d0dce 0x2c942be850086df 0x203c3d1836110a2)) (q (w 0x14dc2d88441088a 0xbc22485e10b9a 0x207c3c2873d0ffa 0x28121b0c01f1086) (w 0x21621dec3d7096a 0xd8600f882d06c2 0x7c1b0836f10b1 0xd8613f85b2803f))))) (q (q (q (q (w 0x204a1b7c07b1115 0x18f407045019342 0x8dc5e5866a8dcf 0x26862f28a969117) (w 0x2672502ca97003d 0x1f6a54bc2191492 0x2a864098795133a 0x1afa2d6c5ad0fc1)) (q (w 0x179c5024af38eba 0x14ec430401f803e 0x14f40eb84d6940b 0x2c9e5e28ada9643) (w 0x266a595c2131799 0xbbc074499b8422 0x2cde1f18b6281d3 0x137259dc4bb16d5))) (q (q (w 0x26c5b744dd8a5a 0x170a5b1c251013a 0x17a45b4cb69129e 0x2d461ec8b5096d7) (w 0xdba59bc279166d 0x179c51f436f8422 0x2de603e83f896df 0x17425c1c2e10cb1)) (q (w 0x4f42554b878ece 0x6dc43c4b978886 0x11941b383f9140e 0xd8627c836090f3) (w 0x2b0e40182ab1585 0x23c636188f117e1 0x1e922eac5df0ba9 0xbd42ea4b9f92be)))) (q (q (q (w 0x7960f287b08bab 0x14525d4c6dd1329 0x158c0d884c5070a 0x2ebe1c283649757) (w 0x111c543c4fd150d 0x120e24185c2978b 0x6d25e6c2010f79 0x2ac43f241b59486)) (q (w 0x2f662ef88de9487 0xfa420d831508b5 0x2ffe51c846297f3 0x30163f185170fc9) (w 0x2ffa529c27514a5 0xfa420d841d062a 0x303e28f87cc980f 0x2c420f5c1eb0549))) (q (q (w 0x2fc43f44b1189f2 0x66a60fc7fd0f76 0x21fa612c20702ee 0x309e39b87510ef2) (w 0xde2241c5e70905 0x12c5d74c2b86ce 0x8445484c2d8092 0x1a3418f83509523)) (q (w 0x2b6c23d83310a1a 0x2e041f684c5070a 0x8444af431f8906 0x30be33588c686a3) (w 0x111452f85030b61 0xc7e18f801e9863 0x16c2459c4f91165 0x2d941684c33893a))))))) (q (q (q (q (q (q (w 0x11042f3847d0b8e 0x2d962418b948b8f 0x171e18f85c71729 0x1f543d282bd06dd) (w 0x30d6410882f0fd6 0x247261bc12b095d 0xc7c22085c70bd6 0x2d9400f431f803e)) (q (w 0x2c7c18c87688b8f 0x5742cc476987d2 0x314257857f0632 0x118c0d58769180e) (w 0x2fe418a84f906ce 0x2c7c2f585b10b6a 0x171c1f4842d083a 0xd820aec31f003e))) (q (q (w 0xce430341ab8bd6 0xc7e13e88a68633 0xd8617982f1009d 0x17842e68a8f0b96) (w 0x25740ae801f0906 0x178454782f305e2 0x138200fc15d003e 0x13820aec3b9076e)) (q (w 0x1e921b3c4e503e2 0x20443ea87bd11ae 0xc541b3457f9042 0x116c22e80e50b8f) (w 0x1bc42af804e8b97 0x2dda303c01f185a 0x2c7a303c6070906 0x6bc28746f1869a)))) (q (q (q (w 0x4cc16d8c348ed3 0x6ac2508859015a 0x1664113817d0b62 0xd9c272855501ca) (w 0x120c57e85eb09c2 0x13ac1f685cb0de2 0x2552056c01f0c0e 0x17ac27582051866)) (q (w 0xd9418a80ac8267 0xfb461585cb0266 0x2b600f860709d6 0x2b45bb855d1375) (w 0x202a099c483003e 0x2e3c3cf87b911ae 0x1e92102c7cf1036 0x20bc3ea87eb06e2))) (q (q (w 0x154c1e5858086cb 0x2b409984eb0bd6 0x2b600f84c3003e 0x4ce0f481ed09c5) (w 0x15fa0dac1b5054d 0xbc44e741ed93f6 0x5760ae85c6854f 0x5e21b3c5e70b61)) (q (w 0x1a244ca41798abe 0x120e19c816b0132 0x10ec250c4fd0b61 0x157e5fa87f48877) (w 0x2f6241858f0179 0xd822e3c43f14bd 0x181e2e685cb8ac2 0x2f2344c2751571))))) (q (q (q (q (w 0x54c14240bd896a 0xa1625a8211132a 0x1e2a378c4c51375 0x130c36a478b90ca) (w 0x25562a8889e923b 0x17424ddc31500b5 0x154454d47758eea 0x2d962ee89ea939f)) (q (w 0x2fd655a89cf16ee 0x21aa5fcc34d15c9 0x192419c82110e0a 0x212c3f487d30a7e) (w 0x1cf43c2882d101e 0x1c0443887031086 0x1c9429b8ab10eba 0x12ec2ce87091126))) (q (q (w 0x210c407884b105a 0x172382cb6517ea 0x14945e18bd70e72 0x258415e85190422) (w 0x24a44498047137a 0x1c0c384870d11ea 0x100a02ecad90b3e 0x9ac14380c10872)) (q (w 0xc440f8826517a2 0x89c55882ef0772 0x30ac0db805c83e3 0x1c145fa83ef0892) (w 0x239c22d80e503e2 0x1761f2834b08f2 0x11e41f283110805 0x28cc29d878a8807)))) (q (q (q (w 0x282c3ce824d0132 0x1bc32484030872 0x24a444988710d42 0x1c0c38487011452) (w 0x1f342d082bd0422 0x1de44138809108e 0x2b6402e883d0e6e 0x3940f8870517ea)) (q (w 0xd2c23c88e708b6 0x232c14f405d87ca 0xf9423c845b0bc6 0x2e6a0f8c8e701ca) (w 0x2fd45b281f10a3e 0x2ac45998594849b 0xde623c8378853f 0x2234201c2e510c9))) (q (q (w 0x163c1ef853b09b2 0x2644bf89710b16 0xa7c56c45958672 0x1a841bc82c90b2a) (w 0x1c24380889310e2 0x209c423879d0b3a 0x93441e87370ef2 0xd2c1f2847908b6)) (q (w 0x7c402e89a7044a 0x1464404405d97ea 0x7c45cd805d1016 0x1dd202ecb6517ea) (w 0x1745bb85e30622 0xf9423c845b16ca 0x267421c87a080bb 0x1a1c073867b0956)))))) (q (q (q (q (q (w 0xac410c82dd0526 0x7c45c387fb0fce 0x20ac28c884f0bc6 0xd2c02e884910aa) (w 0x11e447380d716ca 0x11e422d831515ca 0x9bc133405d87ca 0x7c60b0893a81cf)) (q (w 0x9363f680ef0fe1 0x99e407893d1059 0xc440e48ab500b9 0x1761f2847908b6) (w 0x7d20e4c93f1085 0x100c5b141f5840e 0x1f1a103c3df0b1e 0x147c40f429f9586))) (q (q (w 0x49c2ce43799032 0x100e29e8962824f 0xa3a255c2ad0c25 0x6e615683070372) (w 0x169c38088710de5 0x994308826a851f 0x86457942658446 0x212c25d81268b2b)) (q (w 0xd061a08b06824f 0x149c149811b04a1 0xb434288710a4a 0x169410c87030e02) (w 0x1fbc40c87db0562 0x46e397876b103e 0x1a14308c2b113ed 0x864308464991ea)))) (q (q (q (w 0x19ee10880cc8c23 0x13a379c3271281 0x2a243a5470585e6 0x2b32397c0150022) (w 0x1dae30e887b0136 0x39e11180a101cd 0x8fa3bac16f12c5 0x274c0b8478b84f2)) (q (w 0x1a9c1ba81a30516 0x87c38880050c9e 0x88410f8a110442 0x2f8408d40058c16) (w 0x300442e411b8fde 0x1dac04d8a368347 0xa2e30a896d0bee 0x68e3fe82190345))) (q (q (w 0x6e2093c1271085 0x17e4145863f01c2 0x38610c82510136 0x1a3423283210711) (w 0x216c4cf41b995b6 0x193e109829686eb 0x1dd2192c2190649 0xfa460e468d8a7a)) (q (w 0x28e0518a788ed7 0x2a82314c629082d 0x1fbc3ed85010c72 0x12dc52445019026) (w 0x13cc0c44639911a 0x202e2f18b768eeb 0xfc60a48e78bba 0xf5c06684bd0516))))) (q (q (q (q (w 0x25c65dc8854927b 0x18443f249a79092 0x2f8c47a86850ff2 0x18461f488e10ff2) (w 0x239c4decbbd0ba1 0x17742f18b7491cf 0x1afc491824e93ef 0xf5c0d187e89247)) (q (w 0x198435281a68347 0xf5c37186bf15c2 0x69e25d84d70676 0x12a4509851b10f1) (w 0x9cc22180c50f76 0xed413280ab0fa6 0x26dc2b4836904d6 0x1fa41778ab1044e))) (q (q (w 0x1e142248289034e 0xf5c5cd87570e7a 0x2344416881f051a 0x135c0b0851d0e06) (w 0x1742ce87091126 0x212c42185390976 0xa3c00240ab90a2 0x11c26b80ab0ffa)) (q (w 0x1c3419d86e31126 0xa3438187090e02 0x1124416859d07ae 0x1cf43c2805d103e) (w 0x210c29c84bb0eae 0x1c12002c8511096 0x2ae49985d111ce 0x174423e812f0ebd)))) (q (q (q (w 0x32456b875e834f 0x2ae0d3847d0156 0xee422f829b0191 0x3262e8847d14fa) (w 0x9960d388e7009e 0x9944dc889d009d 0x2ae0d388e70156 0x13c2be82f30345)) (q (w 0x207c49985cd0ba2 0x140d1c05d105a 0xa3e534895c84cb 0x239c4fb80ab04ca) (w 0x1dcc4ae800484cb 0x1740d18265024e 0x1647389f70156 0x118c21782ef1471))) (q (q (w 0xee45e4804d131a 0x17343b5804f1142 0x27dc00283e90ba2 0x178c37e400591ce) (w 0x2b8449e404d800a 0x2ae47a87610c2a 0x29a4093c933009d 0x149429386148347)) (q (w 0x285457082658ec2 0x1ce45c7883f0fca 0x1c0c47a877d0ea6 0x13c592881b0b4a) (w 0x14640d1897b14d2 0x239c002805d009a 0x1cdc29880aa8347 0x21c438187790ea2)))))))))) (q (q (q (q (w 0x20642d287010d42 0x14bc413883d00ba 0x1f8c0028b25108e 0x29a4027893312f6) (w 0x2ae0d1804d11ce 0xee44c6842f17fd 0x173402788a11792 0x25ec05583e90ba2)) (q (w 0x2ae02688e714d2 0x1342e685510df9 0x16543fa41a3800a 0xa6c5708a148537) (w 0x242450b8b3904ca 0x234447a86a1008e 0x169438187010e1a 0x46c16d870707ae))) (q (q (w 0x174402e85bb0892 0x28541ea86488237 0x1f7410c82dd11c2 0x46e08d87f1104a) (w 0x46c132c773009d 0x2ac02688e70346 0xd443e0411b800a 0x154441e41a38f22)) (q (w 0x6f42e68471127a 0x1a1443886a11206 0xb4381870111ea 0x3c416e85a5108e) (w 0x20643bc87510e6e 0x1dcc3f1821900ba 0x46c413804f0fee 0x14055804d11ce)))) (w 0x157 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18791727109),(2,1148546562537783417),(12,145138219417609),(13,145140367032329),(15,136904634491092),(16,13423018121),(17,13423149193),(19,15089778950057228369924),(20,17181941947),(21,3615976216347537866788),(22,207266330951709),(23,128108541468858),(26,13691617436),(32,14942214005766452543494),(33,544986138285875268),(34,1121528814340014256),(35,3547457),(38,1157565307672027257),(39,13825851550),(40,1477227412391010374),(41,1477307135977652241),(45,130857454854342),(46,17114554581),(47,16107577515),(48,1387177408398270484),(53,10404224894390134603803),(54,124824616366432827151122451),(59,11363757328497979400217),(63,10182836931263069331474),(64,544968543817728020),(70,116558635663509),(79,10256777031044749778962),(81,968389382095757465),(82,1153061706769293465),(84,77380661267709588615381144),(85,9408893440315562246265),(86,1144051209248342203),(94,3800421132487614603289),(97,11437373169107428753433),(100,9445881522747189354683),(102,544989436820758578),(106,75263528436841002149552264),(108,1845887458651552692312483112730628),(112,140706710956452083596355755766548305445131881184809206017387708420),(115,855784546662342809),(116,9408821380522433798327),(119,1612349146651091017),(122,175926021586973),(127,3800470670434516787241),(128,495232233901080009805735993369),(129,544989436485001269),(130,136904835817685),(131,88521290481813),(134,7969952822025031942296),(137,435579043755315770397467999636953747382290),(146,130869688371029469389119510),(147,1153061707842961566),(148,102266796671027),(153,1044962122311000235),(157,1297054836638056472),(159,88521290514584),(163,1477242805352472646),(168,22971103372340579086237702),(171,1541591888941272553707278082113540),(173,11476992165),(174,1044962122311229598),(184,10846928735012546469922),(185,10847144907794660253730),(186,3088713),(188,8671014676765800259753),(191,463915845555757097),(195,1531274456680013844),(196,1153058409375244457),(198,1333094629511577608),(202,495232236963554792860790767669),(206,986403780672569495),(209,762627285891918790006554443831),(211,1153061709319725215),(213,136905372278937),(214,1085496716369977517),(217,1765429197884588056),(218,8633932013241554550938),(220,8670956111821655416914),(221,1342130966160039973),(222,11585118262331840020525),(223,11807303349947760787501),(224,21475344429),(227,97318457401512),(228,13209003790334295916614),(233,8892389092256921264297),(234,140203705950383),(235,175925887361063),(236,1333126515751460872),(238,6369414459848786694579663816376346),(239,9445705857618616221848),(242,529889116310761553898064273463),(243,131954214576300),(245,846779546229661850),(246,76774685706865584528228504),(248,196823789396038),(250,72846562137745039782396073),(252,544989436686442532),(254,162730741145638),(255,2292105426830165765949484571869188),(257,11216124826914795126824),(258,594275904210652220758072426608),(259,6287802019077309707205707575721988),(261,77380107883402326869377224),(262,968389381894627481),(286,17181958255),(289,828762948897120277),(293,1022646675111050293410137563159),(294,108206756962795046262595642),(298,31133455808773400576704534),(303,3547447),(304,140203236450487),(305,7010587006258583486614),(306,1153061706165313710),(307,108208158978402740492623910),(308,574474002033287802400930152614),(321,614082641722238621718240624804),(322,534854480019275177966204002345),(325,255943100267607752214392016106610633115772568807194628),(326,544996034964373574),(327,1153061708514156718),(334,579420623739227657459282935914),(335,529898789746708014270239121467),(337,3615868116210773565476),(339,140203236221103),(345,1387159816480661533),(347,130857656139819),(348,169328347815956),(354,1711436583582212125),(355,2515206976177037316018260806860804),(360,139101912670395),(362,139101912670389),(364,138552223965370),(372,14905252970223303507998),(383,9371765743543955284036),(384,7859159753297432559769),(385,10920981438528873594905),(396,31133308234820811101757493),(399,140204444131481),(402,544992185264070711),(406,9335043410326264963228),(414,1468220762757857351),(415,1468229559387799623),(416,968389382095945886),(417,1040442027123564713),(421,16711901397),(424,11363577188362450542617),(428,54500619650197871383622213826284421126),(431,986406529988247702),(432,140201558532283),(433,128658296512614),(434,93701122929993593388204094),(435,139104932921560),(436,1080995317913796767),(439,26297272802366881110859801),(440,11437373172956055117849),(441,12766061181414587195474),(442,9408897950511722324142),(444,138554170310740),(447,8670987631525918818479),(452,544986138151632964),(453,544967994062028820),(460,9445813948410941210784),(462,196819494387719),(466,1477241706377764937),(478,633898146454499650953439420466),(481,544994384287326263),(482,1513254010252525640),(483,1878054926186635317),(486,7969916788280345002120),(489,1080978823360118984),(505,15385025956970049716260),(511,1531274456680013892),(513,1612350795918204966),(520,544986138151632969),(521,544987237797478470),(524,12617996332615760011289),(527,9187518980837935972488),(532,990910129817165977),(541,1153058408100339881),(556,470966416093439052301102176492872051769348),(570,230284051237417362433687814148),(571,25692219556204164505796614),(576,136903896244420),(577,255045269985431156882185461785),(578,1121523864054480954),(585,139103053717676),(586,1531274456545697812),(592,1153058408301666473),(593,1711499812279394396),(597,118779765956988535008526340),(598,9408974521603341467750),(607,27808503967444253712728089),(622,462835196582436780610725445644791083745284),(623,544987237797502998),(627,1085494517682479270),(639,138554170064950),(640,529902416745590867123740753990),(642,108208159095515022501929030),(645,1396149973036736534),(666,307042983576775559181114671108),(672,13208350698567593484326),(684,16980582619),(687,11364230279586041364582),(695,544969643463589910),(700,140203907686590),(703,76774611865835098239860818),(707,77380661380308926557708457),(712,237501088940082),(724,139650056806451),(726,846820508001854151458145681490),(736,4058747620857750151209),(739,1153058408100077721),(741,1148549312391143611),(746,1148554810351870127),(758,139652205445189),(759,12618036865013211799574),(760,544986138285875220),(761,3088727),(762,14610172612439680614406),(763,1787947744971767812),(764,1805962143481249796),(765,1823976541990731780),(766,14794631044877875544068),(767,15089787958356128956422),(768,1153058408234393753),(769,1387141674136051732),(770,3800452668132514504777),(771,1153061708111536315),(772,1544788553761251383),(773,227055728476210),(775,3252489),(776,594277415478544154188640624752),(777,14499483139698522718212),(778,14610163604140780027908),(779,14794640053176776130566),(780,14942204997467551956996),(781,233103042428978),(782,14351918195407746891782),(783,1860040527677153333),(784,544986138554310729),(785,231453774987314),(786,235302065684530),(787,118210788769875),(788,1932092074401251350),(790,3252501),(792,3186967),(795,140754199945369),(796,32341975777489413881610265),(797,2793753),(798,3186971),(800,3383643),(805,4464494916890578559001),(806,3186983),(807,11584834533905645518874),(808,3252519),(810,31133455732189664775536648),(812,1414164371814653978),(813,100063678734341),(814,3547433),(815,3186987),(817,113812272791734),(820,3285297),(822,1612349146650828835),(823,3449141),(826,3547445),(827,14315182349739825954820),(829,4464553466435654311989),(831,130857656180938),(832,3449189),(833,3383611),(834,3416379),(836,1148554808472821929),(837,8523368657784919146649),(838,1612350795918270511),(839,11806425146921314607145),(841,118761685950662),(842,544986138151632916),(843,3416411),(844,3187015),(845,3252551),(847,4464526443738177118233),(848,3383639),(849,140754468430005),(855,1387141674538803236),(856,3449173),(857,29621818855846707108134953),(858,140754603040999),(860,3481969),(863,229254751731762),(865,169328750534697),(866,828761849185239188),(867,1387141124380139545),(868,9371783757939310239764),(870,1387177408666705961),(871,8043600154838470156311),(873,3416421),(874,124258908332215),(875,33249260510082084213694514),(877,3187055),(879,140204444573927),(882,14647124667723489001476),(883,14351972229807048187922),(884,15772303538),(887,6937297221330591185111864796446741),(888,130857656082639),(889,544982289659535380),(890,15772328114),(891,1153061708514320574),(892,13209012797537443446854),(893,131957099831408),(894,16108044413),(895,17047568509),(903,1396149973305188390),(904,1769933346462285828),(905,140754603090151),(906,229255087276082),(908,4612100382582012002345),(909,1878059873988993079),(910,195719982514212),(911,13208364209366475857993),(912,140204713058535),(913,17114734827),(914,13208364209366475923529),(916,76171477256712379035877500),(919,117655865040903),(922,13208364211565834723401),(928,3800335546501367627784),(941,139102986535093),(942,15705358435),(944,208915598581789),(946,12544168813477774123033),(947,1153061708514189495),(948,1071985919098577069),(949,120410953212063),(950,544986138151632973),(952,968389381894693023),(953,140754602614943),(954,1153058409308135593),(955,1148557009912471767),(957,102266795630643),(959,140754200363223),(961,188572821504050),(963,274854729019061305799199555590),(965,6936791021115223081113),(1029,141304358994154),(1069,1148531167496429742),(1070,66527030820914),(1071,3121493),(1072,14462598659850004201478),(1073,2089303612203088261587729672962052),(1074,255039224175588326885526994948),(1075,127008023134409),(1076,846777347407716521),(1077,66527366266918),(1078,66527836299302),(1079,2809977),(1080,3383607),(1081,98966449619093),(1082,13208364209366475661353),(1083,188180185409898270404082974724),(1085,1751918947952803844),(1086,11363577184513824161817),(1087,1582216129875072045039775274549252),(1088,544992185599828018),(1089,210470662604424519479910858758),(1090,1616842849465811012),(1091,1878051627853299732),(1092,129208120131762),(1093,29621708116834919939194900),(1094,11437373172956055093273),(1095,2924853),(1096,140203705983135),(1097,3481959),(1098,2941239),(1099,29622077164319030540410921),(1100,918837140468826260),(1101,17181941821),(1102,140204713058511),(1103,140204444623086),(1104,131404995747998),(1105,136903627808918),(1106,140204444623083),(1107,140204444156057),(1108,1603335349118509092),(1109,3383655),(1110,255045269358160792482652389396),(1111,1387177408666705956),(1112,828762948696719399),(1113,136905372663977),(1114,136905372786904),(1115,1121496924677259414),(1116,2531449),(1117,1540287703517159503),(1118,108211478892380371997573199),(1119,186931338715141),(1120,544975691784421384),(1121,3800470677031586553897),(1122,8781708652557031366857),(1123,1387141674270367780),(1124,66527030706212),(1125,1153061708514156719),(1126,3800335553099242700820),(1127,1121523865061073065),(1128,3416405),(1129,1607825203843858440),(1130,4612095892726682656793),(1131,3136315827835799674905),(1132,3514709),(1133,1932090974889607188),(1134,1040432131384615062),(1135,1153058409979224233),(1136,3407993),(1137,9298122893429356421191),(1138,93701049016916505224691750),(1139,17114677423),(1140,544968543952085028),(1141,2547833),(1142,14430150806),(1143,1387141674136125481),(1144,463903200903602217),(1145,170428262178854),(1146,3416445),(1147,3121529),(1148,68727597662268),(1149,1153061708514517182),(1150,990910679573217485),(1151,169881123831858),(1152,3481897),(1153,208915598639163),(1154,12544177830023884349465),(1155,1153058408301502617),(1157,1139515171880214682),(1158,65289853400927223680278664),(1159,1121515067961417897),(1160,28254912760),(1161,2629753),(1162,66524614721568),(1163,3449209),(1164,8117540287063797637321),(1165,1040450275608436886),(1166,127007687401655),(1167,3514649),(1168,1711496513744511068),(1169,8458532399486750099253676430778418),(1170,118761685434451),(1171,15704498181),(1172,3416373),(1173,1153058408301519029),(1174,1153058409979633880),(1175,3481929),(1176,8892389116449197318345),(1177,140754603008207),(1178,7822248250201748045976),(1179,1148554810352271576),(1180,8781695141208057634985),(1181,196819494158374),(1182,255943100646749006136530999212224821775847386836418564),(1183,196819964190790),(1184,544982289659494420),(1185,1121523865061089461),(1186,71939646596776409353797790),(1187,102763159162152673310318617),(1188,23892639749),(1189,120411020517526),(1190,1153054009248186521),(1191,16980353196),(1192,1076469725167837367),(1193,8523251547150365376681),(1194,140204444623079),(1195,136903760986184),(1196,70126220762173494508462216),(1197,860289795624386721),(1199,11363577188362316300313),(1200,208915598639157),(1201,196819964190758),(1202,1531274456545771597),(1203,12618036868861838114889),(1204,12544200349122673680409),(1205,7859218298442515480729),(1206,14315015698961427202052),(1207,169328750534692),(1208,1135043461646319723),(1209,1441184320042999840),(1210,981901272838471763),(1211,131955623436372),(1212,309511307094174456653900324889),(1213,140754602647735),(1214,126455917600820),(1215,12617964804669589348377),(1216,1261037034668236822),(1217,215427259202817858582060670998),(1218,1139515171880214698),(1219,1022656044101626306607190163460),(1220,170428262178838),(1221,767592950577887103354531102742),(1223,68727597662261),(1224,17114316911),(1225,1697889498803093526),(1226,13208332681418425950249),(1227,7859128224800700661913),(1228,968374537346662553),(1229,1396148323769294870),(1230,1396163717200535577),(1231,140203505017022),(1232,139104932995291),(1233,1153058407294771353),(1234,131957100544084),(1235,1135043461647253624),(1236,1540282755714834502),(1237,1531274456948449348),(1238,1071985919434211494),(1239,1396176911071592495),(1240,1711436584051974173),(1241,9335110951675620638893),(1242,963886874597425235),(1243,1148520721666203814),(1244,77078356133926475786838202),(1245,130857454854347),(1246,17181958319),(1247,3615976216347537866802),(1248,1878054926186668085),(1249,1153058407294886041),(1250,1153058409308422345),(1251,139650460467263),(1252,968391031027835033),(1253,1153058408301519001),(1254,1153058408100192409),(1255,17114734823),(1256,66524413337641),(1257,1441214007326769193),(1258,1657386792661942313),(1259,7932955736791659724953),(1260,255039223659079492821659549700),(1261,972895731106373785),(1262,118211795673241),(1263,1032507282617525124442947469353),(1264,1153058409375523029),(1265,14351949740946371952644),(1266,72544035516921255206125680),(1267,1085496718383702214),(1268,1531273906789957709),(1269,140754468692181),(1270,13909205359683929710617),(1271,1387155418031472669),(1272,1387155418434150429),(1273,1540282755446382614),(1274,1333126515751460900),(1276,196825936937063),(1277,139652339761235),(1278,12101446958458664722457),(1279,1261054626854281224),(1280,128654940856372),(1281,1540292101295194191),(1282,970579147049783329211019296774),(1283,1531274456545533971),(1284,1121514518809600153),(1286,14315236392935354400772),(1287,1387177408398270500),(1289,1612349146650714147),(1290,1878059875398467634),(1291,188022327492615),(1292,1396148323769171990),(1293,139102651064468),(1294,1878082963934691396),(1295,13134464626585258762260),(1296,120411020501140),(1297,972894631594877076),(1298,1441214007326769199),(1299,3800443657084633423922),(1300,544968543817842708),(1301,139102986395829),(1302,12765570287955625025562),(1303,990910679573217349),(1304,8892389116999288766630),(1305,1387141674135920659),(1306,140204444549336),(1307,1396146124410445846),(1308,100065961246871),(1309,1153061708111536311),(1310,229253677752355),(1311,17181941973),(1312,1387163115082653732),(1313,9408920472356874223670),(1314,139649251450917),(1315,140754603040951),(1316,170980635459634),(1317,26297272829388478740840473),(1318,860289795624386715),(1319,1724175665335251888982071854546948),(1320,14124447072712326717601454937149063172),(1321,1121515067961434281),(1322,26297272829387928985026585),(1323,1153058409375260853),(1324,37782141979269342450565145),(1325,245135098992517561557031370756),(1326,1333127614860410916),(1327,1153058408301404313),(1328,1153058408234295449),(1329,1751954682080706564),(1330,72846340961487381033566376),(1331,17114800191),(1332,140754602647711),(1333,1878051627853299762),(1334,93090719587568061463805988),(1335,544989437089210418),(1336,9335038906727510081684),(1337,118761685827607),(1338,169328347856941),(1339,17114833086),(1341,12545227169837714227229),(1342,17114833134),(1343,103366957998188231062380569),(1344,66527634800690),(1345,102266125508775),(1346,3800452665383399792690),(1347,1121515067961319577),(1349,7018411948854286449054533474811925),(1350,75264524651094624347521176),(1351,17114800318),(1352,4612100382582146244628),(1353,4612231000715101093913),(1354,1121523315305283753),(1355,3615953696698589962265),(1356,17114833115),(1357,17114734830),(1358,170980971003954),(1359,1144045709810909342),(1361,8670825501388973662362),(1362,1531292598890307604),(1363,1711436583985127484),(1364,1139513522209980564),(1365,140203907727550),(1366,831994842449396930543895257113),(1367,1878054926387961875),(1368,140203705983159),(1369,140754199961753),(1371,140204713058494),(1372,140204444393656),(1373,12617982821817884336153),(1374,140754200363209),(1375,139104932921545),(1376,129208119943343),(1378,140754200355017),(1379,140754200436937),(1380,169328347734036),(1381,108209781791925588034134052),(1382,1540278906820091926),(1383,17114833116),(1384,1148547113099509926),(1385,102266259726501),(1386,16980517077),(1389,15772385499),(1390,1396149973036736550),(1391,169331434946613),(1393,1085494518957334697),(1395,1153054010523689161),(1396,544989437089194034),(1397,16980517051),(1398,1121517267924459716),(1399,229253677727781),(1400,1121523315305259177),(1401,1878129702909657138),(1402,112162871140533),(1403,1153058409979240617),(1404,13135468926553383272468),(1405,8117540287063797440665),(1406,124258908332213),(1407,29621892683356498238521369),(1408,972895731106373791),(1409,17114800366),(1410,11363577188362316185625),(1412,8855513644349823500479),(1413,77078319019720707825705013),(1414,1153061708111470767),(1415,140754603040975),(1416,1121528812796190873),(1417,1387141674270367785),(1418,131953475952692),(1419,140754602746007),(1420,131953878605882),(1421,837768498012176421),(1422,1135009372893577279),(1423,136903627784390),(1424,108210667280679874568093743),(1425,9445818447612186329257),(1426,140754603090127),(1427,129207314669754),(1428,105015844110507),(1429,11585118260682169860122),(1430,1058470170803519660),(1431,14832804012),(1432,136903627784342),(1434,65289927178883674611581077),(1435,9335020892327054221465),(1437,1612347497383321641),(1438,1135028614817333413),(1439,17114734782),(1440,3501340871579790672744573848272882937863651332),(1441,1148557009375371451),(1442,208915598516284),(1443,1751958532250755109),(1444,17114833109),(1445,140754468642997),(1446,1148554810352115913),(1447,136903627808966),(1448,12765709898993914953754),(1449,140203705950367),(1450,9408915964910835785879),(1451,68727597662267),(1452,959382180894810260),(1453,1040435979809628329),(1454,6936804533563641110676),(1455,140201558532279),(1456,140754603008183),(1457,6287802019077125167707377180475396),(1459,12544767872495180750916),(1460,17181941941),(1461,16980517045),(1462,9298194960917522522197),(1463,16980582613),(1464,138555110064248),(1465,131957100281908),(1467,16913400042),(1468,12544200348022960726045),(1469,139102986535099),(1470,128657222672470),(1471,102761830983068566870712357),(1472,17047716074),(1473,1414162722144378906),(1474,76170812957749643903467588),(1476,107603031832668792911839300),(1477,963886880972759098),(1478,1053968770869780564),(1480,102265185853589),(1481,17047617661),(1482,17047716080),(1483,1153042464376086681),(1484,17047617770),(1486,963872586918969395),(1487,93096659740909767536058418),(1488,6936791021115222990996),(1489,131957100331066),(1490,972895731307626654),(1491,118211795599518),(1492,15348154993968733937705),(1493,1148547112294113455),(1494,139654890127594),(1495,1058466322781266094),(1496,1135006073419169829),(1497,1441185969578876976),(1498,136355548995704),(1499,824258248618221716),(1500,1117024657372807275),(1501,36573142359167619555549221),(1503,7896044216645155479575),(1504,1135024768069632083),(1506,136902687924377),(1507,113262516879511),(1509,1860040527677186101),(1510,139649251942449),(1511,6936804533563976687785),(1513,131956831395942),(1514,841875396936855634204349661252),(1516,1148554810351853737),(1517,1878054926186668087),(1518,1116992771199557683),(1519,544982289659494429),(1521,1080963973643755579),(1522,846820507485345285507434299446),(1523,1153061708514549950),(1524,6937178365188342412731275467743314),(1525,846777347407683748),(1526,990909030104211609),(1527,102266662002749),(1528,1396172513293557801),(1529,1035927976698961979),(1531,76776087785532469097709736),(1532,15503909077),(1533,138555110015096),(1534,1148554810351902895),(1536,138554169589859),(1537,93700237423229859704143944),(1538,131957100298294),(1540,307037240588836579333829165060),(1541,13134523170631635591189),(1542,17047715953),(1543,128654941069364),(1544,6973698017312745242760),(1545,8117553797860666048661),(1547,140754603090155),(1548,1297054836503805975),(1549,13134523184377678299157),(1550,986406529988550815),(1551,93701049016916508178088039),(1552,1153061708514123951),(1553,1148550412171329694),(1554,72846340749794557503545480),(1555,579387977797812130688010534940),(1556,13209021818475291271241),(1559,1855516035516899364),(1560,9445854494003337691289),(1563,1153040265822855327)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2462923,get4 s2462923 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2462923 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ac2e8876b009d 0x2dda055c04d11ce 0x142dd80f1964a 0x2152002c04d0156) (w 0x17744b8404d8a32 0x2ae00288490bc6 0x21242e685511771 0x13c05581a710aa)) (q (w 0x269a08dc00511ce 0x239c02780ab034e 0xef440641a7800a 0x26743d0813d129a) (w 0x210450a8679005e 0x20ac1eb88490236 0x1f9c10c805d103a 0x2ac53487fb0ee6))) (q (q (w 0x69c00288e7009e 0xbc3b585d0805f 0xbe473804f0156 0x13449980c91371) (w 0x212401780ab0ae2 0x2c94427404d800a 0x2ac0178005009a 0xbe5d58bae800b)) (q (w 0x140178b27133d 0xe441c98042809b 0x9440b6809d01c2 0x1a840238a7b11ca) (w 0x1c34468868510e2 0xb7410c87030e02 0x1d5c3fe83d70b3a 0x20b440f87850e7a)))) (q (q (q (w 0x14a4055c7e91086 0x252c24f8ada8193 0x167c10c899281c3 0xe140ce411b8ffa) (w 0x112406483e901c2 0x3262ee802f00ba 0x240c0de84711279 0x23d434288710d42)) (q (w 0x16843818701005a 0x8643088829033b 0x1ce441f87e517c6 0x214440d877d0ea6) (w 0xbc02680c90ff2 0x1742ee85e3000a 0x267c17a8374809b 0x69e2b181d48193))) (q (q (w 0xf5c14683330371 0xa365a985370373 0x1742ee81b9103d 0x13c25a8b530a6e) (w 0x69c0648843105a 0x1402685290bba 0x384053804e8373 0x1340dc80e1834e)) (q (w 0x163414641b9800a 0x206c41f804f1102 0x69c07081b91052 0x178c002804d0192) (w 0x1584378404d80ba 0xd7a026c005009a 0x17444de8091149a 0x1fa4055811b07d2))))) (q (q (q (q (w 0x1ad402e8449148e 0x2ae54c802f0a52 0x17444de8c1d009d 0x13405540c987d2) (w 0x2c9c2e940ab800a 0xbc05588510a96 0x386002804d1532 0x1f945f182190339)) (q (w 0x1ce4414883f0ff2 0x305c40d877d0ea6 0x1ad401780c900ba 0x3265868264805f) (w 0x2ac064802f01c1 0x1345878005009a 0x178c5da402f800a 0x13601785dd10aa))) (q (q (w 0x17342a58a9916e1 0x16017804d000a 0x1b7c2ac895516ed 0x16002805d003e) (w 0xbe08b811504a1 0x13615e8469097d 0x1765988b17163d 0x252a055c88307f5)) (q (w 0x19ac438899b0122 0x2b43ff82ab12be 0x1fac10887a51042 0x11a454840c98faa) (w 0x20ec1b38859057a 0x1fac13f87a500f6 0x9ec3ea882104ea 0xdbc064882e81c3)))) (q (q (q (w 0x9fc3d287ff0556 0x9ec3ea87eb1042 0x9d407080ad138e 0x32454a801e8193) (w 0x45e24682d481c3 0x179c5b4411b8b86 0x6e61ec883a833b 0x99603380f910ed)) (q (w 0x8e2146c3b5095d 0x208a038c21700e2 0xfea14dc3d907ae 0xfea1afc82113f6) (w 0x13cc2d942438486 0xef62f3802886eb 0x8ec522844114a5 0x20841a8807b0fd6))) (q (q (w 0x2bac3ff44498cde 0x117e15e82ab10b2 0x1ac43d28765173d 0x290445444638cde) (w 0x118c0d587bd02a6 0x17b4410866f0d02 0x172222fc45f06a6 0xaa435883f708ca)) (q (w 0x1ffc056883b07b2 0x17b415e82ab10b2 0x20842d1885706a6 0x2c4c3de4519922e) (w 0x179c5598a5f0fd6 0x19bc28c8463088a 0x303441083530bda 0x19da22fc45f10a6)))))) (q (q (q (q (q (w 0x117c48844638a56 0x4361f1810c88bf 0x43428cc30f169d 0x16d42e3827b0a37) (w 0x2f3c01a451d884e 0x146e213851a8a4b 0x233a28ec5e70a39 0x17ac3bf452789f2)) (q (w 0x15a614d89748a73 0xfec2bec327101d 0x147c4194595954a 0xa6c40945a59072) (w 0x27ec00285698ad2 0x5f40f785d28b8f 0x17ac275855109c6 0x295c0c484c31702))) (q (q (w 0x14522e9c4eb0bd6 0x1524271817d0266 0x130c53283150ba6 0x13ac2f58a570312) (w 0x139c027451596d6 0x12ae15784aa89cf 0xdda2e9c4371441 0x2d4451683a98752)) (q (w 0x19c535461180ca 0x8bc53186be8c93 0x17f4317864900fe 0x71407c839112da) (w 0x23441ec8aa707ee 0xf9c20240f991ea 0x18be084813e845f 0x8da324c4a7095e)))) (q (q (q (w 0x8643f446618b1e 0x246a337c8e50ffa 0x5c0c646778856 0x1a9624484048d03) (w 0x182a358c4650b85 0x8443c146e387b2 0x21bc2f746f192fe 0x2b3c08b85c48bdf)) (q (w 0x5c1ac41178bba 0x1a8e2f386a28e0b 0x1eca383c3270f25 0x12d437147578d86) (w 0x8ac14085b48dc7 0x179c22084a10162 0x201437188068943 0x1d7e35884948dc7))) (q (q (w 0xa04279801f0dc5 0x1f644ce89570b6a 0x21c405883ef0ebe 0x1d9621683668dc7) (w 0xd9a3afc5e70ebd 0x1f64371899d12ae 0x1ec115875f0fda 0x19cc46c866b10e2)) (q (w 0xaa4014877b12be 0x128625085e70b8a 0x2332371c95b0731 0x1a94200806f0642) (w 0x1b5a3afc1530912 0x10e4352476b87ba 0x18be31784a68ee7 0x23b424580a703bd))))) (q (q (q (q (w 0x9bc4eb41df894e 0x1fc410c87dc8eff 0x200c46b88128f07 0x1e6a3d0c7970f62) (w 0x20363fa87e1133a 0x12d43ce86df0f35 0x1304518479b896e 0x15542a9804e9057)) (q (w 0x21f44478a1e8aa7 0x155603d81530422 0x21be0bd84ef1055 0x279a26ec0fd09b9) (w 0x1524260850d062a 0xdec286487989de 0x22062348b6686f7 0x64e270819309d1))) (q (q (w 0x226044848b0809 0x2c92447c34d0835 0x217c55248cd8bc6 0x1ef45f887fe90bf) (w 0x21f2472c8450fd6 0xd842e848e78422 0x4bc17e49099266 0x1fb2097c2a50542)) (q (w 0xbf63c986a3152e 0x55c1088b2102e1 0x133c0ab822d0292 0x14b430a8a4f0ca2) (w 0x52425a846708d6 0x244627e8abe8d47 0xb442f284910b85 0x246e1758aa2922f)))) (q (q (q (w 0x1ba249ec2bd1609 0x252e11286e987d6 0x253626083eb0b31 0x255610c8a490e1d) (w 0x293a152c2250549 0x1334038823b01fa 0x13724abc07b1592 0x255c4a089470b1e)) (q (w 0x24a4468807b0a5a 0x2aca26ec5a10e06 0xaec52749478bce 0x8e4564823b042e) (w 0x153c02742b98572 0x17ac57b454d8a9a 0x9ac09681b48a9f 0x29c2096c22712a2))) (q (q (w 0xf7411b883b00de 0x84c5e582ab0b8e 0x1c04494812d0ffe 0x147c2d188590e06) (w 0x215c417884d096e 0xc5c571886f0a9e 0xd342718553061e 0x13bc0bd84c309ca)) (q (w 0x9a45ad412d8faa 0x130c096826d0446 0x1892096c17b09de 0xc6c59641b58c52) (w 0x974450842084d3 0x10b417b85b514fa 0x24cc37185e10ba2 0x29dc21689bd1212))))))) (q (q (q (q (q (q (w 0x9bc120425d958a 0x10b451a40838106 0x139638387948637 0x12f435f814909b1) (w 0x154e28f87b6897b 0xe6401881090415 0x73c24e85888063 0x43c2d8848d006a)) (q (w 0x4262f285c30b8a 0x43e3df88ef0f51 0x1ffa0dcc1b91041 0x68c3f741cf8b52) (w 0x257c40c41a38fae 0x82e50084b70f3a 0x227455b8c2110b5 0x162605e87f4893b))) (q (q (w 0x1f043f781010f55 0x16a63d087c68203 0x18a62f289170b89 0x1f6c3c788d70fb1) (w 0x7a371c7bf0f52 0x5fc3e2470793d6 0x1e863f787af102e 0x1fb43d6817f100d)) (q (w 0x5fc41247ad8f86 0x1ebe3f887c70f62 0x1ffc3de817f1089 0x26842b487b78faa) (w 0x23be08484f909d6 0x1d74148854b056d 0x19ac35986830966 0x1ed42af8bf30556)))) (q (q (q (w 0xa7a15bc1290f96 0x4a415b84b5150a 0x15a43d087ad0ad2 0x1fb454287f4853f) (w 0x4a4477829f0fe2 0x42427584f709f2 0xa7e57589a10ad2 0x224c25a81290c35)) (q (w 0x1f243ab87f2856f 0x1b7449482b707ba 0x1e9c1ee8318856f 0xce425a89950f66) (w 0x268414f8629056e 0x5fa15bc10909f2 0x1ea43eb87df07ba 0x268427c82b70f7e))) (q (q (w 0x5fe14f86290212 0x170c289846506e5 0xa44259875d033e 0x19ac34186410c16) (w 0x157c5f983dd0556 0x5fc3e587f51062 0x13ac4d084f90bca 0xa7c31481290212)) (q (w 0x1ec4478882482ff 0x5fc3f887c70fba 0x18a408484eb09f2 0xf7454e417f853e) (w 0x200c40288071806 0xa7c314812902fe 0x42427b84eb09f2 0xd5438e417f9342))))) (q (q (q (q (w 0x5ac4ca8153031a 0x240433c86d3096a 0x1ef414fc67d1126 0xade3bb810909f2) (w 0x204415b889b021d 0x13e427b817f0eee 0x19e449485e50212 0x18a445487da821f)) (q (w 0x43c3d4812902a6 0x5fc3bb8811056e 0x12d408484f909ee 0x1ddc3ea86790da6) (w 0x17b417f410f82fe 0x1ddc27b88e50c52 0x42427c84eb02fe 0x5fc3bb8845021e))) (q (q (w 0x20ea087c10909d6 0x20c20bfc82f07ba 0x1ecc3cc87df0906 0x163c2c583dd100a) (w 0xa7c5a587c6856f 0x1ec441287f117e2 0x146a14fc8030fba 0x268415b829f1696)) (q (w 0x13dc27584f90c52 0x288a15bc5e50212 0x16d445186930182 0xa12060c43f0bca) (w 0x1f243ef8831081e 0x3541ee810f0f66 0xadc21f80c1053e 0x13e401184eb0bca)))) (q (q (q (w 0xf544d0810909ee 0x1d7c3e340c18c52 0x163c1ea87b1104a 0x1f243af8830821f) (w 0x13e408783dd0f66 0xf544d0810909d6 0x17945a584370b1e 0x9641898598821f)) (q (w 0x24ac08685b51146 0x109c1ea85e5139a 0x6e2060c0c1021e 0x268406085690eee) (w 0x13e457587b68183 0x2dac060810909d6 0x13e45b587ac821f 0x42427584f70182))) (q (q (w 0x1b5c2af428595d6 0x1d7430587af0cd6 0x4a444f88a50a6e 0x30408484eb09f2) (w 0x227442d40c18eee 0x4242f28c210af2 0x2dac0604109821e 0x43c1428aeb0212)) (q (w 0x42610986248183 0x13a087c5d91211 0x16d2142c5610ac6 0x4fa14fc5b1151a) (w 0x18d2018c3990062 0x4fe4ff846b110e 0xc415bc12b0731 0xa341da862e8063)))))) (q (q (q (q (q (w 0x6560ca87ee85ff 0x140a18cc85f12c1 0x179c3b280c104ba 0x3044a387e484bb) (w 0xe662f0885286e7 0x5721dac27f06e9 0xee42b580490986 0x16e1a6805a82bb)) (q (w 0x116c002815d1375 0x62428a849f07da 0x57600f8af109e6 0x22d2207c0051731) (w 0x10fe207801f0882 0x17b441789790fd5 0x1f543ff87a510b2 0x7340af449f9042))) (q (q (w 0x127c13a841f12b2 0x2b42ac843f0042 0x57400f84f3000a 0x103c2798538815b) (w 0x2a52056c01f015a 0x2b413f801f088a 0x174c23c8c12815b 0x2b421b85b682bb)) (q (w 0x9fc13d815c82bf 0x2b408280ad02be 0x4342138526815b 0x107a0aec4271622) (w 0xfac504415f8296 0x2bec252890c881f 0x16c213ec27d0866 0x8a42cc43998732)))) (q (q (q (w 0x103c2ec810f120e 0x10cc1f584c310a6 0x214c35a86fa821f 0x214c2f0810f10a2) (w 0xaf41088718821f 0x16ec36f8b768453 0x107e18f87ce881f 0x103c428824906e5)) (q (w 0x54c3058c2e86e7 0x12dc20f843f8422 0xdcc3f286df108e 0x20d41ee85c50552) (w 0xed43dc8829000a 0x43c2f0840f10a2 0x111c483410f90a6 0xef44f243738bce))) (q (q (w 0xdcc2f389a31386 0x27921b9c851021e 0xed60878853063e 0x214c1da8277114d) (w 0xed618f885284ef 0x9dc42982ef151d 0x19e44948b1284ef 0xed43e782bd15ba)) (q (w 0x20fc13b87e502d6 0x299c1b987b9021e 0x63213bcbc510a6 0x12d44ef418d82d6) (w 0x21c5db43738422 0xf8c13e8600876b 0x2ea206ac02301aa 0x140a13ec4bb142a))))) (q (q (q (q (w 0x229a087c277021e 0x214c087827784fe 0x2512087c4450732 0x104a1ccc04f0aba) (w 0x5e41cc440f87ae 0xe665b6881682f3 0x104e2f08607151d 0x20b441281e50fe1)) (q (w 0x1e4a0f2c8290fba 0x2f9420a89670132 0x29a4027441f8b5a 0x126404e89f2888f) (w 0x12964c88858893f 0x146e2ee82ff14f9 0x1dfa2aec55b0cfd 0x89c48d455f8446))) (q (q (w 0x3a600280e88ac3 0x20a2b1c3eb111d 0xfac1a040838446 0x38600280e08683) (w 0x107a132c00904c9 0x1e409f441f881a 0x15ae21789da827f 0xece1e983b30d25)) (q (w 0x1321e9c65302e5 0x1eaa2bcc7c10252 0x15e45ec85150b12 0x11143f687ef0f22) (w 0x1fcc49b8ac7086e 0x3043fe8249000a 0x291a2bcc31b0fe2 0x163c1f945898bba)))) (q (q (q (w 0x3e455243f38b16 0x155c02740f991a2 0x1a522dbc2f70b5b 0xfc1bb45d380f2) (w 0x1154228861101be 0xd0c135445587b2 0xe4c3b645e582f6 0x18460608ba28c0f)) (q (w 0x127624e81291501 0x1a7c3bd80a50f21 0x170c25b84650d7e 0x1fcc3f783d90bba) (w 0x1f042cf8703000a 0x18443fd87f7022e 0x161a30dc5dd147e 0x2dac24e462989f6))) (q (q (w 0x1fcc1ee87fb0bba 0x186c3f88ba3000a 0x217224ec6110fee 0xfcc51e46118252) (w 0x2c643fe461b829e 0x9de13b87fe8c5f 0x1ff428f88a50fed 0x178461846358182)) (q (w 0x68a33ec6350ca7 0x19d41548589033a 0x145c35b85c50fee 0x1fbc19383d907ee) (w 0x176433e86b10bb2 0x18d43fc8b190ffa 0x18d600f87f30fda 0x1eac21f811b0f81)))))))) (q (q (q (q (q (q (q (w 0x17143eb84fd0552 0x110424e85890b62 0x1fd408dc5d9096a 0x1fbc00f87f307b2) (w 0x2b1c58c45d98c6a 0x17643fe86350bc2 0x18d62f589ca8bb3 0x21da2ecc5d90ffd)) (q (w 0x24a429980771466 0x22ec04b835880ef 0xf7434e86bb082e 0x14c403b467d8672) (w 0x11941ea8a2e80ef 0x2fbc114843f0546 0x194c1ea811a8453 0x8a43fe80c10ebe))) (q (q (w 0x1f040948b1b0fae 0x1eac25a831f139a 0x1ffc2f084370fea 0x2dbc317411b8bb2) (w 0x2c5c5a742298bb2 0x1f5a18fc5e111da 0x2d342ea87ed017a 0x17342db87d6887f)) (q (w 0x10fc3f680bd0ba2 0xc7c3f88229169a 0x17843d585d90fea 0x46e08d87910ffe) (w 0x223455c827b0251 0x93429b85cf05b6 0x1af4360889304be 0x2efc1ee8339082e)))) (q (q (q (w 0x1fd400287f30fe2 0x1fb43eb82770f22 0x17643ff811b0876 0x8a428e862e8453) (w 0x1ffc2f0811b0bb2 0x177c27c85788453 0x46c3ff87d70452 0x17643ff811b0d12)) (q (w 0x8a651d8a8e8237 0x11a43f980050ffd 0x9de1b387fd049b 0x226c4c1431f8882) (w 0x9d43eb81290132 0x1ff42f385b30202 0xf5c3e083ef049a 0x11143c8831f0fda))) (q (q (w 0xc6c3ff410184ee 0x1ffa080c1010fe2 0x1b7c3ff424d84ba 0x1fe412ec5170fee) (w 0x46c08084eb04ef 0xfec31d80ba8203 0xc6e04980730177 0x119c3fe85590fe5)) (q (w 0x1d140a8431f88e2 0x296c26743d78ec6 0xc0c32b86d30a5a 0x1d1405d80fb07ae) (w 0x14543fc872b0ec6 0x18dc3c880170636 0xfbc5c583270236 0x2ee080831f0fe2))))) (q (q (q (q (w 0x63c3628a1d0cad 0x9c411188b702c2 0x2ec04880990fae 0x2e2c31b8791002e) (w 0x1eac10087f107de 0x46c08085150ff2 0x17843ff40bb864e 0x2b205dc7ed0176)) (q (w 0x1ff423487f315b6 0x119405d87750bce 0x932056c11b0202 0x2ee08d842d15e2) (w 0x11a43f983e9111d 0x2b421680bb0ffa 0x1212056c11b0202 0x2b608d80ad09e2))) (q (q (w 0x2ee21b88b504ed 0x2b608d80ad0fde 0x1662080c3970765 0x46a0c7c2230986) (w 0x10dc45a40bb8176 0x24f40af81a2849b 0x1adc33a819517de 0x1f043f88b8b12d2)) (q (w 0x1e440108515085a 0x2ec3f780ad0236 0x110422280c10ffa 0x2b445a811a815b) (w 0x1fe412e811a815b 0x281c52840bb815a 0x29b208dc18707ee 0x84442e415f8996)))) (q (q (q (w 0x167447b82c4832b 0xd7403d80188347 0x25b41c9838f07fa 0x5540a789e30c1a) (w 0xc9c2c588c902a6 0x97651d85ce82ab 0x106a13bc2091645 0x1e7218dc425069e)) (q (w 0x17ac4e6431f8a3e 0xe5e28f8808869f 0x225a1d9c51f1031 0x7c2d2856908d2) (w 0x10ee28f882687af 0x10fe28f8533184d 0x3e2242c3eb0835 0x11a431040f988d2))) (q (q (w 0x1bf42a88b808987 0x2a6c37e451d8b76 0x14762dd8b810a3a 0x156610888ff06a1) (w 0x26c21b1c51d06c5 0x2cbc573457988de 0x173e2f586fc8b6f 0x1364370865d0d01)) (q (w 0x154c1b183390eba 0xc9c5c445d58a3a 0x175418f89cd0766 0x136436e86d30b9e) (w 0x8ac1b183390eba 0xf5c1d945cf8a3a 0x14742a9875d0b76 0xd3e20686fd069e)))))) (q (q (q (q (q (w 0x7dc1df85370089 0x1b740c8835b0e4a 0x1de403b86570d3a 0x249c37e851f02a6) (w 0xd8c19c851d0eba 0xd3c18f8017057a 0x154c2e7801302ca 0x153c37e404586c6)) (q (w 0x18141b14045808a 0x5a432a416588d2 0x59424b8499087e 0x24d42d2814b027e) (w 0x5c1d9801f0ad2 0x24ac18f8553086e 0x16ec2f5863715ee 0x14743ae85310dfa))) (q (q (w 0x9c41b18339081a 0x303a022c045181e 0x1aec5c08bd9078e 0x1bf40d5831f12fe) (w 0xd8c19c851d0eba 0xf742dd804509fe 0x84431b8c0e82cb 0x2f436e831f0d7e)) (q (w 0x17ac0b28553132a 0x14743ae86fd07ba 0x11427f83630672 0x145c040458b76) (w 0x1162dd80450b4a 0x1bf400f81050a71 0x2f6022843b0a3a 0x41637e85eb1255)))) (q (q (q (w 0xecc03d84690631 0x11421d831f021a 0x303c2dd80bd0b4a 0x41637e8635020a) (w 0x1140b2c42d0875 0xf3c1cd84a68633 0x16d412c8598869f 0xd3c18983311146)) (q (w 0xfac08286fd0bd6 0xc64022843b06a6 0x54c0d58552820b 0x13fc3ae86fd0546) (w 0xaf428e85bb020a 0x22b41aa818c84b3 0x19c42a9806f1202 0x283c1f1815d080e))) (q (q (w 0xc8419384cd0766 0x13fc3ae86fd04b2 0x10ec21985bb020a 0x5761b1851d008a) (w 0x57460785eb120d 0x11421d86fd0866 0x86c10e887a82bb 0x1d443bc896d04b3)) (q (w 0xc6628f8533144e 0xc6212cc259137d 0xecc1ec8469027e 0x2f42d289270a62) (w 0x16ec08284ff06c6 0x57418f8553002e 0x177c5fe828e8633 0x3fc1998692851f))))) (q (q (q (q (w 0x1bf45c0828f015a 0x11421d83630eba 0x14742dd810509fe 0x2c7a147c3190aa6) (w 0xf8c2328aed061e 0x1bf4293828e8633 0xa3e022843b085a 0xecc38b831912c1)) (q (w 0x14743ae85590c46 0x303c10882bd063e 0x2e0218cc5bb09fe 0xecc213829f0bbe) (w 0x574147831907b2 0x10ec05e85a5020a 0x11637e85bb008a 0x106a05ec26f0601))) (q (q (w 0x78426a4105962e 0x5bc27f415d89b2 0x44417b8337087e 0x13c01684d509ae) (w 0x26f459282db0a6e 0x1c244498b3f0b9a 0xd8c3ae85310b4e 0x16ec28e804517f6)) (q (w 0xa3e37f86fd0bc6 0xb042d2846f11f1 0xa7e2dd8b81000a 0x1c0c47a8a691241) (w 0x13c1d984690b46 0x9dc2c085570b6e 0x16941e885e30b0e 0x13ec2dd8b81000a)))) (q (q (q (w 0x9de37e828f072e 0x14dc0c581f70b09 0x52c27f887502d6 0xaa41128245017a) (w 0xd8c3ae88f91242 0x240438188f50aa6 0x9dc2cf87091126 0xa3c1cb83d10a3a)) (q (w 0x16ec5c086fd0bc6 0x119425341f7810e 0xe5c1e881f70603 0x2e0437e85e3051e) (w 0xc044b041f78b76 0xf442f181f7181e 0x2e0414783970dfa 0x16ec2cf870311ea))) (q (q (w 0xe401d843e83ef 0x7da01bc531006e 0xc7c07c83b3087a 0x16941478397124e) (w 0xe743818b81000a 0x16ec2cf87091126 0xdc28e875d06c6 0x77c0544039853e)) (q (w 0x126404b84148077 0x25ec14140a987ba 0x2a421f8acb0296 0x89401d843b1176) (w 0x258449082a9181e 0xd8c3ae853111f2 0xa7c00285a50b36 0x240438188f50aa6))))))) (q (q (q (q (q (q (w 0x1c0435087091126 0x2c428e82770b3e 0x2e0437e85e307a2 0xe5c01c84350b76) (w 0x178c21a8301051e 0xa3c1cb86fd07a2 0x150a01cc5bb1702 0x284c28f8acb0756)) (q (w 0x1b6c5458265028a 0x1afc0e2896d0c7a 0xf6455389030d2a 0xdc01c83b308d2) (w 0x1a5c4808893073a 0x167c381870911ea 0x169414f82770aa6 0x15c42dd8b81000a))) (q (q (w 0x1d7449385310dfa 0xe5a01bc3630a3a 0x1bf42ef828f158e 0x2e042dd803717f6) (w 0x13f451a40378b76 0x6243df40398882 0x1f7c3ed87a911aa 0x205201dc7e90f1e)) (q (w 0x262a0c4c79900f6 0x16440da825f0666 0x1e7453f87e2836b 0x2fa441441f79012) (w 0x155c1de8b7684cb 0xbc402785e10b9a 0x9de2098a8f05e6 0x1f9413284b50c11)))) (q (q (q (w 0x171c5ed4265907e 0x9dc05d842d086e 0x15cc1ab42838d76 0xc9c19c828f81de) (w 0xa0c3ed87d9053f 0x110435e892f1126 0x1fa2141c4b5086e 0x23442948b670d62)) (q (w 0x1b7414742f1864e 0xc9c19c82f10d3a 0x1652147c7db0fb2 0x236417e886500e6) (w 0xdc431282570f86 0x20143c984990132 0x22f4614872d1002 0x19e434e86dd00a6))) (q (q (w 0x107c25a8a8f05b6 0x994141828f0432 0x10dc22284410b8e 0x2ec00285e1085a) (w 0xa3c10c86bf04ee 0x2ec13285e1096a 0x110421b85c704ee 0x95e002842d088a)) (q (w 0x2d9c23285c30731 0x2032132c81711a2 0x205c19382650cf2 0x17840028257100e) (w 0x9dc21b8441088a 0x3042564257885a 0x9f44bf801884cb 0x1fa200cc3390432))))) (q (q (q (q (w 0xd6430780190a3e 0x14c45e81210bea 0x12d419c841702ba 0x1f6200cca17083e) (w 0x7dc00c8793133a 0x1a7435d86dd114a 0x3042b885c70cf2 0x14e5ed87d88033)) (q (w 0x171c10c88a515e5 0x2ec12b82650032 0x10dc222844104ee 0xc9c4404121885a) (w 0x4843ed87df0fd2 0x12d400c88d100a6 0x1412b80c104ca 0x10dc2e38441088a))) (q (q (w 0x6621682770176 0x13c2f0822901e1 0x2a3c00c82f505ee 0x1f14109876a80a7) (w 0x205c4008815171a 0x84c15584be81e3 0x20fa090c7930f86 0x84c36b883d0a2e)) (q (w 0x11940908b730eba 0x14dc0ce85c301e2 0x8a402980c10b9a 0x11142f080050032) (w 0x10b421b85c70882 0x116200cc2770176 0x112c22781a1034a 0x236432c829107f2)))) (q (q (q (w 0x19ac33986830c82 0x2e7403d82ab12be 0x1d2c398876f0f8e 0x8a4413819d00a7) (w 0x208c40984450f2e 0x9dc05d8019000a 0x10dc2e38a8f05b6 0x20b2078c5e1085a)) (q (w 0x178411480f1008a 0x10b400c84411006 0x20942348a26808b 0x67441640f18f06) (w 0x110440185c701e2 0x10dc40980051046 0x10b400c8277008a 0xc9c46d8108808b))) (q (q (w 0x1f1c078c07b096a 0x204c3cb8825008a 0x110422280191006 0x2ec21684370b8e) (w 0x12dc0da401984ee 0x1e7c3f288470132 0xaac10540459052 0x6d433c8a011252)) (q (w 0xb6c2e38099111a 0x1e72084cc050252 0x6436f84450a2e 0x16bc08480ba8243) (w 0x16bc022812116fa 0x10b421b85c7088a 0x4a400c86df151e 0x18e414e404584ee)))))) (q (q (q (q (q (w 0x81409086e30b52 0x11142f0804506ea 0x10b421b85c70882 0x6436f8a8f05b6) (w 0x6d2022c2770252 0x4263e38a010132 0xb6c585836f1059 0xaac1b78164834b)) (q (w 0x140417c8109034a 0x10b421b85c7088a 0x4a436f80bb05b6 0x138419980c104ee) (w 0x13ac2a884e303de 0x4265478019008a 0x1f643df88d70075 0x178400281090fb6))) (q (q (w 0x10dc2e38441088a 0x30413b80bb085a 0xee00c804509d6 0xec3c7879b12a9) (w 0x154427584e302c2 0x10dc2e38445008a 0x2ec54782db085a 0x1e8a01dc01904ee)) (q (w 0x26fc3cf84690182 0x1e643ca84e50242 0x171c2208445000a 0x209a022c42d086e) (w 0x2bfc411881300a6 0x2952029c1290176 0x1f6c3ec87bf064e 0x12cc02280530fba)))) (q (q (q (w 0x171c22080050076 0x2a3c16d842d086e 0x4a400c86df0176 0xbdc093403b84ee) (w 0x178401d804585ea 0x2dda01dc019151e 0x6436f803b0a2a 0x1f4a00cc03b033a)) (q (w 0x12d4461403b962a 0x1f943dc883f07ba 0x16ec0f28529106a 0x172029c0050176) (w 0x16d202ec5e107d6 0xf241468649018a 0x2c0c00c85e10096 0x17440f98bc6818b))) (q (q (w 0x31658185e1018a 0x210c3dd84b50b81 0x2ddc11480530fd2 0x2c0c02e85370176) (w 0x6401c89c5158e 0x14a45c240538bc2 0x18dc087836d0642 0xa341dd86490196)) (q (w 0xbbc1b082f30792 0x16d45478b0300a6 0xe42f089c5158e 0x1761de80538032) (w 0xda43318ab30a35 0x32e00c85e11612 0x12241b5808f019d 0x4ac5cb84af091e))))) (q (q (q (q (w 0x32c11482f90502 0xe4029819d00ba 0x28d42da8ac7138a 0x7cc06280190bc2) (w 0xbfa01ccb03151e 0x2c0c32980310096 0xc62f080190072 0x155c2bd8c37009d)) (q (w 0x28d42e881f30062 0xc658180190bc2 0x2a3c027804b056d 0xc42a885670aca) (w 0xe458180190bc2 0xc629e8a048033 0xe600c8c0d021d 0x31c258810115d9))) (q (q (w 0x179c2168a1b0912 0x12e45a0883a80a7 0xaac2e186b308fa 0x14ac1de80bb138e) (w 0x1cfc3ac85e70a5a 0x643f582110f12 0x1ef4410845f0d0e 0x251c00c88110faa)) (q (w 0x16d402985e714c2 0x43c21680390bce 0x241c2f3803880a7 0x2bf201cc42d00a6) (w 0x17c288405387d6 0x6040cb8b770ada 0x1241a6850302b2 0x16ac0108b350096)))) (q (q (q (w 0x22459785e70032 0x12618a842d07c6 0x2f3c6088177174d 0x63c281404b8446) (w 0x2cbc0248b010096 0x16ac18784070802 0x10b41f180390042 0x12e21685628093)) (q (w 0x252c00c85e71759 0x250c467804b17ee 0x179c21680190092 0x2d3a024c3e3163e) (w 0x16d413d8503069a 0x126216804913c2 0x288a025c51915d9 0x12c2458b4f0116))) (q (q (w 0xf8c01c842d0092 0x12e2ee89088093 0x17609981c70b05 0x24e202fc14b0e39) (w 0x12642fa408f89ea 0x13d44ac40c5892e 0x32e04b8124818f 0x1b4c4688243099d)) (q (w 0x20bc06187ea8213 0x43e2f58ac68187 0xa8417682eb009d 0x4960dc87b68243) (w 0x43c00c8b6f1729 0x13c41b38b94824f 0x492087c10f0882 0x2e5438383bd024e))))))))) (q (q (q (q (q (q (q (q (w 0x2af427b810f0456 0x1f540ce8b94821f 0x43e55e84f7021e 0x214c092c5e71819) (w 0x193a087c10f0bd6 0x30640db80eb0352 0x42c321866505ae 0x4d4067887b0bf6)) (q (w 0x59c18280910136 0x271c417899b02c6 0x251c22280390fd6 0x1a44181818b0f4a) (w 0x24a448088710d06 0x54c36186710cd6 0x2ec15487d50402 0x179c1de85c5033a))) (q (q (w 0x1cfc3ac852910b2 0x43c40887bd0046 0x8e2b88b990a12 0x1b042c6825f0185) (w 0xce40b5897f04aa 0xe641787eb0132 0xe42c5858f0905 0x7b201cc7eb105e)) (q (w 0x10b401188530a2a 0x572061c10f088a 0x134455867d0b1a 0x1d644b486ad11a2) (w 0x11a419c80170f12 0x13642980c110b2 0x17b40a584b50055 0x1343ea8271126a)))) (q (q (q (w 0x7c01c883b08d2 0x171c3d280c3108a 0x1ef42168445105e 0x30442c810f1022) (w 0x136410802310a6 0xce42f688850df1 0x43c4088845105e 0x7c41d84690372)) (q (w 0x24ac41080c110b2 0x8c42985eb009a 0x9642988a0c8187 0x17b400b84b5027e) (w 0x1fac06186010f4a 0x1e2439f87591256 0x17ac08788110f7a 0x11a40dc8845009a))) (q (q (w 0x30442c801f1076 0x30e410802310a6 0x1b44559861f0fd5 0x15fc0a984b50e3a) (w 0x17ac08787bd0bda 0x6e40118853108a 0x24b406187d5003e 0x8c42985eb009a)) (q (w 0x6341aa86f8809b 0xdcc15186570dba 0x17ac55987eb057a 0x204421b80c110b2) (w 0x12d43de8153021e 0x8c429824d108a 0x1b52061c04d07c6 0x19d436680ad0626))))) (q (q (q (q (w 0x1c740b586d90fd6 0x43400b83210e82 0x20441f180c30f4a 0x9344228437021e) (w 0x1340a980c110b2 0x1ef43ea802310a6 0x33e469871c8187 0x224c075c15d0cf9)) (q (w 0x43619c86711252 0x85403b86dd01d5 0x120441d810d046a 0x5c15e80cf0642) (w 0x21643c4873f0eb2 0xce425a81530182 0x214c1268845105e 0x1b744948a0e80ef))) (q (q (w 0x1e9455987eb0df2 0x30c417833900ee 0x21642f587d502a6 0x13412688450182) (w 0x20443de802310a6 0x252c01b4077821e 0x2d3c19980ff015a 0x3543d28039096a)) (q (w 0x211403b892b0fd6 0x2164026824d086e 0x8c42980c10bd6 0x8e3de810f1022) (w 0x101420080850659 0x174287403987ce 0x1f944ce8828809b 0x42c01a405d8f3e)))) (q (q (q (w 0x87c305407783a2 0x1142061c4b9015b 0x33e19e83a7075a 0x1bd206ac4650815) (w 0x3544b040eb8446 0xad4489830c81ab 0x1e2207fc05700aa 0x3fc086c7810032)) (q (w 0x43e284803681ff 0x49e27c80c90b71 0x113437281431655 0x109408288ec8267) (w 0x84c0998aee820b 0x23d415a85bf0d0a 0x4d649488ae8267 0x3fc23781330c29))) (q (q (w 0xad42df83930016 0x4ce09a88f50386 0x1134001810f03b9 0x8dc1f884750266) (w 0x186433286851252 0xe4c26486bf0386 0x2c47a82b50b7e 0xe10980ff026a)) (q (w 0x23d415a82b30b7d 0x169a001c0031252 0x13cc07040ff93da 0x1bc43f540e1803e) (w 0x8c13f82750f4a 0x10dc4598022821f 0x5fc19c810e8267 0x12442284b5105e)))))) (q (q (q (q (q (w 0x16c413d84f30faa 0x10dc40880230b6a 0x2e4a024c34b0266 0x179c099c8590266) (w 0x3c43d240498092 0x67461887ff0faa 0x4942948859077a 0x208400f81b910a6)) (q (w 0x3c642288110092 0x52c45581f10331 0x43c482802b0d5a 0x1e9401087d508d2) (w 0x6ac27c88df10b2 0xce407880c10bd6 0x20442f688210046 0x6e441d8845096a))) (q (q (w 0x49a00fc049003e 0x3032010c0230bd6 0x9d43ea87a50942 0x2084011827b04fe) (w 0x214c09285b50092 0x7c417842d0042 0x179c2d9401f8092 0x84452c882e8057)) (q (w 0x1e943ea842d0fd6 0x6ac46f8021025a 0x216460688530bd6 0x1242f688210056) (w 0x86011801f09e6 0xaac42c83bd0ffd 0x8444178a4b057a 0x1f543d2842d0fd6)))) (q (q (q (w 0x9ec13f80c904ea 0x17b400f84f30042 0x7e02488210046 0x7c220890f0fa9) (w 0x244409940218046 0x1e92015c023003e 0x2a9c38b8449150e 0xaf441080e11076)) (q (w 0x8c48888590042 0x7e00f84410056 0x8601a8b2f1231 0x16fc16085310c31) (w 0x11bc23686188047 0x130449840238046 0x12619584068057 0x1002060c1cb129d))) (q (q (w 0x5645ac40c98656 0x3861f38087132e 0x2382078c3450909 0x8f42bb410f8006) (w 0x1c243c486b90bba 0x16602b80590b3e 0x1df402c85290f09 0xb6c59f878880b3)) (q (w 0x15602b80550616 0x2a6c4658557088d 0x152092c5e300af 0x2b7202ac0591226) (w 0x154086405985b6 0x1c007887e80ab 0x11c44b2400780aa 0x168c2f98a16821b))))) (q (q (q (q (w 0x88c05780d0824f 0x38400e8279027a 0x21aa057c08712d6 0x3463aa8013002a) (w 0x344096c0190eb1 0x4ce03d8a1e81a3 0x1d24096872f0ea9 0xfac4334135881a)) (q (w 0x1d1c19388c082c7 0x1d3c007801502c6 0x1d24096875501a2 0x13a007c1350e96) (w 0xc6c5aa80a703aa 0x3443a7800f11da 0x49c3aa40158eb2 0x543a583dd025a))) (q (q (w 0xf9c3ac80050e9a 0x145c3a94015801e 0x1d6444481250ea2 0x94c4c4820f0e8a) (w 0x3443a780130022 0x1d5447580150e86 0xf9c0074011825a 0x21c024400f8022)) (q (w 0x5e2008c597087a 0x1fea009c4f50982 0x152c12e401597ba 0x34602a88648093) (w 0x25b2093c05513b1 0x154309412d80aa 0x59602a8614826b 0x17f2013c055004d)))) (q (q (q (w 0x154020416780aa 0x15430b4041801e 0x1542ff4177801e 0x3c30e4179801e) (w 0x1542fa417f80aa 0x1544304181801e 0x3c43d418b801e 0x63e00785f6831b)) (q (w 0x17e20cbc00f0e21 0x3c2fd419d801e 0x6a602a8474834b 0x218a0d5c00f13c5) (w 0x15444141b580aa 0x1540a841b9801e 0x3c3724151801e 0x75602a82c6838f))) (q (q (w 0x3620f2c00f14c5 0x302206cc00f00aa 0x3c23b41ed80aa 0x3c4c341f180aa) (w 0x3c02a81fe83e7 0x7fe02a853483ef 0xa2a102c05516c5 0x81a105c00f00aa)) (q (w 0x1540ab420780aa 0x3c02a870482af 0x15400780aa8453 0x3c02a8a4e8157) (w 0x1540078786847b 0x15400782b88487 0x95602a8462849b 0x95e007805509b9))))))) (q (q (q (q (q (q (w 0x96600780550d45 0xc212ec0550955 0x46a018c00f00aa 0x3e208dc055001e) (w 0x31207cc00f00aa 0x552062c00f00aa 0x21da0aac00f00aa 0x8a007c00f00aa)) (q (w 0x70c0ab402380aa 0x92c20b40559152 0x1a8438488930497 0x54305425f8e02) (w 0x29f42e58a76802b 0x215c436884484cb 0x7ae57a81ea84e3 0x77a13ac43d0815))) (q (q (w 0x9e45ae41df884a 0x2f611180bc84ef 0x163c45586a10495 0x60432881708497) (w 0x6600c801e82e3 0x9ee00c859d106d 0x6660cc81cd0335 0x1bc267832101a9)) (q (w 0x35615e823b1482 0xf4a0cdc57300a1 0x1f400741a5834a 0x7a40be41cd80ea) (w 0x7a644989f882fb 0x1aaa13ecb2f0815 0xffa13fc3c5004e 0x37a140c32908ce)))) (q (q (q (w 0x239a076c06501da 0x284069428382a6 0x18c12840d3827a 0x6ce09a81b2827b) (w 0x4b2145c16b0add 0x8ec10a818d0586 0x1c603d887d00e2 0xfec116815f0d7d)) (q (w 0x1ec49488d107f2 0x28cc0a2818c82bf 0x14bc096815f046e 0xfe423984711252) (w 0x2054399807b11a2 0x11cc238873300e2 0x1ec468892907f2 0xbc1844071902a))) (q (q (w 0x11c380887105ca 0xb8c127402f8e1a 0x130457e414582de 0x5be111888882bf) (w 0x12d449d815d02e1 0x169c0ba8228845b 0x1364305814902e2 0x10437585450672)) (q (w 0x5c63508a031156 0x160a020c04105d1 0x2f7c03f41758a92 0x48c26f407f87f6) (w 0x2d7a04ec09d04a2 0x18ca127cab7113a 0xa3604f82030cd2 0x3cc60c819d0c8d))))) (q (q (q (q (w 0x25cc4ce81410136 0x93c3ef88f31312 0x1c0443887331076 0x8dc4b7870d008e) (w 0x20e410982ab1252 0x6763f987030006 0x20e44b9824f0fbd 0x1c0c3868003008e)) (q (w 0xa3e00c88370b3e 0x20dc127810f1071 0x2cc146410f8032 0xc1c0eb818500c6) (w 0x8dc4798989037e 0x24a4438804712de 0x1c04386819d005e 0x1f7c16e827b0e06))) (q (q (w 0x84c144828f021e 0x18e41d88350556 0x50c03285170225 0x25bc34282910cb2) (w 0x8dc0798063037e 0xc2410987031252 0xaac13d870d008e 0xb6c53b883a80c7)) (q (w 0xc41c806300cb 0x25ea031c27b0e06 0xb940c540b38bba 0x44e092883a821f) (w 0x4d20c2c3e711f9 0x97c2d1419d8a62 0x97e1ef86be846f 0x9ee0318aeb0fe5)))) (q (q (q (w 0x1b52146cb6b0f91 0x14a441c428f8982 0xe4c0e181a8853b 0xf9c06442a181f6) (w 0xa8e5a4883a8193 0x2d82159cacf1075 0x2d140d442b58bba 0xade381802d11ea)) (q (w 0x1c3415b80470381 0x1fcc031828c856f 0xb6c5f3428d95d6 0xac448182b70b4a) (w 0x1c0c47a81130fe6 0x20ec2f187330b3e 0x2dac00c88371072 0x14a45a48838856f))) (q (q (w 0x205441d82b7106a 0xa8e1518814856f 0xa8451442b9853a 0x1f7c4748211131e) (w 0xae441a85e312f6 0x20e415e80630fe6 0x20ec15b87c90546 0xa8600c88370e66)) (q (w 0x18446383f115dd 0x16844c787031252 0x84400c88370542 0x9ec41c4061857a) (w 0x1b9a030c83500c2 0xa4c017812d00d2 0xb7410c8989037a 0x44c29887f30562)))))) (q (q (q (q (q (w 0x1ccc5b588390ec2 0x21c4381868511ea 0x20dc15085a10e02 0x20d403087c90032) (w 0x1a6146883480c3 0x44e1e8842b0c91 0x2502034c0691071 0x291c01b41bd9816)) (q (w 0x1843ef80690bc6 0x15aa030c83b106a 0x48c4f9406987d6 0x19414e411f823e) (w 0x14a4030406580c2 0x9ee29580608247 0x14b40f68a3d0235 0x29ec091829b0e66))) (q (q (w 0x1c0c468870d008e 0x19403088230b42 0x9ec00c88370542 0xb4c0378276851b) (w 0x9de232894f030e 0xa6e09182b31071 0x1f7c36789890fe5 0x9dc0ac8beb1132)) (q (w 0xb4c246870110e2 0x20e414687c9129e 0x11940c3806f0246 0x1c0c46882a11046) (w 0x2dc0a8819084ef 0x80418586ef00e6 0x191431682770f66 0x61c0db813502ca)))) (q (q (q (w 0x29ec14d8465129e 0x48c41c80650e66 0x240438188d1051a 0x11c38086a10e12) (w 0x208c030859d0e1a 0x9ec00c88370542 0x2de091883880cb 0x48e09b80950171)) (q (w 0x5660ac894f1455 0x20ea0c8c1af129d 0x20ca05bc0b7022e 0xfac0af41b78a2e) (w 0xe241c981ec82bf 0x2344296832702aa 0x167c384892f0e06 0x1f42c786f282ab))) (q (q (w 0x167c381892913de 0x624330807084ef 0x20e415e80690f32 0x1fcc03283ef0166) (w 0x167c381892900c6 0x18415080b70f92 0x1c641d8019106e 0x2a4c41c8265036d)) (q (w 0x18c3f9883b0542 0x84400c883700c2 0x62605b87c90fbe 0xb6c4508a730a15) (w 0x99453b8a7d06d2 0x6243cc842f053a 0x21c42b880710fbe 0x20ec032859f0e02))))) (q (q (q (q (w 0x2dc3e480630fe6 0x18600c883700c2 0x1e6421783eb0d15 0x18415380650312) (w 0x1f2403187f31076 0x20ec0308261016e 0x5dc365406180ca 0x1afc048862680c7)) (q (w 0x21c438182110a16 0x85c0c740658e02 0x2de0438ba080e3 0x1fa0c4c0911311) (w 0x6de0b2823d0c5a 0x9ee2c584cb1281 0x88c16a80830a49 0x19e033813c8107))) (q (q (w 0x4f60da821704bd 0x143c09783b90241 0x322090c37f0a26 0x7c42b425f8926) (w 0x2ee05d87fa803f 0x952146c285153d 0x14030429b83ca 0x2cdc57a8b3c853b)) (q (w 0x27241cd80b7132e 0xfe403c823c816f 0x2a40b842a187ee 0x224c350873502ba) (w 0x238c2d187090e02 0x20b41ee84bb101e 0x2aac37b8c2282e3 0xace3f487670547)))) (q (q (q (w 0xacc15bc2f7167d 0x18a42d642b38fd2 0x5c41e882b70b9a 0x1c4c02488431096) (w 0x9242b887a30bc6 0x64002806110aa 0x6c417581f4800b 0x150c0bc86ec8093)) (q (w 0x5e600c8bfa82e3 0x13a0fac12516ed 0x6c644881b10702 0x29ba11bc339046d) (w 0x12e410542b7896a 0x210c19287e88417 0x2de05b84288573 0x21543fe89d10f75))) (q (q (w 0x47403542c38032 0x141a035c45108ae 0x64420411d8032 0xb4e00c87d0858f) (w 0x2152174c0191039 0x6442742f18032 0xbe600c87e685eb 0x1cea17ec0191091)) (q (w 0x6414342ff8032 0xc0600c8728850f 0x9c200ac0190029 0x79c4a940198032) (w 0x5ec1a180c70332 0x31c61284e6818f 0x116c030419989ea 0x7427a80c683cf)))))))) (q (q (q (q (q (q (w 0x5ec00e8198818f 0x34e00e844301a6 0xc6a0ccc65b05fd 0x9bc041427187c6) (w 0xc0e2ce82f08107 0x8f20abc00b02ad 0x164c134423d801a 0x2be22180ae84d3)) (q (w 0x820e6c0090399 0x12640654021886a 0x936006824c8197 0xbc209fc3d9027d) (w 0x11a422a42b98572 0xc66004800e860b 0x182105c58d0415 0xfa4030431b87ca))) (q (q (w 0xc961f68060863f 0x182195c37d00c1 0xe0c030432d870a 0xcde23c80608663) (w 0x18219ec47b00c1 0x11fc030434388fa 0x3960728060868b 0x182071c0e300c1)) (q (w 0x1184030434b88ba 0xce019875a80c3 0x1652065c1370195 0x2940ef434d87b2) (w 0x77e2c6824a814b 0x82a035c58f00d5 0xcdc0f3420b8b16 0x26640f7855e8497)))) (q (q (q (w 0x10ac078804e83df 0xd3e1c7857681e3 0x1f1a1aac2131115 0xf641ee87c511da) (w 0x12ec29f871e86af 0x12ec0eb854086b3 0x1f3428f87d286b7 0xa24127812886c7)) (q (w 0xd9c09287c086cf 0x1c0c3e68a1516e6 0xd9e16987cb0b3e 0x71c0d086670405) (w 0x23cc0b68291060e 0x1efc1ad82dd17e2 0x171412787c10552 0x163c1ec87c51686))) (q (q (w 0x224c438804706ce 0x1c24380870d0d0a 0x1f2c393859f0e06 0x176c2b887cd05a6) (w 0x6861b1829d16e6 0xea101c5290fa5 0xa201dc1a10e46 0xa72014c03b0bba)) (q (w 0x262404886bf06ae 0x1efc01487c10252 0x1c0c01d897d0b12 0xb4c2cf870110e2) (w 0x19c0c740298342 0x6862ee86b48077 0x15c45b980290406 0x2244153804e8407))))) (q (q (q (q (w 0x1c841b1427184e2 0xa410187cf0e46 0x72c12d823e8053 0xedc5948ad309d2) (w 0x2d4c4cf804f1562 0x156c287855d0446 0x80e01481a70982 0x23ec5bb425b9016)) (q (w 0x116101825b008a 0x80e17e851705e9 0x29f212dca770089 0x11412d8b5f0aca) (w 0x23345af8b3e808b 0x88c3748b7684b7 0x2d5a153c25b0052 0x45c153435788d2))) (q (q (w 0x6ac1fd42a78052 0x21f4564812d099a 0x56a1adc07b13de 0x234120824504da) (w 0x23616689851216 0xfac4ed80a30681 0x56e19281e68147 0xd060bc8ad50405)) (q (w 0x1de0e8807704f9 0x9f60bc8b6b0405 0x7321b3c721003d 0x5b446381c30a42) (w 0x541aa89550cd6 0xf641b382c70976 0xb741a082e905fa 0x9f416982ab05f2)))) (q (q (q (w 0xd0c2e140158176 0x80c0bc85e9002a 0xdc57582f0802b 0x28aa00ac203002a) (w 0xd1401a41c38686 0xc5c210427d867a 0x5e4127801e85a7 0x2b40f94015802a)) (q (w 0x56e1a1815a815b 0x1ff200ac0150405 0xcac0f3417983ea 0xbf621785628407) (w 0xd2a18bc33103cd 0xd2198c03501c6 0xd0628687690656 0xd5619684c50a19))) (q (q (w 0x79446482310c15 0x4b408b802900ea 0xa741ec894117be 0x2ddc296852b0e6e) (w 0x43a118c59d0e02 0xe540f3410f85c6 0xd2a1b3c31b0812 0xc6c1b3836990e6)) (q (w 0x4e609c81f686cf 0xdae25a853b0e3d 0x7a13ac32f04e9 0x10940c2436d9692) (w 0x9d6043827486df 0x20ba1b8c4890b91 0x1e943f587ff133a 0x169c380887106e7)))))) (q (q (q (q (q (w 0x1244166836d06de 0xdb608b837105aa 0x26a21b7cbe30ff1 0x20444178335092e) (w 0xcd62d387010d42 0xc1c18481370271 0xdb40758b988273 0x612075c11716d6)) (q (w 0xb5424880eb0872 0xda450d40eb86e2 0xb420c2c31b0912 0xdcc16ac48906ce) (w 0x167c380887106e2 0x30120c2c0eb030a 0xe2c3ff43098422 0x26041c3812c86cf))) (q (q (w 0x26417182d102fe 0xd9429680a9066a 0x214c3f5882f06e6 0x6141b887d50f4a) (w 0x438086a110e2 0x3ac2d0870b123e 0x1724085808a8003 0x12240008a1b01d6)) (q (w 0x97a000cad5003e 0xdcc045c5c9059e 0x12242cf870110e2 0x1f52085c001086a) (w 0x1bc045812906ce 0x3ac244810b1436 0x600f8001086a 0xaa4514806f045d)))) (q (q (q (w 0x84421c84890b92 0x407587d50fd6 0xc4418985128003 0x22e2e482d70396) (w 0x412000c001003d 0x2b3c000410587c6 0x4e43d240018912 0xb542e4410b90a6)) (q (w 0x10408541858912 0xcd405484b51642 0x214c41787a5108a 0x1c0435087091126) (w 0x1b4c4a4870d008e 0xb441c3859d0e06 0x122414785c90552 0x61414480010492))) (q (q (w 0x2a61f380eb1732 0x3ac085c6c90fa9 0x72e0c68254830b 0x8d4519814f0d8e) (w 0x214c3d281cf0ffe 0xdc415487d50e7e 0x3ac2ce87031252 0x10e401c40a98152)) (q (w 0x2e6201cc4890152 0x100404280390116 0x10e424480eb0ee6 0xe600f83e70152) (w 0x10d4200832f16f5 0x1bc08540858912 0xe404284350d4a 0xe61f3801f01d6))))) (q (q (q (q (w 0x12a2045c273018d 0xf8c20080850202 0x7a042c489084a 0x41c042806f030a) (w 0x286c21283e31602 0xe44ee80010072 0x12245678ad50002 0xd54072854c8003)) (q (w 0x216262837a8073 0x126a054c14f038d 0x22540a2406380c6 0x22ec10240c78d1a) (w 0x20a441f87e506de 0x4063ae885c81d7 0x2e0a083c2df1449 0x85403840db81b6))) (q (q (w 0x42e2af808c80e3 0x5161a1831f03cd 0x137a0c2c46b0ba5 0x92624c8205822a) (w 0x84410d839300a9 0xcac5bd40558b1a 0x56a12fc343028a 0xf644f4415b865a)) (q (w 0x9fe13f8576859f 0x952168c1f70a5a 0x158402742d582fe 0xc4e196814485af) (w 0xd2c19580e30069 0x38e4a7831f028a 0x84402a81fd03a9 0x90c18389af03c2)))) (q (q (w 0x56c167849f03ee 0x1cfc28485bb09a2 0x240438188d10da6 0x11c38086a110e2) (w 0x24bc1d282890e1a 0x66a02ac59d0e12 0x154197c8450672 0x171c417841117be)) (w 0x20842ce8709125e 0xab 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2072789),(1,229256563482677),(2,631425591254474176301477593212),(3,23576857594774246886965257),(7,2804103276281033015300),(8,959377233696678041),(9,1058472919515340958),(10,1917048),(12,139653412667430),(13,145140367032329),(15,2080888),(16,959382182841122972),(17,14943574136288721600516),(19,1842014031989407748),(20,17114234932),(21,1085496718316462281),(22,207266330951709),(23,1697890048558907423),(24,1765473183786131486),(25,139102986346669),(26,13691617436),(27,1917053),(28,1085496715363180634),(29,119997324857331061260197892),(32,2877975834164675854366),(33,544986138285875268),(34,140203236188212),(35,3547457),(36,72846562340409222574235817),(37,140204712976571),(38,596759038692835039703073423528),(39,13825851550),(40,1477227412391010374),(41,124259243876533),(42,23204159856796684005214165265927160322008868700215),(43,140754603090107),(44,1396220891536728102),(45,130857454854359),(46,93700606421159527641382971),(47,195724143550532),(48,990907380299677786),(49,427889248835059742),(50,113949191490397101273571381),(51,1396149973036474387),(52,14429905049),(53,856739739850376759401481920540),(54,124824616366432827151122451),(56,218256615301124),(59,7969952818726497132709),(63,6896702644716395833221429242036242),(64,544968543817728020),(65,9334971336238478729369),(66,15973834957),(68,972894631594729629),(69,8855477597407708258457),(70,626461739957447016202626285720),(71,8781690634857973473449),(78,93696215524059499268030495),(79,10256777031044749778962),(81,118761685852313),(82,9445881501856065781943),(84,14647124667724764323844),(85,841824919413230137012828405778),(86,124835942883499306549469188),(87,7896165840781384687769),(89,140204712616119),(91,7933059317933486186649),(93,12483231802),(94,959370087005331609),(96,139103053521067),(97,227054654545955),(98,1783477685348655150),(99,508963386433093679),(100,120960776315081),(101,15975290243231277899801),(102,544989436820758578),(103,856753038034392526921084239943),(104,31132717794871621934268420),(105,8523301086746266378393),(106,940942035619001954950856482852),(108,27505866567068587129004036),(109,1414180314733256735),(112,959366238378991769),(113,9335110965419515936858),(114,102815008776282),(115,855784546662342809),(116,1148536116775182519),(117,465557790401028305486838020058830422294532),(118,1270046982769172501),(119,1612349146651091017),(120,118210990293150),(122,175926021586973),(124,15385147557460670873604),(127,4464472393944639283225),(128,1053968764762734642),(129,544989436485001269),(130,140754602877141),(131,1441214007192543279),(132,1032497610104032958599930724420),(133,626462647463481979415767195826),(134,1531292598487629901),(135,215509514051639),(137,9445818451460476879000),(139,17114833077),(141,6896247072506069346547671505321988),(142,131957033337000),(143,1540278907021287455),(144,76775460533160478512660650),(145,1261038134314082324),(146,17114734779),(147,31132717731821227151081476),(148,102266796671027),(150,1747438439814627332),(151,76773726363573865208463530),(153,13134464626585258762265),(154,1769956437951479812),(156,792315780175081872368882360324),(157,1297054836638056472),(158,69288098611140460453352136186829979652),(159,409874297281257480),(162,139102650974298),(163,1477242805352472646),(168,342296114151784466),(170,2515318406497789395488630710173700),(171,22971509232241996432949276),(172,1139513522210021541),(173,16980467802),(174,1612345298024710191),(175,1058472920455012533),(177,15503909065),(178,1783467236833591300),(179,1805985234970443780),(183,1058472920119435445),(184,4132570630348928827422),(185,10847144907794660253730),(186,8892389116999288619184),(187,220457316237342),(188,1148556459149066298),(190,100067035119783),(191,213860246470686),(192,217708537167902),(194,4464521940138549551129),(195,1531274456680013844),(196,170434436227127),(197,215509513912350),(198,213857293451268),(199,218255339962372),(200,1139539913173590187),(201,8781690634857772032165),(202,544989436484968501),(203,216056316706820),(204,12214247429),(205,12101573080139958919238),(206,1769983375986360324),(208,140204713009383),(209,563016479579480093),(210,30829305680793253087166468),(211,140203504623791),(212,28110846098317549125206020),(213,1751946989861617668),(214,1085496716369977517),(216,9408911463509426397355),(217,22971214034791723016847364),(218,255041944849009797557095907332),(219,3791291394540506469262222596737340354397880324),(220,3136257270044453732370),(221,1342130966160039973),(222,881449881593178787760650494003),(223,11807303349947760787501),(224,21475344429),(225,139100771754074),(227,1787979085415464964),(228,13209003790334295916614),(229,508925451469733892),(230,3136288795242315137045),(231,139650460450867),(233,8892389092256921264297),(234,307032101584111000490510352388),(235,175925887361063),(236,1333126515751460872),(238,6369414459848786694579663816376346),(239,15237474523479162675251),(242,213861655527428),(243,120960373571674),(244,233659576467559),(245,7527113854721564467354),(246,37480131907816965250711556),(247,968374537346736281),(248,382843905034723349),(249,124835942883499305005760516),(250,140204645892283),(251,34155032438489284604035076),(252,544989436686442532),(254,162730741145638),(255,37480832956149360251600900),(257,1058466872805662810),(258,4464535452037144649759),(259,767553957406898157617884225540),(261,56830784611920710303703909464086380548),(262,968389381894627481),(276,6652907672143294846633571762028569),(278,886396200846194710691126198302),(279,120960776315028),(280,631421964218342042129538916420),(283,36573806514022314444136503),(286,3136257265096450080786),(289,4095654622004349616158),(292,4464521941238262538271),(293,117112082874458),(294,11363577193310118510612),(295,140204713058487),(298,213312839319556),(299,36574175426384689040138244),(300,32705069103504498339286810189331334589155639443460),(301,17114734775),(302,1769956439092584452),(303,1139539912770936922),(304,140203236450487),(305,7010587006258583486614),(306,140204713009339),(307,108208158978402740492623910),(308,129206777757868),(312,9408911461311208661179),(314,8117526771866264838297),(315,544982289055391773),(317,544989986441961492),(318,14832468058),(319,61146779990761728292828561327259877380),(320,1531273906924200013),(321,11363577185613537157145),(322,140203773485214),(323,101716906541208),(325,4464575970687882436630),(326,1076489516377096350),(327,1058472920119468215),(333,508961185597636612),(334,2089050),(335,108210962428585053182926921),(336,6896247071901495585128682184916996),(337,1153061708514181278),(338,846779546430947482),(339,140202162446388),(345,9445881522198909255734),(346,140204712976567),(347,544992185868279858),(348,9298194941127789527099),(353,1135009371954053173),(354,1711436583582212125),(355,15436021862),(359,186923084324941),(360,7464206541841031285745672782053380),(361,118761685934230),(362,4169315466720074498052),(363,8670897558983346995354),(364,138552223965370),(372,14228062292),(376,16912449656),(378,16107110512),(380,12214796342),(382,15503909017),(383,983045),(384,9298194943330705801340),(385,25234997372),(386,3858478138927955857347893337263999988885848085),(388,1080992565643616307),(393,139103993258074),(395,1058466872805679194),(396,2804103276281033039890),(397,14295916634),(399,14430134362),(402,1728602),(405,129206375243866),(406,15772246106),(407,812165441046766230979440451657),(408,8117513260516687315034),(410,9371909869723993202767),(411,14832803930),(414,14832738394),(415,1468229559387799623),(416,8781708649255543210074),(417,16980353114),(418,14832345178),(421,120960373178458),(422,12544920987185862844436),(423,1657386792661917744),(424,11363577188362450542617),(426,15973834842),(427,563016479982395451),(428,1612347497383583817),(429,6896781861998245549019748106444804),(431,12544930002089819013140),(432,140201558532283),(433,138554170048564),(437,1612350795918467145),(441,11438125357665502019736),(444,138554170310740),(452,544986138151632964),(466,1477241706377764937),(468,1486246157524500555),(474,959367338091905177),(481,544994384287326263),(486,7969916788280345002120),(505,1878047779428147236),(511,1531274456680013892),(513,1612350795918204966),(519,544987237797503046),(520,544986138151632969),(524,12617996332615760011289),(586,1531274456545697812),(590,1148557008905388090),(591,12617982821817884532767),(593,1711499812279394396),(594,138551216799855),(606,15386196902770717016099),(609,563016479982395465),(642,108208159095515022501929030),(645,1396149973036736534),(678,132507192090782),(682,3136275285543548690457),(686,140203505017034),(687,968378385771700377),(693,118211594346649),(700,1711436583984865309),(702,1135017065582338117),(708,140204713009335),(739,14363033683),(754,8523301090044801261718),(758,139652205445189),(759,4464575984433589985302),(760,544986138285875220),(769,1387141674136051732),(771,66526158405709),(773,227055728476210),(775,3252489),(776,6863008549516302106706),(781,229253879078947),(785,231453774987314),(792,3186967),(798,3186971),(804,1153040265822584984),(805,4464494916890578559001),(806,3186983),(815,3186987),(822,1612349146650828835),(823,11438116335072815579174),(827,127008023060630),(829,4464553466435654311989),(834,3416379),(838,1612350795918270511),(839,11806425146921314607145),(841,118761685950662),(843,3416411),(844,3187015),(845,3252551),(847,4464526443738177118233),(848,3383639),(855,1387141674538803236),(860,3481969),(863,229254751731762),(865,169328750534697),(866,828761849185239188),(873,3416421),(877,3187055),(889,544982289659535380),(890,15772328114),(892,13209012797537443446854),(895,17047568509),(903,1396149973305188390),(906,229255087276082),(909,1878059873988993079),(910,195719982514212),(912,140204713058535),(913,17114734827),(941,139102986535093),(942,15705358435),(944,208915598581789),(948,1071985919098577069),(952,968389381894693023),(965,6936791021115223081113),(1045,1085496718383702182),(1070,66527030820914),(1075,127008023134409),(1076,846777347407716521),(1077,66527366266918),(1078,66527836299302),(1079,1085496718316200105),(1080,3383607),(1082,13208364209366475661353),(1084,132506923622569),(1086,11363577184513824161817),(1094,11437373172956055093273),(1097,3481959),(1100,918837140468826260),(1108,1603335349118509092),(1112,828762948696719399),(1116,2531449),(1117,1540287703517159503),(1118,108211478892380371997573199),(1119,186931338715141),(1122,8781708652557031366857),(1124,66527030706212),(1128,3416405),(1131,3136315827835799674905),(1134,1040432131384615062),(1136,3407993),(1137,9298122893429356421191),(1138,11438125366461595041960),(1140,544968543952085028),(1142,14430150806),(1145,170428262178854),(1146,3416445),(1148,68727597662268),(1152,3481897),(1153,208915598639163),(1154,12544177830023884349465),(1162,66524614721568),(1166,127007687401655),(1167,3514649),(1169,8458532399486750099253676430778418),(1170,118761685434451),(1172,3416373),(1175,3481929),(1181,196819494158374),(1183,196819964190790),(1188,23892639749),(1190,129208120172722),(1200,208915598639157),(1201,196819964190758),(1207,169328750534692),(1211,131955623436372),(1213,140754602647735),(1220,170428262178838),(1223,68727597662261),(1224,17114316911),(1228,968374537346662553),(1230,1396163717200535577),(1231,140203505017022),(1234,131957100544084),(1237,1531274456948449348),(1238,1071985919434211494),(1239,1396176911071592495),(1241,9335110951675620638893),(1242,963886874597425235),(1243,1148520721666203814),(1248,1878054926186668085),(1251,139650460467263),(1252,968391031027835033),(1255,17114734823),(1257,1441214007326769193),(1258,1657386792661942313),(1271,1387155418031472669),(1272,1387155418434150429),(1274,1333126515751460900),(1276,196825936937063),(1278,12101446958458664722457),(1279,1261054626854281224),(1281,1540292101295194191),(1290,1878059875398467634),(1292,1396148323769171990),(1300,544968543817842708),(1301,139102986395829),(1302,12765570287955625025562),(1305,1387141674135920659),(1307,1396146124410445846),(1308,100065961246871),(1310,229253677752355),(1313,9408920472356874223670),(1326,1333127614860410916),(1333,1878051627853299762),(1335,544989437089210418),(1338,169328347856941),(1339,17114833086),(1341,12545227169837714227229),(1344,66527634800690),(1345,102266125508775),(1349,7018411948854286449054533474811925),(1362,1531292598890307604),(1363,1711436583985127484),(1364,1139513522209980564),(1366,831994842449396930543895257113),(1367,1878054926387961875),(1368,140203705983159),(1373,12617982821817884336153),(1376,129208119943343),(1380,169328347734036),(1381,108209781791925588034134052),(1382,1540278906820091926),(1384,1148547113099509926),(1390,1396149973036736550),(1391,169331434946613),(1396,544989437089194034),(1397,16980517051),(1402,112162871140533),(1404,13135468926553383272468),(1408,972895731106373791),(1420,131953878605882),(1421,837768498012176421),(1422,1135009372893577279),(1431,14832804012),(1437,1612347497383321641),(1439,17114734782),(1443,1751958532250755109),(1451,68727597662267),(1453,1040435979809628329),(1455,140201558532279),(1461,16980517045),(1467,16913400042),(1468,12544200348022960726045),(1471,102761830983068566870712357),(1472,17047716074),(1480,102265185853589),(1481,17047617661),(1484,17047617770),(1487,93096659740909767536058418),(1490,972895731307626654),(1491,118211795599518),(1496,1135006073419169829),(1497,1441185969578876976),(1501,36573142359167619555549221),(1504,1135024768069632083),(1509,1860040527677186101),(1510,139649251942449),(1513,131956831395942),(1514,841875396936855634204349661252),(1519,544982289659494429),(1521,1080963973643755579),(1525,846777347407683748),(1526,990909030104211609),(1532,15503909077),(1536,138554169589859),(1538,131957100298294),(1541,13134523170631635591189),(1542,17047715953),(1549,13134523184377678299157),(1551,93701049016916508178088039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2462923 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9544d786db0a8d 0x14c3ea82770422 0x1cfc28484d10982 0x14e3f580011042) (w 0x3d42698add03a9 0x14ac2ba819b060e 0x15402988450382 0x21c439f85bb0fd6)) (q (w 0xa2438680470e02 0x1674384892f074a 0x952029c0011042 0xc2a02ac5470db6) (w 0x1f5429689050366 0x15401e81fb1456 0x1424268815b059e 0xe9438680470e7e))) (q (q (w 0x2f7c4178709125e 0x167438188d10bda 0x20842e3841108ca 0x20bc19788110002) (w 0x20442ce8709125e 0xc1a01ec0011042 0x7942ba81f90466 0x57c3ea825500ea)) (q (w 0x56c1ec86f317be 0x167438680470e7e 0x1a02ac0011042 0x1e9407a830b026e) (w 0xd7419983eb041a 0x14ac2ba85730336 0x154422853d0a5a 0x1c340238053007a)))) (q (q (q (w 0x1c2449783a50bda 0x204400088210b3a 0x2f7c08f82d4800f 0x208439f85c7105e) (w 0x9dc12a403d83c6 0x1f541ec81c280a7 0x192a02ac27717be 0x23407187d507b2)) (q (w 0x89c10689b30f4a 0x15409a810f0fd6 0x14b4295819b0666 0x1c16d803d07d6) (w 0x1c24497873f074a 0x20442ce87010d42 0x1e00085ed1042 0x8cc48a82490275))) (q (q (w 0x59c0f2864703f2 0x14b4482825500ea 0x56c1678a2b0faa 0xd7c2088bdf08ca) (w 0x234439f85c7105e 0x2084408859d0e06 0xba01ec0010bda 0x79404f81f90466)) (q (w 0x84412a864b0c62 0x19c51587d50a16 0x1c04438873f0fd6 0x2f7c379840d0b3a) (w 0x4410841108ca 0x23603487a4805f 0x38e0af87d50c96 0x20840ad83d9005e))))) (q (q (q (q (w 0x2aa43ea402f8002 0x6ac379806f039a 0x154096814b0282 0x258c296852b03f2) (w 0x224c39f8845096a 0x214c408859d0e12 0x2044017803c80ab 0xb52017c0010bda)) (q (w 0x8cc186403d866a 0x7dc32381f90276 0x1d419a816703ca 0x1f54296890504aa) (w 0x11940ad82cf1456 0xd7c2088bdf023e 0x234439f85c7105e 0x11c38086a10e06))) (q (q (w 0x2084408859d0e1a 0x43e01780010bda 0x94c0a0815302e5 0x19340f2809f03f2) (w 0x95432580750c62 0xb8c17287d50422 0x21c439f87eb1456 0x1bcc206859d0e02)) (q (w 0x2084208846517be 0x56c1ec80e30002 0x154268802f021e 0x214c4088b99000e) (w 0x1e00085ed1042 0x5543ea832502dd 0x214c408873f0b76 0x1fc0f2862a805f)))) (q (q (q (w 0x1c0c468815510ba 0x6da02acbdf0b3a 0x7dc0618bb30a5a 0x27402a82cf066a) (w 0x234410c899d00ce 0x11c38088710e06 0x1565ef859d0e1a 0x1f540b7803304d1)) (q (w 0x20842e3841108ca 0x36c19a81f68067 0xbc16780331766 0xd7c5ef80550fd6) (w 0x1cfc2dd85c7105e 0x11c381868511a2 0x214c408859d0e1a 0x1ffc00085ed1042))) (q (q (w 0xf0404a818a8067 0x51c3d2825d03b6 0x10bc149829700a2 0x108c20e80d70666) (w 0x1cfc1a1831f0696 0x1c2449787030d0a 0x262404888f30432 0x1462ce870110e2)) (q (w 0x2f7c42e80670535 0x86402883d90de6 0x167438088710e7e 0x156111894c80a3) (w 0x9540fd8b470521 0x73c5d982ab12de 0xf645ef80550faa 0xcc02887eb0626)))))) (q (q (q (q (q (w 0x24a439f8b990a12 0x1c3402387030d0a 0x208442988110b3a 0x1c3ff80010bda) (w 0x514195875a8067 0x2b412a40518686 0x144033c3d917be 0x1cfc2ba8bb30faa)) (q (w 0x12d438680470e02 0x24bc449829f105e 0x1f5203fc59d0e12 0x1cfc02881f300a6) (w 0x504033859d0e02 0xa7c417807f12c6 0xcc42284b503f2 0x24bc380873f1732))) (q (q (w 0x20442ce87091126 0x42f6882110a6 0xba019c0070ffe 0x1cfc2e38bdf007a) (w 0x42f6882110a6 0x1ffc16f82e1138e 0x1d40f28ae8805f 0x1543ea81cf04aa)) (q (w 0xc4c1ec86f317be 0x204439f8b99005e 0x42f6882110a6 0xbe0038033138e) (w 0x2f7c3ea83d900a1 0x5fc417825504ee 0xbc422836b053e 0x1ffc01982e105be)))) (q (q (q (w 0x1cfc5cc85ed000e 0x16743848893125e 0x441088531022 0x1afc5bf88a8800f) (w 0x7a017c6d311a2 0x6440904007800e 0xce11282cd1456 0x60401ec11f14f5)) (q (w 0x14610b8071047a 0x1a7a029c2250215 0x14b412b835b0b1e 0x7c451440558a56) (w 0xe441c983fe80cf 0x1fe1a7827e80eb 0x29ec12a409f8a5a 0x2b7429681d481af))) (q (q (w 0xb8c0f0830701ea 0x127c167824303f6 0x14242dd84d102b6 0x127c0e140db8512) (w 0x86c0ef87d5036a 0x1cfc066867b155e 0x14f4071c6a1003e 0x1cfc06d8845096a)) (q (w 0x36e350887111a2 0x42e08f82490615 0x274c0fe815303a9 0x78c0f089f514f6) (w 0x1ef4100810b0486 0x13040ad808f059e 0x1cfc28485bb09a2 0x43e29b8289003e))))) (q (q (q (q (w 0x47e166815917d5 0x28f40288c0b06bd 0x1b4c2e3873f019a 0x1c04350870311a2) (w 0x20842ce870d008e 0x14b4028c01f105e 0x1c0435085c71406 0x12d400f882f0b3a)) (q (w 0x10406b41358a7a 0x804085804182fe 0x1f540e1811f0f7a 0x43c422853d026a) (w 0x1cfc50180db0fd6 0x240438188d10b8e 0x11c38086a10e12 0x20bc410859d0e1a))) (q (q (w 0x1f5206dc289003e 0x11ac0c3803300fa 0x56c26080011042 0x2b2460d845280fb) (w 0x6343ea80df029e 0xe9c019820b0c7a 0x103c29682550136 0x1f41688497159a)) (q (w 0x13040ad849f059e 0x1b4c39f800706a6 0x1c0c34b892911a2 0x1a8443887090d72) (w 0x214c410859d0e02 0xce144801f0002 0x211425a868d01c5 0x224c38185c70066)))) (q (q (q (w 0x20842ce87010e12 0x214c06d801f105e 0xce00080071732 0x44408580131799) (w 0xbb42f240df803e 0x2b044ea804f0f7a 0x2b3420780910742 0x37c168839f092e)) (q (w 0xd4c0ad807d059e 0x1c0c468873f000e 0x1c0435087090d72 0x20842ce870d008e) (w 0x1f600f800110a6 0x7ec0eb82bb00fd 0x47c3ea805101bf 0x1c34023873f06a6))) (q (q (w 0x12d42e388bd0fd6 0x14b438086a11126 0x20bc2ce87090d72 0xf40204051803e) (w 0x1ef4100816900fe 0x12d445e852d00a2 0x1fac03e88450032 0x1c1a980db0066)) (q (w 0x23442e3873f1732 0x1c2444986b90e06 0x1c3402387010d42 0x214c41788210b3a) (w 0xce144801f0002 0x86404e89af05a9 0x1cfc4e387eb14f6 0x1b201ec7ff003e))))))) (q (q (q (q (q (q (w 0x8f40f680d90442 0xd7c2f880b50652 0x914137806f0f4a 0xaa40a5814d047e) (w 0x27d453d830b03fa 0xb7c0f081d9020e 0x234438085c70e7e 0x1c3402387091202)) (q (w 0x1b0c3ea82230402 0x20842ce87031252 0x35a020c01f105e 0x90c2a382e10db6) (w 0x130404787bd0082 0x1cfc28485bb09a2 0x1c34023870311a2 0x1a842e38a030a6e))) (q (q (w 0x20bc410859d0e02 0x2140414041803e 0x27c44ff87d50f4a 0x5fc307801b04aa) (w 0x24a439f83530302 0x14dc385891f0e06 0x1c0435085c71406 0x7c41788210b3a)) (q (w 0x60c02088450a7a 0x1b6056812c80a3 0x1f613681090652 0x73c0664085896a) (w 0x29ec0e08085011f 0x171c39f805105c2 0x11c38188d10e02 0x20bc410859d0e1a)))) (q (q (q (w 0x10442284b5003e 0x3dc2f840518ffe 0x216157830d01e6 0xb8418581190409) (w 0x1ef4100808505aa 0x104422853d00a2 0x1cfc0038a03007a 0x21c438188d10b8e)) (q (w 0x1c3402387010d42 0x214c41788210b3a 0xf63ff801f0002 0x274020c52b05a1) (w 0x271c3f58a7b0432 0x1463ff801f0e7e 0x110c041801d0799 0x27fc49f87a50666))) (q (q (w 0x183c5ad801b108a 0xb7c10081810f7a 0x2143ea832105b6 0x1044f88bdf14f6) (w 0x6e00f873f06a6 0x23a00ec201013d 0x211425a81c100fa 0x29ec00e87bd0026)) (q (w 0x14400d811105c2 0x171c39f800706a6 0x1ae4381892911a2 0x1c0443887091126) (w 0x1c34023870b123e 0x214c41788210b3a 0xf43ff801f0002 0x33200dcb990066))))) (q (q (q (q (w 0x1fac53d82190416 0x1ffc00f873f138e 0x1e9402a87d4803b 0x214c39f808b11ba) (w 0xe8c2074051803e 0x12d445e407d8742 0x27543de8051108a 0x14ac048801d00fa)) (q (w 0x6c01f8acd0a5a 0x171c5cc8007007a 0x1ae4381892911a2 0x1a8443887091126) (w 0x167438680470e02 0x4429882f1042 0x3c200dc033003e 0xce02982ed05d6))) (q (q (w 0xf600381630035 0x1e92018c1970061 0x8fc03782790246 0x1c2c48f81591552) (w 0x4541854051859a 0x1443de82010516 0x86c3ea803105ca 0x1afc557820f0422)) (q (w 0x1cfc38680470e06 0x97c2cf84b507b2 0xf442287eb1042 0x2e6400d800110a6) (w 0xb340ac878a80a3 0x96415087d50f4a 0x1afc557820f0422 0x1c34023889311a2)))) (q (q (q (w 0x14b425a83d90e7e 0x1ef438487030da6 0x14400c88750cda 0x1c2444988530fd6) (w 0x97c00088210b3e 0x211425a8b990036 0x234402a403d807a 0x167c381808d1252)) (q (w 0xcc3ea80518e7e 0x4429803d1042 0x26b2019c0070036 0x249435f403d8692) (w 0x2443ff82190e06 0x14dc01e8845096a 0x23cc0b089890856 0x21c401987ff0fd6))) (q (q (w 0x2e6400d859f0e02 0xccc2104053800e 0x14c33b8845127e 0x10ac3f589890122) (w 0x1c0443887091126 0x1ffc003801b0b3e 0x15d418540538066 0x167c3868047026e)) (q (w 0x7bc17d405585c2 0x44402a87a50abe 0x1afc3ea82210062 0x1c0438180510186) (w 0x12d43ff873f0b3e 0x2084429831307b2 0x58c42280330002 0x1c5cc801b00a6)))))) (q (q (q (q (q (w 0x27541d0807e8063 0xa8423582590402 0x73c11089990f4a 0x1c041ec80c30d7e) (w 0x1cfc386804711a2 0x224c49f84b50ffe 0x1ae438186d30a5a 0x106a028c1610e12)) (q (w 0xccc0288055863e 0x21140188019127e 0xcc410805302c6 0x224c429842b06a6) (w 0x6c000859f0e12 0x2bac003c01f000e 0x6e072834a8033 0x6fc04e86070039))) (q (q (w 0x171c41787eb0faa 0x644e381291042 0x24a443886a1008e 0x1c0c380870d11a2) (w 0x1c5b580010b3e 0x108c2178a38803b 0x5141a5831500aa 0xf0a018c343063e)) (q (w 0x1fac42687ff07b2 0x7400080311042 0x3042e240338032 0x130428785e90b86) (w 0xce00380330a92 0x1f541ec84b50329 0xc441087eb108a 0x400e8b6b0066)))) (q (q (q (w 0x2de200ec01f000e 0x8f4018c3d908d6 0x1b4c4688523099e 0x2a043818215042e) (w 0x54c1ec84b70b46 0x27c40d5812c8067 0x186c028c5210a46 0x169c38189290d7e)) (q (w 0x12dc39f81cf0faa 0x31451640538ffe 0x8f40c780d908d6 0xfdc07d815080ab) (w 0x12dc02a84cf07f6 0x1f6291852107b2 0x213400c8b6b00a5 0x14e0008821000e))) (q (q (w 0x1b203fc32300d9 0x1fc07f83f7071a 0x1b61ec8017027e 0x1ec51980ab0101) (w 0x20bc03a81fe80ff 0x27c45cf8a7500d2 0x643ff81cf0556 0x168c38188d11252)) (q (w 0x142400e85710b76 0x1f5400088210e7e 0x7c029800716d6 0x660cc8726800f) (w 0x240058af90e4d 0x3b45164009801a 0xf64468869707f2 0x761d881708017))))) (q (q (q (q (w 0x14e423871b0fc9 0x1a3c14980dd0349 0x1a034c219020e 0x176c02b4075822e) (w 0x439089a480af 0x2382040c0070342 0x19c474405380a6 0x301402985170462)) (q (w 0xaac14e83d90252 0x127403a87210052 0x1c04081a10096 0x1c04184860a8097) (w 0x1842029c75d0b46 0x42e38053024a 0x1d7403a80070052 0x1943ed40538096))) (q (q (w 0xf6418486be80cb 0xeec2d1870300ca 0xa74000805706c2 0x12c3ae80750052) (w 0x29dc16d85dd0b9a 0x19202bc00700a6 0x205c2cf870903d2 0x15c0948ae90eba)) (q (w 0x29dc2e682db0a6e 0xa74000875d00a6 0x1d400380290bba 0x1a447940538096) (w 0x1f843fa82ab05ba 0x1afc02bc4b9096a 0x1c0443887030d0a 0x171c075870d008e)))) (q (q (q (w 0x252438086a110e2 0x1962d187030da6 0x15e25a8057107d 0xf643b889f9102d) (w 0x14dc02b86bf07aa 0x19453b85cd051a 0x11c4a482650252 0x1b4c342889310e2)) (q (w 0x1c0c38487010e1a 0x402987230b46 0x1c01485dd053a 0x2692025c04b00ea) (w 0x438186bf07b2 0xad43ae824f053a 0x1624059849d0426 0x1c03a80290096))) (q (q (w 0x14e00a804b8b46 0x27bc0dd865f04a9 0x19ac34386af0522 0x182c31182dd0556) (w 0xb1c05d80c7096a 0x1c8c0d0826505ea 0xbe410880530a12 0xf6417f80750052)) (q (w 0xa74000804b05d2 0x162400a4001800e 0x6003804b0002 0x1e0e6827b0471) (w 0x23441678a75147a 0x16342d087031252 0x85c11e81bc8097 0x1b4c0258a3d10ba)))))))) (q (q (q (q (q (q (q (w 0x168438188d10062 0x6c428740318a5a 0x14e1ee81028097 0x1c0a02bc3d91369) (w 0x3f40f6402f805e 0x1e9c4fe87c280cb 0x84438a40678f1a 0x1d63f287cf107e)) (q (w 0x13a040c4f51189 0x13e18b834b01ca 0x2702041c8b90505 0x1c0c494861b00a2) (w 0x2e02028c4b70b46 0x1ec12640858002 0x43d18bb117aa 0x1e9415e807e8117))) (q (q (w 0x234404582c50b8e 0x1684381892911ea 0x208404287d510de 0x2f040ca407f803e) (w 0xdc00087e91802 0x20c3f540858faa 0x2143d288790f7a 0x7c41087d500fe)) (q (w 0x20e000836280ff 0xe843548699067d 0x1e9c03380ff155a 0x24bc298808310de) (w 0x1f0c193859d0e12 0x15c43e987c50f1a 0x1fc0b1840d09a2 0xf5448e40678002)))) (q (q (q (w 0x1c0c3fe88d107f6 0x15f403d85a100a2 0x439e884b0f46 0x1eea028c163006e) (w 0x43d1880f0266 0x2161f5828e8107 0x1e443f683f311ad 0x20c0018b1b0f56)) (q (w 0x168c38180850da6 0x1460b1805110de 0xc40c80850fdd 0x207c2d087030a3e) (w 0x403f806700a2 0x1254032835080a3 0x234449485210a46 0x219c40785a10e06))) (q (q (w 0x1ec42e83d507b2 0x212c60087a30422 0xdc000873d0fd2 0x1963ea805100fe) (w 0x15543dd84ef00b5 0x15243f487a3101e 0xff2015c0010056 0x6ac0dc812d08e2)) (q (w 0x21f413d885d07b6 0x2b2418f8599041e 0x24a45528533058a 0x168438188d111ea) (w 0x1e94260807b0032 0x1943ea80510056 0x41bc401980fe 0x7c00c88208057))))) (q (q (q (q (w 0x3f43014019939e 0x46c26781ed07ea 0x85436988d11252 0x2a0438185210a46) (w 0x1eec5d885a30066 0x34a019c0010e7a 0x433d87e904e6 0x203c01785a080a3)) (q (w 0x401980510afa 0x20b44258c011782 0xdc00087d50032 0xce07c8702805f) (w 0xbe00c82fd005d 0x263a028c00110b1 0x3e41aa405b88d2 0x234445f85490162))) (q (q (w 0xbc00c85a30e06 0x208400c82fd00a2 0xbe00f8019939e 0xbc00ac7230029) (w 0xcc2ce40198032 0x8f45dd88c8805f 0x4b40d5885d042e 0x186c29981a30a62)) (q (w 0x12d4019c5a70e06 0x64028873f108a 0x25ec3f440658faa 0x1afc5e582110ffa) (w 0xa42d187030e02 0x1d7414e83d90bc6 0x403287230032 0xa402d829c8033)))) (q (q (q (w 0xaa00cc0650032 0x6600c88210e46 0x217451e8217001d 0x7a007c59d0e06) (w 0x6600c80150032 0x162c25c810d000d 0x2401940078b1a 0x24a429980070da6)) (q (w 0x1e2d0870311a2 0x2142004c7d500a2 0x414e83d90062 0x640048029000e) (w 0x1c4bb881e800f 0xbd2003c0010032 0xbc400c80098a52 0x132003c001000e))) (q (q (w 0x152426083d109da 0x3ec07e823a8033 0xaf403882348057 0x15e40b2892902a6) (w 0x23d4299873f0a62 0x21643de859f0e06 0x2e02018c7d50002 0xc4429800110f2)) (q (w 0xce2a483548063 0x2132026c0010585 0x2164018851f0066 0x4606800110a6) (w 0x178c082882c8063 0x4943fe80530002 0x43918c01053a 0x1c045e5817880a7)))))) (q (q (q (q (q (w 0x1c029885080b7 0x14e00080310052 0x19639181250fed 0xf7435f82111485) (w 0x9c415e882915be 0x19442387f90ab6 0x1c0c49480030a3e 0x1c014829d0b3e)) (q (w 0x267a029c0530062 0x4741a3806586c2 0x29740b08ad109c6 0x212c260855b009a) (w 0xa43dd8bb10a2e 0x1fa2033c0010ae2 0x5840bd899f00b2 0x157418a800115a2))) (q (q (w 0x166000802916ee 0x19a02dc00100b5 0x24042b8803100b2 0x167c38088710e12) (w 0xbcc4cf403180a6 0x14a401840138026 0x163c007403180a6 0xaf44b082350056)) (q (w 0x1ef425a81530a62 0x24a44a48533108a 0x167c38186d311ea 0x3e3ea80510062) (w 0x8b410882070d7d 0x1c0c25a813d10d6 0x1c0443887091126 0xc4422402b8b3e)))) (q (q (q (w 0xf7403886be80a7 0x1662cf8703096a 0x2c045d3854d0091 0x71c35f82110fd6) (w 0xf9c21280d5029e 0x15e40b28059105e 0x12d436985331252 0x23d429880030ffe)) (q (w 0xd2a024c59f0e06 0x1194024831b0072 0xc5c089610ffe 0x1b4c47a89490faa) (w 0x1c029859f0e06 0x4028800f0062 0xda007c0511726 0x442180498e46))) (q (q (w 0x14e000884317a6 0x20b41ee805b0b4d 0x439184b5053a 0xc40148053020a) (w 0x19e00785e3000e 0x1c65af83cb0149 0x3c391803700cd 0x1d6294807480cf)) (q (w 0x175a001c0031631 0xa1c050807b850a 0xbbc11389b704d6 0x2ddc0b0816b0fd2) (w 0x1eec5d8804d14ba 0x13600088510052 0x44419d80df0055 0xa1407784d70392))))) (q (q (q (q (w 0x1fa417785d71322 0x16c51e87fd0422 0x20b41ee81030d7e 0x224c35c84b5053a) (w 0x252438680470e12 0x1c0c36988510a5a 0xae00081830b3e 0x142c3f481a71749)) (q (w 0x24fc25282db0262 0x106c04883330a0a 0xac1f1842511da 0x1c244498901009a) (w 0x19c2cf870110e2 0xc4007802900a6 0x1d2015c001000e 0x109407480d50152))) (q (q (w 0x14c40b280591052 0x15e429480030a66 0x23d449489490056 0x19c2cf87030da6) (w 0x3c14e802900a6 0x92a001c031000e 0x14cc0ce40078636 0xa600087fc801f)) (q (w 0x20b2015c0010f75 0x440740318002 0x14e0008842809b 0x207a02cc00110a1) (w 0x43d1405b8002 0x1d600082f080cf 0x212a03fc0010fd1 0x439e40838002)))) (q (q (q (w 0x22e000866e810b 0xc02046c00105b1 0x45bb408f8002 0x27e0008302813b) (w 0x722050c001183d 0x413340a58002 0x2ae0008c008153 0x15f2056c0010a09)) (q (w 0x41a640b38002 0x2ee00084a4816b 0xaca060c00111c5 0x400240c58002) (w 0x31e00081f4800b 0x2c72069c0010571 0xc5c16b40018002 0x7a00dc01b0072))) (q (q (w 0x35600180150006 0x35e18f832d03cd 0xb4a06dc42b095d 0x136a053cb01014e) (w 0x8a400b816903b2 0xa8c21280a681bb 0x36c0958b3e81bf 0x80a06dc3d10226)) (q (w 0xc7c2b540e3863e 0x3a61d4830481cb 0xc7c13e80e30661 0x36432f81dc81c7) (w 0x366236846f025a 0xc03a80d50011 0xd2a004c22b0007 0x1a06acb011722))))))) (q (q (q (q (q (q (w 0x109419b84010622 0x113414a400787c6 0x55c10f80c30286 0x11b42008321099e) (w 0xac4481846508de 0x1a1442284b50a66 0x1c0c38086d311ea 0x1c00481830b3e)) (q (w 0x1441f184250ffe 0xcdc06a822e800f 0x54206ac42507c6 0x5340e386bf0442) (w 0x10040b283210e3a 0x2d5c232846f08da 0x1ffc3de84b50a66 0xf8c21280d5108a))) (q (q (w 0x167c38186d31292 0x1c0443888e5000e 0x1e02880070b3e 0x35a007c00f0315) (w 0x2d5c01b846508d2 0x14400388210ffe 0x32621a80c8800f 0x135420c853f0039)) (q (w 0xb9c0b680d1036a 0xf7c4468a19146e 0x1afc44988710d42 0x168c38187090e02) (w 0x98a00ec2190132 0x5c49d87bd02c2 0x24406488110672 0x1e9416d80bf0172)))) (q (q (q (w 0xb407d80f706e6 0x1cfc18d81a917da 0x1c244498465105e 0x1c2c48f870110e2) (w 0xfbc42285330726 0x8840c640178006 0x1afc061812d005b 0x1cfc00b83dd08de)) (q (w 0xe4c3808007105e 0x12d429987ff16ae 0x5e422859f0e06 0x30c23981f30259) (w 0x14cc00b85c71042 0x167c5ab87010726 0x211439f87ff096a 0x1a4a003c051000e))) (q (q (w 0xc21c89c9061e 0x1f659d807c802f 0x1a05cc5e301b5 0xbc3ca40498092) (w 0x178c03880de817f 0x94404a80d080e3 0x16a04ac2190e1e 0xadc018801715d2)) (q (w 0xa7412d807f0432 0x1c8c04184bb0052 0x3260248053000e 0xc4002801d00fd) (w 0x20c25d80850ae2 0x252002c0670e46 0x224c43883e106b2 0x1c0c3848701142a))))) (q (q (q (q (w 0x13410c82dd0b46 0xa7400280b9018a 0x178c3918083010a 0x1c01480c900ce) (w 0x1922002c04900a6 0x584048826b05ee 0x16c49d8417086a 0x32c59d807d036a)) (q (w 0x234434b88930d42 0x1c24380870d0da6 0x83c10f82210e06 0x7408085a700fe) (w 0xf4405c803107ba 0x12ec0428571053a 0xac2f187230106 0x37200ec06700a6))) (q (q (w 0x1c401880c10196 0xd6403680a100b6 0x24bc449852310e2 0x1c0438688d11202) (w 0x1342d387030e12 0x2142b8829d003a 0x1c8c04184bb0052 0x14c002802b000e)) (q (w 0x1602480c900ce 0x7639c802f1035 0x5940e3802d0c15 0x1fe425a8533025a) (w 0x11bc2368949107e 0x23b2024c29d0946 0x1743f2806d8312 0x20a202ec5290ff2)))) (q (q (q (w 0x12d410f8a6f054e 0xa7441f87f90092 0x23d43698701000e 0x24002859f0e06) (w 0xf9c5f640498a52 0x12402e800300e3 0x23d443884a308ca 0x142cf87030e02)) (q (w 0x128c23489768093 0xa742cf870311ea 0x1260248005000e 0x17600180e1011d) (w 0xa741ec82a701a5 0x5c03ec05b0012 0x5e00380490052 0x1b4c38e832100ed))) (q (q (w 0x2f4381814b011a 0x4402e859f076a 0xc221804900a6 0x2f7c08380548023) (w 0x8840e58025055e 0x12d414080c3019a 0x1a5c023802587ba 0x1c0c380870d11a2)) (q (w 0xa74008805b013e 0x14c0148059010a 0x5c0188005000e 0x9bc45840118092) (w 0x14c06980a90446 0xc14e803107ba 0x169c04887091126 0xf74008804d0bde)))))) (q (q (q (q (q (w 0x1c14e80170062 0x4602480530052 0x1fc0d380a7174d 0x2441998989015a) (w 0x14c21288ed0d26 0x1c04449887100fa 0xa400385a70e12 0x100a00bc049000a)) (q (w 0x95202ac1b5024e 0x5fc13582db01ea 0x24ec0ae809102c2 0x2141008055082e) (w 0x1c0435087091126 0x88c2d3870d008e 0x1560018053096a 0x8408382a910d1))) (q (q (w 0x8b41f381b50112 0x217411080550056 0x1c0404284b50186 0x1c3402387091126) (w 0x10d403f80530b4e 0x1a8445d83dd0006 0x14c02c85a70e02 0xa7438680cb053a)) (q (w 0x169c3808871133a 0x9402d402180ce 0x234434b80470042 0x169c38187010e1a) (w 0x1640298029010a 0xc4003829d000a 0x860248011002e 0x1fc02980550459)))) (q (q (q (w 0x224c35088bb097a 0x1c0404980970132 0x169c2f787030e12 0xa741ee800500b2) (w 0x440338031000e 0x14c01080c1009a 0xda002c0170092 0x9d401a40078032)) (q (w 0x20aa008c003165e 0x1524260850f1506 0x1427681750412 0x14003803707a2) (w 0x143a00ccb93002f 0x984040803d02fa 0x62010c55b0982 0x960048005008a))) (q (q (w 0x1f940cf82190521 0x16f4294850f17c6 0x1a1425180359632 0x5c2cf870311ea) (w 0x64002855b0982 0x1200bc037004a 0xa745c940198066 0x1200cc019004b)) (q (w 0x130c3f7403397f2 0xd5c410403d8fda 0x6400b8033007a 0xb406c40178e46) (w 0x30c237846d025a 0x2d5c15883dd0a66 0x1a1439f87ff105e 0x14242cf87030e02))))) (q (q (q (q (w 0x5e00b87230032 0x11401a40199726 0x242ad84a30982 0x1c0c47a86850032) (w 0xdc00b80050b3e 0x11200cc051002f 0x1b402d402d8012 0x1c0435f887107b2)) (q (w 0x29bc2cf80310e06 0x86414e87230156 0x1400c802d00fe 0x272019c0170052) (w 0xcc00280190042 0xd616d899e8043 0xc41ee84f51246 0xa6a01ec55b053a))) (q (q (w 0x274c022c09b055e 0xf401580011312 0xc41ee86bf0156 0x86414e80850042) (w 0x1400c802d00fe 0x1c0443887030052 0x1642cf870d008e 0x1bca010c0170066)) (q (w 0x51c02d81650076 0xabc156833311da 0x30c055806915a2 0xa7404284d10d7e) (w 0x24bc38186850432 0x58438680470e12 0x1c0443889890122 0xb403f80590b3e)))) (q (q (q (w 0xf64476805a8077 0x44c480910076 0xb403f829d0116 0x13438088710052) (w 0x64019859f0042 0x1a2010c005002e 0x22c0008989008a 0xc41ee8a6f0186)) (q (w 0x1a1443880470042 0x167c38187010e1a 0x1fc10c803300b2 0x21400284d1005a) (w 0x6414e80170052 0x1605b80028003 0x12d438e8aaf02a1 0x7aa00bc3270da6))) (q (q (w 0xc94030804f0656 0x74c01c827d0033 0xdc010c003044a 0x2082014c0510002) (w 0x2c4016c73f005e 0x411280e10052 0x1b12014c0510006 0x21c000822504de)) (q (w 0xc9400d40338006 0x89401c80188037 0x6bc15240198006 0x6419e827d15ea) (w 0xc00080370072 0x74416580108077 0xb400183b5017a 0x4601d80b10002))))))))) (q (q (q (q (q (q (w 0x17a003c029000d 0x9d420588990642 0x2b2a01ec003010e 0x147c44c85430296) (w 0xebc375803d090e 0x14cc43a86f90046 0x23d44808893096a 0x1ef43f588450da6)) (q (w 0x167c38187090e7e 0x15c40008087000e 0xa4008803b0886 0x2c401d802d0006) (w 0xfdc232801a800f 0x17b441085c70dfe 0xcc2ce870311a2 0xa4003800101ca))) (q (q (w 0x204426188208023 0x1c01480110066 0x48418e81ac8023 0xdc16481af025e) (w 0x1c40018225165e 0x6e00180110002 0x211426085490681 0x14c400c8017068a)) (q (w 0x1fac37f8761005e 0x1cfc3de88111042 0x167c38188f50036 0x2c400080070022) (w 0x62003c0510052 0x494000401184fa 0xa003c007002f 0x9b4001401b84f2)))) (q (q (q (w 0xa616480028047 0xa016c2250005 0x91c001402f8482 0xee00481d48067) (w 0xa01ec0e70005 0x2bc0014045854a 0x12600481b68007 0x92004c009054d)) (q (w 0x2c400e4025800e 0xf403d401d800e 0x1bd201ec0c705de 0x15604e804f805a) (w 0x940038001003a 0xf4028401d8a52 0x7414e8050804b 0x740128000807b))) (q (q (w 0x17600e8050804b 0x2f7c05984310145 0x2abc305821b0092 0x1c0403f80850162) (w 0x14b4295870311a2 0x1402d83d900b2 0x167c01e8001005a 0x160038025003a)) (q (w 0x14c2ad804b0ab9 0x27400284b3096a 0x1c00e805d0002 0x127c0da81de800b) (w 0x86c10e800300b6 0x1a3411b860b009a 0x1fc02c8085096a 0x1c0435087091126))))) (q (q (q (q (w 0xf7400380250b3e 0xe01e801d0062 0x1bc14c81930065 0x267c05a850f062a) (w 0x4c2ad855d00b6 0xc02984c1009e 0x404e805d000a 0x742cf870311a2)) (q (w 0xe01e801b000e 0xa244e980f50075 0x16410080850002 0x21d2002c01d000e) (w 0x267c02984b50176 0x14b400282db00a2 0x1fc02c809d0a56 0x1c3402387091126))) (q (q (w 0xac00380250b3e 0x2001c01d0006 0x13c00040058042 0x1aa009c037000f) (w 0xaa4017401b86ee 0x20845528aa700de 0x167438188d111ea 0x4c000802d0046)) (q (w 0x13643f0401d800a 0x52434d821b019e 0x5942088a6b098e 0x1d8403983910542) (w 0x71407c8aa51356 0x208423483d9154e 0x23d434b88931292 0x1c0c38486d311a2)))) (q (q (q (w 0x4c002801d0b3e 0x6a002cb93081a 0x1a9c31f8305075a 0x9c0b384bd14d6) (w 0xfdc03983910632 0x211405f8761057e 0x15c2348aa5154e 0x23d446880010512)) (q (w 0x252438488930d2e 0xc2ce87030da6 0x142400088210042 0xdc5c98013000a) (w 0x143918976800b 0x3a4545401b8026 0x9c0b386a70c7e 0x234434b8aa50722))) (q (q (w 0x1c0c16082bf001a 0xa242ce88f90712 0x361ec84690002 0x1414e85090036) (w 0x6bc0224005806e 0xe4071801b8052 0x34410401d8002 0x1c284801d0043)) (q (w 0x6400d827c803b 0x3a00cc0010072 0x1a845658abb1176 0x1c040a889011126) (w 0xca403c80730e12 0x10c2f885a7096a 0x21143d2882f08d2 0x1441087bd0e7e)))))) (q (q (q (q (w 0x1c00e80190006 0x5c002c0371726 0x360068976801f 0x1414e8509000e) (w 0x42002c037001e 0x426085490ed2 0x14240038021000a 0x5c002cb93006e)) (q (w 0xa74284800c800f 0xdc0038013000a 0x494003c051000b 0x402a800d8002) (w 0xec07e82a0801f 0x70409c8aaf0436 0x175c55882db00fe 0xa24088803f050a))) (q (q (w 0xb3c1ec8001010a 0xa74001806711a2 0x11ac0054011896a 0x5dc03182d50c7e) (w 0x1a34004807e8017 0xa2400540139126 0x1c0c14e80850002 0x16743848013081a)) (q (w 0x3402c800f00b6 0x1142005c005000e 0xe9c0b58aaf04b2 0x294436807f075a) (w 0x214005853b0012 0x1c2444986970da6 0xf6425a885d0022 0x1c340238053053a)))) (q (q (q (w 0x3402c859d0e06 0x14007805b000e 0x2e1ec81848013 0xa7c020853d05a9) (w 0x2400880311176 0x224c49786b9010a 0x11c38086a10e12 0x12d442e800b0e1a)) (q (w 0x1c0c029829d07b2 0xc033805b0b3a 0x3c003800d00b2 0x26006809d000a) (w 0x21401d80350271 0x2c144852d00b2 0x234416780090002 0x1c34023829d0e06))) (q (q (w 0x16400180670b3a 0x3c02d8007001a 0xe7c0324003800a 0x2400380010006) (w 0x1d4000c00d013a 0x54000801e8007 0x417a40058002 0x18529000a)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u33 := (R u97 Z1640 97)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462923 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4102,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u32 Z1181 32),(R Z2164 u122 122),Z3331⟩,⟨Z446,(R Z1422 u96 96),Z2361,Z3579⟩,⟨(R u70 Z664 70),(R u32 Z1595 32),(R Z2695 u114 114),Z3858⟩,⟨(R (R Z950 u67 67) u81 81),(R u97 Z1890 97),(R Z2906 u118 118),Z4009⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z4122 u63 63),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u57 Z1235 57),(R (R Z2221 u111 111) u123 123),Z3385⟩,⟨Z506,(R Z1476 u125 125),(R u112 Z2474 112),Z3658⟩,⟨(R u7 Z704 7),Z1693,(R u54 (R u50 Z2759 50) 54),Z3900⟩,⟨Z1013,(R u7 Z1965 7),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4029⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4155,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1318 u122 122),(R u112 Z2266 112),Z3467⟩,⟨Z556,(R u32 Z1497 32),(R u121 Z2525 121),Z3724⟩,⟨(R u1 Z795 1),(R u97 Z1774 97),Z2819,Z3940⟩,⟨(R u54 (R u6 Z1073 6) 54),Z2017,Z3200,Z4049⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1365,(R Z2327 u125 125),Z3521⟩,⟨(R Z602 u5 5),(R u32 Z1537 32),(R Z2641 u123 123),Z3792⟩,⟨Z898,Z1833,Z2846,Z3986⟩,⟨(R u7 Z1129 7),(R u57 Z2083 57),(R u112 Z3296 112),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4108,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1202,(R Z2168 u122 122),Z3339⟩,⟨Z466,Z1428,(R u112 Z2367 112),Z3602⟩,⟨(R u70 Z674 70),(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2700,Z3862⟩,⟨Z963,(R u54 (R u6 Z1915 6) 54),(R Z2911 u118 118),(R Z4013 u63 63)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4128,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R Z1263 u73 73) u81 81),Z2253,Z3401⟩,⟨(R (R Z521 u67 67) u73 73),Z1481,(R u112 (R Z2483 u111 111) 112),Z3689⟩,⟨(R u71 Z717 71),(R u50 Z1710 50),(R u54 (R u50 Z2764 50) 54),Z3909⟩,⟨(R Z1027 u5 5),(R u7 Z1973 7),Z3095,Z4033⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4159,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1322,Z2276,Z3488⟩,⟨Z569,Z1512,(R u54 (R u50 Z2548 50) 54),Z3749⟩,⟨(R u1 Z806 1),Z1780,Z2833,Z3957⟩,⟨(R u70 Z1089 70),(R u112 Z2042 112),(R (R (R Z3209 u118 118) u122 122) u125 125),Z4054⟩⟩,⟨⟨(R u1 Z379 1),(R Z1372 u123 123),Z2335,Z3548⟩,⟨(R (R Z628 u69 69) u73 73),(R Z1560 u63 63),(R Z2646 u123 123),Z3823⟩,⟨Z905,Z1842,Z2855,Z3992⟩,⟨(R u71 Z1148 71),(R u121 Z2102 121),(R u112 Z3304 112),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4112 u63 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1220 57),Z2185,Z3372⟩,⟨Z474,(R Z1450 u61 61),Z2372,Z3615⟩,⟨Z686,(R u97 (R u65 Z1673 65) 97),(R (R Z2750 u118 118) u125 125),Z3868⟩,⟨(R (R Z977 u28 28) u52 52),(R u54 (R u6 Z1924 6) 54),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4018⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4134,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1277,Z2258,Z3422⟩,⟨Z527,(R u32 Z1485 32),(R u112 Z2487 112),Z3710⟩,⟨(R u71 Z729 71),(R (R Z1745 u66 66) u114 114),(R u54 (R u50 Z2770 50) 54),Z3919⟩,⟨Z1045,(R u7 Z1978 7),(R (R Z3099 u122 122) u123 123),Z4038⟩⟩,⟨⟨⟨Z315,Z4163,Z315,Z315⟩,(R (R Z1345 u28 28) u59 59),(R Z2297 u61 61),Z3501⟩,⟨Z577,Z1517,Z2594,Z3775⟩,⟨(R u50 Z858 50),(R Z1797 u67 67),Z2837,Z3969⟩,⟨(R u70 Z1100 70),(R u112 Z2054 112),(R (R (R Z3260 u111 111) u123 123) u125 125),Z4060⟩⟩,⟨⟨Z424,Z1405,Z2346,Z3568⟩,⟨(R u6 Z642 6),Z1575,Z2681,Z3830⟩,⟨Z919,Z1851,Z2859,Z3996⟩,⟨(R u71 Z1155 71),Z2124,Z3318,Z4080⟩⟩⟩,⟨⟨⟨⟨Z162,Z4118,Z162,Z162⟩,(R u57 Z1229 57),(R (R Z2195 u44 44) u59 59),Z3378⟩,⟨Z484,Z1456,Z2395,Z3642⟩,⟨(R u7 Z695 7),(R u97 (R u65 Z1682 65) 97),(R u54 Z2755 54),Z3879⟩,⟨Z1001,(R u70 Z1946 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4023⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4138,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1293 u28 28) u58 58),(R u112 Z2262 112),Z3437⟩,⟨(R (R Z550 u28 28) u44 44),(R u32 Z1492 32),(R u57 (R u50 Z2497 50) 57),Z3716⟩,⟨(R u32 Z751 32),Z1754,Z2807,Z3931⟩,⟨(R u6 Z1060 6),(R u71 Z2000 71),(R Z3103 u123 123),Z4044⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4167 u63 63),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1351,(R Z2302 u61 61),Z3512⟩,⟨Z590,(R Z1531 u96 96),(R (R Z2618 u52 52) u59 59),Z3783⟩,⟨Z882,(R (R Z1823 u44 44) u52 52),Z2841,(R Z3977 u63 63)⟩,⟨(R u7 Z1120 7),(R u57 Z2070 57),Z3291,Z4065⟩⟩,⟨⟨Z434,Z1415,(R u112 Z2356 112),Z3574⟩,⟨(R u6 Z650 6),(R Z1581 u96 96),Z2691,Z3839⟩,⟨Z931,(R u97 Z1883 97),Z2890,Z4005⟩,⟨(R u32 Z1168 32),(R (R Z2140 u44 44) u58 58),Z3323,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4103,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1186,Z2165,Z3333⟩,⟨Z459,(R Z1423 u96 96),Z2363,Z3589⟩,⟨(R u70 Z667 70),(R u32 Z1601 32),(R Z2696 u114 114),Z3859⟩,⟨Z951,Z1892,(R Z2908 u118 118),Z4010⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4123,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u121 Z1246 121),(R (R Z2222 u111 111) u123 123),Z3386⟩,⟨Z507,(R Z1477 u125 125),(R u112 Z2475 112),Z3661⟩,⟨(R u7 Z706 7),Z1704,(R u54 (R u50 Z2760 50) 54),Z3903⟩,⟨Z1019,(R u7 Z1967 7),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4030⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4156,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1319 u122 122),(R u112 Z2267 112),Z3469⟩,⟨Z557,Z1499,(R u121 (R u97 Z2528 97) 121),Z3733⟩,⟨(R u1 Z798 1),(R u97 Z1775 97),(R Z2830 u63 63),Z3949⟩,⟨(R u54 (R u6 Z1076 6) 54),Z2023,(R (R (R Z3205 u118 118) u122 122) u125 125),Z4051⟩⟩,⟨⟨(R u1 Z370 1),Z1369,(R (R Z2328 u111 111) u125 125),Z3522⟩,⟨Z616,(R u32 Z1539 32),(R Z2642 u123 123),Z3803⟩,⟨Z900,Z1835,Z2847,Z3987⟩,⟨(R u7 Z1130 7),(R u121 Z2093 121),(R u112 Z3298 112),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4109,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1210 u96 96),(R Z2169 u122 122),Z3341⟩,⟨(R (R Z468 u66 66) u73 73),Z1433,(R u112 Z2368 112),Z3611⟩,⟨(R u70 Z676 70),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2726 u61 61),Z3863⟩,⟨(R (R Z973 u28 28) u52 52),(R u6 Z1918 6),(R u57 Z2926 57),(R Z4014 u63 63)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4129,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1269,(R u112 Z2254 112),Z3412⟩,⟨(R (R Z522 u67 67) u73 73),(R u32 Z1482 32),(R u112 (R Z2484 u111 111) 112),Z3696⟩,⟨(R u71 Z720 71),(R u97 Z1721 97),(R u54 (R u50 Z2765 50) 54),Z3911⟩,⟨Z1032,(R u7 Z1974 7),Z3096,Z4034⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4160,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1336,Z2280,Z3491⟩,⟨Z570,Z1513,(R u50 Z2551 50),Z3754⟩,⟨Z845,(R u97 Z1783 97),Z2834,Z3959⟩,⟨(R u70 Z1091 70),(R u112 Z2045 112),Z3246,Z4057⟩⟩,⟨⟨(R u1 Z385 1),(R Z1374 u123 123),Z2336,Z3563⟩,⟨(R u6 Z635 6),Z1571,Z2678,Z3824⟩,⟨Z907,Z1844,Z2856,Z3993⟩,⟨(R u71 Z1150 71),(R u121 (R u97 Z2104 97) 121),(R u112 Z3307 112),(R Z4076 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4113,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1223 57),(R (R Z2191 u44 44) u59 59),Z3373⟩,⟨Z478,(R Z1451 u61 61),Z2374,Z3616⟩,⟨(R u7 Z688 7),(R u97 (R u65 Z1676 65) 97),(R (R Z2751 u118 118) u125 125),Z3874⟩,⟨Z981,(R u54 (R u6 Z1925 6) 54),(R u121 Z2942 121),Z4020⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4135,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1286,Z2259,Z3427⟩,⟨Z528,Z1487,Z2488,Z3712⟩,⟨(R Z735 u111 111),Z1746,(R u54 (R u50 Z2771 50) 54),Z3921⟩,⟨(R (R Z1051 u69 69) u81 81),(R u71 Z1991 71),(R (R Z3100 u122 122) u123 123),Z4039⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4164 u63 63),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1346 u28 28) u59 59),Z2298,Z3505⟩,⟨Z578,Z1525,Z2613,Z3776⟩,⟨(R u50 Z860 50),Z1799,Z2838,Z3971⟩,⟨(R Z1105 u118 118),Z2060,(R (R Z3261 u111 111) u125 125),Z4061⟩⟩,⟨⟨Z425,Z1409,Z2348,Z3569⟩,⟨(R u6 Z644 6),Z1576,Z2682,Z3833⟩,⟨Z921,Z1852,(R u54 Z2862 54),Z3998⟩,⟨(R u71 Z1156 71),Z2126,Z3319,Z4081⟩⟩⟩,⟨⟨⟨⟨Z164,Z4119,Z164,Z164⟩,(R u57 Z1231 57),(R (R Z2217 u111 111) u123 123),Z3380⟩,⟨Z490,Z1457,(R (R Z2407 u48 48) u63 63),Z3645⟩,⟨(R u7 Z697 7),(R u97 (R u65 Z1684 65) 97),(R u54 Z2756 54),Z3881⟩,⟨Z1002,(R u70 Z1949 70),Z3052,Z4026⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4139 u63 63),(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1295 u28 28) u58 58),Z2263,Z3439⟩,⟨(R (R Z551 u28 28) u44 44),(R u32 Z1493 32),(R u57 Z2499 57),Z3718⟩,⟨(R Z761 u48 48),Z1763,Z2812,Z3933⟩,⟨(R u6 Z1063 6),(R u71 Z2003 71),Z3158,Z4046⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1353,(R (R Z2323 u111 111) u125 125),Z3514⟩,⟨Z596,Z1534,(R (R Z2619 u52 52) u59 59),Z3784⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),(R (R Z1824 u44 44) u52 52),Z2843,Z3980⟩,⟨(R u7 Z1122 7),(R u57 Z2074 57),Z3292,Z4066⟩⟩,⟨⟨Z437,Z1416,(R u112 Z2357 112),Z3575⟩,⟨(R u6 Z651 6),(R Z1584 u96 96),Z2692,Z3840⟩,⟨Z933,(R u97 Z1884 97),Z2891,Z4006⟩,⟨(R u32 Z1172 32),(R (R Z2141 u44 44) u58 58),Z3325,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4104,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1193,(R Z2166 u122 122),Z3335⟩,⟨Z460,(R Z1426 u96 96),Z2365,Z3591⟩,⟨(R u70 Z668 70),(R u32 (R Z1608 u28 28) 32),(R Z2697 u114 114),Z3860⟩,⟨Z952,(R u97 Z1895 97),(R Z2909 u118 118),Z4011⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4126,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u121 Z1249 121),(R u112 Z2250 112),Z3388⟩,⟨Z510,(R Z1479 u125 125),(R u112 Z2477 112),Z3665⟩,⟨Z709,(R u50 Z1705 50),(R u54 Z2761 54),Z3905⟩,⟨Z1022,(R u7 Z1968 7),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R Z4031 u63 63)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4157 u63 63),(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1320 u122 122),(R u112 Z2268 112),Z3470⟩,⟨Z559,Z1500,(R u121 (R u97 Z2531 97) 121),Z3735⟩,⟨(R u1 Z800 1),Z1777,(R Z2831 u63 63),Z3951⟩,⟨(R u54 (R u6 Z1077 6) 54),(R Z2033 u48 48),(R (R (R Z3206 u118 118) u122 122) u125 125),Z4052⟩⟩,⟨⟨(R u1 Z373 1),(R Z1370 u123 123),Z2329,Z3524⟩,⟨Z622,(R u32 Z1540 32),(R Z2644 u123 123),Z3817⟩,⟨Z902,Z1837,Z2849,Z3988⟩,⟨(R u71 Z1139 71),(R u121 Z2096 121),Z3301,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4110,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1213 u96 96),Z2170,Z3351⟩,⟨(R (R Z469 u66 66) u73 73),Z1434,(R u112 Z2369 112),Z3613⟩,⟨(R u70 Z677 70),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R (R Z2747 u118 118) u125 125),Z3864⟩,⟨(R (R Z975 u28 28) u52 52),(R u6 Z1920 6),(R u57 Z2927 57),Z4016⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4130,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1274,(R u112 Z2255 112),Z3415⟩,⟨(R (R Z524 u67 67) u73 73),(R u32 Z1483 32),(R u112 (R Z2485 u111 111) 112),Z3707⟩,⟨(R u71 Z723 71),(R u97 Z1724 97),(R u54 (R u50 Z2766 50) 54),Z3915⟩,⟨Z1034,(R u7 Z1976 7),Z3097,Z4036⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4161 u63 63),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1339,Z2283,Z3498⟩,⟨Z574,Z1514,(R u54 (R u50 Z2560 50) 54),Z3756⟩,⟨(R u50 Z849 50),(R u97 Z1786 97),Z2835,Z3961⟩,⟨(R u70 Z1095 70),(R u112 Z2048 112),(R (R (R Z3258 u111 111) u123 123) u125 125),Z4058⟩⟩,⟨⟨Z391,Z1403,Z2337,Z3564⟩,⟨(R u6 Z638 6),Z1572,Z2679,Z3825⟩,⟨Z913,Z1847,Z2857,Z3994⟩,⟨(R u71 Z1152 71),(R u121 (R u97 Z2107 97) 121),(R Z3312 u96 96),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4114,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1225 57),(R (R Z2193 u44 44) u59 59),Z3375⟩,⟨Z480,(R Z1453 u61 61),Z2380,Z3619⟩,⟨(R u7 Z691 7),(R u97 (R u65 Z1679 65) 97),(R Z2752 u125 125),Z3875⟩,⟨Z994,(R u70 Z1938 70),(R u121 Z2943 121),Z4021⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z4136,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R (R Z1291 u28 28) u58 58),(R u112 Z2260 112),Z3433⟩,⟨Z532,Z1488,(R u57 (R u50 Z2490 50) 57),Z3713⟩,⟨Z739,Z1751,(R u54 Z2777 54),Z3927⟩,⟨(R (R Z1053 u69 69) u81 81),(R u71 Z1994 71),(R (R Z3101 u122 122) u123 123),Z4042⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4165,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1347 u28 28) u59 59),(R Z2299 u61 61),Z3508⟩,⟨Z579,Z1526,(R (R Z2615 u52 52) u59 59),Z3778⟩,⟨(R u50 Z863 50),Z1803,Z2839,Z3973⟩,⟨(R u7 Z1113 7),Z2064,(R (R Z3262 u111 111) u123 123),(R Z4062 u63 63)⟩⟩,⟨⟨Z431,Z1410,(R Z2351 u48 48),Z3570⟩,⟨(R u6 Z647 6),Z1578,Z2683,Z3835⟩,⟨Z924,(R (R Z1874 u5 5) u33 33),(R u54 Z2863 54),Z4003⟩,⟨Z1158,Z2135,Z3320,Z4084⟩⟩⟩,⟨⟨⟨⟨Z187,Z4120,Z187,Z187⟩,(R u57 Z1232 57),(R (R Z2219 u111 111) u123 123),Z3382⟩,⟨Z493,Z1460,(R u112 Z2472 112),Z3653⟩,⟨(R u7 Z701 7),(R u97 (R u65 Z1685 65) 97),(R u54 Z2757 54),Z3895⟩,⟨Z1003,(R Z1952 u118 118),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4027⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4153,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1296,Z2264,Z3441⟩,⟨(R (R Z552 u28 28) u44 44),(R u32 Z1494 32),(R u57 Z2503 57),Z3721⟩,⟨(R u112 Z772 112),(R Z1768 u33 33),Z2813,Z3935⟩,⟨(R u54 (R u6 Z1067 6) 54),(R Z2005 u111 111),(R u54 Z3178 54),(R Z4047 u63 63)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1354,(R (R Z2325 u111 111) u125 125),Z3515⟩,⟨Z599,(R u32 Z1535 32),Z2626,Z3786⟩,⟨(R (R (R Z895 u66 66) u81 81) u114 114),(R (R Z1825 u44 44) u52 52),Z2844,Z3982⟩,⟨(R u7 Z1124 7),(R u57 Z2076 57),(R u112 Z3293 112),Z4067⟩⟩,⟨⟨Z440,Z1417,(R u112 Z2358 112),Z3577⟩,⟨(R u6 Z653 6),(R Z1585 u96 96),Z2693,Z3841⟩,⟨(R (R Z945 u67 67) u81 81),Z1886,Z2902,Z4007⟩,⟨(R u32 Z1174 32),(R (R Z2143 u44 44) u58 58),Z3327,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4107,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1196,(R Z2167 u122 122),Z3337⟩,⟨Z463,(R Z1427 u96 96),(R u112 Z2366 112),Z3593⟩,⟨(R u70 Z670 70),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2699 u114 114),Z3861⟩,⟨Z954,Z1905,Z2910,Z4012⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4127,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 Z1255 121),Z2252,Z3390⟩,⟨Z519,(R Z1480 u125 125),(R u112 (R Z2482 u111 111) 112),Z3670⟩,⟨(R u71 Z714 71),(R u50 Z1707 50),(R u54 Z2762 54),Z3907⟩,⟨(R Z1025 u5 5),(R u7 Z1971 7),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4032⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4158,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1321 u122 122),Z2269,Z3472⟩,⟨Z565,Z1506,(R u54 (R u50 Z2547 50) 54),Z3746⟩,⟨(R u1 Z804 1),Z1778,(R Z2832 u63 63),Z3955⟩,⟨(R u70 Z1086 70),(R Z2035 u48 48),(R (R Z3207 u122 122) u125 125),Z4053⟩⟩,⟨⟨(R u1 Z376 1),(R Z1371 u123 123),Z2334,Z3547⟩,⟨(R (R Z627 u69 69) u73 73),Z1546,(R Z2645 u123 123),Z3818⟩,⟨Z903,Z1839,Z2850,Z3991⟩,⟨(R u71 Z1144 71),(R u121 (R u97 Z2098 97) 121),(R u112 Z3302 112),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4111,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1216,Z2181,Z3353⟩,⟨(R (R Z472 u66 66) u73 73),Z1449,(R u112 Z2371 112),Z3614⟩,⟨(R u70 Z679 70),(R u97 (R u65 Z1670 65) 97),(R (R Z2748 u118 118) u125 125),Z3866⟩,⟨(R (R Z976 u28 28) u52 52),(R u54 (R u6 Z1921 6) 54),(R u57 Z2928 57),Z4017⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4131 u63 63),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1275,(R u112 Z2256 112),Z3417⟩,⟨(R (R Z526 u67 67) u73 73),(R u32 Z1484 32),(R u112 (R Z2486 u111 111) 112),Z3708⟩,⟨(R u71 Z726 71),Z1730,(R u54 Z2768 54),Z3917⟩,⟨Z1039,(R u7 Z1977 7),Z3098,Z4037⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z4162,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R (R Z1344 u28 28) u59 59),Z2285,Z3500⟩,⟨Z575,Z1516,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3763⟩,⟨(R u50 Z854 50),Z1789,Z2836,Z3967⟩,⟨(R u70 Z1097 70),(R u112 Z2051 112),(R (R Z3259 u123 123) u125 125),Z4059⟩⟩,⟨⟨Z421,Z1404,Z2339,Z3566⟩,⟨(R u6 Z641 6),Z1573,Z2680,Z3829⟩,⟨Z916,Z1850,Z2858,Z3995⟩,⟨(R u71 Z1153 71),Z2117,Z3317,Z4079⟩⟩⟩,⟨⟨⟨⟨Z161,Z4117,Z161,Z161⟩,(R u57 Z1226 57),(R (R Z2194 u44 44) u59 59),Z3376⟩,⟨Z481,(R Z1454 u61 61),Z2393,Z3620⟩,⟨(R u7 Z694 7),(R u97 (R u65 Z1681 65) 97),(R u54 (R u50 Z2754 50) 54),Z3876⟩,⟨Z998,(R u70 Z1944 70),(R u121 Z2944 121),Z4022⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4137,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1292 u28 28) u58 58),(R u112 Z2261 112),Z3436⟩,⟨Z538,Z1490,(R u57 (R u50 Z2493 50) 57),Z3715⟩,⟨(R u32 Z745 32),Z1752,Z2806,Z3929⟩,⟨Z1057,(R u71 Z1997 71),(R (R Z3102 u122 122) u123 123),Z4043⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4166 u63 63),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1348 u59 59),(R Z2301 u61 61),Z3509⟩,⟨Z580,(R Z1528 u96 96),(R (R Z2616 u52 52) u59 59),Z3780⟩,⟨Z866,(R (R Z1820 u44 44) u52 52),Z2840,Z3975⟩,⟨(R u7 Z1116 7),(R u57 Z2067 57),(R (R (R Z3263 u111 111) u123 123) u125 125),Z4063⟩⟩,⟨⟨Z433,Z1411,(R Z2353 u48 48),Z3572⟩,⟨(R u6 Z648 6),Z1579,Z2690,Z3837⟩,⟨Z929,(R (R Z1875 u5 5) u33 33),(R (R Z2884 u52 52) u64 64),Z4004⟩,⟨Z1163,(R (R Z2138 u44 44) u58 58),Z3321,Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4121,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u57 Z1234 57),(R Z2220 u123 123),Z3384⟩,⟨Z496,Z1466,(R u112 Z2473 112),Z3656⟩,⟨(R u7 Z703 7),(R u97 Z1687 97),(R u54 (R u50 Z2758 50) 54),Z3899⟩,⟨Z1004,Z1958,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4028⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4154,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1317 u122 122),Z2265,Z3446⟩,⟨(R (R Z553 u28 28) u44 44),(R u32 Z1496 32),(R u57 Z2506 57),Z3722⟩,⟨(R Z786 u96 96),(R Z1772 u33 33),Z2818,(R Z3937 u63 63)⟩,⟨(R u6 Z1069 6),Z2011,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4048⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1360,(R (R Z2326 u111 111) u125 125),Z3517⟩,⟨(R Z601 u5 5),(R u32 Z1536 32),Z2627,Z3789⟩,⟨(R (R (R Z896 u66 66) u81 81) u114 114),Z1828,Z2845,Z3984⟩,⟨(R u7 Z1127 7),(R u57 Z2080 57),Z3295,Z4068⟩⟩,⟨⟨Z442,Z1421,(R u112 Z2359 112),Z3578⟩,⟨(R u70 Z661 70),(R u32 Z1589 32),(R Z2694 u114 114),Z3854⟩,⟨(R (R Z947 u67 67) u81 81),(R u97 Z1889 97),Z2904,Z4008⟩,⟨(R u32 Z1178 32),Z2156,Z3328,(R Z4089 u63 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
