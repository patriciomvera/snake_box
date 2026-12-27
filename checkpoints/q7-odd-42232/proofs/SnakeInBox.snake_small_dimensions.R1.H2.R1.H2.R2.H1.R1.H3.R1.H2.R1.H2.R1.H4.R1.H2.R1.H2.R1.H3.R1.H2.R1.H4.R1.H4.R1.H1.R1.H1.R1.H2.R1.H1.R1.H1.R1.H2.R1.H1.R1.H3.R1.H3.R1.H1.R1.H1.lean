import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2232427 : Store4 := (node (node (node (node (node (lf 286739) (lf 8781505959783715651750) (lf 122609976533143) (lf 3227907)) (node (lf 118209782161559) (lf 855786745484361882) (lf 122610245099727) (lf 3162443)) (node (lf 6375596055) (lf 118211393167559) (lf 13355938164705535475786) (lf 3416479)) (node (lf 1035927981128999074) (lf 7449747535) (lf 1974385) (lf 128657088397396))) (node (node (lf 147339658756124) (lf 3691405347) (lf 122610245066955) (lf 3162383)) (node (lf 88520954929289) (lf 105015844192414) (lf 876643) (lf 3391835)) (node (lf 88521357631641) (lf 1477220814650114056) (lf 7584194667) (lf 136349643374616)) (node (lf 8560118009301034123400) (lf 62127843418185) (lf 9445818464107210014928) (lf 136355548954736))) (node (node (lf 5570224147) (lf 105015777091735) (lf 68725718556701) (lf 3195173)) (node (lf 120409073885339) (lf 15235375299) (lf 1892455) (lf 3408231)) (node (lf 15235113123) (lf 120410416455883) (lf 139104127639725) (lf 1785946)) (node (lf 3020251173) (lf 5839151171) (lf 3080313) (lf 3020251173))) (node (node (lf 117108525703317) (lf 1414163272303001642) (lf 16980353181) (lf 3391803)) (node (lf 10805813403) (lf 116561924366530) (lf 132506789404873) (lf 3359091)) (node (lf 56628540153895) (lf 6241755205) (lf 7449960495) (lf 116560715481146)) (node (lf 15906218149) (lf 12544200348022960848916) (lf 140754468700348) (lf 15906218149)))) (node (node (node (lf 1597587) (lf 3288703017) (lf 122060220711062) (lf 3482023)) (node (lf 963857191877664914) (lf 8389107771) (lf 17248805073) (lf 3342673)) (node (lf 14966595743) (lf 127007486173379) (lf 131407546245323) (lf 3359103)) (node (lf 26940786663461) (lf 14027448523) (lf 1657386792662171696) (lf 126458199326806))) (node (node (lf 13691617436) (lf 12550856883) (lf 999920078253867210) (lf 3293455)) (node (lf 101715631349909) (lf 21475328032) (lf 6913024035) (lf 3342685)) (node (lf 1335331) (lf 128106595147973) (lf 7315742765) (lf 117659019165736)) (node (lf 96218878664867) (lf 14027448521) (lf 811091) (lf 96218878664867))) (node (node (lf 10403111059) (lf 828762948696850582) (lf 14832853197) (lf 3309863)) (node (lf 120409073868947) (lf 5704818755) (lf 1612349146650951718) (lf 3391851)) (node (lf 3020234789) (lf 129207314784459) (lf 1135039063399415980) (lf 2031736)) (node (lf 7315267629) (lf 14698586323) (lf 17181909176) (lf 7315267629))) (node (node (lf 1237015) (lf 105016045559963) (lf 1826911) (lf 3408193)) (node (lf 10805813397) (lf 56629748359235) (lf 128108608430249) (lf 3252619)) (node (lf 96218610196643) (lf 13758980293) (lf 132507192090855) (lf 131953878499386)) (node (lf 7449485359) (lf 990909030104334484) (lf 3129438) (lf 7449485359)))) (node (node (node (lf 40134926082057) (lf 11216124826914795126824) (lf 12765570287955625001034) (lf 3178761)) (node (lf 18143619768329) (lf 139100906021021) (lf 140752388325584) (lf 3473749)) (node (lf 12819095703) (lf 1035941177416278210) (lf 131407411765419) (lf 3473791)) (node (lf 1333091880732508168) (lf 13893198023) (lf 132507192107217) (lf 138552827412566))) (node (node (lf 1695903) (lf 12550824083) (lf 999919527894007962) (lf 3227927)) (node (lf 828750302635262088) (lf 4765294659) (lf 15772442819) (lf 3342687)) (node (lf 3422871587) (lf 936859236700815496) (lf 7584194605) (lf 131952670539816)) (node (lf 129204227498147) (lf 16174948553) (lf 1859795) (lf 129204227498147))) (node (node (lf 14161240211) (lf 136901614297257) (lf 139103053766869) (lf 3309867)) (node (lf 2214830107) (lf 5704884293) (lf 128108608413863) (lf 3285391)) (node (lf 11275640994) (lf 129207314768067) (lf 1957999) (lf 116560447045686)) (node (lf 11879686315) (lf 14430134467) (lf 68726792364093) (lf 11879686315))) (node (node (lf 47832447000599) (lf 105015911276715) (lf 6376054863) (lf 3391811)) (node (lf 14832345237) (lf 56630687883331) (lf 136904835670185) (lf 3449251)) (node (lf 127005338443943) (lf 14832771277) (lf 132507192058031) (lf 117661166649416)) (node (lf 12819243183) (lf 52232641372183) (lf 17249050873) (lf 12819243183)))) (node (node (node (lf 11275534473) (lf 131953275027628) (lf 122610379350171) (lf 3244301)) (node (lf 1261025489527685128) (lf 138551150084252) (lf 140752388227232) (lf 3408215)) (node (lf 1318945) (lf 1646665) (lf 1071986469458493610) (lf 1245208)) (node (lf 128105521160357) (lf 16040714439) (lf 132507057856721) (lf 138553901154406))) (node (node (lf 1812111379) (lf 170427993604118) (lf 51133398294557) (lf 3277083)) (node (lf 102815008792731) (lf 15235326147) (lf 195720318304324) (lf 3424613)) (node (lf 15235063971) (lf 1663051) (lf 139104396091627) (lf 1523770)) (node (lf 129205167055019) (lf 6107603027) (lf 3080313) (lf 129205167055019))) (node (node (lf 1243008891927830546) (lf 136351858475176) (lf 14832804045) (lf 3408183)) (node (lf 6241394717) (lf 117111747289283) (lf 1044962122311188646) (lf 3408241)) (node (lf 30239321546787) (lf 7315497035) (lf 7584211023) (lf 131953610063926)) (node (lf 11879686309) (lf 1744981) (lf 141304224653533) (lf 11879686309))) (node (node (lf 100615582834835) (lf 855787295844221098) (lf 14967070927) (lf 3375433)) (node (lf 2214846491) (lf 12027736550504854511682) (lf 1117020816129196200) (lf 3187075)) (node (lf 127005875298467) (lf 15906611405) (lf 1080995317913796782) (lf 136352864600136)) (node (lf 16040452267) (lf 12617996332616565440534) (lf 3162371) (lf 16040452267))))) (node (node (node (node (lf 548899) (lf 1450033) (lf 122060220809414) (lf 3350935)) (node (lf 118209782145171) (lf 1548349) (lf 122610245099679) (lf 3195211)) (node (lf 10805829787) (lf 127007486189767) (lf 13355938164705535475754) (lf 3441021)) (node (lf 1035927981531660455) (lf 6375989319) (lf 62129856946225) (lf 131955623329876))) (node (node (lf 1417373) (lf 3691405331) (lf 122610245066907) (lf 3211535)) (node (lf 101715631349911) (lf 105015844126878) (lf 811075) (lf 3490139)) (node (lf 10805829785) (lf 1477224663142154248) (lf 68727060930667) (lf 1376296)) (node (lf 8560118009301034107016) (lf 1513254010252525640) (lf 9445818464107209818288) (lf 138554572243056))) (node (node (lf 10134659219) (lf 101717107859607) (lf 12839352759550854397980) (lf 3309861)) (node (lf 102815008776339) (lf 8338874188302428700867) (lf 1612349146651181126) (lf 3424615)) (node (lf 8338730055520019054755) (lf 129206509478091) (lf 139104396091597) (lf 1884262)) (node (lf 4094009387) (lf 6107586627) (lf 141303956185273) (lf 4094009387))) (node (node (lf 85772108734610) (lf 1414163272303001626) (lf 139103053717709) (lf 3522875)) (node (lf 10537361557) (lf 116561924391109) (lf 132506789404841) (lf 3391859)) (node (lf 56628540203047) (lf 7315497029) (lf 7449927759) (lf 117660227125306)) (node (lf 15906349229) (lf 120960574963908) (lf 139104060407996) (lf 15906349229)))) (node (node (node (lf 1597603) (lf 62125695672361) (lf 999917328870719638) (lf 3514795)) (node (lf 963870386017198226) (lf 8389107757) (lf 17248805025) (lf 3375445)) (node (lf 10671579287) (lf 127008023044291) (lf 131407546245291) (lf 3383707)) (node (lf 22542605918217) (lf 14027448519) (lf 1657386792527724592) (lf 128657222615126))) (node (node (lf 385055) (lf 12282388643) (lf 999920078253867162) (lf 3326223)) (node (lf 720660063086346376) (lf 175925887369248) (lf 15772475619) (lf 3211615)) (node (lf 2617548835) (lf 128107132035269) (lf 68726792478797) (lf 119858042454056)) (node (lf 102816082665643) (lf 16174948559) (lf 811059) (lf 102816082665643))) (node (node (lf 12013723795) (lf 855785096552431766) (lf 16980353243) (lf 3408169)) (node (lf 837756402579759250) (lf 46734412161093) (lf 128108608643271) (lf 3342701)) (node (lf 1315075283132653602) (lf 120410416439491) (lf 1080994218401956012) (lf 2064508)) (node (lf 4094009381) (lf 14295916739) (lf 16712007864) (lf 4094009381))) (node (node (lf 47830433718291) (lf 103916399648939) (lf 6376087639) (lf 3440961)) (node (lf 12684894365) (lf 47834058006599) (lf 136905372803273) (lf 3375481)) (node (lf 100616656707747) (lf 14832738507) (lf 132507192090831) (lf 136351925076026)) (node (lf 7449468967) (lf 120960574849172) (lf 25636487262) (lf 7449468967)))) (node (node (node (lf 145138219417609) (lf 132503030849709) (lf 12765570287955625000986) (lf 3227913)) (node (lf 18143619751945) (lf 103916332482716) (lf 122060556337312) (lf 3490133)) (node (lf 14966579351) (lf 1035945575462789314) (lf 129207851638955) (lf 3506559)) (node (lf 1333091880732491784) (lf 14966972619) (lf 141303419363561) (lf 128658296356966))) (node (node (lf 1695919) (lf 1499191) (lf 1810525) (lf 3490073)) (node (lf 1269787) (lf 97322144410151951708749891) (lf 15772442787) (lf 3514795)) (node (lf 3422904355) (lf 1044945627757707400) (lf 8389501005) (lf 136350717116456)) (node (lf 129205167038635) (lf 1080978823360118984) (lf 1859763) (lf 129205167038635))) (node (node (lf 7748434236364146507923) (lf 136901614297241) (lf 121510733455517) (lf 3211569)) (node (lf 1946378261) (lf 11953868503918762827842) (lf 1071984270166999238) (lf 3309935)) (node (lf 11544076450) (lf 981897982156300482) (lf 62129856929895) (lf 117659958689846)) (node (lf 11611234469) (lf 14430134419) (lf 208915598770268) (lf 11611234469))) (node (node (lf 47832446984211) (lf 105015911276699) (lf 6376054815) (lf 3195205)) (node (lf 14832607389) (lf 56630687948871) (lf 1117024664621465800) (lf 3473785)) (node (lf 127005875314855) (lf 15906513101) (lf 131407411994831) (lf 126457259802696)) (node (lf 16040468655) (lf 1540282755446358086) (lf 17249050865) (lf 16040468655)))) (node (node (node (lf 13423018121) (lf 131953275027624) (lf 121510733439179) (lf 3260685)) (node (lf 1261025489527668744) (lf 105015911309487) (lf 140752254009504) (lf 3424599)) (node (lf 2214846489) (lf 44535120453641) (lf 1062978719843958954) (lf 109961363914776)) (node (lf 6789194545579406164104) (lf 16040845519) (lf 141303419314385) (lf 131957099724906))) (node (node (lf 3422724115) (lf 101717107957927) (lf 68725718605901) (lf 3211553)) (node (lf 120407194837147) (lf 13624729795) (lf 195720318304292) (lf 3457381)) (node (lf 11476983971) (lf 50032947060803) (lf 132507057873101) (lf 1638472)) (node (lf 129205167022243) (lf 5704933443) (lf 3080313) (lf 129205167022243))) (node (node (lf 86321931657363) (lf 136351858475160) (lf 16980353237) (lf 3424567)) (node (lf 4093878293) (lf 117111747322053) (lf 1071984270166769830) (lf 3441009)) (node (lf 56627600613411) (lf 5436448837) (lf 7584210991) (lf 136351656640566)) (node (lf 12685025453) (lf 1531274456545771588) (lf 141304224653501) (lf 12685025453))) (node (node (lf 118207768879251) (lf 855787295844221082) (lf 14967070879) (lf 3408201)) (node (lf 2214846487) (lf 113812943986883) (lf 1117024664621220008) (lf 3219847)) (node (lf 127005875364007) (lf 8707854109071898132676) (lf 1080995317913600174) (lf 138551887888456)) (node (lf 12819226791) (lf 122609976631495) (lf 3187075) (lf 12819226791))))) (node (node (node (node (lf 141841429446674) (lf 3288719401) (lf 122060220809366) (lf 3416479)) (node (lf 118209782210711) (lf 4094124077) (lf 14967087313) (lf 3178833)) (node (lf 10805829783) (lf 127008023060679) (lf 13355929156955920744490) (lf 3473789)) (node (lf 1035927981531652258) (lf 7449731143) (lf 62129856716849) (lf 136353669906516))) (node (node (lf 1679517) (lf 3959840803) (lf 122610245001371) (lf 3244303)) (node (lf 101715094462601) (lf 105015575691422) (lf 811043) (lf 3195229)) (node (lf 10805813401) (lf 1477224663142137864) (lf 8389501035) (lf 109962437656616)) (node (lf 1400875) (lf 1513271052884099148) (lf 9445818464106941382832) (lf 138555109113976))) (node (node (lf 10403094675) (lf 855785096552530086) (lf 12839492372788972978204) (lf 3211559)) (node (lf 120407194820755) (lf 1613893) (lf 1612349146651181094) (lf 3457383)) (node (lf 1351717) (lf 120410282221763) (lf 139104396091565) (lf 1917034)) (node (lf 3288703013) (lf 6107586579) (lf 17181909224) (lf 3288703013))) (node (node (lf 116558702747794) (lf 1414163272302936090) (lf 139103053717661) (lf 3350935)) (node (lf 12684861595) (lf 1630279) (lf 136904835915977) (lf 3424627)) (node (lf 10846928735012546469922) (lf 7315628109) (lf 7449927727) (lf 126456320278586)) (node (lf 8707709976289488486564) (lf 120960574963860) (lf 25636487262) (lf 8707709976289488486564)))) (node (node (node (lf 13020446866) (lf 7583703085) (lf 1794139) (lf 3547567)) (node (lf 963870386419851410) (lf 8389107741) (lf 17248788641) (lf 3391829)) (node (lf 12819095707) (lf 127008023109831) (lf 130307900137643) (lf 3408255)) (node (lf 26940786663433) (lf 14966989007) (lf 132507192107241) (lf 131955757547606))) (node (node (lf 148439304618014) (lf 12282388627) (lf 999920078253801626) (lf 3227925)) (node (lf 828746454143238280) (lf 21475229728) (lf 15504007363) (lf 3277151)) (node (lf 2885984291) (lf 128106595131529) (lf 8389533805) (lf 126455112319016)) (node (lf 129204361732267) (lf 14027432137) (lf 679987) (lf 129204361732267))) (node (node (lf 14161207443) (lf 855784546461073558) (lf 14832853149) (lf 3457321)) (node (lf 981871590655615122) (lf 5167980613) (lf 131407277777095) (lf 3162479)) (node (lf 95119098552483) (lf 129206509461699) (lf 1135037413930401964) (lf 102266795671606)) (node (lf 7315234853) (lf 14295916691) (lf 140754200363192) (lf 7315234853))) (node (node (lf 30238650343447) (lf 103916399648923) (lf 6376087631) (lf 3522881)) (node (lf 14832378013) (lf 56630151028807) (lf 136905372803241) (lf 3408249)) (node (lf 127004935774371) (lf 15906480331) (lf 132507192090799) (lf 138550948364346)) (node (lf 11879702699) (lf 1761367) (lf 25636487262) (lf 11879702699)))) (node (node (node (lf 145140367032329) (lf 132503030833321) (lf 12765561280206010400794) (lf 3178765)) (node (lf 1261025489527685140) (lf 138551150198956) (lf 140752388325536) (lf 3539285)) (node (lf 14966841503) (lf 1035945575865450695) (lf 1071986469458690250) (lf 3539327)) (node (lf 128104447402149) (lf 16040714443) (lf 132507192074449) (lf 131956831289446))) (node (node (lf 13825851550) (lf 170427993702438) (lf 51133398294605) (lf 3522841)) (node (lf 50031738724379) (lf 13356277955) (lf 1053968771877191842) (lf 3375461)) (node (lf 11208532131) (lf 1044949476249747592) (lf 8389500973) (lf 138549740404776)) (node (lf 102816082649251) (lf 1728595) (lf 1728691) (lf 102816082649251))) (node (node (lf 46730922074131) (lf 136901614182553) (lf 139103053766861) (lf 3309873)) (node (lf 2214830101) (lf 112713432342723) (lf 1071984270166999206) (lf 3342703)) (node (lf 11544101029) (lf 1053955576194228418) (lf 7584211051) (lf 126456051843126)) (node (lf 12684992683) (lf 14698569923) (lf 208915598770236) (lf 12684992683))) (node (node (lf 47832447049751) (lf 105015911211163) (lf 12913148743045081579550) (lf 3162439)) (node (lf 8117414157133615939732) (lf 12027664488512367419458) (lf 1117024664621465768) (lf 3506553)) (node (lf 100617059360931) (lf 14832738501) (lf 131407411994799) (lf 128656283091016)) (node (lf 11745452199) (lf 1540282755446358038) (lf 17249018097) (lf 11745452199)))) (node (node (node (lf 13423149193) (lf 1466419) (lf 121510733439131) (lf 3293453)) (node (lf 88520954929301) (lf 105015911309471) (lf 1859683) (lf 3473751)) (node (lf 2214830105) (lf 44535120437257) (lf 1071985919098699946) (lf 126454038577176)) (node (lf 8560081976655523119240) (lf 8781650092566125297862) (lf 141303419314353) (lf 136355146301546))) (node (node (lf 1812127763) (lf 101717107957911) (lf 68725718605853) (lf 3277089)) (node (lf 102814874558611) (lf 15235342531) (lf 195719646969892) (lf 3506533)) (node (lf 12013854883) (lf 12175256455500821782594) (lf 132507057873069) (lf 1736788)) (node (lf 837765199746654370) (lf 5704933395) (lf 3080313) (lf 837765199746654370))) (node (node (lf 117108257235091) (lf 136351858360472) (lf 14832803997) (lf 3473719)) (node (lf 6241361941) (lf 112163609419970) (lf 1071983720075411622) (lf 3457393)) (node (lf 30239724216359) (lf 6241787981) (lf 7449960551) (lf 138550679928886)) (node (lf 15906250925) (lf 1531274456545771540) (lf 140754468831452) (lf 15906250925))) (node (node (lf 100615985504407) (lf 855787295844155546) (lf 14967038159) (lf 3457353)) (node (lf 6375612447) (lf 118210990497987) (lf 1925227) (lf 3375485)) (node (lf 819750800968704162) (lf 5436465223) (lf 1080995317645164718) (lf 117661971955796)) (node (lf 16040452263) (lf 122609976631447) (lf 3195139) (lf 16040452263))))) (node (node (node (node (lf 1335443) (lf 7583703087) (lf 118211594469526) (lf 3449251)) (node (lf 819742003801809042) (lf 4094124061) (lf 17248805085) (lf 3211601)) (node (lf 12819112095) (lf 118211393151171) (lf 131407546245347) (lf 3539325)) (node (lf 1384489) (lf 7449862223) (lf 1657386792662171728) (lf 138552693194836))) (node (node (lf 1679533) (lf 3959840787) (lf 120410684874907) (lf 3260687)) (node (lf 88520954912905) (lf 21475328048) (lf 7181492323) (lf 3277149)) (node (lf 88521290514584) (lf 114912455614661) (lf 7315742797) (lf 116559507521576)) (node (lf 10994736874783114616866) (lf 14027448525) (lf 9445818463007429755056) (lf 10994736874783114616866))) (node (node (lf 12013707411) (lf 855785096552530070) (lf 14832853205) (lf 3227943)) (node (lf 120409073901723) (lf 46734143692867) (lf 1612345298024710182) (lf 3506535)) (node (lf 2751766563) (lf 129206375243971) (lf 1135039063399416012) (lf 1966192)) (node (lf 4094042157) (lf 14430150867) (lf 140754200363192) (lf 4094042157))) (node (node (lf 116558702772373) (lf 1414162721943142426) (lf 9298154428528259072156) (lf 3375425)) (node (lf 14832345243) (lf 47833655337027) (lf 136904835915945) (lf 3506547)) (node (lf 10847144907794660253730) (lf 14027432139) (lf 110620845065368920025317422) (lf 128655343566906)) (node (lf 1433647) (lf 117112082825364) (lf 3129454) (lf 1433647)))) (node (node (node (lf 1122313) (lf 7583703081) (lf 51133398278219) (lf 3383707)) (node (lf 1253401) (lf 139100906021037) (lf 17248690337) (lf 3424597)) (node (lf 14966579355) (lf 963883583378350274) (lf 131407411962027) (lf 3441023)) (node (lf 1333088032240467976) (lf 16040730831) (lf 141303419363565) (lf 136353804124246))) (node (node (lf 1433759) (lf 12550824099) (lf 990912328639266970) (lf 3277077)) (node (lf 828750302635278472) (lf 1597507) (lf 15504007331) (lf 3318163)) (node (lf 3422855203) (lf 1044949476249747652) (lf 7584194637) (lf 128654135607336)) (node (lf 102815948431523) (lf 16174948557) (lf 203416228479026) (lf 102815948431523))) (node (node (lf 12013756563) (lf 101717107875993) (lf 121510733455565) (lf 3195179)) (node (lf 1286173) (lf 5704851525) (lf 131407277777063) (lf 3211631)) (node (lf 94569275629730) (lf 129207314800843) (lf 1135039063399170220) (lf 109963377180726)) (node (lf 7315365933) (lf 14698602707) (lf 2072701) (lf 7315365933))) (node (node (lf 47830836387863) (lf 103916399583387) (lf 6376087583) (lf 3547567)) (node (lf 12684861589) (lf 56630687899719) (lf 132506789159081) (lf 3424633)) (node (lf 100617059377319) (lf 14027432133) (lf 132507192058063) (lf 116561655005256)) (node (lf 11879702695) (lf 52232641470487) (lf 141304224751857) (lf 11879702695)))) (node (node (node (lf 110512261243017) (lf 97318457409704) (lf 122610379350219) (lf 3195149)) (node (lf 1261021641035644936) (lf 138551150198940) (lf 1153043565163184288) (lf 3359063)) (node (lf 8191210140627843104918) (lf 1035945575865442498) (lf 1071986469458690218) (lf 92369177608216)) (node (lf 128104984289445) (lf 14966972615) (lf 141303419347177) (lf 136354877866086))) (node (node (lf 1543675923) (lf 170427993702422) (lf 68725718605909) (lf 3195163)) (node (lf 10404224882845128286226) (lf 13624713411) (lf 7315677253) (lf 3391845)) (node (lf 11476967587) (lf 1044949476249731208) (lf 110016824881924623630434348) (lf 1490998)) (node (lf 129204361715875) (lf 5839167571) (lf 15168323762) (lf 129204361715875))) (node (node (lf 46731190542357) (lf 101717040758936) (lf 139103053766813) (lf 3359031)) (node (lf 4093911069) (lf 117111478853827) (lf 8781695141208057757862) (lf 3375473)) (node (lf 1368103) (lf 1053962173398221003) (lf 7584211047) (lf 128655075131446)) (node (lf 15906218155) (lf 14698569875) (lf 208915598639164) (lf 15906218155))) (node (node (lf 10256777031044749778962) (lf 102816351084699) (lf 14967070935) (lf 3211591)) (node (lf 1302559) (lf 12027736546106405347394) (lf 1080992019110232232) (lf 3539321)) (node (lf 127005338427555) (lf 15906480325) (lf 1080995317913796814) (lf 131954818023496)) (node (lf 12819226795) (lf 1540278906820018198) (lf 141304157634800) (lf 12819226795)))) (node (node (node (lf 630829) (lf 3959873587) (lf 121510733373595) (lf 3326221)) (node (lf 101715094462613) (lf 105015844192430) (lf 843875) (lf 3490135)) (node (lf 1297054836638056472) (lf 1477224663142154308) (lf 1941613) (lf 131951596797976)) (node (lf 8560118005452542083208) (lf 1712209) (lf 132506789224625) (lf 138554169589866))) (node (node (lf 3422740499) (lf 105015777091751) (lf 68725718556749) (lf 3178789)) (node (lf 120407060603027) (lf 14161633475) (lf 195720318058532) (lf 3359079)) (node (lf 15235080355) (lf 12175328519692063703115) (lf 139104127639757) (lf 1753174)) (node (lf 1053937981860438178) (lf 6107619411) (lf 3080313) (lf 1053937981860438178))) (node (node (lf 117108525670547) (lf 1531963) (lf 16980353229) (lf 3506487)) (node (lf 6241624093) (lf 116561655931074) (lf 136905372803303) (lf 3482023)) (node (lf 56628003282983) (lf 7315529805) (lf 7449960527) (lf 109963645616186)) (node (lf 12684992677) (lf 1531270608053633044) (lf 140754468831420) (lf 12684992677))) (node (node (lf 118208171548823) (lf 846779546229620890) (lf 14967038111) (lf 3490121)) (node (lf 6375596059) (lf 127007083520195) (lf 61030076801067) (lf 3391869)) (node (lf 1035923583082487970) (lf 6376005711) (lf 1076488969238724782) (lf 126458065109076)) (node (lf 16040583343) (lf 118211661586583) (lf 3219847) (lf 16040583343))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13623d3c081080d 0xadc28a47a982da 0x1c2c37547ab8572 0x1eb62d785bb0dc2) (w 0x174c3d7c6070e05 0x1ece311802c8f63 0xb42fe86fb0c45 0xd2c16147b5800a)) (q (w 0x1ee618284028f6f 0x14fe2a0853f0051 0x183c3ddc6eb0b71 0x195a3dfc6970f7b) (w 0x1f0e37587c18e16 0x18523e2c5bf046a 0x1401085f90df2 0x12c41a8851a8f8f))) (q (q (w 0x17e62fc80048f93 0x185e01085ff0c2d 0x7ec0a146238c46 0x78c1b680288f97) (w 0x14fa3e6c5170a3a 0x115401447cf8522 0x1a2e307868a8fa3 0x1a5a3e9c4ab0b6d)) (q (w 0x58411a468b8d16 0x1f5e03882368fab 0x10aa3ecc6090d75 0x45421547db8192) (w 0x1b7c36247dd84f6 0x1adc38086ec8fbf 0x16d4136842a8fc3 0x1f961b685dc8fc7)))) (q (q (q (w 0xa23f3c36d085d 0xd23f4c36d03ae 0x149428047eb83fe 0x6ec28e47ed8942) (w 0x1fc61cc87ea8fdf 0x123f9c3c70809 0x17fe2ff85fd0946 0x12ea3f2c36b0fc9)) (q (w 0xb3c25e47f5893e 0x1fe638586be8fef 0x137c3fdc5f50b89 0x1ffe1e384068ffb) (w 0x183c400c7090bcd 0x1704402c6eb1007 0x183c38485e8900f 0x202e2e086eb1013))) (q (q (w 0x1c3a406c30509b1 0x204634d880f8de2 0x204e30486f30b81 0x193233fc60b0cfd) (w 0xc143ff48139026 0x191e3748646902b 0x205e33e86df0de5 0x130a40cc49f0979)) (q (w 0x1bc436d481b85da 0x1f842df46db8dde 0x1baa40fc4bd103b 0x1c22410c4c30ff2) (w 0x209637588238e16 0x1a32413c557100d 0x1b7c34848298e02 0x182c349482b8d76))))) (q (q (q (q (w 0x1a4e41285bc8c17 0x20b630286ed0b79 0x111c215482f8d1a 0x1ef432b48318792) (w 0x20d623485e89067 0x63a241c4830815 0x11a420248139026 0x20e623f8404906f)) (q (w 0x1bb441dc7010dfd 0x20fe2e085d7107b 0x210630787090bc9 0x175a326c6090c99) (w 0xe142f248438512 0x1bec31b484587e6 0x17a41c385e68c6f 0x181c37785ba908f))) (q (q (w 0x1bbe30386ee9093 0x195e32b870b0ccd 0x1022425c2db07c5 0x13ac2e2484d860a) (w 0x203e40785e6909f 0xa2319c6b30c65 0x1c0435b45458a8a 0x214623b84048d6f)) (q (w 0x1792429c6930bc9 0x7ec01a43818702 0x215e18284d290ab 0x1352325c6b70c95) (w 0x155c262485982e6 0x127c263485b893e 0x217e24f84c290bb 0x12f22a1c5430a89)))) (q (q (q (w 0x1516384860f0d6a 0x1792430c8230d69 0x1afc42e48638ac6 0xa023ddc7bb0c1e) (w 0x14b42e948658192 0x21a615a831090cf 0x145a428c3cf10a1 0x180c315486b8b66)) (q (w 0x18ae3588603805a 0x17521c0c37f0701 0x130a358c2890a5a 0x21be253886d85de) (w 0x1c421d3c3a706f5 0x21c635d85e70c12 0x1a5a439c7f90d69 0x1bc434d46978e16))) (q (q (w 0x21d640883f28d37 0x1bf243bc20f054d 0x21ee2e988799046 0x210635a85571081) (w 0x1a4430486bb0979 0x12740ab84d48c13 0x21f624580ae8d77 0x137243fc1790491)) (q (w 0x1544429488182ae 0x11f418084089107 0x19f636f867c910b 0x922443c82f07bd) (w 0x7cc2d0488982d6 0xc0c269488b8b4e 0x1f4622b87d08607 0x5f2446c37505c1)))))) (q (q (q (q (q (w 0xc2c26984d90ae2 0x5cc0d0488f8016 0x177c23285428343 0xf2421548918bc2) (w 0xa5c01182949127 0xadc1b482e0852b 0x1a0637c8680852f 0x159c31486af0da5)) (q (w 0x20ac1ed46d3805a 0x1bfa415c2cf0972 0x22562e9882d905a 0x12e444bc7b10d71) (w 0x1bd430583dc9133 0x227629285d29137 0x17e244fc2ef07e5 0xb3c25c45f98bf6))) (q (q (w 0x185630a80208bf7 0x131235fc7bd0d7d 0x15742f347bd8aba 0x228e30787091143) (w 0x229e2dc88a58dd6 0x7160e581c5054d 0x17f2311c6230059 0x148425c45fd8df6)) (q (w 0x1752455c4a11153 0xb4425c48ad8a4a 0x8da457c4a10a4e 0x131a458c5bf0f86) (w 0x17cc2ee48b382c2 0x12e245bc51f116b 0x1ebc35c42cd859a 0x22e60c485888f5f)))) (q (q (q (w 0x130a45dc7af1159 0x22fe17788bd8aba 0x12ea306c60d0cd9 0x17cc2d1466d903a) (w 0x230e1aa84309183 0x1362462c44b0bc1 0x5e426e48c782f2 0x232e1db87ac9193)) (q (w 0x1fda466c3b707b9 0x15542f248cf903a 0x234e09c85b691a3 0xf6a46ac3b707b5) (w 0x83c2c448d7859e 0x1efe3df83f491b3 0x1baa46dc07107e9 0xedc3df48dd8d2e))) (q (q (w 0x237e10781908f7f 0xb3c1f9868b07b5 0x12d2345c3b705de 0x16ba470c0070012) (w 0x197a307c60f0dc2 0x1452370c69f0d66 0x11a440548e38956 0x226e44d85be91cb)) (q (w 0x1c3c473c6f10d85 0x196e378865a91d3 0x17a411a88eb8e1e 0x23be0b084c491db) (w 0x23c618284e50669 0x1816302868d11ad 0x1b0c303870f0bc9 0x143e28782808c0f))))) (q (q (q (q (w 0x1fba346c8e10b6d 0x202437e47ef8966 0x23ce24385c891af 0x175a47ac82d10cd) (w 0x15f428a48f790f2 0x1c2438586d691f3 0x1c2627685c48daf 0x230e00480c91185)) (q (w 0x8da47dc3c70f71 0x1b1426148fd91d6 0xfcc34e86c58dbe 0x1c3c2f443f385de) (w 0x208641085b891ff 0x1bb2312c6250059 0x202a302c5b90c0a 0x1b8411b490188d6))) (q (q (w 0x1792370c07111b6 0xbbc42f48db90ea 0x20be41783da9207 0x146a482c3c70805) (w 0x17c424c490786a6 0x1b7636f86dc9213 0x179a36fc30b0805 0x5b426a490b8aa2)) (q (w 0x243e167831e921b 0x244624f852d0bf5 0xa02489c04f0195 0x14b42c349158a26) (w 0x1c0c32d8236922f 0x246e141883e9233 0x10c248ec20f0559 0x1b14388491f8a26)))) (q (q (q (w 0x1ae637886b88d8b 0x1c2e38585551001 0x1a3a400c2290b6d 0xb3c3d8c3db0f62) (w 0x1a3e378868e9243 0x162a490c52d1241 0x18241ed4923841e 0x1b3637c86cc8c13)) (q (w 0x12e2492c0ef0a85 0xd52439c4c310e6 0x1be43104927856e 0x63e325818e8c43) (w 0x192e24f84a10f25 0x10ac21682bf06a9 0x24a6088840a857f 0x16ba495c3c707c9))) (q (q (w 0x87c11a46e38dc6 0x20ae24f882a925b 0xa4a497c2890ecd 0xa2498c025004e) (w 0xa2499c45f08c2 0x1b0a49ac46508c6 0x12bc46346c3901e 0x231e23985e8901f)) (q (w 0xa7e150802f053d 0xa8608881150fe5 0x24de07287e50051 0x224c49cc42903c6) (w 0x24ee1e484510bc2 0x24f601280230a95 0x98a49fc1790499 0x5cc1224941843e))))))) (q (q (q (q (q (q (w 0x12fc25182d29287 0x1be433a42d38976 0x146028868c8ceb 0x151e2a380270a91) (w 0x1f322a4c51f0a2d 0x1a36140827901ca 0x16242ea883b0db1 0x251624f84c48df3)) (q (w 0x16da37cc52d0df1 0x6ec13c4947879e 0x252e27885cc9293 0x1bfe38086ff0ba9) (w 0x21e42ea494d8506 0x4f409d8278929f 0x19ce37d867292a3 0x12435c86b04f1))) (q (q (w 0x16d413d45fd8bfa 0x84357861c92a7 0x255625584dc8c3b 0x6fa4abc1eb0469) (w 0x1884016495983ae 0x256e0d982788c43 0x257629d853d0051 0xcba364c7010d91)) (q (w 0xf3c201495f860a 0x258e1a7839c92c3 0xd3c25585730a29 0x1b5e36b85e692cb) (w 0xa624b3c30d09b9 0x74410c4969804e 0x249e1b4892692d7 0x252a49fc22b127d)))) (q (q (q (w 0x154c437494b84aa 0x21be1eb88c28aa7 0x21ca028c04f00a1 0x18040024873893e) (w 0x180630d8020800b 0x8230cc6190041 0x189c01640218c3e 0xb6314802c8c37)) (q (w 0x16ba159c6710565 0x1b9c2d7461f8dca 0x189e359869e8b5f 0x18d2314c6b30d45) (w 0x19bc33146358cde 0x198638086608cc7 0xaca337c7010d41 0x1c0437142b38e02))) (q (q (w 0x187e378861e8ce3 0x193a320c6fb0c81 0x1bec341464f8df6 0x1a7e37d86a48d07) (w 0x18b2309c6e90c25 0x1ba4318462d8dd2 0x1637480048c63 0x186a300c6d10c01)) (q (w 0x1abc016461b8da2 0x863328020805b 0x223a0f6c1ed12d5 0x5243fa4665895a) (w 0x8d432b82a68d43 0x53a32bc21f02c2 0x75c28e414f83a6 0xd4416141d38a2a))))) (q (q (q (q (w 0x1a9627285ca8d47 0xd2420b82dd07c5 0x1cda357c3c906a2 0x4dc0a746b384a6) (w 0x14540e9854e829f 0x1b8e01280ca8da3 0x1b9615b82d90da1 0xf8a373c083048d)) (q (w 0x134a374c3e701e2 0x44c04446f1895a 0xf2c25885b68df7 0x164c2cb85148e03) (w 0x14b4292879a911f 0x25ae25084b89187 0x192c4b6c5250971 0x25c608780ca92df))) (q (q (w 0x134a3dec4a70f79 0x74c0de497389c2 0x25d601983930a3a 0x145a4bbc95d0a29) (w 0x13724bcc1bb12ba 0x7f40a1497b82ee 0x14943ab497d83f2 0x26060dd868c92ff)) (q (w 0x14624c1c289054d 0xb441ed4985835a 0xddc1ba85dc930f 0x1c324c4c7e50586) (w 0x26362f4898b8ce2 0x18924c7c22b02fd 0xb2417b46318c62 0x195e107865685ef)))) (q (q (q (w 0x17124c8c2530b91 0x5843de499389ca 0x265e0408246932b 0x1b2a4ccc0810809) (w 0x1229bc5370042 0x1a43f943c5878a 0xef42fc46cb88d2 0x15542f3499b8776)) (q (w 0x267e21a8986933b 0x26861e4845107c9 0x1f94217804512e1 0x24ec4d080ef0052) (w 0x17842ee81e30792 0xe4c493493b88a2 0x269629f85de9347 0x17842ee89390855))) (q (q (w 0x269e00883249273 0x145a4d4c3b707e9 0x12fa4d5c4b30362 0x18c403b49ad859e) (w 0x1e7203bc23712ae 0xc3401a46318aaa 0x26c61828406935f 0x1a441b49b38102)) (q (w 0x196438682370bd2 0x26d609d81bc906f 0x215a2ffc4a50bfd 0xb3c19049b789c2) (w 0x26e02b809a9373 0x26ee3a285550e8d 0x26f63a385570e85 0x218a4dfc4a10e89)))))) (q (q (q (q (q (w 0x21124e0c47110ea 0xf3c4cc484588e2 0x13fe27f81a69387 0x271622186010d4d) (w 0x271e3bf85570f05 0x8da3e2c1610f89 0x14d435049c9843e 0x272e0d285168d43)) (q (w 0x5842dd87c31259 0x273633086688f87 0x18a4e7c0e307d1 0x9124e8c0e3008a) (w 0x5ec26e49d382ea 0x18f630d863c93ab 0x16da4ebc10f085d 0x276e11589d98966))) (q (q (w 0x16da458c0691161 0x10a24eec3d7045a 0xe441aa49d793ae 0xad419482dc93bf) (w 0x278e4b8842e93c3 0x218a4f2c03904cd 0x1b162b182ed0d8a 0xf8a31ec63d023d)) (q (w 0x184c30c49e7878e 0x27a64e883e88c27 0x19cc30b814905a5 0x19ce1b482dc85a7) (w 0x27b61f189eb856e 0x27be254815b0989 0x1fd24f8c1611259 0x22e642d852d1172)))) (q (q (q (w 0xeca4e9c22b13a5 0x10d41ed49f38692 0x11d41dc86170596 0x1ab630d87b30d5a) (w 0x24aa4fac45b0bc1 0xb3c45549f788b6 0x27ee2ad85e693f3 0x22ac4fec86111a1)) (q (w 0x11fc23e803493ff 0x280e34283a29403 0x11d2502c45905b9 0x111c1f2462b8c56) (w 0xad416e4a078792 0xf9c22c89e09413 0x444dc4a0b9256 0x28360f182929373))) (q (q (w 0x12542ee85e101d6 0xcac1d94a0f8896 0x12541c6836f0b8a 0x17c422d83eb0936) (w 0x198e33187069423 0x236a401c8030df9 0x69a175c55905d6 0x17820e0c12d0382)) (q (w 0x10c03148db8be6 0x285623685e49427 0x285e203839710d1 0x218a50cc56909a9) (w 0xb6c4f34a1b88da 0x5cc128819e943b 0xf0417383f6943f 0x12b4257800c8783))))) (q (q (q (q (w 0x288e08580869443 0x190e30e86430295 0x72c095836101be 0x216c45c85d30baa) (w 0x20ec36e87f50972 0x1c3438886b911ce 0x155c24f852d0e1e 0x28423fac5570bce)) (q (w 0x49a45cc0eb01de 0x426248849b0212 0x78c45c802906e6 0x22e622d85dd0bc2) (w 0x274421586af085d 0x1abe1e48a07088e 0xb4e1d182d30d0d 0x12e446c86b70db1))) (q (q (w 0x124a508c4a10aaa 0x1c448c4a258206 0x9ec0ea82809233 0x28a60eb827e944f) (w 0x12e2515c6710cb1 0x126a516c7030d72 0xad418b4a2f8762 0x28ce060842e9463)) (q (w 0xa4451ac3770051 0x11442f085dd051e 0xddc2ee4a379276 0x8da51cc9350052) (w 0xa4451c4a3b9456 0xbcc3da4a39851e 0x8c2a642f185e2 0xe4c217454d804a)))) (q (q (q (w 0xb4416487c6947b 0x2906272830e947f 0x1a2a521c4d509ba 0x11ac2f4468b88d6) (w 0x124a523c823148b 0x16a41ef41198232 0x292e12a85c89493 0x8d432e87df10b5)) (q (w 0x18fc0a5485b82c2 0x12dc1ed463f9336 0x26da25bc8290ce2 0x12dc2e94a4d8ad2) (w 0x154440244b79076 0x293e0dc8516900b 0x1752528c9570bcd 0x11c41754a538512))) (q (q (w 0x37c06d88cc85d7 0x36406a88cc94ab 0x2352466ca550552 0xa9a52bc35b06ba) (w 0x17aa06bc2ad01ae 0x1eb252cc55908e2 0xf241f44a5b8942 0x16f446e83f694bb)) (q (w 0x297e036823691bb 0x174a01cc039016d 0x4042f44a6186c2 0x157c3104a63846e) (w 0x299e0be84dc94cb 0x18aa534c4ed04ad 0xa92535c5e9108e 0x7d428b4a6d83fe)))))))) (q (q (q (q (q (q (q (w 0x29c61c184c294df 0x136a539c1b90501 0x10dc1ee4a7582e2 0x10dc2eb4a778772) (w 0x29ee219849094f3 0x8e24d4c0711351 0x29fe0348a7d82ae 0x29261678a490bf5)) (q (w 0xe92163c2c70f8d 0xc94540c32106fa 0x88c1de86709507 0x19a641d8668950b) (w 0x1b02543c2a70baa 0x12742628279129a 0x2a260fd817e929b 0x2142545c1270931))) (q (q (w 0x7c410c4a8d8102 0x2a4607e85e8951f 0x2a4e214839b0a29 0x177250fc4e7143d) (w 0x15ac28a4a958be2 0x11ac1fa4a97869e 0x2a6e17483209533 0x29ba54cc3bf1531)) (q (w 0x17a2537c17f03fa 0x4454d4a9d88de 0x2a7e30682a69537 0x227a550c2ef1371) (w 0x1712551c3bf08d6 0x164424b4aa58be2 0x2a9e08580888b23 0x2aa629a828b0ba9)))) (q (q (q (w 0x2a060088a81134d 0x293e2558575149d 0x2aae12884ed0b99 0x1f1e0a481470f8d) (w 0x135e255856909ad 0x13722f5c4730bd5 0x3940654aad8aa2 0x2ac623585e4955f)) (q (w 0xb7240ec81d1155 0x39c13e4ab386ee 0x8343114ab581e6 0x2ae602686fa956f) (w 0x28f61e48a3d1125 0x179c11a85511101 0x2a440f487b29103 0xb320f4c5e7108e))) (q (q (w 0x5c426a42cd8a66 0x177414885429577 0xa3c2ef4abd8bc2 0x2af423089330a86) (w 0xf0e1e183c4957f 0xf161bc80f30051 0x1a32314c6290e25 0x12cc28481e10f96)) (q (w 0x2b060dd851a8f97 0x87c15389cd04c1 0x9245448246939b 0x2a7e54f87149513) (w 0x1402339c7ab0ce5 0x9442e345018a42 0xcd451883369587 0x2bc021808c9463))))) (q (q (q (q (w 0x12c2db408d8162 0x262c522404b809a 0x19643eb404d877e 0xae455940b18ce2) (w 0x2b1615c82dc9317 0xb82563c0c9085d 0x10dc2e94ac98572 0x148e29187b09597)) (q (w 0x12ea3d8c52d1131 0x32413f4acd8a4a 0x2b4608d82a8959f 0xa9a569c5391169) (w 0x147c2c185e30506 0x2b5e0e482a695ab 0x19b256cc2bd0621 0xd442144adb8a42))) (q (q (w 0x2b7e14582a695bb 0x1f6a570c5650bcd 0x208c42247db87ae 0x11cc1fa48458d2e) (w 0xf542db406f80de 0xa9409d828087eb 0x2b961db882e95c7 0x263e123898f0495)) (q (w 0x172a55bc207156d 0xb2c1ed4ae784a6 0x11042eb4ae9887e 0x3641544aeb851a) (w 0x2bb629c85dc81b3 0x2362577c2bb0621 0x131236bc5550dae 0x2bc624f81610d86)))) (q (q (q (w 0x2002579c5310c29 0x94c0444af5879e 0x2be60aa814295ef 0x179a0e3c1c70421) (w 0xedc30748f791ee 0x2bf6004806295f7 0x1bb424f86b70971 0x2b6e2508ada95ff)) (q (w 0x2c06252812b0975 0x2482581c1bb0a2d 0x4f40be4b05876e 0x2c1e0038062827b) (w 0x2a9a31ac6350d29 0xc0c01a46958092 0x288e0248a228607 0x26d2553c39115dd))) (q (q (w 0x12cc56049b583ea 0x25ee257897a9583 0x25d245ec4a71179 0x128428049758736) (w 0x1b9615c86e48a03 0x15de2bb80330af1 0x1b9a2bcc0e30051 0x13f44b746e7845a)) (q (w 0x28462908a1092df 0x1012440c21f1101 0x7f401a4aef810a 0x2c2e08887f09613) (w 0xccc19a836f05c1 0xa0409d817e961b 0x3bc14c4b0f84a2 0x2c4e0b782449623)))))) (q (q (q (q (q (w 0x1cea58ac49f0971 0x1d1c39e87431222 0x2c5e02480ca9223 0x1cda58cc52d0e8d) (w 0x20aa58dc739043e 0xbbc439482b876e 0x22f258fc2cf163b 0x12844b64b2185de)) (q (w 0x2c8e2ae8af092db 0x69a592c8d714a5 0xce43f641338266 0x179c43c8a528fdb) (w 0x2c9e3fa874290f3 0x1242594c8d70ba5 0x19c441b4b2b8766 0x2cbe34788d4965b))) (q (q (w 0x105420880ff0071 0xa2c10682a68073 0x2cc62ae87448517 0x1ce2599c3010805) (w 0x11bc2214b358512 0x180430b86a70f66 0x12ec16680df0396 0x22b4292889d0ac2)) (q (w 0x3a409344438942 0x2cde24f85fa8d4f 0x203258bc10b162d 0x139c26a480d89d2) (w 0x2c1a681be9673 0xe4415d8352869b 0x12cc0fb81bc9677 0x6f259ec5150a32)))) (q (q (q (w 0x6f628d851503f2 0xa259fc8e91289 0x20625a0c45908ba 0x10c043418f831e) (w 0x2d160738b169687 0x92426c8b0b09a9 0x16462c785909617 0x294a5a3c53f0a2d)) (q (w 0x17d442746698cd2 0x12641b883b29693 0x77c0a94371892a 0x2b362508acc9697) (w 0x113e229844f0051 0x1ee25a6c05d07c9 0x12cc0064b4f8b62 0x2d4e2b6803496a3))) (q (q (w 0x6bc13c4b558ad6 0x8840ac823496af 0x2b5e0e78ad696b3 0x1b4e2f388470da5) (w 0x153a55fc5f3157d 0x145c3e781e306da 0xa25adc5b10fde 0x2d7e1488b5d851e)) (q (w 0x1cfa2cdc59b0929 0x6dc01a4b61878e 0x2b5c30b81e8836f 0xaa4153843b087a) (w 0x7a6144884314a6 0x2d8e3c685570f11 0x181e2ae86070f79 0x13c43dec2510b95))))) (q (q (q (q (w 0x256e147895a96cb 0x10a406083490051 0x2da61e4889316cf 0x28d25b3cb670855) (w 0x28d649589e701de 0x16762ce859703c9 0x167410d854703c9 0xc401480cd069e)) (q (w 0xedc46e4b6b8066 0x29962b08a6496db 0xf9241ec83d1085 0x444094b6f9682) (w 0x2dc61d984929027 0x49a5b9c0eb01e6 0xd440de4b7581d6 0x15bc2b8803496ef))) (q (q (w 0x15d42b9803496f3 0x2df602a87c696f7 0x1faa04dc11d0135 0x168a5bfc39b022a) (w 0xc2c26e4b8183e2 0xa6c14e80349707 0x325c3c30d170b 0x121c1f14b898616)) (q (w 0xf9c37480629717 0x198e3318262971b 0x148a5c7c07904b9 0x89c3074523886e) (w 0x28f4493842e9723 0xdd424d4b938792 0xf5456e4b9586de 0x2e5e118828095bb)))) (q (q (q (w 0x16ba35fc6bf1289 0xbbc1db831f0cfe 0x4440858280863f 0x2e6e1bc85149733) (w 0xb825cec35d1389 0x4e45b54b9f8792 0x178c2fb84f10b6e 0x10ac13a82690182)) (q (w 0x8bc0058007173e 0x20743a241398682 0xca41ce4b9f8e8e 0xf2417082df06de) (w 0x2e7c3a44ba18852 0x2e8e1958490973f 0x16da5d2c4d10285 0x9a42f14ba78792))) (q (q (w 0x2d7c2f14ba9885a 0x2eb65d483411757 0x2ebe3c688ab0f15 0x2ec63c089ff0f05) (w 0x2ece3d189ff0f3d 0x1e6c3d084a1103d 0x2ede23c8428976b 0x1e7a5dcc8c3097d)) (q (w 0x124256dc7a515b6 0xdbc5d68bbb8bee 0x2eb623c800b05c2 0x1bcc2dc899d0f39) (w 0x2ef635a87d91046 0x2ed456d8bb51772 0x12bc0b68143028a 0x12e256dc4f309f6))))))) (q (q (q (q (q (q (w 0x2ee62f48bb590c2 0x16da5dfc79b0942 0x18c42c44bc1895e 0x1c4437786dd0b72) (w 0x79410185e90e1e 0x5145de84be8c63 0x2efc46184690c62 0xa45d984691186)) (q (w 0x10a42348adb05b6 0xf2411782c51582 0x9a42f180c104ea 0x1242318cbad147a) (w 0x10941c482dd0272 0x2eb451e86310682 0x15dc1ce41398016 0x28443c946319582))) (q (q (w 0x139423c863095b7 0xa5c16f836f0652 0x2eb609c800b05c2 0x1e6a5dec1830285) (w 0x7925dfc7950c0e 0x13c446980330436 0x10a41a082dd0052 0x9a406082750016)) (q (w 0x4e45d683c9147a 0x124209cc479045e 0xb841b78ba10b26 0x11e40058139052e) (w 0x2284430896e91a7 0x21863ce87970f4a 0x2e86430864b103d 0x13bc2488b6b028a)))) (q (q (q (w 0xd3c1c482dd09c2 0x1c16284290682 0x30413a83c90016 0x234c51e82690bc6) (w 0x25b43d243898272 0x2b044b6c5b90f3a 0x1ae437785e3058a 0xe4c23485e90e1e)) (q (w 0x234c51e82690712 0x2dae4b787448713 0x1e443cf88bf0f31 0x1ae44738b6b0ef6) (w 0x192c27585e90e1e 0x1ae45b548bf89be 0x22fa47fc8ff175b 0x2b0451e82690bc6))) (q (q (w 0xf24214848108d2 0xe2427582dd06d2 0x234c09c800b058a 0x1d8c1db87608273) (w 0x129e25384c48713 0x2b405780e900c9 0x1d142a9873a80cb 0x1e7a2a9c7430e7e)) (q (w 0x230c25c48bf9156 0x234c45f87a291a7 0x234e07180ca917f 0x2f0e01880330545) (w 0x16d40a141398272 0x215406581f7085e 0x10b25e2c007006a 0x2f145e3c115021a))))) (q (q (q (q (w 0x2f2600582de978b 0x17a25e5c8090d69 0x11a44bd864b0a8a 0x32c0ff842d0a2a) (w 0x2f140a28007006a 0xb8414b8bc7004a 0x2f24194800b058a 0x7dc28b45458272)) (q (w 0x278c2144bc583fe 0x16c41708297004a 0x151600580070a8a 0x1e6a4f1cadb0f29) (w 0x1cb256dc7f51142 0x208c56d89e393c6 0x1e6256dc4bd0d6a 0x1ad4451c79f1146))) (q (q (w 0x13ac32584bd15b6 0x25ec0a28ba109e2 0xd442a81ff0286 0x10a406382750b62) (w 0x2b041178ba9085a 0x1ccc508879c897b 0x1c3c37785b90f42 0x1394399c4e90bd2)) (q (w 0x218256dc46909c2 0x2ea65608ba191ca 0x16c42f18269085d 0x5542778b9e9793) (w 0x8bc5d48bc90286 0xd40da88551582 0x14843d14ba9822a 0x22fa5e6c8c30f3e)))) (q (q (q (w 0x192c2f4870f0d72 0x2be25e7c469117f 0x13c42758bcf1792 0x21540da8adb1752) (w 0xca425e8115006a 0xa5c16f80271582 0x4e400582c505c2 0x50a25ec545045e)) (q (w 0x8bc0fd8545836a 0x2e4c46983e495b7 0xbc25e83c9000e 0x2ea62598bc495f3) (w 0x4344494af995f2 0x2be401a4bc9822a 0x2be609c84bd1792 0x1d2a5e8c22f1781))) (q (q (w 0x230c5dc48ff91fe 0xb145e088fe97a7 0x249c2148469045e 0x2e4c13485e30792) (w 0x2ea457c8139097a 0x4e425e8bc9006a 0xca415a82de8273 0xcac1b782e2897b)) (q (w 0xb8c00486e295f3 0x1fd43d046e385be 0x230e46185d49753 0x2f563cf88a90f45) (w 0xf545ebc3d70019 0x13842758ba097b3 0x2f6e01786e3058a 0x16da5eec70514a5)))))) (q (q (q (q (q (w 0x12745e94bdf8572 0x2b412784f509ba 0x49c0658b17008a 0x17dc5d9849b01c2) (w 0x11a457c84bd058a 0x10bc371832d0852 0x22fa056c29f052e 0x7fc16280ad09ca)) (q (w 0xbc371846903f6 0xa5c5ec842f0852 0x22fe02288d2815b 0x10bc2148bdb0159) (w 0x2b614b813917b2 0x1e82399c2c50e65 0x1bbc2dc879d1152 0x192c2f4870f0d72))) (q (q (w 0x2be416288c10e66 0x1b8c23481f103fe 0x2f6421780ad0852 0x1cce01782970272) (w 0x144454caaf0bc5 0xbc371873309ca 0x4e45ec842f015a 0x2f1c1514051852e)) (q (w 0x25b2028c051052e 0x2f2c2f4870f0dde 0x9cc5ef800c815b 0x4e45ec842f0192) (w 0x14602886e3852e 0x2b2399c3d50019 0x11e401a48c188d2 0x25b613985b691a7)))) (q (q (q (w 0x1e62533c4e714cd 0x2225d9c79f0aba 0xad41874bcb8092 0x2e4c45f8a0697a7) (w 0x2f4a5edc0511792 0x14945dc4bd38652 0x2cc43a14bb98942 0x2f7e15b800c9663)) (q (w 0x9cc00682b9174d 0x2f6c09c8b930192 0x23a445e405180a2 0x1e3c3cb88a105de) (w 0xa23bcc79d0ef2 0x2e9e02f829503ca 0x1d743cc89950e69 0xf5c5634bdb8f3e))) (q (q (w 0x2f8601a8393158f 0x2f7e3ed8bdf0851 0x2cf25f1c8e91141 0x2cf24c2c1ff130a) (w 0x25d41cd8ac9004e 0x261401a8bd90852 0x1e5a59ec297178e 0x1d223cbc7a51752)) (q (w 0x17c45d34ba99016 0x2ea427881510212 0x22fc02f889308d2 0x341958b4d07ca) (w 0x26143d586730692 0xf240ff81f703e2 0x4e40288b3d1792 0x10ac45f83e48ce7))))) (q (q (q (q (w 0x2f241514b4d8792 0x19cc09c8051167a 0x341eb842a8547 0x1eac0064673821a) (w 0x9d42174b3d83fe 0x2e9e28a85190b62 0x2e9c5f2c39b0069 0x1b8e37182a297cf)) (q (w 0x2b745f4c7db0019 0xa8c028813917d7 0x20ec58c85d497db 0x1d2c2f48b198e1a) (w 0xa41478ba909d6 0x9fc14183e500be 0x16cc064834913d6 0x7dc5e28b3d174e))) (q (q (w 0xa8c028813903fe 0x2fb423486e30792 0x2f244f58be6967b 0x2e9c16b800c974f) (w 0x2cf45f080510272 0x1b8c5e482a317da 0x39c08680ca80a3 0x20ec2e98bd48273)) (q (w 0x2b943d242a38d6e 0x2262371c7870f22 0x2cf65e688998c96 0x2409c83d50861) (w 0x14409cc297111a 0x2f544208798974f 0x13943258b3d0f46 0x10cc46084eb1083)))) (q (q (q (w 0xb8c1628ba708d2 0x1e3a59ec05106ea 0x1bcc2dc878511aa 0x2e9e35e87d90c16) (w 0x2cf6028844b1679 0x1ec63d287b10f41 0xc408689270861 0x2f743ec896e9793)) (q (w 0x2f341514bdd8a4a 0x102458b84308547 0x2e060ff8b8097cf 0x2cf602884471679) (w 0x1e643d287c30e69 0x323e1c76d0eba 0x111c09c405380a6 0x25d401a413980a2))) (q (q (w 0xdd44468ac90016 0x105c4c28115088e 0x4e659e80510272 0x20ba4bac1430019) (w 0x1d1a4c2c7610712 0x113401445538aa6 0x146c1a7857c967b 0x22340284bed8a2e)) (q (w 0x14a5f7c051088e 0x542029c5b30966 0x8bc0064bf1845e 0x16dc5fac23117e7) (w 0x2f2608a8bc897ef 0x146a5fcc4ef05b9 0x25b42184bfb8366 0x1e8c44e879a92db))))))))) (q (q (q (q (q (q (q (q (w 0x1adc38286d90b12 0x25b236cc4b90fb2 0x12843d847d987aa 0x23043ec47b18f3a) (w 0x2fbc15c82b7058a 0x22ac3d047d98272 0x2e9c5d78ae50f3a 0x1e0c455878092db)) (q (w 0x1f62455cba712da 0x2f923ecc0510896 0x1eac13a8431022a 0xadc1ea851b178a) (w 0x2fbc3ec896d8572 0x7c40f247d98272 0x13ac16e41f183ee 0x28b63258a2c974f))) (q (q (w 0x2ebe1ba844705c1 0xa40608bcf0861 0x2fc42db47d18fa2 0x200414782a503e2) (w 0xa8c3608bda979f 0x22665e6864b1132 0x22625f2c4790739 0x1f442198801179e)) (q (w 0x13ac27884e507aa 0x1441ba82c505c6 0x2f2415c82b70fb2 0x4e45f7896d07aa) (w 0x1e6a028c051088e 0x1e4a09cc7950aba 0x4e609c85570aaa 0x1f462eb889d125d)))) (q (q (q (w 0x10a45a68031124d 0x2266228888c8fb3 0x27ac16e83750851 0x1cdc1448940925f) (w 0x1f6414b496d8cc2 0x2f265d787d98852 0x2f3e3cc88a10f3d 0x2ee63ce8bb90f49)) (q (w 0x23065e482c51181 0xb745e4c9310bc5 0x22fa5f7c8c11132 0x2e4c4d08bfd821e) (w 0x238402785b69343 0x10bc012897109c2 0x2fbc4d082e1052e 0x25c646088990fb2))) (q (q (w 0x2fbe2168a250195 0x91400681750069 0x945d08bee97ff 0x2be414b84e1116a) (w 0xf5c44682e105be 0x22d616289710792 0x18402f825d17fd 0x97601282e107ca)) (q (w 0x25c6115822d0019 0xf945d0c05f0019 0x32600c02505c2 0x15e40228c039356) (w 0x26d41264c058856 0x244c58b8b550a32 0x9c214842f021e 0x43e1708297004a))))) (q (q (q (q (w 0x27ac27c856911c5 0x10a45fe842e91c7 0x2e865d08028936b 0x6dc5d081ad0069) (w 0x2a44c74c078a2e 0x126c0848213013a 0x544014859d03ca 0xa54259851304ba)) (q (w 0xb6c1958b53180e 0x43c1f289b5069e 0x238c270897100a2 0x11ec602409d916a) (w 0x167623d8ba284bb 0xf9404e825d0b26 0x238c028810f05b6 0x25b41c4409d916a))) (q (q (w 0x17a4387870d0c3e 0x2c5c24e84071636 0x10bc28a84690166 0xb8414b80250852) (w 0x84c10040b38f86 0x300401a81810052 0xd3c60384b30a26 0x2cc16d83e5136a)) (q (w 0x138404e832900a2 0x22d45aa88b511c6 0x40c05780628167 0x10ac0718045162e) (w 0xa5c1f2825908f6 0xcb404e80b313ae 0x3204ec8b511c6 0x2ce1268245171e)))) (q (q (q (w 0x2ec0628c030051 0x96623d8892821f 0x9764eb8349021e 0xda416f89b507c9) (w 0x2ebc04e8bf909de 0x12cc0db8516813b 0xe26021800c8653 0x16740db4513880e)) (q (w 0x146c44781bd0ad6 0xb7c14b80270a2a 0x16c41e4888d05c2 0x2b4a04ec8b5013a) (w 0x27645a809d1132 0x167609c8bb50bc9 0x2e8a3e1c7f50eb1 0x93c5e548b58bee))) (q (q (w 0xd40b78245049a 0x1bbc2dc8bb882df 0x25ec2a885e50e1e 0x11ec23c803517b2) (w 0xf5c27a8bef08d2 0x2fbc234859c849f 0x9412784e90c96 0xb7c57c8297097a)) (q (w 0xf241eb888d05c2 0x2741628bcd1182 0x275c0db81bc849f 0xb8414b80270a36) (w 0x16762558965111a 0x3014377c02f0af9 0x10a41a783e5169a 0xbc2be810e9183)))))) (q (q (q (q (q (w 0x25b60a68142821f 0x2745d788b5125d 0x145c0fa84dc916b 0x2f4c01a84ab0aea) (w 0x93c45a847708f2 0x14540fc851a931f 0x263c472879696a7 0x28923cbc09d116a)) (q (w 0x11ec497842b0656 0x10b23cbcbaf0f2e 0x22d606581b70736 0x22d645a847b17dd) (w 0x9c28a851b037a 0xb8457c8297004a 0x16c41e483d7111a 0xb82127c24f0f2e))) (q (q (w 0x1f644d087979792 0x1b823ecc24f1132 0x1c841db86e1843e 0x1dac3c787850eb6) (w 0x5bc24580ab1016 0x11a423c84770bba 0x26d427a8913162e 0x941968429085e)) (q (w 0xb8416f82970b3a 0x93c44c809d00a2 0x11a45d4409d8fb2 0x93c44c809d169a) (w 0x11ec512842a813b 0x2744eb89eb0656 0x3204ec24f1132 0x1e5a055c03512f6)))) (q (q (q (w 0x93c04e83c91132 0x221c06e882e813b 0x16d44be8bd882df 0x16d40ba824c849f) (w 0x122e17788b2865b 0xcb601a832d0019 0x167628b8b0912e9 0x10aa390c34f176d)) (q (w 0x43e390847b021e 0x16723adc0e51225 0xd3c549476b836e 0x1e3e03083e48f0b) (w 0x1e5e089810b0859 0x32241c3cf0905 0xf5c19640498092 0x205e40b89a68fb3))) (q (q (w 0x932497c3970621 0x2f3a4bac245013e 0x10a2474cbdb11d2 0x175a4c7c3cf08ee) (w 0x20f42dc49a1966a 0x28964018842907b 0x244a421c8d71085 0x244e2da842f13ae)) (q (w 0x42237cc20f0df1 0x23e2549c5c304a6 0x16da47ccb530f0a 0x27c439b4b4d92e2) (w 0x22fa5c7c7430e46 0x2e4c4938ba38062 0x1cda5d4c3c9136a 0x1d1c3a187230cae))))) (q (q (q (q (w 0x1cda32bc7390512 0x1cda477c72311de 0x1d1c3a1872310b6 0x11e41eb8bfe90b7) (w 0x1e5c58b842d085e 0x244e5498913048e 0x6f428d83d71169 0x23a20dec8f90a2a)) (q (w 0x263232bc9130cae 0x1cfc21483b708d2 0x1cf44c7849d0b62 0x244c32b8b1b037a) (w 0xa5c57c888d00a2 0x13ac1708027004a 0x27416f84e509e2 0x195e58d885a837b))) (q (q (w 0x274c2d983891511 0x1ce242dca93169a 0x17a4387865b171e 0x1c84234803510b6) (w 0xf2402888c1021e 0xb6c1958a07175e 0x2ea404e84f1037a 0x43e0de8a07175e)) (q (w 0xd400689d30cad 0x124c2e1847908f6 0x43c02f80e90936 0x6f45038baf00a2) (w 0x17e04e84f10656 0x17c087c9eb1369 0x6f45038baf0792 0x17c275810e80bf)))) (q (q (q (w 0x6f45038baf0792 0x1ae44b5405f813a 0x17c272810e8657 0x6f41e48baf140e) (w 0x155c578405f813a 0x1e8c39a875d037b 0x1e5c04446578f32 0x17c44c8a948f2f)) (q (w 0x2d4c2be405f813a 0x2b04006409d8a2a 0x2ac127803490b7 0x15162a28034849f) (w 0x2236063847b0859 0x1c9c3c08b230ea1 0x2c8c3a948998efe 0x22d63c487290f16))) (q (q (w 0x1512460cae10c45 0x25ba47cc03502ea 0x4ec26e48bb9176 0x31c2bd82811227) (w 0x26362578031005e 0x263e01a81690a89 0x263a4dac1bb0501 0x2f924c7c5b50b62)) (q (w 0x108c2a284910b26 0x16d42d8827b12a2 0x9bc2164593911a 0x16c4267839b0286) (w 0x9bc5d244cf8b6a 0x16d42d8842d073a 0x11e45dd44cf899e 0x16c4006898d049e))))))) (q (q (q (q (q (q (w 0x14442d83d70b6a 0xa5c57c83d700be 0x13a40aa84e1097a 0xf24170802705be) (w 0x93c23c84ce931b 0x22341eb85b1001a 0x13a40aa898d0bc6 0xa5c57c82df00be)) (q (w 0xf241708027097a 0x5a40cb8200849f 0x2f9401a898f036a 0x3442d8577111a) (w 0xf5c02f805109ea 0xf2425e829715f2 0xa642c94197849e 0x12f414b8af917ae))) (q (q (w 0xb7c2778155004a 0x65c1e482e1004e 0x65a127c05100be 0x65e02f824f157e) (w 0x1512127c4e505bd 0x9ec4a884230c62 0x9ec06385b50b62 0x17c028800d0532)) (q (w 0xa5c57c83d70b6a 0x5542758025097a 0xb8401382df09e2 0x2a541e48197049e) (w 0x6bc0a14197832e 0x133e0bb8034897b 0x164e11784af0a8a 0x10a40aa800d08f2)))) (q (q (q (w 0x9c2748ac713ae 0x17c17082df052e 0xe6c26e42df832e 0x2f440064631872e) (w 0x17c16f8b930192 0x8c42db42df832e 0x65c544c00d131b 0x2c8e16f805f0956)) (q (w 0x178a5c7cac70019 0x138c4714ba5851e 0x31c14048e389c2 0x6ec5dac0351753) (w 0x25945278b23045e 0xb7e02f805105be 0x10ac1b480c10051 0x268c5c749658852))) (q (q (w 0x65c02f8bdf1647 0x1e7445d87a4976f 0x2ee609c85e49177 0x234e13c81b511a5) (w 0x1d2a5ddc2c5173d 0x16ec37686b716d6 0xa3c5e5c7491793 0xb144b281af04f2)) (q (w 0x2edc117819700a2 0x22ea5e7c2df00be 0x22ee16282831792 0x53c0a084790a89) (w 0x14445d827912a2 0x275c16f8bb7045e 0x17c0cb8bcf1346 0x10bc060829885bf))))) (q (q (q (q (w 0x17c0cb8bcf1346 0x2eec16f8bf9004e 0x2edc117805111a6 0x17c5e789a313ae) (w 0x157439742df832e 0x2afc16f48bb8e5a 0x167216fcbbb00be 0x1f6c3f181df16a2)) (q (w 0x9e22cec1b3018e 0xd3c0d9859d17e6 0x1f6c214842b16ce 0xb7c0cb805f00a2) (w 0x234e11789b48b3b 0x26d6217826f0a35 0x9ec5a8c2310019 0x1445dbcb8f084a))) (q (q (w 0x25225ddc59d00be 0x1445dd8949845e 0x2f825ddc2df00be 0x6e4288800d04ba) (w 0x26d42128b510502 0x245212ec9b5052e 0x2e3c48ac5b3084a 0x1094469425d84ba)) (q (w 0x65c12e49b59582 0x17c16f859d136a 0x2eda12ecbbb00a2 0xb7e028805f1292) (w 0x2fa22cec2770a35 0x17c028894905be 0x65c48a8a8885bf 0x2e3c028805f136a)))) (q (q (q (w 0x26d6028805f136a 0xd3c00684b30ed5 0x2d9c3f180c703be 0x26d43ed84290856) (w 0xb7e0cb805f05be 0x8bc13c81410b6d 0x2d5a0a0c9a3171e 0x5045ef8965045e)) (q (w 0xb7c0cb805f00a2 0x1dae4008bbc8283 0x10bc0608969174d 0x65c12e81411346) (w 0x2f524dac2df00be 0x1c3435c883b1186 0x192c09c85e50e1e 0x2f0423482c5136a))) (q (q (w 0x10bc13682831646 0x65c0a082df1346 0x26d612e8a9500be 0x2f343a58a2d1185) (w 0xda45e0828f174e 0x10a45ef89650fc6 0xb7c0a08283136a 0x9740cb805f058a)) (q (w 0x1e145a980348283 0x2b20cbc3d513ae 0xadc15c8197058a 0x168a056c4690282) (w 0x137212ec38d0736 0x15c42d182df83de 0xd410b825c871b 0xedc44f425d871a)))))) (q (q (q (q (q (w 0x1e844fe896a871b 0x2e9401447858f3a 0xf5421780c1015a 0x1de24b2c141056e) (w 0xb5423484771016 0xadc15c819712ca 0xb645ae47798282 0x14843c249b58bc6)) (q (w 0x9723c2c79d0f42 0xad43bc84e30be6 0x26d457c82b913ae 0xf5421780c1015a) (w 0x5044b28027056e 0x7d40fc84dc84bb 0x1e1444184dc8ef3 0x275c23c803502e2))) (q (q (w 0x13cc162846909f6 0x25941ea82d504ba 0xad415c82b7032e 0x275c454425d8282) (w 0x2412e80ad085e 0x2b60a082b707aa 0x10a212ec59b0925 0x50415b83d5015a)) (q (w 0x11a416288fe815b 0x2bec35a42d589be 0x1d2c5b58899116a 0x166e325821d0452) (w 0xadc15c8b5305a9 0x11ec23c8035015a 0x2b42fa85dd0282 0x9b45f881e4815b)))) (q (q (q (w 0xb7e0f982de85ab 0x1ae43c2c96b0e89 0x220e5e6870f0f43 0x2b416284690bd2) (w 0x50415b82b9032e 0x1e863d08702815b 0x11e4454c47b0069 0x16dc1368aae91ff)) (q (w 0x25962f1842f13ae 0x10a24ebc2530f2d 0xadc15c8965015a 0x2b60a0800907aa) (w 0x2d4c47f4141975e 0x50415c80ad082e 0x259622380ac8283 0x144162859b144d))) (q (q (w 0x15c40a084770832 0x113401482130b46 0x13bc47f8487090a 0x2594056837505c6) (w 0x1c3441d87d08833 0x11dc23486e30bca 0x84c2d185510832 0x25940a08433058a)) (q (w 0xa4242848711fe 0x10660568375089a 0x2b943c589ff0f19 0x11dc20c8bb10f62) (w 0x11a40568433058a 0x2b422589650282 0x13ac22382e28283 0x10660a080ad06ea))))) (q (q (q (q (w 0x23fc1718b531081 0xb145d784470572 0x105c23483750866 0x112c20c8141015a) (w 0x5845df4141815a 0x105e39887950eb2 0xb8a20cc1d50a35 0x1394171448589d6)) (q (w 0x166e1d58be48ae3 0x129c26482ef0ee9 0x1e7457287808f63 0x1074513479d8f16) (w 0x20f44c248418b6a 0x584253483d8dc6 0x1ca43c4878b0ea6 0xc40828370894f))) (q (q (w 0x2fec1628bca930b 0x2b2414b844d0052 0x27f6056837512ca 0x27241ec83d10c1) (w 0x40c24c883d111e 0x27f40658be70062 0x2b244f08433058a 0xa5c218800915f2)) (q (w 0xb841ea8141089a 0x20f6056837512ca 0x55c10082030db1 0x4e44f186c1098a) (w 0x15dc5e6864b0546 0x15dc1ce80350356 0x1134063802917f6 0x10cc02882c50862)))) (q (q (q (w 0x2b2414b89e10282 0x121417083d515f2 0xdd4171883d09e2 0x1f42151c965015a) (w 0x92c47481391006 0x2740bf84990b86 0x32c018802f0206 0x144218844d162e)) (q (w 0x2b2414b81410866 0xf54005800915f2 0x20f4278848505c2 0x2594056837505c6) (w 0x2b943c440518546 0x112c028424b8efe 0xcac3814051815a 0x2fec3ce8bcd0ba6))) (q (q (w 0x100c371844d0052 0xb8c17084e107aa 0x10cc16282971592 0xdd44f080510282) (w 0x22aa14bc965015a 0x111c16282e309c2 0x2406584830866 0xadc21880e7162e)) (q (w 0xa8e1ba89e107aa 0x111c57c85f70931 0x32c08182a311c6 0xf5415b843101ce) (w 0x2b414b805f0012 0x2b422580510282 0xd4063843080bf 0x111c2b840cb87aa)))))))) (q (q (q (q (q (q (q (w 0x14402f80ad06ea 0x3418380ca80a3 0x10c406481af0356 0x77c14c405f879e) (w 0x208c59885e6815b 0xd2073c5bb0dd6 0x111c1f141418696 0xa8e2248b3c852f)) (q (w 0xb8606487db144e 0x10a406083450051 0x179a183c3d50856 0x8c4567432b90f6) (w 0x1cec24587228697 0x120e2278892873b 0x9fa245c1390bcd 0x2d9c21685b50a1a))) (q (q (w 0x15c608e8622898b 0xc84191835b0749 0xe9607e80988647 0xe922fbc13b14dd) (w 0x1a2419143a58202 0x2fc21543238c06 0x17dc0ba8bec817f 0x11ec15f45f794de)) (q (w 0x1a404c42bf8062 0x10cc3f684288db3 0x1b8e364883b113a 0x49a3cec2a30921) (w 0x1f4608180e181c2 0x8e41f881010c55 0x12e21f8c161098e 0x175a3f6c2d10a66)))) (q (q (q (w 0x185c41ec44114aa 0xa5a430c4730f66 0x82456f42978792 0x223e2258ad28413) (w 0x1c62449c8610c55 0x1cdc0c68a8d0132 0xb944b04099855a 0x18cc24f8099098e)) (q (w 0x1f7c37b860d0dea 0x40439f83f10de6 0x11a444988611522 0x2b843e0883b1052) (w 0x127c3f686f30fbe 0x1bb435b86a1108e 0x1cf43758823081a 0x298458a40998e96))) (q (q (w 0x63641d86b70a66 0x20ec14680d90bad 0xfc637b860d0dda 0x14ec1a4844906f5) (w 0x22ae0d980289127 0x2512471c3650971 0x16e20afc15f0aca 0xca400640998132)) (q (w 0x101418082fd0106 0x1a8a180c3cf12c2 0x165c3ce46a38962 0x2145aa83010a7a) (w 0xab2180c3b110a2 0x19543d9821101fa 0x2aa430e8617108e 0x1bb40c6883b15d6))))) (q (q (q (q (w 0x208c57086f70c1a 0x1c9c2c085bb0dd6 0x92a04cc0990e6a 0x3f63bf82d1087e) (w 0x24444382f716d9 0x47c0f581910126 0x19dc10282ad0bce 0x3f430b88610c76)) (q (w 0x1e242388473076e 0x208c379864d1052 0x2bac37b860d0dd6 0x1bb441d8aa90efe) (w 0x24e3f686168123 0x159c53186cf0b56 0x208c37686b70c56 0x1aaa07ec6eb0f82))) (q (q (w 0x255c23a85ab0126 0x179c42380fd0056 0x2441f683010eaa 0x16042068aeb1552) (w 0x1dfc23484fd0632 0x208c376883b0d6e 0x1e642dc86eb0f82 0x39c27c80990e5a)) (q (w 0xfe01f80948057 0xae073888f0055 0x9ec13c80c11155 0xae015880a8123) (w 0xac049c051052d 0x126c0748a06812b 0x165c2cc895d089e 0x39c01580950a7a)))) (q (q (q (w 0x2562278b688057 0x3fc132813304c5 0x187430b86510f66 0x26635b86610d42) (w 0x3f635087af1551 0x1d220c8c23105c1 0x8bc4c0402b8056 0xebc449424b8966)) (q (w 0xd2c0a6800c85c3 0x1d2c17bc91b03ca 0xc060d987c90866 0x50c2a881570d7d) (w 0x12cc0a6822f1356 0x1f2418087db001a 0xc0623481b3042a 0x11d60dd88050a2d))) (q (q (w 0x2d9c2d885b9001a 0xc041518add0fb6 0xbda180c4690056 0xbde0d987c90866) (w 0x1f6c006890b1355 0x6cc10a87c905ee 0x16e437588230f32 0x342d8847485ef)) (q (w 0xa8c56e87db16ce 0xac18085b905ee 0x3ac24b42f788d2 0xc0606082a3098a) (w 0x1e643bd8b370f0d 0x10cc14184c488eb 0x11d428f85d30baa 0x16e437686b71076)))))) (q (q (q (q (q (w 0x14f44ae80950182 0xac27782f70a3e 0x3fc315409588d2 0x25141c3856504ce) (w 0x1f7c31f812b025a 0x1bb437985ad0cc2 0x233c2dc8ae5105e 0x1e1c3b6849f059e)) (q (w 0x101207fc7990ef6 0x74a095c00d00f6 0x268217bc4b106a2 0x2543a5882d0866) (w 0x5340d881e4898b 0x2b7410a8295001a 0x92414f44f988d2 0x7940ca81990402))) (q (q (w 0xd45aa81ad052a 0x1c8458b80c5009e 0x11a427c83d70856 0x25401582150046) (w 0x15b4194404f898a 0x2c540e68860818b 0x6345708471103e 0x2fa0cac2cf093e)) (q (w 0x12c45bb40bf87ae 0x31401a41ad8016 0x1cfa062c4b3152e 0x1d0c39d873d032a) (w 0xf3c41d88290d6e 0x3406280bb0856 0x1bac41186ed08d2 0xb841518029017e)))) (q (q (q (w 0x13bc0d6805108d2 0x16e404a804f0056 0xd242bc8a5c8177 0xf2422784830852) (w 0xd940678536817f 0x103417080ff0052 0x233c0e684fd0b02 0x1e1c3bd8799093e)) (q (w 0x16e437686b708ea 0x13bc0c380bf0176 0x14404a84690056 0x11a43ce404f809e) (w 0x13c29e85990b2e 0x25644e8744809f 0x1e7a05dc8a10e89 0x1e0205fc799114e))) (q (q (w 0x1dca062c77f114a 0x1d1429285fb114a 0x228c37686b7018a 0xac27785b90dd6) (w 0x1dca062c04f0c96 0x1b8c2ae855f0886 0x1adc1e483d908d2 0x13bc37687451076)) (q (w 0x314027802b0b72 0x13e3a4804f017e 0x2fe29d805105c1 0x2ba2027c04f1015) (w 0x1d22062c2cd0b52 0xf241f1404f809e 0x6560e585d481ff 0x13a0d6c5f31271))))) (q (q (q (q (w 0x229c3ba4215911e 0xae01584ef042a 0x1bb435b88b70bf5 0xa5632587810b72) (w 0x112c14a83c90359 0x229c0158215009e 0xae3a488e50e86 0x2632027c45101fd)) (q (w 0x2e4c52e40ff91c2 0x17742a1892501ca 0x6b6228889115da 0x9fa10ac1f704f5) (w 0x8bc25e4295845e 0x266c5c885f8853f 0x110e49285dc85c3 0x11d63c687f50f21))) (q (q (w 0x120e3c187f50f0d 0x8601086a90889 0xc5a25ec6930915 0x178a18bc341068a) (w 0x127c33643418a7e 0x13e61a48b5e898b 0x1d0a015c02b0e8d 0x1d240158537904e)) (q (w 0x5ae0b5819a8057 0x66e22a8b5f0bbd 0x2e4a22ac1b30695 0x1f3c2f0459793a2) (w 0x3222bc53f08ae 0xf5435145f980f6 0x145c2d982808c7f 0x32448f834a8d47)))) (q (q (q (w 0xd440cb46a98b62 0x240c3b741978962 0x272a355c77f0efa 0x198452982610a3e) (w 0x10c2130c2891076 0x40c45f46bf86d6 0x1b3e1a48b9a8207 0x2be0838111015d)) (q (w 0x320e9c34f03a5 0x1db61cc83950586 0x238a3d7c49f0e85 0x198c529436186c2) (w 0x1b42331c21f0512 0x106e2d8841b0d9e 0x1b3e2148b450861 0x1e02010c0dd0041))) (q (q (w 0x15743ba40dd8aba 0x192c361886c900b 0x15762ae878a905b 0x21442018aa70d9d) (w 0x841ef46cf879e 0x97408183e48043 0x40e1e484471062 0x2daa418c009010d)) (q (w 0x149443c4861859e 0x1dd43af880510db 0x1e0406e886c911f 0x2c823c3c7870ec2) (w 0xb3c4b786b50ff2 0x1d8c2ae887890db 0x20b22aec52510da 0x1e1c2ae878b1662))))))) (q (q (q (q (q (q (w 0x8446a455d911e 0x14a436080219052 0xb3c43984c30a4e 0x1dec1db82ef1766) (w 0x1e1c2ae87910f3e 0x13ac20686cf0c96 0xb3c5ee45278056 0x1e4c3bf87730f32)) (q (w 0xac27585270eca 0xf8c2cc80508a4f 0x149c1e484470922 0x262293c02b0bea) (w 0x57c44f84410ba2 0x1a5c16684b911aa 0x19e435b88290ff2 0xb3c24f8aa10cf6))) (q (q (w 0x264438c8723076e 0x13b417783b71382 0x268204cc5f509fa 0xc7c381839f14f6) (w 0xedc04c8b1b0c3e 0x127c2fa82cf0e7e 0x1ce4275873b0e7a 0xac27585270d9e)) (q (w 0x2663a1874b0206 0x1b04298852f0041 0xedc1678903163a 0x40e2a380928043) (w 0x244218fc3790a9d 0x14a638185278d72 0x26822aec0310ddd 0x155c3d145d19006)))) (q (q (q (w 0x19ee3fa874a8cf3 0x19e401046cf8e8e 0x863d1877b0f22 0x100a04cc0990d9d) (w 0x19e61e78429154e 0x1d0a08cc39f0231 0x148436b40998132 0x1b5e29088d8873f)) (q (w 0xac04c85f1141d 0x1bbe0f085de8133 0x1d123c3c8d90e45 0x20ac39d47918a42) (w 0x20ae3a1873d0e7e 0x2c2436c2550b95 0x28ac4f840b1843e 0x2642e24873843e))) (q (q (w 0x14f42bf488f8bea 0x1dfa2d3c5a70b4a 0x223c36744838906 0x224e10f87d6911f) (w 0x171a447c88f0e85 0x38421645c784aa 0xd3c1d940e1892e 0x264552888e913b)) (q (w 0xf160f183c4911f 0x1d6a1fec3fd1571 0xcc1a6475b84da 0x22862598978869b) (w 0x2322451c3c71665 0x78c51a48a5895e 0x15161178544914f 0x1f62455c22b11f1))))) (q (q (q (q (w 0x16c402947d987aa 0x19ce08a867280a7 0x2d6a3e5c1bb0f95 0xbcc4e048b78376) (w 0xc06011830085e7 0x1daa1cec5ab0739 0x16cc4a6476b9782 0x229e1e288a69193)) (q (w 0x1f2a029c4b100a5 0xf4436f47cb845e 0x22e62f888b88dbf 0x171a3b5c22f0ed5) (w 0x13c456148d989da 0x23a656a84b891c7 0x17d427583b11115 0x23e6408838c9117))) (q (q (w 0x68c0cf81ef0309 0x1cec34d838c830b 0x1d1c2f4888b0e1e 0x67e59287f50a3e) (w 0x68e5988aed1379 0x2c6c3a388e30f0d 0x1cec30f86dd145e 0x17b458f870f0e22)) (q (w 0x78c01480eb0346 0x1774462851f1262 0x67c3a5844b0be2 0x11e401a874308d2) (w 0x223c39e83b708f6 0x67e39c87af0e7e 0x320d1c7c30eb9 0x1dba1c6c3510376)))) (q (q (q (w 0x1df43bf80dd105a 0xfd625883f48c3f 0x8a41238b0f0499 0x1dbe1a8851c8ebb) (w 0x21b2065c3510195 0x66c2ee47c389e2 0x20b647089dc8337 0x912445c0c10501)) (q (w 0x289c0df48e18452 0x153c18f87e6837f 0x1e041cf8726863f 0x88c00247838f06) (w 0x120456c84068fcf 0xf3c4e1808115ea 0x238e42a82488903 0xb8a22bc4570335))) (q (q (w 0x204444490386ee 0xc7e0f1831e9113 0x552488c1e30531 0x7fc2be491b83c2) (w 0x2b0428b88e1069e 0x55248fc1bb0bee 0x288c218492583be 0x1e463c88746928b)) (q (w 0x25363c98af10e5d 0x1b7420b85210f0d 0x1cdc5dc894d0e22 0x1b5c39644178272) (w 0x2f8c45e45218f2a 0x8a414d8b128daf 0xccc15c8b0c8e5b 0x217c29087928573)))))) (q (q (q (q (q (w 0x102a199c8e70dba 0x2a9c4a245218db2 0x1b661e78403080a 0x276242fc5250e89) (w 0x1ec20348bd845e 0x1c94578874e928b 0x9fa4a6c773100a 0x13b44364215842a)) (q (w 0x94c471899692c3 0x8c2a748e38102 0x1b3c3a1454f804a 0x2d7c1b984908d9f) (w 0x17c422588c50336 0xafc01282988337 0x1f41518797071a 0xa04513819104f6))) (q (q (w 0xbc114829d0eba 0xc4065407d818e 0x234c00640cb805e 0x1e5e06580c70322) (w 0x1d52010c0210f31 0x14a42eb41a38346 0x2f1c4f984928a53 0x14a23ccc1070062)) (q (w 0x341a585298506 0x106c15188bd0366 0xbc2be87990866 0x103424180210062) (w 0x106e0cd87970196 0x1c3a2bec8b704fd 0x1e662f385278a4e 0x120c010841b0272)))) (q (q (q (w 0xaa220dc19b081a 0x94c34a49659522 0x25be2da8bff065a 0x154e38788e70aa5) (w 0x2e124bcc1390bce 0x3240c88431069e 0x8a41fa88bd001a 0x109c488885a9303)) (q (w 0x3446989490182 0x15443cc499787ae 0x265c5c2834f0a3a 0x16c41eb800d0376) (w 0x120c01083f51302 0x25e4114840d0336 0x1d7457b88e08f33 0x8a414081b50276))) (q (q (w 0x18fc3b68314932f 0x2b7422482e30da2 0x1db600684b106a2 0x16dc21985290d51) (w 0x22f43b682310fb6 0x14a620684830042 0x216c28f88030ba9 0x252421385510506)) (q (w 0xf5c1ea88d30496 0x22dc21382148d53 0x1aa453682a50a3a 0xf541eb800d0376) (w 0x8429485b10b6a 0x1e644bc840d0906 0x2fea20dc41b0336 0xd4456e82a3078a))))) (q (q (q (q (w 0x1aa61518b668a53 0x1c7638e87f50e3d 0x2ee223ac4750f11 0x17c422b45538aa6) (w 0x1d1430387428e3f 0x17a2303c24d02ae 0x103424180210a4e 0x8620d84690e3e)) (q (w 0x149e52584f70b89 0x106c23480210aa5 0xff43ec4021833e 0x6ac183800c8837) (w 0x254a2a9c7db036a 0x1f44093842b01d6 0x17d4384476d892e 0x15fa3ccc0210e13))) (q (q (w 0x9e22bfc0310f2e 0x254e10b81d103b6 0x25424bcc7fb0041 0x1db42d1817f078a) (w 0xd404483ab049a 0x8a44c8807d12a6 0x1db655f81910bea 0x8dc32c86b710c1)) (q (w 0x1a4513821d0e6e 0x48c12e81170546 0x2afc3cb80c70e96 0x254c12b85c892a7) (w 0x17d43cb894d0c3e 0x8447f876d12f2 0xc044ae476d8f32 0xd4189859a8603)))) (q (q (q (w 0x1fa64ac87e90016 0x1244415c4331055 0x23fc2fa85a30a3e 0x254c1d5803492a7) (w 0x124442f882a92a7 0x167c0ed81d110d6 0x1db44a9821703ba 0x23fc4bc85f50e96)) (q (w 0x1db60108abf0f32 0x224126813f02fd 0x20ae11489911002 0x1fe430588d5094d) (w 0xb3c43086b50d7a 0xd42b5894d0c3e 0xa8c420882b0e96 0x16542bf84910866))) (q (q (w 0x17d40c8876d0aa2 0x2afc3cc88ff12f2 0xaf418944a78042 0x107c20e859b1002) (w 0xaf6093827f0926 0xc042a687e91222 0x1f42fa89910452 0xaf2189c3ab157e)) (q (w 0x85c0ed802303a2 0xd41d583130b46 0x17d4114899100fa 0x16c428b4217957e) (w 0x223415f842b071a 0x1cfa15ec0c70fb6 0xb3c2eb8703165e 0xc4e141873d0e76)))))))))) (q (q (q (q (w 0x6cc28b85b304fe 0x1c3c05d438d8e96 0x187c1678bad0e86 0xa8c1c680bb929a) (w 0xebc2cc82bd0866 0x1d2c25382a5018e 0x2afc47f8979042e 0x41c24c87990042)) (q (w 0x23fc2fa8217054a 0x85e25380210f32 0xe54070844d1515 0x17d44c8807d006a) (w 0x23fc4bc82170b2a 0x1262070c021157e 0x165407082a5020e 0x25e42fa84a7042e))) (q (q (w 0x2442070c02111fe 0x18fc00642178182 0x12cc2a242bd8496 0x18fc29e800d02aa) (w 0x6021c6c02f0066 0xf144a882790452 0x6ac10985a30402 0x84e2fa84910546)) (q (w 0x1dd43d886e30d81 0x107e3b98771100a 0x1aaa253c6b910c1 0x239c253877f01ba) (w 0x10cc20f85d70e06 0xb0413c84290506 0x55c0fa8175096a 0x2243ec824d1002)))) (q (q (w 0x17d411489910e96 0x644070802f0066 0x1e4a06ec021157e 0x1754456897f073a) (w 0xa0c21483b50c1e 0x604005895106aa 0x192c01985530402 0x10cc04a41818ff2)) (q (w 0x1c0c35a88b50302 0x253430f84a710c2 0x2be415e80dd0e96 0x644109859f075e) (w 0xc543cc8021157e 0x3764bc80e10066 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,218257487577106),(16,75264487744114371891724488),(21,136355080093915),(22,222656339492894),(28,7018411948854286449054533474811925),(31,10330406382452208730131),(36,106663500800151),(37,15167840403),(38,53882177380402),(39,139102919499972),(40,129758010237125),(41,1058470717337813140),(47,549711574064342531236320092331),(50,7822248233706993107080),(55,1540278906819698713),(59,6287821825815522247360170760011794),(62,5111783783781211034827490363629727),(70,64684320570944889677881480),(72,71032472495102539003814066),(73,129758010237141),(74,208922913775708),(76,1049465171914481850),(77,1261054626854281224),(78,72544257098552912828285130),(85,71939609590682877617750162),(86,138551150026908),(87,860288694569083016),(88,3615953696698589962265),(89,614076899398386930474187800738),(93,579425459516347146462404345981),(95,1085496718450712781),(98,13135613073079688339529),(101,8670969634170376511647),(107,21475229725),(108,175928102060061),(110,41377049151810697176593223736521900219),(112,616563660879385009244006211758),(115,15705358457),(126,68726389317673),(127,1053968770736283795),(129,9298240005718681542869),(132,1153042464845824152),(135,66499000698574775524999317),(140,122060555296801),(149,8191322758108666937497),(153,10994736877532027912235),(156,131957100691567),(158,819753550150434983),(160,986399931912011934),(167,11476992165),(175,196819493969961),(181,55617340003330373889319048),(183,544982289659494429),(194,574473698252265855907775398024),(198,229256563843149),(199,3800335546501367627784),(200,999919526551707795),(202,1711436585125650469),(203,1062978719441445059),(205,1139547609822355643),(207,9187514497032538194106),(208,70126220762173494508462216),(209,1135039062929227830),(214,1153060609002791125),(219,1058459173606678686),(222,62129319632937),(223,579413369261873683508621492378),(224,1342130966160039973),(226,21475205157),(227,11216124833512066236456),(233,8781708649257691111597),(244,14095024016102748020795),(246,16107577515),(248,8707723493685574607012),(260,175930249420841),(266,846779546229661850),(267,9298226486670509170843),(293,1071985916682657955),(295,9187528014428355731650),(300,990912328840241306),(302,1085495618200895648),(304,126039298403474342844784690),(325,175930249977901),(330,846779545692692634),(331,14698586308),(335,8338770589565932830883),(336,118211795738783),(337,14832853164),(345,126034132625999394608021571),(348,8560311683878368100488),(350,589330491172309095091891822738),(351,8634067138824306417818),(355,210472778962622732014591377426),(358,1603350193397932105),(361,7220805239338911248834310493773852),(362,584364222429493580707906519195),(367,1040455772025528495),(368,124835942883499305475727394),(373,508954592152248393),(376,31133049908326391303356434),(377,56630687973455),(379,1071985918628880557),(384,633898146639561641067376410811),(385,71939646596776409353797790),(387,8191345281054673428652),(393,7896161336632538013788),(395,8486488679886291034311),(399,76171182140350540895723674),(401,812122518572179546708199587848),(404,8781713157804248031390),(405,68726859595868),(406,522472963416333114554352582802),(409,1052376281690578797533395271750),(416,1139539913106489500),(421,986391685037899923),(422,932356736383549611),(432,195719647174733),(440,9445813951709476094112),(448,25636249679),(452,106663500767381),(454,328071584858068341355837479906782383227026),(463,7584178217),(466,1261060124546637832),(467,8707854108522142318788),(480,1540278906216013846),(481,218259165700130),(482,15906611389),(504,25301065757),(505,33249260510085932840009801),(506,129207314702514),(510,122609707712663),(523,8855491124149441855582),(524,8707921672961711906989),(525,552187453995357348646880526488),(545,9445872508950931808405),(551,121510733455532),(554,8670956106328527184019),(555,1153060608600137915),(570,1135039062929490006),(576,69521315270129345927504025),(577,1135039062929473620),(578,9187564044324886380741),(581,210022828949734),(595,15533212478828473655369),(603,15385147558010427162674),(606,131957100691577),(610,66527702081572),(615,1040444774828761246),(619,8892389116999288537254),(636,9335110967619613073595),(639,90069069184355891866329122),(640,1630365194897940554),(647,72241988714110318246510746),(649,7933045816481526595733),(656,693313525315847382333359595528),(657,37783101309053013680865348),(659,9445854494003337691289),(660,71032730830600307618586811),(667,15436030065),(671,139104127639708),(673,139104396091548),(675,138554573168874),(676,1071985919098437741),(679,138554573168797),(686,131957436235935),(696,23576857594774247088308249),(699,131957436268774),(700,112161730027669),(702,4868367635367278013387759999541402),(712,8892407134145973289120),(713,8523323606392395554974),(715,70730278001253668527210645),(718,71335294344902343807885467),(723,5192893615759947158607380237107373),(727,235302065684530),(739,1153058409375146137),(744,102262970892380),(757,210014103592991),(763,4868362683607822023804387694280871),(764,968380583385440407),(765,1603340847549161545),(766,216058464321554),(767,26374594578),(768,220457182003228),(769,224855362748446),(770,544986138151632969),(771,70730646805514259574997086),(772,3615976216347537866788),(773,3514709),(774,3547457),(775,227055728476210),(777,145690391314460),(778,213310356422684),(779,216059135492124),(780,217708402933788),(781,220457316237342),(782,222656205258780),(783,8634112172072338260052),(784,213860246470686),(785,2878034374362090684444),(786,217708537167902),(787,3514711),(788,3137883),(789,3505286745255513014302),(790,3252501),(792,1040455773703495846),(793,3514649),(794,2793753),(795,3219739),(798,2877899259225504448536),(799,1058466322244468931),(800,3219749),(801,2804103279580172009500),(803,3252519),(805,15705358435),(806,3481897),(807,3219755),(811,9298240003516235317372),(813,3449143),(816,3416379),(817,563009331009085466),(818,72846340961481333518287016),(820,176480005750843),(822,66527702040612),(823,3416411),(824,229254751731762),(825,8117553787416043864223),(826,3187015),(828,8486502193984647651528),(829,16912359527),(830,3481929),(831,3514697),(832,3187019),(833,3219787),(837,3800443660383503949897),(838,71939757254703061325463722),(839,3449173),(841,3137657),(842,117658147291287),(843,3383639),(845,3449175),(847,3219805),(848,1603350193733214249),(849,71939794188723605390835866),(850,136904701452472),(851,88521290481813),(852,8670969634171383144620),(854,56494116862722650815875156766607261724),(855,1058466323251134616),(856,208915598811195),(857,136901614051382),(859,3416421),(860,3449189),(861,1071984270165958695),(863,8191349784655307579546),(865,2941038),(866,463924643997802569),(868,3416427),(869,118211794952215),(870,3187055),(871,16913400038),(872,76171182144862937689981130),(873,14093816933753324683294),(875,7181492294),(876,69521425968616433903911064),(877,3088753),(878,3481969),(879,127008492937411),(880,3468379744108913549337),(882,76171182144862936817508547),(883,968378385838825619),(884,117112082825373),(887,1153060605445644453),(888,1071984270166769859),(892,563012083210747945),(893,1004420374849577106),(895,229256563884092),(896,129206912049330),(900,16712081577),(901,27716886635),(910,1080990364607684632),(911,1139547610694770875),(912,1058466873409683663),(918,842274297670394025),(921,120410684539026),(941,103915862605979),(942,616563659809352239834249511062),(949,559612373262387655658374987939),(951,8781708649257691013290),(956,1040455772025512107),(961,1080992567657824340),(962,195728774103108),(963,1657417029433278572),(967,990909030104015001),(968,16108044397),(971,8670969634170040967327),(972,75264118759690552886231209),(974,1153043565096075436),(976,209472669450308),(979,968389381894627481),(980,8560329705973257412771),(981,1071986469458452675),(982,66527030820914),(983,1884259),(985,215509513912350),(986,2877989338365145890834),(987,68312389428000567644946627),(988,1040453574143393993),(989,66527366266918),(990,136904768413865),(991,544987237797502998),(992,3383607),(993,136902687924377),(994,544992183452057641),(995,2804202359321729925138),(996,1062978719374139562),(997,71637525696214962529476771),(998,8781708649255677542556),(999,1139541013624758459),(1000,10805797016),(1001,129208120131762),(1002,1396172513025081385),(1003,1396163716932059161),(1004,66196474077746041871122582),(1005,999920078253678739),(1006,544759813722670512407171031194),(1007,3481959),(1008,3088741),(1009,8191345281054270775475),(1010,140754468577483),(1011,1787965339641208866),(1013,131405465510046),(1014,1603350193397997645),(1015,1071985917487964323),(1016,131404995747998),(1017,122060220833942),(1018,8389533799),(1019,1603335349118509092),(1020,3383655),(1021,16712081640),(1022,16712081639),(1023,118211795796118),(1024,124258908332215),(1025,3121262),(1027,991342),(1028,3383390),(1029,991326),(1030,8523413693780588830886),(1031,1044962120432017571),(1032,3137879),(1033,4464440851153048338457),(1034,1040449725718405270),(1035,13909205359683929710617),(1036,195719982514212),(1037,13208364209366475857993),(1038,66528037658692),(1039,66527030706212),(1040,544996034964373574),(1041,3383679),(1042,3137913),(1043,8121098343),(1044,3416405),(1046,1053968771340230803),(1047,544986138151632964),(1048,878301993499820183),(1049,2547833),(1050,3129567),(1051,1873615656579424306),(1052,118211594150038),(1053,3416445),(1054,14021056788617881100317),(1055,68727597662268),(1056,8154447284909244899501),(1057,68725785722939),(1058,227054990278735),(1059,3129423),(1060,3448953),(1061,990909030104408265),(1062,1040453574143320214),(1063,140754200436937),(1064,14698602646),(1065,8121073758),(1066,113262516822174),(1067,8781695141208057897161),(1068,8781695141208057634985),(1069,8707921659767035486354),(1070,196819494158374),(1071,15704498285),(1072,13135135749246231945289),(1073,210013633888335),(1074,8080529691030267969683),(1075,208915598811228),(1076,1035941177416278213),(1077,71939794188723605458084010),(1078,136904768299161),(1079,70730351788226115544768659),(1080,2924654),(1081,3800470677031586553897),(1082,1724930340168548422),(1083,175929444237353),(1084,68726859595835),(1085,210564866211932),(1086,9482630857768951791752),(1087,8523224525002509672598),(1088,115463853794978558131003447),(1089,1725017211856044100),(1090,118211393167510),(1091,544982289659494420),(1092,64986552030362042941857945),(1093,8080529691030267969693),(1095,1121522765952409786),(1096,1153060609002741948),(1097,1396163717200535577),(1098,68727597793372),(1099,196271215050844),(1100,8634112170970813104212),(1101,544986138151632916),(1102,72544220132995625022742728),(1103,12618036868861838114889),(1104,8892402629444485013660),(1105,999917329072120009),(1106,1071983718196240547),(1107,130306558042301),(1108,122610245025966),(1109,68311909709058663345578142),(1110,208915598762044),(1111,195720251088973),(1112,83021248520242),(1113,13208332681418425950249),(1114,8634112172070324731990),(1115,72544330885518759822844067),(1116,1139547611030266008),(1117,1053968767917088808),(1118,129206710657187),(1119,102265185853589),(1120,115456216153798825681862684),(1121,1711499815500619836),(1122,140754468692156),(1123,25636298783),(1124,4604577453767412153719896683634726),(1125,544989436820758578),(1126,1531399801005580317),(1127,544989436686442532),(1128,210014305083486),(1129,1058450378587398298),(1130,1531274456680013892),(1131,3121246),(1132,1153058409979125913),(1133,139104395952316),(1134,544983389171138582),(1135,1333127614860410888),(1136,855786745887121574),(1137,75263565298804501731590297),(1138,1826937),(1139,3449191),(1140,881510031371803281407064424516),(1141,3137847),(1142,51680737902630),(1143,13208688504274579939426),(1144,9187518998432739565704),(1145,136904164745400),(1146,68727597834332),(1147,68726859464764),(1148,14130669882906021371977),(1149,1040453574143418569),(1150,210560168116246),(1151,14967070894),(1152,8120918103),(1153,130306356609221),(1154,122060220833990),(1155,584378731273512068515274178730),(1156,1139547609822265504),(1157,3129583),(1158,8781695141208057520291),(1159,1477227412391010374),(1160,138554371448988),(1161,8781690634857772048547),(1162,71032767728592055201939643),(1163,1657393389933281360),(1164,1715919290475364377),(1165,15906177189),(1166,175929444081696),(1167,326710289236912357531693434401964227362979),(1168,4612194975768520573001),(1169,1657386792527724585),(1170,12684951717),(1171,128656686538949),(1172,8191322758108935610527),(1173,120960709206164),(1174,170428262178854),(1175,1035950523265114306),(1176,13758865594),(1177,16980353196),(1178,139103053717676),(1179,9445872488058130366619),(1180,9445872498505571590354),(1181,1153060607526346938),(1182,131957302050973),(1183,1040435979809480854),(1184,1414163272303042586),(1185,8523251547150365376681),(1186,968389381894381715),(1187,124259512541362),(1188,1058450378654703779),(1189,1153058407294771353),(1190,8634112164373743337544),(1191,210564866211900),(1192,855787295844130979),(1194,1071985919434211494),(1195,1396176911071592495),(1197,9335110951675620638893),(1198,132507057873052),(1199,8560329699926614810820),(1200,136905372278937),(1201,71939757236704607144108230),(1202,210028196233247),(1203,8781690634858913194150),(1204,138552223965340),(1205,195720318378052),(1206,68310876628332994337489059),(1207,41376562326933651417934834017353556114),(1208,13020618931),(1209,8892402627248079315142),(1210,7010587004609114611861),(1211,8892402629447102578844),(1212,75264192596209192538898632),(1213,1071983718196175011),(1214,8818561578617231671459),(1216,8670969634171383144631),(1217,175930249535536),(1218,9445813951709073105047),(1219,1531274456545771597),(1220,77380587525766542479900867),(1221,130307363242181),(1222,124258908332179),(1223,63778437885496107359035550),(1224,140754199961753),(1225,140754200355017),(1226,1612347497383387177),(1227,41376886852910114118809487081628450962),(1228,999917328870596761),(1230,25636511851),(1231,1531273906789957709),(1232,208919692550236),(1233,128657827389637),(1234,1153060608599883932),(1235,12101424440460393652249),(1236,12617996332616766644249),(1238,1603340846676647972),(1239,1040449724778659998),(1240,1040449725517078678),(1241,8523364151435908800665),(1242,626468994619286449688080244892),(1243,8892402627248079429833),(1244,12101446958458664722457),(1245,16108044399),(1246,16108011631),(1247,1917027),(1250,3431499767861028945948),(1251,1080990368634101844),(1252,170428262178838),(1254,270248416926629930),(1255,8117526774614708166811),(1256,10403119253),(1257,855785096552505507),(1258,8781690634857772146863),(1259,5050864751123136243077158024700050),(1261,129206710624419),(1262,124259512279187),(1263,1053954476615459010),(1264,128106796474565),(1266,11584821018158222712851),(1267,120960709206212),(1268,8117526774614708150424),(1269,13624737989),(1270,990909030104391880),(1271,1612349146650714147),(1272,1396172513293557801),(1274,140754468643004),(1275,139102651064468),(1276,1603343596932210761),(1277,25636511791),(1279,62129588387908),(1280,14967038126),(1281,1747441190875791432),(1282,995412629060624578),(1283,14698586260),(1284,112163609436357),(1285,8597151129380618559636),(1286,130304812990620),(1288,62129588174889),(1289,85772108750997),(1290,210014103625807),(1291,69521462844087434034585750),(1292,8892389116999288766630),(1293,210013633863759),(1294,990910129817362633),(1295,9187518980837935972488),(1296,15504007314),(1297,100065961246871),(1298,68726859464763),(1299,855786745484386458),(1300,8744603470484557111450),(1301,170980635459634),(1304,70126184003807081819349128),(1305,8117553796212875288733),(1307,1153060607526346949),(1308,9445872493556225515707),(1309,441397847150444566),(1310,990912328840634522),(1311,3136257265096450080786),(1312,75264229494198190269325506),(1313,616566079173800140566827647142),(1314,25636331607),(1315,27716706391),(1316,13135613063733839470612),(1317,140754199847065),(1318,8892389116449197318345),(1319,1062978720179380399),(1320,1720545485649231919),(1321,208915598770235),(1323,1531271707766693965),(1324,210014304919631),(1325,66527634800690),(1327,1396146124410314777),(1329,1720545485649231903),(1330,213862461562910),(1331,5050909321196418182810300444950690),(1332,9187564044323074261144),(1333,1720424541450518558),(1334,131404458803358),(1336,13208364209366475989071),(1337,8670825501388973662362),(1338,8781695141206178521257),(1339,1531292598890307604),(1340,1711436583985127484),(1342,170435509936150),(1343,170435510722615),(1344,831994842449396930543895257113),(1345,101561870416186148748034056),(1346,1878054926387961875),(1347,68726724984880),(1348,1017928977527300258),(1351,131954214576300),(1352,25635856415),(1353,75264229444655294423949468),(1354,139104932954332),(1356,188022595969046),(1357,99135717566478937183559705),(1358,25636331551),(1359,25703186480),(1361,1540287703517159497),(1362,16980582632),(1363,126457461932231),(1364,25502392365),(1365,1153058409979240617),(1366,1040455772025438319),(1368,210014103625815),(1369,130305551278274),(1370,995399983804268701),(1371,4169315483214023999516),(1373,8781695141208057569449),(1374,1153060609002799291),(1375,16980517051),(1376,1062978718233223331),(1378,124808261599429),(1379,990912328102273171),(1380,124808798503109),(1381,1711436585126027349),(1382,195721459228708),(1384,175925887229977),(1386,11807055738833701036141),(1387,21475729453),(1388,1035952722691031239),(1389,8338788611661627687075),(1390,1058467972988494019),(1392,25636429871),(1393,463044587385349296835645391002),(1394,544986138285875268),(1395,136904768413849),(1396,12544348966810664149065),(1397,208915598581789),(1398,1153060609002922204),(1399,999917328870596767),(1400,60480052191273),(1401,1747458785142210588),(1402,1017933926738911415),(1404,128107333427397),(1406,107212853936277),(1407,207265190436932),(1408,195720317820963),(1409,8781713157805590405283),(1410,4612194975768654815305),(1411,89620667891861),(1412,131405465313438),(1413,574474002033287802400930152614),(1414,8560244123836442230920),(1416,138551150084245),(1418,195720318345284),(1420,210572583870524),(1421,12483739699),(1426,68726725263419),(1427,15436062833),(1428,68726725263452),(1429,77380107892411725147373768),(1430,7933045761498428137522),(1432,15705358447),(1434,12483272765),(1436,9187550532427431878822),(1437,119860459299015),(1439,210563859537958),(1440,14832804012),(1441,819742003801809045),(1443,9335124487216131555484),(1444,16712081609),(1445,12684927138),(1446,124258908389559),(1447,1040456323392266441),(1450,132507192090782),(1452,170427993628707),(1455,139101912670395),(1456,14295916630),(1457,1080990368768319574),(1458,136902688039081),(1459,71032583247640519694049452),(1463,117112082628756),(1464,72543740522151658934304928),(1465,72543740459100164370964637),(1466,103914654646424),(1468,132507192058014),(1469,131407411994782),(1470,210472778704242210344397905941),(1471,16040845503),(1472,9445818463005819003055),(1473,8781690634858913095846),(1474,113262516986039),(1475,8523364145387923792055),(1476,1040449724778561682),(1477,1157547714076623044),(1478,959382182505414802),(1482,140751247286432),(1483,855786744947359891),(1484,842270998262964375),(1486,3431499767861364490268),(1487,136355549888580),(1488,7859231816388424515733),(1489,113811936993429),(1492,8080529691030267969695),(1493,1139540462862434491),(1498,66196289538246061134823594),(1500,1720507014756221022),(1504,127007687327907),(1505,13893099706),(1506,1062978719843868847),(1510,138554573144173),(1512,127007687401635),(1516,14698569890),(1519,67103500542408131735937186),(1522,8781636581767243186374),(1525,8670969634721742938274),(1529,106665178718354),(1530,13020651699),(1531,124258908389563),(1533,8707921672961711890605),(1534,122608030015637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2232427,get4 s2232427 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2232427 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6c5c083010175 0xd2c21983128303 0xca431f800d0fb6 0x2ec0198315005e) (w 0x1d2c0c08af90b32 0x25e406e829b03ee 0x1e640108abf0bea 0x1a5414040bb81c2)) (q (w 0x3761148991049a 0xb8c0608b970579 0xaf20c0c53b12ba 0x60424286a30192) (w 0x1c3a0c0c1b9017e 0x253430f85e9094e 0x1bec30342018e96 0x8a44c8841b01fe))) (q (q (w 0xbc01980210bea 0x604100846901c2 0x8455f85f50b8a 0x38401983150f32) (w 0x17a207fc0bb08d2 0xb8c1c64181929e 0x218430f40bf817e 0xa0c1a580bf129a)) (q (w 0xcc18a851f0baa 0x3ec0c48238817f 0x18ec329811f0422 0x14d415382a90c2e) (w 0x1ae439d87f70882 0x1c54306870f0cb6 0x1c3441d85d706ca 0xa0c04781810bd2)))) (q (q (q (w 0x342e4834b04ae 0xca428b87c9093a 0x3ee0f3802f0066 0x1cf407d84a71299) (w 0x1ae441d80bf0e6e 0x1fec2f4870f0e1a 0xa6c0fd81f70e96 0x160405d846901fe)) (q (w 0x1e640108abf0bea 0x1c3c2f340bb81c2 0x1d2c4a6861f094e 0x7e40ff81fd01ba) (w 0x17d405d85510ada 0x3843cc8021157e 0x222c0564021833e 0x8c443240bb829e))) (q (q (w 0x37623d8796817f 0x1c62070c317065d 0x3ee39b873f1352 0x1c1203ec47b00f9) (w 0x1d2c2ea87030666 0x2f34198813905ca 0x124c2fb80510142 0x1dac060841d1222)) (q (w 0x4fc23c83a90506 0x4d409d8079132e 0x1f40bf803512a2 0x94c2f88245048e) (w 0x2d94114899115ce 0x3fe47f819a8143 0x124c09f88410ed5 0x254409a813b0532))))) (q (q (q (q (w 0x93406087d102fe 0xea40c880890eba 0x3fc03e803508f2 0x1f65b282290142) (w 0x2863a588c90e85 0xfd44008bcd0272 0x7d403c800d17b2 0x91412389d302ae)) (q (w 0x8a44c882530be2 0x2d7c1d6810880f3 0x17c422585e10522 0x25bc45e800c823f) (w 0x6e41fa82810192 0x4fe01780330452 0x20040ab81f50141 0xcc11487d9049a))) (q (q (w 0x28609f8bcd005e 0x4e4050882d0111 0xbc03c811f027e 0x21ea03cc02100fa) (w 0x6cc0f285e70a3e 0x14a421982a30aa2 0xbec2588add12c6 0xea423c800d02a2)) (q (w 0x12cc05d814280fb 0x1f411789490376 0x37401a84790322 0x1b743c3407d8436) (w 0x28638887470113 0x2ee5e681390916 0x1f60c1865700fa 0x1e401080ff0f86)))) (q (q (q (w 0x1c7448c85d2827f 0x147c3a581a308ea 0xa8c0488bfb043a 0x2b7429484330892) (w 0x8408f80790962 0x2b02048c34f08f2 0x344a488d3042e 0x11e41a781910122)) (q (w 0x4fc08f80dd006a 0x249c07040918042 0x1234247842d057e 0x64404581170b8a) (w 0x376018847b018e 0xea417d814117c9 0x4e447b874a81c3 0xa0c5ba84930866))) (q (q (w 0x6bc15184928283 0x50413d82790fa2 0x644070800d045e 0x37401a84790752) (w 0x47c03c80910aee 0x1f2048c021027e 0x4fc08f809109e2 0x105a03ec0790042)) (q (w 0x66c22b894b08d2 0x24603c80210be2 0x954518848f0119 0x23627880170b8e) (w 0x195c06ecb270e8d 0x84048808d01c3 0x1f4017803300f2 0x1f608f86ce80f3)))))) (q (q (q (q (q (w 0x8203cc02100f2 0x2842f3407d80fa 0x1fbc48f85510a3e 0x26041a785b117b2) (w 0xd423c80bb0123 0xa744c882530be2 0x845b280790536 0x6ec48d81428143)) (q (w 0xf5c5ec823f10b6 0x26041a780910b62 0xa6c01a822907ea 0xd423c80bb053a) (w 0xa6c5b280a1023e 0x24603c8021053a 0x2bc15280330119 0x2fca00bc01704aa))) (q (q (w 0x382046c2150696 0x24403e80170e3e 0x2f62050c02100f2 0x55421785b115b6) (w 0xa3c5af826906da 0x112c2f085dd01fe 0x5c05080bb0be2 0x8403c809100fa)) (q (w 0x1cd41cf879e802f 0x2d2400b40798f46 0x1b3a00bc19f0042 0x5c23b888f0336) (w 0x1f64ae85188043 0x2b643e883ab0931 0x10c42fa8af50902 0xf3c2018b49154e)))) (q (q (q (w 0xb542db409188ee 0xeac2cc859f15b2 0x24436c80a30932 0x13b4151843100be) (w 0x17142e48679154e 0x101420185f51692 0x223c0108477079e 0x2d9a00bc01708ee)) (q (w 0x1cb2010c0270892 0xe6426c405f84a2 0xe44269409189aa 0x2c2426940a1872a) (w 0x4ec5d440a389b2 0x2ed2057c4dd0156 0x2ee26a81770276 0xd2070c57b14cd))) (q (q (w 0x47e12580ff8aea 0x136426981fd0af5 0x9141ca89d6827f 0x5060bc88a5127e) (w 0x320a7c3090f6d 0x10ac06380a30576 0xf5c4c6417f8852 0x6260ff857a8307)) (q (w 0x28c42a87f109a9 0x67e35f886e8323 0x22920d1c1af04fd 0x1fba0fbc3950722) (w 0x25a20fec34f0ae6 0x67c3ed4201804a 0x32c544419f8192 0xd42ba86d08197))))) (q (q (q (q (w 0x293a108c00d06a2 0x1f6c22a8035078a 0x8435480cb0422 0x865ec80170336) (w 0x32e1178bc1002d 0x1e5c08f42118042 0x84e1938492823f 0x47c0c880c70af9)) (q (w 0x179a10bc1bb045e 0x15443a5821b9632 0x9fc1418217047f 0x8bc1088191018e) (w 0x66c010811f0376 0x8fc45b411f802e 0x8bc063827f0506 0x845e8819b0376))) (q (q (w 0x15d40554211802e 0xf3c1878211006a 0x2c08f84e517a2 0x8600b8021000e) (w 0x1ddc08fc5550ee9 0x8463c28783059e 0x1cf43a289f90e75 0x174c38186b90e8e)) (q (w 0x66c5e684330e96 0x67c006817f05fe 0x8400b8bd9027e 0x1ae4108821a82ff) (w 0x10cc03c85d70e06 0x139c14185b70fc6 0x5c0108bcd09ca 0x7c413e42118336)))) (q (q (q (w 0xaec15180e10356 0x66c2a384310856 0x67c00684e702a2 0x79415d82de81c3) (w 0x47a0d5c3070852 0x16243c28783059e 0x1c1436e87030d72 0x79410187470ba6)) (q (w 0xd40d584330546 0x1e407080c704ee 0x139410885b70452 0x139c0a88547179a) (w 0x840cf800d02fe 0x3865ec819b002e 0x26ec10d411f8196 0x66c0bfc2830e96))) (q (q (w 0x62413c419f8042 0x4d409b84d50357 0x4ec26a41f1845e 0xbc063857b04fe) (w 0x5c0cf81f10b26 0x7c6070822f0042 0x4d409b81ab09b9 0x244c13f4135845e)) (q (w 0x164c01780c70af6 0x1394187819f026a 0x2c010801703e2 0x47c1e780e1045e) (w 0x6cc29e85168043 0x5c3fe802081c3 0x2f6415184288043 0x7f41a7857303a6))))))) (q (q (q (q (q (q (w 0x2f343d085d2823f 0xc2416182c50e96 0x10c421980c9001a 0x2f6408f80a10852) (w 0x2860cd80170042 0x151c028814f17ed 0x2f6408f819b0142 0x100a050c0170042)) (q (w 0x32c0504135861a 0x53e0bf89508197 0x66c0488179054a 0x8408f80330062) (w 0xa7a0bfc0a1002e 0x9fc15281df02f2 0xa8c20e81af1082 0xe9c014419f845e))) (q (q (w 0x9ec0d780c1084e 0x13720d5c22f04f2 0x9bc2168391072a 0x53c0d589250286) (w 0x93c273822f054a 0x47c0bf85470016 0x284065819f0336 0x5c01080310066)) (q (w 0x5041c58a92829f 0x5e4117800711c2 0x1ae456687448283 0x26ec3a585e70e1e) (w 0x50413a8143028a 0x5e40fb842d0182 0x8bc08f819b029e 0x32c0cf817f079e)))) (q (q (q (w 0x8401880330142 0x7743ce40a1802e 0x15bc1d585a50b42 0x8405084df0bea) (w 0x174c3a54021802e 0x1f6c21989bb1006 0x2f3425784ad001a 0x66c00b80210956)) (q (w 0x2b8a010c0170ffa 0x16d45ec842302f2 0x4f2050c0330062 0x139c05085b71002) (w 0x18c41cb839b09a6 0x28601080170066 0x1cf2065c4870b89 0x17a4387869b01f6))) (q (q (w 0x11dc23485cb04aa 0x7e426a40fb8042 0x12242e2411f83ea 0x7cc0f784d4827b) (w 0xd402f80fa8283 0x17e010847b0142 0x304014813d06f5 0x10cc141842f03ca)) (q (w 0x235c03c85d31186 0x151c5e6802108d2 0xaec0a0805f02a2 0x47c05f800d056a) (w 0x11ec0c880a3006a 0x17e00b80a10042 0x147405f83510019 0x22a402f85750372))))) (q (q (q (q (w 0x284010847b0322 0x6fc140405f802e 0x3ee0c08078817f 0x5063a2839f0e45) (w 0x17c27381458e8e 0xc7c046405f802e 0x6e428e842506a2 0x17c4548a4f0aea)) (q (w 0x2f4400b80a10042 0x2365ec805f802e 0x7fc272830f12f5 0xd40da82810322) (w 0x4ec2bd8a42829f 0xbc08a828111a6 0xf3c211808d029e 0x5c02f85b507aa))) (q (q (w 0x10ba02fc0a10042 0x23145af875b068a 0x16dc00685f10896 0x17c010847b0306) (w 0x2ba02fc1830e66 0x234c2bd80bb1482 0x108c0a7802f022a 0x2c1178bc1128e)) (q (w 0x5c050818300be 0xe6c269405f8042 0x1ff402f408d872e 0x8c405f405f802e) (w 0xd52050c02f001a 0x32456382150402 0x17142f8800d006a 0x12ac25784ad0b66)))) (q (q (q (w 0x8402f80cb08f2 0x1f9456340af802e 0x2ee2f8844b16be 0xa0c05d8bcd01f5) (w 0x5c02f84ab08d2 0x32401a82150042 0x139c02f85b31442 0x8423c8017015e)) (q (w 0x2ee3fe8016815f 0x29400c40af815e 0xc1415c84070b96 0x45405040bf8b62) (w 0x12bc25580af018e 0x5c010805f095a 0x17e2ba851c8043 0x250a050c4e70f79))) (q (q (w 0x2be0b982511616 0x1712065c5751575 0x28dc02740fb89e2 0x53e4c58050809f) (w 0x54614486ff0cb1 0x17820bfc22b1781 0x24f450641839472 0x67e57f85b88337)) (q (w 0x6ae172831b0a41 0x1d2a0dfc7af11dd 0x138401541d38a5a 0x17840cd85dc8057) (w 0x7962748a748337 0x7be25584e70195 0xa9a0f8c2850c2d 0x7ce55b8617050a)))))) (q (q (q (q (q (w 0x8da0fec2cf110d 0x7fe30c800500e6 0x8d20bec13b02f9 0xab2101c6710d76) (w 0x846107815d0c7a 0x34607c80d10c79 0xd207cc5550a01 0x126210bc40500fe)) (q (w 0x126a10dc38f0736 0xb0a118c5dd06e6 0x15c211fc5b30b6a 0x81615382a9040a) (w 0x24ca057c4e7015d 0x91e2ef85dd051e 0x1ed2127c2b105e9 0x192134c2e905da))) (q (q (w 0x150449940658102 0x14bc579426f8bc2 0x1fcc4978406850b 0xf9c5c680430012) (w 0x118c16e4043878e 0x2d0c04383e50012 0x44c43489048513 0xf1c14482998062)) (q (w 0xae650b87f2853f 0x139c1288043053e 0x3ec2e285c91496 0xf1c15c40fb878e) (w 0x68e11781a2853f 0x2d0a117c43313cd 0x1c0a942998532 0x18e012802700c6)))) (q (q (q (w 0x101c20181130511 0x17c407d4289878e 0x60e22d818281f7 0xae65138b1104f5) (w 0xa7c43480311685 0x9e40868a6c857b 0xf403b42bf84fe 0x7c614381f085ab)) (q (w 0x18bc02c803b096d 0x73c06d83630c02 0xee453c85d307b6 0xa206dc83b1052) (w 0x12c41ba82b70832 0xf92079c3c501e6 0x3b4093428796c2 0xb8e248849905bf))) (q (q (w 0x26c44db807f16f1 0xbb6334898285d3 0xbee20081130145 0xc061f383751255) (w 0xc1e01181b3168d 0x2bb2189c45b07c9 0x1f3c137431588b6 0xc5e27184d684df)) (q (w 0x91a0e8c1d10339 0xe0c264426f84de 0xc8a18dc8630ac6 0x14ac2e9431f8022) (w 0xddc2bc4323887e 0x1012193c3e307ca 0xcc152432987a2 0xb041d583528663))))) (q (q (q (q (w 0xb0628c87cd0b46 0xcce2f885950b89 0x19c0298329120d 0x242409187d1020a) (w 0x1cfa029c0351402 0x13ac39d80530d16 0x15ac2b684330b4e 0x75416085690e86)) (q (w 0x11842ef893303b6 0x116c39e853908be 0x17c4576844b0e82 0x76c0ea82c10666) (w 0x1184499844b0bbe 0x17c4576853908be 0x136026873e80a7 0x19e2f084611349))) (q (q (w 0x41623588751489 0x48e52288111531 0x27220edc2df0921 0x208c3e085e907de) (w 0x1d8c10f87528583 0xca62558a1885bf 0x159c2e9835d1245 0x185c36a8533031a)) (q (w 0xcce41d87b30c06 0x1cdc39181610f75 0xd2e500840a868b 0x5ce0b984e30651) (w 0x4120a8c1511259 0x4544944105877e 0x1354048857a86ab 0x13741aa88548123)))) (q (q (q (w 0x23405143559712 0xd7622e83e4811b 0xbee20382fb0805 0x12b4185840308fa) (w 0x5dc4be84d486cb 0x7444b64177895e 0x6ec14a414d829a 0x15c02a82c683a3)) (q (w 0xee453b83db15d2 0x9e408682a4852b 0x1fd43b942c784fe 0x279a1b9c7770ef6) (w 0xbde37282f7089e 0x2d7c2f784631579 0xdee14d8a7286ef 0xe0e1e983d10019))) (q (q (w 0x145c28e836d06a5 0x16c41e883cf06db 0xe462b98966871b 0xe5e28b83950a35) (w 0x201c3d243998b62 0xcac2198590873b 0x41c08a85510a3e 0x87c515892c874f)) (q (w 0x15ac1d38034875b 0x17141ce43a78ada 0x15442c6858f074e 0x10dc594439d8a72) (w 0x1d0439f873d08d6 0xcc60188330874f 0x59a1eac0710245 0x26421ebc49f094a)))))))) (q (q (q (q (q (q (q (w 0x139c43643ef8be2 0x104631484108817 0x131a20bca450f19 0x106625486710262) (w 0xdc401280ed1655 0x1cbc16785228837 0x1c94393872b0e6a 0x2e544f0441d8e62)) (q (w 0x1cec4fc873c883f 0x1ee41cd82fa8847 0x1cfa17dc4e5060a 0x17bc2e24425948a) (w 0x1d041dc873c884f 0x17bc1bb88908863 0x116c221831286ef 0x6b400b44439122))) (q (q (w 0x6b621384df0bde 0x137c224c0531661 0x1124477444f884e 0x137c276865d0fbe) (w 0x1ce2224c49f084e 0x1cdc4f88455957e 0x112421384ed0e46 0x112621384df0e86)) (q (w 0xa240898b4307cd 0x1d02089c403080e 0x6b422bc73f077e 0x16dc4988ac488bf) (w 0x118614f823d1122 0x264402183770b92 0x17bc21384df09d6 0x10c4224845f076a)))) (q (q (q (w 0x62c3914377835a 0x127c42e83210fee 0x1a6435b82ef059e 0x227c34e87df0cfa) (w 0x13b439f846b0e86 0x1d0421384df06ee 0xb84342418b835a 0x2af45418a9b0e72)) (q (w 0x56c21984350cfe 0x63c30486b50d7a 0x127c16785811032 0x11bc356418f8022) (w 0x17b40af809b08da 0x208c3fc860b0c66 0xb8600886b50d7a 0xf7c04d8a9b16f9))) (q (q (w 0xb3c30586330cfe 0x11bc134409b8022 0x57c26185ed044e 0x26c36387130b5e) (w 0x113c3a282e1115e 0xfb455f873900a6 0x63c0a48147093e 0x264438c85ef06ee)) (q (w 0x1c8c2f784490316 0x1d0c3a0842709da 0x1cec0d6842709be 0x1cea029c42709d6) (w 0xfca04dc42709d6 0x116c576864b1662 0x26c39f85ef08d6 0x1d0c21384df06ee))))) (q (q (q (q (w 0x6b43a0842709be 0x10a04dc0530e7a 0x1cf41e385c908c2 0x14c21384eb09be) (w 0x17bc224809b1322 0x26e45c8053957e 0x1d1a0c5c16d1019 0x21c204418f8846)) (q (w 0x6dc1c641ad861a 0x29a42e442698706 0x9042e442e18b8a 0xc417142418812) (w 0x13da171c3110716 0xc8624c83118756 0x49c19040ed81da 0x1d02076c5c501da))) (q (q (w 0xc442484321886e 0x49a076c5c501da 0x119a188c3710836 0x49c12e8499075e) (w 0xc845988a24824f 0x9a439e87390e96 0x8c0aa897d1156 0xe0c2da85b1024e)) (q (w 0x3b41888035079e 0xf441718409010a 0xf1c2e482510b8a 0x214076831100a6) (w 0x172412882e30812 0x17c436740ed87a2 0x2ba076c0ed0bea 0x1c8a057c5b50b62)))) (q (q (q (w 0x1d2c3a38b350df2 0x154449f8b87024f 0x2a9440784d507fe 0xe0c0bc85b10ff6) (w 0xdc212ec0ed015e 0x2292134c311020e 0x9241ff80850fd6 0x16d45e182690b86)) (q (w 0x92626f838302f2 0xc4410d838f03b5 0xffc04285c3114a 0x5e42da893f048a) (w 0x1d1a042c4df0706 0x10743a281db873e 0xe4412085f10437 0x2141248b85061a))) (q (q (w 0x5e4057825d09be 0xe0c1da85b101da 0x6b2042c3c7079e 0x234c09340ed8062) (w 0x1d12093c5510af6 0xe3410d41ad873e 0x44409384dd0276 0x10240438a23005e)) (q (w 0x3b41e783830b62 0xed41e384df07a6 0xf3c10d411189ce 0x17242f883b5078e) (w 0xbb439c412784ae 0x1c9209dc20f0a5a 0xa2c09d8717052a 0x1c0c383868f0c1a)))))) (q (q (q (q (q (w 0x1cf421b89a10e8e 0x49c1c681bb0e96 0x17242f88111099a 0x137c273874104ae) (w 0xf1c1c18129079e 0x4461e9808501da 0x1cf43a084370ba1 0x8045b980ac8253)) (q (w 0x4a6094874a815b 0x67409b80ad058e 0x3b41e781ef0432 0x53455287fb07a6) (w 0x15441e385b50036 0x95c0b685b11672 0xe0c04281110b96 0x2b413c8128826f))) (q (q (w 0x6242bd811f02ee 0x5b459c8551026e 0x1fec55285cb04ae 0x16d42d880ed0222) (w 0xf1c1e783d30706 0x2a9436740ad810a 0x21a076c0ad0ff6 0x17c41718409130a)) (q (w 0xf4c1e884ed0d9e 0x21e07680ad010a 0x4462e485f509ed 0x2b4076808704ae) (w 0x24fc0934085810a 0xe0c0558b7f0aea 0xff41fd83d307a2 0x21423e847f006a)))) (q (q (q (w 0xc84421408789ee 0x2e1439e874b0e72 0x14c2fa82e1065a 0xf3c1e983d1010e) (w 0x11fc1fe8469078e 0x66a043c08508fa 0x263c0db81a91266 0x17c42e481990286)) (q (w 0x139c27681690d9e 0xe0c2da85b1010e 0x21423e847f006a 0x2a9404686ce810f) (w 0xfec23f80870ff6 0x1bba042c5b1010a 0x192043c155124a 0x1961e383d304a6))) (q (q (w 0x35c237855b0c79 0x17a442385e7055a 0x1bf438388230c1a 0x83c39e843710ce) (w 0x1c8c3a587fd0e8e 0xf1c1e787410e86 0x24b2055c085011e 0x69432d814302ae)) (q (w 0xa0c43b89cd0cd6 0x1d1413780670e72 0x83c04382cf1422 0x16c439e873b0e46) (w 0x17c41e383830b6a 0x21400e80650e6e 0x21e05580530e8e 0x214043840b0e85))))) (q (q (q (q (w 0x149a055c67b010f 0x21c26080850be2 0x72055c0ab0b02 0x16d412980651112) (w 0x1cdc032c0850706 0x941988352815b 0x1ce4450824b0fde 0x2bc41d685511662)) (q (w 0xf441c183b50f5e 0x1c8c0b083cf0982 0x2b4055874700ca 0x25843a34065810e) (w 0x19604280ab00ca 0x21e2f8804f0041 0x2ae04385f11275 0x2b607781df0525))) (q (q (w 0x66a076c30b0de1 0x14c05580210be2 0x28400b40ab8896 0x1ce44dd8878824f) (w 0x2ac5e680210e96 0x7640a941298176 0x215a09bca1f0342 0x111c2cb413b85f6)) (q (w 0x102c0a6ca07052e 0x94409b41538252 0x9540a6413789ce 0x24c09485cb029b) (w 0x55609480ab0a8e 0x17d42e6814d0251 0x4ea0a6c15509da 0xc1405f880f0706)))) (q (q (q (w 0x2e24200893e82ab 0x8ac116835482d3 0x266408a88e30fe2 0x5a20bbc7a7061a) (w 0x16cc47141698dce 0xc340b4811502ee 0x5a612989990f4e 0x5a42da887f0705)) (q (w 0x25120b4c2530102 0x28820bbca210996 0x26c409d807b80f6 0x11944d2419989ca) (w 0x24d42ee419b8bc2 0x6860cd828f0f9e 0x14520d4c8eb0fa9 0x7664f586e51566))) (q (q (w 0x77e23588f91489 0x86601a85730605 0x17a10dc3b71089 0x86202fc035036e) (w 0x276c00640cb8196 0x12c04541b793ba 0x10d41ad882e8097 0xb2c417408b8772)) (q (w 0x332115c3b9086a 0x240664007800e 0x116022800c8013 0x32066c3cd0019) (w 0x3240064047808e 0x17602e800c8193 0x3202dc05b0019 0x30c00640838106))))))) (q (q (q (q (q (q (w 0x3605e800c8187 0xdea05ec3cb0199 0xf441b240cd8452 0x9065ec8bde845b) (w 0xd2a122c3830a25 0x25c405942498706 0x95605e85b68167 0xecc1c5847d1209)) (q (w 0x12b4257838884bb 0x20a406d8a7684d3 0x100455685e481b7 0x634460428b88d2) (w 0x185453285e68597 0x174a171caeb0646 0x20ec21f8ae506c6 0x226a176c5bd0dda))) (q (q (w 0xbee220805780ae 0xc0e23f807f1099 0xc4629881491359 0xc8611c86cb0bd1) (w 0xc141e784770805 0xf7c31a80968647 0x972035c06b00aa 0x12ac0db409786de)) (q (w 0xcb62b1881a836f 0x29c218ac5f30629 0x221a5c8630ac6 0x1a004c0490216) (w 0xe0a004c0090216 0x232085c5b10f52 0x101c201807f00f6 0x42c203407b8216)))) (q (q (q (w 0x36e21b80da811b 0x10a1aac4591255 0xdd4084435b84a6 0x16da1b1c025075e) (w 0x11fc577423d847a 0xdbe23e88a286cb 0x8ba1bac43d107d 0x20ec25c85d3058a)) (q (w 0x2e6449f422f8d6e 0x6ec0fb8b85006a 0x200452780bd1582 0x21da1bbc4ab0452) (w 0x1c1c306837b966a 0x14b452987470e46 0xe2e3a387390e96 0x97c3a3837b0e45))) (q (q (w 0x14b452987070c1a 0x10dc14a437b8e8e 0xfac0548230852b 0x21f4202423196be) (w 0x20ec41b8736871b 0x1ce458d874b0d62 0x12ac5fb43ab8e8e 0x6b41d7c22d075b)) (q (w 0xeac3fa87430e46 0x2a94573874710da 0xebc03c43cd80ca 0x2b9c1d583cd0cae) (w 0x1e60328aa510da 0x13741d5c15711d9 0x100c234847f16f6 0x2fdc2db830b043a))))) (q (q (q (q (w 0x13dc0bb87470282 0xebe359806500f2 0x137410e84690755 0x2dec2db830b0dbe) (w 0x1fc39b814117ee 0x1d1c1d785c9071a 0x5a40328177003a 0x761c5807909ee)) (q (w 0x7403fc4e70d9d 0x25c4f3401d80f2 0x27dc22d80a90936 0x11f41ab41418be2) (w 0xc2c20189890586 0x21c481826f17ee 0xb520b4c5f1048e 0x8dc53185e7108e))) (q (q (w 0x19ac333865b1046 0x19c14182a704c6 0x20dc1cf86610e8a 0x2c6c3918737041e) (w 0x5dc0a081690e72 0xfbc2e485271496 0x19403c801d0be2 0x763a3808f07da)) (q (w 0x122c03cc22f0e19 0x20c416e83e68283 0x100c203847f1686 0x11c2db4169878e) (w 0x132c1858047960e 0xf1c00e80430dd2 0x132c02341778b8a 0xad44f082bd004a)))) (q (q (q (w 0x17141e3801d02ee 0x5de1e38a0a808f 0x91e22d837b0e95 0x1ce4123841f13cd) (w 0x25c4200824d0536 0xc2c2688371006a 0xd9427b86a7061a 0x740bb804704a2)) (q (w 0x11e2e485c5078e 0x1a9c24d8b9504b9 0x5de00e89e71256 0x91657e8b070489) (w 0x27542ba88830515 0x9141f382c5158a 0x5dc22c845d08b6 0x74128824309ee))) (q (q (w 0xd420385c50b92 0x11c201847f08fa 0x2d0c1aa4177878e 0x101c23f817702d2) (w 0xf1c00e80470806 0x5de1bd8738808f 0x15d40c4827d0715 0x274427b89d50ef2)) (q (w 0x8f42e5407f80fe 0xd45a18ac500fe 0x11f423f802501de 0xf1c2018407048a) (w 0x24ac4f380470be2 0x293c3a2407f803a 0x1d2c1bd8a110e72 0xb142f887470e46)))))) (q (q (q (q (q (w 0x26bc0238ab313ce 0xe2414f83c71072 0x7416e8025160e 0x279c03f82b51256) (w 0x20ec529874a8313 0x9f439c85e90e1a 0x2f340ce8a8f03da 0x62427381ef02e2)) (q (w 0xa7c41c8469135e 0x80458383890fe6 0xb74012802700c6 0x24ac4e8807f056a) (w 0xf1c00e801b13ce 0xf9a013c0470be2 0x1fcc4828a131412 0x9c243845908ba))) (q (q (w 0x9e1e3801d008e 0x1c8c3a18af10e6d 0x1e1c2f881d2808f 0x179c38886dd0b92) (w 0x95c02387fd0e8e 0x95c08885ca808f 0x13ac0de874680c7 0x1d0c12b80630b96)) (q (w 0x1d1a031c7230e6e 0x134c0ab84df11be 0x179c172855109ba 0x1934313870f07ee) (w 0x197432f865b093a 0x8439c89c90162 0xf641db81230e82 0x1a9439d80710022)))) (q (q (q (w 0x1abc0d6407f8e6e 0x48c3fe87410e8e 0x1c6439b86a500e2 0x1fe38c807f0e7a) (w 0x1d2c058c4371241 0x1cf421885c90be2 0x9c20686a50e76 0x44639f86a50b02)) (q (w 0x444091c7fd0e8d 0x95c031872300fe 0x17c4130874a8223 0x251c10e85c9106e) (w 0xbdc144863e82e3 0x1ce40108bf50616 0x26ec255894702e2 0x154408887410ffa))) (q (q (w 0x1fc39f8085008e 0x1cdc39180630d4a 0x874458404784ae 0x26ec255894710a2) (w 0x255c52f86d280c7 0x13f42558947043a 0x1fe3e088230982 0x157c2f483a50c55)) (q (w 0x18cc03f87450ac2 0x170437586f51046 0x1cfc03185810022 0xc8c39d40638e82) (w 0x1cdc403871900c6 0x1cfc02387490e46 0x35c14240638e82 0xac3a3820f0972))))) (q (q (q (q (w 0x136c15883c10e76 0x1ecc31082e50bfa 0x211430688c707ee 0x1bdc35b88230d2e) (w 0x7ac2dd86ed0dd6 0x16ac2d6822302ae 0x15443eb8b590472 0x1c640388749100e)) (q (w 0x1d0403188330e6e 0xae02387490e46 0x18e02388330e91 0x2c6a03fc92d08a9) (w 0xf0c52d80d7957e 0x1fc0f586250da6 0x1bac4118847153a 0x2d642c084c10b76))) (q (q (w 0x1d2439188070e6e 0x1fe031802b008e 0xc144268a7f09b9 0x55c27d84d48223) (w 0x44439d801111be 0x193441185e908d2 0x12ac2dd86f30dd6 0x1cdc40385511376)) (q (w 0x1d1c39180630e32 0x1fe023874900fe 0x1cdc03f83d50e7d 0x2a6203fc02b0e32) (w 0x446375869700e2 0x1cec14a87f30e79 0xcec20a4171909a 0x185c2fe80b70876)))) (q (q (q (w 0x57430d87b30c72 0x8dc11c85ad0446 0x824234817100d2 0x17a454e884707e2) (w 0x44439f8b5903d2 0x20ec33788230c1a 0x1bb437586f71052 0x18c03f874b0b76)) (q (w 0x1c6439b87230056 0xcca015c0470e92 0xfc4104823900da 0x201c4ca831b15c2) (w 0x1f7c41187c10c1a 0x1bcc37586f70dba 0x58438c85bb0dda 0x1d2401587430e6e))) (q (q (w 0x1f12031c723008e 0x1d2c40389bd01ae 0x1d24015874300c6 0xae39b8723008e) (w 0x18e2ac846d10a5 0xae2036c4e910b1 0x285203fca0713a2 0x2de54e862114ca)) (q (w 0x1f7206bc5b507c5 0xe4c01a4111818e 0x44410a842b085e 0x101c23f88308223) (w 0x9ba0aec3d10806 0x19cc48a41718be2 0x3342178a3d006a 0x20044ed8beb0192))))))))) (q (q (q (q (q (q (q (q (w 0x62611483f50792 0x60c4fa82310135 0x6762f885c908b6 0x1ba0d6c083080d) (w 0x133a037c8c71022 0xe0c26984d5061a 0x121c49541bd8b62 0x215c40a88fb04d2)) (q (w 0x1c8c0d48a4483a7 0x6a63a1873f0e82 0x5a0f4cb8504f1 0x7ec26a404f809e) (w 0x7b613c82bf058e 0x7be14180670289 0x1c54391860d10ed 0x1d0c2ab81ef0bce))) (q (q (w 0x2d242e284e50e8e 0x146c1ca835283df 0x43400341fb8a2e 0x88e02e83e48413) (w 0x26d2118c09f053d 0xf941f180610a7e 0xf1c09d423d8796 0x2474394413b89ca)) (q (w 0x91e2968b288487 0x93629988970fd9 0x57e0af85650d85 0x32421784f90221) (w 0x12cc0fd425d97b2 0x1741f341fb8016 0x8ec185895484c3 0x17c42e485b7169a)))) (q (q (q (w 0x31c12c426f8956 0x8943074259888e 0x1b6c2c54289894a 0x268c217428b8b72) (w 0xf82158cbd90482 0x205c2e040398072 0xafe1a88bf4857b 0xb0e0148b411095)) (q (w 0x174c14685330c39 0x10ec30e42d58bae 0xa8a16ac2d5087a 0x12c41a8819717f6) (w 0xbde2558a4c8547 0x56c42e838505e9 0x11ec215415b93de 0xc360ea893285eb))) (q (q (w 0x35a18dc2d707c5 0xc9a19dc97105ae 0x34014435583ae 0x56309801486af) (w 0x1b421b8c43f130d 0x7a416343859676 0xa2017c02f0062 0x6cc06180b9068e)) (q (w 0x8843f340b98376 0x13e2f8804e8713 0x1ee274830500f5 0xc14274810b0f71) (w 0x91e21b8246871b 0x13fa16fc2df14c5 0x19c44a082670386 0xb4020803d0ca2))))) (q (q (q (q (w 0x2944531838700ee 0x87c2f385e91392 0x12bc2fc403d8cc2 0xba41828665080e) (w 0x70e00484068083 0x32a07fc39101fd 0x7ea065c4e90956 0x1cea133cac106d6)) (q (w 0xba639f87411546 0x1cfc3a081df0e79 0x2bac54e862283bf 0x1b043ef883b0e22) (w 0x4461e48110870f 0xac21c8c09f07cd 0x18407a42b18192 0xeae3108a028727))) (q (q (w 0xebe2ec878f0a7d 0xf0625585730a39 0xa7a134c26907c9 0x191c0b242998532) (w 0x8fc5fa41658c4a 0xf0e59f85e6853f 0x24aa1e5c28d0c2d 0x4da14cc9e70532)) (q (w 0x1eca057c0af02fe 0x83c54341378ab2 0x20743c5417f8a5a 0xf4630e8654879b) (w 0xf4e2dd87e1097d 0x4421eac5b107c9 0xd040608a33057e 0x5f2088c3c908a2)))) (q (q (q (w 0xd4c28c417d83ea 0xafe191801683eb 0x4f2191c33106d9 0x4f647d88f109ca) (w 0x10e41ee80d30825 0x1c34337870f0d1e 0xb4421a88d481a7 0x30e061827a87bb)) (q (w 0x2a9427885f103dd 0xa0c54f41ef8e96 0x83c3a28067148a 0x14c39181db0e7e) (w 0x7452587410be2 0x76e02987470be2 0x125424d84790765 0x2a54498853f024a))) (q (q (w 0x112c0558087118a 0x21e0ed85f100a6 0x11a403488fd0bd9 0x63a0edc403080e) (w 0x63e4dd874510e2 0x7bc0298171033a 0x14c3a341718e96 0x8ec07f43b38e96)) (q (w 0x1d143e984ab04de 0x1c8c27b8365073e 0x2145528053008e 0x3fe2f885c9010e) (w 0x1ebc58d8b2d0e6d 0xee407f84e704a2 0x17240438085154a 0x11dc49c40ff8be2)))))) (q (q (q (q (q (w 0x21407f87410896 0x1cda042c0870be2 0x11a41a886e1036e 0x17a07fc939085e) (w 0x12ac23c847b0842 0x2274216405f97b2 0x3ac07f805f092e 0x2a54498853f01ca)) (q (w 0x112c02780ab118a 0x1c6439c85f100a6 0x2adc153404f810e 0x183403383dd0506) (w 0x1c3c38a87450d1e 0x11ac52280d313fe 0x1bc175804f0e82 0xb3c042873f076e))) (q (q (w 0x21c2f887190e7a 0x5c41d9809b0e76 0x13e3a581ef010e 0x25240dd820904fd) (w 0x15cc1818b0880bf 0x172c42b84d904ae 0x139418284ab02aa 0x2212042c3d901ba)) (q (w 0x4fc12b8b0d014a 0x55405f85cb045a 0x21406e84e5060a 0x80410a408587b2) (w 0x16dc4af80351592 0x122423e847f17ea 0x284116810b1446 0xc1403d808d071a)))) (q (q (q (w 0x21436784f11326 0x2165a485cf07b2 0x21e39f846b048d 0x2d2401087410e8e) (w 0x1092042c3d9010a 0x21c3a0409b9046 0x1cda043c3d90042 0x13540938157125a)) (q (w 0x5fc25587410e46 0x15444dd846b0cb6 0x1ac443c8b250e06 0x1d1c39f84e50a5a) (w 0x21439c8b350d9e 0x20da052c5cf07b2 0xc1458d87370216 0xdec36784f10142))) (q (q (w 0x2cd453c883b0e72 0xafc3a085cf010a 0x2165a483d9014a 0x179a052c5f505c1) (w 0x1bf441180bf9376 0x1d02069c74710ce 0x29406984370252 0xf640c740d387b2)) (q (w 0x2bc439140ff810a 0x1ff446c87431662 0x34c39b80ff0bea 0x23640df874281a7) (w 0x239c17085f50ffa 0x3fe2fa85e70e1e 0x2ca40dc84b10a91 0x101c2348a010bf2))))) (q (q (q (q (w 0x22cc45e82e50806 0x1941268739070e 0x158c0ef843710e6 0x1d0421880fd02be) (w 0x5c3a187af0e46 0x154405287fd11b2 0x34c1ec85f501fe 0x5e39b80850e76)) (q (w 0x3443068ab70555 0x198c383855b08e6 0x2cd45298879164a 0x84220843f0e72) (w 0xe9c1db8b0505d6 0x1cec047801d0e7e 0x1d1c2968737010a 0x2ce2032c3d9002e))) (q (q (w 0x21e40a8855102ae 0x1d0421880b081ff 0x11c07f87390042 0x1b3c29684ab00ca) (w 0x1cec39b80170e8e 0x34c04285cf07b2 0x173c043838a802f 0x26442fa801d0e8e)) (q (w 0x2c12023c085002e 0x1d041b98475086e 0x7402381270142 0xf644c885f50e8e) (w 0x7600b80850b9e 0x5c2e780af0d9d 0x11e042801d0036 0x10dc1dc89210e8d)))) (q (q (q (w 0x196042873b0e82 0x11c03280210715 0x2ea010c3d90b9e 0x1a1a023c02107b2) (w 0xd7c29a8a830796 0x1c0c4d38acb14f2 0xf6c348868f0cfa 0x1c6439182cf0022)) (q (w 0x160400e80850e76 0x8400b85f51556 0x11c3a084370772 0x64408f827c802f) (w 0x8601b8236803b 0xde54e8a1b0c41 0x281c1e48189021d 0x7ea023c447052e))) (q (q (w 0x1960dd89490402 0x21656b81c50989 0x1bb449681590079 0x21e37587c11046) (w 0x203c11683830359 0x13a057c30509c2 0x121c13440b1802e 0xf1c09d88fb102a)) (q (w 0x4442ed81968177 0x55c40940d388a2 0x34c5fa825c81ff 0x2e82069c1a108a2) (w 0x2f41f183e505b6 0x15741ca8b088217 0x188a087c51b0a2e 0x16f4375884505da))))))) (q (q (q (q (q (q (w 0xf7c0b780588223 0x2c04110823480b3 0x127c1a582ca823f 0xd0c1a68356824f) (w 0x6e40d980b9006a 0x4a611e805c8173 0x42a0a8c4ab1001 0xb72085c0bd0636)) (q (w 0x9403083eb047a 0x56654882ac82ab 0x1da0b8c4a305f1 0x211c10f803d0002) (w 0x8601d80208003 0xe0c49f8b871149 0x2c0a01dc0811332 0x4a4143403d8966))) (q (q (w 0x4a649a810a80ef 0x1cf20bfc5cf009d 0x63e0bf874b002e 0x238c00c813d0d9d) (w 0x16040138b6506de 0x661e383650b9e 0x264402183631589 0x10e3fe85f51692)) (q (w 0x200402180190e8d 0x660c78229078e 0x10e55880890e21 0x153c05e891100bd) (w 0x10c4dd83770fa6 0x1d040c782290e7e 0x1b3c29685810b9e 0x17e2c080190b9e)))) (q (q (q (w 0x160402f80a10d9d 0x1c24367405f8b9e 0xc7a09ec0a10113 0x1b1434e806f0cfa) (w 0x1cec38c82e905de 0x2d240af846b1322 0x115c39f87af0bea 0x1d0436787430e46)) (q (w 0x173c00c805f027a 0x9a00cc05f0246 0x20a02fc7fd0276 0xf1c1148701117a) (w 0x6600c804e8247 0x19209dc0bd0445 0x53c2e540659222 0x8a41e485b7052e))) (q (q (w 0x40a09ec18f0032 0x63c09e85cb09d6 0x28f2081c0190156 0x2744503413d888e) (w 0x96414d8035027a 0x40c00c8253031e 0x63c081825300fe 0x1fe00c80ab0452)) (q (w 0x6403f84470311 0x2943674019831e 0xd445fb813b0956 0x34c00c8447085e) (w 0x98203fc3c9117a 0x2945a4813b140a 0x12ac055c0bd0d9e 0x2f4081cbf701a7))))) (q (q (q (q (w 0x291209dc19d0032 0x1cfc22b846b0822 0x10cc09ec3390e82 0x1c0403f82b701ae) (w 0xb645b840d78276 0xcac21983e305ae 0xe740188107022a 0x146c2a88a6d0a3e)) (q (w 0x643a580d70a3a 0x1c0413884b1017a 0x172206bc19d0276 0x101c1228487013e) (w 0x279c37483e7120a 0x29b428e82b70576 0x12c413880d70542 0x6405e813b0e02))) (q (q (w 0x6ec1e28266813f 0xdb41ce854e81af 0x12cc00580190662 0x1f3c488807f0376) (w 0x124a08ac09f03a2 0xd9c5bf8035020e 0x2b0401e8bc50732 0x74406b811503f6)) (q (w 0x27c45e84b30376 0x29b4191407f80fe 0x1c04259810d0032 0x9d445e83c904e6) (w 0x34c12a409f80fe 0x1fc1398701013e 0xcc40fa40d38032 0xf54069853f08c6)))) (q (q (q (w 0x11412a800d14da 0x434380809f0192 0x6403f827304ea 0x12ac4ad80aa80ff) (w 0x92c00c85b30962 0xf9a04fc07f0052 0x2fdc5a380e10dca 0x92c05e8029013e)) (q (w 0x2f41f2409f80fe 0x27a069c07f0496 0x27e03f80d3156a 0x35e1bc836b0a31) (w 0xae204fc0d3013e 0x2d7c2d984b1008a 0x34e125886b0a2e 0x14741c287ff0279))) (q (q (w 0x9e413e85b30012 0x34c0f1853f12ba 0x10cc55a80d70052 0xf8a004c09f00fe) (w 0x16cc5fa851d056e 0x2403f824b017a 0x1c0402282808013 0x92c04f800901a7)) (q (w 0x324140400980fe 0x1dbc5fa409f8e02 0x92c004809f0b66 0x1141ea400980fe) (w 0x1fc12582550e02 0x27e00481b31682 0x35e00481b31681 0x42c562819d0401)))))) (q (q (q (q (q (w 0x27c13d80d707c6 0x240d980bd04aa 0x29204fc07f0496 0x41e2d9897700c2) (w 0x1b9414f83090d9d 0x27c5fa8019020e 0x41e0ce80090a1a 0x92c0d980bd16dd)) (q (w 0x41e083800900fe 0x2d0405281210725 0xb64014819d03b2 0x6cc00c823f05ae) (w 0x9dc1358bf50b66 0x41c01a850d013e 0xf8a083c0090372 0x1fc12580bd01ae))) (q (q (w 0x27c5fa8107056a 0xd1c374802881af 0x2f406b85150f56 0x16cc03f824b0366) (w 0x26004809f17ea 0x27e0118ab5064d 0x1b3a06bc2d7004d 0x257406b829f0616)) (q (w 0x2fdc13e809f0a7e 0x142c28488a704aa 0x22f4004807f0a0e 0xaec0e140d7878e) (w 0x16cc5fa8bfb0f92 0x41e0d9827904fa 0x6413687010205 0x35c083828f117a)))) (q (q (q (w 0x23ca081c07f078e 0x101c201815d0722 0x2fd45fd80f30576 0x640818a270b66) (w 0x1fc1e380d7020e 0x2fd415b8bfa81e7 0x24ac06981038b66 0x1fc0d980f307c6)) (q (w 0x34e06b83c7117a 0x1c0425883470b39 0x2d044f34045808a 0x3ce069802905b2) (w 0x41e5fa850f17ed 0xa4180804501e6 0x22f4004807f01a6 0x2dba022c0d7078e))) (q (q (w 0xb5c15a816900c2 0xf1c3748023004a 0x34c006810681a7 0x641e388bd008a) (w 0x124a006c00900fe 0xaa022c39b071e 0x8d40ab84d909ce 0x2742f2870f0cb6)) (q (w 0xd408b8469014a 0x144437482b5008a 0x3a413e804b0372 0xd7407780f100c2) (w 0x342a880190e6e 0x41c380821d0962 0x10a025c07f0012 0x1ff420587470a5a))))) (q (q (q (q (w 0x2240d4409d809e 0x87400c8737013a 0x1cfc04ec741033a 0x3400485510546) (w 0x12c052cafd0e02 0x34e03f8009020e 0xf9c16c81030051 0x41c380804b01a6)) (q (w 0xf92025c07f0012 0xf8c16c802901de 0x142c13e81e3078a 0x2403f81070096) (w 0x9dc03f809e8097 0x15d4367409f8096 0x27412c8721006a 0x3400485510e7e))) (q (q (w 0x14fc4ae83e515fa 0xcaa006c701013e 0x2ad429f874b0866 0x154403f851f001a) (w 0x12c38082770012 0xadc05283e68013 0x9dc25880090a36 0x273a006c04b0e02)) (q (w 0x146c15b800d156a 0x1c0425882770012 0x2aa004c04b00fe 0x245fb84ab033a) (w 0x192004c019117a 0x674469894901ca 0x1fc00480bd0792 0x3603985fe8013)))) (q (q (q (w 0x13c00b80090e79 0x12e0ce818e8013 0x9ea032c00902a5 0x1ce5fa8019054a) (w 0x139c03980330039 0xfe40388718803b 0xc6018813f05ca 0xad437880450145)) (q (w 0x11ac01886a7003a 0xf8c4e8873f077e 0x102c273873707ca 0x10cc387869b0e82) (w 0x217c2ea8283012a 0x1c3441d804b0e96 0x1ff44dd80650bce 0x7600c8009031e))) (q (q (w 0x7b40b681b50121 0x139c00e85b5017a 0x1d2c42f85d50506 0x179c386883b0096) (w 0x240c787fd1376 0x140c3a2401d8032 0xf544e8827f034a 0xa0c00e849d0b66)) (q (w 0x217c04a85d50866 0x20ec025874b0816 0x26ec2f3870d0d92 0x76004818f0ffa) (w 0x2ec0c787fd004d 0x139c0c7801d0b8a 0xc608c82ac803b 0x12b415a8051027d)))))))) (q (q (q (q (q (q (w 0x904158854708f2 0xf24223829717a2 0x63c3fe819d0012 0x1d1c021873e808b) (w 0x1ff402287411376 0x17c021c009003a 0x66412b4045831e 0x10c3fe80270d4a)) (q (w 0x640c7801d0b62 0x217c027401d808a 0x22200ec009003a 0x10e0c7801d01f6) (w 0x6402780171131 0x116021801d0012 0x192c027885f0281 0x12e022801d0012))) (q (q (w 0x7432580790bcd 0x1d2c022800910be 0xc82028c04b00a6 0x58411786590e1a) (w 0x217c00c864b0e6e 0x22ec02280530e96 0x24025801d00a2 0x10e00e87430086)) (q (w 0x1b3a022c01d0e85 0x1d12025c01d033a 0x253445a82ef0dae 0x2400c87091692) (w 0x260228043003a 0x2424140198096 0x2c40bf8019003a 0x279c11882988013)))) (q (q (q (w 0x268200cc3c707ca 0x6441d84330012 0x13c119821f106e 0x1ff41e380090e72) (w 0x662fa85c91692 0x10ec3068ad10409 0x17a442186c50e2a 0x1cec48280fd08d2)) (q (w 0x1d0c3d78b350e46 0x1d041b189e10e32 0x1cdc023835b1322 0x17d438485c90032) (w 0x13c3fe87fb1692 0x6601380090e72 0x5da00ec0dd009d 0x1c62021c04f0012))) (q (q (w 0x2914387865b0fae 0xbd406540458e82 0x111c0a689d10d5e 0x11420583c9140e) (w 0x28420587371636 0x1160218009003a 0xc140e9855103b5 0x17145b0873f004e)) (q (w 0x28427387371636 0x10c0228009003a 0x1cfc1778104803b 0x217c04980190e82) (w 0x213c39d85c50a3e 0x743fe87430bea 0x2641744027809e 0x2cc4234869b0032))))) (q (q (q (q (w 0x294c43c81810e06 0x1ce459a8743004e 0x171402787fd0012 0x1cf400e85f5109e) (w 0x28ea004c04f002e 0x2e428a4017843e 0x2fd406140198a2e 0x128c25281fe803b)) (q (w 0x10e00484f4804f 0x13ca022c00909f5 0x243a440478012 0x13e004825a8097) (w 0x2ca028c009173d 0x13bc36740098012 0x17e216874080a7 0x62a032c4290e81))) (q (q (w 0x118c50e4073895e 0x1fe1e3813480f3 0x2e0a044c22903d1 0x12ac10c4091895a) (w 0x2662f984428127 0x1aa04ec3450095 0x1ec020406b877a 0x1ee001815a8083)) (q (w 0x1d02013c5ab004d 0xf3c3a0409f8792 0x28e5ec87408143 0x1d02052c3490e81) (w 0xd3c3a040ab86a2 0x2ce22387408163 0x1d0205cc44b0e81 0x11dc3a040bb889a)))) (q (q (q (w 0x30e23c8740817b 0x1d02065c47b0e81 0x31c3a040d388a2 0x3060608740818f) (w 0x1d0206bc4530e81 0x10ac3a040c98192 0x3a6217874081bb 0x1a078c40d06a5)) (q (w 0x11f403f4007881a 0x6601e801880ff 0x44a020c9b30081 0x27c04c40f3878e) (w 0x4942a185dc81f7 0x49405d849281fb 0x295c045862a8177 0x16e4376882906fe))) (q (q (w 0x40e02a8a3e8117 0x172082c4af17ed 0x372083c4af095a 0x42e4d189271746) (w 0x4360328bfd01d1 0x192020c4e10081 0x28c03241138672 0x45e15d89de822b)) (q (w 0x45208cc0c901b9 0x30407441158172 0x4d605885148243 0x28c02d80ab01d1) (w 0x16e06081d101ea 0x12fc25281cb0c85 0x231c3d940f58972 0x85a09dc8230436)))))) (q (q (q (q (q (w 0x294014413d9402 0x38628a80e1027f 0x228407084b10255 0x4fe09f85148257) (w 0x4d20a0c46900c9 0x4da09ac4ab0ae6 0x12bc48641378ab6 0x4ae050812a829b)) (q (w 0x53e2b281630785 0x54e05584b10a29 0x1414281855f0679 0x1fbc01280f082b7) (w 0x192005c00b1142 0x27ac1f440258162 0x19449b80dc8163 0x5762ee85e103c6))) (q (q (w 0x27c1a080e30161 0x3bc2f140d381a6 0x152c014893507ca 0x57e04f83e481c7) (w 0x3a406e83691715 0x58604f815f13a2 0x57a08ec11d156d 0xad40794163821a)) (q (w 0xf1c1f185e31566 0x1e2c4ce878c81e7 0x1bac4118169948a 0xd54044416d8b82) (w 0x27c4808b608113 0x43408583e282ef 0xbc003410b813e 0x1012003c1af0346)))) (q (q (q (w 0x268c06e417f91ca 0x7dc1e0418181d2 0x27c08583e48313 0xaa408d811c8217) (w 0x4bc321411b854e 0x62e4e880dc823b 0x1f9451c89e901d1 0x27c22d8b5f02c2)) (q (w 0x63e5c580dc82c3 0x27c09080c113d6 0x1944e880b08243 0x116c2f4846901ba) (w 0x16f43758823013e 0xf8c16280508163 0x116c0b68191878e 0x109405841978162))) (q (q (w 0x2c62de86eb1046 0x6662de809b0dd5 0xeb402381850055 0x2c1c16e8b4b1262) (w 0x13c07980ef15fa 0x27dc1e383e30036 0x12c22d81970162 0x109404f815c8037)) (q (w 0x1bac41185e908d2 0xf1c04c40478b7a 0x13c023804a809f 0x6e22d801b0be6) (w 0xf8c18989d10301 0x11e0b6845b013e 0xc4c4e8883501b9 0x266411845b013e))))) (q (q (w 0xd040e880230251 0xa3c58381288047 0x8e4e8802301de 0x16ec375809b0131) (w 0x38c51485e28133 0x26f204dcb5f17ea 0x179c2f4846911f6 0x6c04c88490e1e)) (q (w 0x3ac46d40998096 0x17cc1d881090936 0x6e22d801b0132 0xf8c4f5883500c9) (w 0x208c22d8169013e 0x4cc5bb0dd6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8458710684608607181976158515478552),(2,218257487577106),(3,56826413405906990951268443),(4,7158192485145096011938),(5,72846562340419668203036763),(6,1769969085221101591),(10,2804229382568962916361),(11,441397847418920982),(12,8781713157805590405275),(13,139102516592792),(14,7158192487895150117023),(16,170427993464851),(17,626468692387831548229272666261),(18,8670969634721139122266),(19,93695403867315308245385244),(21,12215189656),(22,222656339492894),(23,846779546229620895),(24,1441273941313855536),(27,1752110268680986670),(28,471007293728267009061107150070535707639836),(29,71939609662749817034956953),(30,1071986469458370723),(31,10330406382452208730131),(32,8892371093253520957593),(33,131957033582760),(34,131957033337000),(35,76473413581740650729242745),(36,106663500800151),(37,120),(38,117654321586226),(39,139104395911381),(40,16108044356),(41,1135035214638686377),(43,4464526443738176921625),(44,841882647060106913235037519890),(45,581898316321025566623774482522),(46,959373384130699413),(47,999920077112557658),(49,66528037527631),(50,999920077649821786),(51,140754468823228),(53,3210116312178861694984),(54,8781690634857973473449),(55,47834258989081),(57,1040449724912836771),(59,626468692387831540531013558358),(60,1139528917520589001),(61,108210888596563415215185955),(62,8892402629445491703964),(63,127008023158991),(65,968380584794800279),(66,175929981460525),(67,13909232373584240123928),(68,4807475834065779912631305616416923),(69,36573511307567041064845342),(70,8560329699925943459990),(72,1071983719337189542),(73,8671014676764122529950),(74,208922913775708),(75,8855405546412485181637),(76,76473413581740650729635961),(77,42041703724425278046380262364296994970),(78,100066833260614),(79,14295916634),(80,14430134362),(81,14161297498),(82,129206375243866),(85,129206240960602),(86,103916332425365),(87,1085494518219350199),(89,14832803930),(91,1752110268949422126),(92,16980353114),(93,999913477022883930),(94,14967038042),(95,25637552362),(96,102814874558554),(97,14966972506),(98,13135613073079688339529),(99,102815008776282),(100,873801142919979098),(101,14966579290),(102,1058448729051619482),(104,351306061917151256),(105,626468692129532094651376558170),(107,121510330343514),(108,175928102060061),(109,1878069770197835800),(110,999920077649428570),(112,596759038729742035897977897050),(113,76473413581740100772528300),(115,15705358457),(116,990907380299677786),(118,1071984270166909123),(120,927853687049044059),(122,107598382784732876981469212),(124,199019188805706),(125,139104395894874),(126,9445872508950931579033),(127,6161757496308828241945),(129,25692219515670119061856277),(130,1040446975664152739),(131,1040456322787778709),(133,1053963273379463258),(134,8117513259417108389978),(135,72544257098552912827990183),(136,2535600808243238757451108337303580),(137,999920077648904267),(138,1139532765072736346),(139,128656552321223),(140,67103500501866938325287002),(141,11806425156818060148761),(142,2804134806976788209692),(143,1603451898894409763),(144,77681601437009041020919898),(145,8670938105673913131159),(147,1032557458388212109709316177948),(149,40047821170884990894712681814885081178),(153,10994736877532027912235),(154,1062978720179544154),(155,215511863255070),(156,131957100691567),(157,1860202156222226478),(158,968389382431424665),(159,71939794188743395593388122),(160,990907380299194458),(162,16108044456),(166,1071984270166532259),(167,6912663599),(168,1058472920119468215),(169,1071986469458436186),(170,626468692387831547679516893337),(172,210028196134943),(173,7343049349592778218679346555011114),(174,9445872498505571516506),(175,120960574455898),(176,9335011871934062461018),(177,8117526774615111057498),(178,23576045938032805247467550),(181,55617340003330373889319048),(182,1080992567791657051),(183,544982289659494429),(184,12027736557652217020487),(185,1085496718316200105),(187,14295916665),(190,100067035119783),(191,118211594076281),(193,1153060607123562683),(196,8671010159969147633827),(197,8191345276103985111130),(198,229256563843149),(199,77681601437014539183013978),(200,1080992568195080405),(202,1711436585125650469),(204,14362288219),(205,1153060608600088764),(207,66527702081604),(208,1153060608600088763),(213,5679624399387421229176268479791129),(222,8781695141207319666846),(224,1342130966160039973),(226,21475205157),(227,11216124833512066236456),(232,1058449279075770522),(242,8781690621113876734121),(248,216059135631419),(249,973117589113193549619383222300),(254,544982289659535380),(256,16913113277),(257,1032535693296722424225302241330),(258,792305202000301200577847869465),(264,6490650871193495840607651783475224),(265,8191345271159337296032),(266,846779546229661850),(269,227054990303311),(277,544985588395778121),(278,127558852731075),(286,76473229051248967887052953),(289,11806880069860931059744),(292,968382783214076054),(295,12027664488512367419461),(322,213312839983132),(324,227054654545955),(325,544997684567212080),(330,841837009003611811611706408985),(345,126034132625999394608021571),(350,4464472393944639283225),(352,1860034480430342199),(353,959382182841122972),(355,6936818044912614621354),(357,1032557449791930278424967626780),(358,1603350193397932105),(361,7220805239338911248834310493773852),(362,1824166764683681836),(367,945879889661094896923679580191),(369,115466435861701888441679902),(374,563016479713960013),(376,31133049908326391303356434),(377,56630687973455),(379,1085496718316462281),(381,4612231000717047078937),(385,1040449724912754841),(387,9335124487216131694765),(390,139103053521067),(392,13134590733973237112873),(393,139102516822164),(394,139104396075221),(395,8892389116447317893286),(404,1085496718383702182),(406,1612345298024783945),(409,567652135047507518371654696788342975217692),(413,990909029500248243),(416,1139539913106489500),(421,1720571877149917263),(432,195719647174733),(434,118211594346655),(439,118211795869897),(440,1531292598487629901),(442,563016479982190621),(448,25636249679),(449,14430134434),(452,218257487749171),(454,1040453574143320233),(459,1062978719843999914),(466,1261060124546637832),(469,2988723862498156331038),(471,77682819030223540106969241),(486,8634040063344364929092),(488,167680623869980),(489,66527701794852),(491,1324112719359836199),(504,25301065757),(523,1720507013413077083),(524,15386196902770717016099),(530,25637339227),(581,210022828949734),(606,131957100691577),(610,66527702081572),(667,15436030065),(671,139104127639708),(686,131957436235935),(713,8523323606392395554974),(757,210014103592991),(764,968380583385440407),(765,1603340847549161545),(766,216058464321554),(767,26374594578),(769,224855362748446),(770,544986138151632969),(774,3547457),(775,227055728476210),(778,213310356422684),(779,216059135492124),(780,217708402933788),(784,213860246470686),(786,217708537167902),(790,3252501),(793,3514649),(795,3219739),(800,3219749),(801,2804103279580172009500),(803,3252519),(806,3481897),(807,3219755),(816,3416379),(822,66527702040612),(823,3416411),(824,229254751731762),(826,3187015),(830,3481929),(832,3187019),(833,3219787),(838,71939757254703061325463722),(841,3137657),(847,3219805),(848,1603350193733214249),(851,88521290481813),(859,3416421),(868,3416427),(870,3187055),(871,16913400038),(873,14093816933753324683294),(878,3481969),(896,129206912049330),(901,27716886635),(968,16108044397),(982,66527030820914),(983,1884259),(985,215509513912350),(986,2877989338365145890834),(988,1040453574143393993),(991,544987237797502998),(992,3383607),(995,2804202359321729925138),(997,71637525696214962529476771),(1001,129208120131762),(1007,3481959),(1015,1071985917487964323),(1024,124258908332215),(1027,991342),(1028,3383390),(1029,991326),(1033,4464440851153048338457),(1039,66527030706212),(1040,544996034964373574),(1041,3383679),(1042,3137913),(1043,8121098343),(1044,3416405),(1047,544986138151632964),(1053,3416445),(1054,14021056788617881100317),(1055,68727597662268),(1059,3129423),(1061,990909030104408265),(1062,1040453574143320214),(1070,196819494158374),(1071,15704498285),(1088,115463853794978558131003447),(1091,544982289659494420),(1097,1396163717200535577),(1098,68727597793372),(1101,544986138151632916),(1106,1071983718196240547),(1110,208915598762044),(1118,129206710657187),(1119,102265185853589),(1123,25636298783),(1125,544989436820758578),(1126,1531399801005580317),(1127,544989436686442532),(1128,210014305083486),(1134,544983389171138582),(1138,1826937),(1140,881510031371803281407064424516),(1143,13208688504274579939426),(1146,68727597834332),(1149,1040453574143418569),(1157,3129583),(1159,1477227412391010374),(1163,1657393389933281360),(1169,1657386792527724585),(1171,128656686538949),(1173,120960709206164),(1174,170428262178854),(1176,13758865594),(1177,16980353196),(1188,1058450378654703779),(1194,1071985919434211494),(1195,1396176911071592495),(1198,132507057873052),(1202,210028196233247),(1205,195720318378052),(1208,13020618931),(1209,8892402627248079315142),(1210,7010587004609114611861),(1228,999917328870596761),(1231,1531273906789957709),(1238,1603340846676647972),(1244,12101446958458664722457),(1245,16108044399),(1246,16108011631),(1247,1917027),(1250,3431499767861028945948),(1251,1080990368634101844),(1252,170428262178838),(1256,10403119253),(1258,8781690634857772146863),(1261,129206710624419),(1266,11584821018158222712851),(1267,120960709206212),(1269,13624737989),(1270,990909030104391880),(1275,139102651064468),(1277,25636511791),(1280,14967038126),(1293,210013633863759),(1311,3136257265096450080786),(1314,25636331607),(1315,27716706391),(1316,13135613063733839470612),(1320,1720545485649231919),(1321,208915598770235),(1323,1531271707766693965),(1324,210014304919631),(1329,1720545485649231903),(1330,213862461562910),(1333,1720424541450518558),(1334,131404458803358),(1340,1711436583985127484),(1342,170435509936150),(1344,831994842449396930543895257113),(1346,1878054926387961875),(1352,25635856415),(1358,25636331551),(1364,25502392365),(1368,210014103625815),(1371,4169315483214023999516),(1375,16980517051),(1376,1062978718233223331),(1378,124808261599429),(1381,1711436585126027349),(1382,195721459228708),(1386,11807055738833701036141),(1392,25636429871),(1397,208915598581789),(1398,1153060609002922204),(1418,195720318345284),(1421,12483739699),(1432,15705358447),(1434,12483272765),(1443,9335124487216131555484),(1447,1040456323392266441),(1450,132507192090782),(1455,139101912670395),(1456,14295916630),(1457,1080990368768319574),(1468,132507192058014),(1474,113262516986039),(1477,1157547714076623044),(1486,3431499767861364490268),(1493,1139540462862434491),(1500,1720507014756221022),(1530,13020651699),(1531,124258908389563)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2232427 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x57c058cac100b9 0x22f403b40eb814a 0x291403bc45b16c2 0xd0429f8b5f01d6) (w 0x3ae22d8155047a 0x3ce04f89ed00c9 0x11bc3a980010ec5 0x179c23480f3148a)) (q (w 0x23c22d80eb0bd2 0x208c37680990036 0x62dd86eb0f82 0x146a04cc45b0322) (w 0x754075c9eb158a 0x1dc084c9310526 0x18404c83410a7e 0x41f6892b13ce))) (q (q (w 0x422000c01b08b6 0x12a03bc3410a7e 0x26fc02640018002 0x2afc58d80fb062a) (w 0x6000804f0002 0x2ee2026c9bb100d 0x208c2c989270282 0xb1c00386eb0066)) (q (w 0x2fd402e85bd005e 0xb5c2f181e103ae 0xf8c0308b5f01c6 0x6c22d83131096) (w 0x5b404f402f8002 0x5b4085402f805e 0xbe22d802f0067 0x2c6c4fd80d104c5)))) (q (q (q (w 0xa0c5af82a90e72 0xc4c42580610682 0x18342128a59013e 0x1bac37b86611046) (w 0x1d1c39f85bb0dda 0x4017808f08b6 0xebc5d5402f8036 0x12a04cc1a11096)) (q (w 0x157445f402f805e 0x3c405e88fb01ba 0x6c428d8517072e 0xf1c04c853f0966) (w 0x17403080790052 0x116c49589e705ae 0xbc4f382c500a2 0xbe000801b08b6))) (q (q (w 0x17cc1d880fd0935 0x116c00d8001005e 0x6e5228b608003 0x4841a0402f813e) (w 0x1460d0845b02c2 0x105c52288270f11 0x1bac411800102a2 0x6c02380510b72)) (q (w 0x16e4375882300a2 0x34c0c7401b808e 0x116c0cd816313d6 0xfa44f580e880a3) (w 0x62a03cc0ef01ca 0x177407583e91716 0x24c4149853f03aa 0x66422d805100f2))))) (q (q (q (q (w 0x208c01780470036 0x178a00dc5b90dd6 0x5d44ba402f8112 0xbc5af82d900ba) (w 0x32c06180350536 0x27ac18980f301d2 0x6c1f180010452 0x41c400404788b6)) (q (w 0x2ac41e6878c80a3 0x2c203cc1390d26 0x14403c83af047a 0xc4c0008183008e) (w 0x6c1f189eb058a 0x1dc0b6404788b6 0x1844f58047021a 0x6c22d831307c6))) (q (q (w 0x26a00dc04b02ee 0xb5c16d802313a2 0x5ac021402387c6 0x45c05480a7066a) (w 0xea406180650926 0xbc00381e103ba 0x174028809b01c6 0x178c011809900c2)) (q (w 0xb6c189833b16be 0x1e22d83e305ae 0x274422d88e501b9 0xca011c1990626) (w 0x6c22d8001000e 0x2b40878142805f 0xd0429f84b30362 0x174161802f0fa6)))) (q (q (q (w 0xc4c19d802300c2 0x1c22d83e305ae 0x5dc02580010036 0x202c02540078096) (w 0x25c249801b88d2 0xd94353845b07c6 0x400389f7078e 0xbe1e3817e8047)) (q (w 0x8c00d82130805 0xd94353845b07c6 0x1c4fb8001078e 0x204017804a8037) (w 0x600080070036 0x12c000819901f5 0x1c0278000800f 0xc2c08285f88003))) (q (q (w 0x462003c403080a 0x1c2c375401b8146 0x13402540238b76 0x2e40508064805f) (w 0x27942ff4033817a 0x17ec0e080438b56 0x18841428651135a 0x5bc443802d0f66)) (q (w 0x211c4fd83b7118e 0x2d7c1a0402d859e 0xcc06e80a50182 0x11e05e80b90142) (w 0x1fbc08a404f953a 0x6c06081d080a3 0x2940558b5f0052 0x2f400dc0b900a2)))))) (q (q (q (q (q (w 0xf5c0c3804480a3 0x11611a86710406 0xd40dc829b0d19 0x8a400d80cb0186) (w 0x14fc09f405d860e 0x842ff85fa80c3 0xedc46681fd050a 0xa9c18880f480ef)) (q (w 0x5bc55b8617050a 0x188453583b90456 0x1dc39b4079859e 0x6a044c62100f2) (w 0x2914255830711ca 0x4dc04487710ee6 0x156c2ac85570aa2 0x208c37688290d6e))) (q (q (w 0x1bdc30686eb0f82 0x1d43df40898b72 0x231c39f407588e6 0x1bac4118089012f) (w 0xb43a640898b72 0xb6310807900ee 0x232c466821107ad 0x1d3c10f8893125a)) (q (w 0x191c016875f0ee2 0x156c2ac81370c4a 0x1bb433088290d6e 0x183437587c11046) (w 0xb7a016c5b90dee 0x231c3a9407580ea 0x224016807580ea 0x1bac3e0882309fa)))) (q (q (q (w 0x17ec3b9402d8b72 0x174142849d0956 0x1dc203bca45119a 0x1adc03b807980f2) (w 0x1bac41186ed1052 0x18842dc86f70c1a 0xe84491814a80ef 0x26b422284a5038a)) (q (w 0x1bb435b86050bf6 0x1bdc30686f30dba 0x12e2044c69f0c82 0xb440d388870086) (w 0x1d7c14481f3003e 0x291446682850112 0x198441486b7076e 0x183437588230dda))) (q (q (w 0x193c31085b90dee 0x208c37686b700f2 0x16e437b860d0dd6 0x13f42e7813700ee) (w 0x156c2ac85570aa2 0x1bac4118097005a 0x1d1c000873d0b72 0x7144d6401f805e)) (q (w 0x8ac0b78617050a 0x1adc1678a6b0772 0x16ec37b860d0dda 0xe2416488e8805b) (w 0x1441dc80450b56 0x1d3c25583071266 0x1f04306802d0ee6 0x1bb437586f70d6e))))) (q (q (q (q (w 0xfb42ab85510b76 0x18943238621026e 0x112021c5590ab6 0x1f0410f8a6b0772) (w 0x1bac3af87730e9e 0xfb42dd802d0dda 0x18842ab85510086 0x156c3128647026e)) (q (w 0x2adc2c540438ab2 0xee44cf40518746 0x1e6142805080ef 0x46c03c80df00ad) (w 0x11a401d871b00ee 0x12ac02e83b90bd2 0x1dcc41486dd0c1a 0xb437686f30dee))) (q (q (w 0x1a2431083ed0b76 0x35444d403b8c06 0x7c40f982a90872 0x1834376882900ee) (w 0x15e1dc85bb0dee 0xb43af805d94d6 0x10c01d862107da 0x156409b85570aa2)) (q (w 0x1542ff402d8ab6 0xc942fd8a490026 0xb3c2c28583041e 0x1bb441486b702b2) (w 0x1bdc30686f30cfa 0x4e30886eb1046 0x160c48781710bf5 0x19d4009403b8b0a)))) (q (q (q (w 0xab4009c03b0cee 0x1adc1f685590aae 0x1834379867d0dda 0x1bac4118a910dee) (w 0x1d7c4e4874e8077 0x1f042f481010076 0xee3758823009e 0x1adc2ac85570025)) (q (w 0x4e379867d0dda 0xab2021c7d30ee5 0x10c37b860d0026 0x2ac548803b12e2) (w 0xb454e80a10066 0x155c2dc86eb1046 0xa7400e401387da 0x1cf4009801e803b))) (q (q (w 0x4e3a3802f0002 0x17c05285091755 0x15d42b98035018e 0x7c183801a803f) (w 0x201a00dc0b90956 0x32c01a40138026 0x7e2ba8573003e 0x85428e80ab17e9)) (q (w 0xd414880c10372 0x32c061830700c2 0x12ac05c801b003e 0x4e009804a8037) (w 0x296452b82070755 0x208c2c385890bd6 0x1bcc37588290dba 0x1e0200fc5b90dda))))))) (q (q (q (q (q (q (w 0xc644dd801f0046 0x8c3c6401f8e8e 0x1e44025801f0f16 0xa0200fc0010026) (w 0x12404181f914da 0x8b404681e517ea 0x1cc274847f1402 0x514016c305071a)) (q (w 0xbc25e804a805f 0x1ed2017c013003e 0x12e42f382c90ac2 0x89411386b71046) (w 0x1bb4375847308e2 0x12842dc880b0f5a 0x248c106814a8067 0xedc019403b8516))) (q (q (w 0x229400b87588067 0x21341da838300d2 0x1da42f484690f72 0x1a4c09c83050aa2) (w 0x5e403879b0942 0xe0c45288810ead 0x11a418287b9169e 0x179c2f4848b0aa2)) (q (w 0x16e437588230f82 0x5e00b80230ece 0x12a011c0a10f71 0x4c017801f002e) (w 0x26f4212801a802f 0x5c2dc86eb1046 0xcfa00dc04b100e 0x34338401f86b2)))) (q (q (q (w 0x1f0410f82c11392 0x83c0188922801b 0x343a8806d0e4e 0x1bdc36e860d15aa) (w 0x16ec37686f30dd6 0x11a405c84ab0aa2 0x4dc00087610bd2 0x129401d400d918e)) (q (w 0xb4404583d30972 0x233456a802f80a2 0x1a1409b86410bd2 0x1adc2ad85590c42) (w 0x1bcc36e86ed1052 0xc642dc86f70c1a 0x3446380b90026 0x3600980170e8e))) (q (q (w 0x18843428285005d 0x1a4c522800c805f 0x2a440368242801b 0x17409b403180ea) (w 0x1f0430680310077 0x15442dd86eb0dee 0x20943b1855b0ab2 0x343c6877d0b76)) (q (w 0x5c00980010956 0x7c0cf400d8036 0xbc42fe82c90566 0x1ecc3388683044e) (w 0x1e541448565093e 0xba00fc3b70ed2 0x1bb441486b7119a 0x1bdc30686f30dba))))) (q (q (q (q (w 0x1904238855b0b72 0x11ac238801f026e 0x13f418c88c70bd2 0x271c2dc86ed0dd6) (w 0x16e437588230002 0x5c009800d16c6 0x3602588070036 0x6e15681c70551)) (q (w 0xee416884350071 0x33c19c80510e7a 0x145c5a3851d0a3e 0x242c25584dd02fa) (w 0x1bb433788290632 0x18dc12f86f30dba 0x2a7431086850f66 0x208c02389fb00c6))) (q (q (w 0x1d1c00085bb0dd6 0x5c006802d060a 0x28043dc401f8026 0xc1445289d50706) (w 0x12ac00f890b005b 0x4c2dd86eb1046 0x1d1c29b8017001a 0x1d4402b874c803f)) (q (w 0x55c54e8239026e 0x1ee426e80690142 0x211c18284ab109a 0x298c01d402f8aa2) (w 0x1d944e38755043e 0x27ec3e083ed005e 0x16ec3758823108e 0x17a42f38469104e)))) (q (q (q (w 0xbe2dd86eb1046 0x15444de84ab0059 0x16ec37588230bce 0x340008747005e) (w 0x3600f8013002e 0x100a009c9db0105 0x12a00bc0a1017a 0x2e4576400d801a)) (q (w 0xc34033401f8be6 0x12ac28b85f315da 0x1cf2016c5390ad2 0xcc39c402f8002) (w 0x177428f87450e7e 0x2afc01780b90be6 0x28405e815c8063 0xc62f980b90062))) (q (q (w 0x5bc4b581c90c29 0x140f882c9054e 0x1eb431287b3044e 0x1adc250856114ca) (w 0x179c37b860d0dda 0x1bac1448823108e 0x1dc39c87450b7e 0x2a7437688290772)) (q (w 0x1cf42de86eb1046 0x340008abf0062 0x16006802d0003 0x4cc30a80b504c9) (w 0x1dc04287ad03e2 0x1ce432783b90f5e 0x2b8450d80370f66 0x183400f8a9d0e86)))))) (q (q (q (q (q (w 0x1bdc41486611046 0x13f42dc86ed0dd6 0x40028abf005e 0x112000c04b001a) (w 0x16a42d585ff0c8a 0xc6452485fb0042 0x233a002c8290d6e 0x1cfa006c07b028e)) (q (w 0x44a00fc73d076e 0x8646880f908d2 0x1c6439189b90e75 0x3740638034805b) (w 0x1f1c07f4025804a 0xb94173806b12aa 0x314008883d059e 0x1cfc39d8723005a))) (q (q (w 0x1adc3a5873d0e32 0x19f4376883b1052 0x4600085b90de6 0x7c554806f05c5) (w 0x1d1439e87190e7e 0x208c376883b0e96 0xbe00085bd0dd6 0x5e4141801d1669)) (q (w 0xca417f82050126 0x444270897303ce 0x2bac037821b05da 0x7c39180111552) (w 0x1d2c39e87190e7e 0x1834376883b0dd6 0x12ac0b985bd0dee 0x12c01780010ad2)))) (q (q (q (w 0xac53e83168023 0x16f417286eb0f82 0x7c39b807111ba 0x4401787190e7e) (w 0x26fc2fd40118096 0x76000874b10be 0x92417c82af0105 0x1a144ea88a50cea)) (q (w 0xaf454082e506fa 0x12ac2b48723005a 0x19f4062801d02e6 0x1bb437986b71052) (w 0x1c6439d82cf0b72 0x13042c0874b0e7a 0x400880af07da 0x8e05e8022805f))) (q (q (w 0x217c00e8acb0e76 0x185a00ec0010e96 0x204c1dd814902de 0x137433a815705f2) (w 0xb941be86850d0e 0x1c8c01682bd1502 0xb3c38c83ed0982 0x24b439c40318e76)) (q (w 0xca41c1815717ee 0xc4271814d01da 0x15a417b873b018a 0x19f43e0801d0956) (w 0x1bac35b88291076 0x1cdc2de86ed0de6 0x442c0874b0e7a 0x460258001005e))))) (q (q (q (q (w 0x208c4638aa905c5 0x1d1437686eb1076 0x7439f80010e96 0x16e437686b71076) (w 0x1045bc81bc803b 0x1012017c30309c2 0x1f4a018c0bd0142 0x5e44b880338146)) (q (w 0x13844b9832905fe 0xca01cc5690956 0x54c1878971114a 0x16c59a4033826a) (w 0x25742ea81250506 0x181421980330a3e 0x1d2c2b480390e76 0x2c6c4ab40338002))) (q (q (w 0x257407085e70da6 0x13042c083b10176 0x1cdc2b484ab09fa 0x18b454280588073) (w 0x9e4148619004e 0x9c29a8149097d 0x11a401c873b059e 0x1adc01987371012)) (q (w 0x20f43e0808f01b6 0x208c39f88c71076 0x43a5882906e2 0x3d42ea40338e46) (w 0x1cec16780270a6a 0x1cdc40484690072 0xdc4019818702e6 0x1cfc00f883d118e)))) (q (q (q (w 0x36c41d88290d6e 0x1f04411808f0e96 0x272439c40278002 0x266400380690e6e) (w 0x9c05e80a10062 0x1bb437580db0f82 0x74008808f0b72 0x12c39e80010e96)) (q (w 0x14d40ca84c4800f 0x208c41e88c70596 0x1bb437588291076 0x1cfc00f85b905e6) (w 0x2082008c0010e96 0x217c59884b9049e 0x208c1a586ed0d6e 0x1bcc3ef87430dd6))) (q (q (w 0x43d7874b0b72 0x2840098030803b 0x20bc28f843702a6 0x16e437686b7162a) (w 0x40c01f8a3e803f 0x3400e8b55003e 0xb2c33a80f71522 0x1c8c17d86a10c2a)) (q (w 0x63435b831907da 0xd2c37a86330dda 0x1f7c3a186eb1046 0x1d2c3d685b90de6) (w 0x3600087190f5e 0x207c58a81cd0239 0x5941d2880a803b 0x3c172885d0832)))))))) (q (q (q (q (q (q (w 0x741628337065e 0x1bb40c686b705f6 0xd2c57086f50c66 0x1bcc3ef86eb1046) (w 0x61c02987ad0b72 0x1d0c3d7874b001a 0x438c82330762 0xc417e8012801b)) (q (w 0x341da83b9002e 0x2bac165400d81ce 0x1f7c411834b153a 0x1bcc37585351076) (w 0x10dc2dd88950dda 0x1d2c00680810062 0x3600087430f5e 0x2bac00a83a50595))) (q (q (w 0xac0c385e91552 0x63441d83190e32 0xd2c37a86330dda 0x1f7c3a186eb1046) (w 0x1ebc3a585bb0de6 0x2c6a007c001000e 0x29ac2a88a630256 0x2f405d895d0bce)) (q (w 0x4e39b83b107da 0x73c57580370c29 0x39c0098a791596 0x63441187c1001e) (w 0x53c37686eb1076 0x1d2c00687370b76 0x400387430022 0x188454881aa801b)))) (q (q (q (w 0xa5434280bd0142 0xb40a382bd1502 0x1bb441482cf0e46 0x1bac41186f30cfa) (w 0x1cec2dc86f50c66 0x3e00087190e96 0xb2c3298a910035 0x3c0c38aeb0c2e)) (q (w 0x67c29981cd0b02 0x1834376883b059e 0x1bac4118ae10dee 0x43a5873b0b72) (w 0x1bcc3ef832d119e 0x1d0c39d87af0b72 0xf40a985f8801f 0xb942a887390812))) (q (q (w 0x1c8c04e88ef010e 0x23c37987df07da 0x7453140158e6e 0x540c38aeb14d6) (w 0x2f405089990e6e 0x2b84007808f01b6 0x1adc41d88230f82 0x1bb4375851f0a66)) (q (w 0xb3c2dc80e7033e 0x441f6800d0e76 0x1c3a587af0e86 0x1e025873d0002) (w 0x25240dd81891709 0x1cea006c1510146 0x1cfc2a88023000a 0x3439b813b0bce))))) (q (q (q (q (w 0x1ce41418617017e 0x294c2ea8aa913f6 0x1bac41d88230f82 0x10fc21b84410dda) (w 0x1d1c29688f50b76 0x16000874b000e 0x1c00280010d9d 0xe0448b40058e7a)) (q (w 0x12a003c7b3026e 0x72c4e24005800a 0x3e06f84bb06c2 0xd9401a81e70da5) (w 0x291c39f8b6100fe 0x4641184c1153a 0x27c0a989710fa5 0x217c29285690022))) (q (q (w 0x1bac3a380050a3e 0x46000874b0b76 0x244004800b0e89 0x79c0bd829b016e) (w 0x1fc1b28b79006a 0x1854523873f16c2 0x2aa441187470876 0x406f874b166a)) (q (w 0x3c24e88008013 0x175459a8009013e 0x141ec8011112a 0x20ec35b86eb0e96) (w 0x2600085bb0dda 0x183c0ad840f0a09 0x1a04001812f025a 0xd8406f86150c86)))) (q (q (q (w 0x217c04a8acd115a 0x61c0b98745137e 0x20ec3648aa90012 0x16ec37686eb0d6e) (w 0xe00087470e96 0x162c0c9831d05a5 0x1adc0e5820b097e 0x1bcc32686dd0dda)) (q (w 0x2a7431040098b76 0x10ec004861513f6 0x37c375882300c6 0x16ec376883b0baa) (w 0x248a004c8f50a5a 0x1a005caa9173a 0x27ec003ca9d0c2e 0x20ec3a5843b1552))) (q (q (w 0x208c37986dd0dda 0x1d12008c0010dd6 0x27c59a8021001a 0x175414180df0022) (w 0x1bac41d86c91046 0x23d42dd84330dda 0x1d2c00280030a5a 0xb3430a40038002)) (q (w 0x79c36986210942 0xfc4017813d0e76 0x2a741e3807f108e 0x14212802b1552) (w 0x1adc001874b0982 0x1bac41186ed1076 0x3600087470b76 0x2c6c07080d70049)))))) (q (q (q (q (q (w 0x1b342b381e714a2 0x149429984ab0c2a 0x208c260851f10be 0x1544002809f0f82) (w 0x26fc4ae80188023 0x3040078015893a 0x17542198b3501ba 0x11a42a88011112a)) (q (w 0x17a42f3884707e2 0x1d1c006809f1552 0x1cdc3a5800507b2 0x1bb441d86b70006) (w 0x42dd86eb1046 0x175406f800a801b 0x3429688f50012 0x1bb4379883b0dba))) (q (q (w 0x141ec87230b76 0x59a004c0010e96 0x8e411b81eb0262 0x11a4324840500d2) (w 0x17a42f382d5078e 0x208c3e08aa9084a 0x16ec37686eb1076 0x439b874b0982)) (q (w 0x240c38003000a 0xd8432184ba8017 0x1ce406e80c1002a 0x225408f8a530866) (w 0x211c23485510022 0x1f0455485e90bce 0xfc435b883b1046 0x1d2c2dd86ed0dd6)))) (q (q (q (w 0x1404f87470e6e 0x61c001800b0002 0xf5c11a400b8012 0x16ac53186250c8e) (w 0x1f0429681cb0cda 0x16ec375882313f6 0x1b74031843b000e 0x1bac41189fb0de6)) (q (w 0x1bb441d85d501be 0x1e47a852d0b76 0x32400c87cb0051 0x9405280ab0182) (w 0x12ac2a8806501ba 0x13459a85e708d2 0x1754003809f0bd2 0x1bb4375883b1046))) (q (q (w 0x14b447a85bb0866 0x240c3800b0b02 0x143a580030e6e 0x2cc07940038002) (w 0x43a54007817a 0x2e00180e68013 0x179c4b283f10665 0x2c27e825f166a)) (q (w 0x1a8437b860d0dba 0x2b8439186ed0d6e 0x1f7c37588230696 0x1ebc3a185bb0de6) (w 0xb2a006c0090006 0x1adc35088c707e2 0x208c1a587230dda 0x16ec37987df0dd6))))) (q (q (q (q (w 0xc4078807c801f 0x48c380820101ca 0x33414d81b904f2 0xd941b78b55006a) (w 0xcca008c0010452 0x17a41f8801308de 0x13f4008802b11de 0x1adc35087c10dba)) (q (w 0xd2c57087230dda 0x1bcc3ef86eb1046 0xa341ba40118b76 0x1bac41180370c2a) (w 0x2d8400880070b76 0x3439c800f0e7e 0x63441186a115c2 0x16ec37686eb0d6e))) (q (q (w 0x1b3c3d787430e46 0x2c0048003000a 0x72c25d40058002 0x1d0a003c5350baa) (w 0x36441f400b8006 0x6a006c127051a 0x3454883f107a2 0x20ec00386f70c1a)) (q (w 0x1bb40c6849f0d6e 0x208c37987df15c2 0x16040c385bb0dd6 0x1b3c00480050016) (w 0x2580010006 0x0 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h28 h31 h32 h44 h48 h50 h52 h58 h59 h61 h63 h64 h90 h108 h112 h114 h122 h123 h125
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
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
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have good : Claims4 f s2232427 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1158,Z2214,Z3321⟩,⟨Z510,(R Z1480 u125 125),Z2419,Z3661⟩,⟨(R u7 Z704 7),Z1777,(R Z2721 u61 61),Z3875⟩,⟨(R Z948 u67 67),(R u7 Z1968 7),Z2859,Z4118⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u57 Z1231 57),Z2313,Z3382⟩,⟨Z558,(R (R Z1583 u96 96) u127 127),(R u57 (R u50 Z2493 50) 57),Z3735⟩,⟨Z766,(R (R Z1823 u44 44) u52 52),(R u50 Z2754 50),Z4029⟩,⟨Z1002,Z2023,Z2906,Z4162⟩⟩,⟨⟨(R u1 Z383 1),Z1354,Z2348,Z3489⟩,⟨Z616,(R u65 Z1685 65),Z2594,Z3786⟩,⟨(R u65 Z837 65),Z1880,Z2788,(R (R Z4054 u26 26) u90 90)⟩,⟨(R u6 Z1063 6),(R u57 Z2078 57),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R u6 Z1063 6)⟩⟩,⟨⟨Z460,(R (R Z1450 u31 31) u61 61),(R u112 Z2371 112),Z3591⟩,⟨(R u70 Z661 70),(R (R Z1744 u66 66) u114 114),Z2679,Z3833⟩,⟨Z907,(R u6 Z1923 6),(R u63 Z2821 63),Z4079⟩,⟨(R u70 Z1102 70),(R Z2142 u58 58),(R (R Z3207 u122 122) u125 125),(R u70 Z1102 70)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1174 32),(R (R Z2221 u108 108) u123 123),Z3335⟩,⟨(R Z522 u67 67),(R u32 Z1485 32),(R u112 Z2469 112),Z3696⟩,⟨(R u71 Z721 71),Z1784,Z2729,Z3880⟩,⟨Z952,(R u71 Z1988 71),(R (R Z2881 u52 52) u64 64),Z4126⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u121 Z1255 121),(R Z2323 u125 125),Z3388⟩,⟨Z565,(R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64),(R u57 Z2503 57),Z3749⟩,⟨Z792,Z1828,(R u50 Z2760 50),Z4038⟩,⟨Z1031,(R u112 Z2042 112),(R u57 Z2926 57),Z1031⟩⟩,⟨⟨(R u65 Z405 65),(R Z1372 u123 123),(R u112 Z2357 112),Z3505⟩,⟨Z625,(R u50 Z1701 50),(R (R Z2619 u52 52) u59 59),Z3803⟩,⟨(R u50 Z858 50),Z1886,(R Z2801 u114 114),(R (R Z4060 u26 26) u90 90)⟩,⟨(R u6 Z1073 6),(R u121 Z2096 121),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u6 Z1073 6)⟩⟩,⟨⟨Z474,Z1457,Z2382,Z3615⟩,⟨(R u70 Z670 70),Z1749,Z2683,Z3854⟩,⟨Z925,(R u70 Z1938 70),Z2833,Z4086⟩,⟨(R u7 Z1120 7),(R Z2168 u122 122),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R u7 Z1120 7)⟩⟩⟩,⟨⟨⟨Z161,(R Z1186 u8 8),(R Z2297 u61 61),Z3351⟩,⟨Z532,Z1517,(R u112 (R Z2482 u108 108) 112),Z3712⟩,⟨(R u71 Z729 71),(R Z1795 u67 67),Z2742,Z3884⟩,⟨(R (R Z976 u28 28) u52 52),(R u71 Z1997 71),Z2888,Z4130⟩⟩,⟨⟨(R u71 Z312 71),(R u121 Z1261 121),(R Z2328 u125 125),Z3425⟩,⟨(R Z579 u108 108),(R u1 Z1644 1),(R u121 Z2531 121),Z3757⟩,⟨(R u1 Z806 1),(R Z1847 u108 108),(R u50 Z2766 50),Z4044⟩,⟨Z1037,(R u112 Z2054 112),(R u121 Z2942 121),Z1037⟩⟩,⟨⟨(R u65 Z412 65),Z1410,Z2361,Z3524⟩,⟨(R u6 Z635 6),(R u50 Z1710 50),Z2630,Z3823⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),Z1895,Z2806,Z4066⟩,⟨(R u70 Z1086 70),(R u121 Z2104 121),Z3178,(R u70 Z1086 70)⟩⟩,⟨⟨Z484,Z1465,(R u63 Z2399 63),Z3623⟩,⟨(R u70 Z677 70),Z1760,Z2693,Z3861⟩,⟨Z931,(R u70 Z1946 70),Z2839,Z4103⟩,⟨(R u71 Z1144 71),Z2188,(R u112 Z3302 112),(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z1213 u72 72) u96 96),Z2306,Z3375⟩,⟨(R (R Z552 u28 28) u44 44),(R (R Z1533 u90 90) u96 96),(R u112 (R Z2486 u108 108) 112),Z3718⟩,⟨Z739,Z1799,(R Z2750 u125 125),(R (R Z4016 u26 26) u90 90)⟩,⟨Z992,(R u71 Z2003 71),Z2897,Z4156⟩⟩,⟨⟨(R u1 Z373 1),(R (R (R Z1347 u28 28) u31 31) u59 59),Z2336,Z3446⟩,⟨Z609,(R u65 Z1676 65),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3778⟩,⟨(R u65 Z828 65),Z1852,Z2781,(R (R Z4049 u26 26) u90 90)⟩,⟨Z1045,(R u57 Z2070 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z1045⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),(R (R Z1423 u90 90) u96 96),(R u112 Z2366 112),Z3574⟩,⟨(R u6 Z648 6),Z1724,(R Z2644 u123 123),Z3827⟩,⟨Z900,(R u6 Z1915 6),(R u63 Z2814 63),Z4073⟩,⟨(R u70 Z1095 70),Z2117,Z3198,(R u70 Z1095 70)⟩⟩,⟨⟨Z503,(R Z1476 u125 125),(R u112 Z2410 112),Z3652⟩,⟨(R u7 Z688 7),(R Z1772 u3 3),(R Z2697 u114 114),Z3866⟩,⟨Z939,(R u70 Z1951 70),(R Z2854 u127 127),Z4110⟩,⟨(R u71 Z1152 71),(R Z2196 u59 59),Z3317,(R u71 Z1152 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1163,(R (R Z2217 u108 108) u123 123),Z3328⟩,⟨Z516,Z1481,Z2421,Z3663⟩,⟨(R u71 Z714 71),Z1778,(R Z2722 u61 61),Z3876⟩,⟨(R Z949 u67 67),(R u7 Z1976 7),Z2863,Z4119⟩⟩,⟨⟨(R u70 Z277 70),(R u57 Z1232 57),Z2315,Z3384⟩,⟨Z559,(R (R Z1584 u96 96) u127 127),(R u57 (R u50 Z2496 50) 57),Z3739⟩,⟨(R u112 Z772 112),(R (R Z1824 u44 44) u52 52),Z2755,(R (R Z4032 u26 26) u90 90)⟩,⟨Z1003,(R (R Z2033 u8 8) u48 48),Z2909,Z4163⟩⟩,⟨⟨(R u65 Z396 65),Z1356,(R Z2351 u48 48),Z3495⟩,⟨Z618,Z1687,(R (R Z2615 u52 52) u59 59),Z3787⟩,⟨Z840,Z1881,Z2793,(R (R Z4057 u26 26) u90 90)⟩,⟨(R u6 Z1065 6),(R u57 Z2081 57),Z3096,(R u6 Z1065 6)⟩⟩,⟨⟨(R (R Z468 u66 66) u90 90),(R (R Z1451 u31 31) u61 61),Z2372,Z3596⟩,⟨(R u70 Z664 70),(R (R Z1745 u66 66) u114 114),Z2680,Z3835⟩,⟨Z916,(R u6 Z1924 6),(R u63 Z2823 63),Z4080⟩,⟨(R u70 Z1103 70),(R (R Z2164 u108 108) u122 122),(R (R Z3209 u122 122) u125 125),(R u70 Z1103 70)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1176,(R Z2222 u123 123),Z3337⟩,⟨(R Z524 u67 67),(R u32 Z1496 32),(R u112 Z2471 112),Z3707⟩,⟨(R u71 Z723 71),Z1786,Z2730,Z3881⟩,⟨Z954,(R u71 Z1991 71),(R (R Z2885 u52 52) u64 64),Z4127⟩⟩,⟨⟨(R u7 Z295 7),(R u121 Z1257 121),(R Z2325 u125 125),Z3390⟩,⟨(R Z575 u108 108),(R (R u32 (R Z1611 u31 31) 32) u64 64),(R u121 Z2525 121),Z3752⟩,⟨(R u1 Z795 1),Z1837,Z2761,Z4039⟩,⟨Z1032,(R u112 Z2045 112),(R u57 Z2927 57),Z1032⟩⟩,⟨⟨(R u65 Z408 65),(R Z1373 u123 123),(R u112 Z2358 112),Z3509⟩,⟨(R Z627 u69 69),Z1704,Z2623,Z3817⟩,⟨(R (R Z866 u2 2) u26 26),Z1889,(R Z2802 u114 114),(R (R Z4061 u26 26) u90 90)⟩,⟨(R u6 Z1074 6),(R u121 Z2098 121),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u6 Z1074 6)⟩⟩,⟨⟨Z478,Z1459,(R u63 Z2394 63),Z3616⟩,⟨(R u70 Z673 70),Z1751,Z2690,Z3858⟩,⟨Z926,(R u70 Z1940 70),Z2835,Z4087⟩,⟨(R u7 Z1129 7),(R (R Z2169 u108 108) u122 122),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),(R u7 Z1129 7)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1193,(R Z2299 u61 61),Z3353⟩,⟨Z538,(R (R Z1528 u90 90) u96 96),(R u112 (R Z2483 u108 108) 112),Z3713⟩,⟨(R u71 Z730 71),(R Z1796 u67 67),Z2745,Z3885⟩,⟨(R (R Z977 u28 28) u52 52),(R u71 Z1999 71),Z2890,Z4153⟩⟩,⟨⟨(R u71 Z313 71),Z1322,Z2329,Z3437⟩,⟨Z580,Z1661,(R u121 Z2532 121),Z3763⟩,⟨(R u1 Z809 1),(R Z1849 u108 108),(R u50 Z2770 50),Z4045⟩,⟨Z1039,(R Z2060 u72 72),(R u121 Z2943 121),Z1039⟩⟩,⟨⟨Z417,Z1411,Z2362,Z3546⟩,⟨(R u6 Z638 6),(R Z1715 u2 2),(R Z2641 u123 123),Z3824⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R Z1900 u69 69),Z2807,Z4067⟩,⟨(R u70 Z1089 70),(R u121 Z2106 121),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 Z1089 70)⟩⟩,⟨⟨Z490,Z1466,(R u63 Z2401 63),Z3633⟩,⟨(R u70 Z679 70),Z1763,(R Z2694 u114 114),Z3862⟩,⟨Z933,(R u70 Z1947 70),Z2844,Z4107⟩,⟨(R u71 Z1146 71),(R (R Z2191 u44 44) u59 59),(R u112 Z3304 112),(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z1214 u72 72) u96 96),Z2307,Z3376⟩,⟨(R (R Z553 u28 28) u44 44),Z1571,(R u112 (R Z2487 u108 108) 112),Z3719⟩,⟨(R u32 Z745 32),Z1806,(R Z2751 u125 125),Z4020⟩,⟨Z998,(R u71 Z2004 71),Z2902,Z4158⟩⟩,⟨⟨(R u1 Z376 1),Z1350,Z2337,Z3470⟩,⟨Z610,(R u65 Z1679 65),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3780⟩,⟨(R u65 Z830 65),Z1857,Z2782,(R (R Z4051 u26 26) u90 90)⟩,⟨Z1048,(R u57 Z2072 57),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z1048⟩⟩,⟨⟨Z448,(R (R Z1424 u90 90) u96 96),(R u112 Z2367 112),Z3575⟩,⟨(R u6 Z650 6),Z1730,(R Z2645 u123 123),Z3828⟩,⟨Z902,(R u6 Z1918 6),(R u63 Z2815 63),Z4074⟩,⟨(R u70 Z1097 70),(R (R Z2138 u44 44) u58 58),Z3199,(R u70 Z1097 70)⟩⟩,⟨⟨Z504,(R Z1477 u125 125),(R u112 Z2412 112),Z3653⟩,⟨(R u7 Z691 7),Z1773,(R Z2699 u114 114),Z3868⟩,⟨Z942,Z1952,(R Z2856 u127 127),Z4111⟩,⟨(R u71 Z1153 71),Z2207,Z3318,(R u71 Z1153 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u32 Z1168 32),(R (R Z2219 u108 108) u123 123),Z3331⟩,⟨Z519,(R u32 Z1483 32),(R u112 Z2463 112),Z3689⟩,⟨(R u71 Z717 71),Z1780,(R Z2725 u61 61),Z3877⟩,⟨(R Z950 u67 67),(R u7 Z1977 7),Z2869,Z4120⟩⟩,⟨⟨(R u70 Z278 70),(R u57 Z1234 57),Z2317,Z3385⟩,⟨Z561,(R (R Z1585 u96 96) u127 127),(R u57 (R u50 Z2497 50) 57),Z3743⟩,⟨(R u112 Z778 112),(R (R Z1825 u44 44) u52 52),(R u50 Z2758 50),Z4036⟩,⟨Z1004,(R (R Z2035 u8 8) u48 48),Z2910,Z4165⟩⟩,⟨⟨(R u65 Z399 65),(R Z1370 u123 123),(R Z2353 u48 48),Z3500⟩,⟨Z619,Z1693,(R (R Z2616 u52 52) u59 59),Z3789⟩,⟨Z845,Z1883,Z2794,(R (R Z4058 u26 26) u90 90)⟩,⟨(R u6 Z1069 6),(R u57 Z2083 57),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u6 Z1069 6)⟩⟩,⟨⟨(R (R Z472 u66 66) u90 90),(R (R Z1452 u31 31) u61 61),Z2374,Z3613⟩,⟨(R u70 Z667 70),Z1746,Z2681,Z3837⟩,⟨(R Z919 u3 3),(R u6 Z1925 6),(R u63 Z2824 63),Z4084⟩,⟨Z1105,(R (R Z2166 u108 108) u122 122),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z1105⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u32 Z1178 32),Z2276,Z3339⟩,⟨(R Z526 u67 67),(R u32 Z1497 32),(R u112 Z2477 112),Z3708⟩,⟨(R u71 Z726 71),Z1789,Z2736,Z3882⟩,⟨Z957,(R u71 Z1993 71),Z2886,Z4128⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u121 Z1258 121),(R Z2326 u125 125),Z3415⟩,⟨(R Z577 u108 108),(R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64),(R u121 Z2528 121),Z3754⟩,⟨(R u1 Z798 1),Z1841,(R u50 Z2764 50),Z4042⟩,⟨Z1034,(R u112 Z2048 112),(R u57 Z2928 57),Z1034⟩⟩,⟨⟨(R u65 Z409 65),(R Z1374 u123 123),(R u112 Z2359 112),Z3512⟩,⟨(R Z628 u69 69),(R u50 Z1705 50),Z2626,Z3818⟩,⟨Z872,Z1890,(R Z2804 u114 114),Z4063⟩,⟨(R u6 Z1076 6),(R u121 Z2100 121),(R (R Z3103 u108 108) u123 123),(R u6 Z1076 6)⟩⟩,⟨⟨Z480,Z1460,(R u63 Z2396 63),Z3619⟩,⟨(R u70 Z674 70),Z1752,Z2691,Z3859⟩,⟨Z928,(R u70 Z1941 70),Z2836,Z4088⟩,⟨(R u71 Z1139 71),Z2170,(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R u71 Z1139 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1202,(R Z2301 u61 61),Z3372⟩,⟨(R (R Z550 u28 28) u44 44),(R (R Z1529 u90 90) u96 96),(R u112 (R Z2484 u108 108) 112),Z3715⟩,⟨(R u71 Z732 71),(R Z1797 u67 67),(R Z2747 u125 125),Z3886⟩,⟨Z981,(R u71 Z2000 71),Z2891,Z4154⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R (R Z1344 u28 28) u31 31) u59 59),Z2334,Z3439⟩,⟨Z590,(R u65 Z1670 65),(R Z2537 u114 114),Z3775⟩,⟨(R u65 Z821 65),(R Z1850 u108 108),(R u50 Z2771 50),Z4046⟩,⟨Z1041,Z2064,(R u121 Z2944 121),Z1041⟩⟩,⟨⟨Z425,Z1421,Z2363,Z3550⟩,⟨(R u6 Z644 6),Z1720,(R Z2642 u123 123),Z3825⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R Z1901 u69 69),(R u63 Z2808 63),Z4071⟩,⟨(R u70 Z1091 70),(R u121 Z2107 121),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 Z1091 70)⟩⟩,⟨⟨Z493,Z1468,(R Z2404 u48 48),Z3642⟩,⟨Z682,(R Z1768 u3 3),(R Z2695 u114 114),Z3863⟩,⟨Z935,(R u70 Z1949 70),Z2845,Z4108⟩,⟨(R u71 Z1148 71),(R (R Z2193 u44 44) u59 59),(R u112 Z3307 112),(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1216,Z2309,Z3378⟩,⟨Z554,Z1572,Z2488,Z3721⟩,⟨(R u32 Z751 32),Z1812,(R Z2752 u125 125),Z4026⟩,⟨Z1000,Z2005,Z2903,Z4159⟩⟩,⟨⟨(R u1 Z379 1),Z1351,Z2339,Z3472⟩,⟨Z612,(R u65 Z1682 65),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3782⟩,⟨(R u65 Z832 65),(R Z1874 u5 5),Z2783,(R (R Z4052 u26 26) u90 90)⟩,⟨(R Z1051 u69 69),(R u57 Z2074 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z1051 u69 69)⟩⟩,⟨⟨Z451,(R (R Z1427 u90 90) u96 96),(R u112 Z2368 112),Z3577⟩,⟨(R u6 Z651 6),(R (R Z1742 u66 66) u114 114),(R Z2646 u123 123),Z3829⟩,⟨Z903,(R u6 Z1920 6),(R u63 Z2817 63),Z4075⟩,⟨(R u70 Z1099 70),(R (R Z2140 u44 44) u58 58),(R (R Z3205 u122 122) u125 125),(R u70 Z1099 70)⟩⟩,⟨⟨Z506,(R Z1478 u125 125),(R u112 Z2413 112),Z3656⟩,⟨(R u7 Z695 7),Z1774,Z2700,Z3873⟩,⟨(R Z945 u67 67),(R u7 Z1965 7),(R Z2857 u127 127),Z4113⟩,⟨(R u71 Z1155 71),Z2209,Z3319,(R u71 Z1155 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u32 Z1172 32),(R (R Z2220 u108 108) u123 123),Z3333⟩,⟨(R Z521 u67 67),(R u32 Z1484 32),(R u112 Z2464 112),Z3690⟩,⟨(R u71 Z720 71),Z1783,Z2727,Z3879⟩,⟨Z951,(R u7 Z1978 7),(R (R Z2880 u52 52) u64 64),Z4121⟩⟩,⟨⟨(R u70 Z279 70),(R u57 Z1235 57),Z2320,Z3386⟩,⟨Z564,(R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64),(R u57 Z2499 57),Z3746⟩,⟨(R (R Z786 u72 72) u96 96),Z1826,(R u50 Z2759 50),Z4037⟩,⟨(R Z1027 u5 5),(R u112 Z2039 112),Z2911,(R Z1027 u5 5)⟩⟩,⟨⟨(R u65 Z402 65),(R Z1371 u123 123),(R u112 Z2356 112),Z3501⟩,⟨Z622,Z1695,(R (R Z2618 u52 52) u59 59),Z3791⟩,⟨(R u50 Z849 50),Z1884,(R Z2800 u114 114),(R (R Z4059 u26 26) u90 90)⟩,⟨(R u6 Z1071 6),(R u121 Z2093 121),(R (R Z3100 u122 122) u123 123),(R u6 Z1071 6)⟩⟩,⟨⟨(R (R Z473 u66 66) u90 90),(R (R Z1454 u31 31) u61 61),Z2380,Z3614⟩,⟨(R u70 Z668 70),Z1748,Z2682,Z3840⟩,⟨(R Z921 u3 3),(R u70 Z1935 70),Z2829,Z4085⟩,⟨Z1110,(R (R Z2167 u108 108) u122 122),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),Z1110⟩⟩⟩,⟨⟨⟨Z141,(R u32 Z1181 32),Z2281,Z3341⟩,⟨Z527,Z1516,(R u112 Z2481 112),Z3710⟩,⟨(R u71 Z727 71),(R Z1794 u67 67),Z2739,Z3883⟩,⟨(R (R Z975 u28 28) u52 52),(R u71 Z1994 71),Z2887,Z4129⟩⟩,⟨⟨(R u71 Z311 71),(R u121 Z1260 121),(R Z2327 u125 125),Z3417⟩,⟨(R Z578 u108 108),Z1640,(R u121 Z2529 121),Z3756⟩,⟨(R u1 Z800 1),(R Z1846 u108 108),(R u50 Z2765 50),Z4043⟩,⟨Z1035,(R u112 Z2051 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z1035⟩⟩,⟨⟨(R u65 Z411 65),Z1409,Z2360,Z3519⟩,⟨Z633,(R u50 Z1707 50),Z2627,Z3820⟩,⟨(R (R Z892 u66 66) u90 90),Z1892,(R Z2805 u114 114),Z4065⟩,⟨(R u6 Z1077 6),(R u121 Z2102 121),Z3158,(R u6 Z1077 6)⟩⟩,⟨⟨Z481,Z1462,(R u63 Z2398 63),Z3620⟩,⟨(R u70 Z676 70),Z1754,Z2692,Z3860⟩,⟨Z929,(R u70 Z1944 70),Z2838,Z4102⟩,⟨(R u71 Z1142 71),Z2183,Z3301,(R u71 Z1142 71)⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1210 u72 72) u96 96),Z2304,Z3373⟩,⟨(R (R Z551 u28 28) u44 44),(R (R Z1530 u90 90) u96 96),(R u112 Z2485 112),Z3716⟩,⟨Z735,(R Z1798 u67 67),(R Z2748 u125 125),Z4015⟩,⟨Z990,(R u71 Z2002 71),Z2896,Z4155⟩⟩,⟨⟨(R u1 Z370 1),(R (R (R Z1345 u28 28) u31 31) u59 59),Z2335,Z3443⟩,⟨(R Z601 u5 5),(R u65 Z1673 65),(R u50 Z2547 50),Z3776⟩,⟨(R u65 Z824 65),(R Z1851 u108 108),Z2777,(R (R Z4048 u26 26) u90 90)⟩,⟨Z1043,(R u57 Z2067 57),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z1043⟩⟩,⟨⟨Z434,(R (R Z1422 u90 90) u96 96),Z2365,Z3572⟩,⟨(R u6 Z647 6),Z1721,Z2643,Z3826⟩,⟨Z898,(R Z1902 u69 69),(R u63 Z2811 63),Z4072⟩,⟨(R u70 Z1093 70),(R u121 Z2109 121),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 Z1093 70)⟩⟩,⟨⟨(R Z496 u3 3),Z1471,(R u112 Z2409 112),Z3644⟩,⟨Z686,(R Z1769 u3 3),(R Z2696 u114 114),Z3864⟩,⟨Z937,(R u70 Z1950 70),(R Z2853 u127 127),Z4109⟩,⟨(R u71 Z1150 71),(R (R Z2194 u44 44) u59 59),(R (R Z3312 u96 96) u127 127),(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z1229 57),Z2311,Z3380⟩,⟨Z556,(R (R Z1582 u96 96) u127 127),(R u57 (R u50 Z2490 50) 57),Z3722⟩,⟨(R (R Z761 u8 8) u48 48),(R (R Z1820 u44 44) u52 52),Z2753,Z4028⟩,⟨Z1001,Z2011,Z2904,Z4160⟩⟩,⟨⟨(R u1 Z382 1),Z1353,Z2346,Z3488⟩,⟨Z613,(R u65 Z1684 65),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3784⟩,⟨(R u65 Z834 65),(R Z1876 u5 5),Z2787,(R (R Z4053 u26 26) u90 90)⟩,⟨(R Z1053 u69 69),(R u57 Z2076 57),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z1053 u69 69)⟩⟩,⟨⟨Z454,Z1428,(R u112 Z2369 112),Z3578⟩,⟨(R u6 Z653 6),(R (R Z1743 u66 66) u114 114),Z2678,Z3830⟩,⟨Z905,(R u6 Z1921 6),(R u63 Z2820 63),Z4078⟩,⟨(R u70 Z1100 70),(R (R Z2141 u44 44) u58 58),(R (R Z3206 u122 122) u125 125),(R u70 Z1100 70)⟩⟩,⟨⟨Z507,(R Z1479 u125 125),(R u112 Z2415 112),Z3658⟩,⟨(R u7 Z701 7),Z1775,Z2713,Z3874⟩,⟨(R Z947 u67 67),(R u7 Z1967 7),(R Z2858 u127 127),Z4117⟩,⟨(R u71 Z1156 71),Z2211,Z3320,(R u71 Z1156 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
