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
private def s2232427 : Store4 := (node (node (node (node (node (node (lf 141841429217284) (lf 12483493912) (lf 141841429217284) (lf 141841429217284)) (lf 129205167055019) (lf 14698602707) (lf 140754468831452)) (node (node (lf 1433735) (lf 138553095848026) (lf 1433735) (lf 1433735)) (lf 104465954168982) (lf 16980353243) (lf 3424553)) (node (lf 101715631349909) (lf 46734412161093) (lf 1044962122311188646) (lf 3408231)) (node (lf 725166411895472272) (lf 129206375243971) (lf 61030076833839) (lf 14630469637))) (node (node (node (lf 1122437) (lf 128654135607336) (lf 1122437) (lf 1122437)) (lf 15906218155) (lf 117112082825364) (lf 3187075)) (node (lf 10403111059) (lf 855787295844155546) (lf 6376087639) (lf 3350935)) (node (lf 102815008776339) (lf 56630151028807) (lf 1117020816129196200) (lf 3457393)) (node (lf 94569074278532) (lf 7315497029) (lf 1080995317645164718) (lf 11274616839))) (node (node (node (lf 79791760533807327459983364) (lf 14362820694) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819243183) (lf 122060220711062) (lf 3178765)) (node (lf 954848893111279748) (lf 138551150084252) (lf 17248805073) (lf 3162443)) (node (lf 12684861595) (lf 7896134315035445444742) (lf 1941613) (lf 3473789)) (node (lf 6715398561535624495238) (lf 5302214727) (lf 141303419314385) (lf 15704342535))) (node (node (node (lf 1679505) (lf 119860995244116) (lf 1679505) (lf 1679505)) (lf 132503030849709) (lf 999920078253867162) (lf 3227927)) (node (lf 7895918115861830975622) (lf 5033746499) (lf 23891640356) (lf 3424599)) (node (lf 10805829783) (lf 128106595131529) (lf 139104127639725) (lf 1089553)) (node (lf 6789194545579406164104) (lf 1712209) (lf 3080313) (lf 14228267092)))) (node (node (node (node (lf 1204359) (lf 126454038577176) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 14698569875) (lf 139104060407996)) (node (node (lf 1695919) (lf 138553901154406) (lf 1695919) (lf 1695919)) (lf 101717107875993) (lf 121510733455517) (lf 3195179)) (node (lf 828746454143238280) (lf 97926090784102505085681668) (lf 132506789404873) (lf 3359083)) (node (lf 11476983971) (lf 129207314800843) (lf 7449927727) (lf 15704342533))) (node (node (node (lf 1105927) (lf 1523894) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 188022797295686) (lf 3293443)) (node (lf 1220629) (lf 499757) (lf 6376054863) (lf 3522881)) (node (lf 837756402579759250) (lf 98530627489893313900199942) (lf 1630363545496281130) (lf 3408249)) (node (lf 1324083581899038726) (lf 15906480331) (lf 1657386792662171728) (lf 1523719))) (node (node (node (lf 7379382255801213173892) (lf 16107651184) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452267) (lf 1558297154291458122) (lf 3293453)) (node (lf 1252047977422446598) (lf 105015844192414) (lf 140752388325536) (lf 3178833)) (node (lf 14832378013) (lf 8486466157489704943750) (lf 7315742797) (lf 3383707)) (node (lf 1384489) (lf 7449862223) (lf 9445818464107210014896) (lf 16643981319))) (node (node (node (lf 1679517) (lf 136353669906516) (lf 1679517) (lf 1679517)) (lf 1080961229026328720) (lf 1810525) (lf 3473689)) (node (lf 18143619768329) (lf 15235326147) (lf 1892455) (lf 3277149)) (node (lf 12819095707) (lf 1044945627757707400) (lf 1135039063399415980) (lf 11274616837)) (node (lf 8560118009301034123400) (lf 114912858317001) (lf 140754200363192) (lf 15435874321)))) (node (node (node (node (lf 1597587) (lf 138548666662936) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 186923151433748) (lf 25636487262)) (node (node (lf 401425) (lf 136355548954736) (lf 401425) (lf 401425)) (lf 101717040758936) (lf 16980353237) (lf 3211569)) (node (lf 50029859676187) (lf 918844288368394372) (lf 128108608430249) (lf 3244397)) (node (lf 1351717) (lf 5436448843) (lf 132507192090799) (lf 16643981317))) (node (node (node (lf 581639) (lf 14631223386) (lf 581639) (lf 581639)) (lf 1433647) (lf 1540282755446259734) (lf 3482023)) (node (lf 5704491029) (lf 8389107741) (lf 14967070927) (lf 3211591)) (node (lf 2214830101) (lf 127007083520195) (lf 130307900137643) (lf 3506553)) (node (lf 127004935774371) (lf 14832738501) (lf 132507192107241) (lf 14227767303))) (node (node (node (lf 630801) (lf 117661166649416) (lf 630801) (lf 630801)) (lf 8781505959783715651750) (lf 122610379350219) (lf 3244303)) (node (lf 100615985504407) (lf 175925887369248) (lf 15772475619) (lf 3375445)) (node (lf 8117414157133615939732) (lf 1477220814650114056) (lf 7584194605) (lf 3506559)) (node (lf 1333091880732491784) (lf 16040730831) (lf 9445818463007429755056) (lf 10201735192))) (node (node (node (lf 385041) (lf 128657222615126) (lf 385041) (lf 385041)) (lf 303125) (lf 68725718605901) (lf 3211553)) (node (lf 1261025489527685128) (lf 14161633475) (lf 128108608643271) (lf 3514795)) (node (lf 14966841503) (lf 58829979623499) (lf 1957999) (lf 1523717)) (node (lf 96218878664867) (lf 14027432137) (lf 2072701) (lf 16107044881)))) (node (node (node (node (lf 73733) (lf 116559507521576) (lf 73733) (lf 73733)) (lf 7315365933) (lf 121510330785941) (lf 17249050865)) (node (lf 1450129) (lf 103916399583387) (lf 139103053717709) (lf 3424565)) (node (lf 120407194837147) (lf 1630279) (lf 136904835670185) (lf 3342703)) (node (lf 368677) (lf 5436448837) (lf 131407411994799) (lf 1105937))) (node (node (node (lf 1630343) (lf 16644489336) (lf 1630343) (lf 1630343)) (lf 3154468903) (lf 122609976533143) (lf 3178761)) (node (lf 117108525670547) (lf 139100906021021) (lf 122610245099727) (lf 3424585)) (node (lf 6241361941) (lf 118211393151171) (lf 1071986469458690218) (lf 3375485)) (node (lf 100617059360931) (lf 1695823) (lf 141303419347177) (lf 14630469639))) (node (node (node (lf 630829) (lf 131954818023496) (lf 630829) (lf 630829)) (lf 3288703017) (lf 122610245066907) (lf 3195157)) (node (lf 118208171532435) (lf 21475229728) (lf 15772442787) (lf 3490133)) (node (lf 6375596059) (lf 128106595147973) (lf 139104396091627) (lf 1089543)) (node (lf 101716168319113) (lf 14966972615) (lf 3080313) (lf 1491089))) (node (node (node (lf 1302673) (lf 126458467762266) (lf 1302673) (lf 1302673)) (lf 105015777091735) (lf 12839352759550854397980) (lf 3227943)) (node (lf 88520954929289) (lf 4899512387) (lf 131407143526599) (lf 3457381)) (node (lf 2214830105) (lf 12175328519692063703115) (lf 62129856897071) (lf 14227767301)) (node (lf 129204227498147) (lf 14430150867) (lf 208915598639164) (lf 16912449553))))) (node (node (node (node (node (lf 1204357) (lf 109961363914776) (lf 1204357) (lf 1204357)) (lf 129205167022243) (lf 14430134467) (lf 140754468831420)) (node (node (lf 1695879) (lf 128658296356966) (lf 1695879) (lf 1695879)) (lf 101167352037526) (lf 14832853149) (lf 3457321)) (node (lf 101715094446217) (lf 5167980613) (lf 1071984270166769830) (lf 3424615)) (node (lf 11208532131) (lf 129207314784459) (lf 7449960527) (lf 14630821978))) (node (node (node (lf 1220741) (lf 131952670539816) (lf 1220741) (lf 1220741)) (lf 11879686309) (lf 990909030104334484) (lf 3195139)) (node (lf 14161207443) (lf 103366643761306) (lf 52232909938719) (lf 3408193)) (node (lf 120407194820755) (lf 56630687899719) (lf 1117024664621220008) (lf 3482023)) (node (lf 94569275629700) (lf 7315628109) (lf 1076488969238724782) (lf 11275395112))) (node (node (node (lf 79791760605864921497911300) (lf 14631256154) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040468655) (lf 999917328870719638) (lf 3195149)) (node (lf 1237015) (lf 105015911309487) (lf 17248690337) (lf 3195211)) (node (lf 14832345243) (lf 8486430125394151096454) (lf 7584194667) (lf 3506557)) (node (lf 8486285992611741450374) (lf 6375989323) (lf 141303419314353) (lf 15704580202))) (node (node (node (lf 1286277) (lf 126458065109076) (lf 1286277) (lf 1286277)) (lf 132503030849705) (lf 999920078253801626) (lf 3277079)) (node (lf 7896026205551422750854) (lf 1450199766641705027) (lf 23891312676) (lf 3473751)) (node (lf 12819112095) (lf 1044949476249747652) (lf 139104396091597) (lf 1187973)) (node (lf 8560118009301034123428) (lf 62127843418185) (lf 3080313) (lf 14362001425)))) (node (node (node (node (lf 1335431) (lf 128653061865496) (lf 1335431) (lf 1335431)) (lf 3288703019) (lf 1744981) (lf 25636487262)) (node (node (lf 927837191354318982) (lf 131957099724906) (lf 927837191354318982) (lf 927837191354318982)) (lf 136901614297257) (lf 139103053766861) (lf 3244331)) (node (lf 828750302635278472) (lf 117111478853827) (lf 132506789404841) (lf 3391851)) (node (lf 15235080355) (lf 129207314768067) (lf 110620845065368920025317422) (lf 15704563818))) (node (node (node (lf 73735) (lf 13423263816) (lf 73735) (lf 73735)) (lf 15906218149) (lf 188022797295638) (lf 3350935)) (node (lf 1946361877) (lf 499741) (lf 6376054815) (lf 3391811)) (node (lf 981871590655615122) (lf 98531217785703672605851654) (lf 1630362445917274154) (lf 3424633)) (node (lf 1324114368627269638) (lf 14027432133) (lf 1657386792662171696) (lf 1523847))) (node (node (node (lf 7379454313395251101828) (lf 16644522104) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819226791) (lf 1558297154291458074) (lf 3326221)) (node (lf 87421443301523) (lf 105015844126878) (lf 1153043565163184288) (lf 3211601)) (node (lf 12684861589) (lf 1646665) (lf 7315742765) (lf 3408255)) (node (lf 1333091880732508196) (lf 14027448523) (lf 8892402629997261095088) (lf 16644104312))) (node (node (node (lf 1679533) (lf 138552693194836) (lf 1679533) (lf 1679533)) (lf 1080961229026295952) (lf 51133398294605) (lf 3490073)) (node (lf 18143619751945) (lf 13624729795) (lf 196819964190790) (lf 3342685)) (node (lf 14966579355) (lf 1044949476249747592) (lf 1080994218401956012) (lf 11275378728)) (node (lf 8560118009301034107016) (lf 14027448521) (lf 17181909176) (lf 15436226662)))) (node (node (node (node (lf 1597603) (lf 12215189544) (lf 1597603) (lf 1597603)) (lf 7315267629) (lf 186922681532436) (lf 25636487262)) (node (node (lf 663569) (lf 138554572243056) (lf 663569) (lf 663569)) (lf 136351858475160) (lf 14832803997) (lf 3309873)) (node (lf 155033153011739) (lf 954873085387358340) (lf 136905372803273) (lf 3309933)) (node (lf 3020234789) (lf 5167996997) (lf 132507192058063) (lf 16644087928))) (node (node (node (lf 1122439) (lf 15436529766) (lf 1122439) (lf 1122439)) (lf 3288719403) (lf 122609976631495) (lf 3514795)) (node (lf 10182981046451145187332) (lf 8389107757) (lf 14967070879) (lf 3227975)) (node (lf 4093911069) (lf 118211393167559) (lf 131407411765419) (lf 3539321)) (node (lf 100617059377319) (lf 15906480325) (lf 132507192107217) (lf 14228185172))) (node (node (node (lf 237573) (lf 119860189937736) (lf 237573) (lf 237573)) (lf 1450033) (lf 122610379350171) (lf 3260687)) (node (lf 118208171548823) (lf 21475328048) (lf 15504007363) (lf 3391829)) (node (lf 1302559) (lf 1477224663142154248) (lf 8389501005) (lf 3539327)) (node (lf 128104447402149) (lf 13893198023) (lf 1859795) (lf 11274616849))) (node (node (node (lf 647185) (lf 131955757547606) (lf 647185) (lf 647185)) (lf 4093943829) (lf 68725718605853) (lf 3277089)) (node (lf 1261025489527668744) (lf 15235375299) (lf 131407277777095) (lf 3375461)) (node (lf 1318945) (lf 58829979607107) (lf 62129856929895) (lf 1523845)) (node (lf 102816082665643) (lf 16174948557) (lf 68726792364093) (lf 16107315312)))) (node (node (node (node (lf 172037) (lf 117659019165736) (lf 172037) (lf 172037)) (lf 11879686315) (lf 117112149942421) (lf 17249018097)) (node (lf 1712273) (lf 105015911211163) (lf 139103053717661) (lf 3473717)) (node (lf 102814874558611) (lf 47833655337027) (lf 1117024664621465800) (lf 3375473)) (node (lf 95119098552483) (lf 6241787981) (lf 1080995317913796814) (lf 1187975))) (node (node (node (lf 1122313) (lf 16912924796) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 122060220809414) (lf 3211529)) (node (lf 117108525703317) (lf 103916332482716) (lf 1004422578034032798) (lf 3457353)) (node (lf 6241624093) (lf 127007486173379) (lf 1071986469458493610) (lf 3391869)) (node (lf 127005338427555) (lf 5436465223) (lf 132507057856721) (lf 14630838362))) (node (node (node (lf 9887797121271134814212) (lf 136352864600136) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7583703085) (lf 122610245001371) (lf 3227925)) (node (lf 118209782145171) (lf 175925887369248) (lf 1053968771877191842) (lf 3539285)) (node (lf 6375596055) (lf 110514274869385) (lf 132507057873101) (lf 1106053)) (node (lf 128105521160357) (lf 16040714439) (lf 3080313) (lf 1523729))) (node (node (node (lf 1433745) (lf 128657491050586) (lf 1433745) (lf 1433745)) (lf 101717107859607) (lf 12839492372788972978204) (lf 3309863)) (node (lf 101715631349911) (lf 46734412128323) (lf 131407143297191) (lf 3506533)) (node (lf 10625473221738958618640) (lf 120410416455883) (lf 7584211023) (lf 14228168788)) (node (lf 129205167038635) (lf 14698586323) (lf 1711436585126035516) (lf 16912621692))))) (node (node (node (node (node (lf 1335429) (lf 116558433779736) (lf 1335429) (lf 1335429)) (lf 837765199746654370) (lf 14430134419) (lf 140754468700348)) (node (node (lf 1433759) (lf 131956831289446) (lf 1433759) (lf 1433759)) (lf 855785096552431766) (lf 121510733455565) (lf 3506473)) (node (lf 6789122479188201341064) (lf 5704851525) (lf 1071983720075411622) (lf 3457383)) (node (lf 11476967587) (lf 120410416439491) (lf 7449960495) (lf 15435874309))) (node (node (node (lf 1351813) (lf 136350717116456) (lf 1351813) (lf 1351813)) (lf 12685025453) (lf 120960574849172) (lf 3219847)) (node (lf 14161240211) (lf 104466155389082) (lf 6376087631) (lf 3440961)) (node (lf 120409073901723) (lf 56630687883331) (lf 1925227) (lf 3252619)) (node (lf 1368103) (lf 13758980293) (lf 1974385) (lf 1490951))) (node (node (node (lf 110512261243017) (lf 15436562534) (lf 110512261243017) (lf 110512261243017)) (lf 11745452199) (lf 1794139) (lf 3244301)) (node (lf 47830836387863) (lf 105015911309471) (lf 140752388325584) (lf 3244363)) (node (lf 10805813397) (lf 8486466154191170060422) (lf 68727060930667) (lf 3539325)) (node (lf 8486322021408760414342) (lf 6375989319) (lf 132506789224625) (lf 16107044871))) (node (node (node (lf 1417349) (lf 128657088397396) (lf 1417349) (lf 1417349)) (lf 132503030833321) (lf 990912328639266970) (lf 3408153)) (node (lf 1253401) (lf 13356277955) (lf 195720318058532) (lf 3359067)) (node (lf 14966595743) (lf 936859236700815496) (lf 139104396091565) (lf 10200743941)) (node (lf 8560081976655523119240) (lf 12396576851988690042896) (lf 141303956185273) (lf 14362484822)))) (node (node (node (node (lf 1597575) (lf 131951596797976) (lf 1597575) (lf 1597575)) (lf 4094009387) (lf 51132995510293) (lf 3129454)) (node (node (lf 139273) (lf 136355146301546) (lf 139273) (lf 139273)) (lf 136901614297241) (lf 139103053766813) (lf 3309867)) (node (lf 828750302635262088) (lf 117111747289283) (lf 136904835915977) (lf 3457387)) (node (lf 15235113123) (lf 981897982156300482) (lf 132507192090855) (lf 16107044869))) (node (node (node (lf 188423) (lf 14228570196) (lf 188423) (lf 188423)) (lf 15906349229) (lf 188022327394326) (lf 3416479)) (node (lf 46731190542357) (lf 1024061) (lf 12913148743045081579550) (lf 3178821)) (node (lf 1286173) (lf 98531217821735768226848774) (lf 131407546245323) (lf 3449251)) (node (lf 96218610196643) (lf 14832771277) (lf 1657386792661942320) (lf 13422362631))) (node (node (node (lf 237585) (lf 16912957564) (lf 237585) (lf 237585)) (lf 16040452263) (lf 1558296054712582170) (lf 3162383)) (node (lf 100615582834835) (lf 105015575691422) (lf 140752388227232) (lf 3244369)) (node (lf 14832345237) (lf 44535120437257) (lf 8389533805) (lf 3441023)) (node (lf 1333088032240467976) (lf 14027448519) (lf 9445818464107209818288) (lf 16912449543))) (node (node (node (lf 918828892453732484) (lf 119861129461846) (lf 918828892453732484) (lf 918828892453732484)) (lf 499749) (lf 68725718605909) (lf 3195163)) (node (lf 1261025489527685140) (lf 14161600707) (lf 196819964190758) (lf 3318163)) (node (lf 12819095703) (lf 1044949476249731208) (lf 1135037413930401964) (lf 1490949)) (node (lf 1400875) (lf 132505178595529) (lf 16712007864) (lf 15704342545)))) (node (node (node (node (lf 873787397950718084) (lf 12483625000) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094009381) (lf 1531274456545656852) (lf 141304224751857)) (node (node (lf 1187977) (lf 138555109113976) (lf 1187977) (lf 1187977)) (lf 136351858360472) (lf 16980353229) (lf 3375413)) (node (lf 87421711769747) (lf 954875284410613892) (lf 136905372803241) (lf 3342701)) (node (lf 3020234789) (lf 6241755211) (lf 132507192058031) (lf 16912449541))) (node (node (node (lf 1237127) (lf 15704965226) (lf 1237127) (lf 1237127)) (lf 3288719399) (lf 122609976631447) (lf 3547567)) (node (lf 86321931657363) (lf 8389107741) (lf 14967038159) (lf 3375433)) (node (lf 6241394717) (lf 127007486189767) (lf 129207851638955) (lf 3187075)) (node (lf 127005338443943) (lf 15906611405) (lf 141303419363561) (lf 14362001415))) (node (node (node (lf 368669) (lf 126457259802696) (lf 368669) (lf 368669)) (lf 3288719401) (lf 121510733439131) (lf 3293455)) (node (lf 118209782161559) (lf 21475328032) (lf 15504007331) (lf 3424597)) (node (lf 6375612447) (lf 1477224663142137864) (lf 8389500973) (lf 57349)) (node (lf 128105521160359) (lf 14966972619) (lf 1851602) (lf 11275477032))) (node (node (node (lf 647215) (lf 136353804124246) (lf 647215) (lf 647215)) (lf 169328817504276) (lf 68725718556749) (lf 3162407)) (node (lf 88520954929301) (lf 8338874188302428700867) (lf 131407277777063) (lf 3391845)) (node (lf 2214846493) (lf 12175256455500821782594) (lf 7584211051) (lf 13422362629)) (node (lf 129204361732267) (lf 16174948553) (lf 208915598770268) (lf 16643981329)))) (node (node (node (node (lf 303109) (lf 119858042454056) (lf 303109) (lf 303109)) (lf 11611234469) (lf 120960574963908) (lf 141304157634800)) (node (lf 10134659219) (lf 104466222637226) (lf 9298154428528259072156) (lf 3506485)) (node (lf 120407060603027) (lf 56629748359235) (lf 1117024664621465768) (lf 3408241)) (node (lf 774711505958748292) (lf 7315529805) (lf 1080995317913796782) (lf 10200743943))) (node (node (node (lf 40134926082057) (lf 13423296584) (lf 40134926082057) (lf 40134926082057)) (lf 11879702699) (lf 122060220809366) (lf 3227913)) (node (lf 702645114753925252) (lf 138551150198956) (lf 14967087313) (lf 3490121)) (node (lf 10805813403) (lf 127008023044291) (lf 1062978719843958954) (lf 3416479)) (node (lf 127005875298467) (lf 6376005711) (lf 141303419347153) (lf 15435874311))) (node (node (node (lf 1286289) (lf 138551887888456) (lf 1286289) (lf 1286289)) (lf 7583703081) (lf 120410684874907) (lf 3277077)) (node (lf 118209782210711) (lf 4765294659) (lf 7315431461) (lf 3359063)) (node (lf 10551960966121102983190) (lf 114912455614601) (lf 132507057873069) (lf 139269)) (node (lf 101716705222793) (lf 16040845519) (lf 3080313) (lf 13422960712))) (node (node (node (lf 1695889) (lf 131956025983066) (lf 1695889) (lf 1695889)) (lf 105015642742935) (lf 14832853205) (lf 3375401)) (node (lf 101715094462601) (lf 5167947843) (lf 1071984270166999238) (lf 3539301)) (node (lf 10805829785) (lf 129206509478091) (lf 7584210991) (lf 14362001413)) (node (lf 102816082649251) (lf 14295916739) (lf 141304224653533) (lf 92369177608216))))) (node (node (node (node (node (lf 1597573) (lf 119856968712216) (lf 1597573) (lf 1597573)) (lf 1053937981860438178) (lf 14698569923) (lf 1153060608667254972)) (node (node (lf 1695903) (lf 136354877866086) (lf 1695903) (lf 1695903)) (lf 104465886920854) (lf 139103053766869) (lf 3522857)) (node (lf 720660063086346376) (lf 5704884293) (lf 136905372803303) (lf 3539303)) (node (lf 15235063971) (lf 129206509461699) (lf 7449927759) (lf 15436128358))) (node (node (node (lf 1613957) (lf 138549740404776) (lf 1613957) (lf 1613957)) (lf 15906250925) (lf 1761367) (lf 3227907)) (node (lf 945840594210685075) (lf 1548349) (lf 6376087583) (lf 3473729)) (node (lf 120409073868947) (lf 56630687948871) (lf 1630363545496281162) (lf 3375481)) (node (lf 56628003282983) (lf 14832738507) (lf 62129856946225) (lf 1491079))) (node (node (node (lf 6198790635083801870468) (lf 15704997994) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819226795) (lf 52233044189259) (lf 3260685)) (node (lf 1252017190694215686) (lf 105015844192430) (lf 122060556337312) (lf 3293515)) (node (lf 12684894365) (lf 8486466157489772093574) (lf 8389501035) (lf 3359103)) (node (lf 8486322024707295297670) (lf 7449731143) (lf 9445818464107210014928) (lf 16107233392))) (node (node (node (lf 1417373) (lf 131955623329876) (lf 1417373) (lf 1417373)) (lf 797232803100295312) (lf 999919527894007962) (lf 3424537)) (node (lf 18143619768341) (lf 13624713411) (lf 195720318058532) (lf 3391835)) (node (lf 10671579287) (lf 8560226109437932765320) (lf 1135039063399416012) (lf 10201636888)) (node (lf 8560118005452542083208) (lf 12396716465226540220432) (lf 17181909224) (lf 14630920282)))) (node (node (node (node (lf 1335443) (lf 136349643374616) (lf 1335443) (lf 1335443)) (lf 3288703013) (lf 186923151433796) (lf 3129438)) (node (node (lf 270353) (lf 138554169589866) (lf 270353) (lf 270353)) (lf 136901614182553) (lf 14832804045) (lf 3178801)) (node (lf 1269787) (lf 117111747322053) (lf 136904835915945) (lf 3178861)) (node (lf 1017906985415508131) (lf 1053955576194228418) (lf 132507192090831) (lf 16107217008))) (node (node (node (lf 319495) (lf 14362787926) (lf 319495) (lf 319495)) (lf 8707709976289488486564) (lf 1540282755446259734) (lf 3449251)) (node (lf 5704458261) (lf 8389107757) (lf 14967070935) (lf 3162439)) (node (lf 1946378261) (lf 118210990497987) (lf 131407546245291) (lf 3473785)) (node (lf 100616656707747) (lf 15906513101) (lf 1657386792527724592) (lf 13422878792))) (node (node (node (lf 368657) (lf 116561655005256) (lf 368657) (lf 368657)) (lf 16040583343) (lf 1558297154224209946) (lf 3211535)) (node (lf 118207768879251) (lf 4094042145) (lf 140752254009504) (lf 3342673)) (node (lf 14832607389) (lf 1477224663142154308) (lf 7584194637) (lf 3473791)) (node (lf 1333091880732508168) (lf 14966989007) (lf 9445818464106941382832) (lf 16912539772))) (node (node (node (lf 253969) (lf 126458199326806) (lf 253969) (lf 253969)) (lf 499733) (lf 51133398294557) (lf 3490079)) (node (lf 1261021641035644936) (lf 15235342531) (lf 196819494158374) (lf 3342687)) (node (lf 14966579351) (lf 1663051) (lf 1135039063399170220) (lf 1491077)) (node (lf 163830319906859) (lf 16174948559) (lf 140754200363192) (lf 15704662122)))) (node (node (node (node (lf 1089541) (lf 109962437656616) (lf 1089541) (lf 1089541)) (lf 7315234853) (lf 1531274456545656852) (lf 17249050873)) (node (lf 1319057) (lf 105016045559963) (lf 16980353181) (lf 3391797)) (node (lf 102815008792731) (lf 954875284611965060) (lf 132506789159081) (lf 3285391)) (node (lf 335909) (lf 7315497035) (lf 131407411994831) (lf 16912523388))) (node (node (node (lf 1368199) (lf 16107618416) (lf 1368199) (lf 1368199)) (lf 7449485359) (lf 118211661586583) (lf 3383707)) (node (lf 117108257235091) (lf 139100906021037) (lf 14967038111) (lf 3408201)) (node (lf 4093878293) (lf 127008023060679) (lf 1071986469458690250) (lf 3219847)) (node (lf 127005875314855) (lf 8707854109071898132676) (lf 132507192074449) (lf 14362402902))) (node (node (node (lf 630813) (lf 128656283091016) (lf 630813) (lf 630813)) (lf 7583703087) (lf 121510733373595) (lf 3326223)) (node (lf 100615985488019) (lf 175925887369248) (lf 15772442819) (lf 3473749)) (node (lf 2080595991) (lf 114912455614661) (lf 110016824881924623630434348) (lf 1105925)) (node (lf 128104984289445) (lf 16040714443) (lf 2039929) (lf 1490961))) (node (node (node (lf 9961593105864873607174) (lf 138552827412566) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 105015777091751) (lf 68725718556701) (lf 3211559)) (node (lf 101715094462613) (lf 1613893) (lf 128108608413863) (lf 3424613)) (node (lf 2214846489) (lf 12175328513094859710530) (lf 7584211047) (lf 13422862408)) (node (lf 102815948431523) (lf 8855378520966094717072) (lf 208915598770236) (lf 16644186232)))) (node (node (node (node (lf 565253) (lf 126455112319016) (lf 565253) (lf 565253)) (lf 12684992683) (lf 120960574963860) (lf 3162371)) (node (lf 10403094675) (lf 104466222637210) (lf 1826911) (lf 3522869)) (node (lf 120409073885339) (lf 47834058006599) (lf 1080992019110232232) (lf 3441009)) (node (lf 92370051022980) (lf 6241755205) (lf 1080995317913600174) (lf 10201653272))) (node (node (node (lf 79790579942186610048679940) (lf 14228602964) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879702695) (lf 118211594469526) (lf 3293449)) (node (lf 954848892909928580) (lf 138551150198940) (lf 17248805085) (lf 3539273)) (node (lf 10537361557) (lf 127008023109831) (lf 1071985919098699946) (lf 3441021)) (node (lf 127005875364007) (lf 7449747535) (lf 132507057660081) (lf 15436144742))) (node (node (node (lf 1417361) (lf 117661971955796) (lf 1417361) (lf 1417361)) (lf 91882494582086001678942224) (lf 999920078253867210) (lf 3211543)) (node (lf 6715326495144419672198) (lf 5033730115) (lf 23891640388) (lf 3408215)) (node (lf 10805829787) (lf 128107132035269) (lf 139104127639757) (lf 1187845)) (node (lf 128105521225897) (lf 8781650092566125297862) (lf 3080313) (lf 14227767313))) (node (node (node (lf 1302663) (lf 136354072559706) (lf 1302663) (lf 1302663)) (lf 104465954168998) (lf 14832853197) (lf 3408169)) (node (lf 88520954912905) (lf 5704818755) (lf 1071984270166999206) (lf 3359079)) (node (lf 10805813401) (lf 120410282221763) (lf 7449960551) (lf 14362386518)) (node (lf 129204361715875) (lf 14295916691) (lf 141304224653501) (lf 12215058456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x140244bc0d5087d 0x101400a48998362 0xb9c29b489b8806 0x18bc39f489d85d2) (w 0x1da450c5f5113f 0x1cdc32748a38c9e 0x229600080770c46 0x17da453c3370875)) (q (w 0x22ae2a688a9855a 0x22b62b0855f00d9 0x1762457c6ff09d5 0x22ce31b88b18e4e) (w 0x190245ac19109c1 0x22de02d861f0e6a 0x22ee05888b98002 0x22f626b838b0a79))) (q (q (w 0x13b230fc61f0001 0x189432148bf8ae6 0x2306327864380b6 0x14fc11683a900d9) (w 0xae445648c38a72 0x231e245806c918b 0x22de0008199116d 0x1b42457c637115d)) (q (w 0x13442ea48c98c6e 0x233631886f89197 0x1c12467c12708c1 0x1cf439448d18e46) (w 0x180246ac6f511a7 0xea423248d78752 0x236e110806c91b3 0x135400a48dd8752)))) (q (q (q (w 0x2386127808a91bf 0x1ce4384c7490e11 0x151c454852711c7 0x239e2a3852691cb) (w 0x23a60d8850f0a01 0x14fa475c5430a51 0xf6c47048ed8406 0x1b0439a86ac91c3)) (q (w 0x23c611981ee91df 0x235a479c3f90879 0xc1427148d7874e 0x23de3a486fe91eb) (w 0x23e61a883bb06a9 0x141c47dc61b0bcd 0x7c00c88f891fb 0x177c469869691f3))) (q (q (w 0x23fe1fc843e91a7 0x18dc480c7470c19 0x178c482c7271207 0x18dc3a3860e920f) (w 0x178c485c7271213 0x1ace39286b2921b 0x1d32487c3370a01 0x244e37089118e5a)) (q (w 0x24561a886330d79 0x23fa48bc6f509c5 0x19b40894919866e 0x32432f891b8c4a) (w 0x197e0ab80530eaa 0x1d5c16282c30115 0x1dc448ec2870ebe 0x246c327491f8772))))) (q (q (q (q (w 0x1d743aa891f00ee 0x6943b6823500a6 0x1dc11d860c9237 0x19b41dc86250c9e) (w 0x1d1c3b88113123a 0x246c0e8867d0c6e 0x7400c87550eda 0x55c06180530eba)) (q (w 0x1c9433c4157834a 0x1dc0d586510c4b 0x236a327c75d0eaa 0xa8c3018497076a) (w 0x18b448b46798c0a 0x13aa3aec7290eab 0x23542ef48db8642 0x7448dc4e3122f))) (q (q (w 0x23dc393491d803e 0x1d243a3491f89d6 0x241a491c7271243 0x233434d49258aee) (w 0x24a639e86d2924f 0x24ae36c86f10d39 0x24b637c87230dad 0x185c2f5492f8826)) (q (w 0x1b6631986d89263 0x1772491c9230bb9 0x1b4c499c62d0e52 0x1a7e31a869e926b) (w 0x1e0449bc47d08c1 0x24e6307849f0942 0x1e4449dc28b0505 0x1db43b481a5123a)))) (q (q (q (w 0x24de1fd8936923b 0x55e06181571239 0x183a48ec57109fd 0xfe421e893d893e) (w 0x7400c81cc927f 0x250e3aa867e9283 0x104a4a2c4b70879 0x1cea4a3c01f0036)) (q (w 0x252e39489498e7a 0x182a4a6c5e30bf2 0x1a0a4a7c6370e8e 0xfec49c49518c62) (w 0x128420987810ef2 0x18b43a386d30c1e 0x177439387290c6e 0x197c087801f0036))) (q (q (w 0x18b433f89408cbf 0xa2c2f549398d2e 0x24e649c87691283 0xfbc2e649538c2e) (w 0x1d7c00b867892ab 0x254c13a82a70ee2 0x19e600e801b0c2e 0x183416985a70bed)) (q (w 0x18bc3a386a30e7e 0x1a5c34c86370c5a 0x6c15682750d2a 0x1c6c2d54695803a) (w 0x1e323afc7470c6e 0x254e30d86958d2a 0x254c49c82ad04e9 0x197c3c886790f2a)))))) (q (q (q (q (q (w 0x55c087801d0036 0x15ec30541578eda 0x10a41e3860a8cbf 0x19b639b866c8cf3) (w 0x24e630783c90c19 0x254e317872b0bb5 0x255e395872d0d49 0x1072395c62f0e55)) (q (w 0xcdc2204959861e 0x257628985e692b7 0x18324afc5770c19 0x24543a849119222) (w 0x19aa48ac60f0eea 0x2586398866b8de2 0x1bd24b1c56500d9 0x259e35b89658e7a))) (q (q (w 0x182a4b4c4af0879 0x1cf434b496b9246 0xefe1df860a92db 0x179a4b7c31909d5) (w 0x23243a349718a0e 0x25ce125808a9193 0x173a4bac33709f9 0x250c0e8497787b6)) (q (w 0x144c3b4878d04ba 0x642f585e70516 0x13fa4a1c01f003a 0x15dc2764979836e) (w 0x25f62bb84ea92f7 0x258a4bfc89f0da9 0x7427145638ac6 0x1bcc2714963803e)))) (q (q (q (w 0x1e024c0c7470c6e 0x248437949838896 0x1a063968680930b 0x1a1a4c3c5870c15) (w 0x1bfc27746878c6a 0xa92458c8b10c6e 0x15342724989824e 0x185c30d87950f1a)) (q (w 0x183c3a386370de6 0x23cc24f801f003a 0x11324c5c77d0186 0x1e04476846d06de) (w 0x1e242e984011136 0x15c42ba8771087a 0x5c307860d093e 0x18dc3a386e50eae))) (q (q (w 0x1e543c689470da2 0x262c3bc86170c36 0x226e3be81570186 0x1db24c5c54d0be9) (w 0x6448a898d9286 0xb941a14915803e 0x127c18c8914931f 0x24561fc88f3087e)) (q (w 0x127c25784691305 0xc641f08441099e 0x3cc1a8835502e6 0x18b437286650d6e) (w 0x6436886d30c6e 0x1dd44a3801f0036 0x245648a8779131a 0x24524c1c2a7053d))))) (q (q (q (q (w 0x30c0ab877d1136 0x226e200896882af 0x185c30d86950f29 0x954191864e8d2b) (w 0x23e41a881cd03a2 0x250c14587750ed2 0x1db400f801d0bd6 0x19a431886bb0d06)) (q (w 0x193e00c801b01e6 0x1a6c31886f912c5 0x7400d82cf04ea 0x124420b87788cd3) (w 0xf843ca84cf08d2 0x1af413a8355055a 0x18b431986970da6 0x19a40e8867f0d0a))) (q (q (w 0x250c14587750ed2 0x7400d80190bd6 0x1db43278173003e 0x180c2a084e48c67) (w 0x18ca327c01f003a 0x55e0ab80c50d2a 0x18ae03b862b0cad 0xef41df46338dde)) (q (w 0x24fc4a38778877f 0x18dc31687470da6 0x30c2ee87270e52 0x195e0ab87910efa) (w 0x17543c284d10f11 0x1e341fd85770aea 0x128432786190f02 0xab4307860d0f2a)))) (q (q (q (w 0x251c3bc8275054e 0x1d1c34b86d30dea 0x1c9c39486370c5a 0x195c00e801b0bba) (w 0x17da0abc1570f22 0xc8c275464f8a9a 0x1834318874e8caf 0x23dc37946698df2)) (q (w 0x1a163a486dc8d07 0x10a234ac72d0dc1 0x248439c46979226 0x1bcc2bb894e8d7b) (w 0x1b7626884fc8da7 0x1b5c31886f909c5 0x1bbe2bb86568dc3 0xa0a37ac5470f11))) (q (q (w 0x15c44b548f9837a 0x12d41998440922b 0x1aee39186ba927f 0x251a4a7c9350825) (w 0x6bc1414969926a 0x25a64b48778931b 0x26462e882430b8d 0x13f24c9c2630b9d)) (q (w 0x12344634995866a 0x265e2ca85ce918f 0x7024ccc3b10629 0xcf427e85010b2a) (w 0x235c1c6499b8026 0x16540dd84fe933b 0x26860db81e8933f 0x1814301849b0ac5))))))) (q (q (q (q (q (q (w 0x26961fd84609347 0xaf615f80670579 0xafe17383a50629 0x103a360c7350d81) (w 0x24b618284df125a 0x1bda499c9330e75 0x17e24d3c4df1142 0x1b6420849a9855a)) (q (w 0x1cc23a1c7431357 0x151c2fa49ab9356 0x26be1918428935b 0x22a230fc6210c3d) (w 0x1ca4310c62d0e76 0x24bc26f49b18bbe 0x26d618284de9367 0x16a4dbc0af0821))) (q (q (w 0x6dc14346418c82 0x22ce45986fe9373 0x13b24ddc0af0825 0x15fc30649bd8afe) (w 0x270631b8747137f 0x27162ec89c38e4e 0x22be2d488af0e35 0x83e10a820f05a5)) (q (w 0x188a460c8c100ed 0xaac16a46238e6e 0x5e405580ec938f 0x27262a184de81db) (w 0x137a4e5c5470bed 0x273e2a489cd860e 0x15044e8c6190c01 0x275618184de93a7)))) (q (q (q (w 0x272c44fc89f0ded 0x276630d85cc93af 0xc8c4edc57f09d5 0x18d631a86a893bb) (w 0x24ba354c75305aa 0x13824efc9b5060a 0x234c13a49e1922e 0x278e30c85cc91a7)) (q (w 0x18124f2c38f08cd 0x6f428049e78902 0x27ae0de850493d3 0x182a4f6c91711e9) (w 0xa2c4d049ef8aea 0x17524f8c099012a 0x127c30949f3830e 0x27de182840e93eb))) (q (q (w 0x4aa4fcc25d0b55 0x1a1439349fb814a 0xbdc18c836493fb 0x280612e81ce93ff) (w 0x1f62501c19704e9 0x237a502c7d1051a 0x237e3cd876309a6 0x281e007801109b5)) (q (w 0x1fbc504c4d10a6d 0x15dc2ba8a0b8fd6 0x283e24f890c941b 0x2bc4d5c9ab0bbd) (w 0x1d4436c840e9423 0x14343ee83050c1e 0x1cb43814a138bce 0x13aa50bc74d142b))))) (q (q (q (q (w 0x1b44381841513fe 0x1d1c3a686370c5e 0xa343e880af0c16 0x1f642bb809b012a) (w 0x7243f585a50a3e 0x10540578a0493ff 0x23d437c86310dae 0x1fcc28987dd060a)) (q (w 0x183a318c19713fe 0x2bc18284171192 0xa3c28c87d10fba 0x179c50986310faa) (w 0x12fc50787f70bd6 0x18c63f0849f08d2 0x1be619b850d06d5 0x137a464c09b012a))) (q (q (w 0x1d3430549ff8a82 0x1382317c7030c5e 0x281c2ea4a05832e 0x23fe06a88fe9427) (w 0x18c2476c4d911d9 0xa3408546318922 0x242439c4a1981aa 0xab450ec5f91437)) (q (w 0x127c510c469143f 0x25aa318c6310ff6 0x1af43054a238aee 0x289e35e85f8944b) (w 0x262a514c54d0fe5 0x28ae3a386370e72 0x28b63a387490e35 0x1ce42fa4a2f8b52)))) (q (q (q (w 0x179a31bc6ff0c6e 0x1cec4d446ff8a2a 0x15342fd462d8c5a 0x28c6234894c8bf7) (w 0x26a2519c54d09bd 0x238c2944a359266 0x4409389e491c7 0x28de1fc88a693cb)) (q (w 0x28e617b819109c5 0x1c16391870509d5 0xc8c51dc4290dc6 0x28fe3a6860e947b) (w 0x1da48fc91f0bb1 0x128448646518ca2 0x290e34b860a9483 0x1382522c5771479))) (q (q (w 0x24d42074a478a86 0x29261fc843a926b 0x13321a6c34d03a1 0x1c8c3904a4b8c2e) (w 0x293619e843a8e43 0x1832485c4a11215 0x11a451a4a4f8ae2 0x237c2ea4a518ff6)) (q (w 0xcf41888421013a 0xfe43b180611192 0x294e0d884fe91bf 0x1c0c4be88df0fd5) (w 0xc642fa873f0e5a 0x23cc3f9843b0a9a 0x11a452887f70c36 0x26c04b84cd0ff6)))))) (q (q (q (q (q (w 0x282a46fc3f90c62 0x27bc1b785710aee 0x1b943a384490c16 0x12842fa87390e92) (w 0x186c3f9856f0a9a 0x1d1e3fd805f00c2 0x1f943a38a410fed 0x13343f3846911be)) (q (w 0x1d1e318809b012e 0x151c2e5858d0fdd 0x237e04d80990a82 0x1a9a505c5711419) (w 0x23443714a0d8e42 0x1d1e248874694ab 0x1fac1c682f11499 0x1f403085771416))) (q (q (w 0x1fdc52087e5120e 0x186452585fd0fe6 0x1f9c3a3849d099a 0x26c04b805d00c2) (w 0x1d1e240805d8c62 0x15d43f584d10fdd 0x14d41524a0b8aee 0x29362a685a89497)) (q (w 0x294252bc47d00b9 0x1cb435c4a518e8e 0x153431b897c8d73 0x100450585d48c6f) (w 0x28ac3064a0b8fe6 0x133430d87f31416 0x1fec04d809708d2 0x1f9452887f700ba)))) (q (q (q (w 0x1c143a74a0b8c62 0x199e39686668e0b 0x282e02e84811415 0x2402515c72d0ded) (w 0x1ce4480c7490aea 0x1fcc2a284690bea 0x29463f787470ff6 0x294252cc47d0fc1)) (q (w 0x2962528c5e70c36 0x1cb437b84df060a 0x11a452cc5f50e7e 0x296e2a187fb00ba) (w 0x296c243892d0fc1 0x14343f987dd0a86 0x11a43f78a510a0e 0x228436a492d80ba))) (q (q (w 0x294618288a1881e 0x1d1c3fd854d14b1 0x141c28687f30fba 0x173a52cc05d08d2) (w 0xe2c29b856f0c36 0x296e26884fd0682 0x294236ac72d0da9 0x16343f98a518a9a)) (q (w 0x184234834b14b6 0x26402f879b00fa 0x1f8452c84270136 0x17424087fb08fa) (w 0xc5202fca0b125a 0x1f741b5836d0662 0x1d8c030847d00be 0x296402e809b012a))))) (q (q (q (q (w 0x11a4191863680bf 0x17c3f587f31416 0xbdc37b84de80c3 0xc6439f83650e5a) (w 0x1f742a686370bea 0x11a430d87f300c2 0x17c3f5809b012a 0x18c404d8097099a)) (q (w 0x9742d7405f8ff6 0x17e3a3805e80c3 0x198a31bc6e1081d 0x1dc06386530e2e) (w 0x1fcc28488de8def 0x1f7439d85f50a9a 0x24d439483050e7a 0x11a423e87e10bb2))) (q (q (w 0x1fec02f87f700ba 0x108a02fc7eb0e8e 0x158a3cdc023004e 0x137a46fc0230296) (w 0xe3a341c4eb0d06 0x1cd4326492d85ce 0x118c178838e8c9b 0xfe420f42f188c2)) (q (w 0x18de182863694b3 0x296e01180270841 0xd424b9c03712e5 0x1ac15d496792ce) (w 0x125c0364a5d80d2 0x12640364495892a 0xb144704a5f8936 0xf341ed85ca94c3)))) (q (q (q (w 0xb144fd4a638682 0x27ee2ea829d0546 0x27a2381c9110e05 0x28bc306491189aa) (w 0x28be255860e93d3 0xb1e1648085058d 0x8b40a088d700d9 0x18144d282c988be)) (q (w 0x15aa532c3fb090e 0xa1a533c06900ce 0x6dc13f4a69837a 0x1abe39a86ae94d7) (w 0x15a2052c0a51425 0x230a2b3c56700d6 0x15a6152829d0282 0x16ac2fb89490e39))) (q (q (w 0x29be20085d494db 0x182a538c2030539 0x14642f74a738afe 0x29de1f884c694eb) (w 0x17da53cc2450549 0xa9c39dc73d0e76 0x1af635e85f694f7 0xa7253ec04506d9)) (q (w 0x6140d04a7f8312 0x2a0e2a188649503 0x17da311c6230001 0x254c38f4a858a8a) (w 0x2a1e250842892a7 0x192602d86ed0c91 0x81a544c4d10a09 0xdf429b4a8b8442)))))))) (q (q (q (q (q (q (q (w 0x19363268076951b 0x2a3e2ad855d00d9 0x1ca2548c16b053d 0x1cf4385473b8e76) (w 0x1a6639686988e17 0xd8a396c73b0bb9 0x1c8c386473b866e 0x1c8e200843a8e1b)) (q (w 0x1412549ca2d0c19 0x1ac1604a95867e 0x2a6610d8268952f 0x24b215fc027057d) (w 0x940ce492d874a 0x67e012819e833b 0xc5a0d0c0250341 0x9c1884317804e))) (q (q (w 0xc5601383148623 0x71a0e1c0370385 0xdc0e241c7806e 0x68e01281a2838b) (w 0x302134c09904d1 0xd407140c18046 0x70601b81c081c7 0x37a070c03501c1)) (q (w 0xe447040df806a 0x82e10588f091c3 0x11a024c0330091 0x25c0c040478066) (w 0x9ae04c826a8303 0x2fa133c09904cd 0x8c05e40bf8046 0xfde04d83f6817b)))) (q (q (q (w 0xc4a025c0330095 0xe41a14313804e 0xd1e01c83468687 0xd021a2c0390689) (w 0xe41a443418072 0x23c601389988693 0x263a4ccc50f13e1 0x26454c498f8072)) (q (w 0x27c610e8a808133 0xf9a021c0190085 0x6401f43e78126 0x10600c8040807f) (w 0xf92474c4d511d1 0x7c18443e58126 0xcae018832a8613 0xca2196c0310659))) (q (q (w 0xbc0d543298062 0x6a601781a88357 0x322063c02d018d 0x6c05940c9805a) (w 0x5ee047817a8167 0x267a12fc09104bd 0xe4530499f89aa 0x29d61478a7494c3)) (q (w 0x2792540c5730cad 0xe453149e58812 0x266e006899a94c7 0x2313c6270001) (w 0x191c02d40018c52 0x1916322805a8c53 0x1da02dc64b00b5 0x195403b46478ca6))))) (q (q (q (q (w 0x576337815c80ef 0x572171c6ab05c5 0x1d24372415d8de2 0x194e39e86e68c97) (w 0x19d2171c73d05c5 0x1cdc32c46558e6a 0x19be39b86888cb3 0x18f233ac7370d85)) (q (w 0x1c9432d463d8e4a 0x198639286608cb7 0x18a2313c7250c4d 0x1c5c32346298e2e) (w 0x18fe376863e8c8f 0x2344c6ed0d8d 0x1bb403b40018dda 0x16e350805a80ef))) (q (q (w 0x5201ac0350029 0x1d5c00a40838106 0xa601480148d43 0x52019c0330029) (w 0xe400a4037806e 0x1fe03f80148073 0x52040c0810029 0x1eec00a46ab8f32)) (q (w 0x1b1e3d580148d87 0x52372c7a30029 0x1e7c00a46e78f7e 0x1bc63d780148ddb) (w 0x5238bc7c30029 0x1f3c00a47258f96 0x1cde3d380148e6b 0x5239ec7b30029)))) (q (q (q (w 0x1f1c00a47498f6e 0x26004808a802b 0x22a005c00b0115 0x1d6c045400d801a) (w 0x10e01580428117 0x10201fc02b007d 0x23402140418056 0xfe046803e8087)) (q (w 0x122020c08d0081 0x8402340498042 0x12e010804a808f 0x27c204cc23d0131) (w 0x5c3504757804a 0xa63ac80288d43 0x1aaa019c0210065 0x1d8c04546ab8ec2))) (q (q (w 0x1b0e3c186c28117 0x1b92363c7730d8d 0x1e1c37346e58ed6 0x1bb63b386ec8dcf) (w 0x1c5a378c7770de1 0x1e4c39247178f16 0x1cd63cb87348e4b 0x1cf239bc76f0e6d)) (q (w 0x1dfc3a4473d8ef6 0x563c780148e93 0x13823adc4d31335 0x8740ce4195832a) (w 0x14dc110853e833b 0xbd61c582f4843b 0x10723b1c50d0bd9 0xe2c1c184510622)))))) (q (q (q (q (q (w 0x6140ce478387f6 0xe401b8504833b 0x1e5e03481288f17 0x10723ccc0db0501) (w 0x520a6c421029a 0x12a3cfc4d709b2 0x134c27e404b812a 0x1e9e18583648f47)) (q (w 0x17523d5c16f01c1 0x14da3d7c3fd09ae 0x222a3d9c5b50b72 0x137a3dbc54d0a8e) (w 0x5ac09447bb8a8e 0x15ce2b985268f7f 0x10fa3e1c3d90691 0x13f23e3c039006a))) (q (q (w 0x87410247cb8a12 0x1f3e04483d50a7e 0x266e1018a8f0a71 0x63a4f8c1bb0a09) (w 0x74254cc249049a 0x151c41a4a9b807a 0x17844a589ca953b 0x2a7e10185688bc3)) (q (w 0x2a861e783d906d5 0x103a551c1f50a75 0x1d2c3074aa5860e 0x2aa617f832a954f) (w 0x34004800b0d85 0xa342f547e78fce 0x2ab628685e69557 0x1d4a557c3db0681)))) (q (q (q (w 0x1b043204ab18c6a 0x2ad612e85ac9567 0x25aa55bc0d50501 0xf842e64ab98afe) (w 0x2af60d388a49577 0xfe455fc0d50879 0x1fa43de88c09583 0x155c02d87149587)) (q (w 0x2b1e2ba860c958b 0x2a92564c58d09f9 0x121c20f4acb88d6 0x27c3df4acd87f6) (w 0x52c03688d708ca 0xfec3cd8a65159a 0x121c3028601045a 0x29961ea892c8f37))) (q (q (w 0x1182567c8ad0c05 0xb2630286010592 0x2594568c19709cd 0x2401b4ad38e52) (w 0x7e429c4ad5801a 0xc142734ad789b2 0xbee17d840e95b3 0x2b6e11b823b0395)) (q (w 0x2b76046809103a1 0x2b5256fc3050825 0x10fa570c1bd067e 0x2b9606a8ae3866e) (w 0x25d2573c1890409 0xc141a84ae98a12 0x2bb618388c095d7 0x2bbe2548697130d))))) (q (q (q (q (w 0x19e21e3c3c70851 0x14342f746798952 0x2bce2008abe95e3 0x3ba57ac4d109fd) (w 0x55e00d801902ae 0x1c9257bc57f110d 0x2c3724af98016 0x11e431486e895f7)) (q (w 0x218c2bb886695fb 0x2c062aa85f695ff 0x190a0cac5550329 0x27c05e4b038746) (w 0x6e413f4b05827e 0x7360cb81cc960f 0x1412584c02b005e 0x5ac2324b0b837e))) (q (q (w 0x2c3e01e8350961b 0xe562258395089d 0x1752227c4d90ba9 0x2c3422f4b118812) (w 0x2c4e1e9838e961b 0x2c5617283590621 0x1ad258bc7bf08c9 0x1a542184b198d0a)) (q (w 0xc8438289868863 0xe9423247058b0e 0x2c761fc841c9637 0x108a58fc323069d) (w 0xe941884b21960a 0x1074592c2e71647 0x2ca61c183f6964f 0x2cae183854f15a1)))) (q (q (q (w 0x2cb61f2805b0d9d 0xc4597c02d0859 0x2cce24886049663 0x2cd604b809b0999) (w 0x133a59bc49114b1 0x18c604b809b0c62 0x9c3bd84910849 0x18c459a4b398046)) (q (w 0x2cd6180834e8c63 0x272256ec19715b9 0x15f43064b3b860a 0x24c04885ac967b) (w 0x27244c289ee967f 0x2b525a1c8211683 0xf925a2c4b7096a 0x65c5234b478d92))) (q (q (w 0xbac1e98340948f 0x12b631984ac9693 0x107a319c0af15bd 0xc425a5c3fb08fa) (w 0x123c58a4b4d85ca 0x2baa5a7ca590842 0x8b415d4b51807a 0x1804302814716a7)) (q (w 0xfda5aac4810992 0xf3c1d585e706be 0x124421284cf0992 0x15342d743cf8c2e) (w 0x2d66049809116af 0x1ce25adc0af01dd 0xc7c52149039206 0x11f4440431f8af6))))))) (q (q (q (q (q (q (w 0x18643024a438922 0x2d7e51b887696bb 0x10725b0c09d0179 0x1b6456f4b6385ee) (w 0xf644c74adf8d3a 0x10925b3c43f16cb 0x13fa5b4c023004e 0x12944c34b6b8b1a)) (q (w 0x2c006803496db 0x2dc61878b1c96df 0x154c2aa82f91171 0x9d405584e109c6) (w 0x2dce15686991456 0x2dd60db828b03cd 0x2dde26984d50e2d 0x10425bcc16701bd))) (q (q (w 0x18843a5492b9256 0x18345bec54d16f7 0xacc5804b7f8aee 0x2b262688ac89603) (w 0xf3a5c0c3930611 0x6021e7c1470296 0x59626284cf02ca 0x8b41e7806d075e)) (q (w 0xf3e24886010c0a 0x2c14230878308c9 0x1e0e1fd8b4b08fa 0x1c725c1ca2b09c1) (w 0x137c5c2c9f912ca 0x2d8c26f4b878aea 0x2e0a5c4c5d316c7 0x8e40f74b8b832e)))) (q (q (q (w 0x2e360af84c68473 0xa924a9c9530b51 0xa8a5c7c29f043e 0x28ac26f4b918442) (w 0xfd42674b938e7e 0x2e5e1728348972b 0x1b25ccc3f506d5 0x180415b82b90766)) (q (w 0x2e6e3cd84870c0a 0x297c03683b30c01 0x22925cec2b70572 0xdb25cfc325064e) (w 0x29542774ba18a26 0x15b25d1c42d14ab 0x13822b6c06900ce 0xf542324ba58332))) (q (q (w 0x2ea62a68014974f 0xc1c5d5c2ff1171 0xd025d7c0b1175b 0x13fc2828bb18a1a) (w 0x2ed6250860e9767 0x1a941694bb79242 0x2ee60cb825d1706 0x17da5ddcb7f0dcd)) (q (w 0x2eec00a4bbd8e7e 0x2efe5c586e49777 0x22a43c3873f0a1e 0x186c00a8b7f0a9a) (w 0x2f0600380050006 0x17aa5e1c25d0395 0x8fc1344bc5851e 0x8401281e703d6))))) (q (q (q (q (w 0x24343924bc780ca 0x4160b981049793 0x1e1a5e5c19713c1 0x17643924bcd866e) (w 0x2f462b88904979f 0x80429c4bd38bb6 0xc7e254831e97ab 0x4de09d81370821)) (q (w 0xb5409a81310821 0xe6c2074bd7826e 0x4cc1694bd98732 0x12a4308413385b2) (w 0x11a42084bdb8af6 0xdd616f837497bb 0x108a52dc3f914b5 0x2f862438bdf87f6))) (q (q (w 0x845f1c3f506d9 0x27f42164be5804e 0xe7c2fa49fd8bba 0x104057830897cf) (w 0x19325f4c6ad0c72 0x14345dd4beb8b06 0x2fb62898be49777 0xab439a86170c09)) (q (w 0x1c0028003054e 0x2fc628a829097df 0x12b25f9c73f1351 0x17b25fac60f1272) (w 0x255c16a4bf78a1e 0x2fe610382a292af 0x287a5fdc2ad05a5 0xb3250fc46d0942)))) (q (q (q (w 0x91429c4bfd849e 0x300631686a297ff 0xa92601c3c509d5 0x26a439a4c058402) (w 0x30260da8502980f 0x17e2605c46d0821 0xeec1f34c0d88da 0xb4a607c35506a2)) (q (w 0x35414a4c11846a 0x304e3b7827f050e 0x29b260ac1c3050d 0x1c0260bc25d055a) (w 0x29ee276829d14f6 0x133260cc24b0385 0x35444d4c1b8302 0x307e1208268983b))) (q (q (w 0x14da610c1550c1d 0x782611c45f07ba 0x30960db8a6b183e 0xc6419f842d0efd) (w 0x1dbc14185050186 0x9f408282d6984f 0x8e3b780230042 0x94082c50f16e9)) (q (w 0x180216bc76f0042 0x30a62348b758c2e 0x14da615c61b0bd1 0x2e8a616c3890b1e) (w 0x3540d2877f0646 0x1dbc140827f0186 0x11a459c8c069747 0x1ca44a48c0796d2)))))) (q (q (q (q (q (w 0xc003840b0bb2 0x12842154c2f800a 0x30be61787249863 0x30ce0038003000a) (w 0x2ce439a8bc10bd9 0x1400180070816 0x2efa5e0cc330bd6 0x1e1c39f82d785ae)) (q (w 0xc5bf854d1156 0x186c00a8007000a 0x1400180070bd6 0x2efc4988734977f) (w 0x24c600380050006 0x19401080251849 0x6944bd4bbf8ede 0x9460f81e1184b))) (q (q (w 0x1cbc46880650042 0x142d28bbf0dce 0x9fa619c0070006 0x2efc3738c33184a) (w 0x178c39788d10ede 0x1400189310e4a 0x309a5dfc5a5000e 0xb14161808b0b2e)) (q (w 0x1b1c0d284d104fe 0x97452381cb0e2e 0x2efc372851d032e 0x1ca44b2876f0b4a) (w 0x1c9c342872f12a2 0xc49887250bc6 0x23d25dfc007000a 0x84c0e84c25832e)))) (q (q (q (w 0x1d6400b8be91176 0xbfc18381970ec2 0xaa4155864497d3 0x187c3138be904ea) (w 0x2814271830705fe 0x1d6400b8197184a 0x24a42094c278ec2 0xfc18e83509867)) (q (w 0x190c320863b0c3e 0x30d63b08759002e 0xd5430f8639007d 0x30d41ce83a305f6) (w 0x85c61980af0162 0x1b9c18284df11ea 0x1dac28b850b0eee 0x5c5df878f184e))) (q (q (w 0x25945e0877b0eb2 0x2544394896d1252 0x1c942f1872f0d76 0x1c00280031262) (w 0xbee12982d2842f 0xfd43bb8305163d 0x6940f34b1f87c2 0x1d9c0118ba2977f)) (q (w 0x23d461980af04e6 0x6dc0f586e704a6 0x18d4612876b03ce 0x178c394873312ca) (w 0x1dbc0108025060a 0x24c43928bc10ef6 0x85c00380050006 0xb14161808a8047))))) (q (q (q (q (w 0x2f9437840258ede 0x1c00280030046 0x943b9408b842e 0x1e1c06183350502) (w 0x1dbc18c897d085a 0x1cbc46887270d0a 0x1c9404580150bc6 0x1c00280031262)) (q (w 0x1c5c36e87869747 0x2ad42a185710aee 0xc1b383e10b5e 0x9c0108007000a) (w 0x2f343a4436784ba 0xd9c18c8ba312fa 0x178c397872111a2 0x22c00a8bc70dca))) (q (q (w 0xc4988725042e 0x1dda045c007000a 0x187a011c08b0046 0x138a045c759002e) (w 0x94c2e5421785f2 0x70c1268bfe86cf 0x1dde5bf80148dbb 0x2ae15a80ab04e9)) (q (w 0x3052498c4a70c1d 0x1dbc002808501ba 0x304c53c81c29747 0x190253cc4e9000a) (w 0x2f1e17f8bc18116 0x2f363b080170742 0x1dec057898304e9 0x29e41468a5b0dda)))) (q (q (q (w 0x1b94011876f032e 0x260e00380050006 0x302c2088c290e69 0x296c376877b015e) (w 0x1ca42f18793051a 0x260c34e896d0db2 0x1b0c011876f0a82 0x2e8c0958007000a)) (q (w 0x29e6001806309d2 0x1b944c189271409 0x29e400380050006 0x13a40318ba30256) (w 0x11cc2fc49278006 0x309c3bd49838562 0x2484307849f1582 0x1c9c4b2896d12a2))) (q (q (w 0xa542ec87290e5e 0x1dbc37280230e4a 0x29e60028003000e 0xbfc23782a91781) (w 0x138c20882750742 0x5c4b2892912da 0x25525d1c1970ec2 0x15c42bb878f0c36)) (q (w 0x2bc5d1874b0c1a 0xa3452d86ed0ef6 0x8c3b7854114f2 0x1400180070dca) (w 0x9d45ee8bee94f3 0x296c376877b015e 0x1e4c36c869f051a 0x13845e586fb0dfa))))))))) (q (q (q (q (q (q (q (q (w 0xb0c133819714f2 0x1dbc0328927004a 0x1436186e50046 0x963b98003000e) (w 0x9d410c82ab1799 0x25944b68a0509c6 0x22c5f44773832e 0x1bc2493c77305fe)) (q (w 0x25f401e878f17da 0x1dcc332870101de 0x10ec05780c30632 0xa5452d877b087a) (w 0xc00286ed0dca 0x10042578c1d000e 0x96011876f004a 0x9c0108b1f1741))) (q (q (w 0x1f0c0438c1a8ccb 0xdb41b285e50692 0x18c0138021000e 0xf842bb85ac80c7) (w 0x199400a825d00c6 0xa54012877f09d2 0x1dcc38e86b70046 0xc37286ed015e)) (q (w 0x2d42332c007000a 0x199437847c38646 0x2bc3b986b70f86 0x1bb4012877f0dca) (w 0x19960038003000a 0x1ca427188f5124d 0x1c942ec8bcb032e 0x1b94011876f051a)))) (q (q (q (w 0x1dce00380050006 0x128e06284a30855 0xa523bfc4691351 0x1cf23e1c02301ca) (w 0x25244b28773180e 0x176439789510e52 0x1c00280030e4a 0x1dcc3e186ec8ee7)) (q (w 0x1c00280030ee7 0x1f0c14686648f87 0x1e3a332c76f0046 0x1bc42a6806307ea) (w 0x26a439f8b731716 0x2ce45b4873508d2 0x1bb40cb86650e7a 0x1b9401287c3051a))) (q (q (w 0x1c00280170006 0x8c3b787610eb2 0x12844d7402589d2 0x941458c2e80c7) (w 0x14001876f0046 0x66413a4665800e 0x5e407947598552 0x22c31c86410086)) (q (w 0x104c183830505fe 0x1f0e0578761002e 0x19943bd80af0eb2 0x1cc4494896d0cd6) (w 0x1c9437685d90e52 0x940e4828b0512 0x1dbc00380050006 0x24a43e140258046))))) (q (q (q (q (w 0x8c1458bce8ccb 0x1c00280030ede 0x1cc433586648ef7 0x19963b5877b0e52) (w 0x179a3b5c307178d 0x11dc39a87c38c2e 0xc04584110c82 0x1d840038005002e)) (q (w 0x15c40d28af48117 0x291c2d681cb0e2e 0x1c002800304ba 0x72e0cb80250f0e) (w 0xc14378850d0115 0xbfc0038003000a 0x3940e48295060e 0x199401287870046))) (q (q (w 0x24bc612408b815e 0x22c2094927860a 0x1dac271408b815e 0x233434f82750556) (w 0x65c04586d70db6 0x2bc3b080170cca 0xfd40e58014802f 0x1bc4286836d07c2)) (q (w 0x1dec3728295124e 0x233439089510e52 0x5c3ac869b12da 0x8400380050006) (w 0x943c38023004e 0x298a00bc0af01ca 0x6fc13385cb07ea 0x296c2838ac909fe)))) (q (q (q (w 0x1dbc0328007052a 0x25e2010c4d10b1a 0x134401080278a16 0x151c3c787170b1a) (w 0x1400185410a9a 0x1e4a010c76f000e 0xc39585e305ae 0x1e1c0108007000a)) (q (w 0x22a2032c023004a 0x84032808b8e7e 0x8601287870046 0x3940108b390e69) (w 0x1c00280170e7a 0x12844f740178006 0x960b3812a8043 0x17da032c16701c1))) (q (q (w 0xfd42e541cb855e 0x13442cc8bd485af 0xa3414487728ccb 0xc01180170ece) (w 0xe3b78007000a 0x1614585150bdd 0x13b2003c0af124d 0x22da00bc1a715b6)) (q (w 0x1842011c30705fe 0x1e2c37347618956 0x4aa3b3c5710aee 0xc3b3476b8286) (w 0x1dbe2b885048ecf 0x182a3b9c1410251 0x245c4e4477b8942 0x1e3e1d983108f0f)))))) (q (q (q (q (q (w 0x22b23c9c0031189 0xc46148ad8006 0x1b6001806c916f 0x231a461c00311b9) (w 0xc2b148c58006 0x231e00189a28ac7 0x15a246ec003151d 0xc24a45698006)) (q (w 0x268e0018a5e892b 0xe23c5c0030f15 0xc3e340398006 0xde00180368f8f) (w 0xd2041c0030105 0xc03f40358006 0x206001808080ff 0x266a52dc003153d))) (q (q (w 0xc56a499b8006 0x29e60018ae094bf 0xf3a164c0030591 0xc56743cf8006) (w 0x2a7e0018b6e951f 0x2e72567c0031689 0xc5cd4ad58006 0x2b8612d88c08007)) (q (w 0x1bb257ac14b0179 0x1f44005800d0012 0x1f4605187aa8ddb 0x2c7e1fd8ba71349) (w 0x13f419881bd0071 0x742734b3989fe 0x8dc4514b45803e 0x8de30689391842)))) (q (q (q (w 0x2c004800d0e6d 0x154c4ea4b518fb2 0x2dbe0da84fe96d3 0xfd42624b9b8a16) (w 0x2e8651584e2973b 0x181430082b90ac5 0x158c15b86029747 0x2e9e5d18497092a)) (q (w 0x2f062c984b507bd 0x1b25e3c13d0255 0x1cda5e6c3b5029e 0x10a25e7c409080e) (w 0x80c29e44298d0a 0xa0c60c828097cb 0x2c8e44e8b2297d3 0x1fca5f6c5430a4d))) (q (q (w 0x24f42634bef96fe 0x127c2bb861097ff 0x1d1c30c84c70fe6 0x1c9c490809b012e) (w 0xbbc1758536980f 0x2e5c1b643498692 0x25c5ff4b9786d6 0x2ffe39389210136)) (q (w 0x15c43ee834906c9 0x103c48282f7060a 0x15042a387e10fde 0x11a402e85f508fa) (w 0x109c04d809500fa 0x1ca44a4892909d2 0x176460387fb17fe 0x127c263405d8c62))))) (q (q (q (q (w 0x243404d8097012b 0x17602e805f0693 0x434085809d01c5 0x436490865e80bf) (w 0x22a232fc2e90f1d 0xc423f7c8cd0e82 0x49c232490585d2 0x301e174831497ff)) (q (w 0x304e30b8b7f0ff5 0x228260cc46d0be9 0x15344d348a18a8a 0x309e2a384e0983b) (w 0x30a604b809b098d 0x2742617c1270545 0x7541404c338ab2 0xa9c1694c35850e))) (q (q (w 0x30de2a085a70c12 0xd0a61cc21305a5 0x7542914c3b85de 0x277a0eac50509fa) (w 0x97416d49df815e 0x30fe1c5845e987b 0x1d1c04d80951219 0x18c430b87f7012e)) (q (w 0xef41e485a8812b 0x1d1e15782d2877b 0x30a65078a0b1851 0x1fac4648a510fb9) (w 0x18c430d87f31826 0x1f9c23680950ff6 0x30a43fb84c7095e 0x1e403e87e51416)))) (q (q (q (w 0x1fec04d809700f6 0x16243064079812a 0x1f620488ce80f7 0x19e634289210cf1) (w 0x10aa1e3c3c9078d 0x9d21e4c0c50956 0x17403c442b815e 0x1fdc30d8bee80bb)) (q (w 0x1e604a87fb00ba 0x22a43eecb8b0e7d 0x1fec30d8a288fcb 0x26643ea87e5012a) (w 0x2543fd80790fd6 0x175202ec05d0fee 0x1743ec4079880e 0xb340c482a480bb))) (q (q (w 0x17602e86308fab 0x17b23ecc25715c1 0x11dc2fc47eb851a 0x295c3f048c98562) (w 0xd261a4805d80ba 0x183a3f0c13505a9 0x1fdc30d87f316fa 0x18c4263849f0692)) (q (w 0x25c04a87fb00ba 0x1564300405d8136 0x25e1758342812b 0x190204dca9313f1) (w 0xa3407043498aa2 0x1fce0d1818e8c63 0xb6a3fbc21104bd 0x24d23fdc2130432))))))) (q (q (q (q (q (q (w 0x289c30648cf860e 0x282e00880bc9333 0x14e2513c00f017d 0x25bc1b24a298406) (w 0x24760d2891c92df 0x9d252bc00f0179 0x2c52f4a938166 0x25ce02e897294bf)) (q (w 0x24006800b0f15 0x2840324ae180ba 0x26564ca8ae080cb 0x1b9a5beca511055) (w 0x1740058009001a 0xda41e6836c97df 0x2dde2688b769827 0x25a5bcc0a116f1))) (q (q (w 0x914573409787a6 0x2e0616f8b8095cf 0x27c25f2c4d917c9 0x16545cd49f189aa) (w 0x1f3e1ee87ce9737 0x2af2561c7851585 0xc45cf4abd805e 0x8e00e8022973f)) (q (w 0x166e2cd80890b39 0x167602e813f00d9 0x2e1a614c54b1749 0x2e2c40f4b878a86) (w 0x297e02e8a5e9717 0x297a620c0dd0879 0x5b44704c43849a 0xdac1d58314988b)))) (q (q (q (w 0x2439a4c4786d2 0x312602e800b001a 0xa2c15281890385 0x31360a582c09897) (w 0xd3a627c1b304fd 0x2454f46b98d72 0x2840944c5180ba 0x31560cb881498a7)) (q (w 0x1a0a62bc3a7071d 0x316e1828c598646 0x239a62ec3d912e5 0x28944d64c5f86de) (w 0x31861828682944b 0x17d2631c21b04cd 0xfdc2624c659436 0x32e065807e98cf))) (q (q (w 0x77602e81dd008d 0x44a06cc0d900fd 0x566226844902b2 0x11361f18303069d) (w 0xabe157825b05a5 0x172a634c3330875 0x129c23c4c6b8482 0x18a432186e91146)) (q (w 0x13845b4813b042a 0x272c2a389ad0b0a 0x1ba60a2818088f3 0x2f0619f83ef1781) (w 0x16f626485bd098d 0x243a629c16718a5 0x143c27f490f8a22 0x4c1c3820698db))))) (q (q (q (q (w 0xf4c175838c870f 0x1364123820498df 0x1b1a638c5370a76 0x1740058009001a) (w 0x14dc124820498e7 0x285c2764c758a7a 0x124c03646118c22 0x2a4263bc05d091e)) (q (w 0x27406f4a9182e2 0x140462284fe98f3 0x2bea622c05d0506 0x14e257dc05d001a) (w 0x1b9263dc05d115a 0x19c263ec4d309aa 0x186c4ae46598cb2 0x13341d683f698ff))) (q (q (w 0x3457c43ad8992 0x8a40d04af980ba 0x1224242806c9903 0xe4281448580ba) (w 0x297c004800d0016 0xcd4281448980ba 0x1daa641c5090b26 0x1dae151829d02d2)) (q (w 0x22b23c9c05d0f25 0x17445b48ad80ba 0x1b602e806c916f 0x122470c05d11c1) (w 0x174023404980ba 0x230e02e88c2808f 0x158a462c05d1189 0x174463456380ba)))) (q (q (q (w 0x237e02e88de918f 0x15a246ec05d11b9 0x17424a456980ba 0x298602e8a60892b) (w 0x324d1c05d1345 0x174004400d80ba 0x2e02e800a8013 0x266a52dc05d14b5)) (q (w 0x17453c499b80ba 0x1e6e02e879a94f3 0xf3a164c05d0591 0x17454743cf80ba) (w 0x2a7e02e8a9e951f 0x2b52567c05d159d 0x1740014ad580ba 0x2e8e02e8ba28007))) (q (q (w 0x2f325d3c05d174d 0x2dc20f405d80ba 0x32162e988a6979b 0x14f4124858f15f5) (w 0x13643724c878a6e 0x22643cc8709ae 0x19a2644c58f0b22 0x7dc14e4c8b8aea)) (q (w 0x30e610c8c38991b 0x238a647c4a11479 0x2e9a471c9cb0a8e 0x324643b8ba78c32) (w 0x23ac29488730a8e 0x1d24101887103da 0x324e1fc83ff07fa 0x1df420584790c1d)))))) (q (q (q (q (q (w 0x21442c187e30f6a 0x15d443984ff0a12 0x80c438857f10de 0xffc1fe87490312) (w 0x32442e9857107f2 0x2594649857510e6 0x2484394870b1292 0x80c43885db0e4e)) (q (w 0xfe41ff83fd0e92 0x324e17b84249923 0x21c42a08a4f0a71 0x14e264ac9cb0bee) (w 0x19022dec5d30b7a 0x111c326852b041a 0x151c4d6858508e2 0x127c25385bd10e2))) (q (q (w 0x24e4307812d0ae2 0x5a40958bc70c1a 0xa9c3b582a3053a 0x174c5d38877192a) (w 0x1f8c3da877d07fe 0x2484394870b1292 0x21b464885db0e4e 0xb32106c3f907f6)) (q (w 0x31bc28289f1037a 0x15dc438886f11da 0x183403485710aea 0xa8c14e81690256) (w 0xffc1fe87490ba6 0x14ae1fc887307f6 0x1e4c11683a90add 0x16f62e988ed0a72)))) (q (q (q (w 0x8cc451866f0415 0x14a425384a50b56 0x8ce2a189ef0aea 0x8cc4388a4f0b79) (w 0x324410688730a56 0xfec43687e30f6a 0xfe41ff83fd0e92 0x1cbc39087290e16)) (q (w 0x8362ed87271242 0xae4119c2b700d9 0x17062e084c88a57 0x8361fc820d1081) (w 0x14020ffc1ff0015 0x21c2337c4ff155e 0x18bc4de476b8a86 0xa2c2f6462f8afe))) (q (q (w 0x2c0a5e3c519155f 0x26a41098237026a 0x1d345fd82d51152 0x84e15686a50e7e) (w 0x117c08f838300d9 0x2c0e1fd89a5046f 0x8ba11bc23708c1 0x8ba2e1c5c30b72)) (q (w 0xe242e1826b0ace 0x224043806d0256 0x32560db82829923 0x2faa59acbd91669) (w 0x98c2e54beb8b0a 0xf341a04c978b22 0x178c4b080ee9933 0x134c01a4961807a))))) (q (q (q (q (w 0xfdc2634c9b89aa 0x110a0a7c147029e 0x122457084f10ba6 0x240058748993b) (w 0x51c0c04c9f801a 0xcfc00480389943 0xe2c63a4ca3867a 0x164c2ca8c50994b)) (q (w 0x16642cb8c50994f 0x5c4127800a9953 0x9042e64cab87ba 0xb0c1628c9c995b) (w 0xb52530c33f14c2 0xcf401c4caf855a 0x32ce1c585369963 0x2f265ac4bf0839))) (q (q (w 0x2e1265bc421029a 0xa525c2ca470a86 0x11b44504cb9819a 0x32ee49988aa9143) (w 0x32f62c7859118a1 0xfec58f892d08c9 0xeac1d884ce997f 0x16062c084ec9983)) (q (w 0x13b261fc407187d 0x11b443c48b39166 0x2840714cc39112 0x59c15240e382ce) (w 0x84457e4cc582da 0x17dc2fa83e30276 0x1b9a108c5ab0b52 0x1d9c2bb857516ee)))) (q (q (q (w 0x1d9e1fd831487c7 0x14642ea81871921 0xa5c08f86090c3a 0x3c3b384610536) (w 0xf7a0c3c37b0026 0xc5418983ab06b2 0x13123b3c45f07f6 0x13dc0c74cc786be)) (q (w 0x332e1fd85d49993 0x333623182970c11 0xdec667c52b0c11 0x2d044334cd1999a) (w 0x2d044474cd390ca 0x12c422f4cd59126 0x336630e84c499af 0x4c18a83ab19a2))) (q (q (w 0x261426f4cd18962 0x175266ec60f19b7 0x1edc66e4cdf89aa 0x338624f8cd5093e) (w 0xfec17b8be508be 0x334458f82970c12 0x208c5e5889099c7 0xc440c384c499cb)) (q (w 0x338c1bd845b0796 0x61e0098cd1163e 0x33465f2859b07bd 0x3342671cb871105) (w 0xeac1ac850d0962 0x4c18a82bf0626 0x9ac1174ce7830e 0x1b428c89f30112)))))))) (q (q (q (q (q (q (q (w 0x4c22f837b0622 0x2c7c14b811f0536 0x12c40c38ce707f6 0x9ae0cb891a830f) (w 0xeac3b385b50989 0x4c0c382bf062a 0x2bdc44647678962 0x26fc4c287ba93e7)) (q (w 0x26164468887112a 0x32440c88af79236 0xc442848517098a 0x117c1bd83890796) (w 0xfec009800f05ee 0xa5c304811f0536 0xdee0c38767163e 0x176444687bb1129))) (q (q (w 0x182417b8be50797 0x183c3a68a2b0e56 0xa5c1bd83d5093e 0x20821bdc767163e) (w 0x324627187bb032e 0x21dc44789dd1111 0x28ac50a8c9110ba 0x1454289860f0e9a)) (q (w 0x28ac6484ce78a0e 0x339a675ca3f19d3 0x2f9458f82970c12 0xfec22f84b9093e) (w 0xdec2898311074a 0x1d9c0c3801305ee 0x219c4dd880c830f 0x42c0a280be86f7)))) (q (q (q (w 0x272444747678212 0x33b64b28c9099cf 0x224a677c7b709bd 0x33be6778ce799ce) (w 0x4fc0944cf192ca 0x33d65bf884899e7 0x33de04380890595 0x91c0c74187830e)) (q (w 0x118a67cc00b12e6 0x33e467dc17102d2 0x33f648486f299f3 0x118c24f89810c1d) (w 0x33e40c8800f0252 0xc5415f8cfb00d2 0x26060c3801305ee 0x33e612782470a71))) (q (q (w 0xafc0348b1708bd 0x3c4c085d3062a 0x338c44249818026 0x2dfc4df888a962f) (w 0x2c5e58b881e99c7 0x138c379892119c6 0x223c4e0888899c7 0x138c67186f31383)) (q (w 0x64457b85190a26 0x25cc127818f13e2 0x49414d85d30016 0x2f94666846308be) (w 0x20945c3888c95ef 0x1d3439585d91122 0x142428685110c1e 0x283c4c24ce3893e))))) (q (q (q (q (w 0x1192680cbe519ff 0x340e2e98609052e 0x6443ae85db1071 0x25cc6808d03031e) (w 0x5c400582c303fa 0x223c2a188928ebb 0x28ac6774d018f6e 0x34163078cef8e9a)) (q (w 0x1fca683cb871125 0x14642898ce11a06 0x25cc0fe8ce30eba 0xd6457b81710016) (w 0xafc189806b17ca 0x61c00982f7062a 0x7f40c7475d9302 0x107a4c0c24b0fe7))) (q (q (w 0xfec0078cbf19e6 0x33e257bc0850eba 0x2bde57b8ce189b2 0x338e0b881691349) (w 0x1d746718af70015 0xfec66f4af7830e 0x24344c24cf98eba 0x117c24f82f719f2)) (q (w 0x18241fd8187125a 0x2bdc3ae8cbf052e 0x33ae675883a99f3 0x33e467585151a09) (w 0x117c24f82c305ee 0xa5c30483fb125a 0x1d74671800b197e 0x2c6708af7030e)))) (q (q (q (w 0x61e0c3875d19c6 0x1d761ac82e50625 0x2bde1af83ab062d 0xc4c18b80110f2d) (w 0x33ae5bf889099c3 0x20267cc7b70bed 0x33fa681c4070812 0x338417b85090a26)) (q (w 0x33c43944d09810a 0xba42ea4cf18bb2 0x127c17b8d049a17 0x340c15f845f1a0b) (w 0x33ce04f8cf29a1b 0x119422f8d091a19 0x342615f81871a06 0x343644689c91121))) (q (q (w 0x1d34515872b0bb2 0x2bdc17b89e30c1e 0x117c24f8241049e 0xafc0c38d031a12) (w 0x2943b9860893c7 0x21467089e30a1a 0x61c68184651a12 0x1e5c18a40a5857e)) (q (w 0x20a3b9c00d0012 0xb2a3cbc4070812 0x29605282bf19f6 0x183c3a6872b0795) (w 0x342c04043cb99fa 0x61c6818465024e 0x1eea4f1c0a5057e 0x1c9438b85d911aa)))))) (q (q (q (q (q (w 0x1f422f84070e6a 0xf2a46ac2bf05ee 0xbdc46a83cb893e 0x1c5c3c3801491ab) (w 0x2d0400a4ce18e4a 0x340048cfd8e2e 0x101c6854d098962 0x235428983131a17)) (q (w 0x1cd2687c187014a 0x117c20383131776 0x525ddc2bf00fa 0x34145dd4d118012) (w 0x2940c388d51a1e 0x34225ddc9d111ab 0x2eec666849f19f6 0x23544f1818705ee))) (q (q (w 0x2ee2052c0a5057e 0x15fc44448d5855a 0x28407049e3911e 0x2eee17283409773) (w 0x338c65f8cf31695 0xd645dd4ccd814a 0x36c19c803886b3 0x2eee21e8a4918a2)) (q (w 0x1c5c66ec54719b9 0xb9c0414d059892 0x346824d09925a 0x127c17b82c30962) (w 0x2041748cca9a0b 0x18246718d05059a 0x49c684845f052e 0xfec6668187197e)))) (q (q (q (w 0x55c3b240a5814a 0xc8c50b89da82af 0x8bc0364765937e 0x2b82666c0b9057a) (w 0x10245ff4d058b3e 0x343e00483d517ff 0x342603e8d0908bd 0x31c2689ca17137d)) (q (w 0x31d2551c24f1546 0x119418a85d300d6 0x1dce15f8773001a 0xf74603806b18e1) (w 0x1dcc3cb845f0f9e 0x1dce15f8cfb1546 0x1f3e44a8ceb110d 0x3332638c90d1095))) (q (q (w 0x14640cf81650c2e 0x2e44d2849f18e2 0xd7c5e6841f19e6 0x227459183830102) (w 0x93c12382411546 0x2943b98ce307f6 0x33cc20f4aa3830e 0x2f361fd84611647)) (q (w 0xb2a666c90d15f1 0x61c052877319c6 0x102423042cb9546 0x14f23b9c16900fe) (w 0x117c23185d30536 0x93c44e80809547 0x174c14d8464913b 0x1682675c5370a76))))) (q (q (q (q (w 0x2f2468ac5130a1a 0x3424f83130106 0x2a8c44e8ceb07ba 0x61c15f8cfb17fe) (w 0x52551c2cb014a 0x138c2a681910b86 0x241c57c4b899712 0x20404185711a2a)) (q (w 0x2e7448b8b889a2f 0x2dfc00a851315f2 0x345c29c84d117de 0xa5c59286091892) (w 0x117c040808303f6 0x30fc03e8b03134a 0xb2c052818705ee 0x2e265518ce307f6))) (q (q (w 0x20da68bc90d1071 0x1d2c4a485f70a9a 0x144c41d860f1a33 0x2e403682b71a2e) (w 0x2c9415182a7083e 0x227467581270706 0x61c12782470586 0x2a8c1fd82cb014a)) (q (w 0x327a44ecb89093e 0x1d3450a86570f8e 0x1bc42688bef0c26 0xf7414d800d0a7a) (w 0x2c9467584650ae2 0x338c687849f07f6 0x20c24f8ccc8c27 0x545bf8bee99d7)))) (q (q (q (w 0x1cd467585130a1a 0x61c309830b0106 0x2e2444e8d0f014a 0x2965518ce30596) (w 0xae414b8b1b00d9 0xfec0528609056e 0x339a052c2cb1546 0x61e4b289490bea)) (q (w 0xb2e43589351129 0x2222309cd01134d 0x184c4498ce70da6 0x103c43446d38a1a) (w 0x233436c872f0bb2 0x3074448489d8df6 0x34040c34aa3912a 0x2c6e48b84de830f))) (q (q (w 0x2025c4c24f1959 0x24d441f4c1d831e 0x22245408892995b 0x2a06447885d10ee) (w 0x119a671c48300d9 0xe242d04d178536 0x29268dc5390a7a 0x33b43944d1d91e2)) (q (w 0x11f468e4ced8bb2 0x145c18840a5814a 0x347e0fd853c9a3b 0x16ac44989ad1115) (w 0x23344b287410e3a 0x342c0524d2189be 0x227449a8d0c814b 0x219c4e488649a1b))))))) (q (q (q (q (q (q (w 0x2fe244ec89d1a1a 0x144c18849c98586 0xec423e831497f3 0x348e25883de9a1b) (w 0x3496442857f1115 0x34942bb85751105 0x349e4d688469a4b 0x117c5e680871259)) (q (w 0x34ae00481289a53 0x117a696c48711e1 0x34be59283110762 0x34a622f8d29057d) (w 0x26fc4474d319a1a 0x297c1434d339112 0x225254fc009153e 0xf2a66ec88d19ba))) (q (q (w 0x18221e5cd3105ee 0x34b41888d3194ba 0x5ac6794d358796 0x2b3665f8acd1a6f) (w 0x1a43df85091425 0x2b3418a82bf08ca 0xf2c6968d291a6a 0x34e60cb88129a6b)) (q (w 0x34ee2318b8d0251 0x9fc01a81b918a1 0x33fc69d4d3d8502 0xafc28489d100d2) (w 0x23c418a831315ee 0xbdc69a83fb0812 0x2e414a8d3c93a3 0x1a418a841f0176)))) (q (q (q (w 0x34d656b807e99ff 0x11845e6859d013e 0x14ec57382869a7f 0x5ac3df8c531912) (w 0x1a4035845f08ca 0x28220b5c315057e 0x1efe59285210b1a 0x282622f8d3708c9)) (q (w 0x175406d84d90069 0x2026a0c43f15cf 0x81603682050172 0x7fc10281f518e5) (w 0x322466642058a72 0x4041404ccd8b22 0x170c267816501ea 0x14d467f819f00da))) (q (q (w 0x333410282bd09b2 0xc3c1af8bcd093e 0x5ac20f8a090712 0x8164e887bf014a) (w 0x331a2e1c4b31a7d 0x170c2da8ccd8966 0x5ac187841f040a 0x20a44e887bf014a)) (q (w 0x9fc65c803482d7 0x34d40364205850e 0x269208cc1190246 0xe0c08c85c38966) (w 0x282420f4cb9961a 0x347428b83a50626 0x14e20b5cd0d02d6 0x1f1a67fc4d903fe))))) (q (q (q (q (w 0x7fa3e3c43f013a 0x1ecc63a858f199a 0xafc03585370a7a 0xfec47883150626) (w 0x5ae4e8816b0ba6 0x27440b58d2d1865 0x27461eb892c82d7 0x33366928cdb0c15)) (q (w 0x331a66dcb7f106d 0xa245dc4cc78c3a 0x2a7c0d9827f050e 0x1cac2ec8cdc953f) (w 0x27c42b8860b0e9a 0x12cc2588d051a06 0x174c28e8d3b093e 0x127c6664bb98812))) (q (q (w 0x1a45dc85111a76 0xc4c57b82bf0eba 0xfec20488f1062a 0x5ac17b8d010796) (w 0x2ee604285a08797 0x333604285a10231 0x204266ec19b031d 0x5269ac86b1376)) (q (w 0x24624800b1466 0x2c3bb4917922e 0x1dde0048c4917de 0x5ac6868cc71a5d) (w 0x14e412285049467 0x33aa663c4d10b32 0xd6466380090016 0xf2c51984af0962)))) (q (q (q (w 0x14dc124853c99d7 0x33ac50787ce9a7f 0x2e32519c16b1466 0x12cc697846106be) (w 0x118a519cd0d1466 0x33ae09481ff07ba 0x31d467584b31a75 0x1a403585370a7a)) (q (w 0x23c418a8af7057e 0x28cc2e983fb0812 0x1e1c43243cb8796 0x31d669883149467) (w 0xf2c6968d29159a 0x33ae04e8034959b 0xafc22f849f18e1 0x31ca638c3cb1a5a))) (q (q (w 0x12c42578359198e 0x34b46388acd179a 0x25ac42543598796 0x30d44144cc78ae2) (w 0x14746638cff19d6 0x127c2588b4b06b2 0x2945668c71179a 0x5ae1e58d2d02d6)) (q (w 0xd7c2598b8d08c1 0x34b40b58b0d164a 0x27c43c5416b8796 0x34b463a435995c2) (w 0x5ae1e5816b07f6 0xf2e4a781391269 0x340a566c0af129d 0x6e41434b8d9532)))))) (q (q (q (q (q (w 0x30d661e881e979b 0xa1c52f8bcd006d 0x310c60e85a0979b 0xe2466b4c1d8a72) (w 0x12cc6668460987b 0x7fc60e4c71987a 0x308e1c48c2298eb 0x132a663c0bb083d)) (q (w 0x57c666c5b50b6e 0x46625989a50232 0x335e0b7816708c5 0x2f32050c0a10069) (w 0xf641a14d298812 0x34ee09a82da9a63 0x3de13f80f7050d 0x350e20084af08bd))) (q (q (w 0x31426a2c93510d5 0xa340b24d4781a2 0x21c6794d498bca 0x282465f892d1a97) (w 0x102469e4d4d87f6 0x314c23184650962 0x20a46a4828119ae 0xafc57b88f1014a)) (q (w 0x23c60b5831500d2 0x35245838ceb17d1 0x31c461e87771052 0x2d2c68683fb014a) (w 0x1464478830f06be 0x2d2c6868d4d02d6 0x2c1c4144c7191e2 0x12c425987770102)))) (q (q (q (w 0x51426784c70bca 0x34340528c710172 0x5ac1af88f11696 0x28265928a0886bf) (w 0x2d2c68683fb06be 0x144c504435f91e2 0x2d2c68683fb06be 0x9fa1afc16b11e2)) (q (w 0x14345044c71837e 0xfec6868b4b06be 0x1dda1afc16b11e2 0x23c6040808300fe) (w 0x2e1266bccd701c1 0x34b45ba4d4d8aea 0x16820b5c16b06be 0x20c1afc5371a7e))) (q (q (w 0x2e346824d2d97ca 0x1fcc0054b8d86b2 0x353e2ba88368fe7 0x354609284b308c5) (w 0x245a6a9c07b1181 0x1c94040808300fe 0x2c0dc87f2922f 0x275e4eb87ba9aab)) (q (w 0xa946abc1890a09 0x21c04281250b3e 0x6b43f94d5989aa 0x127c5a04d5b8016) (w 0x357638b8d09002a 0x356a6afc2030549 0xab45424d5b8ba6 0x13142da8d22950b))))) (q (q (q (q (w 0xa7c53f84590fe6 0x118a6b0cd510ba6 0x13d41ee818f0532 0xa6466444f58ba6) (w 0x13d42e9846307be 0x33262ba889289eb 0x204041807f1a09 0x2e342588cd89ac7)) (q (w 0x10242e98d631ab2 0x17642a68ad299b3 0x1c9439a80150dca 0x29417b8cd917ca) (w 0xafc57b840902d6 0x14440d185090eba 0xfec18a806b0626 0x2e3425884f495a7))) (q (q (w 0x354420485d31ac6 0xdc1028bce89eb 0x2b4c30484f517ca 0x29428485110346) (w 0x2bdc189840902d6 0xc54035875d057e 0x75c128420587f6 0x1ddc6ad81fd035a)) (q (w 0x34b42cd8d511a46 0x5ac052851d11e2 0xafc57b84090ba6 0x13d610283fb0eba) (w 0x2b4e392826b0dc9 0x145c2048b8d85ee 0x35825e7c3fb0626 0x65c4134cd98582)))) (q (q (q (w 0x2bdc66c8bce9ab3 0x68c034875d057e 0xc5403583130a2e 0x2940b584f507f6) (w 0x75c0e9825089eb 0x348c6ad800b0eae 0xbdc670859b1aa2 0xafc57b8409014a)) (q (w 0x14740b583fb0eba 0x10242e98d2d040a 0x5ac10283fb057e 0x75e0b584f5174e) (w 0x1fca102c50d0625 0xa7c53f845919a2 0xb0414f81250ba6 0x10240b580a511e2))) (q (q (w 0x1a43ae82bf15ee 0xc4c28c81a30a26 0x75c102831500d6 0x75e0eb8b7507f6) (w 0x2a27ac1f7031d 0x13543f9875d8376 0x127c67e84b1179f 0x2ffc586845f0346)) (q (w 0xc4c15f806b0a22 0x75c0b582f7062a 0x334617b8d5c8627 0x33661ec83dd0a09) (w 0x1d7e4f785750ebd 0x32fc0938cdf19a1 0xc4e0eb816b0626 0x2c945ff8cdf1719)))))))))) (q (q (q (q (w 0x5ac18985090a16 0x75c2ea431383ae 0x1c92189c31309a2 0xadc3044b8d922a) (w 0x75c0b5823719a3 0x142428587be99c3 0x33f609282a48f7f 0x11841d2811f00d9)) (q (w 0x2ae438b4d5d88be 0x29945ff87250dce 0x75c0b58d09093e 0x275c44a4ab98626) (w 0x1e1c40549d7911a 0x24a41bd8a331376 0x41c41c85db0e52 0xbdc678437b81c6))) (q (q (w 0x7dc14e82b70f9e 0x34943054a339aba 0x358639c892119e3 0xa740fe84b10015) (w 0x358467c82a71acb 0x335624f82f719aa 0x77c3b3818106f5 0x2a7c0d680e304a2)) (q (w 0x2fc25884af0016 0x76c0c740e3801e 0x38a0efc1af04fe 0xd842cd851d05ee) (w 0xadc036830f0532 0x47c28d8b0d19aa 0x2ae45198a6508ca 0x5ac0eb80a50626)))) (q (q (q (w 0x29945868cd50c12 0x2ae40eb80a51466 0x2392071c31302d6 0x223444a88870afe) (w 0x28ce6ac84e286f7 0x176c39489651922 0xa7415b837b19ab 0x357428b836f03ee)) (q (w 0x29417b8d2f08be 0xc4c0b58ab903ae 0x33544eb437b81c6 0x1fca66ac2f7054e) (w 0x29fc0ce818d0962 0x2ae40528cd5053a 0x75c1bd8a65161a 0x47c160419d82d6))) (q (q (w 0xdec532846519ab 0x3474035816b03ae 0x2946b280e3033a 0xdec5328b0d1572) (w 0x5ac5d381d702d6 0x2a6400540e381c6 0x8a456984d914b6 0x29417b829d00fa)) (w 0x1184092845f0712 0x5ac0eb823703f6 0x19d81c6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222655533858820),(1,1153060607526346949),(2,1153058409979240617),(3,46734143463449),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,13209201878893743906852),(16,1720437187243892823),(17,3136257261247756632070),(18,981870491076845714),(19,8892402627248079167657),(20,106663500726279),(25,106663500726409),(26,106663500767378),(27,106663836401810),(28,109414427410578),(31,145138219417609),(32,145140366901257),(33,145140367032329),(35,11275534473),(36,13423018121),(37,13423149193),(45,15089778950057228369924),(46,130306960498860),(47,64684320570944889677881480),(48,1657386792527724585),(49,1540287703517159497),(50,117658147291287),(54,13691617436),(59,14942214005766452543494),(60,15168397507),(61,25636429871),(62,999920078253678739),(63,106663500832914),(64,106664373272722),(65,113812473921682),(69,28186746988),(74,1153060609002922204),(75,126457461932231),(76,16107577515),(77,62129789829161),(80,106663500800151),(82,1062977619862528191),(85,1387177407123005465),(89,1243039678521868309),(94,85772108734610),(95,116558702747794),(96,116558702772373),(99,152834129723415),(100,152837887868951),(101,873787398823288983),(108,968380583385489559),(111,819742003801809042),(112,963857191877664914),(113,614089594743031565641498271938),(118,153933574250518),(123,855784545655660693),(130,9187518980837935972488),(134,227056735207503),(140,40047780603589298976122318456540905631),(153,21475229725),(155,186922681475101),(166,117112082825373),(167,72543740459100164370964637),(171,18791727109),(172,12766416964685570588700),(174,15827729771202034745366),(178,1153042464845824152),(181,8707912661913830965434),(189,1297054836638056472),(192,88521290514584),(195,15385719596536962973764),(202,195721458720809),(206,5030621959832277302461874939904168),(207,11275640994),(208,11544076450),(209,11544101029),(212,161631296618535),(213,161635054764071),(224,819750800968704162),(225,1035923583082487970),(226,1035927981128999074),(227,1035927981531652258),(229,208915598770221),(230,162730472685576),(234,614090803816416128958354473145),(235,71335220530913798665052354),(238,101716705083529),(239,70428267776658012068192419),(255,1058459173606678686),(258,9187528014428355731650),(261,19998842923),(262,117112149319766),(263,21475205157),(264,517290344743213578749265218848968608448516),(265,1891580564046135300),(267,195717969240100),(270,1071985919098699949),(281,1139522868595875996),(283,71032583247640519694049452),(284,163830185680935),(303,11216124826914795126824),(307,97318457409704),(308,131953275027628),(309,8120729641),(343,175930249977901),(350,16912982202),(351,14228742341),(355,12819316918),(356,9445872498505571590354),(357,9298276022413756694596),(363,8892402629997261037744),(369,1878041731241902147),(376,70730351792736862132076698),(378,71032730817084561135534275),(381,21476286524),(388,11953868503918762827842),(392,112163609419970),(393,614089594706129070294824427714),(394,116561924366530),(395,116561924391109),(399,62128246087753),(404,12027664488512367419458),(405,12027736546106405347394),(406,12027736550504854519879),(416,963883583378350274),(417,1035941177416278210),(418,1035945575462789314),(419,1035945575865450695),(420,117269973957713831009583108),(422,89463499352823209046384676),(428,589329282504779927391449628818),(431,72544257098552912828285130),(435,8892402629997261094961),(442,12175256455500821782597),(451,7637866384454172639403),(458,1558297154224234522),(470,9445813951709476094112),(478,1657386792527847503),(479,25636249679),(483,188023938146383),(484,188022327074841),(485,66526158290973),(487,9445872513350320693400),(497,873787397950546031),(498,1513254010252525640),(499,1513271052884099148),(507,1080978823360118984),(532,227055460081734),(533,1387155418501120025),(536,1896067126008528918),(550,1477242805352472646),(551,15772303523),(572,4237626170582752859816957661474766544542154756),(578,121510733455532),(580,8781695141206715383966),(586,16980353196),(593,1540281106178498585),(598,235235811468354868127023104006),(634,8338770589565932830883),(661,139101912670395),(689,139104396091548),(691,138554573168874),(692,8781708649255744790698),(694,138554371817629),(697,13355951675504417628234),(704,1612347497383321638),(717,131957436268774),(718,112161730027669),(734,594283158614169680468738654371),(736,8892380104301737549984),(737,990912328840241306),(752,68727597785148),(765,1711436585461579836),(776,60480052510758),(777,9298240005711432745028),(783,213859440836612),(784,27985420396),(785,216058464092164),(786,3252519),(787,218257487347716),(788,14794631044877875544068),(789,15089787958356128956422),(790,27985420380),(791,58830785069094),(792,75263528310740760795472018),(793,186922681573401),(794,3547457),(795,50583239729188),(798,3252489),(799,3318025),(800,14315015698961427202052),(801,14499483139698522718212),(802,14610163604140780027908),(803,14794640053176776130566),(804,14942204997467551956996),(805,3383643),(806,14351918195407746891782),(807,208915598811196),(808,14610172612439680614406),(809,3416411),(810,3186983),(811,1612349146651091017),(812,2367765),(813,3252501),(815,130307363242181),(816,3252503),(818,1062978720179380399),(819,3449113),(820,2924654),(821,3514649),(822,3219739),(823,70126220951341722899071142),(826,3219787),(828,27716673615),(832,3449129),(833,495455339551440964),(834,3383639),(835,3547433),(836,3318091),(842,3449175),(843,210562785665094),(844,3449141),(847,3547445),(848,106663500726277),(852,25703186464),(853,106663500726289),(855,3187015),(857,3252551),(860,1896059428487610436),(861,3481929),(862,210564866211900),(864,3187019),(865,981891382267494490),(867,106665111470226),(873,5111783786803968368765074045370436),(874,3449173),(876,3514709),(878,71335294362929935181734050),(880,22884679716),(882,873790697559441448),(883,1035934577795940454),(884,88521290481813),(886,927837191354384408),(887,1612350795918532681),(888,900826588974825544),(890,128651249950725),(891,23575750718061234689802246),(892,9187518998432739565704),(895,140754200436905),(897,2941038),(898,56631157710921),(900,3383659),(901,3416427),(902,3481963),(907,1053948976305422442),(912,3481969),(913,122060489285830),(914,1116999371088609400),(917,3449209),(918,68727597793340),(922,1135013769598091388),(923,106664843034770),(925,8560329699926614810820),(926,954869784503271508),(929,209463139803156),(931,175930249445421),(932,963876983758012502),(938,27984953380),(939,1400997),(940,20669898772),(941,72846340961481333518287016),(942,1040444774828761246),(943,508966138702184496),(944,210014103592991),(945,136904701452472),(946,58830785011785),(947,7822248233706993107080),(949,1053959968133062742),(951,1040455772025438319),(953,67103500542399335240056991),(955,76171182108818195604684958),(957,210014103625815),(959,25503178877),(961,1058466323251134616),(963,66528037658692),(965,8781690634857503539346),(967,130305551278274),(969,1139541013624758459),(971,120410684907682),(972,968378385838825619),(973,1153060607526346938),(975,1080993118420090992),(977,1071984270166769859),(979,7859249834636969795720),(981,1004420374849577106),(983,15772328131),(985,9482711950605160300746),(987,131957099831405),(989,195721459228740),(991,74962293209729257149620421),(993,16980582632),(995,7933045816481526595733),(997,8892402627248079315142),(999,1135043461647220856),(1000,1004420378809008279),(1002,56523997465544899517726874),(1004,2292105426830165765949484571869188),(1006,25569361961),(1008,175928102060061),(1010,8389492777),(1011,981897980142665818),(1013,136904768413849),(1015,23958888556),(1017,68311909709049317496742046),(1019,11216124833512066236456),(1021,175929175679008),(1099,968389381894627481),(1100,8560329705973257412771),(1101,14698602646),(1102,9150666053127594803268),(1103,3121509),(1104,4612194984015260459076),(1105,14462598659850004201478),(1106,23576488659885075174834180),(1107,1040453574143393993),(1108,25502392428),(1109,25502392433),(1110,139104127639708),(1111,4169459615997910188102),(1112,66527366266918),(1113,66527836299302),(1114,23892107372),(1115,8781708649255677542556),(1116,22972025741069461821112324),(1117,210472778704255712346381533188),(1118,1062978719374139562),(1119,1612350796187099174),(1120,1582216129875072045039775274549252),(1121,130305752391836),(1122,139103053766828),(1123,1153060609002741948),(1124,208915598581789),(1125,15772475602),(1126,3481957),(1127,66526628192333),(1128,3481959),(1129,66524480307220),(1130,68727060922409),(1131,140754468577483),(1132,8744747603266966757530),(1133,1612349146651025481),(1134,132507057873052),(1135,1139543212782231701),(1136,131404995747998),(1137,563010433741979690),(1138,68726859587658),(1139,1630371791967707210),(1140,1121523314097201315),(1141,1630365194897940522),(1142,1071985917487964323),(1143,2711877),(1144,9298240003517040574610),(1145,122060220833942),(1146,195718774595620),(1147,3383655),(1148,1040432681274597526),(1149,16712081640),(1150,16712081639),(1151,968391031162069145),(1152,27716886635),(1153,3121262),(1154,124808261599429),(1155,991342),(1156,3383390),(1157,25300787287),(1158,991326),(1159,8523413693780588830886),(1160,1044962120432017571),(1161,3137879),(1162,16040009822),(1163,76171477301752772013736004),(1164,1040449725718405270),(1165,8120729636),(1166,1044962122310475815),(1167,66527836299334),(1168,3383679),(1169,3137657),(1170,8121098343),(1171,46734143463444),(1172,3416405),(1173,169880721203220),(1174,128656686538949),(1175,196268530368532),(1176,25636331551),(1177,3121273),(1178,66526628192324),(1179,122060489269402),(1180,3129423),(1181,1121496923871953046),(1182,3129567),(1183,118211393167510),(1184,140754199961769),(1185,1153058407294885893),(1186,118211594150038),(1187,22817710085),(1188,3416445),(1189,3121529),(1190,68727597662268),(1191,66526158290964),(1192,3481897),(1193,544997684701659216),(1194,9445818464107209810096),(1195,25300533280),(1196,990909030104408265),(1197,1040453574143320214),(1198,140754200436937),(1199,25636511847),(1200,4464440851152175808532),(1201,2916357),(1202,3416421),(1203,1607825203843858440),(1204,14228070405),(1205,8121073758),(1206,3416373),(1207,108206535606375260678373479),(1208,140754200436967),(1209,113262516822174),(1210,8781695141208057897161),(1211,77380144830929271837483184),(1212,8781695141208057634985),(1213,196820165517350),(1214,196820165517382),(1215,3121493),(1216,8338788611661627687075),(1217,208915598630941),(1218,9298276034515498369092),(1219,210013633888335),(1220,986392784549527699),(1221,208915598811228),(1222,828762948092846230),(1223,1035941177416278213),(1224,9445818463007429755055),(1225,77380144857964063808151721),(1226,71939646596776409353797790),(1227,77380144830941916288123055),(1228,68726859464764),(1229,72846562340430663319314588),(1230,9445872496305608679618),(1231,1085495069048692899),(1232,70126220762173494508462216),(1233,139103053717676),(1234,999920078253891738),(1235,68726725247044),(1236,25502392412),(1237,66526628192276),(1238,208915598762076),(1239,1540287703718486089),(1240,8389599340),(1241,59379332710420),(1242,195720318197833),(1243,186923151433753),(1244,1040435979809530006),(1245,186922681532441),(1246,196819762864166),(1247,25636462695),(1248,1860125200274473084),(1249,25300918375),(1250,8121049191),(1251,21475098653),(1252,579413671530262612657850040474),(1253,208915598762044),(1254,195720318197837),(1255,195720251088973),(1256,131407344656581),(1257,139104395952237),(1258,195720318132297),(1259,9298276034508115968060),(1260,9187564047075276095664),(1261,196819762864198),(1262,1612347497383649353),(1263,59379332751385),(1264,8121057316),(1265,1135035764393869423),(1266,70730351788226115544768659),(1267,140754468692156),(1268,62129789829200),(1269,8781690634857772146851),(1270,66526158331940),(1271,210014305083486),(1272,1071983718196175011),(1273,1117021365884354671),(1274,25637412974),(1275,186923151433801),(1276,1657386792662171689),(1277,68312352435422232300568732),(1278,66526292525078),(1279,23892697156),(1280,1333127614860410888),(1281,169328817545236),(1282,23891640361),(1283,128658297348243),(1284,66499000698574775524999317),(1285,107212853936277),(1286,3023169),(1287,1826937),(1288,66526628192281),(1289,128658297208979),(1290,3449191),(1291,3137895),(1292,9187446923243293974664),(1293,3121246),(1294,68725785722940),(1295,68725584355413),(1296,14832083038),(1297,66528037625950),(1298,563010433742258268),(1299,116559172567189),(1300,8781713157805590405283),(1301,3449189),(1302,3137905),(1303,25636298783),(1304,121504424468540),(1305,1603420017084301380),(1306,8389599324),(1307,1040453574143418569),(1308,23892369573),(1309,495452590168531014),(1310,495452590168531017),(1311,3440734),(1312,8120918103),(1313,121510330073178),(1314,508963389050642505),(1315,195720653922345),(1316,122060220833990),(1317,8670992143372084797594),(1318,1657393389933281360),(1319,3129583),(1320,563012082002993225),(1321,8781695141208057520291),(1322,188573156950054),(1323,89620667891861),(1324,120960709206164),(1325,8781708649255744790691),(1326,13758865594),(1327,113261375971486),(1328,571995401465830571959456817302),(1329,596758434119163686108693807280),(1330,128657827389637),(1331,131957302050973),(1332,1040435979809480854),(1333,1040435979876753577),(1334,4612194985665668546608),(1335,15168397527),(1336,1058450378654703779),(1337,210013902397534),(1338,1153058407294771353),(1339,999920077314269344),(1340,69823399079013472785457310),(1341,470473738482967483870641709094),(1342,8560226109437798326425),(1343,855787295844130979),(1344,886441239310459122617369034876),(1345,1053958868621434964),(1346,208915598811243),(1347,188022595969094),(1348,1071985919434211494),(1349,1067481766225600674),(1350,8781713157805590569165),(1351,1153060608599883932),(1352,122608164495519),(1353,93097471091390490588971032),(1354,8781690634858913194150),(1355,138552223965340),(1356,1076484567500882083),(1357,10920801280799883427865),(1358,128655075287149),(1359,64685132263725575039074459),(1360,1044957722989633672),(1361,9298276037806651048004),(1362,186923151433805),(1363,3407966),(1364,98531217817232168599478341),(1365,140754199961753),(1366,140754200355017),(1367,136904768413865),(1368,3137857),(1369,12212086874558538317828),(1370,1657386792661942313),(1371,968378385838825625),(1373,9445818464107209556049),(1374,255039224581425708654999502852),(1375,999917328870596761),(1376,999917329071923353),(1377,569483248557709473859642834972),(1378,2515296122368746694291070814126084),(1379,25636511851),(1380,1085496718383702214),(1381,186923084324941),(1382,66526158290969),(1383,1004420926081917090),(1384,195720318058537),(1385,9150458851257497043012),(1386,9445872493556225515707),(1387,1071986469458256035),(1388,1603340846676647972),(1389,1333126515751460900),(1390,19864559633),(1391,169880251342868),(1392,8781690634858308944030),(1393,1040449725517078678),(1394,8523364151435908800665),(1395,8670938104025115451543),(1396,8892402627248079429833),(1397,1477227411921223688),(1398,14124629654013445671652665942165471236),(1399,56630687948870),(1400,1153058409308299448),(1401,999919528229396633),(1402,103914050592914),(1403,128107333427397),(1404,9150512897751291936888),(1405,7600842277073078861864),(1406,230284051237417362433687814148),(1407,1080990368634101844),(1408,25502392365),(1409,71032583247640519895376044),(1410,10403119253),(1411,855785096552505507),(1412,19864559623),(1413,8781690634857772146863),(1414,990912328639266975),(1415,12101392913613734617113),(1416,15168397459),(1417,1053954476615459010),(1418,128106796474565),(1419,8855491124148501790788),(1420,2810185),(1421,8121057348),(1422,120960709206212),(1423,990912328840634522),(1424,8117526774614708150424),(1425,8117526774614037086363),(1426,13624737989),(1427,990909030104391880),(1428,72544220132995625156960456),(1429,1603343595455750185),(1430,200569863221943472370722406404),(1431,188022327394311),(1432,22951944199),(1433,140754468643004),(1434,12545263197534684782662),(1435,139102651064468),(1436,71939646596776409353871506),(1437,1603343596932210761),(1438,25636511791),(1439,202317723713553),(1440,62129588387908),(1441,8633832893362184159272),(1442,23891640325),(1443,1747441190875791432),(1444,117661368910023),(1445,14698586260),(1446,112163609436357),(1447,8597151129380618559636),(1448,113261912899742),(1449,130304812990620),(1450,1153060607727722682),(1451,1657393389933035568),(1452,202318529044497),(1453,1261054626585821192),(1454,139104395952316),(1455,76170850031399920573841494),(1456,85772108750997),(1457,1603402427918860396),(1458,1035950523265114309),(1459,69521462844087434034585750),(1460,195721458982985),(1461,8892389116999288766630),(1462,210013633863759),(1463,8781695141208057569449),(1464,990910129817362633),(1465,1042383294703539926719921176580),(1466,139104932954332),(1467,127008827916394),(1468,100065961246871),(1469,25703719020),(1470,7379517353343062868053),(1471,8389533799),(1472,1459212463790161989),(1473,28253716516),(1474,62129789820969),(1475,62129588174889),(1476,9445818463005819003055),(1477,1896141898235347046),(1478,9150661527534379876446),(1479,104466155413658),(1480,1067456478330593434),(1481,25569361988),(1482,1153054010523590816),(1483,70126184003807081819349128),(1484,1085495067035615368),(1485,1085494518957334697),(1486,1153054010657964233),(1487,31133049908326391034806276),(1488,28253388836),(1489,1153060609002799291),(1490,23891640365),(1491,16980517051),(1492,8855310942778535420013),(1493,210472778814936180636929540100),(1494,25692219515666819721510916),(1495,25692219515662971430813700),(1496,75264229494198190269325506),(1497,616566079173800140566827647142),(1498,25636331607),(1499,27716706391),(1500,1080995317645164703),(1501,549710365064771960312360616094),(1502,230905831325756),(1503,8560118005452407636007),(1504,1085494518219399370),(1505,1333127614860410916),(1506,140754199847065),(1507,136902688039081),(1508,1116999371088609374),(1509,8121057321),(1510,62266837902638546922160274),(1511,8523323606392395554974),(1512,3088623),(1513,1958009),(1514,8781713157805590405295),(1515,186938452254749),(1516,186922681638989),(1517,210014304919631),(1518,186931808477204),(1519,990912328840544404),(1520,1139531116543770772),(1521,1085495067035598984),(1522,1062978718233223331),(1523,1711436585125912645),(1524,8486331036854419472534),(1525,14352066847730554765318),(1526,1630365194897940554),(1527,1035941175671111782),(1528,9187564044323074261144),(1529,28186746972),(1530,115455736574465212638429190),(1531,136904701313193),(1532,9187564044324349452482),(1533,21475860528),(1534,131404458803358),(1535,990912328102273171),(1536,21542969436),(1537,1612349146651156559),(1538,1058450378587496602),(1539,124808798503109),(1540,8781695141206178521257),(1541,1531292598890307604),(1542,1711436583985127484),(1543,101561870416186148748034056),(1544,175925887361063),(1545,1044948926493917320),(1546,69520245214843587771252886),(1547,563012083211141161),(1548,1711436585126027349),(1549,9445732879216380444824),(1550,326710289236912357531213850573547314069650),(1551,131954214576300),(1552,25635856415),(1553,71335294344912241560273103),(1554,195718774595625),(1555,195721459228708),(1556,23891632173),(1557,136905372795064),(1558,8892393622247847977167),(1559,986391685037899923),(1560,188022595969046),(1561,139104396075228),(1562,96722551828111107021045792),(1563,11807055738833701036141),(1564,21475729453),(1565,1035952722691031239),(1566,1058466873409683663),(1567,1058467972988494019),(1568,999917328870596767),(1569,131405465313438),(1570,70126220951329077441519782),(1571,8560244123836442230920),(1572,1135020367473262716),(1573,5050889501158213557734320394002586),(1574,138551150084245),(1575,855785096552505513),(1576,113261375897751),(1577,102265051635863),(1578,12483624997),(1579,1053963822665654466),(1580,4058770141606545268804),(1581,4058770141606545367113),(1582,1004412131129745566),(1583,1630414673927848043),(1584,4058770141606411051078),(1585,97318457401512),(1586,68726725263452),(1587,77380107892411725147373768),(1588,999917328870793417),(1589,72846562344937562891083951),(1590,9187550532427431878822),(1591,119860459299015),(1592,1040435979876753583),(1593,113262181335198),(1594,326710289236912357531213850570248712077458),(1595,14832804012),(1596,819742003801809045),(1597,9335124487216131555484),(1598,1040456319767822376),(1599,16712081609),(1600,12684927138),(1601,1085494517682479270),(1602,1040456323392266441),(1603,596758434229790089760484769832),(1604,1085498917607686291),(1605,23958790251),(1606,855787295844180131),(1607,495452589967204425),(1608,1603410121479659588),(1609,120960574455877),(1610,1040432681274646678),(1611,72846488553457668425375913),(1612,963885232645791938),(1613,127008827957394),(1614,589329282357246511595123884182),(1615,963883581633183830),(1616,103914654646424),(1617,8523364145386782736542),(1618,584378731273516566066379456674),(1619,1085498917339250839),(1620,1076489519061254295),(1621,131406606360739),(1622,954865383704854596),(1623,21475860512),(1624,1040449724778561682),(1625,8781713157805590667459),(1626,1157547714076623044),(1627,959382182505414802),(1628,4827797864400149716546524886352031),(1629,8389599345),(1630,1085498917607686295),(1631,8634067138824910708890),(1632,140751247286432),(1633,9298194960917522522197),(1634,102815747006615),(1635,990909030104015001),(1636,1135039055815106667),(1637,15168397525),(1638,8892407131946950033568),(1639,1139540462862434491),(1640,1139540462862295213),(1641,8855491114247930937412),(1642,9298145405384407744667),(1643,66499000716590270525923474),(1644,1040455773703495846),(1645,131953610170471),(1646,8338707537522083545251),(1647,15503868067),(1648,5132034008455404401766297880797378),(1649,121510733381804),(1650,1117024660258422892),(1651,13135216819544397938756),(1652,1896144097258741828),(1653,106663500767381),(1654,1053934680171028548),(1655,1725017211856044100),(1656,1720507014756221022),(1657,102265185853589),(1658,131953878605927),(1659,13893099706),(1660,1711499815500619836),(1661,990912328102305951),(1662,986392784549527711),(1663,8781713157804248031390),(1664,138554573144173),(1665,120410684645538),(1666,72544183293560019114901662),(1667,9298239945237085061161),(1668,579423041886100376784526074018),(1669,14698455235),(1670,121510733324482),(1671,67405731997299143102152851),(1672,72543150109230114912059504),(1673,24092958823),(1674,9187555037125228961966),(1675,67103463608383189221335211),(1676,1725010610893070396),(1677,594282554151345461890183970986),(1678,8892380094404589273257),(1679,8707921672961711890605),(1680,623994323982580218134524362800),(1681,8781636581767243186374),(1682,131957100691567),(1683,1711496513744511068),(1684,542281515644913593256714158230),(1685,7600896323567142273179),(1686,4868362683607822023795042583797906),(1688,1035950523265114306),(1689,1720513611825987708),(1690,12544920993787026571332),(1691,122608030015637),(1692,12215189541),(1693,1441203012076175389),(1694,62266837902639098355761298),(1695,1062978719843958959),(1696,8670938104025383977143),(1697,120960977658058),(1698,9298113844448458408004),(1699,927842140230459543),(1700,75264229444655294423949468),(1701,113811936993429),(1702,7584178217),(1703,131953610055787),(1704,990912328102273183),(1705,63472726080060526395751056403349946372),(1706,68311909709058663345578142),(1707,8781690634857772048547),(1708,138549740404773),(1709,63778437885496107359035550),(1710,67103500542408131735937196),(1711,1058450378587398298),(1713,72544183293560018309496978),(1714,67405694973207157117575326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2232427,get4 s2232427 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2232427 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a460e84d911e1 0xa740fd812500fa 0xe240fd819d1a3a 0x118411b8ce1074a) (w 0x75c0b580a508be 0x29a0cec0e30626 0xa6429e437b82de 0x2e3429b4ab988ca)) (q (w 0x288c00a4b8d97fe 0x343a511c7250dce 0x1b40a58a2306f6 0x127c15281fb0402) (w 0xdee55c845b1abe 0x2e34511c45b053d 0x38c0b580a5093e 0x9ac3924b8d833a))) (q (q (w 0x2a4429a8127190e 0xbdc5c6829d053e 0x674071816b014a 0xe945ff8bc884d7) (w 0x294538826b1a3a 0x67424f80e302d6 0x2b4c65c8d0e84d7 0x116c15282010a66)) (q (w 0xbdc55c82bf1572 0x14d622d8a4a8a67 0xdc01a82870e6d 0x14ce299853517fe) (w 0x292e5f2845b1abd 0x67452581d70a65 0x9ac052816b01c6 0xa6448a853a8a67)))) (q (q (q (w 0xe945ff84650e4a 0x75c13585331a3a 0x38c0ce8a4b093e 0x672135c0a502d6) (w 0xd7c052816b1446 0x9ac07181d71846 0x2ffc48b45338626 0xbdc29985350c12)) (q (w 0x5ac071819d1496 0xdea299c26b014a 0x14ea1bdcab9074a 0x20404182990b42) (w 0xdec29a8bff08ca 0x674525826b0a66 0xc4c0eb816b014a 0xa1c5a840e381c6))) (q (q (w 0xdc0eb8b0d014a 0x2ffc0418081006a 0x38c0b58513164a 0x2940b58a71033b) (w 0x2ffc46588f084d7 0x5ac53881d71446 0x2c92135c26b014a 0x7ec14e43139a2a)) (q (w 0x294304826b046e 0x1752135c1d702d6 0x2940b581d70a6a 0x14ce26888f086f7) (w 0x75c1bd8bff1572 0x9ac052816b1496 0x2940b58a4b033a 0x14e20cec0e316ea))))) (q (q (q (q (w 0xe2404083130a66 0x31d2189c3a517f2 0x5ac18984d9179e 0x8a41d28bf90712) (w 0x8dc67081250532 0x67403e845f08c2 0x38c0eb816b04d6 0x9ae26d85d4833b)) (q (w 0x6342ea42998a0e 0x842189c299053a 0x1bc420587410e3a 0x143410288cd12ca) (w 0x15d42a288f109be 0x1a843558735002a 0x2ffc17b84450e2e 0xc4c6b2820594ca))) (q (q (w 0x3572108ca65161a 0x18241088d09191a 0x38c0eb816b014a 0xa641024211833a) (w 0x47c54b8bf8840b 0x38c1088a6508ca 0xa660ce816b03ae 0x28ac4a48cf919cd)) (q (w 0x3494305874d0e96 0x337c24f82f70532 0x8440ce82a7040a 0x8160b581d701c6) (w 0x81214cc5430ebd 0x33e2102c0e316ea 0x62c07b883b1726 0x340420f85d515ea)))) (q (q (q (w 0xe9415b8bf9057e 0x1f422f8d091aba 0x67410882a7040a 0x75c0b580a505ee) (w 0x6cc12840e381c6 0x18241868232833b 0x8160cb881883af 0x8462fc83a30bed)) (q (w 0x38a119c5c1098d 0x1c40540e39a16 0xc4e42b882110ca 0xdee25884b30019) (w 0x335a299c3dd0b3d 0x343407145c1851a 0x114469f837a922b 0x245e48a82e901c6))) (q (q (w 0x2e3a511c47d01c5 0x120c0368453014a 0x349a525c0e30762 0xb2c305874b1292) (w 0x17342b88a4b093e 0x245c23482f704c2 0x12fc48a837b1446 0xec4241806d097a)) (q (w 0x24d455144bd81c6 0x11a417b84bd19a6 0x288c48b849f01c6 0xc5a25ec0e30902) (w 0x38c1d8851308fa 0x34fc3694915897a 0x11f4174837b062e 0xec423482f71a1a)))))) (q (q (q (q (q (w 0x12f40718451093e 0x11460718481122a 0x12f640c8b8510c9 0xc5a369c513062d) (w 0xd422049158a1a 0xfbc69149178072 0x2a4622a8b8e9497 0xeb2551c5f90595)) (q (w 0x275a55cc08702c2 0xbdc1658ced055a 0x120c0368d1f08d2 0xc5c28b8c07057e) (w 0x275e51180e30762 0x1f3c68089a71a89 0x11a417b8d1f13ae 0x120c03682bf180e))) (q (q (w 0x269e07183b11446 0xd7a4ebccad1309 0x57c26689d70f66 0xbdc4d38129010e) (w 0x4457b8c0708d2 0x114424182bf08ce 0xec45118315080e 0x94c69047b381c6)) (q (w 0x1c0427681a504a2 0x34040c38d25162e 0xf7c00681f30b36 0x4940368d1f0b36) (w 0x29417b84670906 0xafc58a845108d2 0xc542038af7180e 0xc5c3d985190da6)))) (q (q (q (w 0x61e51180e30762 0x20ec69289031a4d 0x70c26685e5050a 0x21c042815f06be) (w 0x119c2418c530252 0xafc2288469014a 0x4c0088af7180e 0x14643698315080e)) (q (w 0x38c1d883170f66 0x218a052c1871446 0x12040524187926a 0x347c30940a581c6) (w 0x1424165848300da 0xbdc15f8c07062e 0x38c1d880a508d2 0x142444e42859446))) (q (q (w 0x11a423e82f7062e 0x187426642cb8762 0xb2c3df847d15ee 0x119c0a1812902be) (w 0x5ac008840705ce 0x29422880e3050a 0x119a0a1c0e30902 0x5ae203800d024a)) (q (w 0x38c1d8847d1229 0x2232071c0a50286 0x5aa0a1c88713b6 0x7dc0f980390672) (w 0xa162008467024e 0x223a165c2290581 0x1fb43e087890426 0x1e14109888885cf))))) (q (q (q (q (w 0xb9c4df87e90f7a 0x176c393872b1242 0xce62bf8a3a862b 0x338a1afc47d0839) (w 0x16445ea43df88fe 0x184e0048af888a3 0x1f43d9cb8f07bd 0xdfc03647bf824e)) (q (w 0x101c230845f023e 0x944092800a86ff 0xb0c005489d854a 0xc8c43b4915858a) (w 0x12144d249a790ba 0x275e692860c934b 0x14c623185310545 0xd441a9839907cd))) (q (q (w 0x28ee0aa80f09447 0x28ea57ac1890db9 0x1b3c511415b82b6 0x4742304a238c56) (w 0x2bd40dc8d1a823b 0x28544ed46dd8dba 0xef61de83c50e3e 0x1d3a51dc0cd0069)) (q (w 0x12cc1784af58e1a 0x15fc42342f1810e 0x26f44454af9908a 0xcbc01c49bd910a) (w 0x317c22f4b0d81b6 0x1c2c4a489ad08d2 0x2c5e0cb8c26962b 0x6025c6c3df0989)))) (q (q (q (w 0x2f260af8b93827a 0xc544e28ba71089 0x192461089c697ab 0x155c38787130c9a) (w 0x248448385871872 0x5c39986350e4e 0xe8439788d112a2 0x1ca44b284e31796)) (q (w 0x208400bc1970bb6 0x1fb43e087891106 0x169418a85f117aa 0xf045598374862b) (w 0x239c1cf82150276 0x289461387bb1396 0x1c2c4a4874d1456 0xdd2387c60b0e96))) (q (q (w 0x154c26f47138786 0x4dc2fc47bb860e 0x12ac451864308ee 0xbdc4ff80a491cf) (w 0xd7e1fd835e814b 0xeda3a3c2590e8d 0x120461949c78706 0x2ace4628236944b)) (q (w 0x1cac3d887df0425 0x1f7e394896512c6 0x65c4648bab09c5 0x1eec0ca89631292) (w 0x13ba5d5c72912ca 0x1f7a5eac031005e 0x1cbc4688bd51756 0x14942d28add002e))))))) (q (q (q (q (q (q (w 0x1ca44b2896312a2 0x5e39788d117aa 0x25942a98be709bd 0x1f842fc47df9292) (w 0x18d439489490562 0x11fc1db4bab8e66 0xb625f3c55b0706 0x137a5fcc091011e)) (q (w 0x16242764c1d8746 0xc520d3c1a71847 0x245a00bc5d9002e 0xccc19780db19fe) (w 0x30ce2008723087a 0x2e3217ac4d705e9 0x32f4619855d0b72 0x226e1fa889b01ba))) (q (q (w 0x228c12f815505b1 0x192432189390d26 0x1f7c4a488c91602 0x1ec39986350e52) (w 0x5562ed87271242 0x1f4c3d087690b4a 0x5e00b88271032 0x218c1838475030d)) (q (w 0x253c55489fc830f 0x8ec0e780eb01d2 0x95416c860d02f6 0x190c47386710d62) (w 0x21bc25484ab030e 0x24a43c287bd0fd2 0x1c9c490872f12a2 0x218c46487330c6a)))) (q (q (q (w 0x3a639489491602 0xd2c074889b1065 0x207c44485d9093e 0x289418a8521002e) (w 0x2bea00bc90d062a 0x38c1af40e98012 0x2d2a290c017030f 0x237424284cf028a)) (q (w 0x14842ae85b90b76 0x2c0a00bc315002e 0x227c5804315890a 0xb0c3094485832a) (w 0xc9c2754521858a 0x227c55146718b0e 0x1da618384750f76 0x2e8413a82ff1175))) (q (q (w 0x1e443b482130d32 0x21a444a87f50f92 0x65c44a82ad090a 0x296a3b4c017104a) (w 0x345c29d489b89b2 0xb0c30983890b1e 0x135c659489f858a 0x269245dc89b0e4a)) (q (w 0x16443098125171e 0x227c3df88bb0b1e 0x61c3b4489f87f6 0x182c50b81428ed3) (w 0x15fc3fa87910e1e 0x1da20a1c887111a 0x1c3e00b884b174e 0x1c3c2a087e51049))))) (q (q (q (q (w 0x212a3b4c017112a 0x23142dc80171746 0x5e3b4870f0aca 0x1aac39a81550e79) (w 0x2f9a0aac0290d42 0xc1449a456587e6 0x11a451a885d10d6 0x1364228800a8e1f)) (q (w 0x15c40d288b28ed3 0x13640cd8ad7031e 0x22f4387807d02aa 0x127c0e485a503f6) (w 0x80c5e885389167 0x1ec33c88e69177 0x1cf43a48b010fbe 0x2f5445d86ab0e6a))) (q (q (w 0x2524468892112c6 0x1cbc39389651252 0x174c20085d90e52 0xf7c61f807d046e) (w 0x127c00b85171166 0x24a4234840e9167 0x2b5a473c5d90e52 0x239c03e86e7149e)) (q (w 0x248418281fb117a 0x218c42a85d90e4e 0x1b9c2e988ba91cf 0xf7c61f807d046e) (w 0x145c45985d911ce 0x5aa459c49f002e 0x135c1c58c2d08a2 0x176c5d58afc88a3)))) (q (q (q (w 0x22ee45489a90aa6 0x1a8435587351266 0x8dc09282090ed2 0x11f449b8c3d00fa) (w 0x102c24f8451088a 0x132a3b4c8b307f6 0x47c1ef8531028e 0x21744da886a9167)) (q (w 0x11a4153853091cf 0x239c2a085f50bee 0x176439489651292 0x157446e8315023e) (w 0x5c28b87690a82 0x33c21e4769893e 0xfc1aa48e7922e 0x5c28b870e86ab))) (q (q (w 0x66c0fc822e8e1f 0x245c0aa86e6922f 0x9942d281c9057a 0xb1a0aac49f187e) (w 0x74c0ed82510506 0x32240fa82bd045e 0x30f462981231a56 0x127c0aa840908c2)) (q (w 0x1da400b826500ce 0x46459141238e1e 0x1ac23e8937187e 0x1da424f812307f6) (w 0x48e2c88cfe8233 0x329208ec4090239 0x2a0aac01309ae 0x48e26c8c2d0246)))))) (q (q (q (q (q (w 0x19040a989390c99 0x2c043ef807b0246 0x1ea43ed88450d8e 0x248439489490ee2) (w 0x1b408e812d0e4e 0x38c24f856507be 0x17643b4811902aa 0x2e3208cc769109a)) (q (w 0x15742dd85b9093e 0x9cc20b41198232 0x215c43288f5060a 0x24a44a489ad0bf2) (w 0xfc607411d92ca 0x26ec321863b0d96 0x215c432830508ee 0x151c2a987ed0f12))) (q (q (w 0x22244e2888e807f 0x218c4e1886482ab 0x26d44e1885483a7 0x2c0401f41f58a8e) (w 0x4740fa8857136a 0x24a44a486bb03a6 0x2704394872f12ca 0x7242d285d90e4e)) (q (w 0xfe08c80170a2e 0x1fa43de847910a9 0x2c545a2857f0b06 0xfec205849f0a8e) (w 0x22ea08ec94912ca 0x1fb439489490816 0x111408e8b010f12 0x176428b87291292)))) (q (q (q (w 0x55401f8119002e 0x58c5c7403f8232 0x16d42db81250996 0x1f43928ad70246) (w 0x103a08cc45108d2 0x74e4d4873f0daa 0x145c42d83050232 0x333429c4119802e)) (q (w 0x357c101812302c6 0x1f408f85d30e4a 0x15941ef806d046e 0x46608c845101c6) (w 0x16e42dd855d1719 0x21a444a849f0232 0x46601f884b007e 0xc542ae889f1071))) (q (q (w 0xfc08c884b093e 0x48e18289848233 0x15fc08e874b0c19 0x48c434888d110e) (w 0xfc42d88950232 0x159201fc0170a2e 0x243208cc55b01c6 0x9c4209411d807e)) (q (w 0x189c18e82e28247 0x190432286c106f2 0x25243dd8b011192 0x1c14553830512ca) (w 0x221c42d889510d2 0x4743c887c90fea 0xfc00b8517088a 0xfec20e41f58a4a))))) (q (q (q (q (w 0x1f8c1918352846f 0xd7a139c093011a 0x183c3a68a2b014a 0x22520fac03f03ea) (w 0xfc0fa811d0286 0x1864164403f888a 0x50e512803e823b 0xd520fac271129d)) (q (w 0x2e9c01f42bd8c76 0x50c4e28856858f 0x26d200bc0170a2e 0x1764394896513a6) (w 0xfec08e42c990ca 0x50c01f84810592 0x24416d4017802e 0x271400b403f811e))) (q (q (w 0x5e50782c7108a 0x5e00b82c71095 0x29208ec487046d 0x32fc5ef414392ca) (w 0x18042b188df0282 0x8de24388c7012a 0x1802163c247053d 0x2dfc43b42c991be)) (q (w 0x2dfc435431590e6 0x257c449435590ce 0x252449089a9082f 0x1f3c2ec87290e4e) (w 0x32bc20b445188d2 0x1ccc31a87271242 0x114426481730bb2 0x114600b861d0f9e)))) (q (q (q (w 0x11444428cbb1111 0x1f3c50780170f9e 0x13640c74451802e 0x156e101818e88f3) (w 0x11ee02d86eb08f5 0x159644289c51115 0x18322c1c92313ad 0x2fb42dac70d0e9e)) (q (w 0x18ee1f889c68b73 0x1822360c48108a1 0x11ec20846c7915a 0x2a405d8867060e) (w 0x1fc4222811f02a2 0x21240bf812d0f1a 0x150427084df0332 0x259449486c70c12))) (q (q (w 0x1bae2f885db0e52 0x1c362bb80a512dd 0x14c608f8a0f0a61 0x1c362d483e10e19) (w 0x1cbc4b2872111a2 0x2d2a387c5770e52 0x1c3c2ec47258176 0x5c28d851d008a)) (q (w 0x1504298870f908a 0x5c37586c70c12 0x2122298c6c108a2 0x1322375c63b0a56) (w 0x17fc456817f127a 0x259449080a50dd6 0x146c2ed87290e4e 0x14c43608451002e)))))))) (q (q (q (q (q (q (q (w 0x14ac49288448ed3 0x1b0422880e30c76 0x5c28d87690a62 0x15043c9870e8f77) (w 0x1da429884510f76 0x114424086088a63 0x2854390870c8e1f 0x1c363a6874f1456)) (q (w 0x11438785410c1a 0x221c2bb851b0a3a 0x1c3e29880171122 0x18ec3b4c52b1095) (w 0x27a23ddc48101c6 0x22b40bf84cf07c2 0x12043dd85410bfe 0x221c448870f0aee))) (q (q (w 0x114400b851b0a62 0x17fe0d781e08a63 0x1c3e00b85310b05 0x1474022870d137d) (w 0x150c4438d250a36 0x1c3c4488531111a 0x14ac3014531802e 0x257c375448b8916)) (q (w 0x176439389210c12 0x146c22880e30d82 0x333c42246c1802e 0x146c36084810c76) (w 0x160c0718451002e 0xeec59646c1802e 0xd7c01188668dd7 0x259405284e109be)))) (q (q (q (w 0x1fc43e285db0e52 0x6641cc86ea814b 0x137c59f85a912fa 0x1c84468896309c2) (w 0x15dc394872f12ca 0xd2c05285d90733 0x1b042a088ad025a 0x29600b851b08a2)) (q (w 0x2d2c1af8b05197d 0xb7430f86c88dd7 0x2f544be83bb07ca 0x14c02b84df0b52) (w 0xe644b2872111a2 0x15942ec87290e5e 0x1b040528d250a82 0x14e00b851b0696))) (q (q (w 0x25944f0802309bd 0x2d8a052c5db0e52 0x1504052886307f6 0x1ca44b287bd0fd2) (w 0x1204456812d0bb6 0x275c22880530d82 0x5c2ed87271242 0x18ec3b4860880a7)) (q (w 0x14c00b851b01c6 0x212a052c4510902 0xe6620084af1566 0x25b44db875908f5) (w 0x193231dc0af1252 0x8d412d86410ce2 0x1c741e4897b0b56 0x15dc31d86df0e02))))) (q (q (q (q (w 0x18ee05789b3060e 0x1e442f8844510d2 0x150440787f50f92 0x1b0643a88ad025a) (w 0xd8449b870d13e9 0x1b045a5835f160a 0x2942a085610732 0x15dc29884510a36)) (q (w 0x14c44380171122 0x12343c98604814b 0xdbc2dc4361915a 0x1aa44df43999a86) (w 0x21d431d82ab02f2 0x1e442f884450732 0x221c2bb87f50f92 0x294448888d0a86))) (q (q (w 0x21a42288481002e 0x1bac2988053101e 0x29429884510902 0x13b411a85aa802f) (w 0x14e46887210af2 0xbd2052c0cf0069 0x195c4274235880e 0x119a17ac86310be)) (q (w 0x57c6794399874e 0x240058ba882bf 0x58c0b6810a88a3 0x14c61c4821c891b) (w 0x30722dcc17f098d 0xd421e463b873e 0x1b060a0806c8d53 0x2192375c13908f5)))) (q (q (q (w 0x15fc42b470d8afe 0x1c3e38186568aff 0x107a375c6eb0825 0x11f449b823302be) (w 0x4406f415f87f6 0x1eee1828c908ed3 0x1bae49486eb081d 0x2fa3f1c74b137d)) (q (w 0x2e8410940bf8906 0x1ea441e8c55060a 0x14543b887db107e 0x21340af80170a26) (w 0x15442a786ea82bf 0xc1432b8c590e02 0x1fa60058d108dd7 0x213244fc567030d))) (q (q (w 0x15ba0afc15f19ea 0x21c5dc43b5876a 0x237e48189a89177 0x1bac48bc5771125) (w 0x1fe4449885d10ee 0x25c21d46eb8f2a 0x2162499c40108be 0x25be26f8867060a)) (q (w 0x207a0afc15f1089 0x97414c49a5982e 0x26b62a189f88533 0x5c0af861716a9) (w 0x206c5c2887082bf 0x20545c288469383 0x271e14785ec9387 0x179a4e9c191177d)))))) (q (q (q (q (q (w 0x21524f4c61b02be 0x27d640f8809000e 0x218a512c0071079 0x33d44224a3586aa) (w 0x17a24f4c84d13d2 0x2e4c23145e9851e 0x2c3421d4a5b8996 0x1f0c4f44aa3887a)) (q (w 0x3044276415f82be 0x8b402e45798af2 0x10d621a87d080bb 0xe1a1bac39306e9) (w 0xe4c38943878112 0x1c4e26c899a8727 0x31a23e8c1bf14f1 0x13544f5499b87f2))) (q (q (w 0x27ae2038d2893d3 0x11423b9c1710ee5 0x80c2de4451801a 0x29e66288c9c8b7b) (w 0x2eea3bbc00d0eed 0xc9c5774aa787f2 0x436254810c9553 0xf3a459c0671165)) (q (w 0x15445d243cf8c2e 0x2b5e05884109567 0x2aea577c15f1095 0x8942e64abb84a6) (w 0x2c0e005873c95f7 0x24006800b0de1 0x240068b029647 0x2cb650288229607)))) (q (q (q (w 0x186c28983f51321 0x2d5650d88a89323 0x33d442689910a82 0x1a5451f4b63909a) (w 0x2d8c41e8a3f935e 0x19c43b08aec96c7 0x285449084df1566 0x16a438f871b1456)) (q (w 0x133c42483e10aee 0x1f6c3b887a9172a 0x316a38dc5410c2e 0x150441f855915f2) (w 0x2bb4377884895db 0x20f44d786e311a2 0xaec09681470e36 0x185c3008605045a))) (q (q (w 0x8c441f8b630902 0x12cc24f884118e6 0x1bbe4228aef0962 0x104238dc913135d) (w 0x8fc0e34aed8daa 0xf920e3c1eb03ce 0x20ea577c5ad0a9e 0x80c03f4af999b6)) (q (w 0x1c3c4274b638716 0x2e4e42f88630e1a 0xa1a03cc4d700f1 0x5aa5cac2811896) (w 0x14644e3416b8716 0x122e2458600974b 0x1ab2503ca071621 0x25f416e83090c3e))))) (q (q (q (q (w 0x153c5158a1509c6 0x742184c5770136 0x18e432080410326 0xc9619284ea8c73) (w 0x2362103cb8f040d 0x20621dac56f076a 0x1ab643388651a9a 0x29bc25c8c3b087d)) (q (w 0x12e62008af301aa 0x236601a80370505 0x122a579c9730505 0x3544c6436186c2) (w 0xed611683b4931b 0x68a5d4c22d0581 0x93c2d04bb98456 0x2f9429c827f0712))) (q (q (w 0x68a5ddc2030dba 0xb143bb4bbf8452 0x2de42334bdf8586 0x20d42a1883697cf) (w 0x20dc5c28812981f 0x30b66928c1d906a 0x26b644289ad103d 0x313a619cd1313b5)) (q (w 0xba46234c3d8586 0x26b4441436986d2 0x26b650a872109d6 0x223c4498b85104d) (w 0x119c62b84609897 0x10f404b8be6989f 0x31425f3c4010876 0x33c21f4c5381ba)))) (q (q (q (w 0x317e5b9821298af 0xa8a391c2ef0e45 0x14544e342c7858e 0x98c0d981e898d3) (w 0xa345798ab698eb 0x1fb44604af381aa 0x15ba3e0c7890f82 0x13122b7c06900ce)) (q (w 0x279c245852b075e 0xb02245c6170902 0x335c5b182f100d2 0x1efc14f80d107be) (w 0xb145ca82a5171e 0x5aa178c125010a 0x1fa0b5c085010e 0x5ac09287bf1abe))) (q (q (w 0x1bae375888882d7 0x131a460caf91065 0x58c0438cfb1652 0x2d8e2de82a29653) (w 0x321e6af80351799 0x1b9c3a483e30e1d 0x321c48a86f1002a 0x321e61082d48e1f)) (q (w 0x1bc437387650e91 0xa3403246e78e2e 0x2a02378cd3d179a 0x1d2c50a89491152) (w 0x1d26692860d0e9a 0x1efc233838917bd 0x1e422788f1024e 0x11745d48d2c8ecb))))))) (q (q (q (q (q (q (w 0x174c6af8a71023e 0x183222ec40911e2 0x15042b88a8196f6 0x2f7c1c48d2d0a7e) (w 0x1024478820308ba 0x1bac03c87650ba6 0x1176222848b146a 0x11742458d010e91)) (q (w 0x2e54318827e88bb 0x18c615281fd0312 0x1176245845d1181 0x1d264048b7f1019) (w 0x1c3a18ac31510dd 0x1754588807908b2 0x1c3e22e84b30962 0x10d44f589150dcd))) (q (q (w 0x33c2373c4070812 0x185c1b04c8996f6 0x13645ff88f0991b 0x32345ef870f0a6a) (w 0x1c3e22e84b100f2 0x1ab4189862f13e9 0xa5c1438a9f034a 0x12cc25886e708ca)) (q (w 0x1b9e5ff87ab093e 0xa2c49d89730501 0x14ac1d486e6953f 0x185c30286011556) (w 0x1baa373c70f08ba 0x1b9c51a8d011912 0x117424f84450e1e 0x1bae64688c08dcf)))) (q (q (q (w 0x147c2f3470f8dce 0x2cec4154c89978a 0x20b45158835106e 0x2cec3a68cf09677) (w 0x117424f870f0dce 0x23045ef8b8e8dcf 0x1b9c229848107be 0x175c377845d0962)) (q (w 0x117621a89ea88a7 0x7f40f9837f0101 0x51c14f437f80fa 0x1b9e2658bc90302) (w 0x114c37fc61b0dfd 0xc8c18286b88e1f 0x1e943b6882b0426 0x20ec41688330fae))) (q (q (w 0x47c16546b9905e 0x310c152829d03ca 0x2cee04280890492 0x327c5918a3f17dd) (w 0x2f7e11581a0947f 0x3246043816b0b45 0x99c10d82250539 0x329647d8452993b)) (q (w 0x3a459180071605 0x1c4084b038dda 0x32b6435885d104e 0x127c25884b3147d) (w 0x70c02e8a7e947f 0xfbc14386e70b9a 0xbc464e8b0301c2 0x2e9c3df861b1556))))) (q (q (q (q (w 0x5f43d982328dcf 0xa442f547b3824a 0x1b9c652861b0f66 0x1ece3878453147e) (w 0x292a459c8b311b9 0x230c009800b068a 0x2ea414e88c39516 0x186c2e688b30ada)) (q (w 0xfbc5a84a8b947e 0x33a45f94a8b9516 0x32745454cb3860a 0x1c3c51f86e70f66) (w 0x70a373c453174e 0x175407082870316 0x32cc5c947b39556 0x20ec5a8858f1056))) (q (q (w 0x11a41ef8a910f66 0x1b9c2db8c91098a 0x28fc652861b0f7e 0x1b9e2298ba70e1e) (w 0x292c2ea82ef0689 0xa8c263845708aa 0x230c5d483458302 0x186c55588b30ada)) (q (w 0x115e1f78ba705e2 0x894033821b0689 0xfbc22b85cd04ce 0x186c55582f11606) (w 0xf8435c4345974e 0x2e9c51f834508af 0x58c266870f08a6 0x28fc30d8345059a)))) (q (q (q (w 0xd1637384530e1e 0xf5c52d84831835 0x186c55582f11606 0x28fc65283450b6e) (w 0x15b62298ba70e1e 0x15b416681630999 0x186c37383450b6e 0xd162298a3f194a)) (q (w 0x15b644d82350101 0x2040d184d90fe5 0x21404482350aba 0xc14674808a846b) (w 0xa72045c82b1726 0x7cc13085cd00ba 0x17630d84c507be 0x215c2768b150e01))) (q (q (w 0x1eea0f9c8550afe 0x1c3417a42619456 0x1cfc50a826110c6 0xa9c23481f30bf2) (w 0x136c179829d08be 0x17540d282450372 0x32b407089eb050e 0x224387861b1556)) (q (w 0x2e9c3df8345010a 0x2a742fb41f388a6 0x9440e28a7f054e 0x98439f877f06fe) (w 0x7cc41d882b1726 0x1742e28af70ada 0x1c3c2298ba70f7e 0x32941a28089068e)))))) (q (q (q (q (q (w 0x1504459808a80bb 0x20ec22b82c31712 0x2e9c30d805d0586 0x1761a2870f08a6) (w 0x2aac14380650549 0xa94093856c8117 0x71610081190da6 0x2e4c30782610e99)) (q (w 0x218a0f9c83b1056 0x694189862f13ea 0x117450987ab050e 0x1c3c229861b1556) (w 0x127c1a280850112 0x186c2f381c503e6 0xd1c3878453174e 0x17424f83450112))) (q (q (w 0x7ce35e860e838b 0x46608c83170469 0x46441587bb1725 0x15042fb82a7185e) (w 0x2e2208cc089068e 0x28ac4a4811908ae 0x23ec307874d0e96 0xb0c12582471076)) (q (w 0x186c02e849f038a 0xd143878453174e 0x9843a6860c80bb 0x22c41d882b1726) (w 0x1644124824f049a 0x2e9c30d805d0ae2 0x1bbc1a2870f08a6 0x12cc178405d8bae)))) (q (q (q (w 0x4661f584c68117 0x17dc39f89ad0e81 0xd9469283191896 0x1b7407180f91a02) (w 0x47c22a8ba9098e 0x12c41f582a70baa 0x29fc06686310316 0xa0404581c314be)) (q (w 0x1fac146861704fe 0x9aa07ccbc71556 0x12cc1bd845d0016 0x185c24583610962) (w 0x62c54885d4838b 0x70c53f82c1098e 0x2e54143811f1792 0x12c41f587bf01c2))) (q (q (w 0x3e40e2808b0eee 0x2694442408b978e 0x349407ccc4b14f6 0x33447880791a02) (w 0xa0458381a5048a 0x2aac146861704fe 0x14ac1f88164838b 0x185c24086050572)) (q (w 0xa9409386f0846b 0x214044820100f2 0x69412280f8848f 0x91c6808bc7050e) (w 0x3e450380e081f3 0x71411a82471a4a 0x1745e3808b010a 0x12c42598b508117))))) (q (q (q (q (w 0x8d446040f98916 0xd8453a8c2c838b 0x91e045805d0c2e 0xa3c5cb84c300bd) (w 0x17e28c80450bd2 0x71404582471181 0x209a045c08b00ba 0x2a04123c8930136)) (q (w 0x2eec2b885410497 0xe242e9879711da 0x349412542518eca 0x12c4128824b9a02) (w 0x2aac14686170eee 0x2f1c04582c3058a 0x2ee40c7426180ba 0x1e5c13b8d2d0406))) (q (q (w 0xe2412885d30812 0xb0c3bb80790eca 0x1ddc258824b058a 0xb0c5e38261046a) (w 0x8d6045805d058a 0x1234166808900bd 0x1d2a02fc045051e 0x172128c9d70c5a)) (q (w 0x1baa0e2c235038a 0x26046814261846a 0xea40d184650ba6 0x3e415b852b052e) (w 0x185c24086050c02 0x71402f82610496 0x17e02e808b046a 0x224c4138d4d111d)))) (q (q (q (w 0x17463f805e8117 0x17e3a4881080bb 0x1762eb805d0ddd 0x3e642e8c611111) (w 0x14fc2a085711502 0x113c4788723117a 0xa142458a350632 0x119c093893307be)) (q (w 0x57c200843b012e 0x3e20e2c05d095e 0x340451a825113c6 0xc644998469038a) (w 0x57c24584010876 0x230207cc05d095e 0x33520e2c4010eca 0x227414e82a5044a))) (q (q (w 0x37c5d2824a846b 0x331462882350586 0xe42ea818d0316 0xcbc0e2859b1426) (w 0x10f421d80f90666 0x12bc0af848b0802 0x237429d40f980ba 0x2f241f784cc82bf)) (q (w 0x186c53784b91876 0x10ec63f809708ce 0x17520c5c4af0802 0x3ec26683ef1876) (w 0x31fc2f5818b17ce 0x100421e843b0c36 0x17602e80f9095e 0x2a7a07cc28b1879))))))))) (q (q (q (q (q (q (q (q (w 0x62e07c80fb98a2 0x6361a080370a01 0x71627f83db0a01 0x8d61eb83d309f9) (w 0x143c1a088e90319 0x140462184fc831b 0x9462b086088497 0x14141ac818919f9)) (q (w 0x62467e848884c3 0x2192135c4ff0376 0x166400542858aea 0x9342cf42979136) (w 0x1702126c50109fa 0x27a4534827f07ae 0x2b6442b42f1837a 0x3400586a885eb))) (q (q (w 0xdc01c8500862f 0xcbe2da8526806f 0x167a199cd4f1839 0x238427f4345849e) (w 0xda1a3c24b12e6 0x358a1b0c4070812 0x27921bfc4070812 0x7dc15143998732)) (q (w 0xf5c1e989e888a7 0x11762cb88ec88af 0x1172197c575065d 0x1a454b445d8712) (w 0x49c1cc807c8973 0x1741b085d48733 0x15c42a6809a8987 0x1e2c00a87350dca)))) (q (q (q (w 0x143c2ea84070812 0x130e245805d0986 0x130c2b6ccdf00b9 0x5ae0b582968aff) (w 0x2d8a14bc357098d 0x80c0b58347024a 0x16d668c860c8b37 0x2fc08345b7995a)) (q (w 0x63402585b71652 0x2fe0b1816d00ba 0x166c2b885b51075 0xb1409282a3054e) (w 0x5ac101857f068e 0x63602e848b0986 0xa9c2de8571017d 0x4c00781250546))) (q (q (w 0x122c0b589150406 0x63466f84010a1a 0xd6205fc05d0986 0xd0405f800b0b32) (w 0x6342868cdf0802 0x174261800f0026 0x94c31a8bfa817f 0x1741bf85d482d7)) (q (w 0x309c17a418d817e 0x1cfc51582f58d5a 0x130e2b6818c86ff 0x2a641a281d91675) (w 0x6c4636859f0486 0xcce199883483b3 0x2f3c042859f1672 0xd0400781d9177e))))) (q (q (q (q (w 0x17b42458013049a 0x174200818d017e 0xd1414e41d98986 0x60c0c284ff0aff) (w 0xa8c0c484fe8b37 0x2f3c04281250b3e 0x2fc02e81d90b36 0xdfc2fb41d9831a)) (q (w 0x340428781910116 0x764286848b017e 0xcca2cdc2a700ba 0x2f3c042859f13d2) (w 0xd0405f850f0b36 0x4c02e81d90a1a 0x166e2618401031a 0x60c0c2857f0a09))) (q (q (w 0x167c6ab82a28307 0x60c5e78085024a 0x76428683410b36 0x63400980bf00ba) (w 0x14e205fc4c30802 0x2fa0c1c1fb0aba 0x117a05fc05d11fa 0x165c298879707be)) (q (w 0x205a0c6c45d0712 0x137c17a8305032e 0x22c2fa873f1456 0x17520ecc6ad1a02) (w 0x10ea17ac0bf0f2e 0x15b417a445d867e 0xa1614288668987 0x2034411800710b1)))) (q (q (q (w 0xcca2aec8670a63 0x6340e281b1037a 0x15b617a805d017e 0xb3411481bd09e9) (w 0x11540fb8a910546 0x143c19943df87be 0x17405f818d0ada 0xbc41e68d488667)) (q (w 0xbc60de800f04fe 0x22c680837f1151 0xbc414d818f0322 0x6f422b8463023e) (w 0x10040c6848b0666 0xf7c2b6850d0a1e 0x21c04482f50986 0x2e320c6c05d017e))) (q (q (w 0xfbc2e785c7044e 0x634283861b0b26 0x17b205fc05d017e 0x7620c6c50304ee) (w 0xf4c0c6850f0a1a 0x119c166846907ae 0x20c09387bf00fa 0x134c2e980870112)) (q (w 0x17405f84d109aa 0x27e4074418d8916 0x122458a850f0e3a 0x5439a859f07c6) (w 0xe645bb808100fe 0x135426985d3031a 0x2fc268848b1a02 0x2fe02e88fd00ba)))))) (q (q (q (q (q (w 0x1e5c22c81bd0fa9 0x33642ea8089010e 0x179a0c6c0bf00ba 0x2d5441d41d9897e) (w 0xbc605f8d01093e 0xbd6122824909fd 0x13fa199c4c10bcd 0xbc211fc243047e)) (q (w 0x12cc0c68d0501f2 0xeda07cc05d017e 0x8bc08f806d0666 0x33e423482a708ca) (w 0x127c50d808b0bea 0x67c2b38d01017e 0xb94175823f01f2 0x341417a89890072))) (q (q (w 0x2fc25983470496 0xda07cc05d031a 0xde259837b0012 0x14fc4c4838b0071) (w 0xdc07c85990402 0x2fc259824b068e 0xa9201bc05d031a 0x7cc04540f9840e)) (q (w 0x286c68088a8833f 0xdc287849f0116 0x305a103c0bf00ba 0x3a400a857108a2) (w 0xdec0048ae11892 0xed4163422f8966 0x1664100853f08b6 0x2fc103822f0cca)))) (q (q (q (w 0x17401b850f031a 0x8ba01bc05d19be 0x17468183610a1e 0x81e01b818d017e) (w 0x93c286834113e1 0x2c0fe82a5068e 0x6242cf8bb283fb 0x2140b882a51abe)) (q (w 0x100422c820703fa 0x2fc02e8037080e 0x32346b14037831a 0xdc58885d5080e) (w 0x2ec4130403780ba 0x5c46af859f04d6 0x29bc22c81fd010a 0x2c4401b801319be))) (q (q (w 0xde05f805d031a 0x6361ec83dd09f9 0xde02e88fd006d 0x3e20fec99f0015) (w 0xafc5ff40f9810a 0x81e1b583630066 0x2ffc16384b9071d 0x13e401c8489024e)) (q (w 0x134c2f38617040e 0x76425884d109aa 0x17405f80370666 0x9244c48080840f) (w 0x9144c4422f8a66 0x8bc24485030102 0x25cc1a28502845f 0x12c41038341045e))))) (q (q (q (q (w 0x135426980bf095e 0x81e02e803709a2 0x2ddc63e82990029 0x2ffa117c4d509a6) (w 0x185c240852b11ae 0x8fc680819e847f 0xdc268849f054e 0x2416380bf00ba)) (q (w 0xdc24f822f024e 0x12c402e82070a1e 0x23f402e419f817e 0x11a0cfc19f040f) (w 0xda421f85ed01fa 0x140a117c5d3066e 0x5c407c423f837e 0x1354268819f024a))) (q (q (w 0xde02e80bf006e 0x29aa05fc50f155d 0x67e0db828b188a 0x472121c59916dd) (w 0x197c07140038006 0x98605b8420823b 0x9ae44685471129 0xa664498bed111d)) (q (w 0x209a15fc9cb108d 0x2b5430242f19796 0xd865338b52868f 0x9940f5822b0b95) (w 0xda62f982d283d7 0xdee243856119a1 0xdd20f1c51103c5 0x22221bacb8111de)))) (q (q (q (w 0xdec094437f89d6 0x1145cb412980da 0x676131819c86f7 0x7921c7cadd0fa5) (w 0xed60da8399808a 0xd8630283610c01 0x30221dbc9b510b1 0x31544f643df8a22)) (q (w 0x17844354451907a 0x90a22ac86910ca 0x1bda22cc4d10a1e 0xc1442d445b805a) (w 0x1226182894e88cf 0x122e26a81b10389 0x1ed2261c20f13c1 0x13d6018802d13fa))) (q (q (w 0xc4016842d0f69 0x16a45ec87d889f3 0x14ce59f89470b56 0xc5a0e0c1890381) (w 0xbac1a043178012 0x15b61f285a88acf 0x34004800b0e2d 0x166e00687e88aff)) (q (w 0x2fb22dac46710d1 0x18645ce45b78aea 0x97460082d28b7b 0x8c20945c1855a) (w 0x8f4120829c8b8b 0xf74266423d84ce 0xebc26745cf87a2 0x9b44e543af8c02))))))) (q (q (q (q (q (q (w 0x17864b28c271292 0x224444388bf1119 0x67e287819e8bd3 0xaac32045f589a2) (w 0x25b4316c2750c3e 0x180415b84948c5f 0x18c630b86038c06 0x229216ec2dd0651)) (q (w 0x2e0a32fc31d0642 0x1d9a354c1970a9a 0x158424a46ad81aa 0x153c1a445618c0a) (w 0x9861ff82608693 0x444798d31087d 0xfe42108cb7013a 0x4424c8310813b))) (q (q (w 0x1ae663c80df083e 0x1af61fc8b6711e5 0x1ac05e800f0341 0x5bc35c40bd80d2) (w 0x1ae61fc843f0876 0xa7a1a3c491068d 0x31e2369cb8f189a 0x1b7635e898f010e)) (q (w 0x104c372c30510b9 0x151c43d46e79816 0x2a7441d46eb9102 0xafe15f884c8ddf) (w 0x1832378ca4f0a05 0x314237bcc311226 0x153446a470d9906 0x1c5e5c18bbc8e1f)))) (q (q (q (w 0x3032391c3b1083d 0x107a3b2c94904de 0xf6c1b54767841a 0x1dde0a4818087b7) (w 0x329a3c5c4c5099a 0x1e5e5718ae901a6 0x1eae21c816f0495 0xd23d9c97f1351)) (q (w 0x1eee06980cf03fa 0x7823dfc48f14ed 0x7323eac7570132 0x7ec63d47e9807a) (w 0x267429b47f380ce 0x2276248841e9137 0x22ce05d817f020d 0x236245ec5131731))) (q (q (w 0x22fe006800b0012 0x317c62448c3851a 0x3a40cb8c73174e 0x186c45e80051646) (w 0x1a8401488c30dda 0x2401c86ab0066 0x230e5a8800b001a 0x2d4246ac4a11489)) (q (w 0x26dc39e40fb81f6 0xa9c30283cf08d2 0x18d45fd82d30e6a 0x9743a687530daa) (w 0x183439b828d002a 0x22fc1f1828d0dda 0x5407d80e90e6e 0x2c004800d1186))))) (q (q (q (q (w 0x18345588bfa8e6f 0x3a412e83e3117f 0x2400688c3002a 0x1cdc30b8c490016) (w 0x1e4c2b040fb81f6 0x3ec2ec861287c7 0x1cde5bb83588ac3 0x230e1fa851706d5)) (q (w 0x1bc246cc21b03c9 0x2401c8a5f0a16 0x1c9c490800b001a 0x13441ac48e18ac2) (w 0x3400580090072 0x172415382fa91d3 0x186424080170c0e 0xc5c2e9889a8c0f))) (q (q (w 0x2ed43078c9f093e 0x15fc2ac86070fce 0x3ec4708bef137e 0x1ccc31a87271242) (w 0x293c30c800d0ac2 0xc5e2b087271242 0x2fba303cbd10ac1 0x2b1c2bf8a8912be)) (q (w 0x248401c8a5f0c0e 0xc5c00a85610e4e 0xc5e0058009001a 0x84a303c17905a9) (w 0x2435586a10052 0x1584395800d0016 0x180a18bc3171892 0x308c32843e387c6)))) (q (q (q (w 0x1102301c627157a 0x288a44dc03918a2 0x2c44d48e1807a 0x226e24f800d0012) (w 0x5ec320825905b1 0x1ca44948bd7166a 0x1ccc31a872f0d76 0x4a439a48ef8bc6)) (q (w 0x117c45983830426 0x1cf449b847d07f6 0x314447086ed11de 0x1aec39580330d42) (w 0x1b0c326849f0e5e 0x19cc4df857f176a 0x226c64f84ab0c8e 0xa4355860f124a))) (q (q (w 0x24e4006800b0012 0x1c9c490860d0b12 0x184c18b80e90bc6 0xfd45cb412981f6) (w 0x166c01981291646 0x327c5da86c3002e 0x2484492860f1136 0x3430985e30e4e)) (q (w 0x13a407d80090016 0xc8c5cc8b228253 0x2ed436180170252 0x183c2cd889b193e) (w 0x13a401c8033124a 0x184c2f187271242 0x34004800b01f6 0x2b4c182873c8067)))))) (q (q (q (q (q (w 0x2ed43618619046e 0x183c24f8a79193e 0x140c2cd85091646 0x15fc30685710aea) (w 0x158439389210072 0xcc5f780fb062e 0x2452f800b001a 0xcc4748bee8253)) (q (w 0x1c9c4908a4f0252 0x2da459141298ac2 0x2fac2cd86410a12 0x1aac3508029158e) (w 0x18d43a3872912ca 0xc5c0748bab0e66 0x327c25580390a06 0x127c306857114f2))) (q (q (w 0x340198bef0c1e 0x24840048a5f0016 0x4a462485d90e4e 0x15c439b80fb0c26) (w 0x176439389210c1a 0x2c00680090072 0xcc5f780fb0c26 0x2e2a188568013)) (q (w 0x3633782ed0a01 0x107420f83b30b39 0xbcc1f7838c8053 0xce29d88b70b9a) (w 0xe63028497151d 0x20d2074c3e31051 0xce207dc8210516 0x192c39c41298942)))) (q (q (q (w 0xbce34b8bb485db 0x244c61843178942 0x1ddc2624339976a 0x12ae02288c2892f) (w 0x22022b0c4d116d5 0x2b3c221457f8942 0x16542c980088b37 0x6dc28585608b2b)) (q (w 0x20c04080088b3b 0x15d4448407f80fe 0x1024203807e8103 0x13fc0e2859e8107) (w 0x165c2cc8008880f 0x6360c6824a8813 0x10ea309c161098d 0x12d4339c43f0f56))) (q (q (w 0x1a5e269833d0876 0x13540dd8a9909fd 0xcc418583628377 0x66c46c8cdc8d43) (w 0x1b0e10182a28d57 0x3064376c97f1815 0x12e4012829e8e6b 0x1f403f402580d2)) (q (w 0x2e403f407d987e 0xe9e1d38c6e8173 0x18a39bc5770ef5 0x5a4166473d9226) (w 0xa7a166c2a3053a 0x9c420a47479392 0x28ac36a88f50eef 0x21745bf88548f57))))) (q (q (q (q (w 0xc143d5489b90b2 0x9b42bc81a8916f 0x19145d6862509c6 0x15e6235846f1566) (w 0x150c3af820b11d5 0x189c34586c506ee 0x194c38584490782 0x25f45ea860b0e96)) (q (w 0xc1c00f8a150aee 0x12645d146c585fe 0x3012461c52b0c2a 0xab421548d98586) (w 0x1014201807e8857 0x14fc1d4838c91c3 0x100c20083a98a72 0x165c54a48e98ba6))) (q (q (w 0x14e41eb853c91df 0x190a499c5d311e3 0x21f217ec62305fa 0x1d2c23689490c9e) (w 0xa1a327c60d1332 0x2aaa0b0c16302c2 0xbfc317494f8c2e 0x281427187590742)) (q (w 0x18be0cb896512da 0x1d6413a82ab1759 0x163c2c8800892bf 0x25fe30d80048b1f) (w 0x19be00984d50cdd 0x78c1ae8bdf0b95 0x320c004826318ea 0x78e0db850b0a06)))) (q (q (q (w 0x1240f581a103cd 0x36c06681e31932 0x329c64d84d50a06 0x29ac64a816d188a) (w 0x220f1c1b70a16 0x25da0f5c3d902de 0x271a4bbc3411932 0x2ed443949818a1e)) (q (w 0x18b24c7c87d1313 0x151c410462d8eb2 0x1a40a48c66933b 0xc14450499f875a) (w 0x206440e88271042 0xe4a450c823102e 0x1a343448077094e 0x19ca03bc3c303de))) (q (q (w 0x143419b88a707ba 0x21bc250887883df 0xd606b80348727 0x35e2ca89930011) (w 0x206a053c0a700fd 0xf0e410881713ba 0x2052344c6150bcd 0x231a346c83f144a)) (q (w 0x2272461c6151186 0xb2646384910592 0x141c30a823700b9 0x18dc41642378d12) (w 0x18545d188c308d2 0x1a2428a8813032e 0x1a24289882b1052 0x5bc63c84209187)))))))) (q (q (q (q (q (q (w 0x1ae621d843f0d72 0x231c2ea8a5d1209 0x264e5d38828918f 0x2e8c36c846913ed) (w 0x65c27188010df6 0x230c5558305000e 0x2e9c40a49a58c2a 0x26963448515134a)) (q (w 0x144c4d28ba71079 0x144c41e49a58d12 0x18cc3fe49ad8d12 0xc8c52a89ae8c67) (w 0x2a6c55d8352935f 0x15c433e86b50ab2 0x4a451e8429108e 0x315401e83230942))) (q (q (w 0x21144208aab1002 0x18544d688151086 0x8dc34485070a2a 0x272094cba71186) (w 0x141c41f83f9118e 0x2aac4d286890a26 0x2e9c30a88c30252 0x243a11bc3cf0253)) (q (w 0x37c22043cf8362 0x2fc42f54559867e 0x9e42f546158bce 0x21c3c542798882) (w 0x147a1a1c343079a 0x1a26266867d87de 0x60434441498292 0x13120a4c5e70292)))) (q (q (q (w 0x5262f381490cfa 0x13161d6899f0301 0x8cc26683f30939 0x1c41342338302) (w 0x13363468800893b 0x8cc03381a31aaa 0x131420088e10ba6 0xd0c22080dd0292)) (q (w 0x17ac14585e70806 0x524262812907f2 0xa2c1a1844101ba 0x27d20a4c4030bd6) (w 0x8ce41f884d19ea 0x19f605787431351 0x168412780250881 0x14e44998097071a))) (q (q (w 0x21ec012c20317ca 0x15dc60b85410a8a 0x11b4661887d103a 0x101420185d30cfa) (w 0x219204bc40111c2 0x305c2a08545004a 0x219c43188190aee 0x101420185d3012e)) (q (w 0x25e20088e107f2 0x100c47085d30049 0x2172012c401080a 0x8cc04b886b093a) (w 0x94405409787f2 0x97453685410a8a 0x20443fe82ad0aee 0x8cc04b880d1012))))) (q (q (q (q (w 0x2b7c13a402587f2 0x17c057889b055a 0x24bc47a4097946a 0x2bc04b885d0dca) (w 0x63c51a819100be 0x9414581af0faa 0x174c0a4861b0c2e 0x9602483f911c2)) (q (w 0x193a02fc5d3033d 0x2984426883f055a 0x13fc21b857114d2 0x174c47d87c31222) (w 0x23840de83f90802 0x58c1d64097804a 0x93c0044149898a 0xa0c21b80dd13d2))) (q (q (w 0x6f467b81490bca 0x125a0a4c50711c2 0x27a426285cf07a2 0x9fc21b80dd0bca) (w 0x141c47081bd14d2 0xab43ee8cf882c7 0x185c68088a11896 0x23bc4f482790ae2)) (q (w 0x58c0a48915067e 0x6f402f80970a0e 0x100447085d3004a 0x21c2ac402587f2) (w 0x20fc23688de812f 0x15c42cf8d5f109a 0x353442341499062 0xa9447488a11092)))) (q (q (q (w 0x5b40a485050312 0x110406f8b79010a 0x25c20088e10ba6 0x143c1fc8507080a) (w 0x22843f2808a8293 0x185c1fc84011a02 0x1702045c2910bd6 0x80c414416388da)) (q (w 0x524279808b11d2 0x143c14885eb0c2e 0x9404b88e10a0e 0x53c1654149880a) (w 0xb34414414f8972 0x9a40f28185029e 0x23ec202809708b2 0x174c02486ab0f86))) (q (q (w 0x5242f682910362 0x20a20c2c8e1004a 0xbd40dd814f053a 0x31b40c283450b3e) (w 0x1f0c2f682910362 0x174c04b814911f6 0x25e012840511c2 0x23020a4c4171111)) (q (w 0x9404b88fb0f86 0x110455c80de829f 0x145446086170686 0x25c01284050806) (w 0x186c28f40df829e 0x37c14885eb030b 0x960128097029e 0x25e14889151799)))))) (q (q (q (q (q (w 0x32ac2cc8a690115 0x100c47085d306b2 0x2421a8433080a 0x147c01284b5096e) (w 0x2f3448a84cc8117 0x2384045861b0c2a 0x10d41fc84050806 0x22e01284b5096e)) (q (w 0x7fc0f8849506c1 0x17ac0ed818f1ab6 0x6b449d88c10c2e 0x174c045850f0a2a) (w 0x12dc004843511c2 0x2302045c025096a 0x25c11940df8516 0x1f0c0c685ed01be))) (q (q (w 0x12dc25a808b11f6 0x174c0128433086a 0xfe4202840311c2 0x22e176844a804b) (w 0x1ab204bc0af0dd9 0x37e1fc8405051a 0x20ea0a7c8fd1065 0x37c0a788370e1e)) (q (w 0x37c40980250096 0x20d20a7c0250096 0x204c1828b8701d2 0x37c1fc882d1056) (w 0x20dc01286170096 0x12c06f814f0252 0x263441940e9804a 0x23840748981051e)))) (q (q (q (w 0x185c64440e9804a 0x263430b88c0829f 0x6264708bc5051e 0xfe441681631075) (w 0x204c0a784011062 0x16940c4804b01be 0x3a607484e9004a 0x4a40a7c94f106d)) (q (w 0x37c4c6804a82c7 0x37e01288e1051a 0xc140cb8ba117e5 0x1004418883b08da) (w 0x31a440983f9105a 0x940b1882b106e 0xda012c0e901be 0x1e6a074c6170006))) (q (q (w 0xaea0c4c0e90c2e 0x1e8a0cfc14b0452 0x135403f41ad867a 0x185c1b041bb89a6) (w 0x12040948189006e 0x7c605f805c8313 0x4144d082230341 0x6860f78974820b)) (q (w 0x416287828b0209 0x276c24f83191491 0x23840d041ef94e6 0x7fe19b822f1222) (w 0x10e453442298a1a 0x5c457942339962 0x9a644b833f157e 0x225c13487990465))))) (q (q (q (q (w 0x2382119c28d157e 0xa3406a823311f2 0x315a134c8370467 0x326a13cc1bb09e2) (w 0x2aac41b40cf819e 0x21f401b88488597 0xd0e30b889285db 0x53c4498a1f05d9)) (q (w 0x9a613488730816 0x6ee05b81bb0ba9 0x80c13f89331229 0x17541ff807f037a) (w 0x15043db84d10f5e 0xab441b828d0e2e 0x260441181971092 0xb2c13488670686))) (q (q (w 0xb2e0618c3084d3 0xbb6302849b151d 0xadc3c989a30c01 0x2454583434385da) (w 0x80c49985390b42 0xd163cf807f0baa 0x33600780cd17d1 0x22e21acc14f1125)) (q (w 0x112c224812f05be 0x38c2a0871685bf 0x38e156805d06be 0xa3413487af0689) (w 0x2e845d78274868b 0x303439f83618d32 0x15043db834506aa 0x1f143c684850e2e)))) (q (q (w 0x9a444285f10fe2 0x38c43e8197055a 0x3343f5819704d2 0x208c1ac8269051a) (w 0x3365d288371092 0x38e1fc8cb5157d 0x2ed406184310e99 0xff400a81af1276)) (q (w 0x21cc19184a10baa 0x98443e879f01c6 0x322442c888506be 0x33413487eb0a3e) (w 0x4c3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,222655533858820),(1,140754468692181),(2,1153058409979240617),(3,46734143463449),(4,13825851550),(5,1053952271551668296),(6,70126220951341723637317798),(10,1080970574069645424),(11,136355080093915),(16,1720437187243892823),(17,3136257261247756632070),(18,136903627792584),(19,8892402627248079167657),(20,8744747599968431603867),(25,348489191548211871577242687200860810068124),(26,873798943896756375),(27,136903896236219),(28,140754468823228),(31,21475328017),(32,145140366901257),(33,145140367032329),(35,11275534473),(36,13423018121),(37,13423149193),(41,1914091971288031279),(45,15089778950057228369924),(46,136904634491092),(47,1121523314969731241),(48,1657386792527724585),(49,1540287703517159497),(50,117658147291287),(54,13691617436),(59,235231277369197898474778132486),(60,15772377283),(61,25636429871),(62,8670969634721742938274),(63,13020446866),(64,1117024657037189227),(65,14698569890),(69,1715923141249425434),(74,1153060609002922204),(75,1715940183612497945),(76,16107577515),(77,62129789829161),(78,8486470664937690136728),(80,106663500800151),(82,968380583385440407),(83,7748506298356499398804),(85,1387177407123005465),(89,1243039678521868309),(92,959373384130732181),(94,112711016054933),(95,136904701305001),(96,116558702772373),(99,152834129723415),(100,152837887868951),(101,873787398823288983),(102,1121528262100721776),(103,1040456322921996439),(107,633898146455076178234317283486),(108,968380583385489559),(111,1121514518876848311),(112,963857191877664914),(113,9482594844917737382041),(116,139104932815035),(118,153933574250518),(123,855784545655660693),(124,8633932013240480686234),(125,1121524962491711528),(130,9187518980837935956104),(134,227056735150159),(140,999920077448487072),(142,1049463522445557957),(145,186922681532453),(148,16980582641),(153,21475229725),(155,186922681475101),(161,1878129153154965701),(164,1720513612228640892),(166,117112082825373),(167,1139547611029774448),(170,1135035764393869433),(171,18791727109),(172,12766416964685570588700),(173,1261060124546637832),(174,15827729771202034745366),(175,8892402629445491703964),(176,100616455331999),(177,139104932274288),(178,1153042464845824152),(181,29059588221),(189,1297054836638056472),(192,88521290514584),(193,8892402629447102455981),(194,9482747978302466097320),(195,129758010237141),(196,139104932937947),(197,9187406393047214530718),(198,8560329705974935371934),(202,195721458720809),(206,72846562137745039782396073),(207,103916332425365),(208,75264192600716640524058825),(209,11544101029),(211,196819493969961),(212,161631296618535),(213,161635054764071),(214,1071984270166909123),(221,1040448626005057685),(224,819750801170038951),(225,1035923583082487970),(226,1044962122311262374),(227,574473698252265855907775398024),(229,208915598770221),(230,162730472685576),(233,68725651447876),(234,614090803816416128958354473145),(235,626468994619286449688080244892),(236,136904768741597),(238,101716705083529),(239,70428267776658012068192419),(241,8892371081706903888041),(245,122608902586519),(247,14094924879192491122791),(248,1121516717967073449),(249,68726725263420),(250,66526158290981),(254,8892375605648972603550),(255,616564265785021177927317250216),(258,116559507521573),(259,136905372688596),(261,19998842923),(262,117112149319766),(263,21475205157),(264,208915598516284),(265,1891580564046135300),(267,195717969240100),(270,1071985919098699949),(276,75264155635163201545887912),(279,616564265785075222772851482792),(281,1121523315238166681),(282,1044962122311262411),(283,139104932765848),(284,163830185680935),(286,846779546162528424),(287,8781695141206178586799),(289,8671014676765800259753),(291,9298239969427482067052),(293,8560329705973794521246),(294,72544183298066368863781062),(296,1139539913106489517),(303,11216124826914795126824),(304,616566683784225343778787106928),(307,97318457409704),(308,1121528264113987696),(309,1135043461243666541),(313,1477298332434505745),(316,8597223194671573516441),(322,1080992567657357396),(331,8191345271159337296032),(332,109417084915129651676692554),(343,175930249977901),(350,118486831746674119514849304),(351,1711506412570886204),(355,103366643802266),(356,1153060609002741970),(357,188026622533719),(358,846779546498089130),(363,8892402629997261037744),(366,12027664488512367419461),(367,470966416113736317790057116161760045350916),(369,1878041731241902147),(371,230914355183722),(374,1153060608600088764),(376,1134999473396588652),(377,51683154124870),(378,1044962122311000235),(381,21476286524),(382,118779507625993266173886468),(388,8539174248719170976786720021856260),(392,112163609419970),(393,8634031099579511013482),(394,1135039062929490006),(395,6107619398),(399,62128246087753),(402,1612349146651091011),(404,12027664488512367419458),(405,12027736546106405347394),(406,12027736550504854519879),(407,62129655603274),(409,136904768741585),(412,6107619350),(416,963883583378350274),(417,1153060608600088763),(419,1153060607123562683),(420,14315182367881767813124),(422,89463499352823209046384676),(431,14698586308),(432,1042371204965764469356058689540),(435,8892402629997261094961),(436,1441220607550922800),(442,3320792278522405650501),(445,574473699359187614264108327065),(447,13209003790334295916614),(451,932356736383549611),(455,19865600017),(457,1035947775424774239),(458,1558297154224234522),(460,70125113921492577663877273),(467,121510666264775),(468,71939757254718455763452074),(470,9445813951709476094112),(471,1153060607593390240),(474,574474001110883039772300050585),(475,13135162754350449524821),(478,4169450608248899756111),(479,25636249679),(481,108207494895616089901555752),(483,188023938146383),(484,188022327074841),(485,66526158290973),(487,8523413693780588830883),(493,8818588616709818097800),(495,8781690621113876734121),(497,140754468823227),(498,1513254010252525640),(499,1513271052884099148),(507,1080978823360118984),(515,72544183298066368863518886),(516,131407411994782),(532,227055460081734),(533,1387177410411397145),(550,1477242805352472646),(551,15772303523),(552,900822191330762837),(553,846779545894019226),(554,9298276034514290114620),(555,1040445327000658083),(557,2877899257575834312720),(558,1040453574143393999),(563,1117002666804420677),(572,1058439382061842595),(573,307037240588836579333829165060),(578,8388976681),(580,66526158331924),(581,1044962121035882659),(582,860288694569083016),(586,16980353196),(593,1540281106178498585),(597,1085478024403820697),(598,235235811468354868127023104006),(604,16913113277),(606,8634031081983633637460),(609,175929981501485),(614,954873084648947864),(634,14362288135),(636,22952984583),(656,9150512907099087233144),(661,139101912670395),(664,8855337967675237072981),(665,61151384105179070044934180040396210182),(666,71032767728592055201939643),(685,8670987630974753603747),(686,8855392028464025632880),(688,1085496718383702182),(689,139104396091548),(690,1080992568865398896),(691,963883583579685063),(692,8781708649255744790698),(694,911225422852347127172663181384),(695,138554573168797),(697,13355951675504417628234),(700,32705069103504498339286810189331285049008438951940),(703,1135026961187070039),(704,1612347497383321638),(705,131957100691577),(711,132507192090782),(714,132507192058014),(717,64987511328605671091617942),(718,1085496718316200105),(730,1117009269243183173),(731,199019188805706),(732,999920077515235481),(734,1139543211775852745),(737,990912328840241306),(738,102761830780384591191605254),(752,27985420395),(756,108208011521562439939194918),(762,1121525515335164073),(765,1711436585461579836),(767,55617340003330373889319048),(769,7261357677331879437476822217965572),(771,175925887213593),(776,60480052510758),(777,999920077515251863),(778,1153058409979232408),(783,213859440836612),(784,27985420396),(785,216058464092164),(786,3252519),(787,218257487347716),(788,14794631044877875544068),(789,15089787958356128956422),(790,762594036225499285604616159236),(791,126033652825976202999152644),(792,139104932954299),(793,12544542658428481904680),(794,3547457),(795,50583239729188),(796,64473561576999749137483089975401644036),(797,23891517517),(798,3252489),(799,3318025),(800,14315015698961427202052),(801,14499483139698522718212),(802,14610163604140780027908),(803,14794640053176776130566),(804,14942204997467551956996),(805,3383643),(806,14351918195407746891782),(808,14610172612439680614406),(809,3416411),(810,3186983),(811,1612349146651091017),(812,2367765),(813,3252501),(815,255037713608641144155021557764),(816,3252503),(818,1062978720179380399),(819,3449113),(820,2924654),(821,3514649),(822,3219739),(823,8560329699376321839267),(824,196819494297679),(825,70126220951342273326072006),(826,3219787),(828,27716673615),(830,68725651447833),(832,3449129),(833,495455339551440964),(834,3383639),(835,3547433),(842,3449175),(843,1044962121573089475),(844,3449141),(847,3547445),(848,8560329698827103183043),(852,231455587180585),(855,3187015),(857,3252551),(860,626462647500465546703565930648),(861,3481929),(862,8486470664937690144918),(864,112162871017627),(865,1058449279075770522),(866,1042379669033146972872030986309),(867,1139539913106489500),(873,1135011572252622997),(874,3449173),(876,3514709),(878,4665486587439456399459201750073493),(880,22884679716),(882,1135017065582338117),(883,12544920987185862844436),(884,88521290481813),(885,1135035763588440154),(887,138554170065005),(888,1720502616508121254),(890,128651249950725),(891,60479247147030),(892,9187518998432739565704),(895,16712081577),(897,2941038),(898,56631157710921),(900,3383659),(901,3416427),(902,72846303932862655343345815),(903,8389533737),(905,8892402629444485013660),(907,68726724984868),(909,1724935288440676425),(912,3481969),(913,959382183109763220),(914,120410818715801),(917,3449209),(918,68727597793340),(922,563009333156814868),(923,1720437186975457367),(925,8560329699926614810820),(926,1724935288239349833),(929,209463139803156),(931,70729097265501268687995034),(932,1080990364607684632),(938,27984953380),(939,1400997),(940,20669898772),(941,72846340961481333518287016),(942,1040444774828761246),(943,508966138702184496),(944,210014103592991),(945,136904701452472),(946,1878069770197835797),(947,990909025942970454),(948,878301993499820183),(949,1053959968133062742),(951,1040455772025438319),(953,8117553787416043864223),(955,1531274456545656869),(957,210014103625815),(959,25503178877),(961,1058466323251134616),(963,66528037658692),(965,1153043564357468312),(967,130305551278274),(969,1139541013624758459),(971,72846304045475188969119897),(975,1080993118420090992),(977,1071984270166769859),(979,7859249834636969795720),(981,1896066026362708036),(983,15772328131),(985,22885146716),(987,131957099831405),(989,596757225156455090229926371479),(991,999916229023572128),(992,579387977797812130688010534940),(993,16980582632),(995,7933045816481526595733),(997,8892402627248079315142),(999,1135043461647220856),(1000,8523364145387386757278),(1002,8855265911731607879816),(1004,2292105426830165765949484571869188),(1007,27985420365),(1008,175928102060061),(1009,27918164071),(1010,8389492777),(1011,981897980142665818),(1012,1333105624627855385),(1013,136904768413849),(1015,23958888556),(1017,9335124487216131694765),(1019,11216124833512066236456),(1021,175929175679008),(1099,968389381894627481),(1100,8560329705973257412771),(1101,1135039062929375304),(1102,139102516822164),(1103,9298240005718681542869),(1105,14462598659850004201478),(1106,23576488659885075174834180),(1107,1040453574143393993),(1108,25502392428),(1109,25502392433),(1110,139104127639708),(1111,4169459615997910188102),(1112,66527366266918),(1113,959353042561581192),(1114,23892107372),(1115,231453372358729),(1116,22972025741069461821112324),(1117,131957436235935),(1118,1121528811856904328),(1119,8389509168),(1120,138554573111478),(1122,139103053766828),(1124,208915598581789),(1125,15772475602),(1126,3481957),(1127,66526628192333),(1128,3481959),(1129,66524480307220),(1130,508963388849315913),(1131,140754468577483),(1132,1058448729051619482),(1133,1612349146651025481),(1134,132507057873052),(1136,14430134434),(1137,563010433741979690),(1138,68726859587658),(1139,8191322758108666937497),(1141,1630365194897940522),(1142,1071985917487964323),(1143,8671010170416655884454),(1144,1062978719843999914),(1145,122060220833942),(1146,195718774595620),(1147,3383655),(1149,16712081640),(1150,16712081639),(1151,968391031162069145),(1152,27716886635),(1153,3121262),(1154,124808261599429),(1155,991342),(1156,3383390),(1157,25300787287),(1158,991326),(1159,8523413693780588830886),(1160,1044962120432017571),(1161,3137879),(1162,927846539149631651),(1163,1135039055815106663),(1164,1040449725718405270),(1165,8120729636),(1166,1044962122310475815),(1167,66527836299334),(1168,3383679),(1169,3137657),(1170,8121098343),(1171,46734143463444),(1172,3416405),(1173,169880721203220),(1174,128656686538949),(1176,25636331551),(1177,1062978718837366954),(1178,66526628192324),(1179,122060489269402),(1180,3129423),(1181,1121496923871953046),(1182,3129567),(1183,118211393167510),(1184,140754199961769),(1185,1153058407294885893),(1186,118211594150038),(1187,22817710085),(1188,3416445),(1189,3121529),(1190,68727597662268),(1191,139104932520089),(1192,3481897),(1193,544997684701659216),(1194,9445818464107209810096),(1195,25300533280),(1196,990909030104408265),(1197,1040453574143320214),(1198,140754200436937),(1199,762596756419273882962516557828),(1200,4464440851152175808532),(1201,2916357),(1202,3416421),(1203,1607825203843858440),(1204,14228070405),(1205,8121073758),(1206,3416373),(1207,13135162760953424904300),(1208,140754200436967),(1209,113262516822174),(1210,8781695141208057897161),(1211,633898146454999612642135916720),(1212,8781695141208057634985),(1213,196820165517350),(1214,196820165517382),(1215,136905372393641),(1216,136904701190297),(1217,208915598630941),(1218,9298276034515498369092),(1219,210013633888335),(1220,1720507013413077083),(1221,208915598811228),(1222,7932928714643200041113),(1223,1720507013682348144),(1224,1121528814205739183),(1225,16980517046),(1226,71939646596776409353797790),(1227,77380144830941916288123055),(1228,68726859464764),(1229,999917329072120009),(1230,1053934680170930216),(1232,70126220762173494508462216),(1233,139103053717676),(1235,9298122893429356421191),(1236,25502392412),(1237,66526628192276),(1239,463922444504735782),(1240,8389599340),(1241,59379332710420),(1242,195720318197833),(1243,186923151433753),(1244,1040435979809530006),(1245,186922681532441),(1246,13208949749344904282150),(1248,8634040089182888378454),(1249,1053944578661294190),(1250,8121049191),(1251,136904768299161),(1253,208915598762044),(1254,195720318197837),(1255,195720251088973),(1256,131407344656581),(1257,8560118005450527793189),(1258,195720318132297),(1259,210022828949734),(1260,9187564047075276095664),(1261,196819762864198),(1263,59379332751385),(1264,8121057316),(1265,1135035764393869423),(1267,140754468692156),(1268,1071983718196240547),(1270,66526158331940),(1271,210014305083486),(1273,1117021365884354671),(1275,186923151433801),(1276,1657386792662171689),(1277,68312352435422232300568732),(1278,66526292525078),(1279,23892697156),(1280,1333127614860410888),(1281,169328817545236),(1282,23891640361),(1284,66499000698574775524999317),(1285,107212853936277),(1286,3023169),(1287,1826937),(1288,66526628192281),(1290,3449191),(1291,3137895),(1292,9187446923243293974664),(1294,68725785722940),(1295,68725584355413),(1296,14832083038),(1299,116559172567189),(1300,8781713157805590405283),(1301,3449189),(1302,3137905),(1303,25636298783),(1304,121504424468540),(1305,1603420017084301380),(1306,1135039062929473620),(1307,1040453574143418569),(1308,23892369573),(1309,873798943896707223),(1310,495452590168531017),(1312,8120918103),(1313,121510330073178),(1315,195720653922345),(1316,122060220833990),(1318,1657393389933281360),(1319,3129583),(1320,563012082002993225),(1321,8781695141208057520291),(1323,89620667891861),(1324,120960709206164),(1326,13758865594),(1328,571995401465830571959456817302),(1329,596758434119163686108693807280),(1330,128657827389637),(1331,131957302050973),(1332,1040435979809480854),(1333,1040435979876753577),(1336,1058450378654703779),(1337,210013902397534),(1342,8560226109437798326425),(1345,1053958868621434964),(1346,208915598811243),(1347,188022595969094),(1348,1071985919434211494),(1350,8781713157805590569165),(1353,93097471091390490588971032),(1360,1044957722989633672),(1361,8191322758109136871586),(1362,186923151433805),(1363,67103316047930951925514398),(1364,6912925775),(1365,140754199961753),(1366,140754200355017),(1369,23891681325),(1370,1657386792661942313),(1371,968378385838825625),(1375,999917328870596761),(1376,999917329071923353),(1377,569483248557709473859642834972),(1378,2515296122368746694291070814126084),(1379,25636511851),(1380,1085496718383702214),(1381,186923084324941),(1382,66526158290969),(1383,1004420926081917090),(1384,195720318058537),(1386,9445872493556225515707),(1387,186923151433757),(1388,1603340846676647972),(1389,1333126515751460900),(1394,8523364151435908800665),(1395,8670938104025115451543),(1396,8892402627248079429833),(1397,1477227411921223688),(1398,231453372358676),(1399,911225422852347127722418962480),(1400,1153058409308299448),(1401,9187446935889221238937),(1402,3137899),(1404,138554572718183),(1405,77380144857966262831521965),(1406,230284051237417362433687814148),(1407,1080990368634101844),(1408,25502392365),(1410,10403119253),(1412,19864559623),(1413,8781690634857772146863),(1414,7933005284633897877655),(1415,12101392913613734617113),(1417,1053954476615459010),(1419,195721459228713),(1420,2810185),(1421,8121057348),(1422,120960709206212),(1423,990912328840634522),(1424,8117526774614708150424),(1426,13624737989),(1427,990909030104391880),(1429,1603343595455750185),(1430,1603413420014436460),(1431,188022327394311),(1432,22951944199),(1433,140754468643004),(1435,139102651064468),(1438,25636511791),(1439,202317723713553),(1440,62129588387908),(1441,8633832893362184159272),(1442,23891640325),(1443,1747441190875791432),(1444,117661368910023),(1445,14698586260),(1446,112163609436357),(1447,8597151129380618559636),(1451,1657393389933035568),(1452,202318529044497),(1453,1261054626585821192),(1454,139104395952316),(1455,76170850031399920573841494),(1456,85772108750997),(1458,1035950523265114309),(1460,195721458982985),(1462,210013633863759),(1464,990910129817362633),(1465,1042383294703539926719921176580),(1466,139104932954332),(1468,100065961246871),(1469,25703719020),(1470,7379517353343062868053),(1471,8389533799),(1473,28253716516),(1474,62129789820969),(1475,62129588174889),(1476,9445818463005819003055),(1477,1896141898235347046),(1479,104466155413658),(1480,1067456478330593434),(1484,1085495067035615368),(1485,1085494518957334697),(1487,31133049908326391034806276),(1488,28253388836),(1490,136902687924377),(1491,16980517051),(1492,138554371448988),(1493,25301065757),(1494,25692219515666819721510916),(1495,25692219515662971430813700),(1498,25636331607),(1499,27716706391),(1503,12684951717),(1504,1085494518219399370),(1505,1333127614860410916),(1506,140754199847065),(1507,136902688039081),(1508,10805797016),(1509,8121057321),(1511,8523323606392395554974),(1513,1958009),(1514,24025817095),(1515,186938452254749),(1516,186922681638989),(1517,210014304919631),(1518,186931808477204),(1520,1139531116543770772),(1521,1085495067035598984),(1522,1062978718233223331),(1524,8486331036854419472534),(1525,14352066847730554765318),(1530,115455736574465212638429190),(1531,136904701313193),(1532,2621457),(1534,131404458803358),(1537,1612349146651156559),(1539,124808798503109),(1541,1531292598890307604),(1542,1711436583985127484),(1543,131957100298349),(1544,175925887361063),(1545,1044948926493917320),(1546,69520245214843587771252886),(1551,131954214576300),(1552,25635856415),(1554,195718774595625),(1556,23891632173),(1557,136905372795064),(1560,188022595969046),(1561,7181492294),(1562,96722551828111107021045792),(1563,11807055738833701036141),(1564,21475729453),(1565,1035952722691031239),(1568,999917328870596767),(1569,131405465313438),(1570,70126220951329077441519782),(1571,8560244123836442230920),(1573,9298240005714318688366),(1575,70730351788228314702299290),(1577,968387181864665239),(1578,12483624997),(1580,4058770141606545268804),(1581,4058770141606545367113),(1582,1004412131129745566),(1583,37781625249735254858579972),(1585,97318457401512),(1586,68726725263452),(1588,136905372278937),(1589,72846562344937562891083951),(1592,1040435979876753583),(1594,72846340749794557503545480),(1595,14832804012),(1596,819742003801809045),(1597,9335124487216131555484),(1599,16712081609),(1600,12684927138),(1601,1085494517682479270),(1602,1040456323392266441),(1603,210028196233247),(1604,9445854494003337691289),(1605,23958790251),(1607,495452589967204425),(1609,120960574455877),(1610,1040432681274646678),(1611,72846488553457668425375913),(1614,855786745417285800),(1616,103914654646424),(1617,8523364145386782736542),(1620,1076489519061254295),(1622,9298113886233054871676),(1623,21475860512),(1626,1157547714076623044),(1629,8389599345),(1631,8634067138824910708890),(1632,140751247286432),(1634,102815747006615),(1635,990909030104015001),(1636,1135039055815106667),(1637,15168397525),(1639,1139540462862434491),(1647,15503868067),(1650,1117024660258422892),(1651,13135216819544397938756),(1653,106663500767381),(1655,1725017211856044100),(1656,1720507014756221022),(1657,102265185853589),(1658,131953878605927),(1660,1711499815500619836),(1663,8781713157804248031390),(1664,138554573144173),(1667,9298239945237085061161),(1682,131957100691567),(1683,1711496513744511068),(1689,1720513611825987708),(1690,12544920993787026571332),(1691,122608030015637),(1692,12215189541),(1693,1441203012076175389),(1696,8670938104025383977143),(1699,927842140230459543),(1701,113811936993429),(1702,7584178217),(1704,990912328102273183),(1705,63472726080060526395751056403349946372),(1708,138549740404773),(1711,1058450378587398298)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2232427 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33d4445812b0d85 0x6bc49d8c3301a2 0x5419180690972 0xfec1fe88730622) (w 0x33442c83f907fe 0x564498269110a 0x1e7c48280b70e45 0xd5606a86bc868b)) (q (w 0x147c00a83450ba9 0x334134828d0bda 0x34046928c58802b 0xbdc42c8885002a) (w 0x9a4066835510e6 0x984445401582c6 0x263c3a68a1513b6 0xc8c213801506be))) (q (q (w 0x33442c8269110a 0x58c071887282c7 0x5641b80151556 0x21cc24f80df157d) (w 0x24840668a1f0c1e 0x11b44d488370e72 0x219c134805d10fa 0x2ed200ac893002a)) (q (w 0x21ca066c4a10e36 0x53c00a406380c6 0x242cb8994802b 0x245c48340e38486) (w 0x2a40618108829f 0x98600a880c82c7 0x4f60a3813d0d85 0x220442e88d510ed)))) (q (q (q (w 0x24d21a2c8931112 0x382180c46b0602 0x3c09540e1801e 0x46008812a801f) (w 0x1fa051c0a300fd 0xffc03f409f813e 0x49e093807e8257 0x1fa05bc0b700fd)) (q (w 0x36c03f40b5816a 0x486090807e81b7 0x1fa08ac11500fd 0xff4095407f8236) (w 0x4ae4708aa28237 0x1a5a1aac4910b79 0x23843e343598806 0x3e609080f887a3))) (q (q (w 0xb7a1ffc8e10b35 0x46c2ea42df8036 0xf3425a8a488807 0x135467543cd87ee) (w 0xbf426f440589a6 0x24a43b28c0a882f 0x10e43b7860a8863 0x1f7c6a94433893e)) (q (w 0x26aa21bc7e1086b 0x34c4ad40ad815a 0x18ec4674441896e 0x125e30d8aaa88b3) (w 0x20a44a7884d19ea 0x11a4495449b908a 0x1504153860104ea 0x270c04d8039015e))))) (q (q (q (q (w 0x2f1c30b881518aa 0x212467a8577109a 0x25c4d440399002 0x4a4426809788da) (w 0x1cfa01cc8010072 0x213423689a90f56 0x147a24ec3050252 0x185c3e185eb0516)) (q (w 0x20f424e8cf5109a 0x2114421883f0072 0xe6414849b00ba 0x8dc24dc94f1051) (w 0x211467a884d0072 0x315462f88008073 0x31fc5558005107a 0x21343b887db0f52))) (q (q (w 0x20a401c861b0252 0x65405588b88073 0x2da410b896512da 0x12bc21d419592ca) (w 0x10aa24ec3370802 0xa2c109869918aa 0x1ea440088290bda 0x1f0c42687710fb6)) (q (w 0x13143f58828898b 0x1c3c24d884c898b 0x14344248815099a 0xe426285070a1e) (w 0xeac1e6449b8816 0x1316387884c8757 0x21244c0894f102a 0x1336414803911fa)))) (q (q (q (w 0x133424d8237107d 0x13363e882868937 0x23f4424849b0989 0xe441480bf102a) (w 0x126e0b680e08073 0x28da262c6171559 0xa343b144f3893e 0x10445d7840e8a8b)) (q (w 0x166e1568c0c8ab3 0x23222cfc58711b5 0xaf22d0c5d91296 0xe8c1cd841715a2) (w 0x311413f42bd80b2 0x18d421b87288b7b 0x10de39389210e66 0x17064c385871805))) (q (q (w 0x19041a4819909cd 0x2840b3801089cf 0x440b3800e8023 0x173e2a3880a8023) (w 0x2192327c54710ad 0x151c43846898a8e 0x1fb421a88828d1b 0x1f0234bc5470aaa)) (q (w 0x1eea355c5470aaa 0x2382356c33d067e 0x632376c5d31132 0x10fc21d80d3019e) (w 0x1bb421f40cf8dda 0x3740fe80da81a7 0x36a0c6c33d067e 0x29620d6c595035a)))))) (q (q (q (q (q (w 0x151c44141fd891e 0xf7c1ae85ca8e37 0x242ca824118ea 0x14245358c9502da) (w 0xb5a0b6c1b71906 0x1424004859504c6 0xafa120c1b71906 0xa1c39482c51292)) (q (w 0x135426980350bc6 0xa2c13581b7004e 0x1edc120816d055a 0x9aa01ac5f10a82) (w 0x5b41458241920e 0xd42f885710a82 0x238421f40358f6e 0x1edc28483371222))) (q (q (w 0x5b406e81ac82db 0x1edc28483371222 0x28ec0238b9882db 0x244401a85950f46) (w 0x2e620d6c7b70a12 0x34402387b70a12 0x27f20d6c035035a 0x23f413542bf8186)) (q (w 0x6b418c82bf05af 0x5b434685f10f6e 0x39c2f989aa835b 0x18d44fe82d905a6) (w 0x131a15fc5e30e66 0xb64375817308fa 0x18d415f86891482 0x172c12985e30e66)))) (q (q (q (w 0x150447e826b17a6 0x5b434685f10a12 0x1edc1fa85cf0632 0xb5e50782d6857f) (w 0x193c3db85f1057e 0x186c1468af0857f 0x5c451884c686bb 0x22391c2ad02fa)) (q (w 0x1504391859518d6 0xd7413583f50a12 0x211a391c5f10f6e 0x48415047638a8e) (w 0x99c10d82250ec6 0x6fc27d80090b96 0xfd43918a69050e 0x1edc2848541057e))) (q (q (w 0xafe32781ad006a 0x29043758083189d 0x1a34140817102d2 0x142448881ad02da) (w 0x17c43db88fd04d6 0x9de13b86f0835b 0x2eac16982550d55 0x1c9c490860f0952)) (q (w 0xe8c2f987330c6a 0x12a639489491a4e 0x5b43468035133a 0x9dc07c815382a6) (w 0x6b42f187271242 0x24442f888fd04d6 0x2207cc7b70a12 0xafc07c8595047e))))) (q (q (q (q (w 0x3e63db864f0a12 0x1baa0a9c1530bb9 0x24d4234846d1aa2 0x1a8417b892d0d12) (w 0x9ac1fa815306c6 0xcc428484d30496 0x11a0a9c5f10f6e 0x54c0d6c8bd06ba)) (q (w 0xd43db80f90662 0xd40d640f98c9e 0x1edc07c864f066a 0x49c5da86ea82a7) (w 0x99c112821b0546 0x6b425485e2835b 0x248c2f8899d145e 0x1e8c2e5815304d6))) (q (q (w 0x164c19a83ed13d2 0x5b434680f90112 0x17c43278509006a 0x1cca01ac7b70a82) (w 0x17c413585dd02d6 0x17c42b8824081f3 0x1eda0a9c7b711fa 0x6fc143416b91fa)) (q (w 0x142c0db850282db 0xe1460686ea835b 0x2a9c5e082cf0d12 0x6945678009039e) (w 0x3c426985051616 0xf406180dd01b6 0x27a447088970b9e 0x1cbc4a887291292)))) (q (q (q (w 0x9ac2ed87310cd6 0x267401a85f111fa 0x86e3db8153035a 0x8fe25a84b70011) (w 0x238410d844302da 0x14120b6c15313d2 0x27a406d827d09a6 0x23840b6843f0437)) (q (w 0x1eda0b6c15313d2 0x10f2120c5f105ae 0x13fc0c6824b8ba6 0xe8c64386aa84ef) (w 0x18d469389390be6 0x1ccc5d589491242 0x9f62ed87290e4e 0x17c413e850704d5))) (q (q (w 0x90413b827d8f6e 0x1edc11881bf0586 0x13fa120c16d02a6 0x5c406e81530496) (w 0x5b419f82410012 0x6f44708c408497 0x90400481710496 0x349a125c16d067e)) (q (w 0x1ccc4a4863506d2 0x9f42ed82550e52 0x141c285826b133a 0x90400482c50496) (w 0x5b419f87b70be2 0x29a447089448483 0x1aaa125c24101ba 0x3c41ce815b0262))))))) (q (q (q (q (q (q (w 0x19ac1a989390c1e 0x1c9c39886bb1242 0xf42ed89610e5e 0x142c2e7826b133a) (w 0x30c0c680d50a0e 0x1f4400482870462 0xd43db85f10496 0x9040b6833f0632)) (q (w 0x298c47e80f882b7 0x142c01381ad09a6 0xd41a587b70a82 0x1aaa01ac15b02a6) (w 0xb9c49c860d0b0a 0x248439585f11756 0x25244d483a30e4e 0x1c9c4908a2f0e52))) (q (q (w 0x17c40b5826b0bb6 0x17c4377815b0d1a 0x54e6428ae881f3 0x1a5a0adc0f90e35) (w 0x3e40ad8bd50dea 0x5b605b810882d7 0x1fa20c6c61b0f6d 0xc8c27787070d0e)) (q (w 0x173a120c99d02b6 0x6360c682411556 0x2762120c4970f6d 0x195c12983e10ae2) (w 0x1adc38081d106a6 0x65c3f681950cfe 0x1bd43db85410a8e 0x173c01e815b0646)))) (q (q (q (w 0x26740c6802f0482 0x6344bf87b6831b 0x1a543a68bb4831b 0x17c40c686ee832b) (w 0x1740c388fa831b 0x90607c87b70a82 0x173c04e80970d11 0x634346834b01f2)) (q (w 0x125c2f882410dd6 0xec40b240978f6e 0x1752120c06907e6 0x9de120824b920a) (w 0x37c04b87b70c36 0x9f60c6868d0696 0x9f455f8b65112d 0xd2c07c809701be))) (q (q (w 0x17c4377818d0d1a 0xac421b85f8812f 0x167c5178555086a 0x2344490827317aa) (w 0x1cbc39389490d76 0x1bd434685d90e52 0x17c404b826b02b6 0x13bc11d84ea831b)) (q (w 0x11cc256860e8477 0x1aac02682b10bf2 0x25240c684270aa6 0x23442cf8bd50e52) (w 0x1c9c490807b0e5e 0x1bc109418d82b6 0x1cac4688bd5031a 0x56c37a85d90e5e))))) (q (q (q (q (w 0x25e2f8809704d6 0x266a0c6c4b71881 0x27441b14273896a 0x13ac24f831908be) (w 0x94c2e5857112d6 0x4d437583fb05b6 0x17e4344846908e6 0x56c2a082b11192)) (q (w 0x1cbc46887291292 0xfd42ec87330c6a 0x17c404b864f0f6e 0xb642b88366826b) (w 0x17040b58c210c1a 0x1ca40ad8541026a 0x1c9c490872f11a2 0xfd42ec87330c6a))) (q (q (w 0x4d604b864f0f6e 0x1bac498898302d5 0x248409a80170b82 0x1cbc393894911a2) (w 0x3e42f885d90e52 0x253200bc5d702b6 0xf6c2d1413588e6 0x17bc2e885c703ba)) (q (w 0x150430d83f51322 0x5c135851301f2 0x25c32787b70be2 0xa3461540f981ca) (w 0x3e42e785130dde 0x25c327801704d6 0x204a04bc5f10f6e 0x36a07cc28f0fca)))) (q (q (q (w 0x28b43bd415b89a6 0x3314534416b93f2 0x80c22b89150012 0x1754332811b17ca) (w 0x4041d741dd89a2 0xf9a13ec52b084a 0x153441d42bf8d96 0x17b43f5801501f2)) (q (w 0x1f0c3f5883b0f86 0xb3e387881281f3 0x147c11980151076 0x12d40c5423381f2) (w 0xe4460818d157e 0x3e4119850f004a 0x322413c85d48317 0x9407c818b0c2e))) (q (q (w 0x3e62e98278804b 0x31e43b483110841 0xfe421d843f096e 0x8ce27885d48317) (w 0x179c1fc8025013a 0x9e411986dc84f3 0x8ce2f383f9004a 0xe213cc3f9169d)) (q (w 0x10e416bc2870586 0xcfc27b83ad0012 0xa2c0c6851f0dd2 0xfe401282790466) (w 0xf32119c5eb0bce 0x296437484cf1982 0xf42173c025163a 0x10ca1aeca0b14ae)))))) (q (q (q (q (q (w 0x2414585859919de 0x12441ae842105ee 0x147c173848f0926 0x17ac012828b04f6) (w 0x12d4004843f0bce 0xfe4119843b096e 0x62c63c81fc84f7 0x10ec21f84b704f6)) (q (w 0x62e1fc80250466 0x207a0fec2a10071 0x92a119cb7f0e1e 0x2c741fc835d00d2) (w 0xb5a125c02514b2 0xfe42ea427b8fa2 0x9ec14885ed09e2 0x251465183f9128a))) (q (q (w 0x295c67586bd07f2 0x2964012831100d2 0x9ee58e824b05ca 0x79460f809903f9) (w 0x328c13d850f036a 0x295c67586bd128a 0x1a403580bd0972 0x2c1412582e50622)) (q (w 0x940248b1d14b2 0x2f60c5861707f2 0x29245b08b4d0841 0x12fc247849311e6) (w 0xfe4012818b017a 0xbd463185ca817b 0x15ec252896a8317 0x92e665803683fb)))) (q (q (q (w 0x25ea13dc51112f1 0x1b4a150c737142e 0xb9e5a582d7960a 0x1fc43c687c50425) (w 0x2d2c0548a0285eb 0x2f1c3c14363806e 0x2c144118837197e 0xd7c23e8b4b06c6)) (q (w 0x5401b82f50d32 0x2f403142f5855a 0x65c4118bc710b2 0x137a031c4d1110a) (w 0x17540318363812e 0x28ac43e82f70836 0x84c34c82750d2a 0xab43c687f10f8a))) (q (q (w 0x1b0c04b43678152 0x295c250814b03e6 0x107458e811b10e6 0x54582887d06ce) (w 0xbf41b14367855a 0xb542c288a302f2 0x248431a888b1262 0x175439c874500c6)) (q (w 0x10644d489990412 0x9d41b3846918ee 0x28ac34c86950772 0xb1416182130012) (w 0x540548b050da6 0x17c43f8878d0f8a 0x18e13082ad10fa 0xd8e49083f91311))))) (q (q (q (q (w 0xd8c21080630071 0x1ce451584df05ee 0x222c04b89cb0e7e 0x5411b4063888a) (w 0x21f417a884886c7 0x18e1b1889300c6 0x95612a8585117d 0x138a17ac5111341)) (q (w 0x185c1f1436385fe 0x243b9853486cf 0x49c46c8465163e 0xfec2ea844f00fa) (w 0xd5e1ab842480fb 0x22221b4c0bb0849 0x1e403e4385922e 0x1f60c385ec80f3))) (q (q (w 0x222c447870f1041 0x34942878575075b 0xec63f28822875f 0x34942878d01075e) (w 0x349428783ad1992 0xc4c4a78834875b 0x143428783ad0aea 0x542ae43139a4a)) (q (w 0x3494286850f0626 0x21f42ba887a8627 0x2ccc13e8236875f 0x185c2f58491068e) (w 0xc4c1d68039046f 0xc4e06d843e84fb 0xeb630b827d0bcd 0x32ba1dcc319150d)))) (q (q (q (w 0x1c3c44743cd82ee 0x17b407d8575075a 0xe207dc57504fa 0x244c1e443d1806e) (w 0x18c14843db945e 0x9f42f682ad002a 0xa2c41b406381f6 0x3ec13e85ed00c6)) (q (w 0x11b43a18c0c80c7 0xab44248037075e 0xa1407d8261015e 0xeb4449406380c6) (w 0x1d7207dc0fb00c6 0x238427e84ff067e 0x314452427d8ba6 0xf8e4818a84875b))) (q (q (w 0xa7416282c30011 0xfce001805c87db 0xfb220cc6cf07c9 0xf5c1c6441b8972) (w 0x3a219c5390a7a 0x24cc20d416982d2 0x1ebc08d82030866 0x259c271441b8baa)) (q (w 0x2ec45681d6886f 0xff61fe841f083a 0x6820c5c18b0a71 0xd820d0c50d07f2) (w 0x26a43f2873f0aaa 0x31921b0c197055a 0x2dfc44044438a9a 0xe4e18a83930942)))))))) (q (q (q (q (q (q (q (w 0x12a60d385890e05 0x10ce00984d90865 0x170a256c8e10319 0xa02278c47d024a) (w 0x2227bcc711a8e 0xa1c53481bf095a 0xf1422444ad81aa 0x11a421243c58782)) (q (w 0x13fe332800889f7 0x26a2032c28900c9 0xf5429d44fb89f6 0x1f243c888a48a6b) (w 0x151e06d80a68a77 0x15760368c7712b1 0x21da1bfc9e306fd 0x32a22bac881150e))) (q (q (w 0x25441c7458581ba 0x164e0e485db0e5e 0x2d643fc83670fb5 0x7241c786810e3e) (w 0x164c3fa85070fe2 0x164e2c987f48b47 0x25440e781a50ac1 0x2342e1c5db0e5e)) (q (w 0x4a43fa85a30122 0x2cfc48e81ce8b8f 0x14dc46283a6839f 0x15c43f9860909fa) (w 0x2cfc3ed82a70a82 0x1a9c38f803f0b5e 0x24c1c789510d02 0x1fc426881c90122)))) (q (q (q (w 0x73a1d3c5a30b8e 0x1a9435386810e42 0x168c2688091011a 0x73e47e87f117f2) (w 0x1fd404685a30b85 0x1fc2046c091039e 0x1cbc390808d16ae 0x1fe404880930bb6)) (q (w 0x2360e787f5074e 0x2fe2049c0970e59 0x73e2ec87330c6a 0xb621d3c30b0839) (w 0x2440478b3f141a 0x23f43f880fb011f 0x23604681cf0fea 0xfc3528681071d))) (q (q (w 0x23a01fc1c9055a 0x1fe409487f10aee 0x1440468ac3007e 0x1c40278073009a) (w 0xa201fc59300de 0x19414340298442 0x1fc036406584fe 0x362e9800c811b)) (q (w 0x73c3fa80bf0fad 0x1fe2047c03f0fa6 0x1fd2048c7f116fe 0x2421c7c1cf0bd6) (w 0x23c56186170c36 0x13c039804d00a2 0x73c3fa806f00e2 0xa2c3eb404d871e))))) (q (q (q (q (w 0x1fd401f87d3009a 0x11d4552403f839e 0x13e5be883a809b 0x21fa028c57f10ed) (w 0xb32037c87d0252 0x1c6042808707da 0x48408b838100d9 0x1e82039c20303f6)) (q (w 0x185c1f9408f839a 0xbc01888b08123 0x185c3e641cd8f92 0x73e30d87c516fe) (w 0x7321c7c5d90f91 0xa244c641cf839e 0x15fe25a8abe87e7 0x73e0e681cf0bd5))) (q (q (w 0x7340e7828b0f49 0x2f543838687011e 0x1e92047c02f0056 0x73604787bd017e) (w 0x7340e7c70f0f41 0x185c3e287cd0b27 0x25c405e45a38c36 0x23c3de85a3155a)) (q (w 0x171e47e87c48b87 0xd4435f86871402 0x1e842e187b1060a 0x168c55687ad039a) (w 0x1ef4017802b0062 0x1a1459841cd811e 0xc418283510d6a 0x7343da87b10056)))) (q (q (q (w 0x23c2e387bc8b47 0x2fc50087a08b87 0x1ef4017802b0f4a 0x1b8c4a885c3011e) (w 0x7343da802d085e 0x2c1423045c78062 0x1ee423e83fb1696 0x3942e3849f0942)) (q (w 0x171e2d181cd0f6a 0x185c00183390f71 0x168c0e687b5005a 0x1ef44c081ce8007) (w 0x170c2e3879d011e 0x1f12001c0030f9a 0x1f0c3e688fd0b26 0x1ef400187ad0a1a))) (q (q (w 0xcdc0674003811e 0x1bb445341cd8a22 0x2baa0e7c3370a22 0x1eb219cc02b0062) (w 0x15c424f815315d6 0x28043e2860d0c1e 0x23c3de87b10062 0x254439389210d76)) (q (w 0xbe015802f0e5e 0x54e015802d16b5 0xc3e4802f0bb5 0xbe00187c909ea) (w 0x1eb21c7c003071d 0x1a1427c81cd0672 0x1ef439787270d76 0xbc3d087b1011e)))))) (q (q (q (q (q (w 0x24440ad402f871e 0x1cc4335815282b7 0x1ec4017879d0bba 0x243a017c0030f92) (w 0xbc48c833702b6 0x23c3de8511036e 0x1f245e9850282a7 0x1ef428881b70006)) (q (w 0xd5c263415b811e 0x3c424f80a902e6 0x19ac23e842f01de 0x1c9c39887b90d0a) (w 0xa243ce85dd1482 0xac0168031192a 0x1ef400187c9005e 0xce60a987b5011e))) (q (q (w 0x3bc3dc80a91695 0x1cc4342866b150e 0xb401885dd0e4e 0xc3e4802f0056) (w 0x135462243578f6a 0x1e7414484f71476 0xcd4198833906ae 0x6dc288815302b6)) (q (w 0x10920a9c08f0f7a 0x1ee423e84c701ea 0x2a1c17b83e1093e 0x1a141a88353085e) (w 0x176439787270d76 0xb401880d50f6a 0xbc00187c90056 0xc27a87c881eb)))) (q (q (q (w 0x13545cd861c82b7 0x2cdc06d878b0012 0xcf419f80dd0872 0x3bc1f080a902b6) (w 0x1cc435d866b06a6 0x3d43ce85e30e5e 0xbc015802d0062 0x54c3d6808f0f7a)) (q (w 0x1f3207ac0030f92 0xbc59b84250efe 0x22a42ce803482b7 0x2f8426587cd0c3a) (w 0x2a1c24f87b908fa 0x5cc0ad87b5085e 0x3c417b83e10152 0xc41a8835301de))) (q (q (w 0x23c3de802b005a 0x1aec3948949005e 0x19ac39386850e5e 0x54c3d685db0e62) (w 0x3252015c0030f92 0x3d4015879d0512 0x2cba016c08f0f7a 0x1f242ec87270d0a)) (q (w 0x1e72018c0310006 0xc43da88ff0056 0x2c22015c02f005a 0x1f242ed872f12a2) (w 0x1e9401587a10006 0x2e408a81508007 0xb623684428057 0x1d6c21f84d50149))))) (q (q (q (q (w 0x38a017c797066e 0xea2018c51109a2 0xc4201ac53f07aa 0x9fa047c41d0482) (w 0x99a071c2830936 0x12ea077c5cd1712 0xfc32040f187ba 0x45601f864281eb)) (q (w 0x16a0a9c03f0c89 0xfc324405b807e 0x5ce01f862882b7 0x99e001803f0c8d) (w 0xc46001803f0c55 0xcc601f80030c99 0xce6001803f0ca1 0xd46001803f1145))) (q (q (w 0x189a1abc0030c3d 0xc311438f8006 0x600180008753 0x2e7a1eac03f15f9) (w 0xfc5b943dd807e 0xfc011442f8006 0xfc5f540238006 0xc10944398006)) (q (w 0xfc23d4213807e 0xc01f87d88887 0xc26001830888f7 0x2b1224dc03f0c71) (w 0xfc22d44bb807e 0x13d6001853288b7 0x13de01f80030b89 0x13e6001803f1759)))) (q (q (q (w 0x14ce01f80030c05 0x164e01f800312bd 0x168e001803f0cbd 0x170e001803f0c5d) (w 0x171601f80030c59 0xbf601f800305f9 0x15e21a4c03f0691 0x1da2bcc003007e)) (q (w 0xb7a03bc003007e 0x10d216fc003007e 0x105a21ac03f0006 0x156220bc03f0006) (w 0xd822acc03f0006 0x2fd21b0c03f0006 0x139a2e3c003007e 0xfc1d644e7807e))) (q (q (w 0xfc15e43ad8006 0xfc29d40038006 0x12841c9887c807f 0x235440b42bd862a) (w 0x206c40e881f1046 0x173e1ab80f48a77 0x184223cc20308f1 0x22322e8c283034a)) (q (w 0x4ec1ea40818102 0x3ec04045ef873e 0x13ac1e085728103 0x1d343a58a150e16) (w 0xef62bb83bd0c16 0x19ba2b9c331168d 0x6f400645f38362 0x22b2006c11b07f2))))))) (q (q (q (q (q (q (w 0x107a2fec5fd198e 0x3140ae4405880a 0x454194811102ee 0x1b2436586af0662) (w 0x16a412d839107ca 0x1c842bb85ab00a6 0x28544be82e10782 0x1dec3a6874f0ea2)) (q (w 0x41a062c5770942 0x6a2065c17d0196 0xe2083c3390c4a 0x2dfc43e411186ce) (w 0x21e405f883082bb 0x185c440415d82ba 0x20c20aec61b02ba 0x5760ae85eb0516))) (q (q (w 0x41212dc6d50425 0x21ea02fc05f19be 0x4160ae881d1a9a 0x412170c57b06a1) (w 0x1be2eb806f06ce 0x57440e87ef162d 0x1bc375887b1102 0x2074387887c820b)) (q (w 0xe46037888102ba 0x180e283858d0b91 0x59c2c789550011 0x8f430181c3050e) (w 0xa7414f81fb0402 0x201a0b3c61b14e2 0xb4c3528aab085e 0x241f785cd04a6)))) (q (q (q (w 0x59c16282c30b1e 0xab442987e50a82 0x1bc440878118fe 0x57440e8197020a) (w 0x59e41883910c36 0x3274160814111b1 0xc1421b423d844a 0x26a41a883d50642)) (q (w 0x10bc352873f079a 0x9fc1468807007a 0x4546af88d90386 0x65c3c0812d0282) (w 0x154c2aa8c7f10a6 0x8f430188790952 0x1f942a081671062 0x2074387887d0c36))) (q (q (w 0x1bc440810502ba 0x442c88c148387 0x7ec5c780330866 0x8f430181c300da) (w 0x20c40b384b9020a 0x21f43f285410c36 0x22040ae881d0e1e 0x2bec077401180de)) (q (w 0xb0c2c7800907de 0x1f942a08011058a 0x20c4387887d0c36 0x1bc440810502ce) (w 0x4601c815d103a 0x1774037c72b0425 0x44486887e81df 0x17743c0806e820b))))) (q (q (q (q (w 0x22040aec01110fe 0xc3c1f4836c82cf 0x79c11181e88387 0x6bc51d816c83cf) (w 0x1b4609830b03ce 0x5b602282890386 0x13ea0e1c78710e1 0x9d405484e305ee)) (q (w 0x56c3494223855a 0xa2451d828282b7 0x94e2e9841e847b 0x312a13fc0b10b9d) (w 0x9140e042c181f6 0x91624e805c8383 0x100c125820313f5 0x774268856f1752))) (q (q (w 0x141c125c0390582 0x1d32160c83b0fd6 0x144c44987370612 0x21dc0c287950696) (w 0x6160088889104e 0xf64141817112e5 0x2afc44b80d5156e 0x1fac205818507f2)) (q (w 0xb0441d8aab051a 0x125c41d41719ab2 0x91c2a0807c830b 0xb040b88185070a) (w 0x1c0203ec83b051a 0xd1432b835f0286 0x2e9442e802510ee 0x22244e38515070a)))) (q (q (q (w 0x340203ec07d1302 0x269c17b86830f06 0x1f41a580bd06be 0x20ea0a1c889070a) (w 0x1e441d4171978e 0x5c4625847d109a 0x50e0a1889b070a 0x50c0c2c0bd0689)) (q (w 0x16c367424782e2 0xc2609982c187ca 0x34041f087a71a81 0x1d3c39089f90b5a) (w 0xc64524849f0c16 0x97441d8047070a 0x1f412388271126 0x2d1a190c3f91136))) (q (q (w 0x27e42d683310a9e 0x1d3c38f8b6d1262 0x9741c288d1142a 0xd1644484a91126) (w 0x19c419283ad0ded 0xd14275832110ee 0xe1403e88110f2a 0x22240a184a90022)) (q (w 0x612123c247104e 0x50e0a182470696 0x6160a180bf1075 0x6140a1824b1075) (w 0x1be428683328287 0x23f40a14185946e 0xfe413b809c848f 0x186c123895d00fa)))))) (q (q (q (q (q (w 0xea415f424b8286 0x28f435a858706a6 0xc0c1af80510852 0x269c21b82f705f2) (w 0x209c01e824b10ee 0x25740028d5910ba 0x1f440887950c36 0x91c44481430b4a)) (q (w 0x1f61e8803d9076 0x233427689d311e9 0x1b4436b851511ee 0x2bc4ef84131a02) (w 0x21ac37288110092 0x278c41d828b007a 0x17420a1c85d1112 0x50c06a8abf093e))) (q (q (w 0x278c647887701be 0x1f4008885d1112 0x20ec05f883b0516 0x30c40b184128287) (w 0x1bcc37d86850db2 0x1b9447e8d0682c7 0x209c447803d10d6 0x51451342478286)) (q (w 0x35450c8be90212 0x21dc025883b051a 0x91c44489e3191e 0x1f4008885d0286) (w 0xf40a18cad007a 0x50e0d784788213 0x51614582fb03c1 0x1a440bb825f05a1)))) (q (q (q (w 0xc742c483a90b46 0x6944bd84ef09da 0x6440cc826d028a 0x18d42fa888911ea) (w 0x1b5c36d88f7119a 0x1c05784130da2 0x1e544088049195a 0x21ac41d86e510ba)) (q (w 0x31a4003c109007a 0x323c0128876828b 0x17d44448145070a 0x42403e801110ba) (w 0x23d2084c83b000e 0x1f400886e502c6 0x21ac41d8007051a 0x1f643b885d007a))) (q (q (w 0x2afc141848d18b9 0x37c06a8ab7112e 0x4240258d5900fa 0x1e41d8007051a) (w 0x28ca025c9170ba1 0x222419580bf05fe 0xd2c435828d0096 0x12e515803d000e)) (q (w 0x13e420980e705b1 0x1f636a83db08f6 0x1f4408804b1075 0xf4449886b0f2a) (w 0x15d43a9863500a2 0x1d3434a8c310186 0x12e35888770022 0x11bc208812f0895))))) (q (q (q (q (w 0x1d2c329874d0daa 0x37e559889280fb 0x14403e8a2b0096 0x443a686d51596) (w 0x452025c03d10d6 0x28ac3ca804b01be 0x1b54565805100fa 0xf443580110e9a)) (q (w 0x37e2fa883a8097 0xa6406f8ab5104d 0xc9c1dd83c11112 0x1c842ba804b0af6) (w 0x1d2c3a786950e16 0x183c43b88930e9a 0xdc426404b80a2 0x2bba025c03d0096))) (q (q (w 0xcc44fc825d0d92 0x17040d3860b094e 0x146380871d0e96 0x2cac17f827f0b85) (w 0x1444b284e31566 0xd2c3ca8889070a 0x21ac02582450022 0x1c6ac8893104e)) (q (w 0x1c01e8229007a 0x1c0b8883b0096 0xf463f8006807b 0x1f0c28c8290800f) (w 0x18c201ec6170bd6 0x3534423809b0a82 0x12e094811101f6 0x8e41b9838f0d15)))) (q (q (q (w 0x26f429385290eb2 0x1bf447b87090d3e 0x219c50280af0de6 0x4431882370a82) (w 0x3ec30b89430122 0x131413081111116 0xe4094803d0096 0xf94457409b800e)) (q (w 0xea435886cb0652 0xef41b98371018a 0x1ff42a1832f0a86 0x26c4118821103e) (w 0xf44a1811101f6 0x244008834b0252 0x185c3e18519098a 0x12c409403d800e))) (q (q (w 0x146401e894f002a 0xf600381290f86 0x5ac18284a11685 0x20ac2a084bd1382) (w 0xd9c318823701f6 0x945e280110072 0x4a400a8617129e 0x133c25883f68097)) (q (w 0x2974456817f0992 0x62407489e716ea 0x12c30b81290902 0x20ac4ef882c8097) (w 0x25043fe40918ffe 0x277c405880d170e 0x15041b38129060a 0xf402586170c62))))))))) (q (q (q (q (q (q (q (q (w 0x250440b409b800e 0x4a442c88571a9a 0x219c4a084bc81bf 0x4a41b380fb046e) (w 0xf406f809b0c2e 0x244003861706ce 0x12c31882370a82 0xf601c8007007a)) (q (w 0x10aa025c633102d 0x4bc0894091832e 0x37e05788028137 0xa8a073c6a90ff9) (w 0x3a6538820302d2 0x5440680911045 0x26a439f86990466 0xdc008846d0123))) (q (q (w 0x110462140fb8816 0x25d428082910b2e 0xcdc26881ff0bda 0x3ee20580fb0a1a) (w 0xa4462380fd127d 0x8bc2f68359049a 0x3f6286833703fe 0x3f404b82330761)) (q (w 0xb1a07dc40b01f6 0x1cec0048c070972 0x130425a84b70baa 0x73c05f86ed16f2) (w 0x2ab419b81cd01a6 0x2f1c46040fd8a32 0x102c07d80fd0213 0x98207dcc7f0be2)))) (q (q (q (w 0x1cfc36a89b701ce 0x128401640e79352 0x1c3c40d402d905e 0x542a2802c81fb) (w 0x3ec63f80370022 0x2ed407e402d8816 0x11b44c587391242 0x44620580370022)) (q (w 0x44236802d01cd 0x2442058c7f006e 0x31fc01b801108da 0x19f4406402d8816) (w 0x2fc4174091802a 0x442f88bb5062a 0x2444c587391242 0xdc008846d005a))) (q (q (w 0xe420580fb18fe 0xde30d8614805b 0x17c4008846d009d 0x102c41b83d1005a) (w 0x20ac45b873e809f 0x4423682ad0bf2 0xb420588fd00ba 0x44401c404f809e)) (q (w 0x2aac30d8025002a 0x2942012c02d009e 0x2fc008889b08da 0x186c00a802503e2) (w 0xb42f8840b1556 0x1ecc3734025809e 0x443a4846d015e 0x102c2f881f100be))))) (q (q (q (q (w 0xb40128049009e 0xb4528853080bf 0x44236805f004a 0x37c2a6873480bf) (w 0x94008805f10b2 0x17e20583d1005a 0x24602f840b040d 0x200a06fc59b0021)) (q (w 0x12c0cb89f70856 0x37c39f86d50d32 0x186c0028025005a 0x44236805f009e) (w 0x34408540258122 0x12d461d402d82fa 0x12e2e9843f087a 0x202a027c2350acd))) (q (q (w 0x94416405f815e 0x81410b85328123 0x213c04880051032 0x2db451a861b18fe) (w 0x28ac50a89211262 0x17c44d4873f0e72 0x218c02e88610ef2 0x24c42994005804a)) (q (w 0x285449082170b82 0x24639f87391456 0x37e4988b6d0661 0x1d3434c842f1525) (w 0x5cc07a865d01be 0x31fc2548485109e 0xab43bc8819040a 0x14238847310c6)))) (q (q (q (w 0x17c451a805d10c2 0x25fc4164005804a 0x942f88a35000a 0x18c1f18884800b) (w 0x1cfc5c586ff1106 0xf0a02ec0971152 0x18e502882103de 0x18c63f8b7f1659)) (q (w 0x1cfc50a8a2b000a 0x25c45487391242 0x1bfc4eb405d80ba 0x22a439c892100ba) (w 0x1e4504405d812e 0x11f41af8b4b07f6 0x2ed439e801080c7 0xc5446080630022))) (q (q (w 0x1742f8889b017a 0x1bfc08480050dfe 0x17c446040e78be2 0x296413c81d881f7) (w 0x2bcc6a088d9160a 0x63409587af0012 0xfe4139844f01f6 0x26a2084c039017a)) (q (w 0x4412984690116 0x22e0878127013e 0x3c40fd85410a69 0xb1403681f30012) (w 0x1e405c86d3061e 0x2364510841f083a 0xab42f8849f0116 0x27e2ea844f0f5e)))))) (q (q (q (q (q (w 0xb1400481810231 0x107c05b80b90da6 0x24dc46c82bd1442 0xaf404540f18be2) (w 0x2c3a045c5f1024e 0x107417b8a871632 0x1fac51087490a76 0x147c00882bd0646)) (q (w 0xc5407889371136 0x113c2ea808b0be2 0xe402e81090f5e 0x42045c00501ce) (w 0x226c031832305e6 0xc54045849f013e 0x17401c85f10212 0x2ea44fd408b800a))) (q (q (w 0x46c20d82030ade 0x17c404585d307f6 0x230402e8039000a 0x1c9446e408b8be2) (w 0x27e30d85e7030e 0x1d34515821706ad 0x26a423980f501be 0x12a40cb85530122)) (q (w 0x1db441584850fca 0x440738c7f1026 0x1740458037013e 0x163c0194091800a) (w 0xa9415182c5044a 0x23740fd8421160a 0x123c2498c77120a 0x186c55585d5011e)))) (q (q (q (w 0x131a019c7af00c6 0x16ec01a8493027a 0x106c10188dd0b62 0x1ebc01985d30236) (w 0x179c04880630072 0x17c4045861b18fe 0x106a01ac05d000a 0x22142a080330ba6)) (q (w 0x17c440f82330fca 0x1402e8063006a 0x15341c981f28067 0xcc37f8885017a) (w 0x18c01a82ad0be2 0x84a002c00500ba 0x1401c40338d32 0x8cc63f8884800b))) (q (q (w 0x20cc01a8005178e 0x30e42614005806a 0x25244b68222806b 0x65c2ed872912ca) (w 0x18e002803c80bb 0x1cac2ed808b910e 0x18940a9408f8d4a 0x30d413a81310356)) (q (w 0xa9c30440918f0a 0x16b461b8060813f 0x242073c25d08d2 0x182415380919822) (w 0x39c38f86811786 0x15341d185511112 0x65c0e484690a82 0x16bc5c1871e81cf))))) (q (q (q (q (w 0x221412e819701ce 0x30dc44440e7811e 0x1c842d680610a9a 0x11a404780e70d36) (w 0x27a047c88504ba 0x1c3c2a0888908d2 0x1cbc4a88bc30122 0x1ccc31a89651566)) (q (w 0xe6c2ed872912da 0x221c5e581c9032e 0x23e442808f00c6 0x1f9444381291111) (w 0x218a048c08f1796 0x138c09c84f900ba 0x1e14156855504ea 0x1ca44b68965032e))) (q (q (w 0x2e9c444405d8bb6 0x244047884500ba 0x2384189405d8116 0xcdc284891106b2) (w 0x6400e81d0811f 0x761588d3a8033 0x2e8432582df04e9 0x1c3c41b40918d32)) (q (w 0xa3c40988fb013f 0x27a073c7c31076 0x2acc13f409f8c36 0xc1c17f89650b86) (w 0x141c387826881e3 0x204c2f3803d00c6 0x42e30b8109978a 0x20ea073c0e70bd9)))) (q (q (q (w 0x204c084810b013e 0x27c5fb8062813f 0x27e08480e70bca 0x39e01e86ff01f5) (w 0xd441d482f909bd 0x2f44178b3d021a 0x94416876d1056 0x1ce44908a2b0a9a)) (q (w 0xf441b88ab0e7e 0x3cc0bc841681f7 0x28ac2a6819904e2 0x22ac39f876d0cce) (w 0x27c3ff88fd106e 0xbf2079c03d01ce 0x3cc05584e5055e 0x72419c863d0086))) (q (q (w 0x3ec1a58a2b0a9a 0x2cf43a28635079a 0x1a643b687391242 0x23f441b88ab0e7e) (w 0xf4073809f0ffe 0x1ce4490882f17b6 0x39c47e88371156 0x2cf45ed8351007a)) (q (w 0xf3439c8921105e 0x20dc45587450c6a 0xf404f87ff11fa 0x12fc202404381ce) (w 0xfe40d08a371232 0x18d41e680fb0086 0x179c41b88ab0e8a 0xf4012882d11fa))))))) (q (q (q (q (q (q (w 0x39c287809f0ffe 0x23f401e8837059e 0x17c401b8af88087 0xf40218833013e) (w 0x13bc11d8106806f 0x2405b80ca8087 0x1140f283b50362 0xc3c05c806c813f)) (q (w 0x2e608d841d083e 0x310a073c16f0c25 0x14f429c88bb07ae 0x11dc09b85fa81e7) (w 0x1ca44a481ca81f7 0x426008887f0bb2 0x2cf451786790661 0x21fc2ec87271242))) (q (q (w 0x1e0408480f50022 0x252449480fb009a 0x153443685d90e52 0x22a2026c01110fe) (w 0x1a3c12f40fb812e 0x42e2e084348213 0x43e4f4821b07fd 0x232088c5530229)) (q (w 0x1cc004837d070e 0x412039c20103f6 0x13042e5408d893e 0x41613185410b92) (w 0x88a089c3fd016d 0xd540b34119832e 0x2202094c08d10c2 0x4443f887d1976)))) (q (q (q (w 0x2f2416387e68257 0x80c015413782c2 0x15ac03680310f5e 0x1d5c1cc81370f7e) (w 0x2341f680990442 0x94a015c1b70a22 0x131c350823d0dd2 0x21c1f5848b038a)) (q (w 0x182204cc1b70a22 0x23424880990056 0x58453e8ca08057 0x14ac3df830f07e2) (w 0x6dc288808d0056 0x65c5e1402b9086 0x176c3978951034a 0x27ea04cc01110fe))) (q (q (w 0x80c5df81a300ce 0x1344465811b0ab6 0x21f44218a4710f6 0x1ca44b28099103a) (w 0x4ac015881d0bb6 0x2184008887f10fa 0x17bc26f402b9062 0x21ec00b89a91396)) (q (w 0x5e008887f0f02 0x13442b081bd0805 0x25944a48b01002e 0x20c443f85db0e52) (w 0xd5444085090022 0x5e015808d10c2 0xae008892510fd 0xe9c05c409990fa))))) (q (q (q (q (w 0x4a404c40b98236 0xf5200bc01710f2 0x1ca45d589490422 0x18d461c85f68133) (w 0x1ca439980991292 0x22045d388428133 0x182094c87d02ba 0x9745688197069a)) (q (w 0x444f0887e80c3 0x21ea095c6090a82 0x53209bc87d158e 0x4dc36381430236) (w 0x1c9c490883105ee 0x18242a08061103a 0x2594397872112a2 0x2e9c43e85db0e52))) (q (q (w 0x4ac0c8801710a6 0x210c44088611486 0x150426f801110fe 0x21844408a430c12) (w 0x21fc2ed872912ca 0xd7452c40618022 0x195c18c886d1582 0x20c4046857712fa)) (q (w 0x21845d3887d1486 0x214c2ed872f11a2 0xae4008887f002e 0x4ae440884300c2) (w 0x148c22b891503bd 0x46c0068be50406 0x4de2af84d11196 0x16dc2948b3d00ed)))) (q (q (q (w 0xebc2a1878712d6 0x4ac43c813710f6 0x248455980610a56 0x1ca439389650e16) (w 0x22045d3887d0bb6 0x4443f883110c2 0x17e200bc843002e 0x25243c082ad0132)) (q (w 0x4443f85db0e52 0xbfc1c74017802e 0x110a04cc41300c3 0x164a095c40d0eb2) (w 0x4de1e580b109ba 0x13600b804d0251 0x1ca44b2854f1399 0x21fc00b81290bba))) (q (q (w 0x110c2ac413d8022 0x259402687811566 0x24a4399863517ae 0x5c09485dd0e52) (w 0x13609e801110fe 0xae43c802b0251 0x110a09ecc2105b1 0xc1456689350006)) (q (w 0x1aec39489651566 0x1e04001c5db0e5e 0x4443f88530252 0x2c42444145802e) (w 0x21fc4298145029b 0x5160ae80170022 0x21fc2ed82ab12ad 0x5d42e341618022)))))) (q (q (q (q (q (w 0x24842138b3d02c2 0x21fc09485db0e4e 0x4aa094c04d0022 0x201c5088acd073e) (w 0x2343c0895b01aa 0x176c394896d009a 0x20c4008887f002e 0xac094814502ba)) (q (w 0x29a453089e88023 0x5e06a8abf11c2 0x31a015c0c901d9 0x1364514404d815e) (w 0x31e0898766811b 0x212a064c9a30171 0x2fc51a41138072 0x4a64bf8007004a))) (q (q (w 0x4a4095c5f10079 0x516546806c8253 0x219c012870f1031 0x4a447e8007004a) (w 0x1400340258256 0x18a002c12b004a 0x2bcc003c047030a 0x169405e8bc704e6)) (q (w 0x1a012c3f9031a 0x1400a80bd178e 0x2741208904800f 0x23f430d8c7f1556) (w 0x540128006802b 0x1e00283f90baa 0x3a200acb7b0ef5 0x232c2b7811b1752)))) (q (q (q (w 0x3f400a808103ba 0x17c400880050bae 0x1c031854d0b4a 0x5605f8062800f) (w 0x77404b4007800e 0x208c3f280050a82 0x1c00a806311fa 0xfe43d78ae6800f)) (q (w 0x2efc12881a2802b 0x1c01e402588f2 0xd7c08e85ec800f 0x1400383fb0baa) (w 0x17b4289889e807b 0x1c0c48005007a 0x18e23e8b1e807b 0x240318b051695))) (q (q (w 0xa3400284f10586 0xa34173803d000e 0x1c0c48005007a 0xf423e8078807b) (w 0xe401b8005000e 0x1e0058858800b 0x2e10082c30339 0x14da01bc3110e31)) (q (w 0x223201cc53900e6 0xf6002889511c6 0x17a2031c0051309 0x1450a872b0bb6) (w 0x1e628b837a80e7 0x1472027c04f09f9 0x14291409d800a 0x2fe002851a817b))))) (q (q (q (q (w 0x21a2074c005101d 0x1443a40fd800a 0x4a6002885a823b 0x2242095c0051129) (w 0x1441c415d800a 0x58e002829282c3 0x1e420b3c0051119 0x144124169800a)) (q (w 0x5c6002829482df 0x1f3a0b9c00503a9 0x142904175800a 0x606002826a82fb) (w 0x11520c2c00519c9 0x142334187800a 0x64600285b48313 0xfa0cec0050bd1))) (q (q (w 0x144f9403f800a 0x134c06d8286800b 0xa0a0d0c4d5037e 0x78a0d1c0d50512) (w 0x142c0d6897905de 0x8fc0d981a2834f 0x68e1f988e1157e 0xbd40f38c1f14d5)) (q (w 0x31d438641b1836e 0x6ce2888c950362 0x420dfc4630021 0x14440d841c588be) (w 0x35464a41b1808a 0x6dc02281b28397 0x5a2016c045005a 0x13541e741b392d2)))) (q (q (q (w 0x76624c8b7083ab 0x90a0e5c2890395 0x134447741dd89a2 0x7861fc845c83bf) (w 0x9fa0f1c01f09f1 0xbc4095401b8036 0x79e30c82c883cb 0x164a017c1cd005d)) (q (w 0x2d1420b41cd803e 0x6600c849a83df 0x420f8c3fb0021 0x20c00841ff8802) (w 0x80e1c180108107 0x42103c38b0021 0x11f400842118712 0x88e23f80108437))) (q (q (w 0x42112c4810021 0x12bc00842298906 0x8ce2588010845f 0x4211ac4b30021) (w 0x4940084237890e 0x47e08f8010824b 0x42093c1270021 0x1194008423988c2)) (q (w 0x8f6222838c8023 0x782007c445001d 0x23401c41e1896a 0xbe572802e8073) (w 0x3c2120c3f90d71 0x14ac1f6401f803e 0xd941f883eb0faa 0x285c39b40f1808a)))))))) (q (q (q (q (q (q (w 0x7c40f3424392fa 0x5fc2b18600848b 0x5fc11484c6848f 0x2dc06585948497) (w 0x27c115819b0b96 0x1141fa86a104ca 0x16b204fc4ab066a 0x2f62065c5ab073a)) (q (w 0x66e2ec87291252 0x93626a81bd0b79 0xa0a128cc110b01 0x219a051c0e30146) (w 0x150c0ae40e39506 0x352c11c425f82ce 0x42130ca65125a 0xba134c1c51a6e))) (q (q (w 0x10e4306402f8a12 0x9de093801084d7 0x71213cc1b7080d 0xbac589427f8106) (w 0xfbc11984ca8507 0x88c114806c850f 0x6045d381128447 0xa2e09c84428303)) (q (w 0x192146c1270471 0x314c14040658536 0x89413f428f98e2 0x3860708a6884ff) (w 0x420c0c18104bd 0x8cc0e2425f823e 0x88c0e242918422 0x13c2f9821d0106)))) (q (q (q (w 0x8761088536809f 0x20c05a82070021 0x2d608f86c302a2 0x33e06786ad0879) (w 0x54629b820300d9 0x872111c49f0389 0xb8210ec4d10b2e 0xd6447342938afa)) (q (w 0x294a14ac23f11c2 0x135c29b429989aa 0x1c4c093429b840e 0x712157c11f0536) (w 0x2c9421142118422 0x8e446b86c0857b 0x1804302822d038a 0x1b1c09f82bc845b))) (q (q (w 0x12b209fc23703e2 0x182211bc57f02fa 0x1b44d1841f0296 0x7c420f42bf8ad6) (w 0x8e41d28cb48593 0x7c41648b050022 0x5e60bc847a859f 0x5ba000c0010cf5)) (q (w 0x9a416442d19a9a 0x1e3c172824085bf 0x9061fc841d0c12 0x2ed44388ac710e5) (w 0xb862f187271242 0x832014c02907d9 0x1072173c1f11482 0x9860f8826904c2))))) (q (q (q (q (w 0x7dc2298071001d 0x7de507843c801f 0xbae0088a650471 0x9860f88261083d) (w 0xb4c16a817702f1 0x5e6582823882ef 0x235c56a8b210021 0x7c4248852b059e)) (q (w 0xb4e65a8238859f 0x7c412f811f164a 0x71458282bc84bf 0x1244307849f0472) (w 0x1774393892103e2 0xbdc60784de857b 0x259417083f9083a 0xaf424885db0e52))) (q (q (w 0xbc65da882e85df 0x17743938921057a 0x71c69c8274857b 0x295c64088cb017e) (w 0x25b412082a70296 0x1240b185db0e52 0xaf459b83f90152 0x1260b0849105de)) (q (w 0x12205fc3f903cd 0x2c1417540499326 0x12440f8841d113a 0x24f411c41c785c2) (w 0x12440f8889d160a 0x19c06441e79242 0x322033c6c70d86 0x19c0a582b714ae)))) (q (q (q (w 0x2ed43b34067960a 0x124248882900ce 0x1c9c0f38921038e 0x2e4430440c98bb6) (w 0x275a0f3c52b057e 0x906491860f09e6 0x2cdc12080671051 0x58402484910192)) (q (w 0x133c0a38b5c8193 0x32430c83f502ca 0x2da024c4910092 0x80c16480c997ca) (w 0x83422780c682cb 0x2c9c0e240c78922 0xbc4164c1f1057b 0x2484248860f093e))) (q (q (w 0xb22177c5db0e4e 0xfe40dd42f1845e 0x176c393892113ae 0x124402482ef14b2) (w 0x2c94482853c85e7 0x297415d821f05eb 0x1b1c45680c705f7 0x296458e80bb05e6)) (q (w 0x12424882ef084e 0x4c609882d4818f 0xbbe36388ad05f5 0x31e4c980c702c1) (w 0x2f3c496822319e1 0x3c39380891242 0x2dc2ee8071059a 0xc2c304822b0442)))))) (q (q (q (q (q (w 0x107405d852b057e 0x124248889d12b2 0xb840f84071818e 0xb84130407180e2) (w 0x1c624880710113 0xd0c4ac85fd199d 0x1c441482e70447 0x58406380490922)) (q (w 0x1c412080c680e3 0x8e445d8cf28483 0x23c411e822f146e 0x13640fc853d0a72) (w 0x1b41fc8223115a 0xc2c05b80bb03b2 0x7662488a59163a 0x1c40ec824102c1))) (q (q (w 0x133a038c0c70092 0x1c430c83f5048e 0x1262488049018e 0x8841518b05083d) (w 0x295c3a3407180da 0x1ac1d98423160a 0x2ed4106406b80e2 0x1b1a063c1f100e3)) (q (w 0xd0c24882cf04be 0x2ed4492886e83b3 0x1c9c49088cb1312 0x1c40e381d90bb2) (w 0x1764393892103b2 0x4fc1694071838e 0x124417682df164a 0x108c5928010827f)))) (q (q (q (w 0x5e20a5c14b0282 0x180417a8423196a 0x297415d88ad043e 0x4fe248813f0296) (w 0x24840a5cbb51081 0x4fc0bcc5d90e4e 0x248406381c700e2 0x1822038c5d90e4e)) (q (w 0x6e407b40298052 0xa4295830d016e 0x8d411980090586 0x2c9444e82c90022) (w 0x1244038841d0092 0x1dec0e18872818f 0x32209fcd251246 0x6ec09f85fd07fa))) (q (q (w 0xbdc44e8347018e 0x1244038841d164a 0x9a417782e0818f 0x107405d8b25018e) (w 0xb9c0388491113a 0x1824533806a80e3 0x1ae24882cf03b2 0x1d7c17c8257007d)) (q (w 0xf6c0c081671682 0x1284045831f1196 0x4a4074806b11aa 0x14aa035c11d02ba) (w 0x90c30481d702ca 0x316419185410302 0x6ec17b808b0aee 0x1ac44e841d0176))))) (q (q (q (w 0x4740ae81290922 0x1ae03880490226 0x7b42948af513dd 0x63c0c081670102) (w 0x2f405181db0286 0x2354045800d037a 0x12842e9815d0252 0x46c009811d03e2)) (q (w 0xa241658c94818f 0x1d3434a800d017a 0x22a006c1f1176a 0x4a4063800d11aa) (w 0x1240f8811d02ba 0x36038806b0226 0xc3c0338b0503cd 0x17fc04e406b883a))) (q (w 0xa0c08080ff06d6 0xfac11981c5098e 0xa4007822b044e 0x2dc0dd81e7057e) (w 0x182403582230176 0xc2c187889d0a56 0x7c491083a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,19797655556),(1,307045703918187182066483036164),(2,128658296471663),(3,1080992566852034632),(4,13825851550),(5,72846562340409222574235817),(6,1139542661483110600),(7,76473413487162858726187191),(8,990907380299677786),(10,1058464124227739799),(11,71939609662749817034956953),(12,960730933800335960648701935640),(13,382847754197893141),(14,1441220606476812317),(15,1878063172725284905),(16,1720437187243892823),(17,46733874995228),(18,76473229051234672423780515),(19,8892402627248079167657),(21,10331428729254771400729),(22,8523301086746266378393),(23,8892371093253520957593),(24,1058472919515340958),(25,20737662980),(26,21475827757),(27,201765618565150),(28,8781713157805590405275),(30,9298212921440498843690),(31,540474840667504670),(32,145140366901257),(33,13208332670423309549598),(35,11275534473),(36,16980287670),(37,1035952723295010966),(38,1252047427666632725),(39,39549299815332107394865318130586296410),(40,125732454699534682495189033),(41,1914091971288031279),(45,1842014031989407748),(46,126450683060265),(47,1053925882802642965),(48,218258762932228),(49,1135035764393836612),(50,64684431255918979614818459),(51,626468692387831548229272666261),(54,13691617436),(55,25301065732),(57,1896147400223670310),(59,3505219181913106120747),(60,596756620066324459212292563097),(61,25636429871),(62,1724930340437008413),(63,873801142919995547),(64,131957099790447),(65,14161297498),(68,72544183244013826613919865),(69,15436021862),(70,1071986469458370723),(71,1085494518219350199),(72,8539917010022954344311559190577188),(73,128651250049084),(74,1153060609002922204),(75,15704498285),(76,1788115974747226116),(77,155033153003541),(79,596757225156446080280483405977),(80,106663500800151),(81,64685316749181261339476120),(82,968380583385440407),(83,7748506298356499398804),(85,1387177407123005465),(86,544986138151198745),(89,1243039678521868309),(90,581898316321025566623774482522),(91,959373384130699413),(92,990909029500158114),(94,131957033337000),(95,139104395911381),(96,116558702772373),(98,2292179711394321954397938092548100),(101,1657386792661917744),(102,56630956449865),(103,596757225156486620376194162841),(105,8560329699925943459990),(107,633898146455076178234317283486),(108,968380583385489559),(109,968380584794800279),(111,1752110268680986670),(112,69823362144992927981748376),(113,1080992567657341012),(115,120960239001751),(116,10201530392),(118,153933574250518),(119,8389599236),(120,344405636241117886334930054898360427790489),(121,72544257098552912827990183),(122,1747438439814627332),(123,855784545655660693),(124,1049465722005807257),(125,25503285373),(126,14228062292),(130,72846562326918214364504173),(131,351306062387011614),(132,14315177831297999798312),(133,8458710699116233602738718129750020),(134,227056735150159),(135,589329282098915525123791765671),(136,14499703851815465615364),(137,1523832),(138,1769956437951479812),(140,14021128946825689014313),(141,14295916706),(142,14362280022),(143,102814874558554),(144,873801142920011931),(145,186922681532453),(146,102815008776282),(147,873801142919979098),(148,13422755912),(149,16912449656),(152,175925887213589),(153,21475229725),(154,563016479982190621),(155,11363739344889083830276),(158,210028196134943),(162,71939794188743397942329500),(164,1720513612228640892),(165,210021083725915),(166,66526158331933),(167,1135039055815188583),(168,71939794188743395593388122),(169,1783467236833591300),(170,1135035764393869433),(171,18791727109),(172,12766416964685570588700),(173,1373639670742876164),(174,16107110512),(175,8892402629445491703964),(176,1491064),(177,12416630936),(179,15704457322),(180,983045),(181,4169459615997104939049),(182,574468561166168297214259200153),(183,11275272232),(184,12416516248),(185,72544330867512608388858041),(186,138554573111416),(187,96718234884653548738650116),(188,117660227412059),(189,1297054836638056472),(190,927846539149631608),(192,15704457325),(193,8892402629447102455981),(194,131952670539884),(195,1135035763185582140),(196,109959216537669),(197,4888650045274046785122026651254952),(198,118211594346655),(200,116561655300165),(202,23019085911),(205,66526158397517),(206,13208949749344904347686),(207,103916332425365),(208,8523418197379478118575),(209,118209782292633),(211,8892402627245260595369),(212,161631296618535),(213,161635054764071),(214,8892402627246200119465),(216,72544072477964496748748953),(217,1736709),(223,999920077112557658),(224,100067035119783),(226,999920077649821786),(229,1040449723704877209),(230,1387155419105099796),(231,1040453574143320233),(233,68725651447876),(234,1040449724912836771),(238,1058473471284469929),(239,1058472920455176358),(240,127008023158991),(241,46733875052572),(242,138549740404844),(245,122608902586519),(247,1770110373874466844),(248,14295916634),(249,68726725263420),(250,66526158290981),(251,118211594076281),(254,66528037527631),(255,14430134362),(257,129206375243866),(258,116559507521573),(259,129206240960602),(261,19998842923),(262,117112149319766),(263,21475205157),(264,8670969634721139122266),(265,28186746884),(267,195717969240100),(269,14832803930),(270,1062978720179544154),(274,16980353114),(276,14832345178),(278,9445872498505571516506),(279,14967038042),(281,14966972506),(282,14966579290),(283,69823399128555268313653368),(284,999920077649428570),(285,196819494158383),(286,927853687049044059),(287,14967038126),(289,508963388849315910),(290,139104395894874),(293,999913477022883930),(294,1044962119492493475),(296,13209309967487582306351),(297,124809335447700),(298,68726657769513),(301,22885146628),(307,220457316237342),(309,213880648065054),(313,118211795869897),(315,66498668621149352527937626),(316,594281949577759693730550759593),(317,8781690634857973473449),(318,8781695141207319666846),(319,1139532765072736346),(322,1080992567657357396),(323,9445818454209658617946),(325,37480131907816965250654212),(326,67103500501866938325287002),(327,8523364149236147355831),(328,1058466872805679194),(329,215511863255070),(330,8560329699924332789913),(331,8191345271159337296032),(332,1071984270166532259),(333,1071986469458436186),(336,508963388849315878),(343,72846562344939210748944474),(350,8191345277757145284698),(352,24483625881584896529629188),(355,103366643802266),(356,999920077851131994),(360,92367030722667),(363,1135011572252606613),(366,12027664488512367419461),(369,1878041731241902147),(371,14295916665),(373,8634067133876034289754),(376,990910129817321562),(384,544985588395778121),(388,792306108768524960832237699076),(392,224855362748446),(395,6107619398),(402,1612349146651091011),(406,12027736550504854519879),(408,213860246470686),(412,217708537167902),(416,963883583378350274),(420,1747458785141817348),(424,215509513912350),(427,26105888772),(428,127558852731075),(430,968382782006034581),(432,563000536660779012),(433,195718774546468),(436,990909029164490905),(442,3320792278522405650501),(447,13209003792540432826438),(455,26642759684),(458,1558297154224234522),(468,26374324228),(469,8855405546412485181637),(475,13135162754350449524821),(476,188029843759191),(478,508966138702258255),(479,25636249679),(482,1558296054712623175),(483,188023938146383),(484,188022327074841),(485,66526158290973),(486,175930249306137),(490,28110846098317549125206020),(493,5838725145),(494,3800421131387498905604),(495,8781690621113876734121),(498,1513254010252525640),(499,1513271052884099148),(516,131407411994782),(524,1837513183423201352),(536,229256563744853),(538,8458710628695492840857334798581764),(544,1040449724912754841),(545,37480131907816965250711556),(550,1477242805352472646),(551,15772303523),(552,900822191330762837),(556,195721190613069),(557,351306061715800087),(572,1058448727910678691),(573,34155032438489284604035076),(578,8388976681),(580,66526158331924),(586,16980353196),(593,1540281106178498585),(596,6912598057),(597,1085478024403820697),(598,8523364149236147347609),(604,16913113277),(605,307042983687591149205452980228),(609,175929981501485),(614,69823399079017321680060566),(627,117278939093348055045603332),(634,7464768567526741948844504399462428),(635,1531270605033406484),(639,8707921675710759395486),(661,139101912670395),(665,108202661236105552874160132),(675,64987511310596220048851092),(684,1531274456545460228),(686,959382182841122972),(688,1085496718383702182),(689,139104396091548),(690,1080992568865398896),(692,8781708649255744790698),(694,911225422852347127172663181384),(697,2988723862498156331038),(700,487343506567247187186581048210431412592644),(703,968389382498607257),(705,131957100691577),(706,8818602140153620652183),(711,132507192090782),(714,132507192058014),(718,1085496718316200105),(719,196819494232137),(720,68727597604893),(721,3800358080992715718660),(731,199019188805706),(732,999920077515235481),(736,210030746722383),(738,11363536659263063752708),(739,1720424541450518558),(752,27985420395),(771,175925887213593),(784,27985420396),(786,3252519),(794,3547457),(795,50583239729188),(797,23891517517),(799,3318025),(809,3416411),(810,3186983),(811,1612349146651091017),(812,2367765),(813,3252501),(816,3252503),(818,1062978720179380399),(820,2924654),(821,3514649),(822,3219739),(824,196819494297679),(825,70126220951342273326072006),(826,3219787),(828,27716673615),(832,3449129),(834,3383639),(842,3449175),(844,3449141),(848,8560329698827103183043),(857,3252551),(861,3481929),(865,1058449279075770522),(866,1042379669033146972872030986309),(867,1139539913106489500),(874,3449173),(876,3514709),(880,22884679716),(882,1135017065582338117),(884,88521290481813),(898,56631157710921),(901,3416427),(903,8389533737),(907,68726724984868),(912,3481969),(917,3449209),(918,68727597793340),(938,27984953380),(940,20669898772),(944,210014103592991),(949,1053959968133062742),(955,1531274456545656869),(957,210014103625815),(969,1139541013624758459),(983,15772328131),(992,579387977797812130688010534940),(997,8892402627248079315142),(1007,27985420365),(1008,175928102060061),(1009,27918164071),(1010,8389492777),(1017,9335124487216131694765),(1019,11216124833512066236456),(1021,175929175679008),(1099,968389381894627481),(1102,139102516822164),(1107,1040453574143393993),(1108,25502392428),(1109,25502392433),(1110,139104127639708),(1113,959353042561581192),(1114,23892107372),(1124,208915598581789),(1125,15772475602),(1128,3481959),(1129,66524480307220),(1132,1058448729051619482),(1134,132507057873052),(1136,14430134434),(1138,68726859587658),(1141,1630365194897940522),(1142,1071985917487964323),(1146,195718774595620),(1152,27716886635),(1154,124808261599429),(1155,991342),(1156,3383390),(1157,25300787287),(1158,991326),(1164,1040449725718405270),(1165,8120729636),(1167,66527836299334),(1168,3383679),(1169,3137657),(1171,46734143463444),(1172,3416405),(1176,25636331551),(1178,66526628192324),(1187,22817710085),(1188,3416445),(1190,68727597662268),(1192,3481897),(1193,544997684701659216),(1197,1040453574143320214),(1201,2916357),(1202,3416421),(1205,8121073758),(1206,3416373),(1207,13135162760953424904300),(1211,633898146454999612642135916720),(1213,196820165517350),(1214,196820165517382),(1217,208915598630941),(1220,1720507013413077083),(1227,77380144830941916288123055),(1236,25502392412),(1239,463922444504735782),(1240,8389599340),(1241,59379332710420),(1242,195720318197833),(1243,186923151433753),(1244,1040435979809530006),(1245,186922681532441),(1250,8121049191),(1254,195720318197837),(1255,195720251088973),(1258,195720318132297),(1259,210022828949734),(1268,1071983718196240547),(1270,66526158331940),(1271,210014305083486),(1278,66526292525078),(1279,23892697156),(1281,169328817545236),(1287,1826937),(1290,3449191),(1294,68725785722940),(1301,3449189),(1303,25636298783),(1308,23892369573),(1310,495452590168531017),(1312,8120918103),(1315,195720653922345),(1316,122060220833990),(1318,1657393389933281360),(1319,3129583),(1323,89620667891861),(1333,1040435979876753577),(1336,1058450378654703779),(1337,210013902397534),(1348,1071985919434211494),(1360,1044957722989633672),(1363,67103316047930951925514398),(1364,6912925775),(1369,23891681325),(1370,1657386792661942313),(1375,999917328870596761),(1379,25636511851),(1380,1085496718383702214),(1381,186923084324941),(1387,186923151433757),(1388,1603340846676647972),(1389,1333126515751460900),(1398,231453372358676),(1407,1080990368634101844),(1408,25502392365),(1410,10403119253),(1413,8781690634857772146863),(1414,7933005284633897877655),(1421,8121057348),(1426,13624737989),(1429,1603343595455750185),(1435,139102651064468),(1438,25636511791),(1442,23891640325),(1444,117661368910023),(1455,76170850031399920573841494),(1456,85772108750997),(1460,195721458982985),(1462,210013633863759),(1471,8389533799),(1474,62129789820969),(1485,1085494518957334697),(1488,28253388836),(1491,16980517051),(1493,25301065757),(1498,25636331607),(1499,27716706391),(1505,1333127614860410916),(1508,10805797016),(1509,8121057321),(1515,186938452254749),(1516,186922681638989),(1517,210014304919631),(1518,186931808477204),(1521,1085495067035598984),(1522,1062978718233223331),(1534,131404458803358),(1541,1531292598890307604),(1544,175925887361063),(1552,25635856415),(1554,195718774595625),(1556,23891632173),(1564,21475729453),(1578,12483624997),(1581,4058770141606545367113),(1595,14832804012),(1597,9335124487216131555484),(1603,210028196233247),(1605,23958790251),(1609,120960574455877),(1611,72846488553457668425375913),(1617,8523364145386782736542),(1626,1157547714076623044),(1629,8389599345),(1639,1139540462862434491),(1647,15503868067),(1651,13135216819544397938756),(1660,1711499815500619836),(1663,8781713157804248031390),(1682,131957100691567),(1689,1720513611825987708),(1690,12544920993787026571332),(1702,7584178217),(1708,138549740404773)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2232427 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2c142488a0f0471 0x222014c179113a 0x342488049001e 0x67c079818e80d7) (w 0x1b1c45684d903f2 0x2dc2ae806b1196 0xc2c44e80290176 0x340078491083a)) (q (w 0x3400781130092 0xb0c07040298092 0x5c42888279010a 0x4c2e981bd0146) (w 0x1ae17380288027 0x94038c2890361 0x3140454085837a 0x6040b380130b6e))) (q (q (w 0x3a40ae81690696 0x4745da874b0e16 0x14ac4ff86088027 0x19c21282f7061e) (w 0x2ed43a68a2b0026 0x7c42488049001a 0x1ac08e80290236 0x63a009c06b0226)) (q (w 0x5bc0f681af116a 0x59c0408b8511d6 0x1d34515815d0302 0x3c2033c74b0e16) (w 0x9423c82891472 0x90c1508319034a 0x28ac03380850116 0x12440248bb50e9a)))) (q (q (q (w 0x474009811302ba 0x7c42e9800d00d6 0x136a006c0290236 0xd7416188d9099a) (w 0x1a411f8a5716c2 0xeac1748905098e 0x10740c6800f0baa 0x2cdc582849107f2)) (q (w 0x127c4868112801f 0x10741d584c70027 0x634374800f0922 0x1240068b3707f2) (w 0xa61fc81f6804b 0x9400982970875 0x1ba4248841d001e 0x2cdc02483f9031a))) (q (q (w 0xa4089400f801a 0x2dc0dc80f70586 0x6342bf8009166e 0xfe420e889705ca) (w 0x3400780d50922 0x2e9c0a5400d8092 0x17743938921001a 0x2e9c089800d048a)) (q (w 0x2fc006400f801a 0xbac20e400d801e 0xabc092858e801f 0x135c1c085368027) (w 0xcf466f80a4804b 0x10a014c43b087a 0x153c4ea40498632 0x1a6041828c80cf))))) (q (q (q (q (w 0x2b1c42b89b510c9 0x4dc221406b92de 0x27b41388488810b 0x1ca44b2806b000e) (w 0x219c2ec87271242 0x24043934007801a 0x1c044c5db00d7 0x45459e8350813b)) (q (w 0xc180893103fa 0x1e242f8814d1566 0x1c9c490872912ca 0x219400388570bb2) (w 0x137a003c00d013a 0x3407e81891916 0x1c0b3815d0302 0x8940ff81c4800f))) (q (q (w 0xdc2c5409d845e 0x18ec10784ba806f 0x21643c689ed076e 0x47c29586c68147) (w 0x7fc04e82390406 0x24c4052c22f044a 0x316476827e817f 0x17c45eb80a31269)) (q (w 0x259442c83050a4a 0x1ccc31a87291252 0x3400388670bb2 0x1a408f86c28147) (w 0x80c103852b00da 0x15a2062c225018a 0x8cc00482010586 0x31e3f980c5046a)))) (q (q (q (w 0x20fa064c8ad02a1 0x1c9c4908bb5018e 0x13442b8885f0bb2 0x452070c57710c6) (w 0x5dc15583490986 0x259431a877900ce 0x20142ec87290e66 0xa4c198849f002e)) (q (w 0x15f42bd80bf0c1e 0x15dc431882d109e 0x1c9c490883f0ae2 0x19e41680e10bb2) (w 0x171c18083cb09cd 0x38618283310efa 0x6cc5eb8bb50005 0x312078c5f101c2))) (q (q (w 0x2ed426887f3141e 0x15c4078885110aa 0x25942be857b0aee 0x1c9c49087291252) (w 0x3c62ec87330c6a 0x1fcc064812d0005 0x17c43be886f09a2 0x20ac079c931145e)) (q (w 0x24842bb857101e2 0x3441485d90e4e 0x13444da885481e3 0x2ed45eb80c70692) (w 0x38442840f78366 0x24a44b280f701c3 0x18d439389210e52 0x3419885d90e66)))))) (q (q (q (q (q (w 0x2f5c001883c81ef 0x1ca449481b3176a 0x1ccc31a87271242 0x1ca44b280e10bb2) (w 0x3dc2ec87271242 0x15ec2bb85710be2 0xe078800d0afa 0x3cc06384d110a9)) (q (w 0x176439389211262 0x384517884081c3 0x24842bb85710006 0x19c07885d90e4e) (w 0xe00380a3001a 0x4541a4820f15b1 0x171c4a383010796 0x1ca44948965060a))) (q (q (w 0x3862ed87330c6a 0xcc414984271056 0x20f2078c57b0afa 0x16ba079c42701c2) (w 0xd2407bc3e508f6 0x3fc09d80ac81ff 0x5c4018acb02ee 0x1344063860f093e)) (q (w 0x215449487210c6a 0x1ca439787330eea 0xcc421385db01c2 0x3ca056c3110d9e) (w 0x15c407880ad0662 0x15f42bd82930aee 0x4f42d389b4815b 0x1ccc31a872912ca)))) (q (q (q (w 0x2fc41e87271242 0x248405687271242 0x19c00185d90e4e 0xe0518007001a) (w 0x6fc101852d199d 0x16642cb8009024a 0x19c3f980c480cf 0x16b2051c22509a2)) (q (w 0x11ec2a880ad8582 0xc48340c589ea 0x31e11a80088007 0xf2c198834909e9) (w 0x236400440e1821a 0x38618280e081e3 0x16642cb80c700cd 0x5c406e89b880cf))) (q (q (w 0x165c1478009095a 0x47c03640f38b32 0x7fc04e82390406 0xb1a080c495045e) (w 0x32400482b9023e 0x19c11a82330fe6 0x19e26882250146 0x1b54565835709cd)) (q (w 0x1d3403e831b1456 0x19c5da84a1062e 0x574003811302d2 0x3f4094811d0312) (w 0x104a051c00d0006 0x153c494840f0516 0x195c62d87010aa2 0x28c0458577019a))))) (q (q (q (q (w 0x6240ae81690be2 0xc07e8129023a 0x29ac05e40a3801a 0x2419d84fd02e6) (w 0x45c03f852f0402 0x1e4c538829f053a 0x23d203fc4d1115a 0x2f64b289290246)) (q (w 0x165c19f810f03bd 0x151a064c2c302fa 0x14ac15c80c1004a 0x8fc470829f002e) (w 0x3cc332808d0072 0x134400680c900fe 0x1c051800302c2 0x137a00bc0030226))) (q (q (w 0x962bb85410cd2 0x49c14e824f19fd 0xadc0fd81250012 0x8bc11c8211040e) (w 0x8940ff809d0202 0x65c2bc84148073 0x18d447a84ed04e2 0x1d4c51586d5142a)) (q (w 0x1fe2bb860d0e9a 0x1fc08980250071 0x5a400380170116 0x3f40c4815d0252) (w 0xe0518003001a 0x15ca003c6c901fd 0x1d845ed8bd904ae 0x1c8449085a90b56)))) (q (q (q (w 0x1ca439787271252 0x181c01140178bb2 0x26ec05781cd04da 0x24a44b68635101a) (w 0x20dc394873300e2 0x8e43381850bba 0xce404c80b103dd 0x15f42bd8a2f0526)) (q (w 0x2acc39389211252 0x962ec872912ca 0x219201cc1b3050a 0x5e01c80170112) (w 0x21ca011c0230696 0x8c01cc8710112 0x1fe5eb81e28047 0x23ac2d5868b0415))) (q (q (w 0x1d3c3858721071e 0x26cc17f8ac70e96 0x58403880e9015e 0x5bc07e815d02d2) (w 0x59c0ae80811a9a 0x5c2b240238046 0x18426f40178072 0x41c0ce403992ca)) (q (w 0x2cf419c80390e02 0x22c1de81690ec2 0x2760b3815d0102 0x1c844e786cd0ad9) (w 0x1d2c3a78a2b0072 0x35341de809d0e9a 0x3f4040811d0116 0x5c0b4816702ba))))))) (q (q (q (q (q (q (w 0x110a00bc34b0046 0x15242ac8137176a 0x24844b6888b0a96 0x1ca449489470e4e) (w 0x1f02011c1810bba 0x248433c8b3d145e 0x150c2a8854f026e 0x24a44a3896d0e4e)) (q (w 0x8c0c085dd0e52 0x34001801701c6 0x1dac43940238be2 0xc00680170046) (w 0x9245fe82a4802f 0x34c1ef80a101b6 0x144425b823f06b2 0x8e19b81cf03aa))) (q (q (w 0x24845638bcb1041 0x59a01cc5db0e4e 0xe60c2803905a2 0x138c0f180b10399) (w 0x222c411854b032e 0x732040c96d12ca 0x141427180f900be 0xbdc271405f8a06)) (q (w 0x2ad41f08365013b 0x69401d805f0ae2 0x9740cb8bc303a2 0x254404085431042) (w 0x1cbc4b2896d0e42 0x60407185db0e52 0xee19b80230072 0x14a4293807b00ed)))) (q (q (q (w 0x1c2c4908b1b1852 0x176c394872712ca 0x574445888512d6 0xbfc000405f9a4a) (w 0x1cc02984df0352 0x275c3a6874f1456 0x3407e81690392 0xe402f85830116)) (q (w 0x3400180170076 0x42c181808003 0xc00b800d0076 0x212404488468003) (w 0xf7c11f81ce802f 0x7fc4534039866e 0x400b81128077 0x5e4c480668003))) (q (q (w 0x27f4331804d0131 0x16241ee82670672 0x1e345178017110a 0xf1c49087291252) (w 0x21cc2ee87270d0a 0x247c03d83dc802f 0x1dec3b08067110a 0x17743938921002e)) (q (w 0x343c6886710e6 0x8145e140178002 0x2904033404d9032 0x14e006885f10c6) (w 0xea202fc27b105d 0x17c40d819706c6 0x1df42ed872912ca 0x19c4988293176a))))) (q (q (q (q (w 0x4da02fc57109a2 0x1ca4198834912da 0x1e142ec8a2f004a 0x15ec2bb805f10de) (w 0x176439389210afa 0x4001857700a6 0x32c1844017802e 0x5c48340538b5a)) (q (w 0x138c2238776802f 0x25941c782ff05c6 0x6ac5e1405f9252 0x1ce0cb872f12a2) (w 0x11ac1ca809b0829 0xcc43368007060e 0x2062be857b0526 0x3f40b4834b00fa))) (q (q (w 0x1b5408e84a102ba 0x1c843a586530e9a 0x19540d540898e9e 0x2cac0998bc30032) (w 0x9ec0b7825d032e 0xd2c04484a302c2 0x15dc045857d0ae2 0x1a543408a2b02ba)) (q (w 0x4743a687530c6a 0x13440338bb501fa 0x400185770116 0x3400b811d02ba) (w 0x137c1cb83788033 0xf741c782ff05c6 0xd4433a833912ca 0x1c04192838e8113)))) (q (q (q (w 0x2cf45ed83390112 0x2732044c7610ef6 0xd4419881150692 0x26e06580ac8133) (w 0x22c0b485250111 0x574000877b00ce 0x312044c00d01fa 0x1d3436a8acb00fa)) (q (w 0x26a050c74f0e42 0x4cc2d580a38aa2 0x28407e40ad84ae 0x5a40ae811d0942) (w 0x4cc05140a18696 0x1c40b7825d02d6 0x284251816101d2 0x4740ae81690696))) (q (q (w 0x1d3c390874d0d2a 0x78a050c7530c6a 0x1f405789bb0eb2 0x1a6436a80fd01d2) (w 0x1f608e84a10e9a 0x6ac020863f0cf5 0x9740cb8bc303a2 0x1d40b0807102de)) (q (w 0x1a040ae834b0142 0x1f407284e90e9a 0x34000800300ce 0x5c08e80190112) (w 0x6a412e80528083 0x28ac55983a90cee 0x19c4056832512f6 0x5a450a811d0116)))))) (q (q (q (q (q (w 0x18d4020815d0696 0x1d343a787530e42 0x5c08e80190112 0x4dc1a440178006) (w 0x1ca44b6883f004a 0x15ec2be83310bb6 0x340d98a2f1092 0x241c00b88411246)) (q (w 0x6400b81128033 0x3044155809a802f 0x164003401984ae 0xb52003c3310132) (w 0x2b6a020c2d90fee 0xe401b8823032e 0x5c2b8852509d2 0x45201bc0030002))) (q (q (w 0x219c3c68459006a 0x1ccc31a872912ca 0x1841e540358bb6 0xce4433878d006a) (w 0xdc442858906a2 0x1c9c4a88921017e 0x5c00085db0e5e 0x242201ac907001a)) (q (w 0x176c01a8727094a 0x212400b8001014a 0x1342358158806b 0x4b41b78b4501ee) (w 0x14e463d853f0a82 0x134428281a50382 0x194c4b2834b149e 0x1cbc4a887210e52)))) (q (q (q (w 0xcc436483510cda 0x29459e81fd1262 0x342ed87271242 0x5c0118337006a) (w 0x229a011c0030002 0x27a458588e1047e 0x8c5278037866e 0x176c393892109a2)) (q (w 0x8e00080170006 0x1ca44b2896300bd 0xbfc20a404d8bb6 0x1124097837700a7) (w 0x20402b846f0896 0x15dc57f832d009a 0x194c49484270696 0xd4433a872f0e42))) (q (q (w 0x2cf449883390d66 0x258c0fe87271242 0x18342ed872912ca 0x8c2ed87271242) (w 0xc00680350a4a 0x8e0008017014a 0x211401bc4d1006d 0x256a026c5710aee)) (q (w 0x183202bc0370b0a 0x176c3938921009a 0x400b80351052 0x8fa011c0230006) (w 0xd601b80570b32 0xde0ff822f0875 0x41a026c02302c1 0x15e4988b6d167a))))) (q (q (q (q (w 0x6408384a70d89 0x25f42bc83c5082a 0x194c39086351566 0x1d4c51586d5142a) (w 0x15c3a6874b0e9e 0x11bc02940198aee 0x2db459e8007007e 0x24a43a7871f1262)) (q (w 0x1c044688a1512ca 0x3a4057801912f6 0x1e0b4816f0346 0x14400f81970ea9) (w 0xd2c0528577000e 0xd404580fd02ba 0x400b804d0226 0x6011800d0006))) (q (q (w 0x1e4148003974e 0x5e09282350471 0xa1c265823501ad 0x18143008563028e) (w 0x8e200cc619044a 0x89404a401f9792 0xc08940238c32 0x140c2698976809b)) (q (w 0xfd42d985bf004e 0x89430c86010032 0x205200cc1b70a16 0x186430085411796) (w 0x665d38019044a 0x640ff822f0459 0x5e200cc619044a 0x40038019174e)))) (q (q (q (w 0x200405784888033 0x20fc22881cb107a 0x345d38019011e 0x6a003c0070002) (w 0x2f74207820905fe 0x2b5a00cc469092a 0x2714423405188de 0xe0018007108a)) (q (w 0x30a4271805103c5 0x177c39489651252 0x48c2714007832e 0x2e9c41f405383c6) (w 0x13dc469400d801a 0x2b2c00c4057815e 0x8c4948619012a 0xc00685d90e52))) (q (q (w 0xd8c29940018002 0x24a409184e48007 0x4026400d92ca 0x104c138891a8003) (w 0x30a400cc92903c6 0x14400c402392ca 0x662ee87291252 0x8e49480510045)) (q (w 0x8e2026c0bd0e51 0x7fc55f405188d2 0x34d405781cc80b3 0x17e00088111ab2) (w 0x34d4057875900fd 0x18d44b689291022 0x42ee87290e66 0x1774394894901f6)))))))) (q (q (q (q (q (q (q (w 0x21ac156818680c3 0x1ba030c00100c2 0x17c398866b02ae 0x1ca4494896d0b3a) (w 0xab402b405f8bba 0x17e02f806080af 0x55c02f821310d5 0x1774398872b0cd6)) (q (w 0x11dc0f1405f8002 0x1a644db89bb0eb2 0x2bc454873f0daa 0x1a7436c8c0a80c3) (w 0x5bc0468a030106 0x6042ce858d1196 0x2bc08980610a82 0x4ac07e80e9055a))) (q (q (w 0x20ea02fc00100be 0x24a402b40618002 0x177439489491192 0x20b402f80610ffe) (w 0x15e02f816100be 0x17e42e8c25104d 0x21aa01dc22f0075 0x9f2033c77901de)) (q (w 0x1104284802f0b2a 0x103409d8a02805f 0x25b42ac84e30886 0x15242a589651252) (w 0x177c0038bcb0e52 0x43ca88271ab2 0xb6144802c800f 0x1772037c0011076)))) (q (q (q (w 0x136372885d009a 0x223c000800700de 0x26c2003c00100ae 0xa2003c007012e) (w 0x10f2014c22f03fe 0x1ca2037c22f03fe 0x232a038c5dd0862 0x15840de80758106)) (q (w 0x27a403a407d8a12 0x1d610e829b0682 0x134403e83b90f95 0x23d442e407f8b1a) (w 0x1c9c4b2868500fe 0x16746ac85df0e52 0x1c43b883b0002 0x1c403e40818002))) (q (q (w 0x2263b680ee8107 0x20e04080070106 0x2d441e8c5515b1 0x1cb40bf8229054e) (w 0x10c403a854111ba 0x177c39489650b1a 0x20c00380570b3a 0x22404040838102)) (q (w 0xa6414a40818106 0x20e2c6850b03ba 0x17e000896500bd 0x1ca402f80710051) (w 0xbc00380830bbe 0x403380570102 0x4310812a800f 0x139417f803e8053))))) (q (q (q (q (w 0x1cfc39c8a2b0cf2 0x4ac51782551152 0xa43a58001032e 0x582014c11d02de) (w 0x1c5a014c029005a 0x4ac0cb892704de 0x4094818101fa 0xa2452781a6805b)) (q (w 0x1d2c016816f02c2 0x15c0148191001a 0x1c0b3818101fa 0x1f40ca807e801b) (w 0x34003811d02c2 0x150423680748053 0x4ac0b487e506c2 0x16342ce816f0002))) (q (q (w 0x3f4006802902c2 0x11b41b0400d800e 0x72c06a816f00de 0x584000812b02d2) (w 0x1c07e8057001a 0x3606f80f4800f 0xbfc1c7807b0671 0x1a1469a86710792)) (q (w 0x1c9c49488d11242 0x21dc2f187290e5e 0x43ca88111112 0x78c0fa891a8053) (w 0x1ca44a48b010b42 0xa6014802d8bb2 0x223c18c8023006d 0x1cbc468872906fe)))) (q (q (q (w 0x155a011c0010bc6 0x6a45e58a030432 0x1ac416e84ef0476 0xe3c1d487110cee) (w 0x1e5422c841305fe 0x25b44948965015e 0x178c39788d10e52 0x170401185250002)) (q (w 0x1cbc46884270696 0x22242f187271242 0x42d288110002 0x8e0038029005a) (w 0x1e544138d590005 0x12425540038002 0x28bc001c0030392 0x259446889210ce2))) (q (q (w 0x178c394872f0e4e 0x1c44488770046 0x258c10940298002 0xbe394872b12ca) (w 0xa601480498bb6 0x20ec06a893100dd 0x248400085c10006 0x1cbc393896511a2)) (q (w 0x444485db0e52 0x1c01180290092 0xb4000804c8007 0x7c26340038006) (w 0x7fc11783f5003f 0x47c46e80128047 0x2aa026c2390053 0x10b4021845b032e)))))) (q (q (q (q (q (w 0x25b451783dd086a 0x1ca44a48b010d0a 0x1c9c490807b0b82 0x15e2ec872f11a2) (w 0x2c043ef89830019 0x1ec3bc87291292 0x21ac2ec87271242 0x113c586400d8002)) (q (w 0x340ff803700de 0x219402b885f105a 0x17643bc87290bc2 0x1c431800110d6) (w 0xc741a7400d8006 0x1b3c1ab83e705f2 0x14201bc05b01ea 0x8bc0ff894d0026))) (q (q (w 0x4b44c182b511ba 0x1cbc35d803680a3 0x2c043ef80510bb2 0x1c9c49085c11292) (w 0x1784432872f11a2 0x217c2ec8729107e 0x21ac431884f00ae 0x3400085a50ef2)) (q (w 0x14a001c0070006 0x24a44a48b011192 0x1b844dd400d92ca 0x10c17f845b032e) (w 0x5a41ee803f085a 0x1c043a58a2f00f6 0x4ac554800d0dbe 0xfe000811d0116)))) (q (q (q (w 0x11b411780590045 0x58409581d308d2 0x11dc57640238002 0xc1c0f1801b0426) (w 0xfc0b4802305fe 0x1c5a00dc0010256 0x1554011c2b30332 0x3f4000812b0036)) (q (w 0xda00dc003000e 0x2e8423a873f1602 0x5a405882710c6e 0xde00080fd0256) (w 0x169401b825b0825 0x167c35b812b02d2 0x407e80bd0e02 0x22c00d81290322))) (q (q (w 0x1562001c003000e 0x24a43ca8019010a 0x42ed872912da 0x25944498ab30a9e) (w 0x400185db0e52 0xc440cd8418800f 0x19e451780e112a6 0x24a43ca8877004a)) (q (w 0x2cf439787210e52 0x42ed87271242 0xd44da885c8033 0x1ca44b280070032) (w 0x224c2ed806b111e 0x441d80010006 0x24840a44007805a 0x84c00085db0e4e))))) (q (q (q (q (w 0x1ca4395896512c6 0x1e00180070bb6 0x1c4358cbb10cd 0x3f2003c0010006) (w 0x4003812b001a 0xa4c1df8a4c801b 0xbfc1d4401986a2 0x7bc23b80b1082a)) (q (w 0x2cf464380188037 0x28ac36a801b0033 0x22ac38b873f0332 0x1a8c38e874b055a) (w 0x153407e8169001a 0x1c095800302ba 0x14240c540038002 0x1e2c684d107ea))) (q (q (w 0x3648c80d90b29 0x2ec0f582531735 0xc3c036824b1166 0x11404f84ab06da) (w 0x6e1fa821b0a16 0x9609c813b04e9 0x3d2016c50917c5 0x24c43ca84bb04d6)) (q (w 0x4c450140358002 0x1ca44b680350556 0x1c9c49087330c6a 0xe8427140378bb6) (w 0xfc61c8036807f 0x1ca439989650c6a 0x44138d590bb6 0x40f280378092)))) (q (q (q (w 0x2a464984e4807f 0x8240cc875918ee 0xdc4d8803e8093 0x5ec32c80b2806f) (w 0x64c12c827505b6 0x167441d403f80aa 0x14e000854b111e 0x1a840ea800d0071)) (q (w 0xd3a006c50b07ea 0x3b401a83a1073a 0x10f418c88110186 0x243424f843b019e) (w 0x21dc106800d10ba 0x248433580531216 0x1cbc39387310d76 0x4449850b0bb6))) (q (q (w 0x122006c0370006 0x20ea01ac96d12ca 0x4118800901ba 0xe40f783508073) (w 0x204406180ed006a 0x127c25280cf087a 0x259428581e1121a 0x21dc10680011262)) (q (w 0x1cc4490866b176e 0x444987290e4e 0xdc001800d0bb6 0x8fc06c843c801b) (w 0x2b240ee82991946 0xd628583590b1a 0x362ed802f0019 0x2da012c02507a9))))))) (q (q (q (q (q (q (w 0x10940238103049a 0x14241fa86a1005a 0x2a42e2402d813a 0x138c2a482f7084a) (w 0x25b43ca8003111e 0x1ca44b2885d042e 0xbe0008d590bb6 0x199404680c700d1)) (q (w 0xde2c6821d0536 0x3564001802d005d 0x42ed872912ca 0x86c2a080371076) (w 0x794000884d0006 0x232c04b402d8002 0xb44d8800303e2 0x8bc10d82c8805b))) (q (q (w 0xb6006802c805f 0x15542a9896d0049 0xab43f28729129a 0x1e3441185db032e) (w 0xc205802d1126 0x9da016c001001a 0x6b414c84d31692 0x20ec013c50b004e)) (q (w 0x442640378002 0xa64093800e8073 0x7c410d80170b2a 0x167428583f50d42) (w 0xda023c061001f 0x5c2ca8047005e 0xe400181f10436 0x7a017c00d005a)))) (q (q (q (w 0x25a00fc21b03e2 0x7cc0048541192e 0x7c24f82350466 0xde285801b07ea) (w 0x22023c4d1009d 0x8d411981f3020a 0x163401a8047093e 0x7c415680370126)) (q (w 0x32d201ac50b0006 0x3c0b181e906b6 0x6d413183df132e 0xfd400f82330012) (w 0x5c2ca850b0036 0x3e00181f10436 0x5c2ca82f1004d 0xba00dc1f10436))) (q (q (w 0x7e016800d006a 0x5c013c21d09fd 0x17dc67c88490a82 0x86c2ed87291292) (w 0xab4001800d03e2 0x3600f80011126 0x24c419c862500e5 0x7f42748827167a)) (q (w 0x342ed87271242 0x3465d801f8002 0x8424f8b5e805b 0x19ca010c00113de) (w 0x21dc10681e1066e 0x8444784d1176a 0x342ed87271242 0x401685110006))))) (q (q (q (q (w 0x223a010c00d1976 0x1c9c490802d958e 0x113408a402f8002 0x1024282802b0632) (w 0x6dc0e5818d1022 0x21dc26887951076 0x19845db820d0002 0x2cf4498833906a2)) (q (w 0x217400f802f1566 0x1ca44b281fd0006 0x1c9c490872f0d76 0x842ed87310cd6) (w 0x3200fc001001a 0x7e00f80219976 0x9c2a0800103c9 0x21345238017111e))) (q (q (w 0x1ca44b281f1104e 0x7c10d800d0bb6 0x16da013c0010006 0x16944478ce706ea) (w 0x5c018402b8002 0x2f6c0158039005f 0x102c42e803b10ee 0x1ca4385896503e2)) (q (w 0x342ed87271242 0x9c001801f0436 0x4016402b8002 0x14fc0328010805b) (w 0x20ec0db8a891692 0x109c01c80170812 0x248401684d103e2 0xd2c10d85db0e4e)))) (q (q (q (w 0x8bc15e40118002 0x410d81f110ee 0x9c015834b0022 0x84006801f0006) (w 0x86c0f8802e801b 0x469940118006 0xfc07581d0803f 0xaa412c87fb0eb2)) (q (w 0x8618887150aae 0x86c11780130471 0x28bc4988877041a 0x102c2d2884d0042) (w 0xe842e0807b0a82 0x22244138d5909c6 0x7c0a780010a4a 0x254446889210c6a))) (q (q (w 0x1c9c399896512da 0x176c0f287290e5e 0x400688890006 0x1ca42f088208027) (w 0x4c04b85db1796 0x1bc11e815e803f 0x543d784b90282 0x23641618201053a)) (q (w 0x634139858f0012 0xac409a40218002 0x1c9c49080df01ea 0x1744d440278bb6) (w 0x259408c402b903e 0x72016c96d1292 0x26a421a83310212 0x2524580881b145e)))))) (q (q (q (q (q (w 0x170403d85a5005a 0xab4643810a803b 0x74016881500a2 0x1cbc46880030056) (w 0x1ccc31a87271242 0x2524580896512c6 0x7600685db0e52 0x92015ccbb1109)) (q (w 0x208c0cb89a9004e 0xac5bf807b0fbe 0x7c001840b003a 0x258c393892112da) (w 0x1ca44a48b0112ca 0x4e009800d0bb6 0x10a00ec00102a9 0x176c39788d107ba))) (q (q (w 0x23442e0807b145e 0x176c39389210e5e 0x168c010885c803f 0x24c401c883b0086) (w 0x42e0807b0f2a 0x8bc0268038804b 0x21dc10680250436 0x1cbc4688795003e)) (q (w 0x42ed87271242 0x724001801d029e 0x400688890026 0x17dc10a84e0803b) (w 0x1e14077401f8aaa 0x2532012c01d001a 0x9e08582b10fc2 0x30845d5815b0081)))) (q (q (q (w 0x7c3998635004e 0x1ca43ef89651292 0x248439788d100f6 0x72400fc5db0e4e) (w 0x163c00540278b4a 0x25944b180268017 0x4c01285db0e52 0x32ec00f4025803a)) (q (w 0x1ca44b289630056 0x72400e80250bb6 0x94a006c00d0026 0x15540884013816e) (w 0x7e000812a803b 0xb5a012c00102e9 0x401e40278002 0x600080628057))) (q (q (w 0x137c0a982f9071d 0x29ca016ca2b16d2 0xfe4465402f80ee 0x29241e988ec8063) (w 0x2c11f8aa70012 0xd61fc818d0b1e 0xd40b385e10fc5 0xd600f81130116)) (q (w 0x842ea80150095 0xd40b787e50302 0x44c00183f902c2 0x3c200ac00d003e) (w 0x5e00b80290522 0x1c043a58251005d 0x1784472802b0d46 0x59c00280010046))))) (q (q (q (q (w 0x22c00f82ad0302 0x86c00b4001801a 0x1624083400583e2 0x1cfc0488738802f) (w 0x2a842dc40218bf2 0x145c022807902da 0x60c0a2402987ea 0x4e26b80128057)) (q (w 0x14dc0158b2506d1 0x2c04680090026 0x344140400b8b1e 0xa24001800b058a) (w 0x4b4016873e8017 0x150446e88a90046 0x401481290016 0x340b4801f0226))) (q (q (w 0x99405c400b8006 0x15042c7808d0b96 0x29a009c51707ea 0x8f45f2811b0242) (w 0x9c212830b061e 0x4c04382c501ce 0x4e1fa80050a82 0x28f44d783db002d)) (q (w 0x7cc00981290e0a 0x1284045800b01d2 0xab40898001000a 0x3408e8003003e) (w 0x11a450e400b8392 0xf341a84013803e 0x18d450186710166 0x1d343a98699142a)))) (q (q (q (w 0x740a9860f0cb6 0x12142a9802108e6 0x5bc0cb87e50952 0x1425080130016) (w 0x22c08980030816 0xab40008015023a 0x5840068169003e 0x2e6c0b84001801a)) (q (w 0x5f414780090342 0xfe40f08237031a 0xc007801a800b 0x59c2f0874b176a) (w 0x4002811d0b3a 0x34001801f0226 0x2a40198a02800b 0x1c5928c77084a))) (q (q (w 0x13442c685370306 0x5bc3f285410302 0xab40898003000a 0x40068169003e) (w 0x42000c00d02c2 0xbe40f981290942 0x28ac0b483a909be 0x5bc018811d0e7e)) (q (w 0x44c56381670e1e 0x18d43a087210032 0x22ac39c89210e8a 0x7c0ae854d055a) (w 0x4012800d0006 0x1a 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h25 h26 h28 h31 h32 h44 h48 h50 h52 h58 h59 h61 h63 h64 h90 h108 h112 h114 h122 h123 h125
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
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
  have u89 := (R u25 Z1216 25)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u57 (R u25 Z2927 25) 57)
  have u41 := (R u57 (R u25 Z2928 25) 57)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u27 := (R u57 (R u26 (R u25 Z1220 25) 26) 57)
  have u29 := (R u57 (R u26 (R u25 Z1223 25) 26) 57)
  have u17 := (R u57 (R u26 (R u25 Z1225 25) 26) 57)
  have u9 := (R u57 (R u26 (R u25 Z1226 25) 26) 57)
  have good : Claims4 f s2232427 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17),(R Z4018 u29 29),(R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17),(R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17)⟩,Z1045,(R u121 Z2102 121),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z309 71),Z4138,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1371 u89 89) u123 123),(R u112 Z2358 112),Z3510⟩,⟨Z565,Z1704,(R Z2644 u123 123),Z3786⟩,⟨(R Z786 u96 96),Z1884,Z2819,Z3921⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4043,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1093 70),(R (R Z2167 u108 108) u122 122),Z3318⟩,⟨(R u65 Z405 65),(R Z1478 u125 125),(R u63 Z2394 63),Z3613⟩,⟨Z618,Z1752,(R Z2697 u114 114),Z3829⟩,⟨(R (R Z896 u90 90) u114 114),(R u6 Z1924 6),(R Z2857 u127 127),Z3945⟩⟩,⟨⟨⟨Z163,(R Z4080 u29 29),Z163,Z163⟩,(R u71 Z1144 71),(R (R Z2221 u108 108) u123 123),Z3372⟩,⟨(R Z473 u90 90),(R (R Z1533 u90 90) u96 96),(R u112 Z2469 112),Z3661⟩,⟨(R u70 Z667 70),Z1794,Z2753,Z3877⟩,⟨Z945,(R u7 Z1971 7),Z2902,Z3969⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4114,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1193,(R Z2325 u125 125),Z3425⟩,⟨Z522,(R u1 Z1653 1),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3719⟩,⟨(R u71 Z717 71),Z1841,Z2788,Z3901⟩,⟨Z998,Z2011,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4026,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1057,(R u121 Z2109 121),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z313 71),Z4156,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1409,Z2362,Z3519⟩,⟨(R Z577 u108 108),Z1715,Z2679,Z3801⟩,⟨(R u65 Z830 65),Z1892,(R u63 Z2824 63),Z3929⟩⟩,⟨⟨⟨Z88,(R (R Z4063 u27 27) u29 29),Z88,Z88⟩,(R u70 Z1100 70),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3325⟩,⟨Z421,(R u32 (R u26 Z1492 26) 32),(R u63 Z2399 63),Z3619⟩,⟨(R Z627 u69 69),Z1768,(R (R Z2722 u49 49) u61 61),Z3859⟩,⟨(R (R Z919 u17 17) u27 27),(R u70 Z1941 70),(R (R Z2880 u52 52) u64 64),(R Z3951 u29 29)⟩⟩,⟨⟨⟨Z189,(R Z4086 u29 29),Z189,Z189⟩,(R u71 Z1152 71),(R (R Z2297 u41 41) u61 61),Z3378⟩,⟨(R (R Z500 u9 9) u27 27),(R (R Z1583 u96 96) u127 127),(R u112 (R Z2484 u108 108) 112),Z3689⟩,⟨(R u70 Z674 70),Z1798,(R u50 Z2759 50),Z3881⟩,⟨Z951,(R u7 Z1978 7),Z2907,Z3973⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4120,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1213 u96 96),Z2329,Z3436⟩,⟨Z532,(R u65 Z1676 65),Z2594,Z3746⟩,⟨(R u71 Z726 71),(R Z1849 u108 108),(R Z2801 u114 114),Z3905⟩,⟨Z1002,Z2038,(R (R Z3100 u122 122) u123 123),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4030,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1071 6),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4162,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1422 u90 90) u96 96),(R u112 Z2367 112),Z3546⟩,⟨Z584,(R Z1742 u114 114),Z2683,Z3813⟩,⟨Z845,(R u6 Z1909 6),Z2836,Z3933⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4068 u27 27),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1110,(R (R Z2196 u41 41) u59 59),Z3335⟩,⟨(R u26 Z440 26),(R u32 Z1497 32),(R u112 Z2410 112),Z3644⟩,⟨(R u6 Z644 6),Z1775,Z2736,Z3863⟩,⟨Z928,(R u70 Z1949 70),Z2886,Z3957⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4103,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1158,Z2304,Z3385⟩,⟨Z506,(R u32 (R (R Z1608 u28 28) u31 31) 32),(R u121 Z2525 121),Z3707⟩,⟨Z682,(R (R Z1823 u44 44) u52 52),(R u50 Z2766 50),Z3885⟩,⟨(R (R Z977 u28 28) u52 52),(R u71 Z1994 71),Z2911,Z3980⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4127,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u26 (R u25 Z1277 25) 26),Z2337,Z3470⟩,⟨(R (R Z552 u28 28) u44 44),(R u65 Z1684 65),Z2623,Z3763⟩,⟨(R u71 Z732 71),Z1860,Z2806,(R Z3911 u29 29)⟩,⟨Z1031,(R u112 Z2048 112),Z3158,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4037,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1077 6),Z2150,(R u112 Z3304 112)⟩,⟨(R u71 (R u70 Z344 70) 71),Z1462,Z2372,Z3566⟩,⟨Z610,Z1746,Z2693,Z3825⟩,⟨(R u50 (R u26 Z863 26) 50),(R u6 Z1918 6),Z2845,Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4074 u27 27),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1122 7),Z2214,Z3351⟩,⟨Z454,Z1517,Z2419,Z3654⟩,⟨(R u6 Z651 6),Z1783,(R Z2748 u125 125),Z3873⟩,⟨Z935,Z1958,Z2896,Z3961⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4109,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u32 Z1174 32),Z2315,Z3413⟩,⟨Z513,(R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64),(R u121 Z2532 121),Z3713⟩,⟨(R u7 Z701 7),Z1828,Z2781,Z3897⟩,⟨Z991,(R u71 Z2002 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3986 u27 27)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4134,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1354,(R Z2351 u48 48),Z3501⟩,⟨Z558,(R u50 Z1696 50),Z2632,Z3780⟩,⟨(R u32 Z751 32),(R Z1876 u5 5),Z2813,Z3917⟩,⟨Z1037,(R u121 Z2093 121),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4020,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1048,(R u121 Z2104 121),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z310 71),Z4153,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1372 u89 89) u123 123),(R u112 Z2359 112),Z3512⟩,⟨Z567,(R u50 Z1705 50),(R Z2645 u123 123),Z3787⟩,⟨(R u65 Z821 65),Z1886,(R u63 Z2820 63),Z3922⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4044,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1095 70),(R Z2168 u122 122),Z3319⟩,⟨(R u65 Z409 65),(R (R Z1479 u89 89) u125 125),Z2395,Z3615⟩,⟨Z619,Z1754,(R Z2699 u114 114),Z3830⟩,⟨(R (R Z897 u90 90) u114 114),(R u6 Z1925 6),(R Z2858 u127 127),Z3946⟩⟩,⟨⟨⟨Z164,(R Z4081 u29 29),Z164,Z164⟩,(R u71 Z1146 71),(R Z2222 u123 123),Z3373⟩,⟨Z474,Z1571,(R u112 Z2481 112),Z3663⟩,⟨(R u70 Z668 70),Z1795,(R u50 Z2754 50),Z3878⟩,⟨Z947,(R u7 Z1973 7),Z2903,Z3970⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4117,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1196,(R Z2326 u125 125),Z3427⟩,⟨Z526,(R (R Z1661 u41 41) u49 49),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3721⟩,⟨(R u71 Z720 71),(R Z1846 u108 108),Z2793,Z3902⟩,⟨Z999,Z2023,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4027,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1060 6),Z2117,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4158,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1410,Z2363,Z3521⟩,⟨(R Z578 u108 108),Z1721,Z2680,Z3803⟩,⟨(R u65 Z834 65),Z1895,Z2829,Z3930⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4065 u27 27),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1102 70),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3328⟩,⟨(R u26 Z433 26),(R u32 (R u26 Z1493 26) 32),(R u63 Z2401 63),Z3623⟩,⟨(R Z628 u69 69),Z1769,(R (R Z2725 u49 49) u61 61),Z3860⟩,⟨(R (R Z924 u17 17) u27 27),(R u70 Z1944 70),(R (R Z2881 u52 52) u64 64),(R Z3952 u29 29)⟩⟩,⟨⟨⟨Z190,(R Z4087 u29 29),Z190,Z190⟩,(R u71 Z1153 71),(R (R Z2299 u41 41) u61 61),Z3380⟩,⟨Z501,(R (R Z1584 u96 96) u127 127),(R u112 Z2485 112),Z3690⟩,⟨(R u70 Z676 70),Z1799,(R u50 Z2760 50),Z3882⟩,⟨(R (R Z973 u28 28) u52 52),(R u71 Z1988 71),Z2908,Z3974⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4121,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1214 u96 96),Z2334,Z3437⟩,⟨Z538,(R u65 Z1679 65),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3749⟩,⟨(R u71 Z727 71),(R Z1850 u108 108),(R Z2802 u114 114),Z3906⟩,⟨Z1003,(R u112 Z2042 112),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4033 u27 27),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1073 6),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4163,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1424 u90 90) u96 96),(R u112 Z2368 112),Z3550⟩,⟨(R (R (R Z601 u5 5) u9 9) u29 29),(R Z1743 u114 114),Z2690,Z3816⟩,⟨(R u26 Z856 26),(R u6 Z1912 6),Z2838,Z3934⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4071 u27 27),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1113 7),Z2207,Z3337⟩,⟨(R Z443 u9 9),(R u26 Z1499 26),(R u112 Z2412 112),Z3645⟩,⟨(R u6 Z647 6),Z1777,Z2742,Z3864⟩,⟨Z929,(R u70 Z1950 70),Z2888,Z3958⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4104,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1163,Z2306,Z3386⟩,⟨Z507,(R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64),(R u121 Z2528 121),Z3708⟩,⟨Z686,(R (R Z1824 u44 44) u52 52),(R u50 Z2770 50),Z3886⟩,⟨Z981,(R u71 Z1997 71),(R u121 Z2942 121),Z3981⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4128,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u26 Z1286 26),Z2339,Z3472⟩,⟨(R (R Z553 u28 28) u44 44),(R u65 Z1685 65),Z2626,Z3775⟩,⟨Z739,Z1869,Z2807,(R Z3912 u29 29)⟩,⟨Z1032,(R u112 Z2051 112),Z3178,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4038,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1086 70),Z2152,(R u112 Z3307 112)⟩,⟨(R u71 (R u70 Z345 70) 71),Z1468,Z2374,Z3568⟩,⟨Z612,Z1748,(R Z2694 u114 114),Z3826⟩,⟨Z872,(R u6 Z1920 6),(R Z2853 u127 127),Z3942⟩⟩,⟨⟨⟨Z141,(R Z4075 u27 27),Z141,Z141⟩,(R u7 Z1129 7),(R (R Z2217 u108 108) u123 123),Z3352⟩,⟨Z460,(R (R Z1528 u90 90) u96 96),(R Z2434 u127 127),Z3656⟩,⟨(R u6 Z653 6),Z1784,(R Z2750 u125 125),Z3874⟩,⟨Z937,(R u7 Z1965 7),Z2897,Z3962⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4110,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u32 Z1178 32),Z2317,Z3415⟩,⟨Z516,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2537 u114 114),Z3715⟩,⟨(R u7 Z704 7),Z1829,Z2782,Z3898⟩,⟨Z992,(R u71 Z2003 71),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3987 u29 29)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4135,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1356,(R Z2353 u48 48),Z3505⟩,⟨Z559,Z1698,Z2639,Z3782⟩,⟨(R Z761 u48 48),Z1880,(R u63 Z2814 63),Z3918⟩,⟨Z1039,(R u121 Z2096 121),(R (R Z3184 u58 58) u64 64),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4021,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1051 u69 69),(R u121 Z2106 121),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z311 71),Z4154,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1373 u123 123),Z2360,Z3514⟩,⟨Z574,(R u50 Z1707 50),(R Z2646 u123 123),Z3789⟩,⟨(R u65 Z824 65),Z1889,(R u63 Z2821 63),Z3927⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4045,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1097 70),(R (R Z2169 u108 108) u122 122),Z3320⟩,⟨(R u65 Z412 65),(R (R Z1480 u89 89) u125 125),(R u63 Z2396 63),Z3616⟩,⟨Z622,Z1760,Z2700,Z3854⟩,⟨Z898,(R u70 Z1938 70),Z2859,(R Z3949 u27 27)⟩⟩,⟨⟨⟨Z187,(R Z4084 u29 29),Z187,Z187⟩,(R u71 Z1148 71),Z2276,Z3375⟩,⟨Z481,Z1572,(R u112 (R Z2482 u108 108) 112),Z3665⟩,⟨(R u70 Z670 70),Z1796,Z2755,Z3879⟩,⟨Z948,(R u7 Z1976 7),Z2904,Z3971⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4118,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1202,(R Z2327 u125 125),Z3433⟩,⟨Z527,(R u65 Z1670 65),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3733⟩,⟨(R u71 Z721 71),(R Z1847 u108 108),Z2794,Z3903⟩,⟨Z1000,(R Z2033 u48 48),Z3096,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4028,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1065 6),Z2135,(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4159,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1411,Z2365,Z3524⟩,⟨(R Z579 u108 108),Z1724,Z2681,Z3806⟩,⟨(R u65 Z837 65),(R Z1900 u69 69),Z2833,Z3931⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4066 u27 27),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1103 70),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3331⟩,⟨Z434,(R u32 (R u26 Z1494 26) 32),(R Z2404 u48 48),Z3632⟩,⟨Z633,Z1771,Z2729,Z3861⟩,⟨Z925,(R u70 Z1946 70),(R (R Z2884 u52 52) u64 64),Z3955⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4088 u29 29),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1155 71),(R (R Z2301 u41 41) u61 61),Z3382⟩,⟨Z503,(R (R Z1585 u96 96) u127 127),(R u112 (R Z2486 u108 108) 112),Z3691⟩,⟨(R u70 Z677 70),Z1812,(R u50 Z2764 50),Z3883⟩,⟨(R (R Z975 u28 28) u52 52),(R u71 Z1991 71),Z2909,Z3975⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4123,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u26 (R u25 Z1274 25) 26),Z2335,Z3443⟩,⟨(R (R Z550 u28 28) u44 44),(R u65 Z1681 65),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3756⟩,⟨(R u71 Z729 71),(R Z1851 u108 108),(R Z2804 u114 114),(R Z3909 u27 27)⟩,⟨Z1004,Z2043,(R (R (R Z3102 u108 108) u122 122) u123 123),Z4005⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4034 u29 29),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1074 6),(R (R Z2142 u41 41) u58 58),Z3301⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4165,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1427 u90 90) u96 96),(R u112 Z2369 112),Z3563⟩,⟨Z607,(R Z1744 u114 114),Z2691,Z3817⟩,⟨(R u50 Z858 50),(R u6 Z1914 6),Z2839,Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4072 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1116 7),Z2209,Z3339⟩,⟨Z448,(R u26 Z1500 26),(R u112 Z2413 112),Z3652⟩,⟨(R u6 Z648 6),Z1778,Z2745,Z3866⟩,⟨Z931,(R u70 Z1951 70),Z2890,Z3959⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4107,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u32 Z1168 32),Z2309,Z3388⟩,⟨Z510,(R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64),(R u121 Z2529 121),Z3710⟩,⟨(R u7 Z695 7),(R (R Z1825 u44 44) u52 52),(R u50 Z2771 50),Z3895⟩,⟨Z986,(R u71 Z1999 71),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),Z3982⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4129,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R (R u26 Z1295 26) u28 28) u58 58),Z2346,Z3498⟩,⟨Z554,Z1687,Z2627,Z3776⟩,⟨(R u32 Z742 32),(R Z1874 u5 5),(R u63 Z2808 63),Z3915⟩,⟨Z1034,(R u112 Z2054 112),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4039,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1089 70),(R (R Z2164 u108 108) u122 122),(R (R Z3312 u96 96) u127 127)⟩,⟨(R u65 Z396 65),(R (R Z1476 u89 89) u125 125),Z2380,Z3569⟩,⟨Z613,Z1749,(R Z2695 u114 114),Z3827⟩,⟨(R Z892 u90 90),(R u6 Z1921 6),(R Z2854 u127 127),Z3943⟩⟩,⟨⟨⟨Z161,(R Z4078 u29 29),Z161,Z161⟩,(R u71 Z1139 71),(R (R Z2219 u108 108) u123 123),Z3353⟩,⟨(R Z468 u90 90),(R (R Z1529 u90 90) u96 96),(R u112 Z2463 112),Z3658⟩,⟨(R u70 Z661 70),Z1786,(R Z2751 u125 125),Z3875⟩,⟨Z939,(R u7 Z1967 7),Z2899,Z3967⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4111,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u32 Z1181 32),Z2320,Z3417⟩,⟨Z519,(R u1 Z1644 1),(R u50 Z2560 50),Z3716⟩,⟨(R Z709 u31 31),Z1832,Z2783,Z3899⟩,⟨Z994,(R u71 Z2004 71),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3992⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4136,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1365,(R u112 Z2356 112),Z3508⟩,⟨Z561,(R u50 Z1699 50),(R Z2641 u123 123),Z3783⟩,⟨(R u112 Z772 112),Z1881,(R u63 Z2815 63),Z3919⟩,⟨Z1041,(R u121 Z2098 121),Z3198,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4023,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1053 u69 69),(R u121 Z2107 121),(R Z3208 u125 125)⟩,⟨⟨(R u71 Z312 71),Z4155,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1374 u89 89) u123 123),Z2361,Z3515⟩,⟨(R Z575 u108 108),(R u50 Z1710 50),Z2678,Z3792⟩,⟨(R u65 Z828 65),Z1890,(R u63 Z2823 63),Z3928⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4046,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1099 70),Z2170,Z3321⟩,⟨(R Z417 u89 89),Z1481,(R u63 Z2398 63),Z3617⟩,⟨Z625,Z1763,(R (R Z2721 u49 49) u61 61),Z3858⟩,⟨Z905,(R u70 Z1940 70),Z2863,(R Z3950 u27 27)⟩⟩,⟨⟨⟨Z188,(R Z4085 u29 29),Z188,Z188⟩,(R u71 Z1150 71),Z2278,Z3376⟩,⟨(R (R Z495 u9 9) u27 27),(R (R Z1582 u96 96) u127 127),(R u112 (R Z2483 u108 108) 112),Z3668⟩,⟨(R u70 Z673 70),Z1797,(R u50 Z2758 50),Z3880⟩,⟨Z950,(R u7 Z1977 7),Z2906,Z3972⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4119,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1210 u96 96),(R Z2328 u125 125),Z3434⟩,⟨Z528,(R u65 Z1673 65),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3735⟩,⟨(R u71 Z723 71),Z1848,(R Z2800 u114 114),Z3904⟩,⟨Z1001,(R Z2035 u48 48),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4029,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1069 6),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4160,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1421,(R u112 Z2366 112),Z3545⟩,⟨Z580,Z1730,Z2682,Z3810⟩,⟨(R Z840 u89 89),(R Z1901 u69 69),Z2835,Z3932⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4067 u27 27),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1105,(R (R Z2195 u44 44) u59 59),Z3333⟩,⟨(R u26 Z437 26),(R u32 Z1496 32),(R u112 Z2409 112),Z3642⟩,⟨(R u6 Z638 6),Z1774,Z2730,Z3862⟩,⟨Z926,(R u70 Z1947 70),(R (R Z2885 u52 52) u64 64),Z3956⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4102,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1156 71),(R (R Z2302 u41 41) u61 61),Z3384⟩,⟨Z504,(R u32 Z1601 32),(R u112 (R Z2487 u108 108) 112),Z3696⟩,⟨(R u70 Z679 70),(R (R Z1820 u44 44) u52 52),(R u50 Z2765 50),Z3884⟩,⟨(R (R Z976 u28 28) u52 52),(R u71 Z1993 71),Z2910,Z3976⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4126,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u26 (R u25 Z1275 25) 26),Z2336,Z3465⟩,⟨(R (R Z551 u28 28) u44 44),(R u65 Z1682 65),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3757⟩,⟨(R u71 Z730 71),Z1852,(R Z2805 u114 114),(R Z3910 u27 27)⟩,⟨(R (R (R Z1025 u5 5) u17 17) u29 29),(R u112 Z2045 112),(R (R Z3103 u108 108) u123 123),Z4006⟩⟩⟩,⟨⟨⟨⟨Z35,Z4036,Z35,Z35⟩,(R u6 Z1076 6),(R (R Z2143 u44 44) u58 58),(R u112 Z3302 112)⟩,⟨(R u71 (R u70 Z343 70) 71),Z1457,(R u112 Z2371 112),Z3564⟩,⟨Z609,(R Z1745 u114 114),Z2692,Z3823⟩,⟨(R u50 (R u26 Z860 26) 50),(R u6 Z1915 6),Z2844,Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4073 u27 27),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1120 7),Z2211,Z3341⟩,⟨Z451,Z1516,(R u112 Z2415 112),Z3653⟩,⟨(R u6 Z650 6),Z1780,(R Z2747 u125 125),Z3868⟩,⟨Z933,Z1952,Z2891,Z3960⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4108,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u32 Z1172 32),Z2311,Z3390⟩,⟨Z512,(R (R u32 (R Z1611 u31 31) 32) u64 64),(R u121 Z2531 121),Z3712⟩,⟨(R u7 Z697 7),Z1826,Z2777,Z3896⟩,⟨Z990,(R u71 Z2000 71),Z3052,(R Z3985 u27 27)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4130,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1353,Z2348,Z3500⟩,⟨Z556,Z1693,Z2630,Z3778⟩,⟨(R u32 Z745 32),(R Z1875 u5 5),(R u63 Z2811 63),Z3916⟩,⟨Z1035,Z2060,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4042,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1091 70),(R (R Z2166 u108 108) u122 122),Z3317⟩,⟨(R u65 Z399 65),(R (R Z1477 u89 89) u125 125),Z2382,Z3570⟩,⟨Z616,Z1751,(R Z2696 u114 114),Z3828⟩,⟨(R (R Z895 u90 90) u114 114),(R u6 Z1923 6),(R Z2856 u127 127),Z3944⟩⟩,⟨⟨⟨Z162,(R Z4079 u29 29),Z162,Z162⟩,(R u71 Z1142 71),(R (R Z2220 u108 108) u123 123),Z3357⟩,⟨(R Z472 u90 90),(R (R Z1530 u90 90) u96 96),(R u112 Z2464 112),Z3660⟩,⟨(R u70 Z664 70),Z1789,(R Z2752 u125 125),Z3876⟩,⟨Z942,(R u7 Z1968 7),Z2901,Z3968⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4113,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1186,(R Z2323 u125 125),Z3424⟩,⟨Z521,(R u1 Z1647 1),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3718⟩,⟨(R u71 Z714 71),Z1837,Z2787,Z3900⟩,⟨Z995,Z2005,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3993⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4137,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1370 u89 89) u123 123),(R u112 Z2357 112),Z3509⟩,⟨Z564,(R u50 Z1701 50),(R Z2642 u123 123),Z3784⟩,⟨(R u112 Z778 112),Z1883,(R u63 Z2817 63),Z3920⟩,⟨Z1043,(R u121 Z2100 121),Z3199,(R Z4017 u27 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
