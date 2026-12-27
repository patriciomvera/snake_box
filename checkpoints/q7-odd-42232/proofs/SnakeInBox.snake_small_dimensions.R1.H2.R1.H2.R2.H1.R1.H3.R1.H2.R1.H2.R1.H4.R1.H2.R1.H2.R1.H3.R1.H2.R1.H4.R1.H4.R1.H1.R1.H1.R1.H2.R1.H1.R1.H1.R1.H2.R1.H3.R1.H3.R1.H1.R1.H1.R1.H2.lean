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
private def s2440986 : Store4 := (node (node (node (node (node (lf 548883) (lf 7583703087) (lf 1135028616763637916) (lf 3375425)) (node (lf 819742003801809042) (lf 11584834534455804051482) (lf 62129722712109) (lf 3285391)) (node (lf 12819095703) (lf 1614019) (lf 141303419363505) (lf 116560447045686)) (node (lf 128104447385737) (lf 1958095) (lf 3219847) (lf 128104447385737))) (node (node (lf 148439304618014) (lf 11289668611578869858322) (lf 23622975520) (lf 3195211)) (node (lf 50031738724379) (lf 68723570860077) (lf 139104396091597) (lf 3424633)) (node (lf 3422871587) (lf 1468229558850871362) (lf 3080313) (lf 139650460008506)) (node (lf 102816082649251) (lf 6107586579) (lf 3260685) (lf 102816082649251))) (node (node (lf 1220629) (lf 104465954168982) (lf 196819964190790) (lf 3408215)) (node (lf 981886983818403986) (lf 4228309023) (lf 69826572574767) (lf 3408255)) (node (lf 1368103) (lf 981897982156300482) (lf 208915598770236) (lf 138552693194836)) (node (lf 90673421238059478307651620) (lf 188022327394326) (lf 3408153) (lf 90673421238059478307651620))) (node (node (lf 47830433718291) (lf 16711622839) (lf 136355549880488) (lf 3375461)) (node (lf 14832607389) (lf 1144019321196298398) (lf 140203907735727) (lf 138548666662936)) (node (lf 127005875298467) (lf 15906513101) (lf 210015244632126) (lf 136354877866086)) (node (lf 4228243495) (lf 190221619118106) (lf 3457327) (lf 4228243495)))) (node (node (node (lf 1597587) (lf 11216124826914795126824) (lf 14698602655) (lf 3522881)) (node (lf 1253401) (lf 105016045559963) (lf 8389533805) (lf 3441009)) (node (lf 270367) (lf 46734412128323) (lf 141303419314385) (lf 131953610063926)) (node (lf 8560118009301034123400) (lf 7583965261) (lf 3326211) (lf 8560118009301034123400))) (node (node (lf 13825851550) (lf 12617973908) (lf 1892547) (lf 3178833)) (node (lf 10404368998033204142098) (lf 12685107357) (lf 1080994218401956012) (lf 3539321)) (node (lf 1351843) (lf 126457663250626) (lf 25233924152) (lf 1884262)) (node (lf 1053937981860438178) (lf 121510599237829) (lf 3211535) (lf 1053937981860438178))) (node (node (lf 1243008891927830546) (lf 1515577) (lf 15638257863) (lf 3539287)) (node (lf 4093878299) (lf 69823216705591) (lf 69826438324271) (lf 3539327)) (node (lf 56628540153895) (lf 5436448843) (lf 141304224653533) (lf 128657222615126)) (node (lf 15906218155) (lf 14430036119) (lf 3195163) (lf 15906218155))) (node (node (lf 47832447049751) (lf 12416524441) (lf 1630363545496281130) (lf 3506533)) (node (lf 2214846487) (lf 4228325409) (lf 9372026984762366017742) (lf 1376296)) (node (lf 1384489) (lf 8707854109071898132676) (lf 140754603065534) (lf 136355146301546)) (node (lf 11879702699) (lf 14698504347) (lf 3277107) (lf 11879702699)))) (node (node (node (lf 1245321) (lf 97318457409704) (lf 17114521759) (lf 3227973)) (node (lf 119307280507029) (lf 104466222637210) (lf 8389501005) (lf 3391859)) (node (lf 270361) (lf 117111747289283) (lf 9445818464107210014896) (lf 1523770)) (node (lf 58827831894059) (lf 5839167571) (lf 3482023) (lf 58827831894059))) (node (node (lf 3422724115) (lf 1499191) (lf 128658297077922) (lf 3342673)) (node (lf 120407060603027) (lf 16980091053) (lf 62129856929895) (lf 3391869)) (node (lf 1351717) (lf 58829979607107) (lf 141303956054201) (lf 2064508)) (node (lf 3020251173) (lf 120960776315076) (lf 3326223) (lf 3020251173))) (node (node (lf 14295408787) (lf 66524279136297) (lf 1071984270166769830) (lf 3490139)) (node (lf 10537361557) (lf 105015911309471) (lf 110621361578709332567638062) (lf 1245208)) (node (lf 10846928735012546469922) (lf 7315529805) (lf 140754468831452) (lf 139652339056726)) (node (lf 12684992677) (lf 136903762043033) (lf 3309861) (lf 12684992677))) (node (node (lf 118207768879251) (lf 1116994424628641944) (lf 15906726059) (lf 3457383)) (node (lf 4228112407) (lf 1441185969646010400) (lf 9372026984762097385646) (lf 126455112319016)) (node (lf 97318121824421) (lf 7449747535) (lf 141304224751857) (lf 138554572243056)) (node (lf 11745452199) (lf 121510733455517) (lf 3473719) (lf 11745452199)))) (node (node (node (lf 1679517) (lf 3691405347) (lf 139652608147614) (lf 3211591)) (node (lf 7969822186296669536392) (lf 1548349) (lf 132507057873101) (lf 3539315)) (node (lf 2617548835) (lf 1630279) (lf 9445818463007429755056) (lf 128655343566906)) (node (lf 102816082665643) (lf 6107619411) (lf 3211529) (lf 102816082665643))) (node (node (lf 10134659219) (lf 105015777091751) (lf 23891312676) (lf 3473749)) (node (lf 120409073868947) (lf 4228341815) (lf 69826572574823) (lf 3506557)) (node (lf 11342749859) (lf 120410282221763) (lf 140754200232120) (lf 126458065109076)) (node (lf 7315267629) (lf 1761367) (lf 3326229) (lf 7315267629))) (node (node (lf 14295474325) (lf 8120639513) (lf 136905372803241) (lf 3440993)) (node (lf 12684894365) (lf 140200551833775) (lf 132507192090799) (lf 126454038577176)) (node (lf 100617059377319) (lf 14832738507) (lf 2089087) (lf 138553095848026)) (node (lf 1433647) (lf 136354006220952) (lf 3195179) (lf 1433647))) (node (node (lf 100615985488019) (lf 34638576115739) (lf 1071986469458493610) (lf 3457387)) (node (lf 1319071) (lf 5033730115) (lf 62129856716849) (lf 138549740404776)) (node (lf 128104984289447) (lf 1712335) (lf 141304157634800) (lf 139654889193596)) (node (lf 16040452263) (lf 139103053717661) (lf 3391803) (lf 16040452263))))) (node (node (node (node (lf 548899) (lf 3288703017) (lf 1135028616360984732) (lf 3408193)) (node (lf 963857191877664914) (lf 11584834534455803985946) (lf 8389501035) (lf 3309935)) (node (lf 1302679) (lf 1630403) (lf 141303419347177) (lf 117659958689846)) (node (lf 128105521225897) (lf 1712209) (lf 3227907) (lf 128105521225897))) (node (node (lf 1433759) (lf 12685090965) (lf 23622975520) (lf 3244363)) (node (lf 50031738740763) (lf 8389107757) (lf 139104396091565) (lf 3449251)) (node (lf 3422904355) (lf 127008023044291) (lf 25233924152) (lf 1736788)) (node (lf 129205167055019) (lf 1744981) (lf 3293453) (lf 129205167055019))) (node (node (lf 46730922074131) (lf 101167352037526) (lf 196819964190758) (lf 3424599)) (node (lf 981886983952621714) (lf 8523341879) (lf 69826438324327) (lf 3441023)) (node (lf 56627600613411) (lf 1053955576194228418) (lf 25502392380) (lf 139652204838996)) (node (lf 11879686315) (lf 14564384967) (lf 3424537) (lf 11879686315))) (node (node (lf 47830836387863) (lf 101717107875993) (lf 1925227) (lf 3391845)) (node (lf 8117414157133615939732) (lf 1144019321196232862) (lf 140203773485263) (lf 139648178307096)) (node (lf 127005875364007) (lf 14832738501) (lf 17249067247) (lf 138553901154406)) (node (lf 7449468967) (lf 1558295504352788506) (lf 3244337) (lf 7449468967)))) (node (node (node (lf 1597603) (lf 132503030849709) (lf 17114554575) (lf 3547567)) (node (lf 18143619768341) (lf 103916399583387) (lf 7584194637) (lf 3457393)) (node (lf 2214830105) (lf 5704818755) (lf 141303419314353) (lf 136351656640566)) (node (lf 8560118009301034107016) (lf 1513271052884099148) (lf 3350935) (lf 8560118009301034107016))) (node (node (lf 1204243) (lf 12349374612) (lf 1892515) (lf 3211601)) (node (lf 87421711769747) (lf 16980091067) (lf 1135037413930401964) (lf 3187075)) (node (lf 11476983971) (lf 1663051) (lf 25233924152) (lf 1917034)) (node (lf 1053944578930204834) (lf 121510599237781) (lf 3244303) (lf 1053944578930204834))) (node (node (lf 10268876947) (lf 3825655849) (lf 15638257831) (lf 3359067)) (node (lf 2214830101) (lf 69823216705583) (lf 69826438291535) (lf 92369177608216)) (node (lf 56628003266595) (lf 5167996997) (lf 141304224653501) (lf 131955757547606)) (node (lf 11879686309) (lf 118761685827734) (lf 3244315) (lf 11879686309))) (node (node (lf 10256632915856673923090) (lf 16711622825) (lf 13355938164705535279146) (lf 3359079)) (node (lf 4228128799) (lf 4094107681) (lf 9372026984762366017710) (lf 116559507521576)) (node (lf 10920724719606218145828) (lf 1695823) (lf 141304359002361) (lf 138554169589866)) (node (lf 11879702695) (lf 120960977551514) (lf 3359031) (lf 11879702695)))) (node (node (node (lf 1376393) (lf 131953275027628) (lf 139652608213198) (lf 3293509)) (node (lf 119307280507017) (lf 855787295844155546) (lf 8389500973) (lf 3424627)) (node (lf 10805821596) (lf 13691822274) (lf 8892402629997261095088) (lf 116560715481146)) (node (lf 58827831861283) (lf 6107603027) (lf 3514795) (lf 58827831861283))) (node (node (lf 1812127763) (lf 11437260579666835947558) (lf 7315431461) (lf 3375445)) (node (lf 120409073885339) (lf 16980091037) (lf 69826572574827) (lf 3416479)) (node (lf 2751766563) (lf 12175256455500821782594) (lf 136904835801273) (lf 2080894)) (node (lf 7315234859) (lf 120960776315028) (lf 3178773) (lf 7315234859))) (node (node (lf 10537345173) (lf 66524279136281) (lf 136905372803303) (lf 3318163)) (node (lf 12684861595) (lf 140200551866551) (lf 110621361578709332299202606) (lf 116558433779736)) (node (lf 96218610196643) (lf 7315497029) (lf 140754468831420) (lf 126458467762266)) (node (lf 15906218149) (lf 136903762026649) (lf 3162407) (lf 15906218149))) (node (node (lf 100615985504407) (lf 1531963) (lf 130307900137643) (lf 3359083)) (node (lf 10805829787) (lf 1441185969377509408) (lf 1974385) (lf 128654135607336)) (node (lf 92919941079177) (lf 5302214727) (lf 141304291885304) (lf 139654083887216)) (node (lf 12819226795) (lf 139103053766861) (lf 3506487) (lf 12819226795)))) (node (node (node (lf 1679533) (lf 3691405331) (lf 139652339712158) (lf 3227975)) (node (lf 7969822190145161576584) (lf 4094124077) (lf 132507057873069) (lf 3252619)) (node (lf 2885984291) (lf 56630687883331) (lf 679987) (lf 131953878499386)) (node (lf 129204361732267) (lf 5839151171) (lf 3178765) (lf 129204361732267))) (node (node (lf 10403094675) (lf 105015777091735) (lf 195720318058532) (lf 3490133)) (node (lf 837756402579759250) (lf 4228341807) (lf 62129856897103) (lf 3539325)) (node (lf 11611185315) (lf 129207314784459) (lf 136904768684216) (lf 128657088397396)) (node (lf 4094009381) (lf 188022327492678) (lf 3211543) (lf 4094009381))) (node (node (lf 954848893111279762) (lf 66524279021593) (lf 136355549880550) (lf 3490145)) (node (lf 14832378013) (lf 140200551833759) (lf 140203907735783) (lf 128653061865496)) (node (lf 127005338443943) (lf 15906480331) (lf 25636626542) (lf 139652607492186)) (node (lf 3288719403) (lf 1794139) (lf 3244331) (lf 3288719403))) (node (node (lf 118208171532435) (lf 32439015923739) (lf 1941613) (lf 3178861)) (node (lf 10671579287) (lf 5033746499) (lf 1657386792662171728) (lf 139649252048936)) (node (lf 128105521160359) (lf 16040730831) (lf 3162371) (lf 128105521160359)) (node (lf 16040583343) (lf 1135028616763703500) (lf 3440955) (lf 16040583343))))) (node (node (node (node (lf 141841429446674) (lf 7583703085) (lf 14698602703) (lf 3440961)) (node (lf 963870386419859607) (lf 11584834533905444192282) (lf 7315742797) (lf 3375473)) (node (lf 1564831) (lf 1663171) (lf 132507057856721) (lf 126456051843126)) (node (lf 6789194545579406164104) (lf 5436465229) (lf 3260675) (lf 6789194545579406164104))) (node (node (lf 1695903) (lf 12684927125) (lf 23622975520) (lf 3260747)) (node (lf 50031738707987) (lf 8389107741) (lf 1135039063399416012) (lf 3473785)) (node (lf 11208532131) (lf 127008023109831) (lf 25233924152) (lf 1753174)) (node (lf 129205167022243) (lf 186922681647172) (lf 3326221) (lf 129205167022243))) (node (node (lf 46731190509587) (lf 855785096552431766) (lf 196819494158374) (lf 3473751)) (node (lf 2214830107) (lf 8523341871) (lf 61030076833839) (lf 3473791)) (node (lf 30239724216359) (lf 1053962173398212802) (lf 208915598770236) (lf 119861129461846)) (node (lf 11611234469) (lf 14564384919) (lf 3522841) (lf 11611234469))) (node (node (lf 47832447000599) (lf 136901614297257) (lf 61030211084363) (lf 3424613)) (node (lf 1302559) (lf 1144019320927797406) (lf 140203773485231) (lf 100066832859176)) (node (lf 1035923583082487970) (lf 15906480325) (lf 17249067199) (lf 139653412798566)) (node (lf 7449600047) (lf 14832853195) (lf 3309873) (lf 7449600047)))) (node (node (node (lf 13020446866) (lf 132503030849705) (lf 17114554527) (lf 3178821)) (node (lf 10330428900450345598996) (lf 105015911211163) (lf 7584194605) (lf 3482023)) (node (lf 2214830105) (lf 5704884293) (lf 141303419117745) (lf 138550679928886)) (node (lf 1400875) (lf 14027440332) (lf 3416479) (lf 1400875))) (node (node (lf 1543675923) (lf 12617810068) (lf 1925315) (lf 3244369)) (node (lf 120407194837147) (lf 139100906021037) (lf 1135039063399170220) (lf 3219847)) (node (lf 1368227) (lf 58829979623499) (lf 141303956185305) (lf 1966192)) (node (lf 1417261) (lf 119311307415701) (lf 3260687) (lf 1417261))) (node (node (lf 117108257235091) (lf 3825655833) (lf 131407277777063) (lf 3391835)) (node (lf 4093911069) (lf 69823216705567) (lf 69826438291503) (lf 100065759117336)) (node (lf 56628540137507) (lf 7315497035) (lf 141304224522429) (lf 136353804124246)) (node (lf 12685025453) (lf 136903762043093) (lf 3277083) (lf 12685025453))) (node (node (lf 87421443301523) (lf 16711622809) (lf 1630362445917274154) (lf 3408231)) (node (lf 2080595991) (lf 4094042145) (lf 8855513644349823500462) (lf 117659019165736)) (node (lf 10920724719606218145800) (lf 5436465227) (lf 141304359002353) (lf 139653681234026)) (node (lf 12819243183) (lf 121510733455565) (lf 3408183) (lf 12819243183)))) (node (node (node (lf 147339658756124) (lf 131953275011240) (lf 119861130412190) (lf 3342661)) (node (lf 119309428007063) (lf 103366643761306) (lf 110016824881924623630434348) (lf 3473779)) (node (lf 10805821592) (lf 14228693186) (lf 9445818464107209818288) (lf 117660227125306)) (node (lf 10994520702001000833058) (lf 5704933443) (lf 3547567) (lf 10994520702001000833058))) (node (node (lf 3422740499) (lf 11437260579666835947542) (lf 23891640388) (lf 3391829)) (node (lf 102815008776339) (lf 1135011022429847708) (lf 62129856929871) (lf 3441021)) (node (lf 3020234789) (lf 12175328513094859710530) (lf 140754200363224) (lf 117661971955796)) (node (lf 3288703013) (lf 118761551593620) (lf 3227925) (lf 3288703013))) (node (node (lf 117108525703317) (lf 3825541145) (lf 132506789404841) (lf 3375457)) (node (lf 14832345243) (lf 140200551866543) (lf 140203907735787) (lf 117657945423896)) (node (lf 100616656707747) (lf 14027432139) (lf 140754468700348) (lf 128657491050586)) (node (lf 15906349229) (lf 136354006221012) (lf 3457321) (lf 15906349229))) (node (node (lf 118208171548823) (lf 34638710399003) (lf 16040943787) (lf 3391851)) (node (lf 10805829783) (lf 1441184869865881632) (lf 62129856946257) (lf 131952670539816)) (node (lf 128104447402149) (lf 7449731147) (lf 141304291885296) (lf 138555109113976)) (node (lf 16040452267) (lf 139103053766813) (lf 3522871) (lf 16040452267)))) (node (node (node (lf 13691617436) (lf 3959840803) (lf 2883664) (lf 3342663)) (node (lf 7969822190145161560200) (lf 4094124061) (lf 139104127639757) (lf 3375481)) (node (lf 3422855203) (lf 56630687948871) (lf 24830951474) (lf 136351925076026)) (node (lf 102815948431523) (lf 5839151123) (lf 3195149) (lf 102815948431523))) (node (node (lf 10403111059) (lf 101717107859607) (lf 1892455) (lf 3539285)) (node (lf 981871590655615122) (lf 8523341883) (lf 62129856897071) (lf 3359103)) (node (lf 11611218085) (lf 129207314800843) (lf 2072701) (lf 131955623329876)) (node (lf 7315234853) (lf 188022327492630) (lf 3277079) (lf 7315234853))) (node (node (lf 1237015) (lf 12416639145) (lf 131957033582760) (lf 3514795)) (node (lf 12684861589) (lf 860289795624386718) (lf 132507192058031) (lf 131951596797976)) (node (lf 127005875314855) (lf 14027432133) (lf 210015244632126) (lf 128658296356966)) (node (lf 3288719399) (lf 190221619183690) (lf 3260715) (lf 3288719399))) (node (node (lf 118209782145171) (lf 94902964506261946789871642) (lf 7584194667) (lf 3342701)) (node (lf 12819095707) (lf 13356277955) (lf 1657386792662171696) (lf 102266795671606)) (node (lf 128104984289445) (lf 1695947) (lf 3187075) (lf 128104984289445)) (node (lf 8781505959783715651750) (lf 995415378645057692) (lf 3522875) (lf 8781505959783715651750))))) (node (node (node (node (lf 1335443) (lf 7583703081) (lf 17114554583) (lf 3473729)) (node (lf 963870386419851410) (lf 105016045559979) (lf 7315742765) (lf 3408241)) (node (lf 1318945) (lf 1613893) (lf 141303419347121) (lf 128655075131446)) (node (lf 8560118005452542083208) (lf 7583965263) (lf 3293443) (lf 8560118005452542083208))) (node (node (lf 1695919) (lf 12617973924) (lf 1925351) (lf 3342667)) (node (lf 10404224882845128286226) (lf 12685107373) (lf 1135039063399415980) (lf 3506553)) (node (lf 11476967587) (lf 117661570228418) (lf 25233924152) (lf 1785946)) (node (lf 837765199746654370) (lf 186922681647124) (lf 3162383) (lf 837765199746654370))) (node (node (lf 46731190542357) (lf 104465886920854) (lf 16040927463) (lf 3490135)) (node (lf 1946378261) (lf 8523341855) (lf 69826438324303) (lf 3506559)) (node (lf 56628003282983) (lf 1679437) (lf 208915598770236) (lf 126458199326806)) (node (lf 12684992683) (lf 119311441649815) (lf 3162395) (lf 12684992683))) (node (node (lf 47832446984211) (lf 136901614297241) (lf 1630363545496281162) (lf 3457381)) (node (lf 2214846491) (lf 4228358177) (lf 140203773452463) (lf 102265856147496)) (node (lf 1035927981531652258) (lf 15906611405) (lf 17114718399) (lf 131957099724906)) (node (lf 91277957943850287122169894) (lf 14832853147) (lf 3227955) (lf 91277957943850287122169894)))) (node (node (node (lf 17716936713) (lf 132503030833321) (lf 17114521807) (lf 3195205)) (node (lf 101715094462613) (lf 104466222637226) (lf 68727060930605) (lf 3359091)) (node (lf 270365) (lf 1459212463857246274) (lf 9445818464107210014928) (lf 139650191573046)) (node (lf 58827831877675) (lf 16107839694) (lf 3449251) (lf 58827831877675))) (node (node (lf 1812111379) (lf 103366442385556) (lf 1925283) (lf 3260753)) (node (lf 102814874558611) (lf 139100906021021) (lf 1957999) (lf 3375485)) (node (lf 1400995) (lf 58829979639883) (lf 141303956185273) (lf 2031736)) (node (lf 3288703019) (lf 121510330671253) (lf 3293455) (lf 3288703019))) (node (node (lf 10537312403) (lf 8120639543) (lf 16040911015) (lf 3440987)) (node (lf 4093878293) (lf 105015911309487) (lf 110620845065368920025317422) (lf 102264782405656)) (node (lf 56628540203047) (lf 5436448837) (lf 139104127525053) (lf 138552827412566)) (node (lf 15906250925) (lf 119311441764505) (lf 3178789) (lf 15906250925))) (node (node (lf 100615582834835) (lf 136901614182553) (lf 1630363545428901930) (lf 3424615)) (node (lf 4228112411) (lf 1441185969646010416) (lf 9372026984762365821102) (lf 119858042454056)) (node (lf 10920724719606218129416) (lf 5436465223) (lf 141304358969585) (lf 136355548954736)) (node (lf 16040468655) (lf 139103053766869) (lf 3424567) (lf 16040468655)))) (node (node (node (lf 1417373) (lf 3959873587) (lf 139652608213150) (lf 3162439)) (node (lf 6789122479188201341064) (lf 104466155389082) (lf 139104396091627) (lf 3506547)) (node (lf 1335331) (lf 116561924366530) (lf 9445818464106941382832) (lf 126456320278586)) (node (lf 10994736874783114616866) (lf 5704933395) (lf 3383707) (lf 10994736874783114616866))) (node (node (lf 3422773267) (lf 11437260579666835849238) (lf 23891640356) (lf 3424597)) (node (lf 120409073901723) (lf 1564735) (lf 62129856929839) (lf 3473789)) (node (lf 1315075283132653602) (lf 129206509478091) (lf 140754200363192) (lf 119860995244116)) (node (lf 4094042157) (lf 120960574849172) (lf 3277077) (lf 4094042157))) (node (node (lf 14295441557) (lf 8120639529) (lf 136904835915945) (lf 3408225)) (node (lf 10805813397) (lf 140200551866527) (lf 132507192090831) (lf 119856968712216)) (node (lf 127004935774371) (lf 13758980293) (lf 139104060407996) (lf 131956025983066)) (node (lf 8707709976289488486564) (lf 119311374647448) (lf 3162411) (lf 8707709976289488486564))) (node (node (lf 118209782161559) (lf 33539064487963) (lf 15772246187) (lf 3441003)) (node (lf 12819112095) (lf 4765294659) (lf 62129856946225) (lf 136350717116456)) (node (lf 101716705222823) (lf 7449731143) (lf 141304291852528) (lf 139654620758136)) (node (lf 12819226791) (lf 139103053717709) (lf 3359035) (lf 12819226791)))) (node (node (node (lf 647199) (lf 3959840787) (lf 2883616) (lf 3162443)) (node (lf 1269787) (lf 8389107771) (lf 139104127639725) (lf 3408249)) (node (lf 2886000675) (lf 1468220762757849154) (lf 2039929) (lf 138550948364346)) (node (lf 129205167038635) (lf 6107586627) (lf 3244301) (lf 129205167038635))) (node (node (lf 84672462880915) (lf 104465954168998) (lf 61029808136231) (lf 3359063)) (node (lf 981886983952629915) (lf 4228309039) (lf 69826572574799) (lf 3383707)) (node (lf 94569275629730) (lf 129207314768067) (lf 25502392428) (lf 136353669906516)) (node (lf 7315365933) (lf 1540278906820018198) (lf 3326231) (lf 7315365933))) (node (node (lf 30238247673875) (lf 12416639129) (lf 136355080093864) (lf 3539297)) (node (lf 14832345237) (lf 1144019321196298414) (lf 140203907735759) (lf 136349643374616)) (node (lf 100617059360931) (lf 14832771277) (lf 25636626494) (lf 131956831289446)) (node (lf 7449485359) (lf 190221619183642) (lf 3457325) (lf 7449485359))) (node (node (lf 118209782210711) (lf 11584834534455804051498) (lf 68727060930667) (lf 3244399)) (node (lf 1302683) (lf 13624713411) (lf 1657386792527724592) (lf 1490998)) (node (lf 128105521160357) (lf 1695943) (lf 3195139) (lf 128105521160357)) (node (lf 1450033) (lf 1135028616763703452) (lf 3350935) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b923bdc249044d 0x93c294477d84ae 0x1dfe02b83b48a53 0x1a723c0c0770795) (w 0x1474291868f0d7e 0x1e162c786b48f07 0x16a401047878a7e 0x15fc35685a88f13)) (q (w 0x53c3c5c0050042 0xb242ae478d829a 0x127c24e801c8f1f 0x1e4e35586288f23) (w 0x1e562cb869d0a41 0x10da3c9c7930b4d 0x1afc2f547978262 0x166a3cdc69d0f33))) (q (q (w 0x542bd879d8d56 0x15ec002479f800a 0x1e8e25884428f43 0x160600a85810b39) (w 0xabc3c8459d8b52 0x1e961f9801c8b53 0x1e9e31f85970c65 0x8ca3d4c3bd074e)) (q (w 0x19411a47ab8292 0x1ebe2c886668f5b 0x19c23d8c041074d 0x17c62f887b38d1a) (w 0x1e323dac2330886 0x1a7a3dbc06900ce 0x10e23dcc6630d66 0xb5401447bb860e)))) (q (q (q (w 0xd6c2a847bd85ae 0x1f061ad83ea8f7f 0x19ca3e1c1fb0051 0x120c23346738d7e) (w 0x1f1e23e84688f8b 0x1efa0cac1db0329 0xe4c28e47bf86b2 0x1f2e35f866a8f93)) (q (w 0x17762e686810bb9 0xeea3e6c2610485 0x1f461cc87cf863a 0x1b0a30dc69b0c35) (w 0x1f5632187d38d46 0x165c3ebc69d0a55 0x17de2cb85f68fb3 0x1af23edc7cb0d39))) (q (q (w 0x1f7e34e87dd8d7e 0x14ea3f0c3670801 0x1acc31a47e384d6 0x199c34686388fcb) (w 0x1f9e2c9863a8ccf 0x14923f4c25d0485 0x138401447eb8fbe 0x14923f7c4110fdb)) (q (w 0x18d631a858d0d3e 0x14ea3f8c3cd0a71 0x1ac42a147f3879a 0x1acc35847f58b1a) (w 0x150c3fcc69f0fef 0x136c2b447fb8a56 0x1ffe18883b08ffb 0x150a2c8c5910ba9))))) (q (q (q (q (w 0x98412045d5853e 0x165c34284fc9003 0xaac14848038d7a 0x165c35e855e900b) (w 0xeec1bb855a900f 0x202e3ef855e9013 0x122421b480d8a4a 0x172635685c8901f)) (q (w 0x148a408c10505c9 0x1814409c58f0d42 0x1a843518604902b 0x171e35585c6902f) (w 0x180240cc58f0d41 0x15722f5c5eb0d7e 0x128c00e46018fa6 0x198e35986629037))) (q (q (w 0x156a3f5c7eb0ab5 0x98429c437186e2 0x207e2298534903b 0x18ec2a185930d71) (w 0x18ee2c786588b27 0x15a2410c1f70051 0x1f7432a47ef8fde 0x20960ae87e89047)) (q (w 0xa423cac7950d79 0x12e4221482785a6 0x20ae25c84409053 0x206a416c7850c6d) (w 0x7dc171481b8942 0x1f74330482f820a 0x132e265855a9063 0x1f5c2cb866b0889)))) (q (q (q (w 0x20ce05c82968faf 0x14fa41ac2610a75 0xbf419448378912 0x20ee1cc83de9073) (w 0x13e617984f90845 0x162e010858b0b61 0xacc15884a10039 0x20f635f863e8b63)) (q (w 0x190a3d3c7a70775 0x1f541dd46438d46 0x2106161855e907f 0x1aba421c3d10a75) (w 0x211e29f88458fba 0x14e2424c26d0a6d 0xb0c2ae484b84da 0x213e3f2869e909b))) (q (q (w 0x157a428c8190a41 0x1a7c29048538f2a 0x148242bc58d10ab 0xfd43d248598f72) (w 0x1d441e687428f4b 0xc5e1b1831690b7 0x206a42ec15d0311 0x217e2aa855307f2)) (q (w 0x2186092823d0455 0x1e7a30fc6ab0c3d 0x294431c331065a 0x64c1ef83dd0142) (w 0x194c3414865831e 0x133e01084cf0b5e 0x14fc2d7c8570d61 0x219e3c3866490af)))))) (q (q (q (q (q (w 0x1f9c1d34869886a 0x120c29f486b8d4e 0x21be2c686b110db 0x10d23d0c57d0f41) (w 0x1e1c350487190b2 0x166e2cd801490e7 0x15f42e7c5cf026d 0xbca2bdc0050af6)) (q (w 0xcca2bec1090582 0xd362378469069a 0x11be00a879d0ba5 0xbba1dfc319077d) (w 0x820dac1bb036a 0x174e087859d8b3a 0x10d22bfc6ad0afd 0xa64113479d88fa))) (q (q (w 0x21de10b851c90eb 0x14da43cc4830a81 0x10d243dc4530ae2 0x8d243ec485061a) (w 0x1e8243fc0650572 0x130c22148818736 0x221613082269107 0x8d23c2c7850cc9)) (q (w 0x1e1443c4887842e 0xe9c41685449113 0x12cc2ad482d8722 0x223633084369117) (w 0x1822447c6bd0b2e 0x1b2417885958b2a 0x1c00484309123 0x22562b685509127)))) (q (q (q (w 0xaf444bc11105e1 0x226e2b685529133 0x1e0a44ec2bd0abd 0x216421b489f8722) (w 0x219e433843690b3 0x14da450c391074d 0x99412148a384d6 0x229e1c883a4914b)) (q (w 0xef2454c20709f9 0x10411448ab80ca 0x1ea61c887a8915b 0x107a457c111083d) (w 0xef431f85970caa 0x5b231fc0650222 0x1e9c450416d840e 0x22c614c85428f4f))) (q (q (w 0x149420f863b0d41 0x1a8612c863b8222 0x1a42456c2991159 0x1472459c6410d66) (w 0x110a45ac5970d1e 0x1af442048b7829a 0x21ac29348b98b2e 0x22ee351866e8a4f)) (q (w 0x1a8c2f748bd8d86 0x110a45fc6c30bdf 0x22e432a48c18292 0x148445c869c9187) (w 0x163c361855a9173 0x1e542ad458f8cde 0x231e1e8884a918b 0x9c2464c475052d))))) (q (q (q (q (w 0x13d420e48cb80ae 0x233e2588440919b 0x20da468c2670135 0x195a469c58d0d62) (w 0x235620f85430fee 0x235e15b805d1001 0x156a46cc8730a45 0x237629f88db908a)) (q (w 0x20da46fc8450a85 0x165e35e85970d5e 0x1af4470c6bf0d09 0x238e3e586ae8d7b) (w 0x14fa472c48910e5 0x21ca2c6c58d0d62 0x2212358c52108f6 0x151a439c4370262))) (q (q (w 0xc1c21a48e78ff2 0x23ae23f853e91d3 0x231232dc65d0cb5 0x208c20f48ed8986) (w 0x23be174852a9047 0x1102478c1110849 0xeec322868d0ce2 0x239647285208ce3)) (q (w 0x8ca2d5c5ab0041 0x1572479c2350f6e 0x213c1d248f5857a 0x1a34345484f8a42) (w 0x20ac45e855e8d17 0x182c32f841e917b 0x1f4c34946098c12 0x181a3e9c51d0ab6)))) (q (q (q (w 0x1f6433548f78d16 0x23e623b82968fb3 0x107a2fac60b0be9 0x1a8c2e140cd819a) (w 0x1974363855a8b87 0x1a8c33248fb8c8e 0x13ec2c686868ccb 0xe943c3863691fb)) (q (w 0x18de35186368f0f 0x10da27fc20709fd 0x1a042de48ff891a 0x2406010806b0b5a) (w 0x240e44a85b10aa9 0x241628e88b30775 0xd0a483c0dd1035 0x1aac2d3434385fe))) (q (q (w 0x21dc45988aa8b4f 0x242606983ea9167 0x14141c6835f0aa1 0x242e1e683b28a0b) (w 0x144428b84a10719 0x243e16a8568921b 0x2084228491189c2 0x15a420889138786)) (q (w 0x15bc26d881f08a6 0xc0c1944915881e 0x1afc3478876922f 0x10dc33087110dfe) (w 0xff406f822d0262 0x1a3e23d854f0942 0x103c43bc4110051 0x246e22c88a29233))))))) (q (q (q (q (q (q (w 0x1c8a3e4c7c90e4d 0x240c40d80e110be 0x17b435986910f92 0x145415b84070466) (w 0x15bc207890d0a0a 0x52448c81ed09c2 0x1a4428e47c98496 0x85c3e486e88d23)) (q (w 0x155442f868e923b 0x206c3e482b30a36 0x141428a891d0dce 0x13840f682d9121a) (w 0x103c20387bd1232 0x246416c86ff0ade 0x243422c89150e52 0x15bc48c84e103da))) (q (q (w 0x103c2b787ef081e 0x1a3e15c82328a0b 0x1fbe12587c9842e 0x1c621b0c3610719) (w 0x37402d490d853e 0x247e1158227123b 0xb8a490c56f0a69 0xdbc1dd4923820a)) (q (w 0xfdc00e49258846 0x1804337492787f2 0x196406685428c03 0x8c16f466f8d6a) (w 0x5c25442df85c2 0x58412342e18032 0x85c16482809253 0x24b60ae823e9257)))) (q (q (q (w 0x129a30bc6ab0c2d 0x1a1a252c4a50036 0x13f42a084a78fee 0x1cde1cc8736925f) (w 0x1cea335c8e10cd5 0x69414748e188fe 0xe2c3c980209263 0x24ce261855a8f27)) (q (w 0x150249ac1c5051d 0x4ac1474937908a 0x24ee23e873a9273 0x22aa307c6ad0c1d) (w 0x68c147493d8a36 0x184634d8610927f 0x12309c6530c25 0x1fdc320457f8afe))) (q (q (w 0x250e1cc83ba9283 0x168e00a86530b45 0x824a2c1c90351 0x67c14745a78b4e) (w 0x126424d801c928f 0x252e1cc87349293 0x19d24a6c0ff0521 0x11cc1f546758d66)) (q (w 0x239e473852488e7 0x146233cc68d0cf1 0x15721bdc51106f6 0x70c109494f8d7a) (w 0x4e409e81a892a3 0x146c1df845092a7 0xefe11b82350282 0x6521a1c3570685))))) (q (q (q (q (w 0x12244334195835e 0x160e2c1800490cf 0x122c2c5850009 0x162400245878b0e) (w 0x16262d08014800b 0x522cfc59f0029 0x16b401040158b4a 0x7062ef81c08043)) (q (w 0x8820f3c5e103cd 0x17a411045a18bce 0x169634a851c8443 0x14722d6c6930a39) (w 0x1a6428e45df8d2e 0x70634681c08a3b 0x191a0f3c68d03cd 0x197432845e18cba))) (q (q (w 0x171630585c48bcf 0x192a2f4c60b0bf9 0x1acc2fc45fd8d7e 0x182e359864c8bf3) (w 0x16b2323c6b30d21 0x1aac2eb45ad8d46 0x176635685d88baf 0x16d2310c6ad0c41)) (q (w 0x1a6c2c145b58d36 0x168634d85a08b07 0x18ba312c6810c49 0x1a042c2462f8d02) (w 0x162634085888b0b 0x161a010c6810041 0x17fc2dc45878ca6 0x16fe2ff85be8b73)))) (q (q (q (w 0x52002c5ff0009 0x7a44a840158bfe 0x192e09a84368bff 0x52411985eb05dd) (w 0x193610b82b90496 0x1946088825505e9 0x194e15c824b05dd 0x8ac11481d1027d)) (q (w 0x1a0600380510cbb 0xec2346c07d0481 0xec2348c3b501be 0x1b32349c6910802) (w 0x1b2a34ac2550496 0x1a5634a86e5049a 0x20a34bc129044d 0x9420946998206))) (q (q (w 0x8c20d4413882e 0x13c61c084f1082f 0x1d9a34dc2c90abd 0x1bf2351c4890906) (w 0x120c21a46ab9082 0x1ace07f80ba8d5b 0x1db235fc4b108cd 0x255621a89518906)) (q (w 0xe3a355c89d0d55 0x40c042495786f2 0x256e241870692b3 0x94e12982510d95) (w 0x94c372825b0d99 0x96e15c828084a7 0x1b961c483870b39 0x8ca4aec19b08f1)))))) (q (q (q (q (q (w 0xe641de495f842e 0x258e323869e92c3 0xe924b2c5830c45 0x1430e4967861a) (w 0x1b024b4c3730642 0x25b634d896b8c8e 0x7024b7c2670a6d 0x219423441c1890e)) (q (w 0x19324b8c5fd0ce6 0xae4387464d840e 0x25d6052879e92e7 0x14e24bbc05d0481) (w 0x25ee1e9897984ce 0xa6c101818f0381 0x114c29b41c1826a 0x22e045841e8407))) (q (q (w 0xb2e16682cb0b39 0x8d2166c4c30fa5 0x16d42e547d38592 0x25fe2ca86c892fb) (w 0x10724c0c0e107f9 0x81c32849838cb6 0x261e03b8240930b 0x1e2a4c4c20705dd)) (q (w 0x191a0a1c1470286 0x12c4454498b873e 0x263e1e68534931b 0x1f7e29187df0d35) (w 0x19f624a80150cf9 0x1e824c8c3a10b05 0xcd24c9c395072e 0x17a4364499586da)))) (q (q (q (w 0x7417f8908932f 0xfbc1db83650626 0xec359490983aa 0x37400e87bf07d6) (w 0x15542a881d51212 0xdf41a147bf87de 0x26663c885529213 0x266e245838909f5)) (q (w 0x16b24cec10f083d 0x194365499f8722 0x268e1c883bc9343 0x177605485dd032d) (w 0xe924d2c3710839 0xa02184c3950612 0x5aa4d3c299013e 0xa24d4c1df03c6))) (q (q (w 0xf444bc49ab880a 0x26b61c8875092f3 0x166a4d7c6c10abd 0x169c2d585830612) (w 0xe541cb857e8613 0x26ce31087889363 0x169241fc83f0995 0x3ac20f49b58f66)) (q (w 0xe7401983bc936f 0xb41ce83bc9373 0x26f632d841e9377 0x14e24dfc5f90501) (w 0xcc05449c187a6 0x5431340ed81da 0x21142af49c3866a 0x271e14f8896938b))))) (q (q (q (q (w 0x17524e4c3550719 0xaf44e349cb8fee 0x1f4e10b87d2939b 0x9fa4e7c4930c95) (w 0x6ce15085410366 0x524291879b12bd 0x1e6e07f83ea8543 0xf7a4e8c0ff007d)) (q (w 0xe2420e49d38142 0x275e2fe865493ab 0x234603b83d111a1 0xeea4ecc619063d) (w 0xe6c1dd49db8722 0x277e3fb85ec93bb 0x197a4f0c3ef0765 0xd5c18949e38b2a))) (q (q (w 0x5244af49e585fe 0x95408882f293cf 0x27ae247854093d3 0x14ea4f6c2551399) (w 0x5431849ef88a6 0x27ce259855c93e3 0x13ea260c4c10ab9 0x1ebc2d249f58d16)) (q (w 0x222c25c875c93ef 0x17a435d49f98ab6 0x1abc2fe83dc8bd3 0x27f61c983de93f7) (w 0x20e24ffc3070761 0x61a41cc3cb06fe 0x32500c15d04ca 0x28162148a038856)))) (q (q (q (w 0x4da503c0fb0101 0x156a504c5a30ba2 0x8fa2cbc4b90b2e 0xb6c0414a0b84c2) (w 0x27de4fb8434941b 0xa3a507c34b061d 0xb440414a1185a6 0x9843e6823f0072)) (q (w 0xa9408582f49427 0x285633186868217 0x25124ffc9ff0869 0x285e148829503e6) (w 0xa5a50cc29f0c99 0xa5250dc291038e 0x191c2f64a1d81aa 0xabc1b2801c943f))) (q (q (w 0xfbc2aa8551055a 0xacc00e4a218f7e 0xc743c54a238562 0x5c255478b8636) (w 0x15c1144a258032 0x124c1518546944f 0x3e607c81129453 0x1aba515c37d07d5)) (q (w 0xc2c3cf4a2d916a 0x196c4574a2f861a 0x3d40894a318d72 0x194a519c09d0132) (w 0x9bc29c4653840e 0x26403a8112946b 0x264c2e74075813a 0x28de16182328b9f)))))))) (q (q (q (q (q (q (q (w 0x150251cc3ef076d 0xa7c2a04a3b8b5e 0x28fe084841e947b 0x2282520c0cf1141) (w 0x32e52082f10196 0xef2521c34f114d 0x16bc2a14a4580d2 0x14fa524c299148f)) (q (w 0x27c1484a4b8922 0x29362af83df056e 0x14a2527c4c70b4d 0xc2c2c147f98ff2) (w 0x294e22b853a94a3 0xbc207ac0f5010d 0x6a414a4817902e 0x68c16a829694ab))) (q (q (w 0x29660fd82e494af 0x114252dc1a3052d 0xe4c1d34a5d82b6 0x29863fa860294bf) (w 0x8b240fc571103d 0x190c1df4a638556 0xe5c32343bf8bde 0x11bc0a84a658436)) (q (w 0x11be3fb860282a3 0x84a533c1f702c9 0x3ac2af4a6983da 0x280622b8a0081d7) (w 0x22c2535c2c70b39 0x130c2ae4a6d8fee 0x29c603f824694df 0x20a539c2a50a85)))) (q (q (q (w 0x15b42b44a7581f6 0x29e6032808c94ef 0x4d453dc1330f3d 0x51c4d4844294fb) (w 0x5ac0dc85809353 0x29ea0a1c1430f12 0x50a0b5c4370c96 0x50e53e816b1352)) (q (w 0x8a4116826b027d 0x29ee06a80bc9353 0x249a53fc4b50b55 0x93c4094a818562) (w 0x34c05d48138d86 0x2a160e682129507 0x1482543c3570681 0xc4c1db496392c6))) (q (q (w 0x2a2e02c83b29513 0x1a92546c3650625 0x35414949f593ea 0xbdc4ee4a8f81c2) (w 0x2a46102859c93bb 0x279e3a389e70e29 0x8d40a480650db1 0x91a549c9e70466)) (q (w 0x4040414a958d32 0xcd431285cc952f 0x14402c80bc8c4b 0x148c3dc879c9533) (w 0x299410c85829537 0x1c7c347870c953b 0x1e441598554953f 0x1544157881a9543))))) (q (q (q (q (w 0x17340534aa38aaa 0x3bc0f28792954b 0x27f42af89a5083a 0x182c3ee865b061a) (w 0x1a7435388c5109e 0x191a553c5210d3e 0x17342c180a7043a 0x31c0f280210b56)) (q (w 0x157c1ba80ef005e 0x8630583dd13fa 0x72077c39f1321 0xec24c8c36701c2) (w 0x1f2c2204aa9879a 0x2ab622b87e29557 0x72557c1d50039 0x89c154c2a70552))) (q (q (w 0x89c06e8aae9563 0x299c1204aaf8456 0x11f42334a678486 0x2ad6155828e9567) (w 0x2ade22c82650a6d 0x88255cc0570765 0xc0454642218b0a 0x2af633186409577)) (q (w 0xfaa55fc3010625 0x4c443a4ac18172 0x2b0e088882290eb 0x11fc3c34ac59082) (w 0x21a624488688f0f 0xe2a563c051076d 0x15c1ec49f193e2 0x2b2e02683d89593)))) (q (q (q (w 0xa52566c483086d 0x1ee421c4acf8172 0x5ec1204ad18a42 0xa64177417b848e) (w 0x13de23d84f70aae 0x247a0dcc1b905dd 0x2162569c22b0072 0x81c17a4ad588fa)) (q (w 0x2b6616187ac95af 0x2b6e16284cd0ab9 0x202641e87dd1011 0x13f256ec391109d) (w 0x2a42247c48f040a 0x3c41de4a918402 0x1542570c55f15bf 0x211c4204ae3892e))) (q (q (w 0x12cc4a788a895cb 0x5243008442929f 0x12342cd4ae78586 0x2bae12b852295d3) (w 0x10da576c125027d 0x21d6241887910ea 0x902577c2c70abd 0x6dc1044af184be)) (q (w 0x2bce1518580836f 0x10d257ac3d313dd 0x216257bc69f0cc6 0x7842214af98262) (w 0x19020f0c4cd0aba 0x46421b4afb8c8e 0x2bf622e85368233 0x8fa443c2b9110d)))))) (q (q (q (q (q (w 0x15c1164aff82aa 0x2c0e15585569603 0x194a582c127027d 0x2c1e14f8a3d08de) (w 0x15c584c2690455 0x2b4c0038a669617 0x97c1214b0d923e 0x1f542af4b0f80ee)) (q (w 0x2c4e169823e9623 0x18f22e9c1090ba5 0x1d3a2e2c08d0b8a 0x29d231ec7411346) (w 0xf45034a75807a 0x283e17c8a0e940f 0xffa4b4c2fb12d1 0x13aa1fdc3fb0032))) (q (q (w 0x721ffc4e9004e 0x93456c44e981a2 0x18ee12b863a89d7 0xef256cc1f90051) (w 0x1e2c1dd4b158f6e 0x2c660fd84ec962f 0x2c6e16c84e50ad1 0x99414b812b02c9)) (q (w 0x2c7e0ac823e963b 0x271a4dac9b5119d 0x2ea590c24d0572 0x122438d4b23807a) (w 0x2c9e00b8402964b 0xe44516ca2d0a7d 0x133a595c4891653 0x156c1ee81e506ea)))) (q (q (q (w 0x2cb63ee85fd0abe 0x2272597c4c315cd 0x2cce51e8b31908a 0x26c40ca89d30665) (w 0x1b943c485d90c42 0x46c0d8838703b6 0x10dc27d84fd0616 0x1994241886910fa)) (q (w 0x1abc2fe868b0d6a 0x1adc33c87c70f8a 0x2bcc3c4411b90da 0x176646d886c8363) (w 0x28f20abc157030d 0x63423447c5908a 0xc7424989f0908b 0x150c20e830d019e))) (q (q (w 0x229c45083bb0a7e 0x18dc32187f70cb6 0xe4436186c10d8e 0x2bce518853e9363) (w 0x1a7a03dc07b0019 0x2cc14a4b359396 0x2c8e07d8b22966f 0x23141c984b9154d)) (q (w 0x2ce60048082954f 0x274259dc07d048d 0x2a842a849d18206 0x2cf651189989543) (w 0x69a59fc3f307ea 0x15a45a0c42f03e6 0x23ca5a1c4d508f2 0x11e25a2c2b9049e))))) (q (q (q (q (w 0xfb41f54b419682 0x12e43008828968f 0x98401c865c8c03 0x167a5a4c0070f9a) (w 0x4144a64b4b953a 0x2d3601c8080929b 0x2d3e0ea81d3045d 0x93c5a8cb350a45)) (q (w 0x2d56161877296a7 0x2d5e1b28367076d 0x2d662b48ad9048d 0x102c5adc40d0051) (w 0x2d7e0e9822c96bb 0x325b0ca230aa6 0x36c1d94b638852 0xf3c1da40db80ae))) (q (q (w 0xfc41f6801c96cb 0x2da624b847896cf 0xa5414780fd14f5 0x135c26c802894f7) (w 0xab40ce828e89b3 0x2dae05e801d01fa 0x6e25b6c5f91255 0x140c58141b9837e)) (q (w 0x232c1164b6f9546 0x20dc3a548cb844e 0x2dce196859c96e3 0x2dd615782ad0039) (w 0x2dde14a80fd0179 0x1b525bcc4e70ad1 0x15425bdc6ed130a 0x89a5bec5550b62)))) (q (q (q (w 0x81c4f44b7f8272 0x2e0623e874893d3 0x163e261858f1105 0x220e2a98a810aa1) (w 0x1b6a540c85f0b62 0x93c3664b8384b2 0xab44a34b8584b2 0x2e2622e8848970f)) (q (w 0x90a5c5c3930a4d 0x14c40d4b8d82ba 0xa22a7c54f0452 0x2e3e488856909be) (w 0x69a264c4c9149d 0x262527c479025e 0x8fa1eac01307aa 0x4fa5c8c16305b2))) (q (q (w 0x247c5c9c05b002e 0x2e5e12e8b1e972b 0x6240c381cb0425 0xa7c53089c69733) (w 0x205640a89e894c3 0x24b2497c207125d 0x21141474b9b84ba 0x143c0e78210908b)) (q (w 0x4143e141cf8a2e 0x1a8437147c38702 0x2e7e0f68514973b 0x167a5d0c07d1409) (w 0xb6c538461b8c36 0x2e8e59d8a0494e3 0x9125d2c3230019 0x25125d3c2db00e6))))))) (q (q (q (q (q (q (w 0x2441d84ba9825e 0xb6c0144bab876e 0x29da5d7c2d9175b 0x171c0534bb189c2) (w 0x17a62f482809767 0x2cee01481631675 0x6a25d1c1631745 0x3fc14b894d038e)) (q (w 0x2ede2b68a80976b 0x26225dcc0d3017d 0x2844ba498984ae 0x2eee230845092eb) (w 0x8ba5b2c05716c9 0x249c5118bbd827a 0x2d9402b83b306c6 0xf3c55c4bbf879e))) (q (q (w 0x2f0e10f88b49783 0x1d120abc13902ad 0x2f1645383a50726 0x2f1e515834307d5) (w 0x2f2615884a30aa5 0x13160a384c50885 0x21a3ecc7d90885 0xa5a043c0fb007a)) (q (w 0x2cda5e5c10101f6 0x10ac22d4b378552 0x1d2c3ce8748979b 0x2f462bb8550979f) (w 0x10d25e9c00b0629 0x25fc4f44bd59062 0x1bc43ae86d91116 0x9ac113497f8eca)))) (q (q (q (w 0x1ccc5ea89f897af 0x2dfa4fcc6a30e5a 0x27e43984b7f84d6 0x102c183842f13f3) (w 0x10ac51582890aae 0x14843dc895497ab 0x1ab23dcc7770ef2 0x1d843ba8a6f1062)) (q (w 0x1ab43ba48318ed2 0xc1c21785210ed2 0x1b0c33288190aae 0x102c3dc82b70abe) (w 0xa242ab842f060e 0x14bc1134bd99456 0x116401382110a2a 0x4a41c08a2b0512))) (q (q (w 0x2f64189801b06ba 0x1c4a5eacbd50016 0x1d2a5ecc7150722 0x1daa5edc73d0722) (w 0x1a8c21a4bdd8f3a 0x2f7c5ee877097bf 0x34405d4bdd8cc6 0x9401382e297bf)) (q (w 0x2f565ea840b17c3 0x1dda5f1c2d90051 0x1f74352855f0a46 0x1dda5f2c6610f5e) (w 0x2bac37d4be79062 0x2fae5c2852297d3 0x1a8c3b5847d0ee1 0x2ec00c831297db))))) (q (q (q (q (w 0x8c0058007178e 0x15d429c4bef885e 0x2fce1e1832697e3 0x2f540828bef0051) (w 0x202e4058bea97df 0x2f9434e880712a9 0x1de24aacb8517d6 0x117a405c9551016)) (q (w 0x2f9c4058a2704d2 0xb5415b83070856 0x2f540828029059e 0x2f4c5e382890aae) (w 0x14bc34b480b97de 0x14541ae831292ab 0x2f4c5bf845c97a7 0x202c215800b12aa))) (q (q (w 0x2f1c14481ed03f6 0x2fbc5ea81050052 0x6c15a480b885e 0x1a8c2a049558032) (w 0x14845ee869e8d47 0x2f5635b8a3c97a7 0x325eec03b17bd 0x5243d14bdf8602)) (q (w 0x2f9e180831497cb 0x8a25f7c35d0719 0x2a6c38d4bf584d2 0x2fd254dc7190e3a) (w 0x2fe61898bf792aa 0x224c22483d91776 0x115c32e44498766 0x11241d988930a66)))) (q (q (q (w 0x7b428a8301001a 0x2fbc01480fd17ba 0x159c2b284071042 0x202c5e380fd0816) (w 0x14b42b9444997ce 0x1d8a5fdcbef0a2a 0x2f1a5fec76b0986 0x14542b9890b17ba)) (q (w 0x7ec0138bef0836 0x41422482e303da 0x2f741d94bef97ce 0x20945dd4bff978e) (w 0x2eee5ff83c3078a 0x15d45dd83cd1039 0xf3413285389777 0x106c5dd845b08ba))) (q (q (w 0x7dc5f780270aea 0x41417182df03f6 0x1dda224c44917ce 0x225c36f4bbb973a) (w 0x1b2440c85950a56 0x9245dd855f0d86 0x7dc20d83cf0486 0x159417182df004e)) (q (w 0x34c4f08b230a5a 0x2f1c2a8829917ba 0x41415b84490aae 0x145422d42df97ce) (w 0x2e45ef44498ae6 0xb7e16f880b178e 0xb72405c13d17ad 0x26fc34f4897804e)))))) (q (q (q (q (q (w 0x1c5445586ce937f 0x2b4c1214bbb97b2 0x1c0c4f386ec95a7 0x1c5c25c871a93cf) (w 0xa41be8ac097bf 0x7ec4ae8b4097df 0x300616f89e517ff 0x3004601c40b0051)) (q (w 0x300408282e3020a 0x11e414683ea9803 0xb7c4f287c3180b 0xaa411642df9802) (w 0x1cfc453874c9803 0x1ebc3f386a50a42 0x21a43b746698cd2 0x2ea5e9cbd30eea))) (q (q (w 0xd8c1894c079126 0x302e1b18abe9813 0x15d440e42df85be 0x72c0e6822c981b) (w 0x2e7e0fd8b9e981f 0x1d8c3ba82a10df1 0x32150c71f0e1a 0x10bc0064c11807e)) (q (w 0x40407e8c109827 0x305e12f822a982b 0x229a40ac2591029 0x19436746358c6a) (w 0x9741154c198e2a 0x37c070822c9837 0x1d041c8874e983b 0x30860828028983f)))) (q (q (q (w 0xa426c833d08f1 0x309609e81d69847 0x1dba613c2d51805 0x2f3c56e87690f3a) (w 0x1e7439d4add8cd2 0x19a63348add0e7a 0x1d9a52ac2cf14a9 0x1d7256ec75f0986)) (q (w 0x2b7656e84b90966 0x30a62a1886d1219 0xa40d5844b03f9 0x103420580bb000e) (w 0x6400d8b470a16 0x279418983150ad2 0x10346034c2b89b6 0xc4c18a8019168e))) (q (q (w 0x301e16f8c2b13ca 0x13842b4850b03f9 0x10c40978029025a 0x94415c82a08a17) (w 0x1c7c3ba86f90e1a 0x30ae1f783168543 0x1c7a616c2bd0e31 0x3d404c4c2f857a)) (q (w 0xb2a04cc09d0d02 0x1c643ae84cb0cde 0x10d40de8bfd0d5a 0x1f742af855b15a2) (w 0x1a7c34e88190cc6 0x8b207ac72f0a42 0x1c00d813f12aa 0xb2c22a80f48597))))) (q (q (q (q (w 0xd1c5a386b30076 0xc4c18a87b90032 0x3d6603830713ca 0x91a165c163048d) (w 0x5d4122466f8896 0x19bc22f825d1836 0x85c15c89be8cdf 0x1c843bb870f17d2)) (q (w 0x1c74495870a937f 0x1b0440c85f90a56 0x9244df86ab0d86 0x115444949bf8d02) (w 0xa6401d866f137e 0x155c04f86b31646 0xc4c18a83eb0032 0x30ac60382df13ca))) (q (q (w 0x3fc5ee40f581ea 0x2fa65e389e1137f 0xa2603c2c90e01 0x30c611f800d02be) (w 0x1c32619cc2d0abd 0x2fdc1ec4c358572 0x10342038bdd0766 0xc4c18a845f07d6)) (q (w 0x2fde07a842713ca 0x11e40e281c70459 0xc5c5b383af07ca 0x2fde07a8bf709aa) (w 0xfaa61bc42708bd 0x30dc07a4c39937e 0x9c1068bfa986f 0x136423c81a70766)))) (q (q (q (w 0x30e43cd86b3000e 0x6c1ab831507d6 0x3d461b83130032 0x29da5fbcc0917ee) (w 0xb0c37e4a7789aa 0x1a7c2fc827c97f7 0x1c3c29082170572 0xa0a604c7210eee)) (q (w 0xa0e15e889d132e 0x2e1408882c3102d 0x1c7436786fd0a42 0x106c1e78c090506) (w 0x293c23c8027031a 0x278414c84d90cde 0x155c04f86b3007a 0xc541f58c390f36))) (q (q (w 0xc4c00c801b06ae 0x3d45fb8c2b14ee 0x15e42b440f585be 0x2f1c4df83b28507) (w 0x3d41838bd2879f 0x8a40bf822c8cdf 0x265e09e8226902f 0x69a4aec4e512b9)) (q (w 0x1c1253bc479004e 0x1c6a5fbc7170d36 0x2fdc25c87090d36 0x3d4213845a8d37) (w 0x5f4115466f8cde 0x6c0d5826903fa 0xc4c2308bcd02b6 0x15441ec85630052))))))))) (q (q (q (q (q (q (q (q (w 0xd0c61c831513c2 0x3d416f840b080e 0x2f420bec66f1856 0x5f43378c2b01ea) (w 0x19720bec0f508b6 0x109c0be41ab84e2 0x118601c800c82fb 0x3d607a817d08b5)) (q (w 0x11820becbbb0df9 0x288c2ab4bbb885e 0x941a1833b179b 0x19bc61580f50f36) (w 0x19be10b864681eb 0x1c025e8c2170e15 0xae43844bf78572 0x10d42468a089813))) (q (q (w 0x2c40064c2b95a2 0x1c0c15c89e6986f 0x22ac36c49e78e2a 0x102c1a14c3b8e8e) (w 0x9741134c3d87d6 0x1a6e34d855a987f 0x1c5a4d6c9ad0e85 0x25cc3904c41857a)) (q (w 0x310e01e800c92e7 0x157c61684c31881 0x310615e8710985b 0x1dac37989ed0db5) (w 0x175438d49ed8e32 0x150c29f890d08fe 0x1fbe0a487ee988b 0x175259acb350a41)))) (q (q (q (w 0x9b402d4b319662 0x1972623c22d044e 0x9841158c498252 0x277e4ef85d49897) (w 0x8a2626c489160d 0xd8c4aa826b1872 0x313e4f2831308ba 0x15a4206840b0fd9)) (q (w 0xb7c07a8c4f0ade 0x31462968568989f 0x15ac3df83170aa1 0x111c628431781ea) (w 0xc541b18c390766 0xc5c62789e50626 0x1bca18bc0f505be 0x111e383875d0c9a))) (q (q (w 0x2f1c1a1802517b9 0x58c11f43439872 0x314661c83b2989f 0x224a0d3c1a708f1) (w 0x1acc20d800714ee 0xf341f5879b09e2 0x6400d836318a2 0xc5418b89e50626)) (q (w 0x9c20b44f181ea 0x9c26b81a6882f 0x1acc20d80071126 0x31441e683eb0f36) (w 0x279400c801b06c6 0xc5418b84f10626 0x10ac32e41a781ea 0x31441d68533062f))))) (q (q (q (q (w 0x2794189836308ae 0x3d607a8315034e 0x30c20d3c9a30e8d 0x135e40082610206) (w 0x1d7c39c87870eb9 0x29de161870a89e3 0x2cbc38048319062 0x30c639c86eb0e76)) (q (w 0x1ab2629c1e10b39 0x26343b546ad9112 0x1a8c37c87630ee2 0x1ebc33186b70d0e) (w 0x612444cbed086a 0x54c106828f0446 0x54e09c80290342 0x74147819d0019))) (q (q (w 0x21044ad4c558552 0x2e1434e88e70fba 0x5e4122872f17d6 0x117c14c82230892) (w 0x60c22441798e62 0x1ee434c8179044e 0x10bc20584050702 0xd7422d813902a6)) (q (w 0xd5c008845f0f36 0xecc02c805118aa 0xc1c16f8b031572 0x14400680f5062a) (w 0x280a0a9c3150766 0xc541d9815300a2 0x12bc3f5883082a7 0xf6420384490f72)))) (q (q (q (w 0x306c58482490306 0x320bcc45f0456 0x117c60981790272 0xc4c560835d1406) (w 0xc1c0a983ad13ca 0x54e07a8b03062a 0x27fc3d786b70d45 0xa3c3988bed0532)) (q (w 0x2c0c217812f0a16 0xecc028840b001a 0x2cbc38641798f36 0x1cac35686f90ec6) (w 0x1ccc097828f0532 0x116402886991002 0x27940bc842f13f2 0x2c0c55c82df0766))) (q (q (w 0x54c18380f5062a 0x135c50383ca82f3 0x320c1c4050652 0xc4c5a3818302f2) (w 0x2ae40a982df13ca 0x280c18a83b300a2 0x5e618a83b300a2 0x8ac56081290019)) (q (w 0x5e41d6853313ca 0x54e18a80f502a6 0x5e615489351801 0x54c1b183af16ce) (w 0x3d607a82df062a 0x1bca0a9c1a5052d 0x1b620c1c76715ae 0x1942e242df8222)))))) (q (q (q (q (q (w 0x112616187048653 0x1d7a26bcb550e11 0x25fa285c7390f0e 0x14ce3b2875f0892) (w 0x171644584b31005 0x1dd2351c2c30e0d 0x156a3dcc7690d5a 0x295c5f747eb95ba)) (q (w 0x23e2401c40d0172 0x15bc488483187d2 0x24d6420870691f3 0x25fe1bc83810a29) (w 0x7f23bec24f0ef9 0x222c26b49f982b2 0x156a445c55f126a 0x130c49a49ff985a))) (q (q (w 0xe042774a038ab6 0x10142048028940f 0x2cbe0b28a0a95af 0x26a25a3c3d31571) (w 0x2ec5ee8a83002e 0x3d618080f48177 0x107a5aac6a10dc1 0x1fbc37f42df85be)) (q (w 0x2f7638886e90e52 0x30b63618c138bde 0x1adc62ac53f0e61 0x17c43f74c578f5e) (w 0x1db4387872117ca 0x1c822f8c7650df6 0x1c7a62cc543053e 0x5243804c35986a)))) (q (q (q (w 0xaa46234c5b8dd6 0x317e15e897298bb 0x6a2630c5210e5d 0x318e148829503e6) (w 0x2d9a593c01b164d 0x2b241db4c659436 0x2d9c1db4ac98762 0x211e423855c98cf)) (q (w 0x31a616882cf0051 0x15723bbca770eed 0x12e4224455d95ba 0x135e2af855b09ae) (w 0x319a53bc4730529 0x1bc0064c6780b2 0x24be14f892e98d7 0x31b612b82590d95))) (q (q (w 0x21d633187f710e9 0x31be18684910869 0x29aa520ca410a85 0x7145824a6b94e6) (w 0x31c619d8368960b 0x29ca525c7f71495 0x72639c69f0fee 0x13342214c75833e)) (q (w 0x2cc63a4147828e 0x31de1548291051e 0xe2c18683510869 0x107407585a70c52) (w 0xdbc2204c79883e 0x273c3c28a2898f7 0x31f605c800c8f0b 0xe2c63fc1090841))))) (q (q (q (q (w 0xe2c20e4c818f12 0xb161628a6a9907 0xa5c20481a30051 0x32535c0b9080a) (w 0x321e2178c85885a 0x16041b7862b1901 0x29da315c99d083a 0x67c6124a778552)) (q (w 0x72612c2a7041e 0x17543884b37966e 0x32262ea87169903 0x37c60e817f0451) (w 0x1a7c3fb8c5482ff 0xa9c4cb4c8b8a42 0x309624d8c24991b 0x196c0f084cb18f1))) (q (q (w 0x1a9c33187b30fba 0x13cc34f86a50d3a 0x31e639485210e46 0x2272647c0eb083d) (w 0x324e3888c918f2a 0x3d263ccc790e5d 0x741468c6714ee 0x29de5b38c77166e)) (q (w 0xcec2178ac11909 0x31e46128b6714ee 0x1caa53bcc9308be 0x1ca43ca855b0986) (w 0x324e620855e98f3 0x1cba64ac89d0e29 0x29de3978c7914ee 0x1c0263cc00700b5)))) (q (q (q (w 0x2f1c1db4c978722 0x154440d890701a6 0x217e1f7885f15c6 0xda2483c199051d) (w 0x7cc1484c9981ea 0x29de53b87329937 0x32762aa85030aad 0x2f0e4c98bc30f41)) (q (w 0x272628a89c908f1 0x1d3a64fc8af0dc5 0x1d02650c74b0b2e 0x8a2651c73d0b2e) (w 0x2d9a06bc0d701b2 0x2cfc5504b4f969e 0x29de53b845a967f 0x11ce0598473166d))) (q (q (w 0x329647a884d0df9 0x612653c33f0019 0x5040ff86650f2e 0x1fac2c785c50d86) (w 0x67c5674ca988fa 0x22464488a6e9957 0xd6c537cc39076d 0x15441558a2306ca)) (q (w 0x13f2656c3ef0aaa 0x1a2c25e844303ba 0x12c00641dd8f66 0x32c6038800c995f) (w 0x2d72659c2d71805 0x100c19d84790346 0x3840bf440389aa 0x3204398417f8806))))))) (q (q (q (q (q (q (w 0x1a7c3fb817f0807 0x5fe53b845f0a42 0x5fc65ac56d167d 0x14242b4417f94ee) (w 0x7419d8c71180a 0x117a65bc0f509aa 0x5fc53b8cb7184a 0x6945f78ca69973)) (q (w 0x2cdc52b82d7180a 0x6400b80b318ee 0x5fc53b84d51972 0xa642a18730834b) (w 0x1034014819b03ae 0x117c205813d041e 0x32d4290869f0fee 0x14245a1419b94ee))) (q (q (w 0x66c00e833b18e2 0x6940bf80f514ee 0x1d3c2ea871482ff 0x66c4d187228337) (w 0x3401f840700ba 0x10bc006804f186e 0x1a7c34e87f7107a 0x6940bf842d0a42)) (q (w 0x32ca0bfca77196a 0x100c0598c7714ae 0x1a7c3fb84991292 0x29dc65a817f0a42) (w 0x6960288c8482ff 0x4f40ebc42f045a 0x71c1f28478966f 0x2b220e3c4d5166e)))) (q (q (q (w 0x740e38b37880e 0xfb465b8a6e838f 0x29dc0e3801b0676 0x5c63341c781ea) (w 0x3d422f81c714df 0x2aec53741c782fe 0x5fc0e38a6f9292 0x83c1c6851482ff)) (q (w 0x100a0e3c7a507e6 0x2d0e34f820f8fee 0x301653b856d0a42 0x1a7c61bc7f71851) (w 0x319e398817f0a42 0x138463bc2d90ad1 0x32ce5e487a4994f 0x71e3d284a3038d))) (q (q (w 0x32cc44a85b11939 0x16c653b8c0518ce 0x1cac44ac86d0e61 0x3016290869f0fee) (w 0x319e53b856d02fe 0x2e3a632c3e718c9 0x71c5b74b8f85a6 0x102c20687ed112a)) (q (w 0x117c34f87f70b62 0x29dc63385210e56 0x21b43a7417f82fe 0x16c618d8b4a838f) (w 0x2b223f6c4af1181 0x1cba281c50301ea 0x1fbc385417f82fe 0x29de2708568912b))))) (q (q (q (q (w 0x7cc5b483e515c5 0x321c632880295c7 0x1d82401cb5d05aa 0x19bc3844895912a) (w 0xa7c5924b4b97b6 0x26a592c53f0a86 0x5ea04dc0f70202 0x2d120bdc02900e6)) (q (w 0xc6c3db4b45842e 0x7ec5d64b6f863a 0x319e0bf845a975b 0x8b2471c8e30885) (w 0x8c2764c9d83aa 0x24342234cb3804a 0x243609e8c3e888f 0x177265ac7a50a9a))) (q (q (w 0xbbc17881db01ce 0x744069801c83b7 0x225e01288968bbb 0x1d2a65bc2e10aad) (w 0x1b6a65cc7470962 0x267c3a64cbb8222 0x28f415c85e8933f 0x1bfa2f4c217053e)) (q (w 0x32fe3888cbd842e 0x330660986b51851 0x130c3a14cc38e62 0x130c3994cc58e76) (w 0x301c3894cc78e56 0x33260048080980f 0x1182665c1311599 0x10bc6258a67085a)))) (q (q (q (w 0xf4c04c4ccd84c2 0x1fba04cc05704da 0x165c3964ccf8bd6 0x334e020822a99a3) (w 0x18dc40788a10262 0x335659286b50cca 0x28f435a8cbd0b59 0x1d2c416873c99af)) (q (w 0x1bac258892e99b3 0x32e44974cdb8e76 0x336c66a86ed0e92 0x89c020829919b2) (w 0x2ca266ac2610456 0x24bc3754cdb997a 0x22a433588c099bb 0x337e230865c8cd7))) (q (q (w 0x32606c3cd1819 0x12c43b64ce180a2 0xd9c2564ce395ba 0x2db604f8b6c99cb) (w 0x2df2470c8e119b9 0x33762b88bc90f4a 0x11f44548a15086d 0x11f44a74a158eda)) (q (w 0x1cec4d18748929f 0x33a623e88a899cf 0x268a638cc711799 0x110c39286ff16de) (w 0x190c45d87230882 0x1c4425c88f50d86 0x1b0c44548f58e66 0x1f45334b6f9826)))))) (q (q (q (q (q (w 0x288c0e985529827 0x2c32675c3f30f4a 0x1ec41144ced84c2 0x9bc29d47b18a36) (w 0x16a678c3d119df 0x1772679c03b01a2 0x33cc114822b12aa 0x85c50f87ee8bbb)) (q (w 0x1aec2ca8b2099eb 0x333e66789e899ef 0x21fe10b824d10fd 0x1d0a67cc2610a6d) (w 0x9b429d4ca39946 0x17ae2f5887e99f7 0x1cd438086d3138e 0x2fdc38086d3049a))) (q (q (w 0x33f615c86cc938f 0x33fe07180f70229 0x2732440c39d1101 0x2a24e6c5d508de) (w 0xdec1c640a98b8e 0x206c2a981cd0a32 0xdee1f983f50f4a 0x10c261dcc3b0e09)) (q (w 0x2d2c3604d01860a 0x210e13688429a07 0x1e22682c14f0885 0x52c2214d078976) (w 0x42458b414b897a 0x1e240a587a0962f 0x2642684c5810b36 0xbfc54341d583aa)))) (q (q (q (w 0x26461bf8bf285ff 0x317a543c3ef0761 0x4146134bf384e6 0x317e21e8ce2984f) (w 0x5e21a1c3af0685 0x6c5b041798036 0x2d860118bb4875f 0x20fa5dacbe9150d)) (q (w 0x2dac060483f863a 0x222e2ac888a8183 0xec2239c4730039 0x146c12d43cf879e) (w 0x2dae2798c5e84b7 0x2d825dfc269177d 0xb645d14b61820a 0x2ed61f78bb497d3))) (q (q (w 0x302609c0071825 0x2e5c0bd40c1800e 0x861c9802082f7 0x24161cd831b1209) (w 0x14e262fcb310ea1 0x1cea671c26507ae 0x19343744d0b8962 0x15bc53b4d0d8dfe)) (q (w 0x1b8c455870e94ef 0x145c1b085109a1f 0x344644e873286c3 0x3442689c4890ee5) (w 0x34561c886470d82 0xcca571cae31761 0x3332559cab310fa 0x336c3924bb1972e))))) (q (q (q (q (w 0x7b40f989c908f6 0x330426a856905ba 0x29da660c56f0e62 0x33040148cdb85b2) (w 0x15bc206840b1236 0x2cc43874cc199ba 0x1cc462f8d15042e 0xef410786409a2b)) (q (w 0x200402e8c5f0722 0x30bc588863c98bf 0x200402e8c5f0ef2 0x337420b89231a2a) (w 0x28c42ea463d9982 0x286650c86ec9623 0x32f445a86af0805 0x1e2a62fc7250722))) (q (q (w 0x16cc0244cbd947e 0x107c3d081111983 0x87c10e8d15933a 0x196c45388a113ba) (w 0x1ae431b86430b5a 0x345e1c885d50d6a 0x1fdc32388b10f61 0x4c466a47b18fca)) (q (w 0x19945d88489101e 0x66c16c86b5172e 0x317c68b80290e96 0x22c631e840b081a) (w 0x1ecc3d18ccd0ed5 0x50402e83bd0c8a 0xb645cb8a0b1002 0x1d3c01487710722)))) (q (q (q (w 0x102c31e8c5f1162 0x1edc3d14645881a 0xc74320866d1346 0x85c4da8647120a) (w 0xe4439686ff0e56 0x5ea458c725167e 0x15ac67c8ce317c6 0x1554449891c82f7)) (q (w 0x2e245868ceb1896 0x22c40bd8b3f04c2 0x102c20686450ad6 0x340c26b417b8c7a) (w 0x18f40bd88f50ee6 0x32bc32e44d78e46 0x18060a086008c8b 0xef432186c31a21))) (q (q (w 0x248c400805d0722 0x1802458c17b082e 0x1d443a58a0b057a 0x105c49184d71162) (w 0x1c44391863d02f6 0x1e94481417b8e52 0x2aca26bc56d1792 0x1ebc33c81dd1366)) (q (w 0x1cba300c47d0962 0x15244ae417b82f6 0x59a31ec3e50f4a 0x22c60c5818703d6) (w 0x28da47ac21712d9 0x2c5c20f49038496 0x90458e8246923b 0x2dd440d855292bb)))))))) (q (q (q (q (q (q (q (w 0x15c455183f307ea 0x321c05c8a5692db 0x28de2058b5b1367 0x22aa559c20109f9) (w 0x228258bc3910c86 0x28fc37280470652 0x43420f43298222 0x2c7647c8b5c821b)) (q (w 0xbd627e88f705e9 0x1de247bc31b0881 0xdec551484d909a 0x2f8e50d81a886f7) (w 0x318a62fc7b10d81 0x321e154801d0166 0x1c3266ac82d0ec5 0x1274239482d905a))) (q (q (w 0xfa239c7a51606 0x1f02671c04b0126 0x1ce2256c4ad19ca 0x32ac00647c19946) (w 0x1ca2239c2ab08e6 0x328e398873319a2 0x2c1409f81d1159d 0x10bc2398ca283a3)) (q (w 0x28dc28f817b085a 0x1c32655c51f02f6 0xfa426c543109a 0x2132036c04b00da) (w 0x18cc31b87dd0d6a 0x237c420484d9142 0x33463a187010e82 0x1de437c8ae70e19)))) (q (q (q (w 0xe443d34ce58ec6 0xb4403c88008f4f 0xa1c0b88a0a80f3 0x11640ea8c230a26) (w 0xa41bc8bef09b2 0x5c43e64c2380f2 0x8a423884610a26 0x9ac2168c23159e)) (q (w 0xa41bc84d908b2 0xa1c400417180f2 0x8ac0ea846108f2 0x2fbc19e817117ae) (w 0x1364135842d0052 0xb3c5d8407980f2 0x147c0bd800d00f2 0x18a46414079885a))) (q (q (w 0x343c61d84cd0b4e 0x18cc3f2883d0cae 0x21343d388a106ee 0x1b41eb41718722) (w 0x2e413584590a76 0x147c0bd8cab190a 0x19043d8873088c3 0xfc02e83911346)) (q (w 0x338c00844cd844a 0xa6466884cd1162 0x14ec23082e50522 0x321405c826b08b2) (w 0x5ec6558cdd00f2 0x334203cc4170a3e 0xaa4020834702e2 0x1b44a689d10532))))) (q (q (q (q (w 0x2282036c0b901ca 0x1cc432e80410b26 0x14542898cd10a5e 0xde40ea82110532) (w 0xa45f78a1b0522 0x1b426c80b905ca 0x1e46668c8509e6 0x32ac28f817b19ba)) (q (w 0x32ac2178b1d082e 0x3172036c51f02f6 0xa5400d8017160a 0x201c446407998c6) (w 0x254c3998ab5056e 0x1e94581847b082e 0xaac5eb8131027a 0x5c6036851f02f6))) (q (q (w 0x1d0c39d894f0dd5 0x1043d444618e7a 0x299c625805d099b 0x2ad415b846104c2) (w 0x1e40598c47160a 0x147c0bd88930556 0x1ba22c9c06d02e2 0x1ccc56e87a795ce)) (q (w 0x14ce13685330dfe 0x1db43878be50df5 0x1f2c2ae87650ee6 0x10445086330fba) (w 0x11842c985330cba 0x311c5828ab5056e 0x224c0b880790166 0x1b428f817b0556)))) (q (q (q (w 0x5c6112829480f3 0x1a5a03cc0791945 0x147c0bd82ab04c2 0x223c2ae453380f2) (w 0x4c40938ab5056e 0x2c0c23d82e1188e 0x5ec155806d000e 0x311a2c9c0790a3e)) (q (w 0x1c1fa87a50276 0x1bec5b5866a8277 0x11ec3b287730e1e 0x14cc09d8b030b26) (w 0x147c0bd82ab16fe 0x22a203cc07900da 0x328a09dc86d094e 0x2b3c623407980f2))) (q (q (w 0xb843d28ceb0392 0xaac2b585530aaa 0x164e10d85828a67 0x1ea61458d0107d5) (w 0x12c432b8a3f0235 0x46e398872b10ea 0x81432c83290849 0x44417a8b170402)) (q (w 0x80638686e1049a 0x1cb4394826b0235 0x5ec03680790a66 0x203c398411b8a3e) (w 0x1041d386390f5e 0xb4c57f43298452 0x46e08d8722884b 0x1972426ccd90ee1)))))) (q (q (q (q (q (w 0x174130811b099a 0x5ec03c82d31002 0x984589812d0a3e 0x133628f817b00f2) (w 0x2236258866b0df1 0x151c3b58be50df1 0x18cc31b87cb0d6a 0x33541c8882d074e)) (q (w 0x89c09883288f97 0x197402087cb0532 0x5ec03c853317da 0xe4408d806d0a3e) (w 0x12c41004329899a 0x32ec0c142018ed6 0x60c51f86008307 0x190c32d85950f9e))) (q (q (w 0x1ad435b86b90d76 0xc2c1c882010a8e 0x19420c1cbed1112 0x1b64475820708de) (w 0x60c3ae86f10ec6 0x1dac446870c8307 0x1b6c31f87068403 0x196c51f446f8722)) (q (w 0x1ae418583870c02 0x23ac3c388fd0d6e 0x8041c8846f0962 0x86c10c87a088df) (w 0xc34185859b1652 0x1d8c27882a3054a 0x9b40c1846f0e0a 0x2fb41ed83290492)))) (q (q (q (w 0x147c0bd80790a66 0x13341c8811b00da 0x131465e84448307 0x22ec32d821b0432) (w 0x52435a86b91652 0x1d9c38486f510da 0xca65f6875f0ee2 0x131611586650f2d)) (q (w 0x1f2c2a380410d6a 0x199c1d344f18402 0x8a40988041101e 0xe442788299044e) (w 0x9b423742018402 0x8061948bed0402 0x22a451f84b714fd 0x86c345865b0b06))) (q (q (w 0xc2c59486b70d72 0x1bc43b1850b10da 0x45c100875d0e0a 0xe4426683290306) (w 0x1e42998bed07b6 0x46c036851f02f6 0x1bac258813a8307 0x1ce439e873b0e82)) (q (w 0x14cc5f6811b0306 0x1b428f817b00f2 0x187c091834c80f3 0xc6c2cf859b0b42) (w 0x268c1dd899d006a 0x1b1c32186750cb6 0x121c24286c30d82 0x2ff441f855b059a))))) (q (q (q (q (w 0x46e1c887790ed6 0x195c56d862b0775 0x124c3d889b10c82 0xe4408d89510922) (w 0xc6c09182208237 0x268c1dd8469006a 0x1b0c36086430cea 0x1dac5fe82cd1266)) (q (w 0x8aa09dc3910ef2 0x18dc45080410f2e 0x60e29f86b50cca 0x2adc2b7811b0276) (w 0x13cc66e826b0462 0x5ec139806d00f2 0x157a100c3db0a3e 0x1b044d1832991ae))) (q (q (w 0x1d943b187b10c82 0x2adc2b78201069b 0xe4403c826b19ba 0xeec4ce85b08403) (w 0x1b0436386430cb6 0xb3424384850d86 0xe443bc876b1082 0x120c62f893488df)) (q (w 0xe4408d846f12a2 0xccc54e862288df 0x259c1dd84670636 0x1b0431b86430cea) (w 0x2ff441f82cd0d86 0x1de43b5870d1082 0x60e23781830722 0x147c0bd827307b6)))) (q (q (q (w 0x1b4100826b09e6 0x2b92166c07919ba 0x1c143b183338906 0x1b416687650eba) (w 0x806100807919ba 0x1d02166c56f1235 0x1d0c662873b0bb2 0x1b416682010e72)) (q (w 0x882100c07919ba 0x104018865d022e 0x18dc45388a10616 0x4ec594853f0d6a) (w 0x98411883db0236 0x5ec1398261069a 0xe4410084f30a3e 0x46e03c8cdd00da))) (q (q (w 0x4ee3bc8bfd19c9 0x120c4a889b11269 0x1b8c023816a869b 0xc2c0188a030df6) (w 0x1f7445389671142 0x1ad435786650c6e 0x9b41a68b290a7e 0x60e09d83910306)) (q (w 0x1d943ae83330e09 0xf6c08d813b0306 0x1b428f817b04e6 0x80403c8cdd09e6) (w 0x1e428f817b163a 0x98443a86c08237 0x2c743a18c311266 0x46c39c873b0e82))))))) (q (q (q (q (q (q (w 0x1b403c8cdd0402 0x2942036c51f02f6 0x1e61d2821b0432 0x2c12036c06d0e49) (w 0x245c1e5411b92a6 0x4ee1e88077080a 0x31a20c1c8210485 0x99c4c38201880a)) (q (w 0x11be0f78188869b 0xa9c19d84ad08f1 0x29640d18acf0552 0x10142048c690052) (w 0x11cc0068a6b0172 0x12b6036842f085a 0x11242ae89330d45 0x66414a44cd8aba))) (q (q (w 0x1e941f3854d09e3 0x11ec44784cc8a17 0x4c409e87a51606 0x4ec39982ab17ae) (w 0x33ea09dc4ad00da 0x33a4378451f88ba 0x4ec28f45338ebe 0x147e1678b1e8277)) (q (w 0x151e036826515ae 0x16c623d854b1089 0x8540fe812f0f51 0x19d42d88557055a) (w 0x8f4395855b0d82 0x14d429d83cb0a16 0xb3c202845d122e 0x85656e806d15ae)))) (q (q (q (w 0x2dac50a813119d9 0x8543b287730df6 0x4ec25683ff0a8e 0x22ec2208728842b) (w 0x1ccc56e84cd0d86 0x102404083cb0632 0x12b4036813b042a 0x1cb41358ca88277)) (q (w 0x1ba210ac0110e56 0x804123423d9152 0xf14395858f0282 0x224c09d87330e52) (w 0x852100c4ad00da 0x1e9c036872907a2 0x2b7439482010dfe 0x12b4449813b0e66))) (q (q (w 0x1f4006413b9946 0x10bc3f4842d0403 0x33340368ad702b2 0xffe18283ea842b) (w 0x2b4c09c84310176 0xf2c03e8077196a 0x1b0c45d84410632 0x1ccc56e87290fd6)) (q (w 0x102456b853902b2 0x99409d821500da 0x12b64108800842b 0x854285c3c50fd2) (w 0x8560368409080a 0x163e130845d0a75 0x12b43e64215842a 0x101410a83c5095b))))) (q (q (q (q (w 0x2e4a10ac06d0812 0x2c346098c4b0252 0x85465145b184c2 0xf2c0388c84842b) (w 0x1c4415e88bd0632 0x10bc39987290e5a 0x63c2e7864680e3 0x19d423e87c7086e)) (q (w 0x1b0438882170e56 0x1b0c45d88b70cca 0x1c8c3968add099a 0x1c439986ff0e52) (w 0x5a410a806d07a2 0x208c44e40718276 0x133636881110e22 0x1cca2eccac31139))) (q (q (w 0x1c609d8071099a 0x1806369824d0e01 0x10e423d830718e1 0x83c360462b886e) (w 0x1b422e8842841f 0x30b434d466780e2 0x1a6e03882150276 0x1c3c37d8ccf0dc5)) (q (w 0x1c844b987650ee6 0x85403886670d36 0x11242af40718276 0xe2a10aca030277) (w 0x15c41bd46678c62 0x1a6e161889086f7 0x2084014820d0311 0x3453584050812)))) (q (q (q (w 0x1e1e008842f085a 0x1dac088824d0d35 0x1a6e3b186e10e1a 0x1abc3d3c7dd0429) (w 0x8a414c869b0a86 0x4e4643801900b6 0x1e1c449891f027a 0x1b42a3826b19e2)) (q (w 0x1ccc038845906f6 0x2c14679817086f7 0xd341308b0d1896 0x10bc216864482e3) (w 0x1ba457386fe869b 0x151e3998729198e 0xdec0b8826d069a 0x2b14368434d80da))) (q (q (w 0x5c4322c7330dfe 0x5c61a6806d06f6 0x146428781ef0421 0xdee64d8294869b) (w 0x1f8a28cc45919e1 0x102466684590a16 0x142e0368071080a 0x83c34dc9ff0e65)) (q (w 0x1c466e81710a16 0x1ccc10786aa8a17 0x142c0388cdd02e2 0x5c6644876280e3) (w 0x261a107c8bf0d55 0x60e03b82670306 0x1b6036840700e1 0x1c636c85970db9)))))) (q (q (q (q (q (w 0x1c0a285cca10e8d 0x7341474787992e 0x157a0e6c2110386 0x253c3b547a9926e) (w 0x1dae3bc87710df2 0x147a3e5c0710dc1 0x203e014851f84ca 0x1b2416c2651259)) (q (w 0x21043804845940a 0x13be0fd84ee9113 0x89a446c19d0529 0x2d22447c4510472) (w 0x22c622b88918896 0x1caa3b5c2c30ed5 0x1c32259c72d0966 0x1cca3b5c7790ed6))) (q (q (w 0x22f635787dd1116 0x150246bcbe3052d 0xeea3b5c76b117a 0xeea45ec74b17b6) (w 0xa5247ec7030f0e 0x237c2ad4917960a 0x247e01188d691bf 0x7d449bc8330019)) (q (w 0x7c4419494d940e 0xa4228800d12a7 0x13bc228494d929a 0x223a277c94d1042) (w 0x74429b85750a9a 0x235c172815d0472 0x3422880b917de 0x10a427780270702)))) (q (q (q (w 0x13be03684270856 0x223e01f82230a75 0x2e41e483c306f6 0xdfc00680290836) (w 0x1b4215842909de 0x1dae5f6876a89df 0x1daa4a6c2e511ad 0x1b422b84270556)) (q (w 0x10ac4a6837b0532 0x13bc50280b9084e 0x22c4502476b80da 0x13be277876b00da) (w 0x1dae1e483c3111d 0x1dac228882112a5 0x9c26e841706f6 0x10ac50280b9129a))) (q (q (w 0x13bc0368453084e 0x1dae0ea851289bb 0x2c9c0ae821114aa 0x2e45f7845111ae) (w 0x341bf83790702 0x2cea447c41b082e 0x10145028029059e 0x109c2158429111e)) (q (w 0x13bc4b6806d08a6 0x41448f44dd89ba 0x10ac21384dd016e 0x35c08944dd80da) (w 0x13be5b1806c81af 0x18dc2ca88a116f5 0x21e643c86b50d76 0x20cc0f8832708a1))))) (q (q (q (q (w 0x2401484e705aa 0x101c036842b09de 0x1caa419c4dd0816 0x2134391873110f2) (w 0x2fb411580410096 0x2de414c856b0a5e 0x7441bd82d51366 0x10ac27780b90052)) (q (w 0x101c205883308ae 0x300a0e8c4dd00da 0x74626e81d111f2 0x742277c2d7123d) (w 0x1c220e8c4dd081a 0x1972419c71b12be 0x129407a484d972a 0x81c08882f490f3))) (q (q (w 0x343436c86f105eb 0xa7c34a844708fe 0x223e38887310e5a 0x1caa458cc3d076d) (w 0xfa41b483070d5a 0xa5c25282990552 0x223c3988c65051e 0x2d9c1ff494d871e)) (q (w 0x4a409e800d0176 0x44011826b030a 0x228c64c82a88177 0x3194147829707d2) (w 0x2a544a6838f0176 0x224c65684a5080e 0x7ec56c81ef03ea 0x212a0f7c023095e)))) (q (q (q (w 0x7be0f781fb87a6 0x1cb422384b10e51 0x1cc438880bb111e 0xb640f688930f7e) (w 0x15a441081fb05aa 0x3d205dc02303de 0x116466141ef9576 0x29dc0f6836110be)) (q (w 0x2ec4888cdb09c2 0x15a420682dc8177 0x2ee05d8b5a83f7 0x1cb437f866b0dd1) (w 0x111e1358c8c87ff 0x2ea425c3d31469 0x29bc4e440bb8816 0x102c0fd81f303da))) (q (q (w 0x333405d84d50ad2 0x7ee1668b1d0176 0xeac23c81d31939 0x32447cb6707ca) (w 0x11e24a6c42d158e 0x25344a9c9e51576 0x159c16e81f3111e 0x14d4447c42f081a)) (q (w 0x7ee0fd80bb08ba 0x10344a6c4e50051 0x2ec0fd85690816 0x2ec66680bb146e) (w 0x223c4a6856883f7 0x9ac29c840b081a 0x2ea0fdc1fb0176 0x2c6c5ae488f946e)))))))))) (q (q (q (q (q (w 0x2ee05d888f03f6 0x2c820fdccf71479 0x1d2c38d85eb8bd6 0x1bfa447c6dd0e12) (w 0x7ee38886d103f6 0x7ee0fd8489111d 0x44443f89bd0be5 0x1c7c38686e10e9e)) (q (w 0x101c2b7856b03f6 0x3d429d41fb8176 0x2d3c1e9826d0efe 0xf4c55c805704da) (w 0x11ba0fdc1fb0be7 0xffa237c02915b2 0x2fb4396872b0962 0x2ec2b7856b0e52))) (q (q (w 0x6221ffc1fb146e 0x5040ff83b30a5a 0x2343d184fd0082 0x21d42e0866d0d0e) (w 0x44412680650962 0x4436887250e56 0x9ac2b5856f17da 0x7ec396844716ce)) (q (w 0x2ec2b786ff07fe 0x7bc1d8408d8e52 0x9ac5b38b990a5a 0x26cc2178167088e) (w 0x15bc00883ff011a 0x101c2f981fb0176 0x23605d856b0e62 0x9843e68a0d047d)))) (q (q (q (w 0x7ee34c8a6682cf 0x4b40fd815916b9 0x234130889302ce 0x159458f802882cf) (w 0x59a0fdc40b081a 0x7ec66641678be6 0x9840b3808d0176 0x235a046c407011a)) (q (w 0x10ac1208b9114ea 0x112c12140bb85a6 0x1a6425641678072 0xed40b3840b081a) (w 0x2de20b3c08d0a76 0x102c296802905b2 0x313c01441fb881a 0x10340fd85370aca))) (q (q (w 0x2342f981670816 0x14ec4f0887882cf 0x159412041ff93de 0x2f1c53a81fb0a6e) (w 0x59c1a181ff0752 0x2ee04685f30176 0x2ea0b3c2d90595 0x2ee046842704c2)) (q (w 0x26420fdc6811409 0x56c0ffc4510852 0x294c29b85630052 0x102c20681fb08ae) (w 0x223c3b843a9811a 0x80e2b7820287ff 0x12b62288429064d 0x1bfc3688b210e21))))) (q (q (q (w 0x1cc461486bb0b2a 0x1a065608b628b83 0x300415381c50529 0x1dfe48780288d33) (w 0x21e63bf84e716b9 0x1034205808d0a62 0xa9c1bd8b5c911f 0xec4487c3e716ce)) (q (w 0x2812447c3a9111e 0xed4046896d80a2 0xb740fb81fe937b 0x17020ffc569081a) (w 0x2ec1e985310f7e 0x17064de888f0752 0x114c26d81ff1241 0xfb455f488f8ade))) (q (q (w 0x3d451084a4937b 0x26f434049d18a5e 0x234340c42b13ca 0x139c0ff4a038b82) (w 0x26f462885310052 0x2ec046840b081a 0x17044e88a0313ca 0x234501888f0752)) (q (w 0x101c04684270176 0x2ee67e86ce811b 0x102c206857910f1 0x7fc1f78ac883ff) (w 0x1ff811a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(10,224855228514332),(16,1032557449865753290666402136085),(54,136904634491092),(56,8855473066866287550488),(58,65289927187889774153334920),(60,14648246065133437509683),(61,968380583385489559),(67,117659959255191),(69,193515724398613),(70,140204444442837),(76,75263528436841001277137032),(77,7969853728537095381128),(84,14351972229807048187922),(93,837769596450103320),(96,9335034398176925941915),(101,102770500975310554949681181),(102,23622819869),(107,12349350046),(109,972894628306198681),(117,210015244001311),(118,1270064574820999191),(119,218259165700130),(122,129758010237125),(124,1319068),(133,11806479187917081387033),(134,23622557721),(140,195720317820963),(141,128654538793125),(157,1720501513707577446),(161,3992318001811002084079546990054010034137038866),(163,1612358492499599401),(165,1612350795918204963),(168,188183208167241234436258545692),(169,1058450378587398298),(171,8560329682881567023240),(179,1148544910854840470),(181,107598382784731776127565842),(182,10920981429183024775176),(184,1711506412302450790),(188,104466155413652),(189,8486488679886760657016),(190,103371053738379729924456506),(191,1117025214377279707),(193,9187446935889221238937),(202,1342104578082299938),(205,1711506411228708950),(210,129206911778965),(211,12618608891986218491926),(213,9150404808061968646292),(216,37781809897339770271678492),(217,114859537981652103437107245),(218,1441185969377484837),(219,11216124833512066236456),(220,1441211808303480877),(224,1914088669464338473),(227,1711506411228061782),(230,855786745417285800),(231,77380144857964063808143528),(232,136903896236219),(234,15906611389),(235,129206911991972),(237,3568263526443546791099684667418792828747341842),(238,1914091971288031279),(240,1720571878760570927),(243,128452426897000134244384806),(247,15638159557),(253,127007888703656),(255,631421964108102985983282675899),(256,968380584794800279),(257,1148554810352263352),(263,170986541858943),(266,1720503715952509055),(272,2435231456198285082642),(286,1657417029433278572),(297,819747501359702073),(301,11584929110047978872858),(321,9408974521053518610622),(336,76171477256712379035877500),(340,13691756731),(354,114852638899377333298782252),(357,1040435979809579158),(358,140204444623017),(367,193529482772582),(368,131957302050973),(378,34156213174231239150084121),(383,119860593516741),(388,6896229738623997239905925789351954),(395,127005942415508),(404,1720511959135150103),(409,69827377848375),(417,8634062631925674623125),(422,77380144848956864553386152),(432,9445818464106941366448),(440,210015244394575),(445,103366643802266),(471,140754468315284),(479,8539483772722273414750446920589334),(487,8634067138825112166586),(490,614082944839146240964344070292),(509,138553297944788),(511,76171182036749605644992624),(513,25503432890),(521,17047437526),(523,17047404719),(530,9408681751889541669027),(547,136901748433065),(548,1035927978377003071),(560,76775645036643205490835518),(567,72241877939066984071413896),(569,9335110967619009077410),(583,1657393389933281325),(594,138554573168874),(595,3121521),(598,8781695141207252517030),(601,131957099847791),(608,1720444884227702831),(610,231459546890348),(612,1751970081485447198),(613,210015244574799),(614,12483494015),(615,33854018603831621241389086),(619,140204713058523),(620,132507192090782),(622,1144051209248342203),(628,112161730027669),(629,11437553330685045260313),(631,9408893422719886155930),(632,846779546028318874),(635,792358097817810361451045961784),(636,106397278551262326436593696),(639,1657386792527724585),(641,636376142485881671509140488405),(642,1148557009912471767),(645,9298240003518382465110),(652,1121528812796190873),(654,28991701042),(655,1121499123834806441),(659,544982289659396116),(660,25233924151),(665,111230030877621545312542822),(675,1144042963649085608),(679,9335137999114189865113),(686,14094393464882962882622),(701,2435168398105980977170),(702,1441182670775517215),(703,216058464321554),(704,216059135492124),(705,218257487577106),(706,220456510832658),(707,222655534088210),(708,220457182003228),(709,224855362748446),(710,27985420396),(711,9187559539076259831976),(712,3481897),(713,1787965339641208866),(714,3547457),(715,69827377897575),(717,213310356422684),(718,2878034374362090684444),(719,217708402933788),(720,14646976032994008252434),(721,222656205258780),(722,28454830130),(723,213860246470686),(724,1139541013624758459),(725,217708537167902),(726,28253503538),(727,3121273),(728,75264118741675052918702232),(730,3252501),(732,3350805),(735,3350807),(737,3449113),(738,572019282331656240),(739,3186971),(740,3219739),(743,3136320315491635994658),(745,351322555464122401),(746,25502392379),(747,3186987),(748,8523309081),(750,9298113878537547243672),(751,28723265586),(752,3514711),(755,3514715),(756,563009331009085466),(757,562997786136993817),(759,3449143),(760,628944270603760678959393521777),(761,136903896244377),(762,3547447),(763,3383611),(764,3416379),(766,3383643),(767,16107577515),(768,954863186761908281),(772,2629664),(773,3416411),(775,3219781),(776,3252549),(777,3318085),(779,3187015),(781,179775251775516),(783,3187019),(784,3219787),(786,10441334570166161858626),(789,107603733056670166991634468),(791,3285329),(794,544983389372448824),(795,3449173),(797,8120508441),(798,77682892889257429520048303),(799,47834259185689),(801,3449175),(802,17047142552),(803,27985068082),(805,195720317870121),(806,4169428064409286533161),(808,1441184869328953369),(809,11806425146921314607145),(813,3514721),(814,101166345371796),(817,3416421),(818,3449189),(819,1837530226054774860),(820,9150666053127730004036),(821,4169459615997909983273),(823,229253677801527),(824,495452589698728006),(825,3383659),(826,3416427),(828,3481963),(830,37480832969676653955743772),(832,1040451924741628091),(837,3481969),(838,968378385838825619),(839,11437247068867953836070),(840,118761551593629),(841,9298140916629932441796),(842,100066833662009),(843,12617973923),(844,918837139931873428),(845,1720514711337615546),(848,991257),(849,1053942376886517823),(853,210019204644991),(854,68726657941564),(856,15905824889),(857,102265051635858),(862,3137905),(863,13355951675504417628234),(882,4169328977519896150044),(923,981901272838471763),(949,72846562326917117067632816),(955,1144050657008746559),(957,12617809977),(958,100066833408057),(959,9445881514499979567262),(960,972895730301067417),(961,66525956866098),(962,8388976681),(963,963886880704323638),(964,215509513912350),(965,31133049908326391303356434),(966,31132717844420014532444178),(967,1720444884026351671),(968,139104127639708),(969,4132435506966810705950),(970,3137657),(971,23892107372),(972,3383607),(973,120960977551519),(974,195720653922372),(975,2804202360970796040210),(976,213859441066002),(977,1612350796187099174),(978,139103053766828),(979,1860115304400994431),(980,572025879401054268),(981,93695551328666912121307177),(982,93694961032856553415655449),(983,3481957),(984,1878102208072556626),(985,3481959),(986,33249260347935453385998374),(987,31133049939862585220587543),(988,9298276034508115968060),(989,23892369444),(990,140201558532283),(991,1153060607526346938),(992,9372081028507381694548),(993,1958079),(994,210564866211899),(995,1630365194897940522),(996,1396148323836420134),(997,9298240003514221715480),(998,136901479940246),(999,1540287703248683087),(1000,1540287703517159503),(1001,11437553315291949621270),(1002,3137879),(1003,544992184458739750),(1004,544996034964029478),(1005,3088743),(1006,3383679),(1007,572023677089415223),(1008,1135037413058101404),(1009,136904768684201),(1010,3416405),(1011,3514709),(1012,100616656699542),(1013,1720507014756221055),(1014,1612420065150820393),(1015,1396172513293557801),(1016,1153058408234655928),(1017,1121523864994226360),(1018,27985420348),(1019,3416445),(1020,25569468471),(1021,68727597400120),(1022,1153061708514517182),(1023,990910679573176515),(1024,136901949841558),(1025,1148547112294326459),(1026,139100973129882),(1027,27717001278),(1028,1860056470931521615),(1029,136901815541929),(1030,69827109044280),(1031,9187406393047214530718),(1032,139650796011694),(1033,25703686199),(1034,544997681479884825),(1035,128105722486932),(1036,3449209),(1037,139104396091548),(1038,140754200232119),(1039,1139547611097522392),(1040,113262516822174),(1041,3137568),(1042,127005875314838),(1043,1148521271623344282),(1044,1612358493171146790),(1045,1612358493171146822),(1046,1121523313560445097),(1047,139650796044455),(1048,1058466322579964091),(1049,767595366769121160316886384678),(1050,136904768684215),(1051,25502392433),(1052,1035946675981033622),(1053,190221619224602),(1054,3383639),(1055,572013783364026447),(1056,25636626487),(1057,136904768675993),(1058,136903896236178),(1059,572025879535648830),(1060,140754200363161),(1061,1153058408100077721),(1062,7822248241954135670930),(1063,66526158405700),(1064,3448953),(1065,8523817022),(1066,3407993),(1067,8389599340),(1068,8121057316),(1069,9372067505057135509588),(1070,70126220762173494508462216),(1071,1153060609002791125),(1072,824250551969702036),(1073,32342123319906909152313362),(1074,12765628834200420835371),(1075,8389533732),(1076,8389533764),(1077,207263646760980),(1078,25502392427),(1079,27985420395),(1080,8121057348),(1081,1603418369159520364),(1082,229260523446379),(1083,140202162634926),(1085,1139547611097522360),(1086,195720251088973),(1087,1396163717200535577),(1088,213860850753570),(1089,140754468831445),(1090,136901815623844),(1091,1396148323836420118),(1092,1720491618102927444),(1093,1720507014755827839),(1094,846779545894019226),(1096,9187528014426409336979),(1097,15705358483),(1098,93700901641122298884218921),(1099,113812272791734),(1100,11806488197316097802265),(1101,1148557009375559868),(1102,25636626491),(1103,544983389372350514),(1104,186922815889428),(1105,140754200363177),(1106,1121496923871953046),(1107,186922815889476),(1108,1657386792662171689),(1109,1540278906819895321),(1110,12348530709),(1111,2883609),(1112,77077655067571434797875348),(1113,391858251517845529),(1114,27716632626),(1115,1612349146650828835),(1116,8523817015),(1117,3449191),(1118,12618653927989874393158),(1119,3137847),(1120,1612349146650828841),(1121,23690469431),(1122,8523817070),(1123,140754200223897),(1124,1076489516310028442),(1125,9150544430646875717796),(1126,193521630699629),(1127,1612350796187099206),(1128,9187446923243293974664),(1129,27985420401),(1130,8389099552),(1131,8633932013241286017178),(1132,68727597793336),(1133,25569517678),(1134,69827377873004),(1135,69827377872956),(1136,579420017652666564848669851707),(1137,209464347910182),(1138,8389599345),(1139,563016481123041336),(1140,23892369516),(1141,208915598811243),(1142,69827109412967),(1143,206716306710561),(1144,23622975513),(1145,6287802019077125185725624383627314),(1146,69824491774007),(1147,1612349146651091011),(1148,1148554810351902895),(1149,23019380846),(1150,12618536833298037522486),(1151,195720653414436),(1152,23576045938027306682605586),(1153,11437553313092523597862),(1154,56630687850546),(1155,855787295844196525),(1156,15705137349),(1157,1121517267924459668),(1158,103366375350441),(1159,1148539415712932027),(1160,1153061708514156719),(1161,589329584920751820728394309790),(1162,1148554810352263383),(1163,846779545558491290),(1164,17114521774),(1165,140754200436905),(1166,871613154614905901758233722898),(1167,8633932013240480686234),(1168,1148554810352271576),(1169,139650796044462),(1170,12988048106798344429600),(1171,139103053717676),(1172,1040435979809480854),(1173,11585127268431583174682),(1174,1040435979876753577),(1175,4612194985665668538409),(1176,1058450378654703779),(1177,210015244607591),(1178,1720503712730833002),(1179,8080547707078648873122),(1180,855787295844130979),(1181,1053958868621434964),(1182,1540278905007923225),(1183,1058450378654703791),(1184,3121495),(1185,188022595969094),(1186,1067481766225600674),(1187,1058450378654703789),(1188,132507057873052),(1189,963886874597425235),(1190,1148549312391266462),(1191,572019282264178729),(1192,1144042956669296749),(1193,130857655902378),(1194,138552223965370),(1195,1966289),(1196,117659959230615),(1197,1053942376752324662),(1198,616563659809352239834249511062),(1199,11437260581316170539046),(1200,188022595969046),(1201,8120844338),(1202,181973603860498),(1203,186922681647181),(1204,459408398442840082),(1205,25703366706),(1206,15503892629),(1207,1153058409375260825),(1208,124825649645354268125446203),(1209,1144016572148334655),(1210,27505866598602031528951835),(1211,104465954168855),(1212,1153058408234410137),(1213,1153058408100192409),(1214,2318613),(1215,1153054011597381808),(1216,995415378645057725),(1217,3514448),(1218,1441214007192395801),(1219,968378385838825625),(1220,11806461204855593074729),(1221,229254281846834),(1222,13577312604388932247593),(1223,1153058409375523029),(1224,14564253890),(1225,213860716535842),(1226,12175328514744127152194),(1227,103366442459305),(1228,1153060608599883932),(1229,202317723713613),(1230,2883613),(1231,15533275520426828275762),(1232,6198790603742216781847),(1233,188022327517206),(1234,210030344265807),(1235,11585406543835483824178),(1236,1121499672852316308),(1237,120410953072798),(1238,1144031967324389459),(1239,27918327870),(1240,14130768971994501931093),(1241,1148547112294113455),(1242,4169446102448839639090),(1243,23622836255),(1244,188022327042067),(1245,188022326992915),(1247,12483518613),(1248,1153058408100200601),(1249,32039412254177979615510556),(1250,25569517630),(1251,64685353588608617151103035),(1252,633898146676459639960375787690),(1253,27985420347),(1254,572025876112670745),(1255,195721458720809),(1257,1558295504352665629),(1258,23623245901),(1259,2892123),(1260,1765458338164301890),(1261,188022327517254),(1262,188022327386179),(1263,20871880763),(1264,1139531116745236628),(1265,2892097),(1266,1663173),(1267,767592345487607844760214749240),(1268,1441214007326613529),(1269,1711436585461317677),(1270,792357796103193085969385381994),(1271,1121528813870317752),(1272,4132435506966810689564),(1273,1720444884228071486),(1274,1697919189308506192),(1275,59379131383858),(1276,71938096854073946102120617),(1277,209463072669770),(1278,190221619208218),(1279,1720503715952541823),(1280,9187518980837935972488),(1282,1892498),(1284,2804103279580172009500),(1285,136901949841574),(1287,178126521458757),(1288,1148521271623344298),(1289,75263528319747960587092117),(1291,8744810636617775857818),(1292,529889116310761553898064273463),(1293,104466155413658),(1294,995398884292640925),(1295,20871528498),(1297,16980213949),(1298,138554371817629),(1299,117110606332057),(1300,25502392365),(1301,120960977592474),(1302,68726725165106),(1303,3136257265096450080786),(1304,3121177),(1305,7969822187946138304648),(1307,140203504918715),(1308,1139531116543770772),(1309,68727597793340),(1310,208915598770235),(1311,2883615),(1312,14021056788617881100317),(1313,1531271707766693965),(1314,1540278906819895327),(1315,8389599292),(1316,12684599417),(1317,27985420365),(1318,115465181766875636000579666),(1319,71939794188730202393526444),(1321,1121523315305283753),(1323,1148547110146531482),(1324,1144045709810909342),(1325,1058450378587496602),(1326,8781695141206178521257),(1327,186923084324884),(1328,562984042241654809),(1329,139100771614868),(1330,229253879095315),(1331,8486331036854419472534),(1332,131954214576300),(1334,27985944701),(1336,1148536114761744543),(1337,25502392349),(1338,117658147291287),(1339,1148554810351927471),(1340,84628017358724685541613588),(1341,8154442768665032343698),(1342,2804202359321729925138),(1344,140754468872405),(1345,851282594758877330),(1346,131954080358574),(1347,1139531116745236676),(1348,990909029701664916),(1349,120960776315037),(1350,15906414786),(1351,995399983804268701),(1352,4169315483214023999516),(1353,51512250320768887432064321741725777961),(1355,963875333819523218),(1356,981901827359596693),(1357,74962256307206961366515768),(1358,15386372533259505950771),(1359,767598993546580010801077567526),(1360,140754468823260),(1361,1153060609002799291),(1362,14757656484240582467602),(1363,572023680042491989),(1364,1121517267924459716),(1365,227056533954630),(1366,136904701575337),(1367,130305819607204),(1368,112162736898212),(1369,1657386792662171695),(1370,139100973129898),(1372,120960776315033),(1373,1941701),(1374,2924887),(1375,1671365),(1376,990912328102273171),(1379,120960574849171),(1380,1117013668229980356),(1381,9150562459341116579987),(1382,195721459228708),(1384,8120729636),(1386,66528037658660),(1389,210015244574767),(1390,1080992568865448047),(1391,1540278906819960863),(1392,14094852773211485650975),(1393,633902378470253133023124611247),(1394,69827377856567),(1396,1747458785142210588),(1397,25233924137),(1398,94569275646117),(1399,25636626463),(1400,104465886814358),(1401,8389492761),(1402,9187564043225441697945),(1403,25300926532),(1404,11073953900),(1405,23019012146),(1406,9445854494003337560232),(1407,855785096552456355),(1408,117110606168217),(1409,139104060407995),(1410,11476992165),(1411,4612194984562868543529),(1412,92919739654292),(1413,117109331099801),(1415,118209782268057),(1416,8389091353),(1417,1148520721666203814),(1418,846782119921157991612539133991),(1420,8855513644349823500479),(1421,1153061708111470767),(1424,1441220604195168281),(1425,102265051635863),(1426,208923316928637),(1428,563009332888379442),(1429,563012081667448882),(1430,1022576859977044981695614959646),(1431,75264118629069118711857314),(1432,8523849787),(1433,69827377856571),(1434,8389599291),(1435,9408956491260436848836),(1436,963877533245440151),(1438,1153060608600015004),(1439,140754468823259),(1440,71939794188730202729169068),(1441,25302106298),(1442,767559398163400248207123898423),(1443,136903963353241),(1444,1121496923804844179),(1445,126039372095867352752455739),(1446,819742003801809045),(1448,68727597391928),(1449,68727597391927),(1450,138548666663033),(1451,130306423758996),(1452,77380661222659848177696918),(1454,17114554542),(1455,130304745775252),(1456,128655411134623),(1458,118211795779737),(1459,121510733455532),(1460,9335137999664885350570),(1462,15385282685239023853623),(1463,628946084140262214076399419519),(1464,1711499814158442582),(1465,264946674347497482404600463388),(1466,139101912670395),(1467,65893504672012992762839186),(1468,1153061707843092655),(1470,140754468872412),(1471,136901815509155),(1472,1053959968133062742),(1473,1053925883809447993),(1474,100065759666233),(1475,1139539911093215405),(1476,9445854494003337429145),(1477,544985588395606036),(1478,1040432681274646678),(1479,9445881516147971907742),(1480,1148544910922014895),(1483,104465886994601),(1485,127006345191593),(1486,139648178307193),(1487,9445818463005819003055),(1488,127008022913175),(1489,1040449724174753967),(1490,1040449724778561682),(1491,9408668240539762811033),(1492,130307832791211),(1493,990909029164458135),(1494,1148549310444986551),(1495,140201558532279),(1497,14351828114618972332050),(1498,9335106464020858314938),(1499,140204713058517),(1500,981888635099136155),(1501,129205636620437),(1502,846777896626626708),(1503,1139528917520294041),(1504,120960709206169),(1505,15238762551872810606626),(1506,1531343734435389508),(1507,1053963273782206618),(1508,140754468872365),(1509,102815747006615),(1510,139104060408012),(1511,13135162773048992120900),(1512,1116992771199557683),(1513,1135043461647253572),(1514,233104854581307),(1515,136901815509156),(1516,963886880972759098),(1517,1080981572541087827),(1518,1396242340805787816),(1519,8855473085557985108026),(1520,139651869827258),(1523,1736901),(1524,1148544913002389679),(1525,206720401080441),(1526,138554573144173),(1528,9372081033455855141048),(1529,139650191056955),(1530,103365435662484),(1531,954863182198333499),(1532,76169595526687273203736724),(1533,837769594772381754),(1535,8707921659766834151599),(1536,112162736734356),(1538,16913350777),(1539,7822257256847622438975),(1540,1080963973643755579),(1541,1810629),(1542,76776087826070365248594103),(1543,11879686292),(1544,873787398487720084),(1546,873803341943267476),(1547,100616321048724),(1548,7896044216645155479575),(1549,100616656683156),(1550,14832402589),(1551,1135024768069632083),(1552,13825990830),(1554,1085496715363328169),(1555,140202430947515),(1556,208922914275453),(1557,881449882146540569876830109724),(1558,1725005113603834024),(1559,1135009369202589759),(1561,1720503712999268458),(1562,1135009372893577279),(1563,229263879389309),(1564,990912328102264981),(1565,103371644043195086847918162),(1567,103366375317668),(1568,12483289151),(1569,106663500800151),(1570,1711499815501119613),(1571,9187433415193459392658),(1572,101166345396372),(1573,136901479956628),(1574,563012079788154921),(1575,1040435979876753583),(1576,8117553799512148492474),(1577,7748766872050261587590893558546460),(1578,25503432812),(1579,23959928940),(1580,1711507508860797053),(1581,7822239234750920949799),(1584,3080440),(1585,8633923006041897058458),(1586,995415928467865787),(1587,136355080093915),(1588,113262516986039),(1589,873798943896707223),(1590,92369178271801),(1591,195721459048525),(1592,76473266012294959618195652),(1593,25301065757),(1594,1058458075168858268),(1595,1153061708312797359),(1596,954852741670437013),(1597,1612349146651041871),(1598,986394983572717723),(1599,23622975519),(1600,25502892157),(1601,1585451794304712780),(1604,1711494314721255526),(1605,16912425068),(1606,102816686645417),(1607,210030344265759),(1608,8523817019),(1609,25637109887),(1610,1720492717882990678),(1615,193531093385342),(1617,139654890127590),(1618,1720477324451766382),(1619,1153061708514123951),(1623,106663500783765),(1624,968380583385440407),(1625,1080995317913796767),(1627,9335133493865227976861),(1628,8855473100950074122326),(1629,128653061865505),(1631,12483739699),(1632,1747412050193326098),(1636,878301993499820183),(1637,195724143730795),(1638,1121525515268055208),(1641,12349374485),(1643,819723858906595387),(1645,1148554810351870127),(1646,139104932995291),(1647,873799494055248023),(1648,117111008805013),(1651,12618626906392110120982),(1655,1121523865060974745),(1656,1121523864993865881),(1657,116558635663509),(1658,463915845555773481),(1660,140754200363191),(1663,66497967581803813602001044),(1666,1612349146650828847),(1667,14462756321575989264414),(1668,59485244978699422901676454855594704914),(1669,8634031051746929598548),(1673,1144046255204180077),(1674,1585303355000004626),(1675,68725315903547)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2440986,get4 s2440986 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2440986 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82c1c6876b0525 0x2d9c1f683e70332 0x1da424187748333 0x15940cc8ac88417) (w 0x7fc26d877f0052 0x1a04046840b081a 0x6640f781fe8333 0x234281891083ff)) (q (w 0x102c0cc81ff0052 0xeda0ccc90f081a 0x7bc1e7800d1596 0x10ac0cc808d0852) (w 0x11f44fa852083ff 0x2fb4645872e8527 0x2340ff83a987de 0x1bfc32986e883ff))) (q (q (w 0xf3c6048832879f 0x1a7435487990b2a 0x9243978a9b0a56 0x155c07c8299012e) (w 0x21c1838a8d0162 0x58c51c88b10026 0x1144026814102b6 0x7fc21584e7001a)) (q (w 0xf642058429064e 0x21e0468199176a 0x21c22888210505 0x10a41938b5d09ce) (w 0x7fc046840b081a 0x139c0ad84ac810f 0x2341d4808681f3 0x7fe2b6885e810f)))) (q (q (q (w 0x2340cc8b4318c1 0x101c213808703fe 0x6660468b36810f 0xc0421881a11569) (w 0x21c6138b5d0332 0x2fb443887b8864f 0x6841478299064e 0x66418383010862)) (q (w 0x2340438c2716ba 0x1aca0d0c08d0752 0xc9e4498a83196e 0x6641838bc717a6) (w 0x6842068087011a 0x1d8a0ccc08d0752 0x21bc39541a196a6 0x6640ff8c048753))) (q (q (w 0x1caa0ccc08d0e5e 0xb043c643cf90da 0x305c5848bdc87cf 0x198c3cc862b0262) (w 0xf64290869f0d3a 0x2b244f28c3918a2 0x101c0438199146e 0x12b61f78957011a)) (q (w 0xa40d08b1b0e09 0x2c6c37f45038e2e 0x1cc4388802916a6 0x6644d980288b83) (w 0x2fe2315c40d0816 0x18ac2e0465380ae 0x102c0cc84ad0af2 0x234397808d081a))))) (q (q (q (q (w 0x17060f48512895b 0xe3423c81c30a25 0x2d9c1f683e51292 0x5fc59b83e587e2) (w 0x12b426a8087011a 0x662315c1990816 0x1bc5784681885a 0xf643298bdd05b2)) (q (w 0x10bc00680510766 0x13540bf83e5146e 0x12b40ff862b0d02 0x101c205808d010e) (w 0xa434e87990332 0x18ae205840d0a42 0x11ec5ea87af0869 0x11e41ae85c08ca7))) (q (q (w 0x194c21689e50626 0xf942038ac9060e 0x200c38e81ff0eea 0x21c0bf862b16ba) (w 0x66420584ad09aa 0x6843824087811a 0x2394396408d8e2e 0x66646086f482ff)) (q (w 0x29e20d0c34f0839 0x241a0ffc111049a 0x7545af435d85aa 0x12b657b8bea87cb) (w 0x91a106c20d13f1 0x28420afc2d902be 0x2e450245c18352 0xb542b48579100a)))) (q (q (q (w 0x46400240b989ce 0x85c15c80670466 0xb2c380462b849e 0x11aa165c05d0c56) (w 0xc840c984b506e6 0x19d41de83c11102 0x185c34e883d0d3e 0xb2c16c87008783)) (q (w 0x183430a83c10c56 0x1e740d089dd061e 0x1a7c331843d08fa 0x196c34e883d0f32) (w 0x1cd438985210d4e 0x1fa2165c087080e 0x29f437f86e902c6 0x191c185802b042e))) (q (q (w 0x2b543ce887d140a 0x1c44290869f0cc6 0xe44353865b133a 0x1a7441e89a300ba) (w 0xf0605c82cb0a42 0x6d453e81190b9d 0xae453286470466 0x11ae331824f042e)) (q (w 0x1bb4502802b14f9 0x11ac38182d91736 0x11f456a887d0616 0x1e6434f8663179e) (w 0x148435485950d3a 0xb2c1e08715133a 0x101c29086a70cb6 0x59c5a542cb8172)))))) (q (q (q (q (q (w 0x1d2c38d89a300ba 0x20f434f82cb0e7a 0x101c05c85210d3a 0x2e6397872b010e) (w 0x4643db820502a1 0x12c43d188a909fa 0x1f3c396831b08fa 0x276c4d1899d10fa)) (q (w 0x1ca439587230722 0x1ecc345869f0cc6 0x196c34e883d0d4a 0x2e40ec85210d4e) (w 0x81430d4151810e 0xc2c1c384fd063e 0x233c149899b08fa 0x1d2c65c8bcf133a))) (q (q (w 0x5443a387350e92 0x198c34587b30cb6 0x148434f86a50d4e 0x2e620380b9010e) (w 0x146c12783e711e5 0x2e43974151873a 0x3e622b80f88173 0x1c8a0b3c2611721)) (q (w 0x1b9427f42cb810e 0x81c125857d133a 0x165432c86890382 0x14742d685a50dd2) (w 0x1bfc23e8391042e 0x76407c87110e4a 0x102c0e882cb02ce 0x2e4043806d080e)))) (q (q (q (w 0x66a05cc72d0e56 0x1a743fb883d13b6 0x271c3a040f98d3e 0x135c602439d8e26) (w 0x66a1e0c72f0172 0x28fc0d843e78b5e 0x7b41b041b1933a 0x29dc2b7845308d7)) (q (w 0x2e427083c100da 0x2b3205cc40b010e 0xc3a1e0c30b14fa 0x18f459f44d78c2a) (w 0x13942b68ae289c3 0x186e07c85208afb 0x2d12315c4270171 0x2aac1dd84bb0736))) (q (q (w 0x53403380690f16 0x1e6441e895f046a 0x93c10b852b0d3a 0x227a1cdc70117ee) (w 0x19c034878b0432 0x1bf41dd83bd049e 0x1a65ec87170e2a 0x10d40da81a11411)) (q (w 0x26ec4804653886e 0x194c27084f68d03 0x1a3c220899d029a 0x93c15c82170fde) (w 0x22f44ed88fd0e8e 0x1a943d9869f0cc6 0x1a435485950f32 0x1a7441e86a70cb6))))) (q (q (q (q (w 0x2e44d9817b0a42 0x1386043840703b2 0x11e414c818d04f9 0xfa405887910aae) (w 0x85c025803f013e 0xfe3828c3b0572 0xc7418d8b450dfd 0x17459f863d007e)) (q (w 0x1a427283911346 0x76405c89b302f6 0x1e7a01fc087080e 0x30ac32982f7091a) (w 0x1a3c0a6843f1336 0x93c15c82170fde 0x1d1c3a58703133a 0x198c01584e1007e))) (q (q (w 0x1a94345869f0bf2 0x1a435485950f32 0x1a7441e86a70cb6 0x2e44d9817b0a42) (w 0xfe043840703b2 0x152c058804f01c5 0x255c5f38c710f22 0x174120825f022a)) (q (w 0x2c6c31e840d1346 0x1a7441e803f05b2 0x344d9817b0a42 0x18ac165842f085a) (w 0x1c9405c8087080e 0xfe05c857d080e 0x1cd439e839b0e25 0x1b940d889ea80d3)))) (q (q (q (w 0x229c51f841d0342 0x2c638d871f133a 0x6c65a285d50e19 0x66c18e831b0162) (w 0x1f943fb87990cb6 0x1a7c34e86a701f2 0x2c6c28180690a42 0x76a034c1d90af2)) (q (w 0xa044af811f1372 0x20f42ca81b304fe 0x1aa43fb85f90f32 0x85c639869f0d3a) (w 0xa7c5fb824f0a52 0x1cd43a087130e02 0x162c0d086668163 0xc744538a3f083a))) (q (q (w 0x1a9c07c87e50cb6 0x1c5c37e85290d3e 0x1fdc3cc81b0823f 0xc6c290869f0d3a) (w 0x47c046861b063a 0x1c0a046c4f303b2 0x2c4046819b0ff2 0x2cd43a0408d88c6)) (q (w 0x21c05c89b30e26 0x101c05c89b302f6 0x1741ea40b1810e 0x268c12f8b970082) (w 0x18dc32186d91142 0x47e0b886b50d42 0x22844d18a3f0d01 0x1f9441e865b063a))))))) (q (q (q (q (q (q (w 0x1a7c34e86a701f2 0xb6408f85210d42 0xf6c04682310162 0xfc205840d00d2) (w 0x2e44d9862b02f6 0xf9c043840703b2 0xfc05c89b302f6 0xfe04384070c56)) (q (w 0x21c01f862b00d9 0x6bc13e403f96ba 0x2c52034c29b05de 0x21e18d831d02a2) (w 0xa4a046c1110da1 0x93c37f40b1896a 0x1ce0398af08173 0x8a407cc04b1409))) (q (q (w 0x13ec5218a90823f 0x120427e415189fa 0xc744ed417b840a 0x1cec43687408337) (w 0x1eb403380488363 0x167c2db8a9d046a 0x259c514830b0b12 0x32c3fb87e50722)) (q (w 0x6ce10b89628197 0x1cc20edc4bd1a09 0x239439e420591d6 0xa4e4be804884fb) (w 0x26a2165c3910e49 0x3074623439b81be 0xf9e470874087ab 0x228a1f4c1611415)))) (q (q (q (w 0x2c1c375440788ae 0x1d0438987010e7a 0x10360c9827e8817 0x10fe22087db0a51) (w 0x11fc43e83c10869 0x120612686de8783 0x1ba21f3c3e70e79 0xe6445544b5925e)) (q (w 0x1640e9801c89c3 0x1d6a27bc2291562 0x7b414745038726 0x2720f4c21103d2) (w 0x16413683d301b6 0x15f6098843881b7 0x1d1230dc50b0ea1 0xe9c315c3930722))) (q (q (w 0x194e1b383fc8c7b 0x105620a803f0835 0xeec48080010641 0x162c30e83911346) (w 0x106e08184148003 0x11863a18c0708c1 0x197204dc09b01ad 0x2460488a0b10c2)) (q (w 0x60411f809b0139 0xf4c585853b02ea 0x14da04dc26700ae 0x754441409d88ae) (w 0x199e459870e83ab 0xc4a340c48b15d1 0x2041d9800907ee 0x2061e68103169a))))) (q (q (q (q (w 0x1a261e6826b0a71 0x2bfa347c3cd1071 0x2c0c006841917c2 0x3d61b2831101ea) (w 0x288c359c9970039 0x1fc485805901ea 0x14bc22b868f00fa 0x265a03ec6890ad6)) (q (w 0x1f403fc9270a9a 0x1a24297868f0102 0x1fc554407d88ae 0x2efc344852f00fa) (w 0x44a03ec3cd0fc6 0x8a203fc0d901e6 0x9ac5bf808199c2 0x3ce22c87e281b3))) (q (q (w 0x1b5207acbf312bd 0x18ac39b4113915e 0x1d6424187548a5f 0x1cde4a887788d13) (w 0x8de4af8c19046d 0x1d164b98bf317f5 0x50422884af1949 0x16b42fa86c3046e)) (q (w 0x8de3a282170a3a 0x1476297862b0e69 0xa5414780fd14b1 0x26b401f851c8a5f) (w 0x157c3ea89da8c57 0xe743a287330eb3 0x190c11b817c873b 0x1bfc399855f0d86)))) (q (q (q (w 0x5f63a2839d0632 0x1b543a889cd0e29 0x27bc124817d0e9e 0x5f622983d7103e) (w 0x1bfc61488f50e3d 0x157c36087f7084e 0x9b443d87330e8a 0x2cc4315417d82fa)) (q (w 0x147466e8c1f17b2 0x35448b417d82fa 0xaac2a9881b183a 0x157a11bc5711546) (w 0x20244b38a29058a 0x18fc380870f0e1a 0x195c3fb86590c6e 0x44420f86550fba))) (q (q (w 0x1d6e4208702873b 0x19543ee839d0ea2 0x8dc28e8111083e 0x1cea1cec17d03a2) (w 0x297c0d8476b90da 0x109c04b80410e4e 0xef420f805d020e 0x18dc28e826d0026)) (q (w 0x1b043fb86c30c86 0xe9a0d8c6c70cb6 0x1b8434a88a70196 0x17bc2ca81b10da6) (w 0x1b0c36086c90c6e 0x1bfc28e88410586 0x74411b839d0e66 0x2102065c72502fa)))))) (q (q (q (q (q (w 0x109c36d417d9046 0xe7642086fe8363 0x32c22988430c89 0x13ae49e84ea8197) (w 0x1b0c2f786430da2 0x190c27546459082 0x1052275c6c30bde 0x1dfe0e782d706f2)) (q (w 0x1e3642088bf10fd 0x1de4275c4eb1081 0xf141be841a8f5b 0x21323d7cb8d07d6) (w 0x1c3201cc65d0072 0x44436647ad8f5a 0x236046841e8f73 0x624280899108a1))) (q (q (w 0x114c29b815d0852 0x7ec57a801113de 0x1c0c46181128a03 0x10b406c47d58ea2) (w 0x21b42a186a30532 0x19543fb87dd0abe 0x21043dc40d98cae 0x8a40d28cba8f73)) (q (w 0x1fdc2a1829910da 0x36420f87b90d82 0x140400881fb02ae 0x1b8206cc45315ea) (w 0x22b42a147ad8f5a 0x170c3fb81ff0f73 0x44420f86590cae 0x1eb406c870f0dc6)))) (q (q (q (w 0x2bd443d82030faa 0x36628089ef079a 0x27bc06c83b907ad 0x150c14c811f03ff) (w 0x26dc16180008a03 0x200449680908003 0x79415b80011112 0x196c4d2855b0abe)) (q (w 0x1abc35c86430fba 0x22421e85010d6a 0x1ccc4f780d903fe 0x643d87310406) (w 0x2463688a310805 0x10432b8a6d0451 0x1c9c0888a5f083e 0x210c04881d10da2))) (q (q (w 0x114c43d80d90e62 0x44a048c0010e4a 0x3e63f2865701f2 0x210c213886d1975) (w 0x150c14c822901f2 0x439886370d6a 0x195c20f845310f6 0x1daa048c0910fca)) (q (w 0x107c32b87f7084e 0x1cd442186d30222 0x114c00080910e82 0x107a000c87b01b2) (w 0x196c43680919976 0x210436086c70fee 0x3644ad8af281b3 0x1b3419986da81b3))))) (q (q (q (q (w 0x984136842701b2 0x5c20040d98002 0x1cdc01f868881f3 0x14f4270853f084e) (w 0x195c3fb86590c86 0x23e43bf856883ff 0x1c3c37e856f09b6 0x195c3fb85d503fe)) (q (w 0x9842298111083e 0xee406c800104d6 0x9b443681b083ff 0x7ac28b41b18002) (w 0xc641c18451039e 0x190c32d83bb083a 0xe640d886b50d72 0xfc2b784db0dae))) (q (q (w 0x9ac22981ff0dc6 0x6c606c800104da 0x7ae000826d0da1 0x30a414a81c303d1) (w 0xa641ef809f084e 0x71c3a441e98a86 0x109c29e876b131e 0x195c30581e90726)) (q (w 0x14442878383083a 0x15bc135853f08f6 0x6c40f58a3109b6 0x1d520d8c4530002) (w 0x28c40d8842710da 0x1db20d8c1eb007e 0x195c3fb886d084e 0x7ac0d88111083e)))) (q (q (q (w 0x6c10840d981b2 0xd8c20041b1871a 0x17cc5b28ab9038f 0x263a0f4c3d301b6) (w 0x260c36341eb88ba 0xc6601789fc83ff 0x16dc02480310c8d 0x6fc06783530b12)) (q (w 0xe4c2a1853f074a 0x2ea2067c7f70fca 0x13a414a837b08e2 0x2092199c2a91802) (w 0x3dc06b43839742 0x35e13688d1130e 0x9b406d805700e9 0x9840654075879a))) (q (q (w 0x842ad40cb8002 0x1f741d283a70616 0x196432b86550c6e 0x1b4439988af0726) (w 0x6c40e74021918e 0x85c38641b186c2 0x242a1c6ca9f0e3e 0x2fc2201c3b506c6)) (q (w 0x9ac000450181e6 0x170e00d834c8a23 0x2582344c6c31081 0x6841d246cd91f6) (w 0x1cde23e872a8daf 0x1bfa3b5c2b10aa5 0x1c4439286d11166 0x1f742fe8a4c8eff)))))))) (q (q (q (q (q (q (q (w 0x1f565bb8ab48f5b 0x2ad414a82d10179 0x10b40d447db8556 0x34582851f0fd3) (w 0x12c3ed81c5024e 0x14c1138a2703a2 0x1f6e155826d0452 0xa423eac2ab0fa9)) (q (w 0x1fe605e837b05ca 0x1f6c3fc80230fd1 0x49c00681c50ad6 0x289c0e880530faa) (w 0x9b4114804b044e 0xd9c2aa47db8556 0x71400e87db0aa6 0x744029804b0faa))) (q (q (w 0x9b451382270452 0x49c4d4404b8556 0x249c00e83d501be 0x15541b38a7b0392) (w 0xe6a3edc2ab0aa6 0xec1d7439b802e 0xe6c4cc801d142e 0x154c2aa8367000e)) (q (w 0xfbc26e47e98556 0x1fa43ed803f0ff3 0x26a23edc2ab0aaa 0x49c0e2839b00b6) (w 0x10a42a3439b87aa 0x674113800d04c2 0x249c223819f038a 0xaac3fc8a7b0736)))) (q (q (q (w 0x6763ed856b0096 0x1f542988abf150d 0x6c00b81c909ee 0x67458187db0556) (w 0xecc1b284e88393 0xe6e14a85310762 0x1b0c45d84430e51 0x5043998add0aba)) (q (w 0x1a5c0068a130852 0xd94554841705ca 0xe6c11484f7093a 0x2ad414a82b701fa) (w 0x15c42b5804b0556 0x1f6c0e4819d1606 0x6a40f881888737 0x440938b05093a))) (q (q (w 0x14c4296822709ee 0x15c42ff804b0556 0x2a2c3c841278fb6 0x12a41b283b08313) (w 0x1f6c58185710312 0x674581839b024e 0x4a409f41278392 0x5c199412983a6)) (q (w 0x9ac0948c470032 0x49c0ce8b030556 0xb8423882948253 0x4a4114805b19e6) (w 0xaac0ce8b03024e 0x16e3ed85710096 0x1c1c093c3990c7d 0x26a2094c6db0eaa))))) (q (q (q (q (w 0xaac402803b02f2 0x24220c4c05b000e 0x1fe45608ac708e6 0x1c3ed856b09ba) (w 0x8a202dc05b0012 0x196c046419d84c2 0x157c199c6c70393 0x15ac0c482b70e66)) (q (w 0xb92025c04b0fb6 0xc4c1da4189804e 0xe6e2f8877286cb 0x15a21d8c11501c5) (w 0x1cf21eac8970702 0x7942af44179a16 0x17f435741e58ab6 0x32344938b0288e7))) (q (q (w 0xcc41ee44e984ba 0x151e12f898689ef 0x1de2056c0ad07d5 0x74c09f455d8a7e) (w 0x17fe4fd853e8be3 0x299c0118101165d 0x18f4391469784c2 0x2de443b463d8c6e)) (q (w 0x1d5620787bd081e 0x29c312c36d0c49 0x156a3b9ca3f083a 0x3f417247bd8972) (w 0x1ca23edc295051e 0x1fa639687310b2e 0x18dc3fb87b914bd 0x1c9a3dcc6590cae)))) (q (q (q (w 0x21940ca47f98726 0xcd423e85c50f8e 0xdcc2c185db0c46 0x19d44fe83dd006e) (w 0x156c09086c10c16 0x20a425c882b0b5a 0xc2c18688bb0726 0x11bc52e80288b8b)) (q (w 0xf0e20284090786 0x15602a80e10765 0xed2237c2cf14b5 0x5040b647c786c6) (w 0x15a44888c2082db 0x85c50f895e9007 0x6260128188903f 0x12ee25d8c7b09f5))) (q (q (w 0x240a27dc45719e1 0x1bae375870118b6 0x32cc410c3810829 0x32411c56b0ad2) (w 0x97c114404f809e 0x1a22029c0531053 0x26042a946898bde 0x2c6c43b482b8aa2)) (q (w 0x7fc44e4833881e 0x1554329855283ff 0x1cac62089f28ca7 0x2a5c3e648398e5a) (w 0x25dc4b0485f9416 0xd7c48d834c90c3 0x154c51185710036 0x8a21a6c5710aa2)))))) (q (q (q (q (q (w 0x140c3a1486584d6 0x19843cc8bdc8a07 0x32c60e8131086e 0x21bc28283d690df) (w 0x984025891b1092 0x128c493881b08f6 0x15c429a8537069a 0x128e0828568869b)) (q (w 0xd362b8834d16f9 0x199e39086670dc5 0x2a02437c3990e4d 0xe4c39148718ae2) (w 0xe4c39c48778e4e 0x25e42d848798ea6 0x21c422c851d0ae2 0x16c61a6845319ba))) (q (q (w 0x146c38086890dd5 0x147428284590a06 0x114c66e887110f2 0x1c9a281c5b1069a) (w 0x140e281839319ba 0x51c10f821d1239 0x190c45d85ad0cb6 0x231c36186c70e4a)) (q (w 0x1ca43748711113a 0x11642818571046e 0x51e1a6873308a6 0x16c638887dd1139) (w 0x44420f804b0caa 0x51e39981470da2 0x15c41eb881d0efd 0x11641d182370a06)))) (q (q (q (w 0x1a261a681470a0a 0x8de1a68459046d 0x137c20a8bad00e5 0x844415835f0a2a) (w 0xd3422c8ca70a9e 0x2df4136850519ba 0x207a1afc5711792 0x33d437f45058572)) (q (w 0x1a2411b871106be 0x114c22c86e90e52 0x51c1d18503069a 0x8de1eb881c828f) (w 0x15c454081470e45 0xd361978b72828f 0x1b8a1afc4e31299 0xf405e44e38f96))) (q (q (w 0x7d45088297055e 0xe0465984ed16b2 0x2720fac2d30ad2 0x11f421d42af84de) (w 0x1c2221dc6c30cca 0x17e421d871b1256 0x17ea21dc88b0d82 0x96c1268065077e)) (q (w 0x216c33386e30e1e 0xfc3a2843b0e42 0x1b6c3c6870684b7 0x96c3b687190e92) (w 0x155c14c822b0262 0xe8c0a38abb0482 0x14c4296809f060e 0x2f845e383d314ea))))) (q (q (q (q (w 0x1e6c20a8381007e 0x27844f287bf1216 0xc9c1f7805b0686 0x2f1c0a389e50f36) (w 0xe6a12dc05b07de 0x10ac0c3885f16de 0x2f3419c800d025a 0xfc2a58225158e)) (q (w 0x14c42968aa9028e 0x16c51c8c390f7e 0x2a1c1e9801107de 0x14c4557432784b6) (w 0x30e41ad84a903a6 0xfbc19385571472 0x96c543805b0f7e 0x74e422805b828e))) (q (q (w 0x1f3212dc26514a5 0xc9e01f8801105e 0xf422b87af0fc5 0x137413083270072) (w 0x1ba201cc007007e 0x1ccc3a2872b129e 0xf42ec86dc807b 0x51c193c7330e22)) (q (w 0xe401f805b09ba 0xe602d806d03a6 0x115c00883c307ad 0x1b401c8aad04d6) (w 0x27cc619403980b6 0x1c245ed88f483a7 0xd0c4b581d28687 0x1ccc65f81d38e8a)))) (q (q (q (w 0x51c02d803f09ba 0xfc02d84dd0e22 0xd0c16587228687 0xf439642cb80b6) (w 0xb2c0a3806d09f6 0xfc02d84dd0072 0x9044178242807b 0x99c01f8a0500de)) (q (w 0x16c036803f09ba 0x74a01cc03d0072 0xfc38887250722 0x1b4158811e807b) (w 0x9b401c87a500b6 0x47e08886dc80df 0x58c5a4842b1099 0x1014014832704c2))) (q (q (w 0x1b401f84dd0812 0x74e02d806f028e 0x11843998cbf0079 0x137401ec1d3007e) (w 0xb2e02d8147007e 0x74c16583d71069 0x21320e9c06f00b6 0xf4130842b1122)) (q (w 0x1b401f84dd03a6 0x202c02d806f028e 0xe601c87a50562 0x144422b85751145) (w 0xf4c1378a52807b 0xe401f803c80b7 0xfc01c8ca2807b 0xf34079403d807a))))))) (q (q (q (q (q (q (w 0x3ce1e98cee80df 0x274a0e9c03d08b9 0x1e8400a81950742 0x65630686150bae) (w 0x1a345d283c91251 0xb2c08281828597 0x99c1e88781064a 0xb2e2b585348307)) (q (w 0xc9e2aa83f91331 0xab42d489270aa1 0xbe43cf4343864e 0xd6e1ef83dd018e) (w 0x305a1cdc3d30a75 0x1d404c43bf80ae 0xe644b140758026 0x90c0968a668133))) (q (q (w 0xf2630b83208787 0xfbc02881c50fa9 0x2022028c0df124e 0x2bfc00640df8722) (w 0x2984369443b8d1a 0x1bfa230c7410e26 0x12a639286d10c7e 0x1d3c3a38a190e29)) (q (w 0x302453044dd8e06 0x13b63b8871b0dba 0x1b42281c2b914c1 0x1bfc1de806580ca) (w 0x14d608886e08a5b 0x15c62ad889d17bd 0x16a601380230829 0x1ce4389841707cd)))) (q (q (q (w 0x20e003808287cf 0x2f2061c0070185 0x2405e4007800e 0xae015800c8013) (w 0x3201dc03b0019 0x2d4006404d809a 0x2ae055800c816b 0x32a006c0af0019)) (q (w 0x2d448f40af8a22 0x32e0e98c66817b 0x208a07ac23101e9 0x165c4d841d3828e) (w 0x7d601f81f4882f 0x297a2ebc56b0ad1 0x314a067c7e5019e 0xd4c29f45d99496))) (q (q (w 0x149434f87f70c6a 0x11e02385268bf7 0xc64053801f0669 0x7e1c983df07ba) (w 0xe9218cc5f300d9 0x1ef436186370b8a 0x75455045c58726 0x10bc67041d5864e)) (q (w 0x18d608080828c2b 0x8fc3e681011671 0x109c01c463f84c2 0x107c1a885d28ccf) (w 0x3ec0044351883a 0x3ec00345d39886 0x9443c140fb8ba6 0x36c5194251842e))))) (q (q (q (q (w 0x1caa06dc05707a6 0x1a2639885d38906 0x1b2346c2190c8d 0x98400046eb815e) (w 0x11540ae84508003 0x1db65f4891888ab 0x200a104c20905e5 0x2eca3b8c56f06f2)) (q (w 0x3a401a859b04ee 0x33420f864707be 0x6fc3058399077a 0x1fdc41e865b0a86) (w 0x33634f869d0d4e 0x14823bfc3930f61 0x97c5134781819a 0x11140f184408f1b))) (q (q (w 0x1e9615287fa888b 0x14ec22c801301b5 0x1bfc3d7c3d304ce 0x1ef61cc8a2c8f63) (w 0x1bfa3dfc1490a09 0x11fc4c647cb8cde 0x12f625e8d068fab 0xd923f1c0d101f5)) (q (w 0x24621b2cb4d1992 0x1072405c56905aa 0x22c4b04385870a 0x2bbc264855a8117) (w 0x20ae0278c109047 0x28ac01481051061 0x10bc63e846f07d6 0xa9c14a482f885a)))) (q (q (q (w 0x20c65b38c7d033e 0x1cca41ac96d1895 0x12c43954845807e 0x216e396884d8e52) (w 0x297a06dc26d01b5 0x1c9c566813119a6 0x1ad433286370e46 0x4c13680db0a7e)) (q (w 0x221416086fe90bf 0x4c409a82990dca 0x13fc4f486510216 0x19943458595159a) (w 0x20dc35a86b70d76 0x81c42f86d104aa 0x12dc3748bed0e62 0x1cb442d84570217))) (q (q (w 0x12cc42241358e56 0x15ac11b4135826a 0x31dc48c845d106a 0x8de09a84af0ad6) (w 0x8de11b845710b5 0x274c1ee8a3f0699 0x1f942fe81c10cae 0x1041d386330c72)) (q (w 0x1ba439184b70cba 0x1c9c42684570e56 0x25ec315884d0856 0x1c4411b872d04ce) (w 0xe463b82d31232 0x1ccc09a856b0bae 0x12c1ea41c1895e 0x15ac25184150ad6)))))) (q (q (q (q (q (w 0x4d42578733046f 0x18244f441c18382 0x1ba446386d10222 0x15ac22b81c10e5a) (w 0x12bc39985d7056e 0x4d6259885b026a 0x175c251840f1225 0x12bc39982cb0ad6)) (q (w 0x70642d84b3026a 0xed2160c4b30e65 0xb2e1e6890b1816 0x704396810b0e55) (w 0x42e13582c1007e 0x70631b86b518a9 0xe9c0208ccb0455 0x1c8c0e087f90e62))) (q (q (w 0xfc2b58bed0e56 0x42c3f985370582 0x15ac5f68c57026a 0x4d408585370582) (w 0x8fc0e58a688217 0x28040ae826510ba 0x13fe133839a8397 0x13fc00881cb1069)) (q (w 0x1142304c13510b6 0x14dc014823906fe 0x175c2b582d9020a 0x267401783c08473) (w 0x17f432d88a107be 0x1abc35c86650c6e 0x1c9c39888eb0d6a 0x1cac39187250dd2)))) (q (q (q (w 0xf5c04988a48783 0x24e12d815d0396 0xb0401f83c10e59 0x182404984b30c56) (w 0x8e409a885b0216 0xb0442d8135095e 0xfc43787248127 0xeea09ac10b0582)) (q (w 0x86c10c864312d2 0x14fc3de85ff0d6a 0x1cac37f872708fe 0xb04049803f087a) (w 0x1cc409a872d10b6 0x42c1608093046e 0x24e0858725095e 0x1a085cc69051d))) (q (q (w 0x1341d9413581fa 0xf2c081836482bb 0x4c06d4237879a 0x2b419f8c108473) (w 0xf72056c0e101ba 0x3762cf858305f2 0x96e1da842d0625 0x22d2058c3870161)) (q (w 0x32c460842c1843a 0x4340308d08867f 0xd961c3841c80c3 0x17cc1da8055038d) (w 0x9bc02b8a271572 0x4c414c8bd680ab 0x198435784370a82 0xa9424885a2838f))))) (q (q (q (q (w 0x2362137c5430a7e 0xe4c43543878ba6 0x234c32043c18a42 0x14de39284b38776) (w 0x8c012810b0fb5 0x24c421680b48be7 0xcd2304c2d70522 0x120e17c86210906)) (q (w 0x24622c9c2190b25 0x3240764621994e 0x1bc2064c27f050a 0x1c720a2c145029e) (w 0x2874329428597a2 0xb6c04146398556 0x2082041c7cd1416 0xb6e2b4829701fe))) (q (q (w 0x18d61218635047d 0x1b9628a8b9f0421 0x1b923fcc77d16a1 0x199421c47c38f86) (w 0x186c27584e2908b 0x1916322872489d7 0x213611282230315 0x1e2e45b878b0881)) (q (w 0x43c08480a90b35 0x54c056801c8153 0x2dc1488a1b0676 0xa5c09780bc815b) (w 0x1e6a0a9c105016e 0x4140818c65015a 0xed20a9c153015b 0x235a047c095011e)))) (q (q (q (w 0x54c00580ad020a 0xda2005c023016e 0x1c1204ac38f094a 0x2b636c8753024e) (w 0x1d2c3ab81270e11 0x33841d940b78dba 0x54e1348bbc824f 0x3e21c7c1391835)) (q (w 0x15340a940f98036 0x128a1d9c057124e 0x15ac0a384151632 0x25c434244a583a6) (w 0x12e42eb87328ea7 0x51c39644b9895e 0x10bc15489a88eaf 0x6c41bc81ce8f37))) (q (q (w 0x1a5c59c41b18ade 0x804533469799c2 0x1b442f5872490b7 0x63c1a645eb8dfe) (w 0x284051834d8322 0x274c4eb810c8143 0x48409181e690bb 0x40c07f895c8243)) (q (w 0x40e1698cdb171e 0xf3455486910801 0x1a3c1808bba8247 0x32ba0f3caa91216) (w 0x33cc06880070012 0x89c58282950be6 0xb84329468f8452 0x654507485f8aa6))))))))) (q (q (q (q (q (q (q (q (w 0x1afc234899b09fa 0x2dc43a741958962 0x168e2d185e490d7 0x98c2f2cc6b0485) (w 0x2dd4060888c84c7 0x3061fb892707de 0x1c9a438c24f0e11 0x272c3604879807e)) (q (w 0xec16b800890f7 0x318c114828f01a2 0x209c3f1880081a3 0xa7c0ce871105a6) (w 0x34c07d419d8532 0x21f6343823c8fc7 0x13211cc05b0471 0x136165842d085e))) (q (q (w 0x2a3c23c83590801 0x21fe01f82d50346 0x692091cabf0245 0xd8c1da81a5885e) (w 0xfc0f38123079a 0x15bc3fe412397da 0x136c2d481b083cf 0x2206092816486c7)) (q (w 0x179c45b817b0329 0x19b4343867905ee 0x16944da85df13ee 0x15fc4ec42f78c8e) (w 0x1a1c22088b70976 0xd0423c44418cda 0xdc61b887928b4b 0x107a31fc63f19bd)))) (q (q (q (w 0x7943c447938a6a 0x31c1ef488f95de 0x182c3618637074e 0x63c3cf48918d82) (w 0x11a410e8331065a 0x19ce33988b508ce 0xc223cfc4270ba5 0xd9402f829b053a)) (q (w 0x53411a82f1147e 0x180c32b87e7029e 0x1f2c2ef85050bda 0xae410b82310726) (w 0x1cca02fc111049a 0x1ca4203856b02fa 0x2984398811100be 0x1cc202fc24d0572))) (q (q (w 0x93415c8a610eae 0x444067405f80be 0x1b1c32d817d883e 0x9b4347429b8d82) (w 0xdc61b884208613 0x1b4439285190611 0x1fa439488af082e 0x150c14c86c70cb6)) (q (w 0x1ccc36087f707b6 0x1c44057853d0746 0x1fdc41b872d1662 0xc261d187330d82) (w 0x1b40e880af1649 0xc2439341d18746 0x74636087f703a2 0x7460e8839d0e65))))) (q (q (q (q (w 0xc2604988db079d 0xe7601780c7014d 0x1fa439984270611 0x1baa184c7330a7a) (w 0x122184c3090746 0xf7c457899d005e 0x18dc2fe865b074e 0xe4c35a86af0d72)) (q (w 0x16ac2a185b5082f 0x195c20f89a505ce 0x157c0f28aef0efe 0xc2439382610536) (w 0x40a0e8c1d10e66 0x98426241038ade 0xe9c1e780410d6a 0x1c9c1c9853d0382))) (q (q (w 0x74441985d3007e 0x14c41e282408537 0xb6448c429b8536 0xa6e0e8829b05cf) (w 0xb9c50543098b1e 0xe9c0208c1b02ea 0x6742a186b50c6e 0x74401f87270726)) (q (w 0xa6c18482650a76 0xc262b7881c82eb 0x5d60e8829b02ea 0x48214dc30903a1) (w 0xe7419a84b70576 0x171c30f85a70f42 0xbe420b8a910b66 0xd940d080c501ce)))) (q (q (q (w 0x1adc46a83a7074a 0x1ae432d86b50c6e 0x17f41ef803707ba 0x39e1c985430d5e) (w 0x22d2090c9750441 0xe4c2a186af01ce 0x1cb40e8803f0e4e 0xfc0ce40e78536)) (q (w 0x39e07381d1033b 0x26ec4e98bc31981 0x1abc31e85fd0582 0x276c18d85430d6a) (w 0x40c38887f50c82 0x1c9c1c983a30e5a 0x1ca404481d1007e 0x772081c1750e4a))) (q (q (w 0x1ac48085bb0906 0x26ec1ee834b01d2 0x17f41d289a30336 0x1abc31b86430c7a) (w 0x150c46a86b50d6e 0x1c9c1c983a30206 0x22411881d1007e 0x6740ba87250e52)) (q (w 0xf5c073410383a2 0x5d408180e78746 0x59e0b389188207 0x40c0e8876d01cd) (w 0x5d62e9823c81cf 0x20844b7844d174d 0x15a40c182670ac6 0x6760e8810301ce)))))) (q (q (q (q (q (w 0x1abc395847f12e1 0x1c9c1c98093188a 0x7442b7872d007e 0x40c0ce84270e22) (w 0x5842148c6a833b 0x99c0ce8b130482 0x67608180e703a2 0x27439680930969)) (q (w 0x1c4421385d30406 0x99c0ce82d30aca 0x2760e8810301ce 0x41444b88c70829) (w 0x24c231877281cf 0xf7c4ce802f0696 0x196c1d383a5047a 0xbec31b868b0bfa))) (q (q (w 0x1ad435b86af0d72 0x1c9c1c9853f0bfe 0x1e7c081c1d1007e 0x9cc3aa87250966) (w 0xfc393839301ce 0x1cb4157809d03a2 0x24841e8836281cf 0xabc0e880e708a6)) (q (w 0xf3c253817481cf 0x109c22b819d8126 0x39c2b7872d0443 0x109c0ce426783a2) (w 0x39c2b7819d8e5a 0x8644b4429b83a2 0x1c942ff8b290966 0x10a401585d30dfe)))) (q (q (q (w 0x10ac213843d0726 0x1c9c133829b19e2 0x15bc396809d007e 0x40a073c1d101ce) (w 0xe4c2e98537096a 0x24c0e8803f0e4e 0x16ca133c84309e6 0x105c1b982fb0792)) (q (w 0x174c1e785370bfe 0x99c678843d0726 0x109c0e8803f0e4e 0x1cb2133c4f30442) (w 0x39c0e8826703ce 0x74448a819c81cf 0x11440ad8918833b 0x56e0ce845703a2))) (q (q (w 0x7440ad84e71231 0x304415485dc82b7 0x55c02083c710ca 0x2541d3826b155a) (w 0xc541a289150382 0x440ad83250646 0x67422b84270ba6 0xe4c29e83a307f6)) (q (w 0x39c0e8803f0e4e 0x1c9c1c984a8812b 0x25404e81d1007e 0xcd42ff409581ce) (w 0x12ec22086270962 0x86c185830d000a 0x21a408e88bb0d16 0x1ad435b87f7145a))))) (q (q (q (q (w 0xe4c41b848910ce 0x55e488891881cf 0x140c365415b8ade 0x70604e86fe833b) (w 0x1c9c1c985d319ad 0x56c388809d007e 0x52440f41e783a2 0x298436c42678726)) (q (w 0xadc0e0819d04ce 0x79c26a86950ad2 0x1c9c0ad88c70e22 0x15bc04a809d007e) (w 0x1ca20e0c1d1059a 0x70c37241e7812a 0x15a4166847912fe 0xde41be856f09aa))) (q (q (w 0x13c3cd88968387 0x252424c842f085a 0x41420a81c30936 0x15bc04e84d50ad2) (w 0x1ae20e1c1c103a2 0x9b42a282678392 0x174c4d4822b0532 0xa64631429b827e)) (q (w 0x1ad421885450012 0x289414d80410c7a 0xfc1d1853d0dca 0x70c2e982cd012a) (w 0x159c4018379020a 0xa6e0e081d10ade 0xe8c31e86b5079d 0x303c2f885148577)))) (q (q (q (w 0x6c15d80411802 0x70c166803f0536 0x15bc2b3880306f2 0x223214dc1c103a2) (w 0xaee00b82a7026a 0x1ba410d89cf06b5 0x18f42d685fd074a 0x1ad435786650c6e)) (q (w 0x4d414a82990a8a 0x1f0c2558a25068e 0xa6c08b812f0576 0x14f42b3880306f2) (w 0x1bfc1d187270726 0xb3401f81c30ba6 0x7040e8856f013a 0x3fc09788d6826b))) (q (q (w 0x4d416d85691042 0x7040e8856f1222 0x274c0b541358386 0x1ba463788a11376) (w 0x198431985e10bce 0x85c48288b50bbe 0x5ae2e983930e4a 0x1bfc0b581350e21)) (q (w 0xfc39381e70386 0x70404e81d1059a 0xf542518414826b 0x7742d5416b8ade) (w 0x122459585930d6e 0x14dc37f831b106e 0x1cb41b28a3f0e4a 0xe4c13587b90e52))))))) (q (q (q (q (q (q (w 0x27404a803f0e4e 0x40a0e0c13503a2 0x1c9c1c985370912 0x7040e88273007e) (w 0x40e09a872d026a 0x40c3888d170e49 0x1bfc07387288207 0x2740e8803f0e4e)) (q (w 0x25608183b9012a 0x25604a81350e59 0x27604988e3079d 0xc5a016c02d0469) (w 0x39e2158429195e 0x24ca081c9650669 0x43c46a41358d82 0x70e3d8806c8383))) (q (q (w 0x7460dc81b510b1 0x196c34e87dd191d 0xcb41ee41e78d4e 0x8d627289188437) (w 0x8ca14dc5470e69 0x1bea0a7c14f057e 0x2c1215dc6ef007e 0x153c31c8c1d04d2)) (q (w 0xfc155889b0ca6 0xdfc5d7426996fa 0xafe26d87fd08aa 0x154a16dc5c90739) (w 0x125c1be8479050e 0xb5c16a802909be 0x1afc198819485af 0x3ce22c80f28613)))) (q (q (q (w 0x9d64f482751309 0x19ca18ac5af079d 0x167218bc647043e 0x149434e88090bf6) (w 0xc2c2c988b48647 0xd163f1828e864b 0xd2e08c82190465 0x49a1adc4cb0bb1)) (q (w 0x12442c043638ffe 0xf1e3f1829686e7 0x10a42f243d18216 0x10862b687fc87ab) (w 0x1a220c0ff09dd 0xfe4060444d81a6 0x21fc54787e08183 0x202c2b289190346))) (q (q (w 0x15b416b856888ab 0x68418742d789aa 0x8b44d38c108907 0x15c5fa44a799c2) (w 0x3c176816e8957 0x28bc427416f883e 0x209c07d824085db 0x12ce12f82d300a6)) (q (w 0xbbc0d780330151 0x221c13f828105e2 0x1aa42fc87990b2a 0x85c15c869f0d3a) (w 0x288c02986b28153 0xb6018802c835f 0x2aca13fcb051421 0x134c23344b5896e))))) (q (q (q (q (w 0x167c1c28485065a 0x196c34f86750cfe 0x15ac0fa43858d4e 0xb1c17841f5828e) (w 0x12c39844bb8212 0x134e265888e898b 0x1cc426fc0950e45 0xa52277c04b09cf)) (q (w 0x14162168471001a 0x20d20d3c1a70e71 0x13bc0008575080e 0x258408940018a7a) (w 0x1cb228ac6430cb6 0x1b1434586e90faa 0x146639587330fd6 0x104a298c2891821))) (q (q (w 0x13bc21686150596 0x196c49982de8597 0x21b435786b90fba 0x163432b80910e66) (w 0x8c416587b10ba6 0x3034165c00109de 0x258216fc4ef0a7a 0x195432187dd0652)) (q (w 0xb7c285841f0cb2 0x15d44bd80710222 0x1c9c39984ef0596 0x802000c0010a7a) (w 0x572038c42d085e 0x4262415d87a6 0x416983e88003 0x4ac1e389388597)))) (q (q (q (w 0xb7e00082d31416 0x257406980ff000d 0xb7c123815f1272 0x1e00082d30596) (w 0xb2e00082d31001 0x2eaa16fc5a911ad 0xb7c6218a750602 0x8041808aa885bf)) (q (w 0x13bc00382cb05be 0x3332165c00105a6 0x6a2165c2cb084e 0x91c0f88165084e) (w 0x284441380d501f6 0x109c46b42df85a6 0x3ec14b81f102ca 0xb7c0708a0b1002))) (q (q (w 0xb2c00082d301f2 0xd7401442df800e 0xd0c1c08441055a 0xb7c2b585d7124e) (w 0xb4c27782cb000e 0xd0c0fa40078002 0x1c41684ef0ad6 0x1ae20fac00105a6)) (q (w 0xa642a186b50a2a 0x1c46218c6b104e 0x90402e8425085a 0x4169800704ca) (w 0x7d639381f50e62 0x3ec00b80d30b81 0x109412081f511ae 0xb4c00382650a3e)))))) (q (q (q (q (q (w 0x70c53a40018002 0x90446b803d1356 0x2c118882d15fe 0x147c132800109de) (w 0x174c3cb8c3e800f 0xe43988a2b0512 0x2c40788070cc2 0x13bc000803f0e66)) (q (w 0x2d9a003c007056e 0x42778007088e 0x198414c8872800f 0x174c39988070f52) (w 0x401c8731007e 0x13fc3d780ca8387 0x8fc09684311672 0x2c1e181c3056e))) (q (q (w 0x1e003800109de 0xf3a065cc4f11ad 0x32c15b81c3938a 0x1c215842918fa) (w 0xe4398803f0e66 0xb3c63240078002 0x13bc000800b1356 0x1c3f981ef1552)) (q (w 0x1e130800109de 0x10b4417842f1061 0x62778001000e 0xaa41ac8357076d) (w 0x2962003c477052a 0x2d5c154400b86be 0x26a2065c29508f2 0x2c065819f050e)))) (q (q (q (w 0x18546088101000e 0x1e2168001085e 0x572065c3cd0805 0x32c04283d30f8e) (w 0x7be2b58342810b 0xd0417f8359076d 0x2d5c5af801c83eb 0x2c14481f508f2)) (q (w 0x31f401d800d01fa 0x1c146842d085e 0x254c1db423f8002 0xcdc5ab847884cb) (w 0x3463e823f0802 0x407e800b04ca 0xa34217842d0076 0x6242d2423f800e))) (q (q (w 0x8fc0f7879107ee 0xec006800b04ca 0x3f4216842f18fa 0x1e0008007051a) (w 0x745c3840104c9 0x1c1328a8f000e 0xd9c1ac84788017 0x2e132800b03df)) (q (w 0x8fe216803b052d 0x2e003842f0016 0x2c132c42d126d 0x26a2005c007085e) (w 0x10b40cf803b0516 0x3042143c00b085e 0x40128615010a 0xa44070801d085a))))) (q (q (q (q (w 0x10bc005819f050e 0x2bec1de4025800e 0x32c20d40858732 0x7401281a51822) (w 0x10b4005819f01c2 0x1c1438291085e 0x2c0ae89588017 0xf342178001085a)) (q (w 0x9430a8c10804b 0x49c217842d050e 0x2e217842d0016 0x6c21782650801) (w 0x1c4a382ad033e 0x9411f890a804b 0x962178007033e 0x32c464842d0075))) (q (q (w 0x2c0038025003a 0x344644025885e 0x1c2178025085a 0x1c46440258016) (w 0x12c27540e18016 0x9400086ff02ba 0xd7c39984d9084e 0x10bc070842d016a)) (q (w 0x2dd420040258016 0xfdc46f8730824f 0x9414c8733024e 0x2d423a835f051e) (w 0x384216800d18fa 0x2c2578007085e 0x5dc228400789de 0x73c101851706fe)))) (q (q (q (w 0x15bc47c88030ee2 0x8da005c45309b6 0x32c1da831305fa 0x195c0464025879a) (w 0x1cc42e980cb8b1a 0x13bc003805b0096 0x3864b6802480b7 0x49e05b858d10f9)) (q (w 0x49c23f81290e91 0x1c0498001016e 0x1cc401f800b01c2 0x427780750096) (w 0xea4360400b80b6 0x36439980071116 0x12c00587310002 0x16e46e87328017))) (q (q (w 0x16a037c06f09dd 0x1c04987310ba6 0x1c5bf80d080b7 0x3fc54c40b784d6) (w 0xa6417882b7052e 0x6341268111016e 0x9439584690da2 0x174c00086ff088e)) (q (w 0xf4398805b0126 0x13bc03e806f000e 0x1aec2ca86b70cf2 0x1cc400385d30a7e) (w 0xf3402a84ef00fa 0x14ca02dc4ef00fa 0x174c11e872b0332 0x19b404980010dfe)))))))) (q (q (q (q (q (q (w 0x16c2e9858d0d0e 0x16e26280070016 0x1ccc37f82c3108d 0x1c2e9800102b6) (w 0x1be02d81470e62 0x130c2c686c11269 0x51c39885d30002 0x16c0ad873300de)) (q (w 0x70c398406f800e 0x40378449028e 0x16c0ad87330016 0x2b43a3405b800e) (w 0x6c43f686ec80df 0x44c32c88bb059a 0x16c47c80010dfe 0x2e0058728815b))) (q (q (w 0x19e42fe848f0329 0x1a1c19888690432 0x17fc17b86b70d5e 0xaec1cc88370b1a) (w 0x1bcc02587310b2e 0x16c37f866b0dda 0x2c1d180070002 0x2de00380930e5a)) (q (w 0x2dc068c04b17d9 0x1c06840b7800e 0x14b41e9805481a3 0x12c39881c7107a) (w 0x34439380010732 0x49e00380b7007a 0x17f408c848f0611 0x21a434386650cf2)))) (q (q (q (w 0x1ad435b86af013a 0xe8c398886b0b1a 0x1cb406887270126 0x1d2400580b7007a) (w 0x12c02d8127000e 0x1d4320852c8097 0xfc39383990b1a 0x1cc400385d30002)) (q (w 0x2b94399409d828e 0x174c00086ff013a 0x12c0a38731000e 0x432286fe813b) (w 0x2de02580f300b6 0xe6429f89410a59 0x2dc399803f0e4e 0x1cc400385d30002))) (q (q (w 0x12c04e80f3028e 0xb0c40381c6813b 0x437f80ad0e66 0x1cc400385d30016) (w 0x12c0798459028e 0x195c089400b813a 0x274005858d00ea 0x12c0a387310ba6)) (q (w 0x13bc02d80070002 0x1fbc1d485ec8003 0x7aa003c0010e22 0x2e0b481470ad6) (w 0x2c0e988970949 0x8c400080070e62 0x27243488948800f 0x24640f981ed12a6))))) (q (q (q (q (w 0x5ac2078569079a 0x2e000856f09aa 0x9602681a50049 0x137414c856b064d) (w 0x2c012874b0c9a 0x8c40008711000e 0x1d40ce400782d2 0x1cc43f884590492)) (q (w 0x8c40a3856f1242 0x12e1e680010e22 0x1afc23480a10501 0x1adc35786790bee) (w 0x11fc15c829f147a 0x1cac396807d0e62 0x1c9402580930dd2 0x1c4401f8727042e))) (q (q (w 0x1c92003c0070002 0x1e1188007004a 0x51c39880011901 0x1c4416489af0fee) (w 0x279a012c7330002 0x85c54987d31342 0x12e00087110dfe 0x98437f80070049)) (q (w 0x9437f404d8772 0x9602687f10ade 0x16e3988ccd0751 0x180c09a8ccd13d9) (w 0x15bc399802500b6 0x7a4000804d0fe2 0x1c42012c1470026 0x13612a8001139a)))) (q (q (q (w 0x15bc281881d0dfd 0x1b6412a804d0e66 0xf340f480250de2 0x1cc400980010e22) (w 0x1cc404a8723028e 0x7e42eb4025828e 0x1ccc44287311102 0xaf414c829f1416)) (q (w 0x1c444f48651056e 0x2bf2026c2070002 0x1b4202dc2610ad6 0x1ba400980d7009a) (w 0x72a03ac0250e5a 0x18fa04ec4570022 0x299a041c7cd0106 0x1cc2050c65d0d2e))) (q (q (w 0x2de0a380ad81b2 0x1c4437f8695110d 0x258432485f50002 0xffa068c8350e4e) (w 0x1ccc04e856b040a 0x1444049872b0ab6 0x1fdc36180d1080e 0xee44b086410c86)) (q (w 0x1bfa04ec0010e4e 0x20d2032c09d00ca 0x27402e8065104a 0x156a032c4270472) (w 0x2fb404987310f8a 0x1ccc00087110072 0x2dc0328427007e 0x199c41b873080cb)))))) (q (q (q (q (q (w 0x1c4444e86c10fee 0x2bc39687330002 0x32ba04ec065007e 0x3dc04b80af8852) (w 0x5840b182e30026 0x1743e68801104a 0x27439380930d9a 0x109c399826d0002)) (q (w 0x1bfa05bc56b028e 0x1ccc05b80d191ea 0x147400087110ad6 0x2de03283b9013a) (w 0x1cac37487531151 0x438880930e6e 0x27428e8727084e 0xabc0a3872d00ca))) (q (q (w 0x1ba205bc3b9016e 0x16544fe86d104ea 0x23432b865f0c16 0x1c9c1eb8aad0e46) (w 0x2dc0008711013a 0x51c39683b900ca 0x1182032c06509ce 0x254000871117ee)) (q (w 0x31340ce409d8e62 0x1bfc000871109da 0x2de05687310d2a 0x59c2ba40d79086) (w 0x298206cc0ad19f2 0x1fcc3698bf70c02 0x210c06c80d704d6 0x1cc404a80010e22)))) (q (q (q (w 0x35c22b80b681af 0x1cb4244840a816f 0x25400080b701b6 0x115c00980ad0e62) (w 0x88439e40b781ae 0x1cc404a85750fe2 0x2b406b80b704c2 0x19439280b702ce)) (q (w 0x1960328724815b 0x2de234834d08cd 0x8e41e6881d01c1 0x1cdc11e40d780ca) (w 0x1f7441a888a81b3 0x1f40a380d90d0a 0x35c2b5873300ca 0x1c8a06bc427015a))) (q (q (w 0xccc3c740218042 0xe0c2b586ff0e66 0x1940008711080e 0x1af406c40e1815a) (w 0x15ac39982bd0ac2 0x8206cc0010e22 0xbd2010c0650ab2 0xa6436886e90e6e)) (q (w 0x1ccc0b3885f0d2a 0x1c9c07080d90042 0x2b40a384270072 0x23d2010c0d700ca) (w 0x109c39b40398726 0x1e3c362868b047a 0x60c2b586ff0e66 0x1c4401088c709f6))))) (w 0x1cb403280ad0002 0x10c0ad028e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2039995),(2,224854557343762),(3,77078208514926336440713271),(4,981891931754954907),(5,9408961006406010052790),(6,873801142919995547),(10,224855228514332),(15,471005632193306940237365983933411050618901),(16,16711999598),(18,1121528813803200680),(21,13020446739),(22,11437260579666835709971),(28,572007186159853623),(29,106663500800149),(30,1121528264315855017),(31,2089179),(35,4464494916889773056025),(37,51512635726173901658953926704959569976),(38,792356889261240911606327877657),(39,106663500816533),(40,9335047913925221064853),(41,103366375219353),(42,9298280528218380640409),(45,77078356174462170967761064),(47,75261867680381879248674841),(48,3992312526887040967767706522412276004436516887),(52,792376528107145132633334587418),(54,136904634491092),(55,8486484176285119742054),(56,129207046168727),(57,104465886863513),(58,11807037729939595387048),(60,14648246065133437509683),(61,968380583385489559),(62,1139547609352544425),(63,12684894363),(64,959373385875783842),(65,631424683563850177360392667288),(66,50033617944598),(67,846844683086796226224892338215),(69,12988048108997702787093),(70,2883736),(71,959374485185831063),(72,193529751208042),(73,136905305702511),(74,16711131221),(76,66526561099826),(77,1121513417485918361),(78,9298280526017276870712),(80,5050889508412727701610328308859032),(84,113944579254918628424220727),(85,873787398823321755),(86,16913473767),(87,127004465897621),(88,66528037658703),(90,873801142920011931),(91,896301837887633376442400882716),(92,12214804537),(93,837769596450103320),(94,8633950029289935356063),(96,1139532216055324835),(97,981886984288190619),(100,777511577262194832877031866391),(101,10201571436),(102,13909408041459914563660),(103,1878069770197835800),(104,100064081625147),(109,136903493099656),(110,7017939052736411423867448345198610),(111,1860056470931546191),(115,127005942415513),(117,210015244001311),(118,1270064574820999191),(119,218259165700130),(122,11438125272444625674278),(124,138553297944749),(125,119857237680279),(129,32039412254177979615428626),(133,927844889882189994),(134,23622557721),(137,193528409030742),(140,195720317820963),(141,128654538793125),(143,131951596797985),(144,1845887460767541888090099081764882),(145,631425591549739200912752812141),(157,1720501513707577446),(161,3992318001811002084079546990054010034137038866),(162,1035920276963319847),(163,16980582641),(165,1612350795918204963),(167,11437445227251558137903),(168,61151384105179070044943191091162890268),(169,846771849044107412),(171,1153061708514386107),(175,1148518522038804630),(182,10921224654899990831112),(183,871599257907714817372901900312),(184,1711506412302450790),(186,13577857572930400952430),(188,104466155413652),(189,1657386792662163501),(190,1878194567049338965),(191,16107151481),(196,139651869827254),(205,1540287703248707663),(208,23622950981),(210,15772328085),(211,12618608891993600606230),(213,9150404808061968646292),(215,9334971336788368760985),(217,66525956890679),(218,1441185969377484837),(219,11216124833512066236456),(220,1441211808303480877),(224,8389099549),(228,3514520),(230,855786745417285800),(232,1441218405373247533),(234,140754468823253),(235,129206911991972),(237,1612350795918270511),(238,1914091971288031279),(240,1720571878760570927),(242,25636626479),(243,25301082143),(247,1071985918763180202),(250,8043739796121316769940),(253,127007888703656),(255,8523481147),(256,968380584794800279),(260,6491123774564630644571886808530976),(261,1135043461243666541),(262,72846562137745039782396073),(263,170986541858943),(266,1720503715952509055),(269,1558304301049856077),(282,140203773485271),(296,544980638848442409),(297,819747501359702073),(301,1058464673983725716),(305,7158160952250988773529),(307,3121304),(308,77380661434357070157013145),(311,222676607017004),(318,1080980467191062612),(319,9408686257138436472997),(321,9408974521053518610622),(322,1116994974384062515),(329,1274534089319424018),(333,7822275271797632581716),(336,76171477256712379035877500),(340,13691756731),(351,9445881516150924697769),(352,227054654545955),(354,114852638899377333298782252),(358,140204444623017),(363,1148557009375551675),(365,1769946541407297557),(368,131957302050973),(371,140202162512055),(374,36573142359154424140759058),(388,4103829902888339174347882322202404757002616866),(394,15704498297),(395,8458787376444641308950487441563676),(396,136904634491033),(401,172884214037657868051295385091934167220252),(402,15238798580670903394359),(409,3137688),(415,7932973739093594939540),(418,8043636202882311872663),(421,107605835413450544845873187),(424,1585326997452996652),(429,8458710699116307488826641302667292),(430,1148521271623278765),(431,140203773485214),(432,9445818464106941366448),(433,990910679573176482),(434,23623245903),(440,945892580172134057055325782046),(441,1769983380348567580),(445,103366643802266),(450,65804432571768656159415965455785230364),(451,128651250049080),(454,93701049016916505224740902),(455,100616656674964),(461,1121523864859771033),(462,1270046982769172501),(471,140754468315284),(472,66497856766231382523576468),(473,9482765986102764707993),(479,117110270623897),(480,66526561083412),(481,1035929081647267990),(484,1751956335375212610),(487,25503285373),(488,65894058083342404176658583),(490,8523224525001704358041),(498,130306960367764),(499,623994323983120707270722519124),(509,138553297944788),(518,94904624722236330264117283),(522,14362984606),(523,209475487883349),(528,1148557009375518910),(541,7932973754488771240105),(543,544996034964144183),(546,196819494158383),(550,981888633555632283),(554,631425591143888308345404842171),(560,76170148892961990068650040),(565,77380144857964063674065071),(567,1058448729051619482),(569,3121499),(576,1116976278525124663),(577,1585445195355824194),(593,140754603065503),(594,77078356174458872433131726),(595,6369204036642313598147842804244530),(596,117659959230546),(597,117110606209177),(598,819738703186198596),(601,9408821365677281960089),(602,1657386792527945775),(604,9335174002065437220967),(605,1441221703773913119),(606,1765473183786131486),(608,1720444884227702831),(612,1751970081485447198),(613,210015244574799),(614,12483494015),(615,33854018603831621241389086),(617,215529915670631),(619,1837514832556367938),(620,132507192090782),(623,16711843965),(624,1540281106178695193),(625,9372081028507381202968),(627,16913473748),(628,9335115467919631769769),(632,846779546028318874),(635,1558304301049856067),(636,106397278551262326436593696),(640,9372081033454244266153),(642,8744815140217403228317),(652,76775645036653101095821415),(654,119861130461267),(659,544982289659396116),(660,25233924151),(662,1540331138320097362),(663,9372022453122037629098),(664,58639949758828816805052564),(666,138548666662945),(675,118210252169369),(686,1711507513289982060),(696,1720507014487425151),(701,2435168398105980977170),(702,23892107332),(703,216058464321554),(704,216059135492124),(705,218257487577106),(706,220456510832658),(707,222655534088210),(708,220457182003228),(709,224855362748446),(710,27985420396),(712,3481897),(714,3547457),(717,213310356422684),(719,217708402933788),(720,14646976032994008252434),(721,167680623869980),(723,213860246470686),(724,1753263),(725,217708537167902),(726,28253503538),(728,27717484671),(732,3350805),(735,3350807),(737,77380144848956864553656488),(738,572019281995980885),(739,3186971),(740,3219739),(743,3136320315491635994658),(745,15704498285),(746,25502392379),(747,1148557009912447166),(748,69293758047160790948467864244087668764),(751,28723265586),(755,3514715),(756,563009331009085466),(757,963870386016985147),(759,3449143),(760,130303403532450),(761,1144017671995867295),(764,3416379),(766,3383643),(767,563009333156790346),(768,954863186761908281),(772,1148547110213738655),(773,3416411),(775,3219781),(776,3252549),(777,3318085),(778,129206912041109),(779,3187015),(781,9372081028507381710934),(783,3187019),(784,1153061708514386103),(786,10441334571815429300290),(789,117661972283475),(791,3285329),(794,7896035226495579611288),(795,3449173),(797,8120508441),(801,3449175),(803,27985068082),(805,195720317870121),(813,3514721),(814,101166345371796),(817,3416421),(818,3449189),(820,9150666053127730004036),(823,229253677801527),(824,495452589698728006),(825,8376907545761727811450104176672786),(826,3416427),(828,3481963),(830,37480832969676653955743772),(832,213312839983132),(836,16913350765),(837,3481969),(838,229253677768739),(841,9298140916629932441796),(842,100066833662009),(844,918837139931873428),(845,1720514711337615546),(848,991257),(849,1053942376886517823),(853,210019204644991),(854,68726657941564),(856,15905824889),(857,918837690426007708),(875,1585453991516061773),(923,15704399981),(930,139650460467263),(939,16980582512),(940,572004987136688190),(941,1720492717614555222),(949,140754468831405),(950,140203236450487),(955,1144050657008746559),(957,12617809977),(958,100066833408057),(959,1878102208072605781),(960,4612231013911791067212),(961,66525956866098),(962,8388976681),(963,963886880704323638),(964,215509513912350),(965,886398317388792801721483247634),(966,117110606323865),(968,139104127639708),(969,193530959167612),(970,3137657),(972,3383607),(974,195720653922372),(975,15503171693),(976,213859441066002),(977,1612350796187099174),(978,68727597367325),(979,1860115304400994431),(981,93695551328666912121307177),(982,15237857384426896056402),(985,3481959),(986,33249260347935453385998374),(987,31133049939862585220587543),(989,23892369444),(990,563009333156831282),(991,3800398606792963579945),(992,9372081028507381694548),(996,1396148323836420134),(997,229260388876347),(999,1540287703248683087),(1000,1540287703517159503),(1001,11437553315291949621270),(1003,544992184458739750),(1004,544996034964029478),(1005,9371792768990950310058),(1006,3383679),(1007,572023677089415223),(1010,3416405),(1012,138554573111423),(1015,1396172513293557801),(1016,1153058408234655928),(1018,27985420348),(1019,3416445),(1020,819747499547762747),(1021,68727597400120),(1026,139100973129882),(1028,1860056470931521615),(1029,1153061708313059515),(1030,69827109044280),(1032,139650796011694),(1033,25703686199),(1034,544997681479884825),(1035,128105722486932),(1036,3449209),(1037,139104396091548),(1041,213880648228971),(1042,127005875314838),(1044,103366375186580),(1045,873787398689079446),(1049,1153061708111732919),(1052,1720507014755860607),(1053,190221619224602),(1054,3383639),(1055,572013783364026447),(1056,25636626487),(1058,28253388836),(1060,140754200363161),(1061,1153058408100077721),(1062,8560140527299170836616),(1063,66526158405700),(1064,3448953),(1065,8523817022),(1066,3407993),(1067,8389599340),(1068,8121057316),(1069,69521167601592367714730146),(1070,409872650027114521),(1072,12618428731513885122647),(1073,32342123319906909152313362),(1079,14630445139),(1080,1080963974248136761),(1082,229260523446379),(1083,14631469139),(1084,2089050),(1085,25703718971),(1088,1035923583082487973),(1089,140754468831445),(1090,136901815623844),(1091,1396148323836420118),(1092,1720491618102927444),(1095,215529915670606),(1096,1724928690766888989),(1098,93700901641122298884218921),(1100,11806488197316097802265),(1102,25636626491),(1104,186922815889428),(1107,186922815889476),(1108,1657386792662171689),(1111,2883609),(1114,27716632626),(1116,8523817015),(1122,8523817070),(1123,140754200223897),(1125,9150544430646875717796),(1126,193521630699629),(1130,8389099552),(1131,8633932013241286017178),(1132,68727597793336),(1139,563016481123041336),(1140,23892369516),(1142,69827109412967),(1143,206716306710561),(1144,23622975513),(1146,69824491774007),(1147,1612349146651091011),(1151,195720653414436),(1152,23576045938027306682605586),(1156,15705137349),(1158,103366375350441),(1164,17114521774),(1165,140754200436905),(1169,139650796044462),(1170,12988048106798344429600),(1171,139103053717676),(1177,210015244607591),(1178,1720503712730833002),(1181,1053958868621434964),(1183,1058450378654703791),(1185,188022595969094),(1186,1067481766225600674),(1188,132507057873052),(1189,963886874597425235),(1193,130857655902378),(1194,138552223965370),(1200,188022595969046),(1201,8120844338),(1203,186922681647181),(1206,15503892629),(1208,124825649645354268125446203),(1210,27505866598602031528951835),(1215,1153054011597381808),(1220,11806461204855593074729),(1221,229254281846834),(1223,1153058409375523029),(1225,213860716535842),(1226,12175328514744127152194),(1230,2883613),(1231,15533275520426828275762),(1233,188022327517206),(1244,188022327042067),(1245,188022326992915),(1247,12483518613),(1248,1153058408100200601),(1249,32039412254177979615510556),(1253,27985420347),(1257,1558295504352665629),(1258,23623245901),(1259,2892123),(1262,188022327386179),(1263,20871880763),(1265,2892097),(1266,1663173),(1268,1441214007326613529),(1270,792357796103193085969385381994),(1272,4132435506966810689564),(1278,190221619208218),(1279,1720503715952541823),(1284,2804103279580172009500),(1287,178126521458757),(1291,8744810636617775857818),(1297,16980213949),(1299,117110606332057),(1300,25502392365),(1309,68727597793340),(1310,208915598770235),(1311,2883615),(1312,14021056788617881100317),(1314,1540278906819895327),(1315,8389599292),(1316,12684599417),(1317,27985420365),(1319,71939794188730202393526444),(1323,1148547110146531482),(1327,186923084324884),(1328,562984042241654809),(1329,139100771614868),(1330,229253879095315),(1336,1148536114761744543),(1337,25502392349),(1342,2804202359321729925138),(1346,131954080358574),(1348,990909029701664916),(1352,4169315483214023999516),(1360,140754468823260),(1362,14757656484240582467602),(1363,572023680042491989),(1370,139100973129898),(1374,2924887),(1375,1671365),(1380,1117013668229980356),(1384,8120729636),(1386,66528037658660),(1389,210015244574767),(1390,1080992568865448047),(1391,1540278906819960863),(1392,14094852773211485650975),(1397,25233924137),(1398,94569275646117),(1399,25636626463),(1401,8389492761),(1404,11073953900),(1407,855785096552456355),(1408,117110606168217),(1409,139104060407995),(1410,11476992165),(1412,92919739654292),(1415,118209782268057),(1416,8389091353),(1417,1148520721666203814),(1424,1441220604195168281),(1425,102265051635863),(1426,208923316928637),(1430,1022576859977044981695614959646),(1432,8523849787),(1433,69827377856571),(1438,1153060608600015004),(1440,71939794188730202729169068),(1443,136903963353241),(1448,68727597391928),(1450,138548666663033),(1451,130306423758996),(1456,128655411134623),(1458,118211795779737),(1460,9335137999664885350570),(1462,15385282685239023853623),(1466,139101912670395),(1470,140754468872412),(1472,1053959968133062742),(1473,1053925883809447993),(1474,100065759666233),(1475,1139539911093215405),(1476,9445854494003337429145),(1477,544985588395606036),(1478,1040432681274646678),(1483,104465886994601),(1485,127006345191593),(1486,139648178307193),(1489,1040449724174753967),(1495,140201558532279),(1499,140204713058517),(1500,981888635099136155),(1503,1139528917520294041),(1504,120960709206169),(1505,15238762551872810606626),(1506,1531343734435389508),(1508,140754468872365),(1509,102815747006615),(1510,139104060408012),(1516,963886880972759098),(1518,1396242340805787816),(1525,206720401080441),(1526,138554573144173),(1530,103365435662484),(1531,954863182198333499),(1535,8707921659766834151599),(1536,112162736734356),(1541,1810629),(1544,873787398487720084),(1546,873803341943267476),(1547,100616321048724),(1550,14832402589),(1554,1085496715363328169),(1558,1725005113603834024),(1559,1135009369202589759),(1562,1135009372893577279),(1563,229263879389309),(1568,12483289151),(1569,106663500800151),(1572,101166345396372),(1580,1711507508860797053),(1589,873798943896707223),(1590,92369178271801),(1593,25301065757),(1594,1058458075168858268),(1596,954852741670437013),(1598,986394983572717723),(1599,23622975519),(1601,1585451794304712780),(1604,1711494314721255526),(1605,16912425068),(1608,8523817019),(1609,25637109887),(1610,1720492717882990678),(1615,193531093385342),(1624,968380583385440407),(1629,128653061865505),(1638,1121525515268055208),(1648,117111008805013),(1651,12618626906392110120982),(1657,116558635663509),(1663,66497967581803813602001044),(1668,59485244978699422901676454855594704914),(1673,1144046255204180077),(1674,1585303355000004626)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2440986 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24a032c0010999 0x2b40a38021084e 0x2b6012845c8043 0x843998c2d0abd) (w 0x8466680010e8a 0x1c8c2e2872881af 0x1cc206cc7330e5a 0x26c06c81471662)) (q (w 0xc6439380010e22 0x1c8a04dc7330042 0x1cc4280809507a6 0x36439340e184da) (w 0x212c1d98b4681b3 0x3cc43b88f481e7 0xc6404d86ff01c2 0x1c44399802101ae))) (q (q (w 0x12745a040d78002 0xb741be81af0036 0x128c2d4841501c3 0x9b400084af0972) (w 0x51c5c488c70e5a 0x3de06b856b0042 0x4142b380e10051 0x1edc22140e18b52)) (q (w 0x1f2c10b866d010a 0x175c1af80730dfe 0x19c418e831b01c2 0x1c9c394872501ee) (w 0x51c5c480010e22 0x231c01f851d0042 0x35c273856b04da 0x8bc4aa825a80e7)))) (q (q (q (w 0x27042b580130302 0x36c1cd83d300ae 0x413680d700e6 0x35e1338b2480e7) (w 0x1cc42b7800100e6 0x12e107804a81c3 0x9ac13080250e8a 0x1ccc00080210492)) (q (w 0x1d1434a804a81ef 0x1cc66687330002 0x4649404b8042 0x1cc4070873310f6) (w 0x2b2070c0010e22 0x843f8898f04d6 0x246c3f440ad81c2 0x38401087330096))) (q (q (w 0xb3406b404b815a 0x13206bc7310002 0x1ba4254808d13c6 0x841cc872d0da2) (w 0xfc3938725009b 0x3334005408d81ae 0x8402580d7011a 0x15c2005c0ad00e6)) (q (w 0x12e00087330666 0x1cc0a381d50ad6 0x1b4a005c0210016 0x175435c865b115e) (w 0x23604a80010e22 0x2b629c883307ad 0x12c056856b09cd 0x984010800b00e6))))) (q (q (q (q (w 0x2b40a384e6815b 0x25430040ad8016 0x1c8a04ec731013a 0x27a437440d78016) (w 0x3843df86f481c3 0x17c39485ad0c0a 0xae41c98147042e 0x27437f80010e22)) (q (w 0x1c9c05686d101ae 0x84039800b00da 0x1bfc03986d1049a 0x194399400b815a) (w 0x16e0a3802100b6 0xae437481490f69 0x1c4410b81470126 0x1bfc34a87290002))) (q (q (w 0x16e005802100b6 0x1bfc00383b90bd5 0x17e39880010e22 0x5d2026c3b90099) (w 0x1c9403a86070d16 0x840058093009a 0x17c396805b0e62 0x404a800b07ce)) (q (w 0x1cc401f87270042 0x136010872900b6 0x146202fc0210e51 0x13401087310016) (w 0x27b2026c05f00b6 0x1b04364859510ea 0x1ccc07b800113fe 0x2c02d8731009a)))) (q (q (q (w 0xbe44ba405f8042 0x1ab41a783dd07be 0x107c20e83991976 0x6b408b87110226) (w 0x41158059056a 0x1abc2fe87f50cae 0x49444282990a8a 0x23413080a10106)) (q (w 0x8401f8727004a 0x1cc4026805f0ba6 0x1902032c00b00b6 0x1c437852d1396) (w 0x1bfc02f803f011a 0x1cc403280010e22 0x194037802100b6 0x134012805f007e))) (q (q (w 0x19dc05b40078042 0xe6404285ad00c6 0x10dc0bd8136804b 0x19cc2e886610d0a) (w 0x9410e821f0b0e 0x1b44395885d0732 0xe6433887570636 0x960b480010e22)) (q (w 0x220c23d87250e52 0x9ac2b5853907ae 0x24c010803f0e4e 0x1360058007059a) (w 0x1343988bed0195 0x136003800b059a 0x1c943f487370049 0xf439387290e5a)))))) (q (q (q (q (q (w 0x13439980070126 0x2cca012c00b0042 0x940a387310ba6 0x4388804d0e66) (w 0x2cc439940258016 0x1c440a382cd0e62 0x1952026c0070002 0x1b4439588af12e2)) (q (w 0x1cdc396405b8726 0x4388805b00bf 0x1c01e87230e4e 0x16e005804d0126) (w 0x1ca439683090869 0x1cac234818f0326 0x199434586790bfa 0x28f435a86b70d5e))) (q (q (w 0xe8c03e87310246 0xf4393804b00b6 0x1c012804d0126 0x2c01080010e22) (w 0x4c0798054800f 0x9600380db07a6 0x1c44399809b01a1 0x1b443b80070002)) (q (w 0x54201ec021004a 0x1a143198a3f133a 0x1c941b589710caa 0xf42b588c7094a) (w 0x1c8c39588770e6e 0x139c04980010e22 0x94010806d0e4e 0x117400580070e5a)))) (q (q (q (w 0x15ac06c40018042 0x212439180950e62 0x9403680070002 0x9426f40018042) (w 0x600081470e62 0x232a003c97507c1 0x13c2005c0010956 0xcb40904021854e)) (q (w 0x1b8a012c0370662 0x4141403784b2 0x12e0ed878a807b 0x136147844d052d) (w 0xfc39389fd0e81 0x16e5e5804c80ab 0x235c0d4801701f5 0xf40e68512802f))) (q (q (w 0x113c05e802906f2 0x4b40b2844b0852 0x1cc201ec2d3048e 0xf7c2f386b90a82) (w 0x88c1548b570c56 0x27c14782991232 0x1c9c2ac88d7128a 0x11ec1698241007e)) (q (w 0x3fc14b403d807a 0xfc01e812b009a 0x90201ec2d3048e 0xf601e82d304ba) (w 0x5e46b80170689 0xfc00b812f00b5 0x16a400bc2d3007a 0x82c57986de807b))))) (q (q (q (q (w 0x401e80770eea 0x1341c38b54809b 0x2c4c124803d00ee 0xb4c01f83d103e2) (w 0x2201ec017004e 0xa3c14b843101a6 0x91c0af81f102c6 0xfc00b8023007a)) (q (w 0x42bc401785a6 0x2e14240870a807b 0x1114268404d8002 0x18e0d9870c80b7) (w 0x2d02032c4910199 0x2a84511856906b2 0xb5c26a8bc90aa6 0x24fa036c4970ada))) (q (q (w 0x1412037c9190aca 0x252424c82a9085e 0x1eac1d0857a80e7 0x1b7a03ac6471316) (w 0x2c84027809f067e 0x1ac438e870b0bd2 0x1aec2ca842d085e 0x1f6000847b0a7e)) (q (w 0x13c11680d31821 0x80410681fd15da 0x135403e808385b2 0x10bc039849b1292) (w 0xa42838471085a 0x1d0402e84a680fb 0x10dc1c988870262 0x198c2fc86470f32)))) (q (q (q (w 0x85c294869f0d3a 0x20c386824f0572 0xa403e87750e3e 0x1b426a803f0e4e) (w 0x1cc24d894908f6 0x141c238842d085e 0x2ac415407d8002 0x103c03e407b80f6)) (q (w 0x2524217842d00f6 0xd8440b845e80fb 0x24640f6840f0002 0x34c26a807d0ad2) (w 0x2524216842f1822 0x1c7453086de8107 0x12b2042c0010eea 0x1c7a046c693060e))) (q (q (w 0xe4c14c88e700c6 0x2341fd846101c6 0x310c0268115010a 0x1c9c0418cb1078a) (w 0x1ec24c847b007e 0x2524039842f085a 0x15a415b883300da 0x10b402784d500fa)) (q (w 0x2162027c949085e 0x7440a6821700ea 0x1c7c3b1870d071a 0x1fdc3cc85950a7e) (w 0x2fac34f869d0d52 0x1c2a03dc04d010a 0x1a84301871d1642 0x1ec05d8c350b1a))))))) (q (q (q (q (q (q (w 0x1ee000803f0e4e 0x1dd43a682850f79 0xe64031407d8002 0x1f442b871f0e9e) (w 0x1f62c285bc80c7 0x2584041c06b0636 0x1904084821f1286 0x1ad435785ad0582)) (q (w 0xa7c1cc858d11aa 0x1c743b0874d0a7e 0x8c40448c8b0eea 0x11ec039804f00c6) (w 0x401f872700da 0x1c7458886de809f 0x21600080638eea 0x13c0428b5510ae))) (q (q (w 0x109c039847b00da 0x1ce000845e809f 0xd041aa845f0a25 0xb540f68bff085a) (w 0x13c26a8427007e 0x2160008919004e 0x1c7437b89df1129 0xddc1a8408d8002)) (q (w 0x52432d87d70fb2 0x1b9c37e86a70926 0x1df429188d90e2e 0x764150808d0ff2) (w 0x2d44367408d8002 0x24e3508c6d0dc2 0x2464046854700c6 0x4042806d084e)))) (q (q (q (w 0x148c2a1877480c7 0x193c2f388190d72 0x4fc115824907c2 0x295c00d809f0076) (w 0xa64216832b0682 0x18c0d1828f08f2 0x2464013842f010a 0x1b426a803f0e4e)) (q (w 0xf8201dc001009e 0x27c2a1832b08e6 0x68c52b829908f2 0xfc393891900de) (w 0x216000872e80c7 0x90411480fd1771 0x10b410086151822 0x236217803f04ba))) (q (q (w 0x1fdc2ea877f0e25 0x234398825d10aa 0x2d92046c03f0e4e 0x1b3a04acbc11816) (w 0x1a9c32d8095115e 0x148434f87f70baa 0x5f4389409b810a 0x1a9c32d85d50136)) (q (w 0x1c9c290869f0fee 0x82204dc085007e 0x25403d85350372 0xe4c07787410bc6) (w 0x8cc323814f029a 0x1c3461a8217049e 0x1a743cc81690e3e 0x1fdc0b886a90b2a))))) (q (q (q (q (w 0xfc39385210d3e 0xec04284f3011a 0xee04d806d084e 0x1354036803f08a9) (w 0x68c48c407b8076 0x185403d83b712a6 0x1ee01d84d5085a 0x18c02a88510c9d)) (q (w 0x10440148a57013e 0x55c042806d081e 0x1ec26a804f0076 0x15652484aa8077) (w 0x2362031c0010ec2 0x1bc412b8aeb00ca 0x1d1c35086d900c6 0x18e00087610ec6))) (q (q (w 0x4fc19b80f91511 0x2c1423c842f03ea 0x2e02b878d0016 0x33840d5827f0459) (w 0xa640058093085e 0x2e000803f148e 0xc6c01983490285 0x95c08783dd07be)) (q (w 0x1f3c4b08a3f083a 0x1be420f83991286 0x1c9c031800b0e9e 0x1ecc2c8860b007e) (w 0x196c34e883d0d4a 0x148434f86630d4e 0xc6c02d88f68017 0x177c2f383de8067)))) (q (q (q (w 0x25841cc80351372 0xc3c422865880b7 0x167c4f88611083a 0xd2420e407b94fa) (w 0x12442c685ff0cae 0x24e15281c0811b 0x1ec21c8abd0fa1 0x167c3088a7d061e)) (q (w 0xf7c51f80a680f7 0x1fdc30586590baa 0xc6c4a186410c86 0x24c2cd85c700f6) (w 0x1ee1cc808d0f0a 0x1bdc03d842f0055 0xe8c00587750e9a 0x401f872700c6))) (q (q (w 0x1a7c066858c8017 0x18e290808d0057 0x1a8436a407b8732 0xcd41f1407b80f6) (w 0x21403d8b54811b 0xfc393806d0076 0xa64523873080f7 0x2c042807b0956)) (q (w 0xec02784d509e6 0x2e216806d084e 0x187c0d082f91329 0x17f42d98bc507ba) (w 0x1ad435784170c6e 0x107429282eb0a86 0x33c32b869f083e 0x27c4478404f8d42)))))) (q (q (q (q (q (w 0x13c031873480f7 0x18ac01f87270e62 0xec00580850ab2 0x169a005c46300da) (w 0x1f7a01dcaef03ca 0x422d404f849e 0x1b6000876080c7 0x1cfa049c0010dbd)) (q (w 0x43a640958002 0x27600083d88137 0x1dba050c0010ae5 0x438540a78002) (w 0x2b600087688157 0x1bda05bc0010aed 0x413840bb8002 0x32e00088ca817b))) (q (q (w 0x2b22066c0010cd1 0x43bb40d18002 0x35e000899e81a7 0x6aa06cc0010509) (w 0x2e0c05640018002 0x38643880a681b7 0x86a071c01b0d31 0xfc25940f38726)) (q (w 0x3de2b6897e807f 0x1c9a07cc3931121 0x101439340fb8676 0x41619e872681fb) (w 0x1c9a08ac4090e4d 0xce4393411787e6 0x48e1f787268243 0x1c9a059c0b30e4d)))) (q (q (q (w 0xfc4393412587ea 0x4a61f68726824f 0x1c9a095cc7d0e4d 0xf6c05f412d87d6) (w 0x4be1ed8340817f 0x30a004c3db0011 0xf6c1fe40c387b6 0x4fe1ed8418826b)) (q (w 0x151a0a1c56d057d 0x2ea0a3cb0f03ee 0x2ee3be80ab0496 0x52634f83170d39) (w 0x1d20a8c56d0c41 0x1d6119814d036a 0x10dc21c848b061d 0x5343d0860d00ea))) (q (q (w 0x1a743cc86630466 0xe4c4c586a90b2a 0x148c34f86470742 0x15fc0a5858a82b7) (w 0x52e18f86190c3a 0x1142c5868103b9 0xc7c0a5861d0c2e 0x2e2c427830b147e)) (q (w 0x1a9c32d86a50f66 0x233421a40458a46 0x52e25e860f0906 0x146c236827b07c5) (w 0xf7a0aec6750c16 0x18742df806b1372 0x57e1b783990642 0x39a0b0c4270d11))))) (q (q (q (q (w 0x10a412f8c6b171a 0x24ec39e40e78856 0x1d2c04586dc82c7 0x2774084815e82cb) (w 0x25844a1841f083a 0x97c0b28b810116 0x3341d380410cba 0x1a7c30587e50462)) (q (w 0x1a9c32d869d107a 0x18ac43c81630a42 0x2e6c21e842b0ab2 0x27c2066c4210eda) (w 0x4440868423124a 0x1b741cc8487090a 0x242086c7670e96 0x14ac353865b08fa))) (q (q (w 0x1a9c41e865b021a 0x7ec124852b0d3a 0x2e6c210887901ce 0x58421380cd0eda) (w 0x2b423e80a68123 0x109c2108091014f 0x1dac108409182c2 0x2b60a1856d01ee)) (q (w 0x11ec5d782d9014e 0x97c0b683d4819b 0x95c40a86db001e 0x1664412842b0de6) (w 0x274c4b0858100ba 0x1a743058591107a 0x14841cc869f0d4a 0x21e4246848b1702)))) (q (q (q (w 0x1c64066876d056e 0x109c0b0847d05a6 0xb64056872d0122 0x11ec0b08091175e) (w 0x174c0a88730801f 0x205437940918016 0x47a056c47d0db6 0x1b72066ccbb08fa)) (q (w 0x36e06d825908fa 0x3de5f6803d1065 0x2fc2ab82231821 0x11e4097801906b2) (w 0x216c12381f1156a 0x1394217842d0402 0x2e5c011802710f2 0x33420f402785b2))) (q (q (w 0x31b429586a70cb6 0xb645cb8147014e 0x246423d80f7004e 0x29a048c00f0122) (w 0x1a07bc6dd0d42 0x110c38d84650582 0x90c120814105a6 0x250c4b0831b00ba)) (q (w 0x97c30587b3107a 0x3dc34f86a50d3a 0xe6424284870a42 0x21e43b3874b0ebe) (w 0x3de0538091001e 0xb044e989c3000d 0x122c3ae87190636 0x182c1cc847d091a)))))))) (q (q (q (q (q (q (q (w 0xb4c1b5883d1286 0x258402e8241175e 0x21e434f869d107a 0x29c12f8521000f) (w 0x29c06d852a821b 0x249418d806081b7 0x3343ae86db01e2 0x11f4246848b015a)) (q (w 0x196c12e89611286 0x1a9c00387b3107a 0x43406d86a50d3a 0x29c07b8b810732) (w 0x1e007809110f2 0x90c04b81731101 0xef4020805d182e 0x1a743f2883d1142))) (q (q (w 0x25d2007c25f0d3e 0x182c32389fd043a 0x4b2030c60b09ee 0x3fc05f40a7937e) (w 0x1dc4d1809a815b 0x3f4014405d80ba 0x4ac0108077822a 0x49408b8429003a)) (q (w 0x2c12010cb030856 0x33cc114822d04ba 0x3361558ab5100a 0x8e011811b0be5) (w 0x36e14a837b0235 0xee3ee88090075 0x3c61ee89d7083d 0x4b207bc2c11785)))) (q (q (q (w 0x2db409640fd8166 0x10b4217812a821b 0x10bc2168080822b 0x146c13c83de8103) (w 0x198c02f84348237 0x21a02fc52b0d3e 0x214a043c83d0f32 0x54a08fc5590e8a)) (q (w 0x2e4042412b8562 0x4040f682e28173 0x554080c243030a 0xeb418883630876) (w 0x5540808afe8283 0x8e01180088203 0x1640a1c81b016d 0x92411485550aae))) (q (q (w 0x4040908ce082a7 0x1da053c225014e 0xc44100824302b2 0x288c05383b7071e) (w 0x2efc00881530556 0x29e09180b90492 0x62a090c1550c69 0x31b20aac01100c6)) (q (w 0x89c02c801d027a 0x924511878d0452 0x2a120b0c0850172 0x18c0aa818702b2) (w 0x92462440638022 0x56605c83bf00ae 0x98a0b1c2570df5 0x304403f809702e6))))) (q (q (q (q (w 0x4e41db831118d6 0xefc02b878d02b2 0x5841fb80b90492 0x27409083628273) (w 0x31b40b0812187ee 0x92405c80850272 0x50e0a1855482b3 0x6405c82ab09d2)) (q (w 0x4e4636816107ee 0x25b40314165810a 0x2dc2a88b57044a 0x21409c8c6d02a6) (w 0x5841fb82490172 0x1424286884c80c7 0x504670830506d2 0x2da2080c2250202))) (q (q (w 0x305405f414189b2 0xc44100843b1822 0x2df4080838f076e 0x54c05380630942) (w 0x21463683f70032 0x56400880b90492 0x4609c816102ca 0x552031c0b905ce)) (q (w 0x18c5cb821315f2 0x2edc00d80910eda 0x21409c8c6d0022 0x4840b082490172) (w 0x2140b0813918da 0x2008c2490172 0x249c61280cb00a2 0x6e21781d50a9a)))) (q (q (q (w 0x157a013c0271231 0x1a743ee87330e8a 0x1f7441c40638a4a 0x16c434e40918d3a) (w 0x11ec47480d0814f 0x44295869f0cc6 0x1a9a05cc557010a 0x2f0405fc52b0392)) (q (w 0x2e604280110172 0x6600813d0001 0x1a743ee82151739 0x44042896d0a4a) (w 0x249c06080008197 0x44065806307ee 0x2a92000c0b9010a 0x9406285890582))) (q (q (w 0x16c1ee83df065a 0x258465d80e90f06 0x8c4089841f0732 0x1a7441e869f0c16) (w 0x21429586a70cb6 0x29c39940258022 0x8ec004829080b7 0x89c18183cb16c2)) (q (w 0x48c060805119c2 0x25b434d83ab07f2 0x1f740d68123004a 0x249c000852b0d3a) (w 0x604280110172 0x5e415b855f1739 0x1a743ee800100b6 0x2e404289270a56)))))) (q (q (q (q (q (w 0x20ec3a840018022 0x5e404f82b70abe 0xe64128402581c6 0x1c3c3a887210df6) (w 0x1f7401287450abe 0x14ac34f869d0c16 0x300401180e2804b 0x1462af87328047)) (q (w 0x18a02dc69d0fba 0x945b283130046 0x402b878d0256 0x249c09180850022) (w 0x605c83f707f2 0x8e0428011017d 0x960bc8565075d 0x304404f883b0e49))) (q (q (w 0x289c55f8429011e 0x945ee842b00ae 0x1a7c34e860b0f32 0x48c04280110a56) (w 0x249c095878d07ee 0x2e4000802300ae 0x2d94183805e804b 0x45db8023004a)) (q (w 0x327a000c0850022 0x1a9c3ee865b0abe 0x6c3a285250d3a 0x75405b80850022) (w 0x200dc0b90002 0x2afc1da4025834a 0x50202fc3f7013a 0x2b42f9810b06fa)))) (q (q (q (w 0x10b40e282011822 0x9402f801b045a 0x249c21783f90246 0x40ea80b9016e) (w 0x2409781408037 0x67c07185f30312 0x15c3c68063170e 0x21400880b70036)) (q (w 0x7541fb83f90246 0x2605c89270002 0xd4200dc51b07c5 0x216400d8233028a) (w 0x11e41b5832b0dfe 0xd7c01482b7013e 0x18245c3835d01c6 0x4ac3c681ad0246))) (q (q (w 0x1e6434f860b00ae 0x14ac353865b0d3a 0x109c0428011093e 0x71409880090002) (w 0x2e449380231602 0x4ac3c6842717ba 0x14ac34e879900ae 0x2e400089270046)) (q (w 0x2c0a000c0850022 0x242409640098286 0xe841cf85868037 0x17443098a0f07ba) (w 0x9621b8435026e 0x1b7202fc2b902b5 0xae438840638d42 0x2e8c03b408f8dfe))))) (q (q (q (q (w 0x29e08e8a08813b 0x1aac38780a90e41 0x44292869d0fba 0x2141a382ab0532) (w 0x262054c0011446 0x1c3c3908751042e 0x2f0400880a9101a 0x288c1fb8023010a)) (q (w 0x26600082ab0e8a 0x16a407f84d9149d 0x12741fb80fb025a 0x9140b980128153) (w 0x2c8c2d48923012e 0xaac1db801b00fe 0xfdc5e080570566 0x97c1df80011446))) (q (q (w 0x1d42009c0230132 0x6e15b8861192a 0x97c155801300b6 0x149434e883d0fba) (w 0xfdc0118bc10132 0x4404280011446 0x2a400d80508027 0x20f400981d5016e)) (q (w 0x97c292869d0fba 0xac415580110132 0xfdc04280231782 0x1ba2009c0011446) (w 0x344183857d1612 0x14ac34f866300ae 0x165439689891782 0x4c5db852b0d52)))) (q (q (q (w 0x21451183f70046 0x23c00880010532 0xeda009c0010556 0x4c1df81310f76) (w 0x15c295869f0cc6 0x451183f70046 0x4b2000c011010a 0x13e2008c0fb022a)) (q (w 0x198c0a58adf0212 0x1654353865b0d3e 0x20f41dd831b0d52 0x1d92009c5250d3a) (w 0x33cc50b401b8276 0x151c066402398f2 0x16e1c9896680a3 0x1fe548868109f9))) (q (q (w 0x1a8a047c24f0f91 0x25e00082b700a2 0xbc204cc353114d 0x22054c2f3036e) (w 0xec2cd40098556 0xaac2a9403b890e 0x10ac0578022815b 0x241b3801d07ca)) (q (w 0x2b400082e10556 0x2442904009816e 0x2312004c0090e66 0x214399800915ba) (w 0x26744ea859a8013 0x24600087228047 0x2a8409281171679 0x27f416d888e815f))))))) (q (q (q (q (q (q (w 0x2bc577889d0782 0x12fc290869f0c16 0x1cb400480b70e66 0x231439940098122) (w 0x2604287950012 0xaac40d80b3142d 0x10da010c42b0042 0x332057c487036a)) (q (w 0x1c4c15b80b381ce 0x1a743ee889d0abe 0x148400088b90e02 0x24040888370816f) (w 0x191c4b38035806a 0x131c3c389a30173 0x7944208aef0eb6 0x1a7441e87dd0ab6))) (q (q (w 0x1a9c32d869f0fca 0x148434e87dd126a 0x2fe00484f30002 0x2fc00480210d55) (w 0x86290869d0fba 0x259c01d864b0b35 0x2cc373871517b2 0x2bbc15b84c91736)) (q (w 0x198c000855f0ab6 0x267434e87dd113a 0x1a7c3f286a70cb6 0x2bbc06f84ce8077) (w 0x1d243ee855b03ca 0x10f400484f30076 0xadc04e403b8d3a 0x1a743ee803b0abe)))) (q (q (q (w 0x8629080b70042 0xee39d88ed0e71 0x27629087a70d39 0x1d1c0d383910171) (w 0x2bbc0f2883d0fca 0x1f742ad84c71266 0x8c42af82b700a2 0x196c34e87dd0d3e)) (q (w 0xd432340518d4e 0xe440cd896715de 0x1f94118874919ce 0x1a9c32d883d0d3e) (w 0x27fc028875d15b6 0x24279803b013a 0x1a743ee80210002 0x14404b855e806b))) (q (q (w 0x13cc01d809d13fe 0x1f7401080010012 0x8629080350d3a 0x1ce438980b30e01) (w 0x22742af82b70002 0x1a743ee89331082 0x1a9c32d8c82806b 0x18a401a80f30077)) (q (w 0x242798823098e 0x1f742ad869f0c16 0x2a9c59640358d3a 0x401a873b0726) (w 0x84577800909e6 0x86290869d0fba 0x182c1d3839d13f9 0x860108732806b))))) (q (q (q (q (w 0x212028c14700ed 0x18bc1c540218042 0x1c040278712812f 0xe4c3f28034809f) (w 0x1a7c477841e806b 0x2bbc2e480350cae 0x8204ec55f09a6 0x45c63a40b3884e)) (q (w 0xaac5818295024a 0x1e205bc497022a 0x2dc08f40798a36 0x125205cc0090042) (w 0x19ec42c8ad1061a 0x216205fc9930b9e 0xbc2060ca090cfa 0x302062c10f053a))) (q (q (w 0x53406280bf12ce 0x1c840e880f50fde 0x2cc3b280b70e8a 0x1aa43f287990b2a) (w 0x93c294869f0d3a 0x14f405c87430e1e 0x118c00484f30002 0x49407e40b98042)) (q (w 0x67c014801d020a 0x2dd4148829505a2 0x45c008402988de 0x3104014c1150052) (w 0x1ccc01080b910a6 0x3b403481968173 0x160c2e585db0192 0x1f4c0a7899d029a)))) (q (q (q (w 0x17e432d859501ea 0x1b241ca83970bde 0x23d436186c10d8e 0x404a84630abe) (w 0x1b406c80ab01a6 0x8405b87110166 0x1a605c87330012 0x288c5e681250d65)) (q (w 0x43436040b3892e 0x3ec2ab82990abe 0x92405d80b3022e 0x125c05b871100d2) (w 0x34c39980090042 0xf0a034c0b90156 0x24c486805d04be 0x2f3409288af003a))) (q (q (w 0x404a84971446 0x1b1c32d86c30c86 0xa438882bd0abe 0x240108069084e) (w 0x1aa02ec0b90e66 0x874041406b80fa 0xe443ac83bd043e 0x1b404a809b01ae)) (q (w 0x1f62af86c30c86 0x226425d809300a2 0x17408b85570532 0x42af86c90b2a) (w 0x1c4415e8231092e 0x1a421387330052 0x14605c80090042 0x31fc211811100f9)))))) (q (q (q (q (q (w 0xc6c00286310716 0x1d6441f821f043a 0x25404d80d70722 0x1b1c32d86c300da) (w 0x902036c2bd0abe 0x4b403b8b2317fe 0xd1c08b80fb00da 0x144124805d0032)) (q (w 0x125c2798001084e 0xa438882310e66 0x2e4004802100d2 0x2224553801a8033) (w 0x6400084270f2a 0x7bc09a40298042 0x2c1414a852f01aa 0x1b8c0208a6317ea))) (q (q (w 0xe4c350824f0a4e 0x2c0c01487430e1e 0x8424b80010556 0x157a014c0190012) (w 0x1d1439086fd1026 0xb414940298052 0xe4c07c83a7006a 0x1b0c2f786370d82)) (q (w 0x1041248228805b 0xb9407283a7005a 0x22bc04f880506f6 0x18dc305865b07be) (w 0xaac36186c10d8e 0x2ac38883931082 0xa4399809501a6 0x2cb2014c0190002)))) (q (q (q (w 0x22241c98aa703ce 0x13cc292869d0fba 0x109c382402d88c6 0x9cc027824f154e) (w 0x2aa016c733005a 0xb439980950072 0x2401080010052 0x227404e40298032)) (q (w 0xa6c369402d965a 0x201404f86a11076 0x157c44e82b70e26 0x1a743ee869f0c16) (w 0xd41c9802c806b 0x149434e87dd15de 0x8423184f30002 0xb601480190012))) (q (q (w 0x3c201ac0350a41 0x27417484cf06ea 0x2bbc2af81e50ab6 0x18941ce40398726) (w 0x27f451f841d05f2 0x1b5c1d383a507ba 0x1b1c31b860b0cb6 0xe4c01c86c30d82)) (q (w 0x13cc00080351922 0x6401084630012 0x26399802d0052 0x22bc02088290125) (w 0x1eb43198655074e 0xe4c39980290556 0x640008009012a 0x1242dc86268053))))) (q (q (q (q (w 0xc2c017836d066a 0x259c4fe83dd115e 0x182c32d83a7074a 0x1b0436380f90c6e) (w 0x1c4444e81ff0d86 0x1ccc01084630052 0x400480950726 0xc2c68a40098032)) (q (w 0x1a34532865b074a 0x2e2c34f86a70fca 0x38429483930033 0x2e2a010c73d0e12) (w 0xaac531877b0082 0x840488ad50262 0xa6000800910f2 0xb625a8a3f0b55))) (q (q (w 0xa437e80b1064a 0x198c34e847d0f3a 0x1a9c32d86a50d16 0x148434f80910726) (w 0x400488790042 0x188c03c86468053 0x36c04f83e3066a 0x213c1b28a630616)) (q (w 0x1c641e082ab0082 0x196c30580290e0e 0x24402d83930d4e 0x84290869f0fca) (w 0xa6000800910f2 0x258c10f85830059 0x213c185836508fa 0x19bc383402f8726)))) (q (q (q (w 0xe4c01482c1005e 0x1a94345869f0122 0x1484353865b0d3a 0x400488790042) (w 0x1b4c27087348043 0x15b443c826902ae 0xe12014c0010012 0x1d4077846703c6)) (q (w 0x2bc42c834b10c6 0x1a743cc86750cc6 0x191c1d086a90b2a 0xbe12785250d3e) (w 0x167c14c840d01dd 0xbc23d84850aa6 0x85c0628647015e 0xa43898bf7011e))) (q (q (w 0x17e43cc883d0b2a 0x1a7c34e86a90cc6 0x4380824f0a4a 0x21e42b684f30ab2) (w 0x35406d40298012 0xaac056881b183a 0x93c00c402f96fa 0x661c986fd0a52)) (q (w 0x574197805b0075 0xc2c10e85830c5a 0x1f94323821f074a 0xbb201ac8790726) (w 0x196c10f8487133a 0x1a9c32380350582 0x64290869f0d3a 0x2443c839309e6))))))))) (q (q (q (q (q (q (q (w 0x15b4017872b0052 0x33200cc0090042 0x415582d3007e 0x1426b40218012) (w 0x87c0ae832d0662 0x1a7443c89630582 0x148434f86630f3a 0x5ec08c8024800b)) (q (w 0x1ce425888a90f46 0x1ecc002862b0eda 0x1a94331860b0d16 0x1cf438985210d3e) (w 0x1c43c85590e76 0x47401885a0800b 0x10dc05883c1005a 0x12dc01d40258e36))) (q (q (w 0x18a43c4819108d2 0xcc419780f70afe 0xb0410f8a3f02ba 0x1a740038231004a) (w 0x1a9434586750cc6 0x1f9402d86a70cb6 0x21e41c9869f0c8e 0x1639580050a42)) (q (w 0x258451f833100d5 0xb0432d83dd043e 0x1a9c3058647107a 0x1484350869f0d3a) (w 0x21e439d87130e6a 0x15640a8862b0462 0xbba003c0010012 0x16dc0ef804904b2)))) (q (q (q (w 0x161424381490f12 0x28c13b832f0afe 0x87c030830b018e 0xe9c1ef83dd0236) (w 0xb042ca805b074a 0x1aa43f2860b0c8e 0x1c44290869f0d3a 0x15640a8862b10f2)) (q (w 0x1400380090002 0x6401080010012 0x4c02540058e56 0x258403384270e72) (w 0x1cf443c8735148a 0x1a943d98701049e 0x2c290869d107a 0x4e037880a800f))) (q (q (w 0x14155860906be 0x18ac00340198012 0x142ac80010032 0xf2401140078012) (w 0x1d1c1b2848d1286 0x13d404b40198ebe 0x21c02487d90b6e 0x10744ce87cf1376)) (q (w 0x20f41c984e11286 0x114466843e8047 0x64011874b06ca 0xe9c02d883d086e) (w 0x661c983a50616 0x26744dd88ff1a11 0x1c24381870506ca 0x4c412484270032))))) (q (q (q (q (w 0xc2c0208a630452 0x16c1d283a7147e 0x1f943d9883d0cb6 0x1a9434e86a70cc6) (w 0xe4c15585210d3e 0x24002800b10f2 0x18241af8013000e 0x1e00480050556)) (q (w 0x85c02f84270e71 0x1cf43808713049e 0x232009c00b10f2 0x1e42e58623073a) (w 0x16c3058647042e 0x1f941d2830b074e 0x1c6a00cc3650726 0x28fc23180190366))) (q (q (w 0x148434f86a70cb6 0x2443c83930016 0x1400080130dfe 0x40a003c0070012) (w 0xf74052838905f6 0xb044a1883b083a 0xd9441e862b0e6a 0x14c35086d28027)) (q (w 0x109c013854b0f22 0x182c32d80131066 0x148434f869d0d4e 0x1564000873d0e26) (w 0x14005846310f2 0x600380210012 0x18c20f8107001d 0x4e353865b0e96)))) (q (q (q (w 0x258420e808b02bd 0x1b3a00cc7471286 0x107c0458107001e 0x196c34e883d0e2a) (w 0x1a7c3f283a70d4e 0x267403f400f8726 0x191c10f857f097a 0x182c51f80191786)) (q (w 0xc2c1d3805b107a 0xb041b287e5074a 0x109c009800f0726 0x1a2c01082310b52) (w 0x1a9c32d869d0d4a 0x2c00385210d3e 0x2443c8393000a 0x30c1d8400f8002))) (q (q (w 0x97457685f114e2 0x1e44114822d00a6 0x9c2a58549093e 0x1040078833084e) (w 0x148434f87e5074e 0x1443c80010726 0x21400380210012 0x161c9894a8003)) (q (w 0xc8a003c0cf0d3d 0x1a7441e87dd15c2 0x6f405340098a4a 0x1482007cad1086a) (w 0x7942674007800e 0xe642ad880915c2 0x10da009c83d0fba 0x6624985410376)))))) (q (q (q (q (q (w 0x2a2010c7a506b5 0x3ac1638c730b46 0x6435485950042 0x1a7c52586630fee) (w 0x1f7435287b303c2 0x5a400cc5230d3a 0x4609480108043 0xdca011c49111b1)) (q (w 0x439840258926 0xa60008778804f 0xf2016c0010dc1 0x4050402f8002) (w 0xd60008c2e8063 0x186a01cc0010f81 0x42ae403b8002 0xfe00084e2807b))) (q (q (w 0x5a020c0010f25 0x8d440540018002 0xd4429f4017805e 0x1a943d981e10996) (w 0x1a9c32d869d0fba 0x1a7c3fb853f0926 0x11600386d2805f 0x1482004c3910011)) (q (w 0x1fdc6448c59005e 0x214a017c5210d3e 0xa60178029006a 0x148434f8427186d) (w 0xfa014c029004e 0x30dc013402f84b2 0xa400585210d3e 0x1fdc59280268053)))) (q (q (q (w 0xa601485210d3e 0x45414882b710a5 0xc5401aca490052 0x174c51d40498e66) (w 0xdec40882908097 0x13e01481151492 0x1e32024c049004d 0x1c39140519492)) (q (w 0x12402a8089000f 0xd41e74049804e 0x1563cf88d880a7 0x213a02dc2a506b5) (w 0x5bc21981331326 0x29cc012859b0b32 0x1d0c01e8a290ff6 0x10bc02540238046))) (q (q (w 0x97c3c6865d0532 0xde42e1402580ae 0x2afc5ab80ff082a 0x2f0406889e5025a) (w 0xf603980570062 0xf3c00e811501c5 0xf2025c1270252 0x943be804b00aa)) (q (w 0x15c290869f0fee 0x8a012c0290092 0x14c04486fb02c6 0x1a942c886a70cb6) (w 0x94290869f0fee 0x62423540238092 0x2c1414787db0a5e 0xa43fd82991602))))) (q (q (q (q (w 0x1cc028877d0062 0x109c1e740258092 0x148434f87f7004a 0x1e0448023000e) (w 0x8e39c8aef00b5 0xc52003c007004d 0x5fc01380070016 0x1d7c24985d8800f)) (q (w 0x1e0038026804b 0xa4402c812719fd 0x4408a82a9003a 0x760148007184a) (w 0x1d7c689802f0031 0x174c0b48007003a 0x90430a8530803b 0x10bc038842d0102))) (q (q (w 0x6464f402784ba 0x1a9c32d8169000e 0xa4013801b0a46 0x148c34e87dd0ba6) (w 0x3c308830e8037 0x1a0c0198c730b3e 0x124413787d1116a 0x843a883990926)) (q (w 0x174c23183a302d2 0x6c34f86630fee 0x1a943d9869d107a 0x1d92007c01d0a46) (w 0x6c00787470026 0x174c23185230d3a 0x9c026400f803a 0x1b52009c0070052)))) (q (q (q (w 0x4c24882590f02 0x742e98007001e 0x4e12c8018801f 0x5e014800b002d) (w 0x5c3a5802b0a41 0x3c43c800b0922 0x3e42b84890ba6 0x454027846f00ed)) (q (w 0x1a8402240198052 0x4c39c401b800e 0x3c00d40138e86 0x4c36940198032) (w 0x1f3c03d4013800e 0xdc0238a2912ce 0x18ac3b286e30ea2 0x20f43fb87e5006a))) (q (q (w 0x4c353865b0d3a 0x64290869f09e6 0x6e0b4800f000e 0xc31385cd003d) (w 0xd4c06e80150b12 0xa8c1d2853f0086 0x297c2a1804514e6 0x1f940148273000a)) (q (w 0x148434f860b0fee 0x13cc009801b000e 0x3c00c846302d2 0x2426080248007) (w 0x6fc5778809058a 0x14fc5238d130132 0x1a743ee86a50f66 0x1fdc3f28a410722))))))) (q (q (q (q (w 0xbc01c85210d3e 0x1c00c80030076 0x9f2001c315001e 0x1600780030016) (w 0x17341ee82f9003d 0xd4c00a85890c4e 0x1fdc3058a5f0a7e 0x1a7c15282a30fca)) (q (w 0x9cc2908a47109e 0x14004c3930052 0xc54001887908c6 0xaa41bd80768007) (w 0x4fa002c011022a 0x1364039850f06f2 0x304400680b51292 0x10bc038842d19c2))) (q (q (w 0x160188029000a 0x31b43fd82990101 0x140018007017a 0x2c140eb40058006) (w 0x4408a82a9052a 0x23640328112801b 0x31b429186a70cb6 0x140068003000e)) (q (w 0x1b8a002c0290006 0x1c01a86fb0c76 0x8c3a1400d8006 0x23643fd81bf0012) (w 0x1a743d987dd001a 0x31b4291869f0d4a 0x142318003000e 0x1c457803e800b)))) (q (q (q (w 0x1429086a70cb6 0x1c63688d8800b 0x1600285d30006 0x174c000825311b1) (w 0x1c014800b0003 0x1d2a004c0050006 0x21e424884890056 0x1400b85210012)) (q (w 0xc0038c6d11b2 0xc00380290002 0x1fdc1e78427000a 0x102000c5210d3e) (w 0x96429186a70cb6 0x2140008007005a 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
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
  have u47 := (R u111 Z2382 111)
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
  have good : Claims4 f s2440986 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u32 Z1172 32),(R Z2379 u112 112),Z3614⟩,⟨(R Z521 u67 67),(R Z1451 u61 61),Z2757,Z3823⟩,⟨(R u71 Z729 71),(R u113 (R u65 Z1676 65) 113),Z2894,Z4066⟩,⟨Z993,(R u111 (R u71 Z2004 71) 111),Z3320,Z993⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1237 u26 26),(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64),Z3663⟩,⟨Z590,Z1490,Z2793,Z3860⟩,⟨(R u1 Z806 1),(R (R Z1769 u3 3) u36 36),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4089⟩,⟨Z1041,(R u57 Z2083 57),Z3376,Z1041⟩⟩,⟨⟨Z421,(R (R Z1371 u89 89) u123 123),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3718⟩,⟨(R Z631 u69 69),(R u32 Z1540 32),Z2815,Z3882⟩,⟨Z898,(R Z1900 u69 69),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4121⟩,⟨Z1079,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3433,Z1079⟩⟩,⟨⟨Z478,(R u90 Z1405 90),(R (R Z2699 u100 100) u114 114),Z3775⟩,⟨(R u70 Z679 70),(R Z1583 u96 96),Z2841,Z4030⟩,⟨Z939,(R u70 Z1947 70),(R (R (R Z3236 u47 47) u59 59) u64 64),Z4155⟩,⟨(R u7 Z1127 7),(R (R (R Z2300 u46 46) u47 47) u61 61),Z3540,(R u7 Z1127 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1186 u8 8),(R u111 Z2421 111),Z3619⟩,⟨Z527,Z1457,(R u50 Z2764 50),Z3828⟩,⟨(R u48 (R u32 Z749 32) 48),Z1698,Z2902,Z4073⟩,⟨Z1002,(R u48 Z2025 48),Z3327,Z1002⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u90 (R Z1318 u89 89) 90) u122 122),(R u121 (R u113 Z2528 113) 121),Z3689⟩,⟨(R Z602 u5 5),(R u90 Z1513 90),(R Z2802 u114 114),Z3864⟩,⟨(R u113 (R u65 Z828 65) 113),(R (R Z1795 u67 67) u100 100),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),(R (R Z4107 u36 36) u100 100)⟩,⟨(R Z1053 u69 69),Z2154,Z3384,(R Z1053 u69 69)⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),Z1375,(R u113 Z2623 113),Z3724⟩,⟨(R u6 Z641 6),Z1547,Z2821,Z3886⟩,⟨Z907,(R u6 Z1909 6),Z3198,Z4127⟩,⟨(R u70 Z1093 70),(R u111 Z2214 111),Z3443,(R u70 Z1093 70)⟩⟩,⟨⟨Z493,(R u90 Z1415 90),(R (R Z2722 u49 49) u61 61),Z3782⟩,⟨(R u7 Z691 7),(R u32 Z1593 32),Z2853,(R (R Z4036 u36 36) u100 100)⟩,⟨Z951,Z1952,(R (R Z3259 u123 123) u125 125),Z4159⟩,⟨(R u71 Z1139 71),(R u111 Z2317 111),Z3559,(R u71 Z1139 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R Z1210 u72 72) u96 96),(R u111 Z2427 111),Z3635⟩,⟨Z557,(R (R Z1477 u89 89) u125 125),(R u50 Z2770 50),Z3835⟩,⟨(R u48 (R u32 Z758 32) 48),Z1724,Z2907,(R (R Z4078 u36 36) u100 100)⟩,⟨Z1019,(R u57 Z2067 57),Z3335,Z1019⟩⟩,⟨⟨(R u1 Z376 1),Z1322,(R (R u113 Z2537 113) u114 114),Z3696⟩,⟨Z613,(R u90 Z1525 90),Z2807,Z3874⟩,⟨Z845,Z1869,Z3097,(R (R Z4111 u36 36) u100 100)⟩,⟨(R u6 Z1063 6),(R (R Z2164 u105 105) u122 122),Z3390,(R u6 Z1063 6)⟩⟩,⟨⟨(R u90 Z457 90),Z1384,(R Z2645 u123 123),Z3739⟩,⟨(R u70 Z664 70),Z1572,Z2830,(R (R Z4020 u36 36) u100 100)⟩,⟨(R Z919 u3 3),(R u6 Z1921 6),(R (R Z3205 u122 122) u125 125),Z4131⟩,⟨(R u70 Z1100 70),Z2259,Z3495,(R u70 Z1100 70)⟩⟩,⟨⟨Z504,(R Z1426 u96 96),(R u113 Z2733 113),Z3789⟩,⟨(R u7 Z703 7),(R (R u32 Z1610 32) u64 64),Z2857,Z4042⟩,⟨Z978,(R u7 Z1968 7),Z3301,Z4163⟩,⟨(R u71 Z1148 71),Z2362,Z3577,(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z1231 57),(R (R u111 Z2432 111) u112 112),Z3644⟩,⟨Z577,Z1481,Z2782,Z3841⟩,⟨(R u1 Z795 1),Z1746,Z2911,Z4085⟩,⟨Z1032,(R u57 Z2076 57),Z3352,Z1032⟩⟩,⟨⟨(R u65 Z396 65),Z1353,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3712⟩,⟨Z625,(R u32 Z1535 32),Z2811,Z3878⟩,⟨(R u90 Z873 90),Z1883,(R (R Z3101 u122 122) u123 123),Z4117⟩,⟨(R u6 Z1073 6),Z2170,Z3420,(R u6 Z1073 6)⟩⟩,⟨⟨(R u90 Z466 90),(R u32 Z1394 32),Z2691,Z3760⟩,⟨(R u70 Z673 70),Z1578,Z2836,Z4026⟩,⟨Z929,(R u70 Z1940 70),Z3211,Z4138⟩,⟨Z1110,(R (R Z2274 u100 100) u112 112),Z3519,Z1110⟩⟩,⟨⟨Z512,Z1440,(R Z2750 u125 125),Z3806⟩,⟨(R u111 (R u71 Z721 71) 111),(R u1 Z1647 1),Z2869,Z4046⟩,⟨Z984,(R u111 (R u71 Z1993 71) 111),(R (R Z3316 u96 96) u112 112),Z4167⟩,⟨(R u71 Z1155 71),Z2374,Z3591,(R u71 Z1155 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u32 Z1174 32),(R Z2381 u112 112),Z3615⟩,⟨(R Z522 u67 67),(R Z1452 u61 61),(R u50 Z2758 50),Z3824⟩,⟨(R u111 (R u71 Z730 71) 111),(R u113 (R u65 Z1682 65) 113),Z2896,Z4067⟩,⟨Z995,Z2011,Z3321,Z995⟩⟩,⟨⟨(R u71 Z311 71),(R u90 Z1307 90),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3665⟩,⟨Z596,(R u32 Z1496 32),Z2794,Z3861⟩,⟨(R u1 Z809 1),Z1786,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R (R Z4102 u36 36) u100 100)⟩,⟨Z1045,Z2117,Z3378,Z1045⟩⟩,⟨⟨Z425,(R (R Z1372 u89 89) u123 123),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3719⟩,⟨(R Z632 u69 69),(R u32 Z1541 32),Z2817,Z3883⟩,⟨Z902,(R Z1901 u69 69),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z4122⟩,⟨(R u70 Z1086 70),(R u111 Z2201 111),Z3434,(R u70 Z1086 70)⟩⟩,⟨⟨Z481,Z1409,Z2700,Z3776⟩,⟨Z682,(R Z1584 u96 96),Z2846,Z4031⟩,⟨Z942,(R u70 Z1949 70),(R u111 Z3245 111),Z4156⟩,⟨(R u7 Z1129 7),(R (R Z2301 u46 46) u61 61),Z3547,(R u7 Z1129 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1193,(R u111 Z2422 111),Z3620⟩,⟨Z528,Z1462,(R u50 Z2765 50),Z3829⟩,⟨(R u32 Z751 32),(R u50 Z1701 50),Z2903,Z4074⟩,⟨Z1003,(R (R Z2034 u8 8) u36 36),Z3328,Z1003⟩⟩,⟨⟨Z368,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u121 (R u113 Z2529 113) 121),Z3690⟩,⟨Z607,(R u90 Z1514 90),(R Z2804 u114 114),Z3866⟩,⟨(R u65 Z830 65),Z1852,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R (R Z4108 u36 36) u100 100)⟩,⟨(R Z1055 u69 69),Z2156,Z3385,(R Z1055 u69 69)⟩⟩,⟨⟨(R u90 Z450 90),(R u32 Z1380 32),(R u113 Z2624 113),Z3733⟩,⟨(R u6 Z644 6),Z1549,Z2823,Z4015⟩,⟨Z911,(R u6 Z1912 6),Z3199,Z4128⟩,⟨(R u70 Z1095 70),(R (R Z2220 u105 105) u123 123),Z3445,(R u70 Z1095 70)⟩⟩,⟨⟨(R Z495 u3 3),(R u90 Z1416 90),(R Z2724 u61 61),Z3784⟩,⟨(R u7 Z694 7),(R u32 Z1599 32),Z2854,Z4037⟩,⟨(R Z973 u52 52),Z1958,Z3291,Z4160⟩,⟨(R u71 Z1142 71),(R (R Z2327 u105 105) u125 125),Z3572,(R u71 Z1142 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R Z1213 u72 72) u96 96),(R (R u111 Z2429 111) u112 112),Z3639⟩,⟨Z562,(R Z1478 u125 125),(R u50 Z2771 50),Z3837⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R Z1742 u66 66) u100 100) u114 114),Z2908,Z4079⟩,⟨Z1022,(R u57 Z2070 57),Z3337,Z1022⟩⟩,⟨⟨(R u1 Z379 1),(R Z1344 u59 59),(R u50 Z2560 50),Z3707⟩,⟨Z616,(R u90 Z1526 90),Z2808,Z3875⟩,⟨(R u50 Z849 50),(R Z1874 u5 5),Z3098,(R (R Z4112 u36 36) u100 100)⟩,⟨(R u6 Z1067 6),(R (R Z2166 u105 105) u122 122),Z3412,(R u6 Z1067 6)⟩⟩,⟨⟨(R u90 Z459 90),Z1385,Z2678,Z3756⟩,⟨(R u70 Z667 70),Z1573,Z2831,Z4021⟩,⟨Z925,(R u6 Z1924 6),(R (R Z3206 u122 122) u125 125),Z4134⟩,⟨(R u70 Z1102 70),Z2265,Z3498,(R u70 Z1102 70)⟩⟩,⟨⟨Z506,Z1428,Z2736,Z3801⟩,⟨(R u71 Z714 71),(R (R u32 Z1612 32) u64 64),Z2859,Z4043⟩,⟨Z980,(R u7 Z1971 7),(R (R Z3313 u96 96) u112 112),Z4164⟩,⟨(R u71 Z1150 71),Z2363,Z3578,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z1232 57),(R (R u111 Z2433 111) u112 112),Z3645⟩,⟨Z578,(R u32 Z1483 32),Z2783,Z3854⟩,⟨(R u1 Z798 1),Z1760,(R u57 Z2928 57),Z4086⟩,⟨Z1034,(R u57 Z2078 57),Z3372,Z1034⟩⟩,⟨⟨(R u65 Z399 65),Z1354,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3713⟩,⟨(R Z627 u69 69),(R u32 Z1536 32),Z2812,Z3879⟩,⟨(R u90 Z876 90),Z1886,(R (R Z3102 u122 122) u123 123),Z4118⟩,⟨(R u6 Z1074 6),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3424,(R u6 Z1074 6)⟩⟩,⟨⟨(R Z469 u66 66),Z1395,(R (R Z2694 u100 100) u114 114),Z3762⟩,⟨(R u70 Z674 70),Z1579,Z2837,Z4027⟩,⟨Z931,(R u70 Z1941 70),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z4139⟩,⟨(R u7 Z1113 7),Z2276,Z3521,(R u7 Z1113 7)⟩⟩,⟨⟨Z513,Z1445,Z2753,Z3810⟩,⟨(R u71 Z723 71),(R u1 Z1653 1),(R (R Z2880 u52 52) u64 64),Z4047⟩,⟨Z986,(R u71 Z1994 71),Z3317,Z986⟩,⟨(R u71 Z1156 71),(R Z2376 u112 112),Z3593,(R u71 Z1156 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u32 Z1178 32),(R u111 Z2419 111),Z3616⟩,⟨(R Z525 u67 67),(R Z1454 u61 61),(R u50 Z2759 50),Z3826⟩,⟨(R u111 (R u71 Z732 71) 111),(R u113 (R u65 Z1685 65) 113),Z2897,Z4071⟩,⟨Z998,(R u48 Z2013 48),Z3323,Z998⟩⟩,⟨⟨(R u71 Z312 71),(R u90 Z1312 90),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3666⟩,⟨Z599,(R u32 Z1497 32),(R Z2800 u114 114),Z3862⟩,⟨(R u65 Z821 65),Z1789,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R Z4103 u36 36) u100 100)⟩,⟨Z1048,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3380,Z1048⟩⟩,⟨⟨Z428,(R Z1373 u123 123),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3721⟩,⟨(R u6 Z635 6),(R u32 Z1543 32),Z2819,Z3884⟩,⟨Z903,(R Z1904 u69 69),(R (R (R Z3183 u46 46) u58 58) u61 61),Z4123⟩,⟨(R u70 Z1089 70),(R u111 Z2203 111),Z3439,(R u70 Z1089 70)⟩⟩,⟨⟨Z484,Z1410,Z2703,Z3778⟩,⟨Z686,(R Z1585 u96 96),Z2847,Z4033⟩,⟨(R Z947 u67 67),(R u70 Z1950 70),(R u111 Z3247 111),Z4157⟩,⟨(R u7 Z1130 7),(R u111 Z2304 111),Z3550,(R u7 Z1130 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1196,(R u111 Z2424 111),Z3632⟩,⟨(R Z550 u44 44),Z1468,(R u50 Z2766 50),Z3830⟩,⟨(R u48 Z752 48),(R u50 Z1710 50),Z2905,Z4075⟩,⟨Z1004,(R (R (R Z2059 u72 72) u100 100) u112 112),Z3331,Z1004⟩⟩,⟨⟨(R u1 Z370 1),(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u121 (R u113 Z2531 113) 121),Z3691⟩,⟨Z610,Z1516,(R Z2805 u114 114),Z3868⟩,⟨(R u113 (R u65 Z834 65) 113),Z1860,Z3095,(R (R Z4109 u36 36) u100 100)⟩,⟨Z1057,Z2158,Z3386,Z1057⟩⟩,⟨⟨Z451,(R u32 Z1381 32),Z2627,Z3735⟩,⟨(R u6 Z647 6),Z1550,Z2824,Z4017⟩,⟨Z913,(R u6 Z1915 6),Z3200,Z4129⟩,⟨(R u70 Z1097 70),Z2252,Z3446,(R u70 Z1097 70)⟩⟩,⟨⟨Z501,(R u90 Z1417 90),(R (R Z2725 u49 49) u61 61),Z3786⟩,⟨(R u7 Z697 7),(R u32 Z1601 32),Z2855,Z4038⟩,⟨(R Z976 u52 52),(R u7 Z1962 7),Z3292,Z4161⟩,⟨(R u71 Z1144 71),Z2360,Z3574,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z1215 u72 72) u96 96),(R (R u111 Z2430 111) u112 112),Z3641⟩,⟨Z563,(R (R Z1479 u89 89) u125 125),Z2777,Z3839⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R (R (R Z1743 u66 66) u100 100) u114 114),Z2909,Z4080⟩,⟨(R Z1025 u5 5),(R u57 Z2072 57),Z3339,(R Z1025 u5 5)⟩⟩,⟨⟨(R u1 Z382 1),(R Z1345 u59 59),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3708⟩,⟨Z618,(R Z1531 u96 96),Z2809,Z3876⟩,⟨(R u50 Z858 50),(R Z1875 u5 5),(R (R Z3099 u122 122) u123 123),Z4113⟩,⟨(R u6 Z1069 6),(R (R Z2167 u105 105) u122 122),Z3415,(R u6 Z1069 6)⟩⟩,⟨⟨Z460,(R u32 Z1392 32),Z2680,Z3758⟩,⟨(R u70 Z668 70),Z1575,Z2834,Z4022⟩,⟨Z926,(R u70 Z1935 70),(R (R Z3207 u122 122) u125 125),Z4135⟩,⟨(R u70 Z1103 70),(R (R Z2270 u100 100) u112 112),Z3512,(R u70 Z1103 70)⟩⟩,⟨⟨Z507,Z1431,(R u113 Z2739 113),Z3803⟩,⟨(R u71 Z717 71),(R (R u32 Z1613 32) u64 64),Z2862,Z4044⟩,⟨Z981,(R u7 Z1974 7),(R (R Z3314 u96 96) u112 112),Z4165⟩,⟨(R u71 Z1152 71),Z2365,Z3579,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u57 Z1234 57),(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64),Z3651⟩,⟨Z579,(R u32 Z1484 32),Z2787,Z3858⟩,⟨(R u1 Z800 1),Z1763,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z4087⟩,⟨Z1035,(R u57 Z2080 57),Z3373,Z1035⟩⟩,⟨⟨(R u65 Z405 65),Z1356,Z2594,Z3715⟩,⟨(R Z628 u69 69),(R u32 Z1538 32),Z2813,Z3880⟩,⟨(R u90 Z882 90),Z1892,Z3158,Z4119⟩,⟨(R u6 Z1076 6),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3427,(R u6 Z1076 6)⟩⟩,⟨⟨Z474,(R u90 Z1403 90),(R (R Z2696 u100 100) u114 114),Z3763⟩,⟨(R u70 Z676 70),(R Z1581 u96 96),Z2839,Z4028⟩,⟨Z933,(R u70 Z1944 70),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4153⟩,⟨(R u7 Z1116 7),(R (R (R Z2297 u46 46) u47 47) u61 61),Z3522,(R u7 Z1116 7)⟩⟩,⟨⟨Z516,Z1449,(R u50 Z2754 50),Z3817⟩,⟨(R u71 Z726 71),(R u65 Z1670 65),(R (R Z2881 u52 52) u64 64),Z4063⟩,⟨Z990,(R u111 (R u71 Z1999 71) 111),Z3318,Z990⟩,⟨Z1158,(R Z2377 u112 112),Z3596,Z1158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u32 Z1181 32),(R u111 Z2420 111),Z3617⟩,⟨(R Z526 u67 67),Z1456,(R u50 Z2760 50),Z3827⟩,⟨Z739,Z1693,Z2900,Z4072⟩,⟨Z1001,(R u48 Z2019 48),Z3325,Z1001⟩⟩,⟨⟨(R u71 Z313 71),(R (R u90 (R Z1317 u89 89) 90) u122 122),(R u121 (R u113 Z2525 113) 121),Z3670⟩,⟨(R Z601 u5 5),(R u90 Z1512 90),(R Z2801 u114 114),Z3863⟩,⟨(R u65 Z824 65),(R (R Z1794 u67 67) u100 100),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R (R Z4104 u36 36) u100 100)⟩,⟨(R Z1051 u69 69),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3382,(R Z1051 u69 69)⟩⟩,⟨⟨Z434,(R (R Z1374 u89 89) u123 123),(R u113 Z2621 113),Z3722⟩,⟨(R u6 Z638 6),(R u32 Z1544 32),Z2820,Z3885⟩,⟨Z905,Z1905,(R (R (R Z3184 u46 46) u58 58) u64 64),Z4126⟩,⟨(R u70 Z1091 70),Z2205,Z3441,(R u70 Z1091 70)⟩⟩,⟨⟨Z490,Z1411,(R (R Z2721 u49 49) u61 61),Z3780⟩,⟨(R u7 Z688 7),(R u32 Z1590 32),Z2850,Z4034⟩,⟨(R Z950 u67 67),(R u70 Z1951 70),(R u111 Z3257 111),Z4158⟩,⟨Z1132,(R u111 Z2306 111),Z3557,Z1132⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z1202,(R u111 Z2425 111),Z3633⟩,⟨Z556,(R (R Z1476 u89 89) u125 125),Z2768,Z3833⟩,⟨(R u48 (R u32 Z755 32) 48),(R (R Z1715 u2 2) u36 36),Z2906,Z4076⟩,⟨Z1013,(R (R (R Z2062 u72 72) u100 100) u112 112),Z3333,Z1013⟩⟩,⟨⟨(R u1 Z373 1),(R (R u90 Z1321 90) u122 122),(R u121 (R u113 Z2532 113) 121),Z3692⟩,⟨Z612,Z1517,Z2806,Z3873⟩,⟨(R u113 (R u65 Z837 65) 113),Z1866,Z3096,(R (R Z4110 u36 36) u100 100)⟩,⟨(R u6 Z1060 6),Z2161,Z3388,(R u6 Z1060 6)⟩⟩,⟨⟨(R u90 Z453 90),(R u32 Z1382 32),(R u113 Z2633 113),Z3737⟩,⟨(R u6 Z650 6),Z1571,Z2829,Z4018⟩,⟨Z916,(R u6 Z1918 6),Z3204,Z4130⟩,⟨(R u70 Z1099 70),Z2253,Z3488,(R u70 Z1099 70)⟩⟩,⟨⟨Z503,Z1421,(R (R Z2726 u49 49) u61 61),Z3787⟩,⟨(R u7 Z700 7),(R (R u32 Z1609 32) u64 64),Z2856,Z4039⟩,⟨(R Z977 u52 52),(R u7 Z1965 7),Z3295,Z4162⟩,⟨(R u71 Z1146 71),Z2361,Z3575,(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z1229 57),(R (R u111 Z2431 111) u112 112),Z3642⟩,⟨Z574,(R (R Z1480 u89 89) u125 125),Z2781,Z3840⟩,⟨Z792,(R (R Z1744 u66 66) u114 114),Z2910,Z4084⟩,⟨(R Z1027 u5 5),(R u57 Z2074 57),Z3341,(R Z1027 u5 5)⟩⟩,⟨⟨(R u1 Z385 1),(R Z1347 u59 59),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3710⟩,⟨Z622,Z1534,Z2810,Z3877⟩,⟨(R (R Z866 u2 2) u26 26),Z1881,(R (R Z3100 u122 122) u123 123),Z4114⟩,⟨(R u6 Z1071 6),(R (R Z2168 u105 105) u122 122),Z3417,(R u6 Z1071 6)⟩⟩,⟨⟨(R u90 Z463 90),(R u32 Z1393 32),Z2682,Z3759⟩,⟨(R u70 Z670 70),Z1576,Z2835,Z4023⟩,⟨Z928,(R u70 Z1938 70),(R (R Z3209 u122 122) u125 125),Z4136⟩,⟨Z1105,(R (R Z2271 u100 100) u112 112),Z3517,Z1105⟩⟩,⟨⟨Z510,Z1434,(R u113 Z2745 113),Z3805⟩,⟨(R u71 Z720 71),(R u1 Z1644 1),Z2863,Z4045⟩,⟨Z982,(R u7 Z1977 7),(R (R Z3315 u96 96) u112 112),Z4166⟩,⟨(R u71 Z1153 71),Z2372,Z3589,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u57 Z1235 57),(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64),Z3661⟩,⟨Z580,(R u32 Z1485 32),Z2788,Z3859⟩,⟨(R u1 Z804 1),(R (R Z1768 u3 3) u36 36),Z3052,Z4088⟩,⟨Z1039,(R u57 Z2081 57),Z3375,Z1039⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z1370 u89 89) u123 123),Z2613,Z3716⟩,⟨(R Z630 u69 69),(R u32 Z1539 32),Z2814,Z3881⟩,⟨(R (R Z894 u66 66) u114 114),Z1895,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z4120⟩,⟨(R u6 Z1077 6),(R (R Z2194 u44 44) u59 59),Z3430,(R u6 Z1077 6)⟩⟩,⟨⟨Z477,(R u90 Z1404 90),(R (R Z2697 u100 100) u114 114),Z3764⟩,⟨(R u70 Z677 70),(R Z1582 u96 96),Z2840,Z4029⟩,⟨Z935,(R u70 Z1946 70),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z4154⟩,⟨(R u7 Z1120 7),(R (R (R Z2299 u46 46) u47 47) u61 61),Z3531,(R u7 Z1120 7)⟩⟩,⟨⟨Z519,(R Z1450 u61 61),Z2755,Z3821⟩,⟨(R u111 (R u71 Z727 71) 111),(R u65 Z1673 65),(R (R Z2885 u52 52) u64 64),(R (R Z4065 u36 36) u100 100)⟩,⟨Z992,(R u111 (R u71 Z2002 71) 111),Z3319,Z992⟩,⟨Z1163,(R Z2378 u112 112),Z3613,Z1163⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
