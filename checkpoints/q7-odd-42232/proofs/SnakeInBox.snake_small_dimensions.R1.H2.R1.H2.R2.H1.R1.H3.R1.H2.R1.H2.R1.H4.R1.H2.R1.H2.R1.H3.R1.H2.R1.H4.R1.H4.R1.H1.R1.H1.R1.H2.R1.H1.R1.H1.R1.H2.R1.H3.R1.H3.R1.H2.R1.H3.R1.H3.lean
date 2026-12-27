import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s2475784 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139649252048936) (lf 286739) (lf 286739)) (lf 3154468903) (lf 52232641470487) (lf 3350935)) (node (lf 46731190542357) (lf 3825541145) (lf 69825364451407) (lf 3326251)) (node (lf 14832345243) (lf 139650795946142) (lf 130307900334251) (lf 3408225)) (node (lf 6912598055) (lf 1053962173398221003) (lf 811091) (lf 10200743941))) (node (node (node (lf 368657) (lf 119861129461846) (lf 368657) (lf 368657)) (lf 1450033) (lf 119311441764505) (lf 3293453)) (node (lf 84023517438318590189256710) (lf 103916399648939) (lf 193520355377184) (lf 3350935)) (node (lf 6375858207) (lf 1859787) (lf 893005) (lf 3506535)) (node (lf 128105521160359) (lf 8707854109071898132676) (lf 136904835801273) (lf 14227767303))) (node (node (node (lf 647175) (lf 138554169589866) (lf 647175) (lf 647175)) (lf 1532083) (lf 122610379350171) (lf 3211543)) (node (lf 101715094446217) (lf 68723570860061) (lf 195720318304292) (lf 3162443)) (node (lf 270367) (lf 15503843527) (lf 7449960495) (lf 3539313)) (node (lf 129205167038635) (lf 14966972619) (lf 140754468831420) (lf 14362001425))) (node (node (lf 1187977) (lf 4228276247) (lf 1135028616763703452) (lf 3195173)) (node (lf 10404224882845128286226) (lf 8523341883) (lf 1071983720075411622) (lf 3359063)) (node (lf 1351717) (lf 1044953874094915720) (lf 140203773452495) (lf 3219847)) (node (lf 90673421238059478307651620) (lf 12470404365078758055954) (lf 140754603065534) (lf 116558433779736)))) (node (node (node (node (lf 303109) (lf 126456320278586) (lf 303109) (lf 303109)) (lf 7449468967) (lf 1540282755446358038) (lf 3514795)) (node (lf 117108525703317) (lf 12416524441) (lf 140202699612375) (lf 3359031)) (node (lf 12684861589) (lf 4094107681) (lf 1071986469458493610) (lf 3514795)) (node (lf 126455515512999) (lf 5436448837) (lf 1859763) (lf 14362001413))) (node (node (node (lf 630829) (lf 138552827412566) (lf 630829) (lf 630829)) (lf 401453) (lf 16711885013) (lf 3244303)) (node (lf 117658348617879) (lf 105015911211163) (lf 843875) (lf 3473729)) (node (lf 14966595743) (lf 1459212463857246212) (lf 8389501005) (lf 3441003)) (node (lf 8560118005452542083208) (lf 6376005711) (lf 136904768684216) (lf 15704342535))) (node (node (node (lf 1302673) (lf 139654889193596) (lf 1302673) (lf 1302673)) (lf 12013838485) (lf 999920078253801626) (lf 3424537)) (node (lf 7969822190145161576596) (lf 12685107373) (lf 1892455) (lf 3293515)) (node (lf 270361) (lf 15638077639) (lf 8523735119) (lf 3473779)) (node (lf 128655344107691) (lf 16040845519) (lf 69826438225983) (lf 15435874321))) (node (node (lf 1543675923) (lf 1396149973103820838) (lf 6376087639) (lf 3211559)) (node (lf 102265185861787) (lf 8523341871) (lf 16712016041) (lf 3490135)) (node (lf 10773096719422698307588) (lf 50033081294923) (lf 1076488969238724782) (lf 3441021)) (node (lf 15906218155) (lf 186922681647124) (lf 17249059068) (lf 128653061865496)))) (node (node (node (node (lf 319495) (lf 139650460008506) (lf 319495) (lf 319495)) (lf 12819243183) (lf 122609976533143) (lf 3211529)) (node (lf 1237015) (lf 136351858360472) (lf 140202699579599) (lf 3506487)) (node (lf 2214846491) (lf 1441185969645944864) (lf 893035) (lf 3424613)) (node (lf 26940786663461) (lf 14832738507) (lf 25233924152) (lf 16643981317))) (node (node (node (lf 1679505) (lf 136354072559706) (lf 1679505) (lf 1679505)) (lf 97318457376912) (lf 1117012018962530456) (lf 3424531)) (node (lf 31337759301653) (lf 855787295844155546) (lf 6913024035) (lf 3178821)) (node (lf 12819095703) (lf 1630279) (lf 138554371817676) (lf 3285391)) (node (lf 58826892337187) (lf 7449731147) (lf 208915598770236) (lf 10200743953))) (node (node (lf 1695903) (lf 103366442500244) (lf 139103053766869) (lf 3195163)) (node (lf 1269787) (lf 139100906021021) (lf 128108608643271) (lf 3195219)) (node (lf 88521156264080) (lf 15638077637) (lf 61030076833839) (lf 3375481)) (node (lf 3020251173) (lf 663629) (lf 1720444884026638398) (lf 16643981329))) (node (node (lf 3422740499) (lf 1396149972701069334) (lf 6376054863) (lf 3424553)) (node (lf 1946378261) (lf 8523341871) (lf 61030076801067) (lf 3440987)) (node (lf 2751782947) (lf 1486246156383649867) (lf 7449976881) (lf 3359103)) (node (lf 15906218149) (lf 121510599237781) (lf 3187075) (lf 102265856147496)))) (node (node (node (node (lf 9740061023700435124228) (lf 128657088397396) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819226791) (lf 999917878962077846) (lf 3178765)) (node (lf 2080563219) (lf 11584834534455804051482) (lf 1144036915261587614) (lf 3440955)) (node (lf 2080595991) (lf 1663173) (lf 8389501035) (lf 3359079)) (node (lf 10920724715757726105608) (lf 15906513101) (lf 25233924152) (lf 1187847))) (node (node (node (lf 112161730035856) (lf 136354877866086) (lf 112161730035856) (lf 112161730035856)) (lf 417827) (lf 1558297154224275530) (lf 3227925)) (node (lf 10330428900450345598984) (lf 4094124077) (lf 7315677253) (lf 3211591)) (node (lf 1318945) (lf 1695943) (lf 1957999) (lf 3441009)) (node (lf 10994520702001000833058) (lf 14027448523) (lf 208915598770236) (lf 12482723857))) (node (node (lf 139273) (lf 3825623079) (lf 139103053717709) (lf 3490077)) (node (lf 32437539397651) (lf 1564735) (lf 1071984270166999238) (lf 3424597)) (node (lf 2886000675) (lf 15638143113) (lf 131407411994831) (lf 3473785)) (node (lf 7315267629) (lf 5704933395) (lf 141304358887615) (lf 17046683665))) (node (node (lf 82814444134824463330082835) (lf 991289) (lf 8523603999) (lf 3195179)) (node (lf 10478020867438799962132) (lf 105015844126878) (lf 13355938164705535279146) (lf 3277151)) (node (lf 6912548903) (lf 14698537163) (lf 202317522370608) (lf 3473791)) (node (lf 3288719403) (lf 118761551593620) (lf 3260675) (lf 126455112319016))))) (node (node (node (node (node (lf 1161947396767268868) (lf 116560715481146) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 4228243499) (lf 47834326425623) (lf 3416479)) (node (lf 10182728842672787832836) (lf 8120639529) (lf 69825364451359) (lf 3391789)) (node (lf 10805813397) (lf 4228358193) (lf 131407411962059) (lf 3440993)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 811059) (lf 11274616837))) (node (node (node (lf 630801) (lf 126458199326806) (lf 630801) (lf 630801)) (lf 3288719401) (lf 16711885015) (lf 3326221)) (node (lf 118208171548823) (lf 103916399648923) (lf 193520355377184) (lf 3375425)) (node (lf 86441664369572614550798358) (lf 124258371551428) (lf 892973) (lf 3539303)) (node (lf 6789194545579406164104) (lf 1695823) (lf 140754200363224) (lf 14362001415))) (node (node (node (lf 385055) (lf 139653681234026) (lf 385055) (lf 385055)) (lf 12685090995) (lf 122610245001371) (lf 3227927)) (node (lf 119309428007061) (lf 8389107757) (lf 195719646969892) (lf 3195211)) (node (lf 2214830105) (lf 15503909063) (lf 8523735143) (lf 3359091)) (node (lf 129205167055019) (lf 16040714443) (lf 140754468700348) (lf 14362484822))) (node (node (lf 1319057) (lf 3422871575) (lf 1135028616763637916) (lf 3227941)) (node (lf 10404368998033204142098) (lf 516143) (lf 16712016103) (lf 3408215)) (node (lf 2751766563) (lf 1044953874766020744) (lf 140203773452463) (lf 3375485)) (node (lf 11879686315) (lf 1744981) (lf 140754602934462) (lf 117657945423896)))) (node (node (node (node (lf 565253) (lf 128655343566906) (lf 565253) (lf 565253)) (lf 7449600047) (lf 1540278906820018198) (lf 3547567)) (node (lf 14295441557) (lf 16711622825) (lf 122610245099679) (lf 3408183)) (node (lf 14832345237) (lf 11806195463340117327904) (lf 1062978719843958954) (lf 3539297)) (node (lf 15436415143) (lf 7315529805) (lf 1851570) (lf 14630469637))) (node (node (node (lf 9887797121271134814212) (lf 139652339056726) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 401449) (lf 14564368537) (lf 3260687)) (node (lf 14362591383) (lf 102816351084699) (lf 876643) (lf 3506497)) (node (lf 10671579287) (lf 1745093) (lf 8389500973) (lf 3457387)) (node (lf 8560118009301034123400) (lf 7449747535) (lf 1153058409375531192) (lf 16643981319))) (node (node (lf 1433745) (lf 12685090965) (lf 120960977551514) (lf 3490073)) (node (lf 7969822186296669536392) (lf 12685107357) (lf 1612349146651181126) (lf 3342667)) (node (lf 725166411895472272) (lf 15638143175) (lf 8523735087) (lf 3506547)) (node (lf 128655344124075) (lf 8781650092566125297862) (lf 210015244632158) (lf 15436226662))) (node (node (lf 1812111379) (lf 1396149973103820822) (lf 6376087631) (lf 3309863)) (node (lf 119857371906203) (lf 8523341855) (lf 136355080093864) (lf 3539287)) (node (lf 11611218085) (lf 58829979623499) (lf 1144045712696787118) (lf 3473789)) (node (lf 11879686309) (lf 1531270608053633044) (lf 17249059064) (lf 136349643374616)))) (node (node (node (node (lf 581639) (lf 117661971955796) (lf 581639) (lf 581639)) (lf 11745452199) (lf 122060287959238) (lf 3227913)) (node (lf 1677910035) (lf 1531963) (lf 140202699579551) (lf 3522871)) (node (lf 2214846487) (lf 1441185969377509408) (lf 8389501035) (lf 3457381)) (node (lf 22542605918217) (lf 15906480331) (lf 25233924152) (lf 16912449541))) (node (node (node (lf 1417373) (lf 138553095848026) (lf 1417373) (lf 1417373)) (lf 97318323159184) (lf 1794139) (lf 3522835)) (node (lf 10330320810210796666888) (lf 846779546229620890) (lf 15772475619) (lf 3293509)) (node (lf 14966579351) (lf 56630687948871) (lf 138554371817644) (lf 3342703)) (node (lf 58827831877675) (lf 6375989319) (lf 25502392380) (lf 10201735192))) (node (node (lf 1695919) (lf 101167016476820) (lf 121510733455517) (lf 3244315)) (node (lf 17044376608787) (lf 16980091053) (lf 128108608643239) (lf 3342675)) (node (lf 2617548835) (lf 15638143173) (lf 69826438291503) (lf 3408249)) (node (lf 4094009387) (lf 114912791199888) (lf 1720444884026638398) (lf 16644186232))) (node (node (lf 5570224147) (lf 1515577) (lf 8523604055) (lf 3457321)) (node (lf 2214830101) (lf 8523341855) (lf 13355938164705535475786) (lf 3473755)) (node (lf 56627600613411) (lf 14698520779) (lf 7449747505) (lf 3383707)) (node (lf 15906349229) (lf 121510330671253) (lf 3195139) (lf 116559507521576)))) (node (node (node (node (lf 11342651529) (lf 136353669906516) (lf 11342651529) (lf 11342651529)) (lf 16040452263) (lf 122060220711062) (lf 3195149)) (node (lf 47830836371475) (lf 11584825526706189451290) (lf 6376005665) (lf 3522875)) (node (lf 4228112411) (lf 1859781) (lf 7315742797) (lf 3408231)) (node (lf 10920724719606218145800) (lf 14832738501) (lf 141303956185305) (lf 10200743943))) (node (node (node (lf 253969) (lf 138553901154406) (lf 253969) (lf 253969)) (lf 417811) (lf 1558297154224275482) (lf 3277077)) (node (lf 10330428900450345582600) (lf 4094124061) (lf 6644342821) (lf 3227975)) (node (lf 2214846493) (lf 1761479) (lf 7449960551) (lf 3457393)) (node (lf 10994736874783114616866) (lf 14966989007) (lf 141304224653533) (lf 12483436602))) (node (node (lf 270353) (lf 3825623063) (lf 139103053717661) (lf 3359007)) (node (lf 50031738724379) (lf 516155) (lf 1071984270166999206) (lf 3473749)) (node (lf 3422871587) (lf 1044953874766020804) (lf 131407411994799) (lf 3506553)) (node (lf 4094009381) (lf 6107619411) (lf 141304358756543) (lf 17046839422))) (node (node (lf 1220629) (lf 3825541145) (lf 52232909938767) (lf 3244331)) (node (lf 10805813403) (lf 139650796044462) (lf 13355929156955920744490) (lf 3318163)) (node (lf 3154436131) (lf 15772278987) (lf 1657385143260282928) (lf 3506559)) (node (lf 3288719399) (lf 120960574849172) (lf 3293443) (lf 128654135607336))))) (node (node (node (node (node (lf 73733) (lf 117660227125306) (lf 73733) (lf 73733)) (lf 7449468971) (lf 52232641372183) (lf 3449251)) (node (lf 10182981046450943836164) (lf 8120639513) (lf 105785658223678075989245982) (lf 3457325)) (node (lf 12684894365) (lf 4228358177) (lf 1071986469458690250) (lf 3473761)) (node (lf 127005338443943) (lf 5436448843) (lf 679987) (lf 12482723845))) (node (node (node (lf 368645) (lf 128657222615126) (lf 368645) (lf 368645)) (lf 401455) (lf 14564384921) (lf 3162383)) (node (lf 10604445847) (lf 103916399583387) (lf 23622975520) (lf 3408193)) (node (lf 10805829787) (lf 1613893) (lf 8389501005) (lf 3359083)) (node (lf 8560118009301034123428) (lf 5436465227) (lf 140754200363192) (lf 14630469639))) (node (node (node (lf 647215) (lf 138555109113976) (lf 647215) (lf 647215)) (lf 12416606357) (lf 122060556427466) (lf 3375385)) (node (lf 6789122479188201341064) (lf 8389107741) (lf 1603340847549022244) (lf 3244363)) (node (lf 2214830105) (lf 15503909063) (lf 7449927759) (lf 3391859)) (node (lf 102266259734699) (lf 14966972615) (lf 139104060407996) (lf 14630469649))) (node (node (lf 1450129) (lf 4228177943) (lf 1135028616360984732) (lf 3309861)) (node (lf 120409073885339) (lf 516127) (lf 136904835915945) (lf 3424599)) (node (lf 3020202019) (lf 1044953874766004360) (lf 1144045712696983758) (lf 3391869)) (node (lf 11611234469) (lf 46734814781461) (lf 140203706269886) (lf 119856968712216)))) (node (node (node (node (lf 73735) (lf 136351925076026) (lf 73735) (lf 73735)) (lf 91277957943850287122169894) (lf 1540282755446259734) (lf 3383707)) (node (lf 14295474325) (lf 16711622809) (lf 140202699612367) (lf 3424567)) (node (lf 14832607389) (lf 1441185969646010416) (lf 1071985919098699946) (lf 3375461)) (node (lf 15436464295) (lf 12249124497688531386436) (lf 2039929) (lf 15435874309))) (node (node (node (lf 1286289) (lf 126458467762266) (lf 1286289) (lf 1286289)) (lf 97318524526761) (lf 136903762026649) (lf 3293455)) (node (lf 1253401) (lf 855787295844221098) (lf 811043) (lf 3522881)) (node (lf 12819095707) (lf 14295867589) (lf 139104127639757) (lf 3506539)) (node (lf 8560118009301034107016) (lf 5302214727) (lf 2072701) (lf 16912449543))) (node (node (lf 1695889) (lf 12684927125) (lf 122060489179290) (lf 3522841)) (node (lf 7969822190145161576584) (lf 16980091067) (lf 1612349146651181094) (lf 3391821)) (node (lf 88521290514576) (lf 14564253833) (lf 69826438324327) (lf 3539315)) (node (lf 1417261) (lf 1712209) (lf 210015244632126) (lf 15704342545))) (node (node (lf 3422724115) (lf 1396146674166186006) (lf 8523604059) (lf 3375401)) (node (lf 119859250954395) (lf 8523341883) (lf 1925227) (lf 3359067)) (node (lf 11544101029) (lf 58829979639883) (lf 1144045712428351662) (lf 3506557)) (node (lf 12685025453) (lf 1531270608053633044) (lf 17249042680) (lf 138548666662936)))) (node (node (node (node (lf 1122313) (lf 119860995244116) (lf 1122313) (lf 1122313)) (lf 12819226795) (lf 122060287959190) (lf 3293449)) (node (lf 2080579607) (lf 94902964506261946789871642) (lf 1004422578034032798) (lf 3359035)) (node (lf 4228128799) (lf 1441184869865881632) (lf 7315742797) (lf 3506533)) (node (lf 26940786647049) (lf 14027432133) (lf 25233924152) (lf 17046683653))) (node (node (node (lf 1679517) (lf 139652607492186) (lf 1679517) (lf 1679517)) (lf 1466419) (lf 52232909905995) (lf 3178773)) (node (lf 10330428900450345598996) (lf 855786745484361882) (lf 1892579) (lf 3342661)) (node (lf 14966841503) (lf 1468220762757849094) (lf 130307833036972) (lf 3375473)) (node (lf 58827831894059) (lf 7449731143) (lf 208915598770236) (lf 11274616849))) (node (node (lf 113261375897744) (lf 103366039732372) (lf 139103053766861) (lf 3277083)) (node (lf 32437673631771) (lf 16980091037) (lf 131407277777095) (lf 3375445)) (node (lf 2885984291) (lf 15637979273) (lf 110621361574202983892762670) (lf 3424633)) (node (lf 3288703013) (lf 5839167571) (lf 1720444884026638398) (lf 16912449553))) (node (node (lf 3422773267) (lf 466985) (lf 6376054815) (lf 3522857)) (node (lf 4093911069) (lf 140200551866543) (lf 13355938164705535475754) (lf 3490139)) (node (lf 3154452519) (lf 15772262603) (lf 7315529777) (lf 3408255)) (node (lf 8707709976289488486564) (lf 120960776315076) (lf 3219847) (lf 117659019165736)))) (node (node (node (node (lf 92369178460297) (lf 138552693194836) (lf 92369178460297) (lf 92369178460297)) (lf 16040583343) (lf 14564384981) (lf 3244301)) (node (lf 5838659603) (lf 11584834533905444192282) (lf 23623090256) (lf 3244349)) (node (lf 6375596059) (lf 1663175) (lf 7315742765) (lf 3424615)) (node (lf 10920724719606218129416) (lf 15906480325) (lf 141303956185273) (lf 11274616839))) (node (node (node (lf 385041) (lf 139653412798566) (lf 385041) (lf 385041)) (lf 3959840803) (lf 1558295504352788506) (lf 3326229)) (node (lf 101715094462613) (lf 8389107771) (lf 7315431461) (lf 3293511)) (node (lf 2214846489) (lf 1892551) (lf 8523735147) (lf 3482023)) (node (lf 102816082665643) (lf 16040730831) (lf 141304224522429) (lf 14227767313))) (node (node (lf 401425) (lf 3825524759) (lf 1135028616763703500) (lf 3490079)) (node (lf 50031738740763) (lf 4228341807) (lf 1044962122311188646) (lf 3490133)) (node (lf 3422904355) (lf 972891882010476680) (lf 140203773485263) (lf 3539321)) (node (lf 7315234853) (lf 5839151123) (lf 140203773386943) (lf 92369177608216))) (node (node (lf 46730922074131) (lf 8120639529) (lf 69825364451415) (lf 3260715)) (node (lf 10537361557) (lf 139650796044446) (lf 131407546245347) (lf 3342687)) (node (lf 56628003266595) (lf 129207314800843) (lf 202317522141232) (lf 3539327)) (node (lf 4228259887) (lf 990910679573102740) (lf 3318163) (lf 136350717116456))))) (node (node (node (node (node (lf 172037) (lf 119859250413626) (lf 172037) (lf 172037)) (lf 4228243495) (lf 1540282755446358086) (lf 3482023)) (node (lf 10537345173) (lf 66524279021593) (lf 122610245099727) (lf 3457327)) (node (lf 14832378013) (lf 4094107697) (lf 1071986469458690218) (lf 3490145)) (node (lf 11678318759) (lf 5167996997) (lf 203416228479026) (lf 14227767301))) (node (node (node (lf 368669) (lf 136353804124246) (lf 368669) (lf 368669)) (lf 3288703017) (lf 136903762043033) (lf 3211535)) (node (lf 14362542231) (lf 105015911276699) (lf 1859683) (lf 3440961)) (node (lf 10805829783) (lf 5704884293) (lf 8389500973) (lf 3391851)) (node (lf 8560081976655523119240) (lf 5436465223) (lf 140754200232120) (lf 15435874311))) (node (node (node (lf 9961593105864873607174) (lf 139654620758136) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12685041813) (lf 122060556427418) (lf 3408153)) (node (lf 7969714099905612644488) (lf 11658900734477227884572) (lf 195720318058532) (lf 3260747)) (node (lf 270365) (lf 15637995717) (lf 7449927727) (lf 3424627)) (node (lf 128654538801323) (lf 16040714439) (lf 2089087) (lf 14630920282))) (node (node (lf 1712273) (lf 11437260579666500304918) (lf 1826911) (lf 3326245)) (node (lf 120409073901723) (lf 1040447) (lf 15638257833) (lf 3473751)) (node (lf 3020234789) (lf 1663051) (lf 1144045712696983726) (lf 3416479)) (node (lf 12684992683) (lf 186922681647172) (lf 141304359002361) (lf 126454038577176)))) (node (node (node (node (lf 188423) (lf 138550948364346) (lf 188423) (lf 188423)) (lf 11879702695) (lf 12617996332616565440534) (lf 3178761)) (node (lf 116558702772373) (lf 136901614182553) (lf 140202699612319) (lf 3473719)) (node (lf 1302559) (lf 1441185969646010400) (lf 1941613) (lf 3391845)) (node (lf 1384489) (lf 14027432139) (lf 3080313) (lf 15704342533))) (node (node (node (lf 1417361) (lf 128657491050586) (lf 1417361) (lf 1417361)) (lf 97318457409680) (lf 16711884953) (lf 3326223)) (node (lf 18143619768341) (lf 855787295844221082) (lf 7181492323) (lf 3547567)) (node (lf 14966579355) (lf 14295867589) (lf 139104127639725) (lf 3539307)) (node (lf 1400875) (lf 6375989323) (lf 25502392428) (lf 17046683655))) (node (node (lf 1433759) (lf 103366442500260) (lf 121510733455565) (lf 3162395)) (node (lf 7969822190145161560200) (lf 139100906021037) (lf 1612345298024710182) (lf 3162451)) (node (lf 88521290481808) (lf 15637995657) (lf 61030076833871) (lf 3252619)) (node (lf 3288703019) (lf 663631) (lf 210015244501054) (lf 15704662122))) (node (node (lf 1812127763) (lf 1396149973103722518) (lf 6376087583) (lf 3408169)) (node (lf 1286173) (lf 69823216705567) (lf 61030076801099) (lf 3391835)) (node (lf 1368103) (lf 1486237360290627659) (lf 7449976913) (lf 3539325)) (node (lf 12684992677) (lf 186922681532436) (lf 3162371) (lf 139648178307096)))) (node (node (node (node (lf 9739988966106397196292) (lf 126458065109076) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16040452267) (lf 118761685827734) (lf 3326217)) (node (lf 5838675991) (lf 11584834534455804051498) (lf 1144036915530023070) (lf 3391803)) (node (lf 6375612447) (lf 1630405) (lf 7315742765) (lf 3539301)) (node (lf 10920724719606218145828) (lf 14832771277) (lf 25233924152) (lf 139271))) (node (node (node (lf 1679533) (lf 128658296356966) (lf 1679533) (lf 1679533)) (lf 483379) (lf 52232909840411) (lf 3195157)) (node (lf 10330428896601853558792) (lf 1548349) (lf 1925347) (lf 3162439)) (node (lf 8191210140627843104918) (lf 1468229558850871302) (lf 138554371571884) (lf 3408241)) (node (lf 58827831861283) (lf 7449862223) (lf 208915598770236) (lf 11275477032))) (node (node (lf 1187857) (lf 103366442385556) (lf 139103053766813) (lf 3391773)) (node (lf 50029859676187) (lf 1135011022429847708) (lf 131407277777063) (lf 3391829)) (node (lf 3422855203) (lf 15638077577) (lf 140203773485287) (lf 3449251)) (node (lf 4094042157) (lf 6107603027) (lf 141304358887647) (lf 16912621692))) (node (node (lf 5570256915) (lf 466969) (lf 8523604047) (lf 3162411)) (node (lf 4093878293) (lf 140200551866527) (lf 109411845445267746617638954) (lf 3539291)) (node (lf 56628003282983) (lf 129207314784459) (lf 202317522370640) (lf 3441023)) (node (lf 1433647) (lf 120960776315028) (lf 3227907) (lf 119858042454056)))) (node (node (node (node (lf 237585) (lf 139652204838996) (lf 237585) (lf 237585)) (lf 8781505959783715651750) (lf 136903762043093) (lf 3260685)) (node (lf 5838725143) (lf 105016045559979) (lf 23623090208) (lf 3277117)) (node (lf 6375596055) (lf 1859783) (lf 1024109) (lf 3457383)) (node (lf 128104447402149) (lf 15906611405) (lf 141303956054201) (lf 12482723847))) (node (node (node (lf 647185) (lf 136355146301546) (lf 647185) (lf 647185)) (lf 3959840787) (lf 122610379350219) (lf 3162391)) (node (lf 101715094462601) (lf 68723570860077) (lf 195720318304324) (lf 3342663)) (node (lf 2214846489) (lf 14430101703) (lf 7449960527) (lf 3506545)) (node (lf 129204361732267) (lf 13893198023) (lf 140754468831452) (lf 14228267092))) (node (node (lf 663569) (lf 4228276263) (lf 995415378645057692) (lf 3178789)) (node (lf 50031738707987) (lf 4228341791) (lf 1071984270166769830) (lf 3539285)) (node (lf 6644129827) (lf 1044949476048404616) (lf 140203773485231) (lf 3187075)) (node (lf 7315365933) (lf 6107586579) (lf 140754603065566) (lf 102264782405656))) (node (node (lf 46731190509587) (lf 8120639513) (lf 52232909938719) (lf 3309867)) (node (lf 12684861595) (lf 1144019321196232862) (lf 131407546245323) (lf 3375457)) (node (lf 6912532515) (lf 15772377291) (lf 202317387923504) (lf 1187845)) (node (lf 7449485359) (lf 1761367) (lf 3326211) (lf 138549740404776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f407480490071 0x165e13c85969097 0xfea426c08b07f1 0xc64282484f8b76) (w 0x1dcc3a848518636 0x214e2c385910e86 0x16bc42ac6050ed1 0x2166313804690af)) (q (w 0x11c2f987610c4d 0x5fc0c0885b8006 0xce41bc832290bb 0x21861a1841290bf) (w 0x1112431c2ed0b99 0x14b401c4865891a 0x1d442c748678a5e 0x1b84435c60d10d3))) (q (q (w 0x21be3b9868890db 0x21c62ca82690ea2 0xac2f7875f0c31 0xdfc28548738006) (w 0x17bc0014875896e 0x21e629d84cc90ef 0x21ee01585f50c35 0x179c2f1487d8c4e)) (q (w 0x2206168886690ff 0x1b52441c4550071 0x12cc2c548858c1a 0x2226280858a910f) (w 0x10241f488850dc1 0x222e0bc8268910b 0x1c4a446c09704d5 0x124c2f2488f8c0e)))) (q (q (q (w 0x1ec1f4489185ee 0x225639e871e9127 0x9a426688978d1e 0x226e04e885c9133) (w 0x1d9c3a9489d813e 0xc94191489f8e1e 0xac2450c3e70662 0xe4c2df48a3837a)) (q (w 0xe4c0f48038914b 0x22a610e8054914f 0x1d8c392c7730e49 0x12ac28c84f29157) (w 0x12ac28884f4915b 0x158c1e38054915f 0x22a61e388a89163 0x22ce360875f0d61))) (q (q (w 0x105245ac1f90371 0x17cc00148b7883e 0xe4445245f38bea 0x229625484c08723) (w 0x1c6245cc39b0071 0x1cc433e48bb8ee6 0x107420b467d8caa 0x22fe1eb83ea917b)) (q (w 0x18a4460c74f0d75 0x23161a184dc9187 0x1b94463c7570eed 0x101c1db84ca9193) (w 0xd0c45e48cb8666 0x233e3a88598919b 0x8d42c348d18c1a 0x1a56306869491a7))))) (q (q (q (q (w 0x130a46ac73d0eb1 0x122420d48d78952 0x1d543ab873891b3 0x237645d875091b7) (w 0x1dcc3b848df8996 0x1734471c75111c3 0x16a2472c5430b32 0x1d9c36b48e78516)) (q (w 0x1c4c39e86da91d3 0x1b7630486dc91d7 0x164a476c8e30b25 0x23be36b86030ea6) (w 0x1a22478c53909b5 0x122c20d48f391a2 0x235646a867291eb 0x173a47bc4670829))) (q (q (w 0x180c38d48f988da 0x2c00388be91f7 0x23f620f85a8917f 0x23fe30187650b65) (w 0x1e0a480c7670ec9 0x181c33941998332 0x240e15e85b28ce7 0x2c00383d507d5)) (q (w 0x183439a857887d7 0xb3415749058ee2 0x242628f88a4920f 0x1942485c467093d) (w 0x90415746518ec2 0x243e1f78786921b 0x24462e783b70b99 0x1e32489c4e911cd)))) (q (q (q (w 0x1d542c8491582f2 0x1a9a48bc6a70c0a 0x193a48cc7550eae 0x18143aa464f8ebe) (w 0x1a243b986a29237 0x247e46385cc923b 0x192a490c41f1225 0x2ec3ad89238e12)) (q (w 0x1d9c38749258b26 0x24a647685ca924f 0x192c304875b0b25 0x1427481989257) (w 0xeac2e541998012 0x24be3028702925b 0x152498c6d9094a 0x238437f49338432))) (q (q (w 0x249249bc5cb126b 0x1dc2492c007000a 0x24e62e6886b90d6 0x1362492c2851249) (w 0x524492493b8686 0x24f62b085de924b 0x249c337493f8922 0x250e23985ce9283)) (q (w 0x251625485430999 0x132a4a3c4a9099d 0x252e2a189498952 0x16924a6c8550db1) (w 0x2446b494f89d2 0x238438648d78016 0x19c63ab867092a3 0x251a33ac60b0ce9)))))) (q (q (q (q (q (w 0x254e467860d0e32 0x16ba4a0c94111ad 0x22dc48749558a3e 0x181436b87031216) (w 0x2ec32386490c06 0x2c00380050292 0x1c02485c7890122 0xfba487c6d70ece)) (q (w 0x9cc2d349319262 0x256646b878c92af 0x235a485c2771215 0x11a421d495b8e26) (w 0x25c485495d87b6 0x11c300862e9217 0x2c00383ee8c03 0x257e1f982548c5f))) (q (q (w 0x1e42496c3a91259 0x16c2485c90b124a 0x25043c649258a3e 0x94a0ccc4e30332) (w 0x10bc2d4494183de 0x242c3c08961851a 0x138c48a819892c7 0x258c2cd89130f06)) (q (w 0x245621785a68333 0x242c3c0828d0332 0x25963b986e08333 0xfac36d860712b5) (w 0x259e3ab86e492b7 0x173a4b4c8c9080d 0x1dcc386496b85ce 0x6660cc879092db)))) (q (q (q (w 0x1e0a4b7c47312d5 0x25624b8c2751226 0x166c4b8495989c6 0x258e0cc879112c6) (w 0x1d8a4b8c4270b51 0x25d62d7897391c2 0x242c3c0842f12ad 0x6663c8819912c6)) (q (w 0x130a4abc4b309b1 0x258e36d86070e26 0x169a4bbc28d0b49 0xb9c2e64979851a) (w 0x25f6474875292f7 0x13824bfc2ed1285 0x5bc27049818662 0x26163a9858e9307))) (q (q (w 0x227c2c749878c06 0x262e1a184169313 0x220a4c6c34109b1 0x115c074488388ae) (w 0x1b024c7c44d088a 0xb842e846c18ebe 0x37c1b588728ba3 0x6dc21d843901b6)) (q (w 0x261c3b249918366 0x1c424cac5af1327 0x266625f899790ae 0x1db44cdc6dd07d1) (w 0x266e4cd875a933b 0x1d944cfc5190b5d 0x17c443b49a18c06 0x268e42b875490ef))))) (q (q (q (q (w 0xaa4d2c58f0fa5 0x139c26c49a78c32 0x26ae0a480b49353 0x6b24d6c5111149) (w 0x25442e49af8516 0x1e643bf80570126 0x26ce0a484a29363 0xc4a4dac99f0fad)) (q (w 0x25ea4dbc14105ca 0x6340d349b98a9a 0x194030804b09d2 0x1f405b49bb8992) (w 0x1acc00180190652 0x17f44d885ef0c22 0x19943d985f10bea 0x5a4144865f0cc2))) (q (q (w 0xe9c0ea81a304e6 0x15e40b781530712 0x192c26684cb0aee 0x181430487190e72) (w 0x1d443aa875b0c1a 0x12fc4dd87d30b1e 0x1dfc032806100ae 0x63c38781610f32)) (q (w 0x17f622884948beb 0x12ac288853b0be9 0x25c13645f58f9e 0x50c31a8084937b) (w 0xc52042c0b90be2 0x102a2f8c1db03aa 0xd7c2c289bf8662 0x18413f826d09ce)))) (q (q (q (w 0x1f5a4e0c7c300ce 0x9e413649c38b62 0x8d413849c58b0a 0x134c2f2858b05b2) (w 0x1840d181ad09ae 0x11cc3ed828900ca 0x1ecc4e2840908ce 0xc32269c7c31382)) (q (w 0x6b24e0c1db03aa 0x2716032806109ce 0x271243ec87d008d 0x134c04b87b30512) (w 0x1d4430686890dc2 0x1f0c0b083250b1e 0x5bc27381a689a7 0x584032806109a6))) (q (q (w 0xd0c1af44d38f96 0x134c033806109ce 0x134e2fa83250f96 0x27162558511097d) (w 0x134e26987cf0e1e 0x271e134891f0d19 0x134c3e984e5135d 0x19403085f50f96)) (q (w 0x179c2df44d382c2 0x26be15b824e8beb 0x1eec4e4c2370b0d 0x20443949cb859a) (w 0x1e643bf805700fa 0x16844df835e939b 0x1efc1ea806700c2 0x27341f449cf8852))))))) (q (q (q (q (q (q (w 0x1efc3d9832707aa 0x108c3e18429085e 0x1edc0b181670dae 0x14642d849d189a6) (w 0x1f3a4eac7d713a7 0x1dcc32249d7938a 0x27444eb49d98d12 0x23c12b49d18e1e)) (q (w 0x65405d49d7805a 0x1824353864b062a 0x16643aa875b0c0a 0x12fa0cac2870292) (w 0x146e255851b064e 0xadc28d89cd0329 0x59c0b087bf13ae 0x17120cac0ad02c6))) (q (q (w 0x95c1f889db8a6a 0xc3a4eec031005e 0x1d5430282db0d4e 0x1eec4efc1490b32) (w 0x6544ee82b7059a 0x1c3c0b087cf050e 0x134c3db89d10fa6 0x27761ec8872832b)) (q (w 0x26d40ca84250f65 0x133a0cac7650f9e 0x9cc2cc49e182f2 0x279620e87c293c7) (w 0x134c3e182910329 0x6563e1842513a2 0x272e06189cb04a9 0x9544e582b71385)))) (q (q (q (w 0xfa425e807b04a6 0xffc0b0843107ce 0x12ac3df83d511a6 0x1d943a286d70f9e) (w 0x1f3a4e1c9d1032a 0x2ac06249e793aa 0x18c03080490116 0x1eec14189de93d3)) (q (w 0x1f4c3b289e7059a 0x270c4f487b313a2 0x134c3db819507fe 0xb6c13549df856e) (w 0x8d44f5c09713cf 0x9b40c980b693db 0x95c11a807b012e 0x1a2432589df049e))) (q (q (w 0x1d443ad860d0c12 0x27a43d982870b2a 0xffc26987b702c2 0x270c4e887d3032a) (w 0x27a613989aa93bf 0x26d4018802f13b5 0x1f3c4e183f10eca 0x64c04285ee936b)) (q (w 0x25c136800313d2 0x95411a88d307ba 0x12ac3cc877f136a 0x58c3a281610f9e) (w 0x183434489c307c6 0x1d6c304864b0ea2 0x1edc4ef82730b2a 0x27443e9819509a6))))) (q (q (q (q (w 0x21421587b2810b 0x64418640859386 0x16143dd82db04d2 0x9cc0b089cb059a) (w 0x12ac4ea8243056e 0x1a9c3a8860d0d12 0x9cc2ca87550c0a 0x8ac18a4193856e)) (q (w 0x18143538149032b 0xadc13985950eaa 0x277c04281930f66 0x134c3db89d10fa6) (w 0x2163e787450eca 0x2120c9c54d0999 0x21543884243930e 0x139443c87ca89a7))) (q (q (w 0x1840d181ad02de 0x6442bc45ef80ca 0x215611b826a8c97 0x261e12184230fa5) (w 0x12fc4dac4d313a5 0x12ac15b82cd0fae 0x273a4e1c7cf0a22 0x1ec12a89c3064a)) (q (w 0x261c3e180971356 0x1b8c32381610482 0x180c14687b304e6 0x261e12187d3010a) (w 0x25c4e1c4230f85 0x1eec16d823704d6 0x9cc14687b3130e 0x1f4c04286030d16)))) (q (q (q (w 0x5243d949878486 0x644062830b1397 0xb6c13582690122 0x95c11a82b704ea) (w 0x584031806104a6 0x273e14080ba8617 0xa044e8c0971355 0x1ec21187c313ab)) (q (w 0xc2e3db87bb0616 0x17bc185842f0f65 0x16da185c4ab02c2 0x27543d945b7929a) (w 0x1ec21187c3085e 0x1edc185824104a6 0x90c3e989870bde 0x191c34586a50e36))) (q (q (w 0x12ac0b080850c06 0x16dc1f440858f9e 0x11cc2e5430b87aa 0x181438884c08b6f) (w 0x14644e985ef8ed2 0x2143e784ab0fae 0x275629e85b6930f 0x132a4edc5e70fb6)) (q (w 0x92c2d249df8a9a 0x27be0bc84cc93d3 0x138c3db87cb0a76 0x1c34306871909d2) (w 0x1f3c25589e90982 0x1c3426049e9810a 0x276c4f8c7710c1a 0x2143e784ab13d2)))))) (q (q (q (q (q (w 0x1ab24c3c2b7130e 0x14444c3460b8c16 0x16524c3c9c30f9e 0x180c3a989c3850a) (w 0x1f3c25584c10e1e 0x261e4c387d3010a 0xb844edc149061d 0x1f3c288898693d3)) (q (w 0x27ce17088f8930f 0x13024fac5110f9d 0x2143e789f78956 0xfc404749f993ea) (w 0xbc01685350b8a 0x261e4c380ad0062 0x1d4c301870f0981 0x27c42e549fb8b26))) (q (q (w 0xf5442949fd8a7a 0x27fe4c484c090a7 0xac1b786c10c31 0x265e4cb84c09403) (w 0x1f3c25580850fae 0x28161ea83e89407 0x1692503c4730fb5 0x261c5014a098516)) (q (w 0xadc2e2498793ea 0x180c36b8a0493eb 0x1ec3df858f0ea6 0x1f4c4c387b30116) (w 0x280c21287c29407 0x1ecc21789870f66 0x14e42ef4987930e 0x12ac28889fc9407)))) (q (q (q (w 0x282e228844493fb 0x172a506c33106bd 0x1b6c5024a0f8a7a 0x144426087130c0e) (w 0x1efc04287cf0956 0x5b412946078852 0xbc1ea84e911a6 0x16844c387cf0956)) (q (w 0x234e386860d0e86 0x1efa508c4690939 0xf9a469c8d30852 0x14442604a1387aa) (w 0x1f3c25588d3142b 0x11cc4fe48d3810a 0x27f63ed87cf010a 0x1edc50bc22b0af1))) (q (q (w 0xb3417c4a198516 0x287602580491437 0xc8628483210a0d 0x1704190829f0389) (w 0xc86025802f0bc2 0x1f4a50fc0970811 0x1ec1284a218b2a 0x23be4778a049447)) (q (w 0x2212512c9650ea1 0x2443e1807b07aa 0x2a44f180ce910b 0x1024370860d0ea2) (w 0xf5403180610092 0x33a4f1c0910f86 0x278c3e980a9051a 0x18c0308049110a))))) (q (q (q (q (w 0x127a054c7bf08ce 0x278e38088858292 0x127a513c6d70c06 0x1024370860d0dfe) (w 0x1ecc514c0970292 0x1f0c1ea8467051a 0x8ac0cd4a2b8f7e 0x28ae51585a6945b)) (q (w 0x28ac24c85e708c9 0x1340248031005a 0x24be49787549457 0x28be0a48593093e) (w 0x1ec4774a31850a 0x1ecc06680c704e6 0x119c03180611462 0x1f0c51587d30152))) (q (q (w 0x90c4d640a98f7e 0x12dc3e784b50f96 0x163c3a986030e1e 0x28ae18d835e935b) (w 0x28ce0338061063e 0x281418a82b71445 0x180c30486d70d56 0x8ac24f87010e0e)) (q (w 0x13a40a487b70502 0x10bc51987b30b42 0x26b43e987bf0f86 0x1d9c3a246098b16) (w 0x1d0c2c349ad8dc6 0x119c3044a338c1a 0x1c2434846098152 0x287c4f68a358dd2)))) (q (q (q (w 0xf543d982410f76 0x10bc13987bf0f86 0xd2c1a9832293db 0x27b42f385a50b12) (w 0x12a40bf84cc946f 0x1b5c45084069473 0x1d4c30686030dc2 0x1f4c2cb83d50ea2)) (q (w 0x119c3048589146e 0x10fc3df87c30152 0x1194024804d092a 0x12424c8031005a) (w 0xb423240a9809a 0x1dc44b546098062 0x12cc28248a18c1a 0x14f43e587cf146f))) (q (q (w 0x266c2ca4a3b8a86 0x1dec36e83e6947b 0x29063ab871c947f 0x1d5c3464a438eee) (w 0x1d12522c7770d1b 0x5e42c384cd11f6 0x1edc25489ee91f7 0x22143d94a4789d2)) (q (w 0x9cc5108a49851a 0x1dc430686ff0ea2 0x16a2510c5430b96 0x1f4c5238a4b8846) (w 0x1d4438e8a210b1e 0x1dc43bb860d0c0a 0xd8a510c5430b96 0x1841a184e30846)))))))) (q (q (q (q (q (q (q (w 0x293e3e58a4d80ce 0x24bc2c74a219442 0x163c4508750925f 0x11a510ca210fa6) (w 0x12fa461c3351186 0x21443868a518a1e 0xc9452387190c1a 0x19c030835d06c6)) (q (w 0x1f6c2338a2094a7 0x18143bb85ca9443 0x28840544a558e3a 0x295e43585ca9443) (w 0x174a52cc42712f1 0x122422f4a5b85ce 0xc401680a91442 0x2886192835c8153))) (q (q (w 0xa424b6c96d0d11 0xc1424f4a5d8116 0x297e04580ce860b 0x1782530c6710e05) (w 0x298e16c85790a72 0x14d4532c4b70b15 0x287417c85c10482 0x12c0248031005e)) (q (w 0x143c2e04a678bce 0x1cd418a8a19056e 0x133438c860d0d46 0x8ac53385e10a72) (w 0x25e43d9814902f2 0x12a42f385a704e6 0x299e20f8a4d0f96 0x169c533828b0f6d)))) (q (q (q (w 0x31a533c5e7083e 0x18c03084110116 0x29ae195835c94d3 0x2a4033806114d2) (w 0x29b651887b294d3 0x118c53387d314d2 0x2a401680310912 0x299e054841d08ce)) (q (w 0x29a629d84af0995 0x125a537c3f306b9 0x2a4026804908a2 0x180c3b2895494e3) (w 0x29d6480870094e7 0x1f2a53bc6750339 0x17a42d34a79910e 0x1f2c2a18a5694f7))) (q (q (w 0x29fe4b985b294fb 0xadc15e890d0f75 0x18343b18a818b66 0x124180896b0ee2) (w 0x2552541c7db0096 0x2a163b8860d0ec6 0x1cd2541ca830fad 0x2a263b88a878ee6)) (q (w 0x11045414a8b8aee 0x119c0268049092e 0x299e533849794e2 0x1d8a538c5830999) (w 0x12a44f04a839176 0x268e28f89a293c3 0x1242fe4a8d8b22 0x17f653380a9009a))))) (q (q (q (q (w 0x2a3e30187650b5d 0x168a548c9650dfd 0x1d945404a938852 0x25543eb4a818c06) (w 0x118a54bc5fd152b 0x2a5a54cc031005a 0x2442044a979326 0x29be53780c69537)) (q (w 0x1ecc54ec42912f1 0x180c380849f0292 0x1f4c05484670eca 0x17f43eb8955152e) (w 0x10a41468a5e953f 0x127c0a487b314bf 0x297a550c06300c2 0x1c0252fc06300c2))) (q (q (w 0x11043eb8aa11502 0x12454f85db092a 0x125c5338467009a 0x2a454b87d30bfa) (w 0x12d425b85688153 0x162c24bc04d0096 0x12fa2fec0a90bca 0x9042fe4a678a3e)) (q (w 0x21d4155844c8bfb 0x22ac27a42ab86fe 0x2a5e12082ac9503 0x288254fc2410b15) (w 0x132c21484bf0662 0x183430287190e22 0x1842d787630ed2 0x1f3c29d851300ce)))) (q (q (q (w 0x12dc25384b50f96 0xc423287d70bda 0x28c2302ca9f005a 0xcc45374aa188d2) (w 0x101c3d98a6f8122 0xf6c2348a310812 0x2a8e033806300c2 0x2a96024808b0149)) (q (w 0x95419281610985 0x8d42c18aa507f2 0x1f0c20a809104d6 0x1a24370870f1546) (w 0x1d443a9860d0c06 0x9e416c80a90b22 0x183638487068c07 0x2212383c935093d))) (q (q (w 0x1d5c381893588d2 0x2a843e14aa38eaa 0x132a552c7b3083a 0x1b9c553c73d0e3e) (w 0x10a43e94aa9880e 0xc422f842b154a 0x163a552c7c7005a 0x268c2c748df91be)) (q (w 0x2aae31480469347 0x2ab6135889d04d1 0x1f3c288824313ed 0x9ac43786d48487) (w 0x2ac651a826a955f 0x25c13b8a1f05ce 0x27e62ab89f89567 0x25f62c7897d07cd)))))) (q (q (q (q (q (w 0x2ad613980cf0f65 0x179c2e08a1d0bc5 0x2ae639e873a956f 0x1f5a55dc331080d) (w 0x252c5274abd9346 0x173c3bb87570e3a 0x104c19887c708da 0x138c2d44a4f85ce)) (q (w 0x252a560c273157f 0x2b043e5854314aa 0xa043d94ac18662 0xfcc27480cf0f6e) (w 0x18c030835d06c6 0x2a94560827300ce 0x1f1c2f387db08da 0x14e451d4ac19532))) (q (q (w 0x167406789ca9477 0x13a43db822b0626 0x1841ae836307e6 0xb9c55d806700c6) (w 0x1d5c3b986e50d46 0xf6c4b787770ee2 0x179c3ed846d154a 0x272e5608a990f8e)) (q (w 0x2aee4a58a430b9d 0x1f6c4e58a4f0f85 0x2a6455280a90bce 0x293e27185a29397) (w 0x8ac3db84e906c5 0x1de439e873b0af2 0x150c55d85cf0662 0x19c0308a4f0f96)))) (q (q (q (w 0x11b42e0850f05ce 0x1c2c24f4ac18f8e 0x1eda356c6ad0d5e 0x52411587b3051e) (w 0x2b0e139830f061a 0x1dc43b986a30b4e 0x2b0415b82e712d6 0x1d1a560c7c708da)) (q (w 0x231e2c385cb118e 0x2b02562c4a90a86 0x2b0654c89cb154a 0x291a563cab90d51) (w 0x1ce450b4ac98e3a 0x2b263db8ac90eae 0x2b2e3e585a309d2 0x14e4565850f156d))) (q (q (w 0x1f6c2ef85a309c6 0x2a9405489cb1582 0x234438c49cb9532 0x1b9e44a86e691a3) (w 0x1d3c35d8337080d 0x173c08a80470c52 0x1c0c3bb86e1093e 0x1d543a887570ee6)) (q (w 0x295c2c7854b0a92 0xf6c236879900ae 0x29f426488610f86 0x16f4301462988da) (w 0x132c29c85e50bbe 0x16443ac873d0e3e 0x104c19882790952 0x272c3e986290fb6))))) (q (q (q (q (w 0x2a455287c71532 0x180c43087ca8c07 0x1022301c0a9154a 0x1dcc370840714de) (w 0x163c55187510f66 0x180c3e183db08d2 0x18c03089cb0fa6 0x117c55287c700ce)) (q (w 0x162a301c02d0062 0x1aee11a8629863e 0xb6416d85fd0f75 0x24413c86bb04d6) (w 0x1dcc3448413082a 0x1a26054858f0ea2 0xcc44a583430f95 0x1d6439e871f0826))) (q (q (w 0x1a243ed80a90b1e 0x1aee2ab85de8d13 0x272e25285730625 0x29be024802d01d1) (w 0x1244c7837f0485 0x1d4c3b3870f0482 0x180c55e86890b1e 0x1f3a53ec58b0152)) (q (w 0x150c29e87cb0966 0x29f2551c5cd1533 0x1d9c3878243096e 0x1a26344858f0ea6) (w 0x24e253ec37f0a09 0x1abc349493985ce 0x1a2634487c28d27 0x127a479c8f304dd)))) (q (q (q (w 0x10744304aa581ea 0x2b061158312956f 0x292566c60505f1 0x1f0c20a804914be) (w 0x182434487d30152 0xc420f846494bf 0x1a243e987c3005a 0xa34052402d94be)) (q (w 0xc742264a5f8092 0x33c120884b159f 0x2a9c3bc484b814a 0x13445518a990f96) (w 0x16a4425858b094e 0xbc01882e714be 0x105403180610092 0x1a243e984130662))) (q (q (w 0x1f6c05486030f86 0x19263ab864889a3 0x179c05484970bbd 0xb434487d309a2) (w 0x162c1538ace892f 0x179c2f182f9092e 0x12c024841309a2 0xb430187c30152)) (q (w 0x1f4c21186890fa6 0x27f2016c7c30d12 0x12416682f90bc6 0xc429a85c10096) (w 0xb40548497805e 0x172c198896889a3 0x15ac239853d09b2 0x13426885e70fb6))))))) (q (q (q (q (q (q (w 0x234c1ea87cf0096 0xb430184510f7e 0x1c243bd85ca89a3 0x27f401646898dd2) (w 0x1c463ab87109097 0x1f5c4cf84d313f1 0x1f3c054884b0bbe 0x17bc48144d389a2)) (q (w 0x18143dd80850956 0x134c3eb87cf0a26 0x129c4cb44d189a2 0x1f5c3e78511010a) (w 0x167c51144d389a2 0x134c30384970b7a 0xb405484d10b12 0x101c1988362892f))) (q (q (w 0x172c3bb87570dca 0x179c3ed853d08e6 0x11443df85a307aa 0xb4301806700c2) (w 0x1a9416d8ac289a3 0xaf42da87650ece 0x144c2d486050f76 0x1f3c24b84d10fae)) (q (w 0x125e27184970b46 0x15dc268ca8f0e6d 0xf9c42b86d889a7 0x17be3ab86d88b6b) (w 0xaaa302cacd0bc9 0xdfc2268a6f0a6e 0x2a42c5802f0062 0x181e24b84b30c06)))) (q (q (q (w 0x168c2d28a0713d9 0xaac15385bb0bfa 0x162c1bf844d14de 0x12cc01683ff0152) (w 0x181c22884e3092e 0x177c3ed42ab8c06 0x182224bc5390a86 0xcc41ae45fd8852)) (q (w 0x2a52303c06700c2 0x132c38d87670eca 0x182615587cb0952 0x182430383251331) (w 0x1f5c2fe84a90a3e 0x15fa2fec2ab0f96 0x1d9628786098456 0x150c24b86050fb5))) (q (q (w 0x12c02485fd0a72 0x17f615587cb0152 0x1eca302c5e70bbd 0x1ec0578091018a) (w 0xfa4204849f1492 0x1dcc36c86e50dfe 0x1843bb87710eae 0x172c36cc3d500c6)) (q (w 0x1efc3ed84730a86 0x1f2c2fe860308a2 0x1eda372c02d0556 0xc3c2d2828109d2) (w 0xd7a3b8c1491586 0xf9c1988325148e 0x19c03084a90996 0xb422887bf07aa))))) (q (q (q (q (w 0x2a415587cb092e 0x180c2fe86e50bce 0x8ac4dd87b69097 0x143c260857902c2) (w 0x1ecc3b882b70b82 0x1cdc38984a9085e 0x1b6c3b3873d0d4a 0x1f2c24b884b0dae)) (q (w 0x2a42f182d90556 0x1c4e2fe86e50bce 0x2864260816113ad 0x1dc415b85c10a1e) (w 0x1a8c254842f0f66 0x1d9c3b9870f0e6a 0x1144389871b0e32 0xb6415587cb092e))) (q (q (w 0x179c30180a90bc6 0x9a2372c5fd0dca 0x143c5654713912e 0x178c24b8a1d0b82) (w 0x1f3a24bc7cb0bce 0x1b641988a0f14a6 0x15b423985431552 0x12c02684970fb6)) (q (w 0x11443df83d50152 0x1b9401686030bfa 0xaae15587cb0952 0x232c267889d0815) (w 0x181c24bc71f0dc2 0x1d44192873d0ee6 0x1dfc2c7897d0eb2 0x12a41ea879900ae)))) (q (q (q (w 0x181e048840a8bfb 0xf9a2fec5fd0f7d 0x18dc04146d992c6 0x227426646e58ec2) (w 0x1dfc23984090a86 0xccc254879900ae 0x163c3ac873d0e3e 0xa2406247718fa6)) (q (w 0x1ec03180610122 0x148c114857e9097 0x1dfc24d81470056 0xb642f2485780ae) (w 0x258e0ed831111a7 0xac07b82790629 0x15bc2b988a512c6 0x1d8430d8857094a))) (q (q (w 0x14e42a380470c4e 0x1c3c3cc80570efe 0x1cf439d87530ece 0x1d5c38186a70eb2) (w 0x217230dc58f0eaa 0x1e6402b877f00fe 0x18940c080468c4f 0x148c01586190ebe)) (q (w 0x1dfc0d181610982 0x1e64032806100ae 0x189c144816f0952 0x102423a861b099a) (w 0x12a426484eb1096 0x1cf438f870f0666 0xfa43b887db0eb2 0x163c3a987670dae)))))) (q (q (q (q (q (w 0x184033832506be 0x10c4198897d064e 0xf5405487d30bfa 0x180c22883ff0f7e) (w 0x1f4c436802d0556 0x1dcc24b45fd8556 0x163c3ac87510e7a 0x15c3bf84a90bfa)) (q (w 0xf5415587d30f32 0xb430184510f7e 0x177c2dd8a7c892f 0x2a412184b30aae) (w 0x17f630182ab0fa6 0x3cc19b86e50d71 0x127424f8069074e 0x1e643bf84070812))) (q (q (w 0xcc43034619815a 0x1f6c2fe835d018e 0xfa403d861908e6 0x1c3c36b87030dc2) (w 0xc943b387570ee6 0x25f43a987550ea2 0x19c03180610b1e 0x1efc1ea82ab0fa6)) (q (w 0x1f2c016860308a2 0x179416c8ac0818f 0x2bc05884730fb6 0xfa420584070f6e) (w 0x1b8419884d509ce 0xd741b286d70d4e 0x10c43b387570ee6 0x1d543a883250f66)))) (q (q (q (w 0x163c4be80c70ea6 0xf541ff806700c2 0x1f2c01684510f7e 0x2a415587d30c06) (w 0x17b42ef402d892e 0x1f5c4ca87d28163 0xb43eb82ab0a3e 0x161c4d68406818f)) (q (w 0x17f63af8624892f 0x180e4e489ad143d 0x181e25484ab106d 0x132a30cc2cd0b85) (w 0x272230dc1790e26 0x2262312c7730e86 0x1d142c34627895e 0x1b8611a858a8daf))) (q (q (w 0x8dc372c2db04d1 0x202a389c2750e1f 0xd3c20b471f857a 0xe9c203434f819a) (w 0x116c22c80388e87 0x1d5648f871c8e8b 0x16ca3b8ca8b10c5 0x212e3b48703154a)) (q (w 0xbee17e804f05f5 0x7cc07f83910071 0x170c17ec447088a 0xcc29a485788a2) (w 0xbb414c486d806a 0x1c742664899846e 0xca4263471d8eae 0x1ade3af86b6923f))))) (q (q (q (q (w 0x14c629880370a65 0x14ce02385fd0c1d 0x16c44b1c9010e6d 0x12a426649698af2) (w 0x26b61ed8814932f 0x25a238cca870e31 0xf341ae49bb8a3e 0x3ec0a549c9864a)) (q (w 0x5bc0d140fb824a 0x12242f2414b8442 0x13340b0814a93db 0x104a0a5c4c10af2) (w 0x144c40c49f98676 0x28662368a56940f 0x16aa50ec54d0b95 0x1792511c4e90846))) (q (q (w 0x232450f4a478aae 0x294e04b87e09493 0x295e00d842f0199 0x16aa52fc01b0189) (w 0x206253ec4e9085e 0x161450f4a878a22 0x7f40fd8268952b 0x2a961a189569547)) (q (w 0x1b8a359c6fb0d65 0x1cf43824aa79202 0x160425f473b8e76 0x11f41ed84069583) (w 0xac37d86209587 0x2b2e25984e08c43 0xbcc566c4790b9d 0x82c104826895a3)))) (q (q (q (w 0x2b5623385e295a7 0x11a56bc1e9038d 0x70415645fd8bfa 0x2b6e09782ae95b3) (w 0x33a393c7670e4d 0x1cf43954add8036 0x2b7e54485cc8e57 0x160c11c81690981)) (q (w 0x2b8e0b581c695c3 0x5bc2c289bf09bd 0x3ea4dfc26f04d6 0x18c0a640fb80c6) (w 0x8be032822e829b 0x54245ac1cf1169 0x18c0a7415180c6 0x8ce0328232829f))) (q (q (w 0xf4a118c0650461 0x1c04143d380ce 0x6600280188107 0xca200bc005002d) (w 0x4c19b43298016 0xcd60098334866f 0x5a20c1c0110305 0x3c05041698012)) (q (w 0x241e12089068143 0x29f252bc28f14ad 0x179c1904a7d851e 0x2176008885c8643) (w 0xa44ec00f1139 0x17e400145f78bee 0x17ee2fd80028bf3 0xaa001c5ff0005))))))))) (q (q (q (q (q (q (q (q (w 0x187401545ff8c3e 0xae311802a8c3b 0x11a30fc62b008d 0x18cc03c40478c5a) (w 0x1e631880788c47 0x3e2315c65901f1 0x196c09140f98cae 0x48e32e81228c5b)) (q (w 0x782318c68303c1 0x1a1c10641e18d0a 0xe36366838c841b 0xf82319c6d307c1) (w 0x1b441f046578d9e 0x19663a4858687c3 0x161a32dc7470b0d 0x1d342c3465d8e96))) (q (q (w 0x78639e81e08b0f 0x1ba2106c73d0419 0x1c2437a46838e12 0x18ae384862a8d0b) (w 0x1932091c7090245 0x1abc34d464d8d5e 0x188e35786228d0f 0x18b234dc7730dd9)) (q (w 0x1d9c34b462d8ee6 0x1abe3b386ee8d2f 0x18c207cc76701f1 0x1d9c1c646318ece) (w 0x1b363b386d6871b 0x196a03cc75700f1 0x1d7c31f465b8eae 0x19de3af86768c7f)))) (q (q (q (w 0x18da32bc75f0cad 0x1d8433046378ec2 0x19e63b086788cc3 0xf82361c7610d85) (w 0x1d3c30943e18ec2 0x18e63a786388c27 0x198a321c74f0c85 0x1d3c2fb46638e9e)) (q (w 0x1b1e39886c68bef 0x17fa2fcc7310bf1 0x1cc430f45ff8e62 0x185637d86148c3f) (w 0x1b2235ec6fb0d79 0x1bec2fd46c98df6 0x11e37d80468bf7 0x185a31ec6a10c79))) (q (q (w 0x1a8433346178d42 0x1a0635086808ccf 0xaa001c6a10005 0x3400c402b8d42) (w 0x5e00680168033 0x5a00cc0590031 0x1cec2bf401780b2 0x59c45246a18942)) (q (w 0x66c50f80168d9f 0xc32368c27502f2 0x9d40bc8269123a 0xc52369c23705b6) (w 0x143236bc1490502 0xc8a374c50503d2 0x9d418646ed86fe 0x10a455f46ef85b6))))) (q (q (q (q (w 0x9440f7816c8deb 0x1ba401c46fb84a6 0x14da384c43f08a6 0x9b2398c5050dd2) (w 0x1b34267873b8806 0x138239ec4a902f2 0x1cc23a3c4db0696 0x1c22196c319065a)) (q (w 0xfd2054c0a9089e 0x1f92384c3f90216 0x9dc3ee4731812e 0x5b412b474984ea) (w 0x1d3625a84d88e97 0x15b43a7c04f0931 0x278441e47578792 0xbb42e7475f9002))) (q (q (w 0x1d9e25584be8ec3 0x181c3b9c519097d 0x2b963b3884293c3 0x13ca573c12f01d1) (w 0x210c41e8ae98a76 0x2bb628c884295d7 0x12bc0c94ae595ca 0x143437481c48327)) (q (w 0x1032577c0530782 0x14ec27a4af1812e 0x21f2579c8251046 0x105a57ac3d1079e) (w 0xf141b14af7863e 0x6fc2844af98776 0x2bf611b826895f7 0x2bfe41584691069)))) (q (q (q (w 0x2c0623684731041 0x1b0c1b84aff95fe 0x18dc0414b0390b2 0x11a4409463790b2) (w 0x12a44114b05902a 0x2c262fb86c4960f 0x23ea585c4a9102d 0xc9c1f34b0d8952)) (q (w 0xcdc00186be961f 0x16fa588c013075a 0xe44191839d0736 0x2c5636687749627) (w 0x2c4258bc6431555 0x78258cc4a9095a 0x264427a41e18a3a 0x20ba58dc69b0e4a))) (q (q (w 0x12a4255882d0aae 0x205c2ab8818963b 0x1b4a58fc4a90956 0x1f1c02a4b218456) (w 0x20242ab880a8f8f 0x128a591c4a90956 0x293a592c05f00b6 0x37c4394b278852)) (q (w 0x89c0d981e09653 0x2c520f0c1670572 0x2bc24f4b2b846e 0x12bc2a688c6965b) (w 0x2cbe176826a918f 0x2cc611b827504d1 0x117a599c60b0ef9 0x264414b4b35821a)))))) (q (q (q (q (q (w 0x15f259bc6990de2 0x37442d4b398456 0x5e40c94b3b87be 0x2cfe35b86b0967b) (w 0x1ac25a0c22b0619 0x216a5a1c13f0bfa 0x21f25a2c17702e6 0x22da5a3c7c90f4e)) (q (w 0x21da45bc4670122 0x10a41fb4b4987b2 0x2b9c2254b4b88a2 0x42401c8b4d8722) (w 0x16fc0f988571696 0x170242bc4510b86 0xbf42df4b4f90ce 0xf442bb42fd8b86))) (q (q (w 0x51c24f4b518a42 0x2d561ea865a96a7 0x10225abc0970fb9 0x108c1b24b5987aa) (w 0x2d762178a4e96b7 0x6ea5afc4ab1049 0x293a33ec0e30cfa 0x24b424e4a4f8846)) (q (w 0x2b4c58b80a0925b 0x8240cb4b1784d6 0x12ac41f4b6183fe 0x16402e819c96c7) (w 0x2d9e29e883e96cb 0x20aa4c5c4251315 0x24447b4b6987aa 0x1a2c3ba826b0b9e)))) (q (q (q (w 0x2dae1ec85f291ef 0x17ca5b6c47316b1 0x1b0c42c4b6f895a 0x2dce03e85f296e3) (w 0x21645b98b6b1479 0x269c03f85f296e7 0x2dac51e83e7064e 0x24b25bac5fd10b2)) (q (w 0xed4203492d88ee 0x2de644a865896ef 0x1022278c4f10375 0x2da5bdc3dd00de) (w 0x1600380051216 0x2de03483dd0811 0x1db4485c60d093d 0x2dfe34b829896fb))) (q (q (w 0x2e0608c806f01c5 0x1b2c01587970005 0x150c40b479786e2 0x2e1608380ce9707) (w 0x240a5c3c2bd13b5 0x5e44384b899202 0x2e2e1708b8690e3 0x1b3a597c237165d)) (q (w 0x2e0444c4b8d8a56 0x2e3e55b882c9703 0x112a5c8c6970d49 0x5bc4c04b93825e) (w 0x2e5606d843a9303 0x12725cbc2ed1119 0x2e4c2224b9987a2 0x2e6e254865a9727))))) (q (q (q (q (w 0x21825cec69b0dfd 0x10bc55f48618846 0x2e7e35c8334957f 0xcc45d0c3d5080d) (w 0x2e9602f8af49747 0x2825d3c45107ed 0x10741fa4ba980d2 0x2eb603d83fa9757)) (q (w 0x2ebe24e81170949 0x18725d8c60b0e15 0x5e457e4bb38c26 0x2ede0a48312976b) (w 0x14842bf4bb98502 0x2eee42c8ba510f6 0x2d625dec23f0531 0x259c3068a05165a))) (q (q (w 0x149c2d84bbf8bde 0x149629285ae9783 0x2f0e2658581080d 0x1b325e2c50f0b89) (w 0x14f42e64bc7895e 0x4c007840a9793 0x17c02e857c9797 0x2f3e55c8576979b)) (q (w 0x283a5e8c88f0cb1 0x2f564e28bd392a2 0x172c5078543106d 0x2f661ea87f297af) (w 0x19725edc2250619 0x1a1c3b74bdd8dba 0x1d8c34d843897bf 0x5540e881ba97c3)))) (q (q (q (w 0x2f8e1eb843a8377 0x2eaa5f2c32507e9 0x12bc43c4be7865e 0x9ac103826c90f3) (w 0x2fae090885897d3 0x15e25f6c12b0149 0x81c0fe89450e32 0x13420fec5430a3e)) (q (w 0x107c20942078a3e 0x1884332816897df 0xecc239833497e3 0x4845e686010d7e) (w 0xecc00985cd03fa 0x13442a18a850b96 0xc0c2bc41fd8a3e 0x290448087390b62))) (q (q (w 0x17340fe84cb0e36 0x147c2548543150a 0xc0e5e884be83fb 0x285a542c3870651) (w 0xc525e8c5d11512 0x1cda0a1c2c50286 0x12fc50b8bf3924e 0x2b5a5fac4ab0a7a)) (q (w 0x2fde48682b3042a 0x80610081590371 0x2fe62bb88db0b21 0xad25fdc2bd1641) (w 0x1a2a0f3c2af03ce 0xb6c1358bfd8d9a 0xb4c16a88b897ff 0xe245cc5c10b7e))))))) (q (q (q (q (q (q (w 0x216a600c2d305aa 0x1b9c2674c038666 0x22c12846e78816 0x16e2603c28d180b) (w 0x2452295c52b0586 0x4a40a64c09851a 0x303609682f89817 0x21ca607ca330ec5)) (q (w 0x13a42d44c11864e 0x305630688849827 0x178260bc05305f1 0x49c0a64c198aae) (w 0x25aa60dc0cf0196 0x8ac3774c1d88fa 0x30861158196983f 0x21da611c28f0b4d))) (q (q (w 0x23fc3524c25895a 0x309e32f816891ff 0x246c4e14c299692 0x30ae0a4830f0d4e) (w 0x30b609a812f0561 0xf9a617c1450949 0x30c647486cd0972 0x9a2619c8e112f5)) (q (w 0x11441fd4c3585ce 0xbc456985cc986f 0x30ee4c985b09873 0x15e261ec2bd0b61) (w 0x127a61fc22515a6 0x11dc2e54c418282 0x109420a4c438a92 0x311e07b8a04988b)))) (q (q (q (w 0x311c18780f31409 0x312e1c48a129893 0x3d618980f50619 0x1792177c2ef1599) (w 0x12bc47d4acd88ce 0x28cc3a848fb8a76 0x313e04f8408989b 0x102a34fc5ff0d3d)) (q (w 0x2541354c51944a 0x47c2e74c5385e6 0x1382179c2f304d6 0x14f44574c55830e) (w 0x31662348a1e98af 0xc02093c1270155 0x61426f4c5b843a 0x317e17a82ac98bb))) (q (q (w 0x952630c77712dd 0xb641874c63859a 0x1a344b389be98cb 0x319e04b8b58937f) (w 0x31a611d83d90d99 0x16c4635c9010d49 0x45c2e74c6d861a 0x12342f24c6f822a)) (q (w 0xf242824c718aba 0x102a63ac44518e7 0x11a42044c7787aa 0x11f42e74c7987b6) (w 0x31f61128ba498f7 0xd7a63fc47d0811 0x15342e64c81879a 0x31fe1ed8c7e9907))))) (q (q (q (q (w 0x16ca642c96716d9 0x238447c4c87858a 0x178a644c58f0ea2 0x59c0cb4c8b85b2) (w 0x11a42034227844e 0x25c05a4c8d87b6 0x32460b18872991f 0x2d842664c9382ce)) (q (w 0x76443d4c9582ee 0x325e5a28859032e 0x324645286cf1921 0x326620583b30811) (w 0x324c6488c95192d 0x11cc24e4c958952 0x326e1e9835c992f 0x94412a828b02d9))) (q (q (w 0x12cc2ab84e0993b 0x2fae1d48bea993f 0x3a2650c10101d5 0xa146154ca381fe) (w 0x7b60f6822e9857 0x12ac652cc4d0b1d 0x32a623e85ca994f 0x2712655c08d07ed)) (q (w 0x2f3c3ac4cad9312 0x32be27387ca979f 0x15c42e282b70629 0xc945d54cb18a1e) (w 0x2d42028a2e9967 0x16643ad89230292 0x261a5d6c325175a 0x11141fd83f506fe)))) (q (q (q (w 0x32d42338a30996b 0x2a843e34cb5864a 0x12c024804d196a 0x32d6114887c9543) (w 0x1d7430589f5061d 0xb414281490b32 0x208c5da880493eb 0x5e404b87e6976b)) (q (w 0x32de5da826904d6 0x15265cc3d1192d 0x1b1c32a4cbb8f66 0x14e44c146c786e2) (w 0x260e176886304d2 0x32f62c8889f1389 0x179420d81310149 0x330611c85f6997f))) (q (q (w 0x242634cc398d2 0x1b944074cc58016 0x33260c284da998f 0x332e43382d50b85) (w 0x384666c23d0d99 0x216432a85f716de 0x3c4105861f1556 0x173c1d8811b00d6)) (q (w 0x46e357843917c6 0xe21d8c2411809 0xfd2667c39f021a 0x1a143bd4cd1883e) (w 0xa2c146801c99a7 0x22ec4b28bc299ab 0x1cce30087329787 0xe266bc1f30071)))))) (q (q (q (q (q (w 0x93c165c2c90596 0x42466b4cd98482 0xa5a084c253049e 0xb6c11b86ef1722) (w 0x1cee2c2873a8ddf 0x2a5a5c8c51109e5 0xc742824a97859a 0x22c1fb4cd7863e)) (q (w 0x337622287c699b7 0x137266fc0ab0199 0x12466f4ce182de 0x1f3a671c06300c2) (w 0x14e42ab85790a26 0x1b34345888c99cb 0x1f2c1458ac899cf 0x33a62c283e89593))) (q (q (w 0x1f0c675c31f0825 0x172a676c46708e6 0x5844d74cef9532 0x240426085b919e3) (w 0x33ce2c484a7124e 0x19c030831f06b9 0x1c1a67bc31b19eb 0xc3a67cc96b0292)) (q (w 0x21450a4cfb98d6 0x166c0d64a158f9e 0x17d43eb4cfd8b3e 0x33fe2118cf68beb) (w 0x223c3b589d30be9 0x327415b89fd142a 0x12cc3e78535130e 0x1624253802f0062)))) (q (q (q (w 0x33fc3e18cf70556 0x252c1988a2a8beb 0x11cc67787771482 0x1842cd85e70fb6) (w 0x17d43e58cf700ce 0x6aa4feccff0f86 0x5bc3db84e90516 0x290455c8945142e)) (q (w 0x2a6443187770ef2 0x17d43e5806500c2 0xb343dd85bf0a1e 0x28ae15589fd0b86) (w 0x28ac3ed82f90bc1 0x170c29a84fd059a 0xbc01889fd0b7e 0x13f6155804b0092))) (q (q (w 0x1f1c2b485030889 0x278c23384690bbe 0x1342d0859b19e6 0x1ecc155804b0092) (w 0xd7a281ccf7085e 0x18418d8503063e 0x261a281c7c300ce 0x1f6a4c3c3fb096e)) (q (w 0x1f5c28f81fd0a06 0x33fc2fa87cb09fa 0x119c2348cdc89fb 0x16d628985b48a07) (w 0x1f4a2fac51f1331 0xfd24f1c4fd1346 0xc9467a4987930e 0x28ae28c84c093fb))))) (q (q (q (q (w 0x278c3eb802d130d 0x163c44f84c2930f 0x261e18d89869533 0x15c42e282b70619) (w 0x1ec5024cdd8a1e 0x94c4c387bf19df 0x12c0c4819f0342 0x1d4c47484c90b12)) (q (w 0x62627e87d30b1e 0x261c27e82890861 0x13ac03280610346 0x22940b084fd0992) (w 0x1f4c2c78753124e 0x76418641a189fa 0x187466685f699e7 0x129c3cc80570efe))) (q (q (w 0x1f0c2c7875307aa 0xb343dd84fd0fa6 0x1f5c016850f0b8a 0x261c3df832713c6) (w 0x333411f86cc999b 0x23a462484a707aa 0xb6c18681d90ea6 0x1d7430582cd0f76)) (q (w 0x261c3df87c30b1e 0x171415b84fd0fa6 0x278c3eb802d0a1e 0x23a40c48a130342) (w 0x1efc3e1858f0ea6 0x62627e87d3130e 0x62427e82790fa5 0x19c030835f06ba)))) (q (q (q (w 0x1eca0c4c31f0636 0x133c21283b71362 0x105420d83310996 0x119c0c484a70122) (w 0x1f4c2c78759112a 0x30bc43d41a189fa 0x15c3bf856f0a46 0x30be21287b31363)) (q (w 0x26c4186807b1569 0xf5c16c83e90ae2 0x33b43ed84850bca 0x216430f86f9185e) (w 0x1e64031806100ae 0x119c1ff89870f7e 0xb428785c5056e 0xedc29c89e30fae))) (q (q (w 0x15c62b883109363 0xb428785c5056e 0x48408b89e30fae 0xc3a4d8c2091362) (w 0x1f4c0908117050a 0xb42e282b709fa 0x2ca08bc9e30fae 0xc00c807d0292)) (q (w 0x45c555817d02ee 0x230421286170f66 0xecc19a84130d7e 0x1dfc4d884cb0662) (w 0x6241ff879900ae 0x22543a988e908ce 0x1d6c30689230eb2 0x6842c7875d0c16)))))))) (q (q (q (q (q (q (q (w 0x261c3df8a99064e 0x13f43e989ff0a1e 0x30bc35c40b3894e 0xecc0d0c3350826) (w 0x2cc26784cd0662 0x129c54c89ff064e 0x2254233818907fe 0x163c3ad860d0eb2)) (q (w 0x13f43e989870f7e 0x133c19881a08167 0x6241ff84a71362 0x22543a988e908ce) (w 0x182c3ad860d0eb2 0x13f43e9858f0eba 0x2dca0d0c521076e 0x1ecc08b827f0302))) (q (q (w 0xecc0a98413084a 0x68426584cd0662 0x1e6402b877f0a1e 0x22542338189094e) (w 0x163c3ae860b0eb2 0x13f43e989870f7e 0x12dc04241178166 0x2cc08b84bf13fa)) (q (w 0x163c3a98927094e 0x1eea059c4fd0fa6 0x45e18782db059a 0x109453641a18292) (w 0x1f4c67b80b30312 0x14444ff40b389fa 0x13f43e984a70313 0x1f2c25980850f9e)))) (q (q (q (w 0x2f12059ccf70166 0x298c18644fd859a 0x261e1bf84448c2f 0x15da4d8c2e71119) (w 0x29ba4f1c3a9076e 0x2cc223858b0482 0xba42a985cc93fb 0x29b61db8b7694c7)) (q (w 0x25f2537c2f10b99 0x8a42bc4ab587aa 0x89465a45278a4e 0x2f1613c826e96ef) (w 0x1841468a9b0199 0x3363e183d500c6 0x1b8a54dc07b1479 0x2cc2c54c2f951e))) (q (q (w 0x33362148912996b 0x33b6272818d0345 0x338e147842f19c5 0x287c630c96718c1) (w 0x11cc1ea8ce30f66 0x338e66687bf0f86 0x33d6274842311cd 0x109c4894ce399c6)) (q (w 0x33fe273893a99ef 0x2cc29c85430f96 0xb9c2e6896f0f86 0x9e42c8875111c2) (w 0x25ea671cce30fa6 0x11b44b548ed91da 0x1c72681c9751a03 0x27f2682c4a902f2))))) (q (q (q (q (w 0x17f2683c96b08ce 0xc429b42238446 0x2b7c50b4d09805e 0x2b7c1bf8a3a95bf) (w 0x342467187b705ce 0x1343eb8d030f8e 0x2b7a51dc0490096 0x28ec3e78d038a7a)) (q (w 0x147c67187b705ce 0x341c3e34a3b8fae 0x124025804d1a02 0x247a683ca3b005a) (w 0x293421786b1019a 0x126c5d285fd03b6 0x18243d9814107a2 0x2ee407a8313061a))) (q (q (w 0x8ac2a4854b19ba 0xb9c3cc80570efe 0x2ae44b38711005a 0x1f4c3be860b0ef2) (w 0x341c3bb891b0b22 0x28ec67187b704ea 0x2b7a066c5430f96 0xc3415b85c50a1e)) (q (w 0x28ec016827505ce 0x338c3db822b019a 0x11cc52687c2923f 0x247c35188e10ba6) (w 0x133248fc0cd05ce 0xb9c25481790eaa 0x28ee29189a68eab 0x1f2c48f88ed0fa5)))) (q (q (q (w 0x1edc13a80cd0eaa 0xa0c2c840cd99c6 0x274c67884c091db 0x173a48fc5190956) (w 0xb0c43d4adf85d6 0x33c61c584a499c7 0x7660ec81df0629 0x174a560cac107cd)) (q (w 0x23343e14d079486 0x622466c091012e 0x2bc43e141898956 0x138423383310686) (w 0x1f3c684c5570bca 0x16643a889650312 0x342e05980cd0fb6 0x10a4271832b06c9))) (q (q (w 0x18468587d31a1b 0x2fcc6724d0f80ce 0x8ac28f84ab097e 0x155c3db87d70f9e) (w 0x136c0d385e7064a 0x10a427185a306ca 0x1f6c033806500c2 0x32f20d3c0b3019a)) (q (w 0x31c3e7824317ca 0x34242cc8753124e 0x1f4c2cc875112ca 0xb646878161034e) (w 0x2cc06687db04d6 0x69e36686e2818f 0xcc43e7840b0956 0x136c26e83d50aae)))))) (q (q (q (q (q (w 0x1f6c52684e30f86 0x2f963df80b3019a 0x2d6464c847516e5 0x1e6402b877f07aa) (w 0x14442bc4b7382a6 0x155c3db87cf0322 0x137427084e70a72 0x25945b987c30686)) (q (w 0x16643ac87511572 0x1efc5f287d31a16 0x2fa413580c705b2 0x2cc06687db02de) (w 0x2dce1928364818f 0x1b8c4938a15097e 0xcc43e7840b0a22 0x1f0c26d84dd0aae))) (q (q (w 0x19c0308a4d09c6 0x285605980cd0fb6 0xcc41a1840b0f85 0x90c5108cbc97e7) (w 0x2fcc27085570f9e 0x1d4c3a8892712ca 0x161450a87d30b32 0x19c03080c70b06)) (q (w 0x1f6c13b80b302de 0x2ae432540c7819a 0x1f3c3ac85110312 0x14e42ab85990f6e) (w 0x137427087d309ce 0x25c3e18343149a 0x1f6c13b80b302de 0xcf426e464b819a)))) (q (q (q (w 0x1d742c987d309c6 0x9dc32580c70d26 0x2712063c0b302de 0x155c3e782431442) (w 0x1f6c033806109c2 0x1552325c0b3019a 0x1e6402b85558e66 0x12b40a984c08e67)) (q (w 0x19863308168942b 0xc82510c241110d 0x14443eb87cf0aae 0x3343ed850f0a3e) (w 0x19c0308d0c8643 0x21bc370826c99cb 0x9dc46689c30ea2 0x33943e980c70166))) (q (q (w 0x233619e84d88dc3 0x19d46104ce58166 0x30bc3eb4d098e2e 0x169404b85e717e6) (w 0x1f0c1ea84e30516 0xc8437087bf149a 0x3392617c0cd0fb6 0x61c5f24d0b89c6)) (q (w 0x1f0c370804b012e 0x25b426246e1949a 0xd7c04b832504da 0x1b844898c2f010a) (w 0x138c063806700c2 0x12ac1908a4d0f86 0x1f6c68585570f9e 0x8d465a4085819a))))) (q (q (q (q (w 0xc8413b80848643 0x90c5b989c4810b 0x1f3c2c98753124e 0x18413f8ce50aae) (w 0x1f4c06687db00ce 0x13543254243810a 0x12c0c3427f89ae 0x1f0a190c0b309c2)) (q (w 0x21bc0638343137a 0x1edc14385930ea2 0x2143e9824309ce 0x161404b8bf2818f) (w 0xc841a180c70f86 0x1d44493896504fe 0x1edc14385930ea6 0x2143e9824309ce))) (q (q (w 0x101c18e8502810b 0x12c024804d0f86 0xcec3e183d50662 0x163c3a88965005a) (w 0xb6c4fa40c78f7e 0x143c2e282cd0f76 0x119c5174243805a 0xc941ae8431197e)) (q (w 0x1840638243097e 0x1f6c25480ad00ce 0x2143e5858d019a 0x1adc1ff8334818f) (w 0x5a41ae865f0862 0xc941e781d50322 0x12fc2bb8579142a 0x2b40338061114a)))) (q (q (q (w 0xcc44cb8ab90b1a 0x1d6444a84a90996 0x90e04287cb0b1e 0xc5413fc5750949) (w 0x171415b8149050f 0x183401682430a1e 0x14e43ae860b0eb6 0x1f0a063c58f018e)) (q (w 0x2792121cbad1966 0x12fc19283f51542 0xb425481491962 0x1f2c2c7875d0c16) (w 0x12fa190c0c7010a 0x2143e584a90486 0x171415b81168487 0xc8426582430a1e))) (q (q (w 0xb425480c70292 0x1d743058759112a 0xa1404287cb0b1e 0x45e1458a22818f) (w 0x223450b87c30f6e 0x1a9c354868d1572 0xb6c2f0830f0a72 0xb343dd8a1b046e)) (q (w 0xadc287804b0092 0x179c2df85c304ee 0x52406687db005a 0x253a063c0c70fa6) (w 0x253449242438516 0xc9c15b89cd140a 0x10a43e187bf13ae 0xc8605685a70846))))))) (q (q (q (q (q (q (w 0x25c19883d50dcd 0x10a43e1835f0f7e 0x19c03084230b42 0xc9404287cb0952) (w 0xb643058bb88863 0x14e426785e10e46 0xd941ae8ac90662 0x58c19081790862)) (q (w 0x90c3db822b171a 0x24240b0806700c2 0x1f5c28f84bf064a 0x2143e584a9018e) (w 0x2af2190c0cd0fb6 0xc8619087d3018e 0x9043dd82bd0da5 0x18467e44318456))) (q (q (w 0x13a41b244d580ca 0x10c43db84d509af 0x18419085ed0b16 0x24240b080b300ce) (w 0x1f5c28f84bf064a 0x2143e584a9018e 0xb6c67d85b0810b 0x9043dd82bd04ee)) (q (w 0x2b3424f40c78292 0x2cc063858a8643 0x2692059c7d70a3e 0x3343ed80b30bce) (w 0x31e042888f0eb2 0x170c15b82770341 0x31c04287170c16 0x185a042c0b3005a)))) (q (q (q (w 0x1d643ae8ab90c16 0x1f6c141858f0456 0x22c56e40b3819a 0x2152063c2890856) (w 0x27f43e341a185b6 0x1f0c5ac8c7908ce 0x297c0678091084a 0x1840258049009a)) (q (w 0x1ecc06387bf0512 0x1f0a026c063010a 0xc941ae8425140a 0x254c2548331097e) (w 0x68c273816f0f96 0x13403d824d035a 0x1d4449388e912ca 0x19403085990ea6))) (q (q (w 0x31c3df828900ce 0x9e403180850f66 0x143c15b80b30f6e 0x13601685bf0b86) (w 0x19e47489271581 0x2362026c04d0fa5 0x22c12a40b38122 0x1f4c0268abc8863)) (q (w 0x1a7c163404d8bda 0xc3407a822709ab 0x15c3bf82e302ea 0x182c3ac86730b5a) (w 0x140e026822b0eba 0x5e430780170335 0x26dc28187330bfa 0x15e427683ab07a2))))) (q (q (q (q (w 0x8ac28785350afe 0xa2416687b70b8a 0x1e6402b802f0062 0x2ae401680850f66) (w 0x1d7430587590ce6 0x1f4c066804d0b1e 0x1d92018c29304e6 0xaec4db85c515ea)) (q (w 0x8ac0ba82b70572 0x1e6402b877f183e 0x1d7430587591572 0xa243db450384e6) (w 0x8dc16d82690a06 0x1ecc13980310f76 0x1d44437802d010a 0xc63e9804d0b1e))) (q (q (w 0x171428788a5195d 0x3140b0824d0a07 0x5bc04881ab0346 0xb6c11b826904d6) (w 0x1ecc032806300c2 0x1d4c493802d010a 0xc42c7875110de 0x15d602687d304f2)) (q (w 0x249c01682cd0a05 0x1343e9858f0ea6 0x5840d585750f76 0x18403280310346) (w 0x185e16685c48a07 0xb42c184fd0981 0x229453c464b809a 0x2a5c2e281c70a1e)))) (q (q (q (w 0x12c01782cd0482 0x163c3a98927005a 0x93c0b087d3009a 0x13416c82cd0482) (w 0x1a7e2ba87bb0062 0x192c0b082cd049d 0x5bc34f8269046a 0x249c2ba87bb0a06)) (q (w 0x163c3a8886f0ea6 0x1343e982790062 0x16141ec8b168a07 0x285c1d583e9140a) (w 0x22c28787bf0c12 0xbc3a585c500f6 0x2143d9879900ae 0x2ae43a988e9005a))) (q (q (w 0xc43a8886f0eb2 0x8ac18682b7136e 0x1d7430585030f6e 0x1343e982790b1e) (w 0x9040b6824e805b 0xb416d87bb059a 0xc4026802f0a06 0xa3c67681ac805b)) (q (w 0x1ecc03280610096 0x2aa017c02d010a 0x12406280cf084e 0xb4146806300c2) (w 0xb2018c0850f66 0x12604287b3085e 0x30f4025cc6b183d 0x179c3eb804d857a)))))) (q (q (q (q (w 0x2143d9804912f2 0x1eec06687db005a 0x92401787b70482 0x147c3eb402f8062) (w 0x91c017850f0b8a 0x32d401682ab0062 0xbe0b788f0805b 0x94a018c73b143d)) (q (w 0x307a024c08b0512 0x2efc3b64057857a 0x23244a140618ed2 0x23a45094063881a) (w 0x2161768afc80cb 0x1b7a062c471080d 0x24ca066c0b50c9a 0xb402a41ad805a))) (q (q (w 0x712281c98d0557 0x17c5f545758426 0x193625789de8c97 0x2e4234fc3c915dd) (w 0x1e345a346df8956 0xcb618d832c8dc3 0x300a399c0111689 0x24649473b8026)) (q (w 0x1e662c18cc28eff 0x117622e803508c1 0x11862b280530acd 0x159601680fd0071) (w 0x26c22b3c4ed13c1 0x14445fa47b384ee 0x1eee11b89828f6f 0x6aa3dfc21b0555)))) (q (q (w 0x8742b447c38422 0x12442ae85de8f8f 0xccc3498aac8f97 0x1f3e1ea84970b0e) (w 0x11923e9cb7914d1 0x113422281010736 0xe3c1e947d78632 0xe5c232438f8772)) (q (w 0xe3c22684450202 0x5bc11081a48773 0x12a42fa41a582c2 0x215625484be8fb7) (w 0x23c613b82db170d 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1841990940500213764),(2,153935386189829),(11,17716936713),(12,17717067785),(21,15089778950057228369924),(22,145),(23,1044962122310475815),(24,846844682090599979853438828569),(35,14942214005766452543494),(36,959364588507529369),(37,209460992106537),(38,68726724976681),(43,175930249535529),(48,1715923140913831961),(49,4685896380920652873750),(50,229254013558852),(51,229255422844996),(60,127242468005662085500534803),(65,1243008891927830546),(66,1396185707433099302),(80,10256777031044749778962),(84,71939757254721205549359317),(88,1148556460089524446),(89,1148538315932745751),(91,1540282755445858323),(98,1540278906820091974),(99,117109331067033),(102,12580931677442910896148),(122,1441185969377509405),(124,15384854791045540691988),(125,10805797016),(132,8744675526429327523984),(139,140754200223913),(141,4650225346454036132294147698375858083441197060),(145,129660762420795607546544150),(147,14362615959),(161,11806479187917081387033),(165,61151749790213162246091973502608138338),(166,10805821596),(167,10805821592),(168,10805805208),(180,1315075283132653602),(193,10847144907794660253730),(196,8121049124),(201,1612358492768493606),(202,1441184869865824288),(204,8053252101),(208,170428262187030),(210,8560118005444689322021),(211,188572821504050),(214,113262516822174),(221,1342130966160039973),(236,1441211807900737568),(240,1914088669464338473),(243,855786745484386458),(246,12685025454),(254,8523849831),(256,1342104577746755623),(259,3022973),(262,128452426897000134244384806),(273,117570913870297109673148422),(275,1333096279047479334),(279,11879694508),(280,11879694504),(281,11879678120),(289,17181909161),(319,193521361756192),(323,12987949039699693600800),(341,13825851550),(357,112162871140496),(375,210015244214303),(377,14094708658021329158175),(381,17047216314),(382,9445872498505571590288),(385,486442641329258546),(386,193520355237949),(389,4612172455021604470804),(400,1585407272540422176),(404,178126521466949),(406,1135037963753398469),(410,179226167328839),(411,179227241070663),(423,70427898954367077646016662),(454,15385070990219155161156),(455,1712331),(456,140754468577483),(472,959370087273791641),(476,1135029166586626257),(489,14027440332),(496,14499546213186808733714),(501,186922815889413),(536,959370086669648025),(558,138553297944788),(560,139654017663206),(587,3615985224646304251954),(616,24764194924),(617,68726859595856),(618,307032101584110996091390001156),(619,9187451440589232742536),(632,90069069184355891866329122),(638,139102986395757),(641,8781695141208057561246),(653,195720251088973),(658,25502392397),(659,202318529019949),(661,25502392365),(664,16913375466),(665,9777125665127778091014),(682,2555858464789129534723152861593606),(690,112161730027669),(691,1603407919570575428),(696,11806416166660296114208),(698,102266125508775),(707,237501088940082),(715,3080313),(730,563008782998323268),(731,210015244632151),(744,1720444884026638395),(759,3449173),(760,1441182670104338464),(761,1769933346462285828),(762,8389410884),(763,1787947744971767812),(764,1805962143481249796),(765,1823976541990731780),(766,14351918195407746891782),(767,14794631044877875544068),(768,15089787958356128956422),(769,3615985224646304161817),(770,1148557009912447198),(771,15705358435),(772,202317387923497),(773,3547457),(774,3514721),(777,3252489),(778,3318025),(779,139104060407995),(780,140754468700347),(781,272377942098515861688663031849),(782,14610163604140780027908),(783,14794640053176776130566),(784,14942204997467551956996),(785,130869245464505973024653331),(786,227055728476219),(787,33249408106538926386593830),(788,1630386),(789,15827576648814569930772),(790,124825059142337090847719446),(791,22817710085),(792,126034501461787381667807268),(793,15052948535398095282194),(795,1582141848636421320928960001998854),(796,3252501),(798,3350805),(799,3186967),(801,3252503),(804,3449113),(805,14462675240287337824262),(806,1612358492768493638),(807,3186971),(808,3219739),(811,14351972260597132320786),(812,233103042428978),(813,231453774987314),(814,235302065684530),(816,1769938845497073698),(817,3252517),(819,3350821),(824,3449129),(825,3481897),(826,3547433),(827,3186987),(828,3219755),(830,17614096474918247351157474233877225490),(832,3350827),(833,3514711),(834,3514715),(835,3547451),(836,188574767890526),(838,3449143),(841,3547447),(842,3383611),(843,3416379),(845,3383643),(847,1058470172212977850),(848,486440442171621408),(854,21542715424),(855,3416411),(857,3318085),(859,3187015),(861,1153061708111864030),(862,3318087),(864,3187019),(865,3219787),(867,1274576973897236555),(868,3318091),(870,229254751731762),(871,1603340847884378153),(872,6937317024745032777343609151553577),(873,463903750927810601),(875,1441184869328953369),(876,441399498229973028),(878,3514709),(879,199018987479114),(880,569483248557709473859642834972),(882,1396148323836379174),(883,31133455808773400576704534),(884,1071985919098699949),(886,1058470171944468676),(887,270248416456818729),(890,136904701550776),(893,101167016509588),(899,25703464992),(900,118761551593629),(903,170428262187046),(904,3449189),(905,170428262064166),(908,3023207),(910,1896075923175522342),(911,1053944575775555645),(914,3383659),(915,3416427),(917,3481963),(920,981868287690989591),(921,255039223659079492821659549700),(925,2089303612203088261587729672962052),(926,1032550203062307902871061282857),(929,12617996332616565530703),(930,1139532216055201936),(931,1071983720075567270),(932,11275534393),(933,846777896559509652),(934,130857454854342),(935,1144036915261587631),(938,69826371182633),(939,1144045712428490966),(943,13209012797536503578694),(944,210015244501051),(946,202326044966953),(947,195720318378052),(952,572017633063993403),(953,1603350194002083908),(959,22971103372340579086237702),(971,2150128559605563366727380833026052),(972,15386372533258498916356),(985,1396185709312098329),(987,69826169569321),(989,945879890288464348213743673400),(991,131405465313438),(993,70124745022643199228035208),(995,1076488969238724799),(997,1153061708111732943),(999,140212620121136942168407401222328949981188),(1001,3948067156417036468274),(1003,1135029166586626245),(1005,8389451844),(1061,230905831211037),(1062,118761551593625),(1063,9482765994898857951380),(1064,130857723322565),(1065,4464553466435654320178),(1066,195720318345284),(1067,77380587629354282248519824),(1068,14462598659850004201478),(1069,193132550029958606017521565700),(1070,31132717722809079288692740),(1071,124259512475844),(1072,136904701624535),(1073,210015244632123),(1074,1148538865957069002),(1075,1139541013624488080),(1076,3375225),(1077,3137657),(1078,15906717853),(1079,3383607),(1080,4464575970687949619241),(1081,188180185409898270404082974724),(1082,129758144454826),(1083,1751918947952803844),(1084,196819762864166),(1085,14499483139698522718212),(1086,1582216129875072045039775274549252),(1087,1148557009912316094),(1088,9335119983614021296272),(1089,1139532216457855120),(1090,23623090201),(1091,15772475570),(1092,130307899932843),(1093,11437445230550160130089),(1094,11437373172956122202137),(1095,3481957),(1096,1148548761293119647),(1097,186926976639058),(1098,3481959),(1099,2941239),(1100,1414200106009714714),(1101,2089303614318450173478051860496388),(1102,31133049939847739665940484),(1103,3088741),(1104,27717001310),(1105,7010609527555657932954),(1106,195720318345252),(1107,1067464723593920656),(1108,1076469725167599760),(1109,3121515),(1110,1630371791967707210),(1111,199018987479082),(1112,9408915964909761839248),(1113,2711877),(1114,1342104578082299938),(1115,1121514519010205719),(1116,1153060608667066512),(1117,3383655),(1118,118211795796118),(1119,186923084324869),(1120,3252551),(1121,25994783133570890270375942),(1122,1044962122311327910),(1123,4685954936513512489010),(1124,3137879),(1125,108211478892380371997573199),(1126,130857454854370),(1127,27649843256),(1128,24093073464),(1129,140203706269759),(1130,3088681),(1131,23891599365),(1132,1148538315932745878),(1133,3088753),(1134,3088743),(1135,544996034964373574),(1136,3383679),(1137,3137913),(1138,572023680042254392),(1139,136904768684201),(1140,3416405),(1141,2924885),(1142,25233924137),(1143,544983389372350484),(1144,175930249535513),(1145,544969643530698774),(1146,986406529182982294),(1147,125736255201705019729969202),(1148,210015244476478),(1149,481941790480810025),(1150,1121523864994226360),(1151,21542969404),(1152,3416445),(1153,25502392379),(1154,210563859578928),(1155,139100973129882),(1156,195721459195940),(1157,28790472736),(1158,104466222637210),(1159,2892117),(1160,210015244378174),(1161,16711876777),(1162,140754199969945),(1163,21542936632),(1164,3088705),(1165,3449209),(1166,2629943),(1167,14021128878653619282027),(1168,136903627808937),(1169,3514649),(1170,25502392380),(1171,3416421),(1172,572023680512278584),(1173,18858582072),(1174,210030344265807),(1175,2891897),(1176,382849953355268116),(1178,193520154107929),(1179,194072326029406),(1180,8523817070),(1181,1071984270166999255),(1182,1153061707843354831),(1183,1153061707843297487),(1184,851281496589574292),(1185,210015244443710),(1186,196821105041446),(1187,196819494158374),(1188,196819964190790),(1189,196821105041478),(1192,3137893),(1194,3113085),(1195,1071985919501590726),(1196,195729781760005),(1197,56630687997957),(1198,190221619224602),(1199,8154420255614764990628),(1200,16712007833),(1201,3121521),(1202,3383639),(1203,3449175),(1204,563010433809088560),(1205,25636626526),(1207,25636626519),(1208,1121523864993988761),(1209,3137917),(1210,25703719020),(1211,140754200363161),(1212,140754200232089),(1213,25636626542),(1214,66526158405700),(1215,210015244443707),(1216,1071983720074371111),(1218,3407993),(1219,129207516233947),(1220,2924665),(1221,127008022667414),(1223,9335052420824390123678),(1224,57491281268285435705404506314727538692),(1225,3121273),(1226,8389599340),(1227,196819964190758),(1228,68726725296196),(1229,207263646760980),(1230,209462670016532),(1231,25502392427),(1232,27985420395),(1233,1024121),(1235,14315015698961427202052),(1236,1071983720075411625),(1237,1261038683667218452),(1238,981901272838471763),(1239,101167016476733),(1241,193520355377177),(1242,196271215042620),(1243,175925618933791),(1244,210015244607591),(1245,68726859202608),(1247,1042417452724886891449029165078),(1248,1441185969377484837),(1249,25233924121),(1250,23891632196),(1251,4685968424769855832102),(1252,972886380290646085),(1253,12987949040799339446304),(1255,10330361346455935025160),(1256,1261055728177848340),(1257,208915598762044),(1258,210015244607575),(1260,2547993),(1261,1441185969646010393),(1262,1724210337328127398455371941068804),(1265,202317388046415),(1267,1396148323836379158),(1268,11806488197316097802265),(1269,11437373171306854760473),(1270,1148548761561784510),(1271,1612349146651181097),(1272,210563725279268),(1273,210015244476475),(1275,195720318378020),(1276,14899937495),(1277,544994935116857380),(1279,66527702040612),(1280,222852783929093828117788753924),(1281,140754602934383),(1282,186922815889428),(1283,1053958869426741332),(1284,140754200363177),(1285,1139532766214004938),(1286,1044949475913695303),(1287,210015244607582),(1288,193520154107984),(1289,186922815889476),(1290,195720317820963),(1291,202317522370601),(1292,69827109437531),(1294,1720444883825385566),(1295,1540282755446358041),(1296,15772475579),(1298,3088727),(1299,22884892697),(1300,51682885648409),(1301,1603350194002083876),(1302,1333096278779019272),(1304,8120942617),(1305,227055728476210),(1306,2810167),(1307,1071986469458731210),(1308,196819964190755),(1309,14315164335341316472836),(1310,544982289659396116),(1311,210562181644356),(1312,3449191),(1313,3137895),(1314,3137847),(1315,1148547113099706558),(1316,1724930340168548377),(1317,136904768676024),(1319,140754200355031),(1320,195728975347780),(1321,954846689725415447),(1322,197370860912734),(1323,1121489226686472342),(1324,140754200223897),(1325,210015244632158),(1326,1117009817992757397),(1327,6789163015433339715732),(1328,2892073),(1329,210015244574767),(1330,1925298),(1331,195721459155012),(1332,196819762864198),(1333,972894631460651144),(1334,1540292101295194191),(1335,210015244632111),(1336,1612349146650796070),(1337,3416189),(1338,3121505),(1339,15975132595802635272200),(1341,1144052860529082552),(1342,140754199847065),(1343,25703718972),(1344,14056914439506498437162),(1345,3121511),(1346,178126521458757),(1347,128657088421972),(1348,3137905),(1349,210563859578960),(1350,8389599288),(1351,27985420396),(1352,2892119),(1353,140754200363221),(1354,1540282755446104089),(1355,139100973129898),(1356,66527030706212),(1357,671102870636609592),(1358,140754200207513),(1359,1851579),(1361,1396146674166276143),(1362,1071985919501590743),(1363,3121495),(1364,33249260510085932840009798),(1365,14610172612439680614406),(1366,51509674140279809373863337462081830916),(1367,1535761561552306198),(1368,1544768760807047190),(1369,4685896380921458081817),(1370,66526292648004),(1371,127008492937429),(1372,3481969),(1373,572013783833690174),(1375,136904701313177),(1377,1540300897656692806),(1378,572013783833788466),(1379,3023169),(1381,1071985919434211494),(1383,122060489154714),(1384,25636626463),(1385,1396176911138701359),(1386,140754602672223),(1387,130307832791211),(1388,8670825501939333480621),(1389,8228103644170304241823),(1390,7969822195093433688212),(1391,210015244501023),(1392,107605171330657843182632964),(1393,1053937981793312933),(1394,13135225823437870047300),(1395,122608030023835),(1396,13355929156956256485450),(1397,896345363866272971666406260810),(1398,1144042956669296749),(1400,1540282755446259737),(1401,896339319089528878440542552106),(1403,124809067028630),(1404,1044957723593662600),(1405,8781713157803979694253),(1406,1396149973305196582),(1407,139652608213087),(1408,119861129764959),(1409,262466865186225998014206574598),(1410,981902380738797652),(1411,126458199302230),(1412,1490710169565315076),(1413,126458065084500),(1414,495452589362921513),(1415,186922681647181),(1416,3763473600043745951748),(1417,1153060607996043462),(1418,210563054059570),(1419,3456766605433942619774236212266476973188055046),(1420,445897599560597508),(1421,4605253625684767295239665535438140985753780228),(1422,1148549311249539162),(1423,1148549310846885972),(1424,56628875845673),(1425,1148549309102055482),(1426,23623090193),(1427,140754200355029),(1428,15121510061273519655428371307101732868),(1429,210563054059579),(1430,1585318747558830101),(1431,1396185707433099286),(1432,1396149973305073702),(1433,3137857),(1434,995415378645057725),(1435,4683302148164747874172463977097869418901323780),(1436,202317522141225),(1437,15121652085187000624538223610226065412),(1438,1612358492768493609),(1439,2679109),(1440,1441185969646010409),(1441,98228100742947845613682694),(1444,14351949740946371952644),(1445,1139547609620979860),(1446,633901772900444095246415380636),(1447,9445872505650249171088),(1448,24696963149),(1449,23623090205),(1450,1896069325031907378),(1451,756688306120753175),(1452,1540282755446382614),(1453,9187523502032366895240),(1454,140754200354969),(1455,128657222557782),(1456,10920972421984172711972),(1457,136355146301539),(1458,1333096278779002897),(1459,1117021358972141679),(1460,1144031961552691283),(1461,14499523693536048365572),(1462,1540300897388240918),(1463,1769969080590188548),(1464,12212095882857438904326),(1466,3791291394540425290104393029911012724640366596),(1467,193141617527008043445176549380),(1469,1540282755445907475),(1470,25569247264),(1471,15384863813639971684378),(1472,777511578627379995671464738839),(1473,1035944471051493460),(1474,66801121355896757796634760),(1475,11806479191216354689049),(1476,27985420347),(1477,11806488233050225704985),(1478,1603350193733214249),(1479,8191336271657602695258),(1481,120960977551519),(1482,12765570287405265018909),(1483,93696436884974090198597657),(1484,23623090253),(1485,231454110531634),(1486,2892123),(1487,215510051045447),(1488,1540282755446382662),(1489,1540340480276619349),(1490,24482445145825900224364548),(1491,1139531116745236628),(1492,10256777031044749778965),(1493,120960709206212),(1495,23622975519),(1496,2892097),(1497,9777116656828877504516),(1498,767592345487607791976542830633),(1499,1441185969377509401),(1500,1441185968840581145),(1501,61146069952911363025638869153819443204),(1502,11584834534455803854867),(1504,208915598377005),(1505,15237506057474258165830),(1506,1396182409099395094),(1507,1878059875398467634),(1508,210015244607550),(1509,188022327492615),(1510,24696963089),(1511,207265324695632),(1512,4685968450061173481513),(1513,196271349260382),(1514,69826169782340),(1515,1720503715952058462),(1516,954855485818429480),(1517,1441185969646010415),(1518,187473309876274),(1519,3121467),(1520,1715923141182242890),(1521,1558297154224300058),(1523,120960709206221),(1524,1396146674166259734),(1526,10403119255),(1527,1121518367436087494),(1528,188180185631299740482142339076),(1531,8744810636617775988890),(1532,544996035299770424),(1533,68726389432361),(1534,170980635459634),(1535,3615931166055868022806),(1536,139101912670352),(1538,959370087072415897),(1539,1121513417821536409),(1540,17181909145),(1541,14966595740),(1542,105015844126875),(1543,209463542431794),(1544,1724175665335251888982071854546948),(1545,136903694680233),(1546,28790472729),(1547,113812272791710),(1548,1153061708111863998),(1549,7969822187946138304648),(1550,210015244476503),(1551,175925887459369),(1552,1333096278779019300),(1553,1153058408301404313),(1554,1751954682080706564),(1555,1747420847360221218),(1556,210474893512765293103008497668),(1557,66524614721561),(1558,1004406083547381919),(1560,1878060973702135858),(1561,27717001326),(1562,1396185707231723558),(1563,1139531116543770772),(1564,14094708658021329158191),(1565,68727597793340),(1566,208915598770235),(1567,13578199813512101249071),(1568,23623090207),(1569,25636626511),(1570,122060220342422),(1571,1531271707766530077),(1572,102770500975310554949681181),(1573,1531271707766693965),(1574,207264519176242),(1575,1540282755446358047),(1576,1697904893777985558),(1577,11437553313642279329817),(1578,8781690634857772073128),(1579,199020128329770),(1580,1540281106178916377),(1581,139654017310878),(1582,8781695141206178521257),(1583,9408686257138100986026),(1584,23019380823),(1585,1139513522008653972),(1586,1441256888146001952),(1587,1540282755446382617),(1588,229254751756307),(1589,3121473),(1590,4612172441276031369264),(1591,210015244001311),(1592,1148547112294277310),(1593,8707921672963121340618),(1594,71335294344912241560248522),(1595,1540278907021344790),(1596,188022595969046),(1597,1720444882751512638),(1598,24482555826290342481674244),(1599,1540300897656692758),(1600,1044943978355556433),(1601,1720444883825385534),(1602,1896085267950510102),(1603,25502392349),(1604,69827109281854),(1605,140754602934335),(1606,188022595969094),(1607,10330568525233403404308),(1608,59152836567704569920745339799581278212),(1610,267919925828286292564210859373809248666995222676291588),(1611,193522570027088),(1612,1540278906820091926),(1613,7969921293529239814280),(1614,1121499673255051412),(1615,1148547113099509926),(1616,121510665896091),(1617,103916332368027),(1618,66527030820914),(1619,66527634800690),(1620,1720444884026613847),(1621,120960776315037),(1622,8121049156),(1627,6288116494234483329109414275072041),(1628,193522570027085),(1629,927837191354384408),(1630,66527634686008),(1632,1787957090820603908),(1634,23891640325),(1635,93701049016884614824083494),(1636,8781695141208057569449),(1637,9445872506752915439760),(1638,16711852201),(1639,1067474620406661264),(1640,1121517267924459716),(1641,3137883),(1642,136901613977737),(1643,130857723322567),(1644,918837140670152848),(1645,120960776315033),(1646,96723400612524579241836600),(1647,65289890294403826093072520),(1648,1044962122311188519),(1649,118781573805462852466769924),(1651,29621892683356498305630233),(1652,186922681393172),(1653,124809469690071),(1655,186926976655445),(1656,193521361985568),(1657,11806407133622383869997),(1658,16711868585),(1659,136903627448473),(1660,8523595801),(1663,1071983720075550889),(1664,25636626523),(1665,572016533485109289),(1666,231454580465705),(1667,1616862092597116990),(1668,1607815856048619556)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475784,get4 s2475784 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475784 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ce0a482770171 0x3a24a6c03308c9 0x253e22684450202 0xf544a9cc0f0b5d) (w 0x1dce255877292db 0x1d524c1c4e309b5 0x240461e498d8a9a 0x26c64b98760934b)) (q (w 0x2e54160849b0c55 0x22d41b780df00fe 0x19e43618b6b0be6 0xf3c0fc8ba510b2) (w 0x15dc2bc815503a2 0x1464255851b0982 0x2ae43b487110eda 0x22bc45687630d36))) (q (q (w 0xb064cf876b0e56 0x1752315cce310b1 0x175617686cd0eea 0x2e9233cc9731879) (w 0x22843b149738282 0x9c24dec5af1143 0x2ac24e6c2ed046e 0x31324ebc2ed046e)) (q (w 0x16544efc3d5046e 0x27965c4875293c3 0xb0c4fac2290619 0x5e40bf816893fb) (w 0x288e19f84129437 0x1792517c12b01d1 0x139c4624a4d8ac6 0x1fc06c8622918b)))) (q (q (q (w 0x16fa06cc87b0be6 0x2d3a311c02d1996 0xb422a84571802 0x71610a81c494f3) (w 0xb6c550c2791559 0x7160e285089563 0x150c55ecd071289 0xed42a38bba9583)) (q (w 0x2ae444a84cf099a 0x3d457e82b90d1e 0x2b2625489b7061a 0x148429187990c39) (w 0x249c43788a504d2 0x5840cb866f0cda 0x9041d8824f103a 0x1e4c0bc8ac9101e))) (q (q (w 0xadc07a87d50f5a 0x2ee43f6828d061a 0x86c0c3466d8456 0x2b262c484dd0e9a) (w 0x1792566c13515b5 0x2b6e17a82ad042e 0x1114577c101145d 0xf0c57ac44d11b2)) (q (w 0x2d1e21280a4968b 0x141a5b5c4130836 0x725b9c02d10ce 0x138c1af835b085e) (w 0x31ac61e4b79805a 0x7c412b4b8b9716 0x43416b4b9183e6 0xb2a5ddc1ef175b))))) (q (q (q (q (w 0x27942c842cb805a 0xfea5dfc27913cb 0x1525f2c39d073e 0x156016848d091e) (w 0x17045f5c1f104a9 0x28aa5f9c02d1802 0x3545554a2b8956 0x41c1fb4bf58c3a)) (q (w 0x10841fc4c038116 0x114c2278038981f 0x4b46504453805a 0x2202617c2b3055a) (w 0xb44334881805a 0xe6016803890cf 0x72454c02d1151 0xb4453401d805a))) (q (q (w 0x22c601688b0914f 0x1d12441c02d1105 0xb442b4745805a 0xbf601682fc90af) (w 0x30025a7c02d169d 0xb445c4c01805a 0x31360168cd89173 0x3352084c02d0211)) (q (w 0xb46674c93805a 0x1dd434b8898805b 0x8e40b88c349943 0x77c6794c3584ea) (w 0x1fe406387e6995f 0x146454040c7902e 0x2a0625589d393a6 0x29761278a5d04a9)))) (q (q (q (w 0xe2658c36b10f9 0x3aa168c2d1059e 0x1782659c2b3025a 0x8ac5dc4cb58ac6) (w 0x153452a8192997f 0x29564db8ba48327 0x17042df84591801 0x2b661678ad89987)) (q (w 0x111407283770071 0xc144a14ccb888e 0xf54628858e860b 0x24de49b84a098a3) (w 0x6ac0d481eb045d 0x7ae085808e8353 0x8be15e88ff170d 0x178a47fc917197d))) (q (q (w 0x8ac4b449178bda 0x333e0408ba492d3 0x1fba66ac4b509c1 0x138266cc4671462) (w 0x230430e4ce3868a 0x33b625a8ce299cb 0xa62511c41d1445 0x12441554bdf97be)) (q (w 0x33ee55b8cf38926 0x61a67ec31906bd 0xa0c5a04d078432 0x2ca606d8b289a17) (w 0x303a4b9c9730625 0x5ac12b4c0f8116 0xe6c3a28c011a1b 0x1084607808b07ee)))))) (q (q (q (q (q (w 0x10862108cda9a1f 0x344625985571275 0x112a689c23f1465 0x1a2c0184d158632) (w 0x90463140318dc6 0x1f4e25787d298c7 0x4fc24f811f0171 0x234646889969a2f)) (q (w 0xc02055c12b0155 0x21741344d198432 0x347618c84449a37 0x20fa68fc9c51049) (w 0x2102690c97d0b6a 0x23a691c84917aa 0x349612782550512 0x209a693c1891081))) (q (q (w 0x16d440d4d2988e6 0x25444ea4d2b907e 0x20a44208511097e 0x1edc41b4d2d9092) (w 0x27545998cbe8f6f 0x208c3fc88370fce 0x11cc4114d2f907a 0x212423988289a63)) (q (w 0x34d6145824e9a67 0x34de423897d103d 0x163c69cc89f15c9 0x104a69dc8471092) (w 0x200a69ec353068e 0x205a69fc80507aa 0x13326a0c819095e 0x27144204d43895e)))) (q (q (q (w 0x249c533ca671a8b 0x35261a983f69a8f 0x11226a5c0fd01d1 0xc0a224c135025a) (w 0xaf44dd4d4d846e 0x2044421822b0a76 0x353e4008849107a 0x354610e82150a0d)) (q (w 0x173c2e685431a61 0x355647688009aa7 0x206440b898d0fe5 0x1c3445d88789aaf) (w 0x20f44218ae502f2 0x1fe26acc8011092 0x34e46aa47b78f6e 0x32b44214d399092))) (q (q (w 0x147c2888840995b 0x1ddc3888a669aab 0x299e3038d590b9e 0xb5a6adc7111455) (w 0x335216bc035006e 0xf546954d5d868e 0x34ae40d8845104e 0x34ac2c78d470ea5)) (q (w 0x351e1928d5d0c0e 0x223c69f876b1879 0x8d46aec4bf0606 0x147c18d8d5f8b16) (w 0x23ea6b0c607064a 0x1ffc414823707aa 0x203c420881d1076 0x351c27184e91ac2))))) (q (q (q (q (w 0x23ee10c821d0912 0xbea6a3c31b0b15 0x23ee18c844511f6 0x17126b0c5db0b7d) (w 0x126420b8a2f01fe 0x35964e288429ac7 0xd4c02983471ac5 0x112c47d84451ac2)) (q (w 0x171247dc04f0632 0x267c4224d619946 0x246c480858f107e 0x34ec2e787770eea) (w 0x12ac6964d6388ce 0x21941554d2d9082 0xc6422482ff0632 0xa9c6a342ff91f6))) (q (q (w 0xbfc153c3190896 0x23ee0bc887885ff 0x35226a3c4e518a9 0x34540968d679a96) (w 0xa2412842ff85fe 0x202c65e880c9ad3 0x21042a6883a9ad7 0xa9e15382fe9adb)) (q (w 0x1fd2002c0050f01 0x2cf43ff42ff976a 0x320a59ec8411076 0x2bec0e24bb59486) (w 0xc6c34f4d6f843a 0x11246b782ab088a 0x7f441c4d718632 0x21426b9c847108a)))) (q (q (q (w 0x35c41534d75843a 0x359e6b384469ae3 0x35de28482a90895 0x35d46bb83c90555) (w 0xa9c18c8449088a 0xb2c12a42a79ae2 0x40409680e88893 0x20a41ea8d4c9ae3)) (q (w 0x35546af880f103a 0x12340d684e10c0e 0x113409a85dd0912 0x181c4cc4d4d9ae2) (w 0x11326afcd551333 0xa9c18c8d759ae2 0x138428f89989aef 0x119c6918219043a))) (q (q (w 0x138c6af8d2c9333 0x26641558d63090e 0xc946a68d77026a 0xc6c1a3831905b2) (w 0x284c4134999854e 0x1d64696c58f1036 0x353638a888f0dba 0xbec2ed8c010b81)) (q (w 0xc646b88999089a 0x11324ccc2a70736 0xc642264d5f81d2 0xcac4cc4d63825a) (w 0x1064517844c9333 0x35bc09a82f89af3 0x26641538d77087e 0x23fe14288fe854f))))))) (q (q (q (q (q (q (w 0x26664018d3f12f9 0x1f7a6b7c21d0bbd 0x9526bbc805012e 0x20a26bdc10b021a) (w 0x13826bec81d07aa 0x121c0d682ab043a 0xdfc6ba4d7f826a 0x9f613e88709aeb)) (q (w 0x2012438c91d197d 0xf242b645b78b6e 0xaaa6c0c43f0a0a 0x9042244d838262) (w 0x361624484128893 0x142a6b1c1351ac5 0x271441f4d878382 0x347e6a68d1f156a))) (q (q (w 0x353468f89c51031 0x85410881f49a3f 0x362618d8a9e8423 0x14f441b42a7854e) (w 0x267c38f4d8b8a86 0xb844054d8d8b66 0x3646170880e9b1f 0x218a3b9c7731015)) (q (w 0x203c41d88410a9a 0x33c09380ca9b27 0x49e17687728197 0x352a3b9cd39108d) (w 0x4be222844b025e 0x49a69cc5ed0bc1 0x5ac127412792a2 0x1604690881892a3)))) (q (q (q (w 0x249c6a284bf0ece 0xc94695858f0ea6 0x6142704d219aaa 0x157c57d41858ac6) (w 0x150c3b0880895f7 0x141410b850a9b2b 0x365e14886fa8a17 0x2ace1ea82371565)) (q (w 0xddc6cccc010b89 0x367611b86cc9b37 0x2a6425f852317e1 0x367e11b84969533) (w 0xbfe40282db05fd 0x1fa26d0c1950ff1 0x1f9a6d1c825143e 0x31ca6d2c823143e))) (q (q (w 0xdf463a4c7386fa 0x16de43185b698eb 0x207a6cacd950b95 0x34a44234b6996d2) (w 0x36a617088089b4f 0x204269bcb691a6d 0x283c4054dab85b6 0x144c2bc4dad8ec2)) (q (w 0x209450988189b5f 0x2cf45218d929b63 0x207455a8828967b 0x1c4e0bc87129b27) (w 0x240a6d9c54310c5 0x19434549b19362 0x2e4c07440658e26 0xa340474db58896))))) (q (q (q (q (w 0x1b626dbc255049e 0x1a9c33646d987aa 0x36e616d82750d1a 0x20026ddc7ff0e26) (w 0x36f6408883d17f6 0x36fe41b8b210ff5 0x20026e0c319025d 0x370e408883d1642)) (q (w 0x1f6e42487db1079 0x1d526decdbd1091 0x20ec3ff8dc58a86 0x1d3e029874e9b8f) (w 0x15b6282850b0ad9 0x16d640b85b5106d 0x208c3fa898d1049 0x159e4da8566931b))) (q (q (w 0x26d612a80c3049d 0x3320cac1950ff5 0x67c10f40cd812e 0x20f41738d2e833f) (w 0x283c29e89049a5f 0x20fc2b38844920b 0x23845eb8ae48acf 0x2b963b487630e22)) (q (w 0x2e4c63a850b0555 0x6f40cf81f498eb 0x20fc5e98766833f 0x372616582ac97a7) (w 0x2f4a500cb531401 0x13825e9c83f0a22 0x1c7a6e5c213042e 0x249c48085b10ece)))) (q (q (q (w 0x1dcc5e9858f0ea6 0x16ba3b9cd231aaa 0x348c3b984e715ca 0x31d423383251aaa) (w 0x1dce18c8d890636 0x1dcc244832b1a41 0x1dce18d831918ea 0x1dcc2258b931ac1)) (q (w 0x21023b9c3191b12 0x1dcc2224ae58956 0x181c25f47738632 0x2f5c3bb87111aaa) (w 0xc946a38d59064a 0xaaa690c31b062e 0x2f5a6acc4870916 0x1f6c5338b3d024e))) (q (q (w 0x1dcc19284e909c6 0x119c18c831b18ea 0x285c3ff41279b12 0x95411a8d5d0fb7) (w 0x1cdc0c5821f0a72 0x181c6aa84bf124e 0x13a4271816d0466 0xaac01981c90656)) (q (w 0x12240978ae71946 0x49c68a848d091e 0x1dcc15383251b12 0x49e18c831b18ea) (w 0x2e4c2c582a31945 0x11120c5c5c50896 0xc6418d818b024e 0x17bc48d8d2c824f)))))) (q (q (q (q (q (w 0x119c69b85cb0eee 0x17ac45c418b891e 0xaac195818a8393 0x31cc28585391ab2) (w 0x49c21f832510a2 0x26545e9418b8636 0x87e6aa8d3b1a46 0x36c2119ca310fd9)) (q (w 0x1d4c4748901133e 0xa8e6958d930b1e 0xc941518489043d 0x87e195818b08ce) (w 0x347a151c2cf1145 0x1dce195818b064a 0x249c4708bd71ac9 0x211a451c7530ea2))) (q (q (w 0x228c2c7899597a6 0x36b46b248a388ce 0x1d4c3a8892711c2 0xc944ca84670b1e) (w 0x220c6ac82a308ce 0xa9c0938441043e 0x62e0c587730912 0x138c3ab8d811a41)) (q (w 0x119c3a7831b09d2 0x263210fc18b024e 0x1b663038d570db2 0x207c40080651021) (w 0x33c69786d91056 0x162c0fa824902c2 0x8c445c8c010b3a 0x360448381cb1816)))) (q (q (q (w 0xd4c1aa84e909c6 0x115c228874f0636 0xa9c192821f1106 0x62c09384410736) (w 0x2074509882880cb 0x1b743b5890d1b1a 0x355425f8715111e 0x138c155850b0c0e)) (q (w 0xcac232810d0636 0x110421f839b064a 0x1234153818b024e 0x22e210fc065091e) (w 0x62c032821f0bce 0x23ec44b871280cb 0x20f440088431022 0x1194086890c843f))) (q (q (w 0x4341518882821b 0x14440bc87fa821b 0x1c4452084bf132e 0x362c3db896b0eee) (w 0x15b4086821f0c0e 0x13a4271831b0556 0x1224243848b0656 0xe6c153832500ca)) (q (w 0x49c220843f08ce 0xb6c40740658316 0x9040f28dc8821b 0x5e43f9418b8892) (w 0xb2c1208db688cb 0x20940bc8d428a17 0x26d238ac7f51046 0x26e440447739802))))) (q (q (q (q (w 0x36aa3dbc80b1022 0x1943eb48b985c2 0x8b40cf49958656 0x13ac23083cb0556) (w 0xa9c1678d8701ce 0x220c1a8831b068e 0x49c0328995089a 0x15b468f419f8632)) (q (w 0x67c6bc80e900a2 0xd4c18d8347064a 0x1944ca844d08ae 0x67e1958319024e) (w 0x208a116cd871a3d 0xa6a1a8c817156a 0x54c5e68a990576 0x1a5c55c84c30a42))) (q (q (w 0x12a446b885511a2 0x165c1a887530eb2 0xa6e6a685391332 0xb6c5098097155d) (w 0x206c41387eb101a 0x68c13982890536 0x162c11a818f031a 0x21d40d781e303ca)) (q (w 0x13c2758d1f10a2 0x67c6c2822d01d2 0xd4c18d8347064a 0x344441845706aa) (w 0x49c0328995089a 0x2da20c6c32b0632 0x130c3868a330db2 0x7d411a81610c0e)))) (q (q (q (w 0x8c40e58c010b16 0x3a4028804f0ada 0x220c18d83251b12 0x13a418c844d08ae) (w 0xcac093839b1a7a 0x21fc4ca818d00ca 0x1941538995031a 0x67e0e48994831b)) (q (w 0x72615580e70899 0xa9c0328917033d 0x114469e8d1e8397 0xc940cf8a470396) (w 0x6340328127054e 0x20fa032c18d09c6 0x19ea093c8390c9a 0x8540e3419f8bee))) (q (q (w 0x25320e5c90d0566 0xde415541e3806e 0x8c65348840845b 0x111407283730071) (w 0xcec191429b888e 0xd4622983fa854f 0x21921a9c9750b99 0xb9c42343cb86f2)) (q (w 0x1b666c585cc88c3 0x10521a8c08d06a1 0x19321a5c41b0696 0x278c1d987391482) (w 0x21fe215884c90a3 0x1de246bc2bd12d1 0x218c3db494d8e56 0x25a643188028f6f)))))))) (q (q (q (q (q (q (q (w 0x247a4cac6b50651 0xdba48fc9271202 0x246c4764999875e 0xc9c29484be9237) (w 0x26e60f2816c8a53 0x6361928a510319 0x332a528c3770741 0x442674a679106)) (q (w 0x154c4cb4a998026 0x16c252417782ee 0x12dc376455380be 0x2abe294887a8ddb) (w 0x33c4252838910a9 0x18343a989270292 0xe9c2654ae78eb6 0x16c02e8312967b))) (q (q (w 0xd440468d4897a7 0xdfc1534c0b88a6 0x114c66542a7896e 0x31d604080b498e7) (w 0x1ba2665c9031011 0x93a68ac4b706fe 0x3486164816b0482 0x20a637cc6f093d)) (q (w 0x366c2824d238292 0x34b60de82ac9a57 0x251a157c215055d 0x344c43b4d2f8662) (w 0x10ac66d4d139692 0x34ee0fe88289a6f 0x1fb269ec1fd1039 0x9426a4c7df1206)))) (q (q (q (w 0x25ea082c103020a 0x163c3a888e10a86 0x35344d1883a9a9b 0x2e442294d4d9ae6) (w 0x21244d18d729aaf 0x1ba46394d4d9a9a 0x29e653c862298e7 0x162442f833b1935)) (q (w 0x220c600816b049e 0x109400d828908aa 0xe4409780ce9abb 0x21b41668c01029a) (w 0xbf42df85c30916 0x228c6bc4d6194f2 0xc941a38319189a 0x220c22b8d5d02d6))) (q (q (w 0x6c2128d6108aa 0x17ac53c84eb0512 0xb6454b43479a9a 0x238436c87b71147) (w 0x17040f485970ea2 0x362c22a88831802 0x2d3460046d994f2 0x16fc2e1886d059a)) (q (w 0x17ac53c86d905fa 0x21c43342fd9a9a 0x29e236cc5c51ad2 0x8d446347b78bd6) (w 0x34a4413824f07aa 0x206c1a38c0102d6 0x20e422884551106 0x35343db883f0512))))) (q (q (q (q (w 0x17ac2e1434789d6 0x290455c814a918f 0x218c3bb87790e22 0xd1c46382cd101a) (w 0x35343db883f0a22 0xbf441c85430952 0x52e275801b0512 0x35321a3c7270dbd)) (q (w 0x1b2433247b78f6e 0xe9c364c16906de 0x13cc2bb83891382 0x12fc26081271472) (w 0x29043938ab90c16 0x1dd43bc877d0e22 0x118413b8c830eee 0x144441c85430952))) (q (q (w 0x63c21987b7107e 0xbf40a587eb09d6 0x115416885c0824f 0xf4c1de85048297) (w 0x328c22342d1871e 0x1ede44085c285fb 0xfea5a6c86708ae 0x30041ce8393025e)) (q (w 0x11442e185bf059a 0x2c26584836e9947 0xb9423a809f0245 0x188419a80d30276) (w 0x199435b88770bfa 0xf3c0a981690cbe 0x29a443c82250452 0x225428d85790aee)))) (q (q (q (w 0x1d6c0c489271572 0x207c2c787530eb2 0x1ebc3ca87d91946 0x210c29d8511108e) (w 0x13ac0c785eb14f2 0x34e093883d1a9a 0x151c2b78baf10b1 0x265c0fd85788247)) (q (w 0x49e44a8ab90a8e 0x201209dc2f70555 0xe25d7c8291206 0xcc1a84c0b9816) (w 0x34a66a583fa86a3 0xd2a6a6c9d10fd1 0x20926aec4890262 0x27443f64d4d9a9a))) (q (q (w 0x98c5194d619052 0x27c39d4d79899e 0x36264cf88289b0f 0x20942c789df1015) (w 0xf5431249df9032 0x364e23a885c8c4b 0x111a639c37d18e5 0x4b46a54d299a52)) (q (w 0x2bf26a5c44707f6 0x20e26cdc80308ca 0x18944144db18e26 0x34a2312c80f103a) (w 0x4b42f24d679ace 0x373619d8d849b93 0x148c4ff81d50af1 0x8dc5584dcf81b2)))))) (q (q (q (q (q (w 0x22a45a282aa9563 0x34a6e8c21d1aba 0x36126e9c5ed0bbe 0xccc5584d85883a) (w 0xcc46c288291bab 0x1d4444a886f0996 0x1f543d687930eb2 0x14e42c7883b0952)) (q (w 0x268c40780d31ba6 0x37466e885e29b0b 0x2d6423a8dcf10b1 0x20a41ea8333113a) (w 0x8dc51c81811ba2 0x14e45a889970996 0x2ae444a89650162 0x163c3ac87510eba))) (q (q (w 0x203c2548d85103a 0x1e4c3d687d51076 0x36162f680d31346 0x2ba26e7ca83132d) (w 0x34414e4ae9895e 0xf1e1e38b449ba3 0x2d16028804f0ad1 0x1fea6ebc71f1b7d)) (q (w 0x84417c4dd99672 0x19466b86ec8423 0x261c66bca790b76 0x201425488529bb7) (w 0xb6c6eec8091006 0x376e6ed8d849bbf 0xc3c0fc81110cf9 0xecc24e4111861a)))) (q (q (q (w 0x6042658b75079e 0x23a444a860d02fe 0x1d4c3ac875b11a2 0xaac2c7810f04f2) (w 0x20243dc88031646 0x19f629c87850f3e 0x1134468c1af1ba1 0x8dc6ef837f10ea)) (q (w 0x163c3a9869704f2 0x14bc032867d054e 0x36142288883039a 0x34c6ed855f0aba) (w 0xddc27f8d988cfb 0x376c6c2867d088a 0x3fe07f803886ef 0x14ec36f467d83de))) (q (q (w 0x1441bc8d5e9ba3 0x35766ae89ec86f3 0x277a6afc33314d1 0x2d1c6e649df8c0e) (w 0x14460b4b478696 0x1ef45568812982f 0x17126edc8170f42 0x357451782fd10da)) (q (w 0x84217ec4470696 0x177c4f68d5d0b76 0x11d420442119106 0x21e44658b75113a) (w 0x144429d8a39024e 0x200c40588051a7e 0x181c3cf88090f72 0x22543a988e90016))))) (q (q (q (q (w 0x163c3a889650eb2 0x204c6af8dda8697 0x5fc6144a2f902e 0x208c3d182690312) (w 0x377c3668a2f07aa 0x1d6444a87530016 0x8dc2c7875110de 0x28be303834b13be)) (q (w 0x2dd64018d3f07d1 0x208a6aecdd1102d 0x35741ea8d5f9ba2 0x11341b389df0d9a) (w 0x93c11a85e51ae2 0x1d4c3938a2f04e6 0x34c1088d1f0b1e 0x11440c783770c0e))) (q (q (w 0x220c169816b039a 0x1f7a6e8c4eb1b0a 0x208a6edc80513a2 0x27440634ddf8a76) (w 0x143c2798ddf15d2 0x5bc3874de186ce 0x93412581ed0346 0x35346ed8de10b8a)) (q (w 0x4941ac807b04f2 0xfd41fd8d37009e 0x63c30383e31ace 0x49622284471a3a) (w 0x9e41a581d109ed 0x14444e281890a76 0x249c30388091016 0x68e2c787530e4e)))) (q (q (q (w 0x277c6af89e11ab9 0x163c3a987270c0e 0x4940d1c2790346 0x1d6c393886f1246) (w 0xd9c2c787530ea2 0x34c6e8844505fa 0x49627583771b0a 0x28ba0e8c33b16d5)) (q (w 0x7345a38d1f04f2 0x361406984511106 0x4945a284eb031e 0x359c0d141ed86ee) (w 0x7b4222836703a2 0x4961bb8125168a 0x1fa20d1c4511a51 0x22343f441ed8292))) (q (q (w 0x1c4c3fd424b904a 0x285c3f8424d906e 0x8942a389ba8697 0xdde5aa882686b3) (w 0x5540dd8077033d 0xb6c14c82970cb6 0x1de3d58791046e 0xaf461e82db17bd)) (q (w 0x335c6e9419f846e 0x199c0b444f7930e 0x1b224f0c6cb13bf 0x15dc5748389074a) (w 0x2ae439581b71212 0x159c4e982290e22 0xaf44dd87690ed6 0x14ec2548845187a))))))) (q (q (q (q (q (q (w 0x159e41f85111072 0x2292364c7250e69 0xe9c1b781b713c2 0x2ba445785770e1a) (w 0x1ca439c8a330fa6 0x347c1bb83d5064e 0x5ac1088237104e 0x220c40d81cd05a6)) (q (w 0x20e429d84a908a2 0x13dc2b3883f0a22 0x49440684eb031e 0x2ab2108c0d30866) (w 0x209c11b8299060e 0x15dc2bc83cf05fa 0x1c9c34686870e6e 0xd9c57487290e5e))) (q (q (w 0x844223844501a2 0x14ec3e887ab0f22 0x234c41f85111072 0x13ac0c784f70ace) (w 0x34c092880d0866 0x1a5403b89088423 0x1da43b183590e22 0x211428f8c3d057a)) (q (w 0x13b441c84a9101a 0x1a6414e4077824a 0x11341bb81af01a2 0xa9c43a823705b6) (w 0x16ec40d806506fe 0x203453c898708a2 0x1dc09288390952 0x1b2c3338a1a80ef)))) (q (q (q (w 0x223c1b784cd114a 0x196457483330e36 0x1ca419387d30d9a 0x209c1bb8d1f07aa) (w 0x206c0e68b47046e 0x20e425484511106 0x14441088b450a72 0x13ac0c78567107e)) (q (w 0x1dc2198125101a 0x8dc1bb40d381a6 0x206c574872903a2 0x34c2228d6706ce) (w 0x8445a288390952 0x1dc406883f0a22 0x2bbc2264077824a 0xf1c3e340d3888a))) (q (q (w 0x2162092c5df0bc6 0xccc0c0889d01b2 0xc9c26584cd1472 0x19642c38303112a) (w 0x36611b84a907aa 0x846415854d1049 0x1fd217ec2ed1005 0x10b4065430797b2)) (q (w 0x1c4a065c08b051a 0x2fec3f944f7923a 0xf5411b865a8a9b 0x9d43fa45678952) (w 0x1da4346856705fe 0x234e2a6851f187a 0x17cc46589b710b1 0x259c52081270c16))))) (q (q (q (q (w 0x1da43b5876f0476 0x26ee25485af12da 0x14ac2a382c51749 0x26dc50b8609124a) (w 0x8ac35387390ed2 0x58c4dd49d384ea 0x9d44e987111212 0x34fc3cf851f0456)) (q (w 0x1ee440287f11006 0x1dc27488d30f0a 0x203c6dd807691a7 0x234e03b84e911a6) (w 0x1fca517c1fd1021 0x1c644f748d791ae 0x108c4fc4aad942e 0x234c5a3c07715df))) (q (q (w 0x2d566eb880a91a7 0x29ea5ecc54d1005 0x10a41fc8a65048a 0x210a5efc32b00ee) (w 0x371a66bcd8b0a76 0x2f7c6a78d1d83fa 0x2a0c4aa4bdf91a6 0xb6c30d4d1f9292)) (q (w 0x1ffc3f684a904f6 0xcc429c8d1f101e 0x35d437682350bca 0x10a443f83f514ca) (w 0x2d142f2461b8656 0xc742268d7101d2 0x3a61bc83d306ba 0x178c2ef8c170f8d)))) (q (q (q (w 0x7422780e886f3 0x1941a8887f07ea 0x10a45ef861b0a62 0x1dc27488d300ee) (w 0x14de1cf853681d3 0x235a30dc5431091 0x15c3fc47c7940e 0x20242d7876f0c16)) (q (w 0x13a4074883b0a3e 0xed409140e980ee 0x1d7c4f78bd310f6 0x1a9c4ac89451532) (w 0xaec49388950c1a 0x1a2c34786910d1a 0x1c4c590827505b6 0x12a4291852102f2))) (q (q (w 0x218c2548b2a8247 0xc1e40083070a86 0x1d7e2a1847317a1 0x49c3538a550c11) (w 0xaec347868d1572 0x370c38982750572 0x234e11587950f5e 0x48e18381231b8a)) (q (w 0x204446bcdc50fe1 0x48e03b8b470246 0x285a503c5111a05 0x23c5c84bdf8a22) (w 0x29465288d989723 0x2d4c00b877f0339 0x17cc308822b04ea 0x2db450f84ad013a)))))) (q (q (q (q (q (w 0x259c32d860d161e 0x1ddc3bd85ef0ce2 0x208c6988d5307aa 0x20f43e487a70f1a) (w 0x1fe411b82ed168e 0x48c4048817107a 0xf9a091c07709d2 0x7c42e0419d97ba)) (q (w 0x2d1e22a88831802 0x2f762f38a7906f1 0x48e07480770246 0xfd22d0c5a106b9) (w 0x11442cd83f71b82 0x1dc074812310ae 0x3a623989b080ef 0x942091cab30fd9))) (q (q (w 0x2ace11a85851126 0x23a681c28f0b51 0x1dc5254d4f81fa 0x94c16b867c9abb) (w 0x1c4a16bcd4f04a2 0x23c233ec23717fa 0x16c46b3c76f0c16 0x200c3f082bd0a3e)) (q (w 0x361647887e29ae3 0x1da4254865b07aa 0x35c44aa876f0c16 0x7bc5d684469b77) (w 0xb5c1f4807b04a6 0x36ec11a85851566 0x35c44aa87690bde 0x620f7c0771496)))) (q (q (q (w 0x26ec05c86110456 0x8ec11c86490be6 0x12a44aa896d0ed2 0x1e1413b80970292) (w 0x201428f879f0f72 0x1f7c52582d79a7e 0x7be6b8807703de 0x20244aa8d670fcd)) (q (w 0x16a421781ef175b 0x2f6440b41ef80ee 0x1a342b382fe97b3 0x35c65ec89550ed2) (w 0x35c416bc2d70fbd 0xee45ad4bd997b2 0x9cc03b8bd90fae 0x7bc145828d1926))) (q (q (w 0x7be0f7828d175a 0x2d6e00c82b91765 0x2e4336830f1892 0x23a449186a7161e) (w 0x25c34586910d1a 0x1e4c41483d5111a 0x8dc41d81490faa 0x3574336c27705b6)) (q (w 0x1dc2d4842f0fda 0x2eb60f7881d101e 0xb6c27bc4f7197d 0xa2c14687ff0fda) (w 0x7bc407883b175a 0xcc41e6835a83df 0x8dc13b89ea975b 0x2ece69e881e93d7))))) (q (q (q (q (w 0x27aa5ecc28d0b51 0x1f845c38d3d923a 0xb6c3f082771026 0x35c660b85e49abb) (w 0x36ee1b1831706c9 0x3a63f180e90fdd 0x204a6e8c3dd10ed 0x193c0714a5394a6)) (q (w 0x7be5ee81ee8c9f 0x5243f3889d132d 0x2c9424f8199079e 0x259c2398b6d192e) (w 0x1dec30687771482 0xe4c29a4bdd90c6 0x204c4f587e0992f 0x1f8c13b89e89ba7))) (q (q (w 0x378630386cc9baf 0x2d6a4b8c28d12e1 0x2e4624830f197e 0x23a449186a7161e) (w 0x25c34586910d1a 0x20446d589eb04ee 0x2d6e0a487d90f2a 0x1fbc5b4881f1056)) (q (w 0x378e03b896103de 0x196a5eec54317b9 0x12a415c82bb13ba 0x375c11b8a3916a2) (w 0x2f743c487c10f46 0x290455c860b1ba6 0x1ddc3bc877d0d1a 0x36924eec54310c6)))) (q (q (q (w 0x34c43bb83d512ce 0x27746a988171046 0x292452d4bdd9172 0x34fc3ef854308e6) (w 0x16345ee8809100a 0x1dc4b08de303de 0xe3c18c836483df 0x10542d480d31926)) (q (w 0x7be03b81ef0846 0x350a18cc4731439 0x1332524c5510302 0x31020bec54702fa) (w 0x17418a4a5b88ea 0xf3c24e4d3180b6 0x17c424d857e9baf 0xc4a0eec1d503ba))) (q (q (w 0x5f443b45f18936 0x5f643d89a710b2 0xdba016c1f30059 0xe1c4cc4de3870e) (w 0x266622883f4870f 0x261a45cc2931171 0x132466b4d759aea 0x2bd62448af499af)) (q (w 0x37026bfc4b51afd 0xdc0c54dc187e6 0x2fde1208bf68317 0x72a5f9c03717e5) (w 0x246144de58482 0x2b866628ae08013 0x46a614ccc51921 0x27468d4007800e))))))))) (q (q (q (q (q (q (q (q (w 0x143208dc26b013e 0x13841558215063a 0x24fc2ef8493035a 0x32462ab84b31832) (w 0x343a68dc3d70879 0xd146bf4d0f8512 0x274e28f89d29aff 0x20aa003c3d7000d)) (q (w 0xe641e949b19362 0x379e29d88188733 0x1264099812914ad 0x10bc00d84e915f2) (w 0x37a650f87ee8253 0xdba517ca2f101d 0x244a6f5c6df0a36 0x35742a68ded885e))) (q (q (w 0x1fcc3538cbe8a9b 0x1f846e9828b0d1a 0x25de16d89770b4a 0x25dc55684e90fe5) (w 0x29e440c853b0a22 0x15362a6881d0bce 0x2b045ee812908c9 0x153440f82e108ce)) (q (w 0xf54301454d83de 0x2122074c0e91362 0x3a607488290246 0x240a091cb2b0ec1) (w 0x8dc4bbca330ec6 0x182c6c249b187aa 0x2ebc489876f085e 0x159c3b449b19362)))) (q (q (q (w 0x2fec3fa456792aa 0x26c64d885671657 0x244c217866d0fd9 0x1b444db85328cdb) (w 0x225434186a71196 0x1a3c348868d0ce6 0x14ce115871304ea 0x7dc299866d0ffd)) (q (w 0x1f543d682ab07aa 0x20a336c9b11052 0x127c43b81490c6a 0x2f2c11f823d16a6) (w 0x196c30683eb140a 0x1da43b685ef12ce 0x19b24d8c3d51206 0x7bc247848d08ce))) (q (q (w 0x287c51a89ea8cdb 0x2fee44e8878946b 0x1f7465d81f70a65 0x14ce51a87b10f36) (w 0x130411f8b530efd 0x1c4432d860d0a36 0xf5450b87390e7e 0x14ca65dc5110a76)) (q (w 0x14ce1218c0907aa 0x144455682430fe9 0x14cc53c88250a76 0x119c246848f0bce) (w 0x36f2299c1ef0cda 0x119c07481291a3a 0x1fba074c53303de 0xf5409489dd16b6))))) (q (q (q (q (w 0x19b60f7854d0a66 0x277610f8cd70ea9 0x234a5adcd811a55 0x12dc5ad475f8ebe) (w 0xc1c4ee875f0a1e 0x14cc07487570e9e 0x3a633681ef0a9a 0x1c4c3fa812917b9)) (q (w 0x20ac4b587770d1a 0x14cc0f7846701d2 0x32143bb40e98a9a 0x10bc16b880e860f) (w 0x200c12189130bce 0x58c0348d8685af 0x24245ba8b59080e 0x274c38885ef12ce))) (q (q (w 0x1e1469f879f101e 0x14ce40188050f72 0x14ec2a6c5111559 0x14cc2f38a791016) (w 0xaac0fb82d70fe2 0x7bc233848d091e 0xccc44e84cc85af 0x259c5208b6d080e)) (q (w 0x150c17385d30eee 0x7bc23382d71022 0x200c3dc87851a7e 0x3022074c0e9100a) (w 0x26c43f3883b0bce 0x119c41183d5146a 0xb5e40b880903de 0xf5416b81231079)))) (q (q (q (w 0x3a440b88231012 0x1fa2074c1ef08ce 0x29e430342d7946a 0x12a407445338bce) (w 0xf3c0a486368cdb 0x296c24e849f00d2 0x18345028b5916a6 0x1da43b685ef12ce)) (q (w 0x1f243d3883b1996 0x123c15581f70a66 0x2e02299c467091a 0x17dc4d386530572) (w 0x27431bc4ad184a 0x18345b68cb916a6 0x1dd43bd89670d2e 0x14cc41e87610eee))) (q (q (w 0x1e343e488231012 0x3a433687a7102e 0x3a60f784670866 0x8f42f9835910b1) (w 0x11d43b48377047e 0xaf44d8890308e2 0x20e43d587d10f22 0x3a440d880d104e)) (q (w 0x22940b2873a8a67 0x5f44cb85230a8e 0x2d4c04f809d113a 0x22541998b0f16b2) (w 0x1b74341860d111e 0x8dc32e8659092e 0x348c24f466d87aa 0x19b4413475796a6)))))) (q (q (q (q (q (w 0x20e43d587d10f22 0x19b6074881b101a 0x144445781b301b1 0x16f468640d98a76) (w 0x224c53c89871106 0x1fac14480d9107e 0x1cac6d889eb0ffa 0x161c32c86dd0d26)) (q (w 0x1f443c882370cba 0xf5440688390f56 0x37aa06cc47508ce 0x223c395812716e2) (w 0x19b23afc5110a76 0x14cc422882701b2 0x2bea06cc0e91036 0x14ce21f88830b76))) (q (q (w 0x9dc4f589d9191d 0x12a406c466d8292 0x14da06cc0e91072 0x2d4419440e983c6) (w 0x234e17a813a913b 0x14dc154c2a90a11 0x1574432844d03c6 0x14de2468c7106fa)) (q (w 0x12dc4d8c37f0a19 0x7220e1c55f0386 0x13a468141c986fe 0x13c24781c893b3) (w 0x52e0a585be93bb 0x1b9a57dc4671915 0x2d6e009800f0022 0x1fea5b8c2250af1)))) (q (q (q (w 0x2dd630485770a76 0x32644cb807d1b25 0x259c5208c8f143e 0x2e0604b83d50c92) (w 0x2e9404080cd1409 0x2e2066c14914b6 0x51424f4bdd802a 0x15e45638314990b)) (q (w 0x123c17b85e29917 0xb8c11283129997 0x34760f381c69a07 0x31c4691c9dd0555) (w 0x57c2fb4d818386 0x1b2c6f184f909e6 0x11c423a8aab0c02 0x23ec38c8a1682bf))) (q (q (w 0x210c4008aed19ae 0x3946f247199092 0x28a26c2c2cb0072 0xc2c41d4d8787aa) (w 0x163454f80d88617 0x36c66e388489b27 0x364a5d9cbb3102d 0x179c53c4dbd896e)) (q (w 0x37c60a487ee9bdf 0x20ec42487550ffd 0x37d604f8b589be7 0xdc01989b90a15) (w 0x142e1208de50566 0x353a2e9cd8b0ba5 0x220c6f2829b0252 0xa2c69a825102d6))))) (q (q (q (q (w 0x163406c82cd0482 0x281c3f941299b7a 0xd8a6fbc81f1032 0x37e6649859f0b3a) (w 0x20022e9c4730ba5 0x174c41e884311f6 0x281436a88e11176 0xf4c6fc86fb00f6)) (q (w 0x17046fb830100a6 0x2a5c01b81f105b2 0x3946db89b902da 0xc7c094850b01ce) (w 0x36412082cd1b26 0x90a094cdbd0b1a 0x1c6441e45d38bd2 0x1d8c470896f0e33))) (q (q (w 0x35542e98db10b5e 0x285a094cdbd0252 0x36da2e9c99f12c6 0x17042e1886d168e) (w 0x258e12082cd0bce 0x8a438180cd0949 0x5246458b81044a 0x256c3ea87ed04ee)) (q (w 0x15e2066c3d516b6 0x2ae44848997034a 0x1da43b587111482 0x17920d2c0cd0b72) (w 0x1dbc233860b18ca 0x7b42dc82771452 0x14e429d88410fd2 0x13a4489842f034a)))) (q (q (q (w 0x340a0d2c3d50516 0x11c455582770292 0x369452d85f70fce 0x8ec11c8913085e) (w 0x25b44b3860d0c16 0x267c3b4876d0ede 0x1e9c3e488371076 0xadc1ea81a50f1a)) (q (w 0x181c09489631aaa 0x6962c680d91b7a 0x2ac6a7814d14ad 0x36146f2803501ce) (w 0x69469a825102d6 0x36f42c680d90482 0x9dc5ee40ab8516 0x5bc11081ab14a6))) (q (q (w 0x1f8443c85790292 0x10bc323871b0e6e 0x14ec2748913123e 0x90440b8819103a) (w 0x36409489631aaa 0x2ac1458dbd0b1a 0x14ec55687fe8157 0x210447d87fe834b)) (q (w 0x17bc45d87690b72 0xc2c1ea83e90daa 0xbd41e582aa8617 0x142c15681e301ce) (w 0xadc12789b902da 0x90437d807b0616 0x36409489631aaa 0xc2e0558dbd0b1a))))))) (q (q (q (q (q (q (w 0x336420853b0199 0x1d7a0cac1ed0329 0x65429d8bcd14b6 0x2ae4306860b1196) (w 0x1db43b789671482 0x3342dc87690ed6 0x355430383d516b6 0x65663586d6819b)) (q (w 0x20ec3f3899f0456 0x33606688370ff2 0x21620d2c1a51081 0x11d42a38711155e) (w 0x28a455689d308e2 0x1f343fd82c3058a 0x16e61ea8b5b0fd2 0xf3c3af860d14b5))) (q (q (w 0x134c3b5876d00be 0x256c2dc853b133e 0x181c0d283d516b6 0x8ec11c88768b73) (w 0xb1419389a712da 0x1f2441d85b50586 0x3342dc878d0f4e 0x10cc1858273051a)) (q (w 0x4a44b18d550c0e 0x2ac6de858d01b2 0x14ec2e940cd87aa 0x205c40c881d0fe6) (w 0x258c6aa80ab019a 0x36f42c680d90252 0x21246b68df28157 0x4a625b8a9e819b)))) (q (q (q (w 0x3302185ca7104d1 0x16e632d85b58476 0x13122e9c2770141 0x5844f844c582c2) (w 0x26341738d351906 0x36412082cd0a22 0x2094257882b0b1a 0x1b5e05588231b7a)) (q (w 0x20a44cf8c330ec5 0x36f441282110dae 0x84605588231056 0x37bc29bc5371a45) (w 0x5544f046d78386 0x149c57488af06de 0x2ae43958909142e 0x1dac1e883cf0e22))) (q (q (w 0x20a46c484d30ed2 0x20944b18d551bbe 0x2ac41182110dae 0x2ae2c680d90866) (w 0x52a108cae31371 0x13a42d146d7969a 0x247e53f896a8ebf 0x105418e8bed0899)) (q (w 0x33dc055495b8826 0x26365ef87f892c7 0x5b422081f10c2d 0x904166824f0a16) (w 0x335c2a6450b851a 0x153641e88011086 0x2ac4b1850b13f1 0x2ed4326450b8252))))) (q (q (q (q (w 0x258e18d83608c9b 0x2ae44a4898d106d 0x2f5c3bb87791482 0xcc4489854d1b16) (w 0x119c24580a5082e 0x181c055850b12b6 0x142e05584230252 0x142c2a6c5e90ebd)) (q (w 0x119c4de871892b7 0x35544ad80cd13f2 0x108c28581290156 0x634376450b8156) (w 0x19452847198662 0x6cc00486cc92b7 0x1c9c28888af114a 0x274e13b87e0937b))) (q (q (w 0x9aa4f0c9551075 0x33d405549f185ce 0x1d563aa87f094a3 0x1c664a584a90e31) (w 0xc4c0488139069d 0x202413a822b165e 0x2b021a7cda90ff2 0x48a232c2fd08ca)) (q (w 0x229450a81b30012 0x93428888af140e 0x2b0425480130e32 0x1d5423282e11296) (w 0x1a34388834f0a86 0x1dd439387771482 0x16a46ca877d0c16 0x142c0f78467051a)))) (q (q (q (w 0xd3e055842714a2 0x12a4493818d054d 0xa3438985a90d16 0x204441e8801043e) (w 0x142c0558427069e 0x32fc3f3418d94a2 0xf4a153cda90ff2 0xd3e1b18361072a)) (q (w 0xcc421180a5082d 0x150c3aa82e11576 0x36543be860b054e 0x142c0f7848b08ce) (w 0x7be528818d0156 0x20f440084f70fdd 0x6340f788111b56 0xaca0c6c50b14a2))) (q (q (w 0x1c4c3ff41ef855e 0x29144b542a7901e 0xe5642482a7055f 0x21f2285c4231825) (w 0x1c663c787a90f9a 0x2ac0c684231b99 0x13c02881c88157 0x29466c5897a90fb)) (q (w 0x208a52bc1fd0fcd 0x28bc4044a719a76 0x29fe0de829a945f 0x2abe0bc8543138d) (w 0x13d255dc3730741 0x295c3f64ac1895e 0xf0c1df84d894af 0x13743df84d8877f)))))) (q (q (q (q (q (w 0x2d3629e88188f7f 0x2a7a564c33d1591 0x2e060558b5b896a 0x137426c821b0ad5) (w 0x2ed618e87be8437 0x2f76279894d0b99 0x304e29e85110956 0x1efc0d688a909b5)) (q (w 0x2d065a088009867 0x2f76255853d17b9 0xad2632ca171001 0xf2426c4c6b9a3a) (w 0x2fc00e4c83878a 0x108c4b184170b52 0xe5c1e940bf8686 0x322e17a8a4c92c7))) (q (q (w 0x1d32082c1050299 0x2afa0a6c563067a 0x9046354cc1851a 0x31ae07382f7009e) (w 0x253a67bc55b0a19 0xefc5da4d1d86fe 0x156e2ad8cc8877f 0xfd23afc4290ebd)) (q (w 0xd3c032835d12c6 0xc7c00e85310852 0xfe25dacca30ebe 0x169c2988065048a) (w 0x2ed42c584290b46 0x2e1a122ca9d1946 0xde248ec88d123a 0x29aa1bcc245091a)))) (q (q (q (w 0x2a76604801d0852 0x308a5c3c28b1a41 0x2e1c54e4bb5885a 0xf0c222845306f2) (w 0x178c2ef88a9077a 0x9161228051091a 0xd7401681f112bd 0xf4c2848589063e)) (q (w 0x114c227843f0152 0xde419683f486f3 0x123c2ee82f9042a 0x305c21485a300ee) (w 0xaaa196c24510ae 0x31c424783798abe 0x7221fc5e30bc2 0x10fc1968c93122a))) (q (q (w 0x1234155432d848a 0x17762ae88d2887f 0x332c2ee843f0bbd 0x9141968d810386) (w 0x359c61e42458486 0x14ec55687f10fba 0x202469e8056865b 0xcb43f387f91046)) (q (w 0x20ea196c60716aa 0x10fe6aa8607034a 0x23c2196cd55065a 0x2df461e45dd9a7a) (w 0x33343ee48578292 0xaf442b87e71642 0x259c0188af090af 0x5e42d787691202))))) (q (q (q (q (w 0x9dc21489130fe2 0x215c40288090fbe 0x242c34840318a3e 0x1fb4414814913d6) (w 0x119c2f38031101e 0x16a2018c2450912 0x10b4146884d00ca 0x336c045828d1aae)) (q (w 0xc60188065885a 0x305c17c81ad0f85 0xf4c60b8c70835b 0x36ec1c78445089e) (w 0x9142f3801d065a 0x3334214803100ee 0xcb420f89f8865b 0x2772018c0650062))) (q (q (w 0x12dc639432d80a2 0x24223e1c48d0aba 0x1ce40b0884d8e22 0x16742278b75189a) (w 0x29ac1b083f5079a 0x74214831f0636 0x22a61618ba490af 0x340c4db81430afe)) (q (w 0x268435287371b42 0x20dc3fc81490456 0x215c3c687a70fce 0x904666858b0e92) (w 0xc409480651aaa 0xaaa42bc2450bce 0xcb60e1832d0f86 0x215c1968ccd087d)))) (q (q (q (w 0xc612285e70062 0x162a122c317069d 0x15846b8432d896a 0x215e69e8cbe8f87) (w 0xc746a3490b85b6 0x1794096844d096a 0xc743a64915809e 0x1794096844d12bf)) (q (w 0x2bc60a3830e953b 0x113c1e9833d06b5 0x1d325aac32b07ea 0x2d543a6c5610682) (w 0xc6214803109c6 0x1ffc40788570fd9 0x146442248579052 0x11442f64b55907e))) (q (q (w 0x14445e7858e96fb 0x308e25584f2979f 0x1c7a639c6df1081 0x1c9c6398925115a) (w 0x158c058471f9202 0x12d418e8c549993 0x20a262ac12d089a 0x348e6c68d4913d6)) (q (w 0x34d62ef80310bd9 0x155c2ef803116f9 0x34ee5df883a96fb 0xa9615288a70b89) (w 0x3722092c5ed0249 0x70c02a48a7968a 0x34ee69d88089a7b 0x208a6a3c5af1075)))))))) (q (q (q (q (q (q (q (w 0x286a063c0c713a2 0x14ec43c857903aa 0xca435a866713a3 0x1d4c493876713fe) (w 0x16643ac88951572 0x1d6c49180c704f2 0x2972063c2790b32 0x27fc0638161031e)) (q (w 0x16643ad89231a9a 0x129c25a8be500f6 0xe42c5838304f2 0xb3448380fb037a) (w 0x21b469b8241152e 0xc41f1850f0a62 0x3ee30b82f50912 0xc407d82f51a71))) (q (q (w 0x35844d08d4c81f7 0x3ee07d80548ccf 0xd7e275801d06bd 0x12725f2c33d0645) (w 0x139c0a64d498712 0x1cc4d587e29aaf 0xf7611f86cd07ba 0x374419b800f0819)) (q (w 0x195c6e880410d6e 0x1b346a483290d62 0x13241f1858b046a 0x143c25f84fb036e) (w 0x12d42c582470b8a 0x1062558727124e 0x249c25f8d49018d 0x1d6c255860d0ea6)))) (q (q (q (w 0xd7a063c2790b32 0x1444063818f063a 0x376c25583dd0082 0x248c30680051a9a) (w 0x1d4c3a8875b12ca 0x1ec23383e30b32 0x34dc13c838f06ce 0x122421983fb025e)) (q (w 0x34dc24780fb029e 0x302a020c32b0062 0x84c0a681f506e6 0x1d1c1238249041e) (w 0x3532063c4b50b16 0x248c13c8d3b15d2 0x163c3a9875b0e4e 0x1ec0978367018e))) (q (q (w 0x34dc07d83f507f6 0x1046aa85310912 0x8c2020c0550656 0x1d6448088950b5e) (w 0x16bc11940c78ea6 0x21fc2c787531202 0x1042288d5508ce 0x24042d78d448083)) (q (w 0xcac02040fb924e 0x3ee6aa80fa8083 0x227424f83331685 0x31c54c88290fda) (w 0x2c946a385af01f6 0x240455c88950c1a 0x163c3a987590eb6 0x122423383e310fe))))) (q (q (q (q (w 0x175c6518d550a72 0x1042b1860703ee 0xc9407d8984818f 0x1042eb8ca3018e) (w 0x2a144598de28083 0x1060208054818f 0x162c120866d1019 0x2b0207dc07b096a)) (q (w 0x9dc64786470e4e 0x209c54b81af0292 0xc402a82f50912 0x6f455d8038829b) (w 0x110c1d082ca829f 0xf340a782b5055a 0x14c44d087370aee 0xbd4120814d108a))) (q (q (w 0x1fac1a8851100aa 0x14ec1fd807b10fe 0x536018883f1072 0x2034244866d104d) (w 0x1ec07d814d0062 0x1fac244882707f6 0x3ee43f80410062 0x127c0a2813f1749)) (q (w 0x267c3b6860d093a 0x114c22881cd108a 0x119c43f87eb01f6 0x7dc41f87ab0f22) (w 0xcac018804100aa 0x52413b8c8e8083 0x13cc455892481f7 0xbdc07381e6827f)))) (q (q (q (w 0x267c45588ac828b 0xaac073844d06ce 0x322c05885390ac2 0x22b20a6c031108a) (w 0x17d43b5872b018e 0x8b2063c4ab133e 0x325c0f482ad05ea 0xb3430b844501ce)) (q (w 0x1041208451088e 0x6f653f8c5e829f 0x39c14d82c9045a 0x1041208445088e) (w 0x7d617a8d2c83cf 0x1124139807b0ccd 0x248c1af816b1a42 0x2c43a9875b077a))) (q (q (w 0x288c42f831f0b1e 0x1045ad887f0556 0x5142278031029e 0x79c22982c903ea) (w 0x8b20a2c32b0482 0xb3422281bd01ce 0x53e1208451088e 0x1cdc2bb83cf018d)) (q (w 0x20e429d80c79342 0x10cc0a78845029a 0x20fc288804107c6 0x31ca0a2c031028a) (w 0x355448087270b5e 0x308c6a6414d930a 0x1d4c3ad87271246 0x9e42e2850f0b26)))))) (q (q (q (q (q (w 0x17942c58539048e 0x2eac6a5887f096a 0x11141b38c3700f6 0x111c0d188a708a2) (w 0x53e0a2804108a2 0x4b438f83670899 0x17b42cb85e30ea6 0x34d42b082ab0a72)) (q (w 0x53c0208cc9028a 0x12d45f241a38062 0x111c4538d28837b 0x253c1b3814c83cf) (w 0x10469a8539168a 0xcac0d1814f028a 0x30dc03d866c829b 0x13cc1b381bc829f))) (q (q (w 0x34d43b585390e56 0x21146aa84ab133e 0x514406883f029e 0x534413887f0fd6) (w 0x53e0188041156e 0x114428880c71089 0x53c41c853b03ce 0x20fc02083e30866)) (q (w 0xcac0188145029a 0x4ba063cd3d0083 0x31c02083fb06fe 0x157c25b80a8818f) (w 0x15606380550082 0x2a602a89870081 0x3472063ca83128d 0x34542294145809e)))) (q (q (q (w 0x53e4a4883a829b 0x53c4a4851f1a8d 0x1d4c3ac8901112a 0x347c41c414f8b1e) (w 0x1bb4198814f108a 0x1144018814d0a72 0x10402a80a916fa 0x1060168bea8063)) (q (w 0x1792018c32b0061 0x3054355405585ee 0x220c22082a28153 0x53e2738c5c829b) (w 0x1b8c38d8bfb16b1 0x2aa419987d10f22 0x68e29d83d5095e 0x2741348a150005))) (q (q (w 0x79e13c823705b6 0x6dc29f83ad09f1 0x10242068dd1066e 0x1d444b287530e4e) (w 0x1ac435a81e70d6e 0x14444e28d490652 0x21bc3a989270992 0x163c3ad860d0ea2)) (q (w 0x204c40187a10f0e 0x7d601884670912 0x18240b3809b1749 0x146c0a787f10efe) (w 0x83e0fb81890a22 0x163c3a984ab1b39 0x158c5a9820f045b 0x18343ac8ab9124e))))) (q (q (q (q (w 0x1d4c47483eb0eb6 0x2e8419883d51796 0x163c3a8896516b2 0x119c3ad860d164a) (w 0x83e5ad81f50b1e 0x27043bf8a150011 0xb6c63486cd04d2 0x264938279046e)) (q (w 0x2d7c28881890a36 0x1d444378753124e 0x1e8c2c7875d0c16 0x7d4107880516a6) (w 0x163c3ad860d164a 0x7d65ad848908ce 0xb6c134816f19a9 0x2e841988279046e))) (q (q (w 0x7d440c88251016 0x163c3a8886f12ca 0x158c018848908ce 0x1dfc3fe41f596b6) (w 0x2d4c260814f013a 0x1c341988d4916b2 0x125c18186830c1a 0x1eac11b865d1466)) (q (w 0x158c23383d50fa2 0x1444255881b104e 0x12245ad880d107e 0x277a0fac03103ea) (w 0x15e450a86b50452 0x14ec43c889d142e 0x205c2888189138a 0x2ae43a989271032)))) (q (q (q (w 0x83e2c78759112a 0x30c060839906b9 0x93c2e280e5011e 0xb34483814d18c6) (w 0xbd4120848d0062 0x5364658bfa8187 0x181c4d080c31076 0x534404423183ea)) (q (w 0x58419282311b3a 0x249c3038189138a 0x18345928759112a 0x23a41f583d50eb6) (w 0x2d645d083310ea6 0x1d444b28467041e 0x5360fa80310b1e 0x27fa061c1610185))) (q (q (w 0x5f439d852302ca 0x232c587809f013a 0x2f2c0a6883716a6 0xf541f58ba116b2) (w 0x23a430381f7041e 0x25943ac88950ea6 0x1d6c3068b250ea2 0xc423381f50b1e)) (q (w 0xcd41148ce4829b 0x2d4428883cf0af2 0x377c5a98a69179e 0x5344118789104a) (w 0x2ae444a860d164a 0x119c2c787590eb6 0xcda0a6c48903ea 0x2f2c5d08aab1182))))))) (q (q (w 0x1d444b28409013e 0x30a118c3d50b1e 0x21542608845064a 0x24044938511133e) (w 0x2aa419880d90346 0xf5441f853b095e 0xc424488271036 0x7d40a684671072)) (q (w 0x32fc12187f28187 0x26fc40e86a70bce 0x1f8452989d31aba 0x158c16d84e31982) (w 0x2ac24488031026 0xc4061814d9702 0x7d65d286088347 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1841990940500213764),(2,153941828894725),(3,69293757475227655951591546805219885062),(4,38093954964138663951529022349312111197781061926918),(11,17716936713),(12,17717067785),(14,11275534473),(21,15089778950057228369924),(22,15906611389),(23,1044962122310475815),(24,17114554581),(28,13691617436),(32,1067474619668471956),(35,14942214005766452543494),(36,959364588507529369),(37,209460992106537),(38,68726724976681),(42,1148548761762881695),(43,175930249535529),(48,1715923140913831961),(49,4685896380920652873750),(50,136903896244377),(51,229255422844996),(59,1049465171914481850),(60,127242468005662085500534803),(65,1243008891927830546),(66,1396185707433099302),(80,10256777031044749778962),(84,21542715417),(85,136904634491092),(88,1148556460089524446),(89,1148538315932745751),(91,1540282755445858323),(95,9187523510829735141544),(97,9408956498957286727855),(98,1540278906820091974),(99,209463877877798),(101,1121513969254867080),(102,9372081025208846450812),(105,999919527357005975),(108,8486488679886760657016),(116,138554371711188),(122,1441185969377509405),(124,15384854791045540691988),(125,153937466564628),(127,112162871017627),(130,101167016452254),(132,1067465274222330020),(134,138550948364351),(136,3568263526443546791099684667418792828747341842),(139,140754200223913),(141,6287802019077125167707926936289284),(145,572011035054719035),(146,5172638445673010718048577922982074),(147,233653469503535),(148,1925307),(151,990912328102264981),(157,1148531167496462510),(159,37782990633100968016298044),(161,11806479187917081387033),(162,1058467972921114799),(165,1153060608667246779),(166,77078208483404444899598420),(167,1071983718196175017),(168,10805805208),(175,33067701232617360569971961121351311009860139663364),(180,1315075283132653602),(187,1612358492499599401),(190,3991973603156778133476330016831340786514706436),(193,10847144907794660253730),(194,9408879933363896836265),(196,8121049124),(197,104466155413652),(198,1144051209986597076),(201,572015983461122086),(202,1715904446598553625),(204,8053252101),(206,441399498229973042),(207,68726724976666),(208,170428262187030),(209,9408893442514920792148),(210,76170960468621048444412002),(211,188572821504050),(212,8560118008201522495624),(214,70124745031655346285035656),(221,1342130966160039973),(222,15503802564),(225,1148547112294113455),(226,71939794188730202729169068),(228,8670969634171114709166),(229,8633923006042299793562),(232,14899929246),(236,1441211807900737568),(238,13578244842361549332517),(240,1914088669464338473),(241,138553297895597),(243,67964002589882122344745739674263273476),(245,121510263193749),(246,128653061865505),(247,846779546229661850),(250,7464194143096570781862767909453828),(254,8523849831),(256,1342104577746755623),(259,3022973),(262,128452426897000134244384806),(263,1053968770869960788),(264,128654538793125),(269,76775423666717570975252678),(271,9371999958213577736318),(273,117570913870297109673148422),(275,1333096279047479334),(278,66527634800699),(279,562984042241654809),(280,299612320583841945328999055376),(289,17181909161),(290,1044953874631794824),(293,767593554413274295213503217714),(294,11438035294467839049787),(318,544992183921819689),(319,193521361756192),(323,12987949039699693600800),(338,76472675572351267673178267),(339,11438116335071876055143),(340,71939794188730202729177243),(341,13825851550),(343,20871897182),(352,309518259229370525263004221444),(357,13691756731),(360,1062978719844016332),(363,70727768735087457810923579),(375,210015244214303),(377,14094708658021329158175),(381,17047216314),(382,954865384107442239),(383,93700237486280253547135032),(385,486442641329258546),(386,14094897809208229158973),(387,1724948482110431254),(389,108210298332287599078998054),(396,1720444883825385559),(400,1585407272540422176),(404,178126521466949),(406,1892530),(410,179226167328839),(411,179227241070663),(419,229255557242954),(421,13577641400147280494650),(423,1044953874631803016),(425,572025879535648830),(428,68726389440559),(443,127248593063336578107744306),(444,1148549312391266462),(451,1486240109874995269),(454,15385070990219155161156),(455,1712331),(456,140754468577483),(458,76776087542304000197845086),(472,959370087273791641),(476,1135029166586626257),(479,1044962122311229598),(483,77077839544019371282784442),(485,140202498285775),(489,14027440332),(496,14499546213186808733714),(501,186922815889413),(528,120960709206169),(536,959370086669648025),(543,1135035764394229884),(548,112162736734356),(553,121510733455532),(558,138553297944788),(560,139654620708927),(562,64079931385045329512218708),(610,1603372184301748292),(616,24764194924),(617,68726859595856),(618,307032101584110996091390001156),(619,9187451440589232742536),(632,90069069184355891866329122),(635,463904850439381017),(638,139102986395757),(641,8781695141208057561246),(645,136903627571369),(653,195720251088973),(658,25502392397),(659,202318529019949),(660,1603350193397997645),(661,25502392365),(664,16913375466),(665,636378258548796863727881904303),(667,77078319217912082685452462),(678,1144052860529082537),(681,2883601),(682,2555858464789129534723152861593606),(685,8671014676765800259753),(690,112161730027669),(691,563006584109310011),(694,76775497467204114939756746),(696,11806416166660296114208),(698,102266125508775),(707,237501088940082),(715,3080313),(720,75264229390606602075578504),(730,218256480714756),(731,1720492717882990702),(732,15533946492997081284612),(744,1720444884026638395),(745,10256777045888559407122),(746,38387453497865138430500914),(750,68725315690521),(759,3449173),(760,11806344093673095364656),(761,1769933346462285828),(762,8389410884),(763,1787947744971767812),(764,1805962143481249796),(765,1823976541990731780),(766,14351918195407746891782),(767,14794631044877875544068),(768,15089787958356128956422),(769,3615985224646304161817),(770,1148557009912447198),(771,15705358435),(772,202317387923497),(773,3547457),(774,3514721),(777,3252489),(778,3318025),(779,139104060407995),(780,140754468700347),(781,1144052852139614311),(782,14610163604140780027908),(783,14794640053176776130566),(784,14942204997467551956996),(785,140754468823260),(786,124830888998110492875522146),(787,33249408106538926386593830),(788,1630386),(789,20770769650273719131777556246398287876),(790,124825059142337090847719446),(791,22817710085),(792,126034501461787381667807268),(793,15052948535398095282194),(795,3501389876062725722847928400967514099112001540),(796,3252501),(798,3350805),(799,3186967),(801,3252503),(804,3449113),(805,14462675240287337824262),(806,572015983460925502),(807,14351972229807048187922),(808,3219739),(812,233103042428978),(813,231453774987314),(814,235302065684530),(816,1769938845497073698),(817,3252517),(824,3449129),(825,3481897),(826,3547433),(827,3186987),(828,210564866211899),(830,463924643192332329),(832,3350827),(833,3514711),(834,3514715),(835,3547451),(836,188574767890526),(838,3449143),(841,3547447),(842,3383611),(843,3416379),(845,3383643),(847,1058470172212977850),(848,486440442171621408),(854,21542715424),(855,3416411),(857,3318085),(861,1153061708111864030),(862,3318087),(864,3187019),(865,3219787),(867,1274576973897236555),(868,3023211),(870,229254751731762),(871,1603340847884378153),(872,6937317024745032777343609151553577),(873,463903750927810601),(875,1153060608600137915),(876,76473229051235222850707609),(878,3514709),(879,199018987479114),(880,569483248557709473859642834972),(882,1396148323836379174),(883,31133455808773400576704534),(884,1071985919098699949),(887,270248416456818729),(890,136904701550776),(893,101167016509588),(899,25703464992),(900,118761551593629),(903,170428262187046),(904,3449189),(905,170431215001641),(906,108207494967681380520935510),(908,579387977797812130688010534940),(910,1896075923175522342),(911,15385719593235207012426),(914,3383659),(915,3416427),(917,3481963),(920,981868287690989591),(921,255039223659079492821659549700),(925,2089303612203088261587729672962052),(926,1032550203062307902871061282857),(929,12617996332616565530703),(930,139103053717676),(932,11275534393),(933,846777896559509652),(934,140203303690447),(935,139652943757487),(938,6862945469983722627130),(939,1585418807747452946),(943,140754200207529),(944,210015244501051),(946,202326044966953),(947,195720318378052),(952,572017633063993403),(953,9335029894578305269913),(959,22971103372340579086237702),(971,2150128559605563366727380833026052),(972,15386372533258498916356),(985,1396185709312098329),(987,9445872506752915439803),(989,945879890288464348213743673400),(991,8560329705973794521246),(993,1148544913472348346),(995,70729982623616523827839035),(997,1153061708111732943),(999,140212620121136942168407401222328949981188),(1001,481941790480973874),(1003,1135029166586626245),(1005,13577938637723626487916),(1061,230905831211037),(1062,231455587098660),(1063,9482765994898857951380),(1064,4685959442312767201359),(1065,4464553466435654320178),(1066,195720318345284),(1067,76170222679947085563789374),(1068,14462598659850004201478),(1069,193132550029958606017521565700),(1070,31132717722809079288692740),(1072,136904701624535),(1073,210015244632123),(1074,1148538865957069002),(1075,139104127639708),(1076,3375225),(1077,3137657),(1078,15906717853),(1079,3383607),(1080,170978219204633),(1081,188180185409898270404082974724),(1082,129758144454826),(1083,1751918947952803844),(1084,196819762864166),(1085,14499483139698522718212),(1086,1058467972921122975),(1088,1139541013624758459),(1089,139103053766828),(1090,23623090201),(1091,15772475570),(1092,130307899932843),(1093,11437445230550160130089),(1094,11437373172956122202137),(1095,3481957),(1096,1148548761293119647),(1097,186926976639058),(1098,3481959),(1099,2941239),(1100,1414200106009714714),(1101,2089303614318450173478051860496388),(1103,3088741),(1104,25569517662),(1105,139100771663935),(1106,195720318345252),(1108,309509492819902224035546710020),(1110,1630371791967707210),(1111,199018987479082),(1112,1148549312122773662),(1114,1342104578082299938),(1115,1121514519010205719),(1116,17046167611),(1117,3383655),(1118,118211795796118),(1119,186923084324869),(1121,25994783133570890270375942),(1122,1040455773166313638),(1123,1144053410217820348),(1124,3137879),(1125,108211478892380371997573199),(1126,130857454854370),(1127,27649843256),(1128,11585325479042191155250),(1129,140201558532283),(1130,3088681),(1131,837761898191315002),(1132,1148538315932745878),(1133,3088753),(1134,3088743),(1135,544996034964373574),(1136,3383679),(1137,3137913),(1138,572023680042254392),(1139,136904768684201),(1140,3416405),(1141,2924885),(1142,25233924137),(1143,544983389372350484),(1144,175930249535513),(1145,544969643530698774),(1146,986406529182982294),(1147,125736255201705019729969202),(1148,210015244476478),(1149,196819762864169),(1150,1121523864994226360),(1151,66524614565913),(1152,3416445),(1153,25502392379),(1154,572016533485371440),(1155,139100973129882),(1156,195721459195940),(1157,47832715567129),(1158,104466222637210),(1159,2892117),(1160,210015244378174),(1161,16711876777),(1162,631424684449514595672095678623),(1163,1148556460089393342),(1164,3088705),(1165,28253823017),(1166,37782141875681603420045337),(1167,69827377741884),(1168,136903627808937),(1169,3514649),(1170,25502392380),(1171,3416421),(1172,572023680512278584),(1173,18858582072),(1174,210030344265807),(1175,2891897),(1176,382849953355268116),(1177,153933305790472),(1178,193520154107929),(1179,572017632124469280),(1180,8523817070),(1181,1071984270166999255),(1182,1153061707843354831),(1183,1153061707843297487),(1184,851281496589574292),(1185,210015244443710),(1186,196821105041446),(1187,196819494158374),(1188,196819964190790),(1189,196821105041478),(1190,3137899),(1191,999919527357005982),(1192,846777896962203817),(1193,563009333626552370),(1194,3113085),(1195,1071985919501590726),(1196,195729781760005),(1197,76473266012302106510975184),(1198,190221619224602),(1199,130857454854347),(1200,16712007833),(1201,14832771278),(1202,3383639),(1203,3449175),(1204,14094267337698205089876),(1205,25636626526),(1206,4612172461069052846130),(1207,25636626519),(1208,136904768675993),(1209,53170762860096022305413001884616146948),(1210,25703719020),(1211,563003834994483250),(1212,140754200232089),(1213,25636626542),(1214,66526158405700),(1215,210015244443707),(1216,1071983720074371111),(1217,1121527164602957990),(1219,129207516233947),(1220,2924665),(1221,127008022667414),(1222,13577839558530884788326),(1223,9335052420824390123678),(1224,57491281268285435705404506314727538692),(1225,3121273),(1226,224306009833541),(1227,196819964190758),(1228,1139531116745236676),(1229,207263646760980),(1230,209462670016532),(1231,25502392427),(1233,1024121),(1234,229256563884091),(1235,14315015698961427202052),(1236,1071983720075411625),(1237,1261038683667218452),(1238,981901272838471763),(1239,101167016476733),(1240,1071985919098839210),(1241,193520355377177),(1242,977384485179130009),(1243,175925618933791),(1244,11476992165),(1245,1393943594006249017603099852902606791250067460),(1246,4650189954263185756297622998032003089786224646),(1247,1042417452724886891449029165078),(1248,1441185969377484837),(1249,25233924121),(1250,23891632196),(1251,4685968424769855832102),(1252,972886380290646085),(1253,12987949040799339446304),(1254,1396185707432951830),(1255,10330361346455935025160),(1256,111234384588413132113502245),(1257,116558433779769),(1258,210015244607575),(1259,1544804495136325654),(1260,136903694557337),(1261,1441185969646010393),(1262,9408897943914652590239),(1264,208924122595430),(1265,202317388046415),(1266,68727597391928),(1267,1396148323836379158),(1268,11806488197316097802265),(1269,170430141259801),(1270,1148548761561784510),(1271,1612349146651181097),(1272,1396185707231723542),(1273,210015244476475),(1274,1441185969646010413),(1275,195720318378020),(1276,14899937495),(1277,544994935116857380),(1278,1441220604396503085),(1279,66527702040612),(1280,7139640940416482616440574928093188),(1281,140754602934383),(1282,186922815889428),(1283,69826169520169),(1284,140754200363177),(1285,1139532766214004938),(1286,1044949475913695303),(1287,210015244607582),(1288,193520154107984),(1289,186922815889476),(1290,195720317820963),(1291,202317522370601),(1292,69827109437531),(1293,1315107718994124837),(1294,1720444883825385566),(1295,1540282755446358041),(1296,15772475579),(1298,3088727),(1299,22884892697),(1300,51682885648409),(1301,195721459228708),(1302,1333096278779019272),(1303,1144052859253768250),(1304,8120942617),(1305,227055728476210),(1306,423386199232045081),(1307,1071986469458731210),(1308,196819964190755),(1309,14315164335341316472836),(1310,544982289659396116),(1311,210562181644356),(1312,3449191),(1313,3137895),(1314,3137847),(1315,1148547113099706558),(1316,196819762864175),(1317,136904768676024),(1318,1148544913472209071),(1319,140754200355031),(1320,210022426263679),(1321,963886878691065879),(1322,6490571636381631336493312626442244),(1323,1135033560136146968),(1324,140754200223897),(1325,23623032863),(1326,9150544430646607282340),(1327,6789163015433339715732),(1328,2892073),(1329,210015244574767),(1330,1925298),(1331,9335110969269954240684),(1332,196819762864198),(1333,972894631460651144),(1334,1540292101295194191),(1335,210015244632111),(1336,1135033564296896598),(1337,3416189),(1338,3121505),(1339,15975132595802635272200),(1340,140754468823259),(1341,1144052860529082552),(1342,140754199847065),(1344,563010433741979690),(1346,178126521458757),(1347,128657088421972),(1348,3137905),(1349,210563859578960),(1350,8389599288),(1351,27985420396),(1352,2892119),(1353,140754200363221),(1354,1540282755446104089),(1355,139100973129898),(1356,196819494387719),(1357,671102870636609592),(1358,77077802695573817677013151),(1359,1851579),(1360,51510039263269477034480102181489917956),(1361,1396146674166276143),(1362,1071985919501590743),(1363,3121495),(1365,14610172612439680614406),(1366,495455339551670313),(1367,4685936899572464238633),(1368,6287846589754574833308907799101444),(1369,1531327239747706931),(1370,66526292648004),(1371,127008492937429),(1372,3481969),(1374,4685968447312394436646),(1375,136904701313177),(1376,13355938164705535516714),(1377,1540300897656692806),(1378,572013783833788466),(1379,3023169),(1380,127558852436136),(1381,1071985919434211494),(1382,1004406083547447455),(1383,122060489154714),(1384,25636626463),(1385,1396176911138701359),(1386,140754602672223),(1387,130307832791211),(1388,9335110951675620638893),(1389,9408839380075791401135),(1390,7969822195093433688212),(1391,210015244501023),(1392,13135396890949443747880),(1393,1053937981793312933),(1394,138554169589859),(1395,207264854679577),(1396,1630362445917511754),(1397,896345363866272971666406260810),(1398,1144042956669296749),(1399,16711925975),(1400,1441185969646010397),(1401,896339319089528878440542552106),(1402,9408825884121323061434),(1403,124809067028630),(1404,1044957723593662600),(1405,140754601893951),(1406,1396149973305196582),(1407,139652608213087),(1408,119861129764959),(1409,262466865186225998014206574598),(1410,981902380738797652),(1411,126458199302230),(1412,222852783929093822619559444484),(1413,126458065084500),(1414,495452589362921513),(1415,186922681647181),(1416,3763473600043745951748),(1417,1153060607996043462),(1418,210563054059570),(1419,3456766605433942619774236212266476973188055046),(1420,445897599560597508),(1421,4605253625684767295239665535438140985753780228),(1422,1148549311249539162),(1423,1148549310846885972),(1424,56628875845673),(1425,1148549309102055482),(1426,23623090193),(1427,140754200355029),(1428,1845887458651552692312483112730628),(1429,7895963137011475988539),(1430,1585318747558830101),(1431,1396185707433099286),(1432,1396149973305073702),(1433,3137857),(1434,995415378645057725),(1435,4683302148164747874172463977097869418901323780),(1436,202317522141225),(1437,15121652085187000624538223610226065412),(1438,13208364209366475874383),(1439,2679109),(1440,96723437271833789220749368),(1442,131407344877727),(1443,1153060607660613797),(1444,14351949740946371952644),(1445,1139547609620979860),(1446,1053958869560975444),(1447,1153060608599883932),(1448,24696963149),(1449,23623090205),(1450,1135043461243666541),(1451,756688306120753175),(1452,1540282755446382614),(1453,1892539),(1454,140754200354969),(1456,10920972421984172711972),(1457,136355146301539),(1458,1333096278779002897),(1459,1117021358972141679),(1460,1144031967324389459),(1461,122060220711070),(1462,1540300897388240918),(1463,1769969080590188548),(1464,202317522370607),(1465,9335124487216131555484),(1466,13577857572929260019792),(1467,193141617527008043445176549380),(1468,9187518994583777738920),(1469,1540282755445907475),(1471,15384863813639971684378),(1472,136903896236219),(1473,1035944471051493460),(1474,66801121355896757796634760),(1475,136901748433065),(1476,27985420347),(1477,4686036004053235204121),(1478,1603350193733214249),(1479,8191336271657602695258),(1480,8744711555226010878104),(1481,120960977551519),(1482,12765570287405265018909),(1483,93696436884974090198597657),(1484,23623090253),(1485,231454110531634),(1486,2892123),(1487,215510051045447),(1488,1540282755446382662),(1489,1540340480276619349),(1490,24482445145825900224364548),(1491,1139531116745236628),(1492,10256777031044749778965),(1493,120960709206212),(1494,1044953873959755847),(1495,1711506411228708950),(1496,2892097),(1497,1144052859253981268),(1498,1153058408100077721),(1499,1441185969377509401),(1500,1441185968840581145),(1501,1135028614817333413),(1502,11584834534455803854867),(1503,8389599291),(1504,208915598377005),(1505,15237506057474258165830),(1506,1396182409099395094),(1507,1878059875398467634),(1508,210015244607550),(1509,188022327492615),(1510,24696963089),(1511,66527836332112),(1512,4685968450061173481513),(1513,175926021652497),(1514,69826169782340),(1515,1720503715952058462),(1516,136904768684185),(1517,1441185969646010415),(1518,572016533485207614),(1519,202317522362409),(1520,1715923141182242890),(1521,1558297154224300058),(1523,120960709206221),(1524,1396146674166259734),(1526,10403119255),(1527,1121518367436087494),(1528,188180185631299740482142339076),(1529,1153060604774555796),(1530,65798368007487139863547262943834980356),(1531,1067481767165255834),(1532,544996035299770424),(1534,170980635459634),(1535,3615931166055868022806),(1536,16980213949),(1537,972894628306198681),(1538,959370087072415897),(1539,1121513417821536409),(1540,17181909145),(1542,105015844126875),(1543,118211795779737),(1544,1724175665335251888982071854546948),(1545,69826169618494),(1547,13893099706),(1548,1153061708111863998),(1549,7969822187946138304648),(1550,210015244476503),(1551,175925887459369),(1552,1333096278779019300),(1554,1751954682080706564),(1555,1747420847360221218),(1556,7220805245081124257903483862253574),(1557,66524614721561),(1558,1004406083547381919),(1559,8154442768665032409258),(1560,1878060973702135858),(1561,8560329705973794463902),(1562,170432825466915),(1564,14094708658021329158191),(1565,68727597793340),(1566,208915598770235),(1567,13578199813512101249071),(1568,23623090207),(1569,25636626511),(1570,122060220342422),(1571,1531271707766530077),(1572,102770500975310554949681181),(1573,1531271707766693965),(1574,112162736898212),(1575,1540282755446358047),(1576,544983389372465174),(1577,11437553313642279329817),(1578,589329282357264517747296239775),(1579,199020128329770),(1580,1540281106178916377),(1581,139654017310878),(1584,23019380823),(1585,139100771614868),(1586,13577947644923015446636),(1587,1540282755446382617),(1588,229254751756307),(1589,1148546562538299551),(1590,4612172441276031369264),(1591,1720568580225613855),(1592,1148547112294277310),(1593,13356577745122995585098),(1594,84627943571735746118361110),(1595,1540278907021344790),(1596,188022595969046),(1597,1720444882751512638),(1598,24482555826290342481674244),(1599,1540300897656692758),(1600,1044943978355556433),(1601,1044962122311393487),(1602,193520354959385),(1603,25502392349),(1604,69827109281854),(1605,1148544913472184495),(1606,188022595969094),(1608,1153061708111864023),(1609,16711622793),(1610,267919925828286292564210859373809248666995222676291588),(1612,1540278906820091926),(1613,7969921293529239814280),(1614,1121499673255051412),(1615,1148547113099509926),(1616,1724948480298278938),(1617,140754468692181),(1618,66527030820914),(1619,66527634800690),(1620,1720444884026613847),(1621,120960776315037),(1622,1144042956669263940),(1623,1441211808303480877),(1624,145655974592827369775372087065332959723524),(1625,65893504672012993299824796),(1626,1153061707843092655),(1627,6288116494234483329109414275072041),(1628,193522570027085),(1629,17780513774477086588953870896099098630),(1630,66527634686008),(1631,175926021529625),(1632,16711999641),(1633,140754468831445),(1634,23891640325),(1635,93701049016884614824083494),(1636,9408974521052914499759),(1637,1153061707037761695),(1638,16711852201),(1639,1724205376501026591808506092896260),(1640,1121517267924459716),(1641,3137883),(1643,139653681111143),(1644,1144036911100182649),(1645,120960776315033),(1646,96723400612524579241836600),(1647,65289890294403826093072520),(1648,1044962122311188519),(1649,1071983720075550886),(1650,12064512921968861904900),(1651,29621892683356498305630233),(1652,186922681393172),(1653,124809469690071),(1654,130857387614374),(1655,186926976655445),(1656,193521361985568),(1657,140202699579566),(1658,16711868585),(1659,8671010170415783207082),(1660,8523595801),(1661,1148544913002635438),(1662,1044949476383965320),(1663,1071983720075550889),(1664,25636626523),(1665,175925618925600),(1666,231454580465705),(1667,12819169447),(1668,1607815856048619556),(1669,1441218405373280297),(1670,846777896626626708),(1671,1139528917520294041),(1672,1148547113166889175),(1673,1022656044101626306607190163460),(1675,12987768866575594233864),(1676,139650795888798),(1677,1558295504554115098),(1679,68726859554886),(1681,940928130906122115807020515387),(1682,7822266261850673152156),(1683,1135035757280305188),(1685,76473339803783100890841307),(1687,196825936879654),(1688,175925887434769),(1689,1144052858179518559),(1691,14765695129),(1692,1148556460089524414),(1693,1135033562417799270),(1695,963886880972759098),(1696,1053968770869780564),(1697,1612349146919657510),(1698,1603420021513486404),(1700,193520355352645),(1703,116558635663509),(1704,1062978719843868847),(1705,1720501515855061054),(1706,16913350765),(1707,140203236122793),(1708,122610245099694),(1709,231455587131428),(1710,7896161310239963643963),(1711,13356478654934936109130),(1713,120409745252511),(1714,1603421121025130564),(1716,846774597823176852),(1717,9150639005131887558712),(1719,1153061707239121071),(1720,1148548761763045562),(1721,1144052860462088312),(1722,1058467972921155770),(1723,963872585039691799),(1724,124834799207891881519792151),(1725,121507981590685),(1726,1135024768069632083),(1727,1040454124167684287),(1729,113262516879511),(1731,51682885672985),(1732,1711506411228061782),(1733,128658296529007),(1734,208922914275453),(1735,1053944575909773375),(1736,1135009369202589759),(1738,1720501513976012894),(1739,1116990575398289556),(1740,139104060408012),(1741,767586904288320802571554373688),(1743,3615985224646304251963),(1744,96722551828105056888487968),(1745,103371791617131180762841170),(1746,103371644043178590817992786),(1747,1144050659156230239),(1749,139650460008511),(1750,1720503712999268446),(1751,1657393389731930160),(1752,1144052859253620860),(1753,210015244574779),(1754,990912328102264988),(1755,9187433415194398982300),(1756,94003280755515051796291625),(1759,8634112146776456134715),(1760,986405429604466837),(1761,9371981919624604139580),(1762,8523669545),(1763,1135033561209888892),(1765,1040455772025512107),(1767,209464347910182),(1769,11437945212578613067835),(1770,6287846589754574801783710407507972),(1771,23623090255),(1772,13577857572929394262096),(1773,84632703417240687384920084),(1774,569517103424881532422330974258),(1775,1035945569489346646),(1776,1878129702909657138),(1777,1486237360290619461),(1778,1053945679448473754),(1779,1053958868487168084),(1780,103372529207656657791410258),(1781,896376195015907564460742189134),(1782,16711491737),(1784,139648178307105),(1786,1540282755446382623),(1787,9371999948316764438590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475784 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a45d084a71301 0xf5434689670cb6 0xc46ab80aa8467 0x28a43ef42478186) (w 0x7d2124cd3f100a 0x78411589b701ea 0x1e043cd86a70e72 0x28d411986590fba)) (q (w 0x12ac1ea82db046e 0x12d461941f58a22 0x158c0fb81f48537 0x24046c441f58e92) (w 0x32fc65a86a50bce 0x1fd43f182db0536 0x3304123824903ea 0x2e040d1846709c6))) (q (q (w 0x2ac244848d091e 0xb5a0fac0c30062 0x209440583d51982 0x2ac244846703ea) (w 0x68c01880c31702 0x25945d08bae8187 0x68e3a987511202 0x7d64018d5d1039)) (q (w 0x18aa123c993175d 0x28aa124cb5314b6 0x35244ca429b8efe 0x1d4c49384bf03ce) (w 0x10343ad860d10de 0x1d444b284070b02 0x79c2878d2a83cf 0x1e843c384b308ce)))) (q (q (q (w 0xc440184891026 0x14cc2af81c30547 0x2bf215ac0c31832 0x5bc164c2db04f2) (w 0x115c15142d7993e 0xcc415a821516e6 0x163c3a8886f05ae 0x70c40184b30abe)) (q (w 0x26c210ac0310186 0x2e841988c9f0426 0x2594259855f08ce 0x2e92151c0c30ea2) (w 0x15fc4db82b58572 0x256c1158d0b0a1e 0x136c27383490fea 0xb6c57e816f193e))) (q (q (w 0x1d6455c84b304f2 0x1d74305875110de 0x2d4c24487a30f12 0x306429982a3100a) (w 0x157c0e181f708ce 0x1d6c30680c30912 0xa8c2ed8a788547 0x8562c782150186)) (q (w 0x6140b78b310ff9 0x101c16d8331193e 0x259443788270966 0x34ac5d28764830b) (w 0x307c13a89b70572 0xa8e3d587910456 0xb5e25984e70ab5 0x7dc151853314f1))))) (q (q (q (q (w 0xa8e0e1880d0abe 0x2d4c15182d70ff9 0x61437f87350d46 0x70c40684b308ce) (w 0x206c244882707aa 0x61610a80c30062 0x240440e8c3d1005 0x16c210ac7530346)) (q (w 0xf5420382bd154e 0x209c40d880d108a 0x143c19882150b1e 0x306410c8d51193e) (w 0x70c23381850bda 0x30c25980310912 0x2f0c2a28ab0830b 0x5fc04e809f0e76))) (q (q (w 0x1d444378afd04d6 0xb6c13c82370b32 0x8563d087bd0f0e 0x204c40b82a39006) (w 0x61406c81f708ce 0x30c0e184890062 0x12c411c885285af 0x9e404e809f0e76)) (q (w 0x202440284070812 0x2fc21a4cd3f0f0a 0x229442a89c11a92 0xd442998cdc86a3) (w 0x5fc53c84a90996 0xb6c3898afd16a6 0x2e84411878904f2 0x1d6444a8753124e)))) (q (q (q (w 0xd243ae860b10de 0x25943ad860d164a 0x70c06c858f0ea2 0x119c24481f70186) (w 0xed45fc435f8062 0x34ac2878231079e 0x7dc13c8a790a66 0xfac6ea84670abe)) (q (w 0xd24437875311d2 0x25943ad860d164a 0x70c06c858f0ea2 0x119c24481f70186) (w 0xd42118c0130062 0x29e42998d2b0a1e 0xb6c3898afd02fe 0x208c3c48b5304f2))) (q (q (w 0x1d4c493855f0462 0xd243ae860b10de 0x25943ad860d164a 0x70c06c858f0ea2) (w 0x119c24481f70186 0x61416b835f0062 0x204a118c0c3096e 0x9245e042a38546)) (q (w 0x296c24e8d49174a 0xfac4078b531426 0xfac5928ab10493 0x18340098baf0666) (w 0x68c474890110de 0x163c3a987510eb6 0x8c40fb8d3b0546 0x30c0e1818501b2)))))) (q (q (q (q (q (w 0x61601884670912 0x123c24684e31865 0x68e01880ab0966 0x8c625984e50ab5) (w 0x536018814d0309 0x203c16d8cc110ad 0x30642f381c30912 0xc405582310346)) (q (w 0x1efa151c0c3030a 0x375c12442d789c6 0x259c47489010e06 0xb5c1988ba10dc6) (w 0x9263cf87b9100a 0xc941e68ba316f1 0x259c3068a13093a 0x240c3b4876d0bde))) (q (q (w 0x92401880ab0462 0x68c60c85e7029a 0x70c0c280ab0966 0x123424781f70186) (w 0xa8c01884670912 0x12e15e804a85af 0x92416b8baf0fea 0x123424484670546)) (q (w 0x12cc0e181f7091e 0x8c40d18c190bce 0x30c0c280310156 0x151c4cb40c3829a) (w 0x123c06182aa829b 0xc744a740c3891a 0x68e25a84e1030b 0x27fa124c2b910f5)))) (q (q (q (w 0x2dbc43d81dd0a46 0x2ae43a988e9161e 0x164c3ae860b0eb2 0x21ec15c830c83bb) (w 0xa52151cbd316ee 0xa5615c830d039e 0x31245e981dd10b1 0x259430583eb1796)) (q (w 0x1d4c3a8875d11d2 0x11d41ea82790b26 0x312415141dd88e2 0x13c64581a285af) (w 0x158c0618a4d0432 0xd7e107881a86a3 0xe661a880310386 0x6b21eec38f19f9))) (q (q (w 0x366c00d85e50512 0x21bc6e982db04f2 0x163c1af87510abe 0x1dc40b83ff009e) (w 0xd441cc88030186 0x2ac20d6c0311036 0x9e42cc875110de 0x110e06185e48733)) (q (w 0x85c54b444f85ea 0x378210bc2f5089e 0x163c3a98809046e 0x14444e8444f87aa) (w 0x122602386650312 0xb5e1f582d710b1 0x88400d82890355 0xed459c857d0ff2))))) (q (q (q (q (w 0x77420382d7079e 0x1f9c0b7809f013a 0x8dc4f586e504d6 0x2024587827905b6) (w 0x2ae43a988e90f92 0x1d74305886f0eb2 0x163c3a889651796 0x37541a441ab87aa)) (q (w 0x23a41f5886f080e 0x1d444b28bcb0ea6 0x6b406c83d50b1e 0x7dc01883ff06a2) (w 0x9e43cc8ddc83bb 0x88647483eb07fe 0x2aac11084711561 0x21bc0ee847508e2))) (q (q (w 0x2f2c3a988e907d6 0xf542c7875112ca 0x30c03b80d90356 0xffc1a881ad042e) (w 0x18342a981f70062 0x85c06c858f0eb6 0x6b601883ff06a2 0x24046c68ae50c49)) (q (w 0x33220eec7530ea2 0x313a1a4c1ad0186 0x2494420435188ea 0x123e17a8916891b) (w 0x20ec24bc99f106d 0x123e061848e8963 0x76c4ff4533835a 0xfac62389a703be)))) (q (q (q (w 0x176e2c7875311d2 0x18ae40e8bbf1005 0x24044f084a90c49 0xffc2c787510ea6) (w 0x14cc01881ad1346 0x7742c745338692 0x2aac39d80c483bb 0x8e44b385b906a2)) (q (w 0x267c4b687690476 0x1f443d5879116aa 0x211441f84af07aa 0x36440d81c3018b) (w 0x6b41a485331072 0x6b60fb803107fe 0x68a0e1c217091d 0x85e52685630432))) (q (q (w 0xe946f54349809e 0x1b146ef8d5f179e 0x10cc51c8c690bee 0x12bc6ef87a30f12) (w 0x22543a98727124e 0xc4409858f0eb2 0x30c1a48823104a 0x85a1a4c1c3035a)) (q (w 0x85e0e1804f0186 0x29a413583310165 0x1d643a8889510de 0xb6c11b82790b32) (w 0x2ce01888171006 0x2024534833116d5 0x123e3ac8895009e 0x14ce4c783670dbd))))))) (q (q (q (q (q (q (w 0x9a40a983cf1611 0x6245e7851b0dbe 0x1e9c11b827918d2 0x1d4c39389270f1a) (w 0x14ca312c75110de 0x1d4c393804f0a72 0xaec07c46478186 0x17dc4d38bf5028e)) (q (w 0x27040a983e51692 0x146c29f86cd04d2 0x9e46348189197a 0x1f243d38625046e) (w 0x21bc3a989270f1a 0x3e63ae860b0ea2 0xb6407c853b0a65 0x181c247864713da))) (q (q (w 0x2cc0fb804f0866 0x85c3a987270186 0x2ce2c781c30692 0x9ac048818511b1) (w 0x163c16d875110de 0x2cc4058279046e 0x70c1a480c3009e 0x2ce06181c3028a)) (q (w 0x2cc1238cc90249 0x3e606181c3035a 0x3e42af80b30161 0x13c0e840b38186) (w 0x2cc06181ad104e 0x13c5c081a28167 0x158c0618a4d0432 0x2ce01880b30156)))) (q (q (q (w 0xaaa07cc0e7120d 0x14fc5e741258ac2 0x6162738a9c828b 0x4c0078c510f45) (w 0x6b616d880a8347 0x14445e78c7d0af1 0x100420181e68387 0x1d44519886f04d6)) (q (w 0x9e42c884ab0a22 0x200c40c82db046e 0x79e3c387a11026 0x2cc061818518a9) (w 0x30c3e182ab0bca 0x55427c42178166 0x198c36581691bc6 0x7541128aab0c02))) (q (q (w 0x68c2bc8a17079e 0x62465e8bcf179a 0x2ae43a987270a22 0x85c29c85930eb2) (w 0x1f0c155810f0866 0x85e13c80b30186 0xf545698a6d05ad 0xad210cc23705b6)) (q (w 0x1fec6ec8d0b02ea 0x89616d87a90f1e 0x6c27382890351 0x31240b78219044a) (w 0x182c58782690496 0x23a455c886f12ca 0x1d4c3ac87510eba 0xf5416d82370b26))))) (q (q (q (q (w 0x1f34412880b04f2 0xaac08782170f52 0x30c3e180b303ce 0x2e820f3c03116b6) (w 0x2c4416b821788e2 0x13d427981b5036e 0xb6c1358219013a 0x1b742c3860b0d26)) (q (w 0x196c394865d0d06 0x284a10cc23707aa 0x2745888ba102be 0x5bc0da81b704e2) (w 0x14e40d484f509e6 0x1ff40c2801b09ce 0x1fac10c827304ea 0x1a0c39489eb161e))) (q (q (w 0x197432d86930dba 0x12ac28882db0b0e 0x203408783d5046e 0xaac40d8827107e) (w 0x79c3c887ab0fa2 0x1f0c26480b30866 0x57e0188b5b0186 0x17f443b809d1931)) (q (w 0x3c63b87a2830b 0x23ac28d41e78026 0x1b244574219961e 0x14442a081b5142e) (w 0x92e0c08996844b 0x15e42bb8c4b16ed 0x318a15acbcd07d6 0xf540c481611536)))) (q (q (q (w 0x57c018820f04f2 0x8a428b8578841f 0x15a402a82aa85af 0xcd435e86648693) (w 0x29a4288818913a2 0x2ae444a83490746 0x83c411858f0eb2 0x83e0af80b30186)) (q (w 0xe6402284710429 0x1ef43d088171006 0x60424440458f0e 0x2254465887906a2) (w 0xf54257875112ca 0x1d6455c853b179a 0x68c22782158b1e 0x28e44de4045808a))) (q (q (w 0x1d4c3ac8927112a 0xb6c2c784af04fa 0x20146ef8823046e 0x83c02287a31026) (w 0x1b32022c15f0062 0x1ea43c786070f32 0x151c107caab07aa 0x1d4c41b87cd0f52)) (q (w 0x164c3a8896506a2 0x100e018881907aa 0x1d4c3e687a9041d 0xf543a8896506a2) (w 0x604171830a841f 0x225441b8403041e 0x164c3a8886f0eb2 0x85a107c0311032)))))) (q (q (q (q (q (w 0x259410782178666 0x9e441b85930ea2 0xc40228819104a 0x33bc631404582be) (w 0x12bc28884c102c2 0x23a441c80311036 0xc406c8827124e 0x15dc28a887a841f)) (q (w 0xb5c5248ba510b2 0x2b8c451430b8a76 0x3bc11d8d250236 0x292451c830b0e76) (w 0xb34120853b14d2 0x1cdc1a888fb0ffa 0x83c34586e30e36 0x20fc3e887ab0f22))) (q (q (w 0x209c40d83d51072 0xc406c83490746 0x30c059815f008a 0x5ac44183ca8237) (w 0x1ff412082cd049e 0xd2408d827304ea 0x11406c80b30186 0x25ca022c15f0062)) (q (w 0x332c092411b81ea 0x17b406185df0166 0x11401881dd008a 0x14a4093871883bb) (w 0x123452d82c50586 0xf5446582151082 0x181c1af84b10346 0x1d4c48089271aaa)))) (q (q (q (w 0x1d444b28759112a 0x7742c7875b0c1a 0x20920eec031008a 0x1d4c48081dd1b12) (w 0x20a0eec0450b1e 0x1e64135888d013a 0x14ac2ff861d0c76 0x240447483d5161e)) (q (w 0x2d542d7420f9892 0x22b2185c8451202 0x1cac50986c51bc6 0x1da43b585ef0b72) (w 0x1e44062899f0aa2 0x12bc42283d50f56 0x20e410b8433107e 0x114413830b0dc6))) (q (q (w 0xc40af81dd1036 0x61404e8be8808b 0x31630e89a70bee 0x219422685bb0551) (w 0x17942ef82ab06fa 0x15606180b300aa 0x15602a855d0391 0xaaa0afc0b30186)) (q (w 0x57c02241858166 0x2cc63882aa82bf 0x726061804510fa 0x7260e480b30275) (w 0x7240eec55d0161 0x57e0af80450186 0x31432a80e30529 0x8dc135809d0bf2))))) (q (q (q (q (w 0x312434b83d5161e 0x202416d827911d2 0x38e47483eb0f92 0xb6c17182211555) (w 0x23a41f583988393 0x1d444b282170ea6 0x5e40cd42218b1e 0x30c6ba8442852b)) (q (w 0xe62154c15f008a 0x205c58f84cb0666 0x1e1c3de87a11006 0x1d6444a85570a72) (w 0x2a82185c0310b1e 0x265c0e4885d0476 0x1d4c3dc8809042e 0xd444378759112a))) (q (q (w 0xf542c7875112ca 0x6ac0bd80e28393 0xb6c3728bd30442 0x1d74305886f04f2) (w 0xf543a8896506a2 0x23a41f581c9046e 0x14e4219858f0ea6 0x57c18581a300ee)) (q (w 0x30c15485570062 0x35d45234077808a 0x14bc468887481c7 0x261c1bf8883089a) (w 0x1a5c402823705b6 0x1140af858f0ea6 0x83a03bc0770186 0x28f4474886f0c16)))) (q (q (q (w 0x9e43a987510eba 0x1e7c3dc880f0b2e 0x2c20bdc3d50f0a 0x1dc02280c30aae) (w 0x17f42ed89248163 0xc9c10b817b05c6 0x1d4455a890112ca 0x165c08784a90ea6)) (q (w 0x1e7c3dc880f0556 0x2f4c44d826a82f7 0xd4411b82db0dca 0x182c1f581e7042e) (w 0x1d74474886f12ca 0xf542c987530ea2 0x34ec315817b04f2 0x151c125417b848e))) (q (q (w 0x2cc058817a8347 0x774018807702be 0x1de02280c300ee 0xc403b80e301b1) (w 0x116022815f0186 0x1de0598c6b0555 0x299c29781c110e9 0x9ac1a3868a8163)) (q (w 0x2bd447a83670122 0x8dc40c8539068a 0xb6c13c80311006 0x1dc15580311006) (w 0x2cc02289ed0ad2 0x52463a81c281b3 0x143cf880b0fbe 0x21bc491823513ce)))))))) (q (q (q (q (q (q (q (w 0x1d6c0e6858b1572 0x165c44187590ea2 0x28c095844704f2 0xd1425a88f50122) (w 0x14e403b82ab021e 0x1144f680c30ad2 0x236206cc0d90166 0x38e098812d159e)) (q (w 0xaac07180d9122d 0x36606180450166 0x112095c0a31889 0xdfc57a41318676) (w 0x114058813102bf 0x35d2058c0d90186 0x364058891713ba 0x2c606180b30556))) (q (q (w 0x114061833f16d5 0x27b2058c0b100a2 0xd2206cc3c7182e 0x15602a8345067e) (w 0x1545b582f701f1 0x15602280b30186 0x30c03b805103a1 0x2cc0188537008a)) (q (w 0x340c667405580aa 0x183430580b5094a 0x1cb439781cd0c92 0x111c36f88830e52) (w 0x5240488bed06ce 0x1fac46c8af504ee 0x1eac3c8812b0686 0x15408780311036)))) (q (q (q (w 0x27b42b48539107e 0x11405982ab01c6 0x30c06c80b10186 0x57a03bc055008a) (w 0x1dc02a80450676 0x2cc15580e3122e 0x30c06c80450186 0x2b3a022c055008a)) (q (w 0x2ac30288b1025a 0x11406185e70bc6 0x24f40c240558062 0x11405580c30bce) (w 0x90c5bc40778062 0x2ac6b1844d071e 0x1dc09680550062 0x30c02285e70bc6))) (q (q (w 0x30c09285e480ab 0x11401880ab0166 0x2c60858c9c80ef 0xc45c080b305f1) (w 0x2a7203bc077008a 0x30c01880ab122a 0x36da03bc04500ee 0x1f1c40e40d99af6)) (q (w 0x203c591896c81c7 0x22b43f440f9900a 0x1dac3958c7311e2 0x1a9411a80f91a46) (w 0x1c7c2c581f50d16 0xc8c1ad8367085e 0x138c6aa833d096a 0x1dc5c080ab0a72))))) (q (q (q (q (w 0xc402a83b90fae 0x282203bc0450186 0x218403b40f989ca 0xc402280ab0186) (w 0x200c02687f280ef 0x15d42834125903a 0x136c22381e301d2 0x15460684b309c6)) (q (w 0x2ac03b8a470aae 0x1145c080b30186 0x158c2ef40318062 0x15613b87ea808b) (w 0x1de01885eb1945 0x2114420886b141d 0xc403b80b39092 0x35fc3a740c388ce))) (q (q (w 0x7a461682b10602 0xc42208883005a 0xc42f5814b0c32 0x163c4718dac81d3) (w 0x52e421883f0263 0x18343058b530011 0x1d443ad875d10de 0x163c19381890ea6)) (q (w 0x1ebc3ec8cad1022 0x12ac0188467103e 0x2623381310a22 0xc9c1d2860d1401) (w 0x2f7411487710ef6 0x36b429e8bd5120a 0x206c4238461101a 0x144400487910fa2)))) (q (q (q (w 0xc4233814b0866 0xc405980c301d2 0xd0c10d400988ce 0x85441540c3890e) (w 0x20f440f87af1086 0x163c3a888e117ae 0xb5c5a98ce481d3 0xf3c55c860d066a)) (q (w 0x2f3c19387590eb6 0x32b42c78cd711be 0x207c3ca87d91086 0x181c2338031107a) (w 0x4c44358bd68263 0x119c01880e907fe 0x119c01880b300ee 0xaec44c40778012))) (q (q (w 0x1804015820101aa 0xe141b786cb0d02 0x1c9c55c88af0aee 0x60411483ad0d2e) (w 0x24145ee87750ef2 0x14445eb864d157a 0x211c23088390a76 0x1e443d587d1107e)) (q (w 0x119c018843300ee 0x44c13540098012 0xc40614077822a 0x30e29e86de8167) (w 0x3562eb85d9026d 0x201a074c3db18b1 0x2bfc51441138062 0x167c1fa413187fe)))))) (q (q (q (q (q (w 0x14d4108839d049e 0x111443381e90e9e 0x114465182a50b8a 0x241c1668b8101ca) (w 0xb646d58241152e 0xe7421483f481cb 0x2e0416684510b8a 0x2340f880388297)) (q (w 0x57e1208251189a 0x1ec35386490169 0x167c4008ba7197e 0x17140a5815f0516) (w 0xb345c084511946 0x620a5c7ef0292 0x340c65f8aab0c26 0x11d449186a70172))) (q (q (w 0x28d4348868d08e2 0x3940a5881113d6 0x25c1ff87d90f5e 0x3963f782770292) (w 0x8e420583510e75 0x20d20a5c5850476 0x300c067417b87ae 0x33e046828d085a)) (q (w 0x616423828311dd 0x6ae415881f1002 0x20f40558aff1975 0x1f643d784ab1982) (w 0x70e045882b103e 0x13045a98b7b0efd 0x1a6c447870117c6 0x1b5436d88e912ca)))) (q (q (q (w 0x12ac28883e90432 0x1ebc5c0883515fe 0x1ec40088430fb2 0x22c5b4882b103e) (w 0x207c03d8801030a 0x6aa0c2c82b0116 0x210c0c288110386 0x616045807b1002)) (q (w 0x20820d5ca711055 0x20fa0e1c3d707aa 0x117a0e4c83910f2 0xc424c41dd873e) (w 0x23744a341e3892a 0x162419141e78b1e 0x207c17e8df683eb 0x300419783fc8403))) (q (q (w 0x83e603808b0b7a 0x330a10ac4e50b49 0x6445f8402d805a 0x22942bc8a1503aa) (w 0x85e2908a3a8323 0x2bf210dc94b1011 0x22143f142219172 0x92e0e189ac848f)) (q (w 0xa963f78a351021 0x9ba154c7311041 0x36aa158cafd1aee 0x70c40942f985ce) (w 0x61c26f41c38496 0xab40968c5a8497 0xc40e142fd8566 0x23245d0430b96d2))))) (q (q (q (q (w 0x1f8a1a3c4731286 0x1c1c68043499982 0x2124419814908da 0x88c3fb43518fda) (w 0x11dc23c89a70f4a 0xc4c1c581d908da 0x16bc24f84a50aa6 0x1834305862f190e)) (q (w 0x1dec3be85ef1202 0x1eca0ecc7770eea 0x1ddc3468967152a 0xd7e239822392de) (w 0x34cc111436f900a 0x1d2448e42239092 0x212441587ef1022 0xf6c098437d85f2))) (q (q (w 0x4c641587ef106a 0x20d2111c2230fd9 0x2884401438b9702 0x212423688328733) (w 0x92615d82488773 0xdf21e3c03308c5 0x118a1bec811046e 0x1946078cdb0736)) (q (w 0x1f62067c42d019e 0x13ca1e5c7c50062 0x20aa201c36d0a9e 0xfcc22f4443854a) (w 0x113e1cd82551af6 0xacc0f7850115ad 0x162416584490aca 0x1e00385ca88c7)))) (q (q (q (w 0x105a243c08107d1 0x122664187bf0266 0x104620881330f7d 0x12366638237101d) (w 0xd8e1a783bd06c5 0x34ba111c2231051 0x119c3478bef112a 0x1ffc0bc8395054e)) (q (w 0x88c41d80cd0252 0xa9e2f48a4e819b 0x336111854d019a 0xd4405582a70445) (w 0x7045b940cd819a 0x28fc68042a78066 0x31845b6439587ae 0x11a4514448f812e))) (q (q (w 0x31fc23e8688892b 0x12c643385c48933 0x16044f785c904f9 0xb4c2e044df8b0a) (w 0xd3e57c834e89f3 0x107c1a184e3156e 0x14566598a968a03 0xe5c217801b09ad)) (q (w 0x71c36c80390736 0xacc0f789b903ca 0x21c127843b01a2 0x904166828d04a2) (w 0x208226bc7750d5e 0x135c28bc815140a 0x30ba26bcaff00f6 0x61443386171372))))))) (q (q (q (q (q (q (w 0x21c1d88b81049e 0x904166828d04a2 0x14520c2cded0bce 0x26e228ac241059a) (w 0x21c28a81850a16 0x93c1d88b8104a2 0x61612082cd051a 0x12dc05180eb1bc9)) (q (w 0x109c120858b15ee 0x94404383b11702 0x2432299c241051a 0x90407581ef0602) (w 0x14cc0e184d68a6f 0x145412781e50bce 0x94404383b11702 0x17bc12082cd051a))) (q (q (w 0x141429c85cb0eee 0x71c4338375096e 0x14cc57f8537009e 0x79401c85e7030a) (w 0xec45c080870a2a 0xb341468251049e 0xe7c2e141858482 0x79401c81850b82)) (q (w 0x9445c080870a2a 0xb3414683b1049e 0x2c401c41858482 0xe7c1208c2f03d2) (w 0x71e16685c10b86 0x2e02058c0330161 0x170c0e3837588a2 0x23c64e41c7859a)))) (q (q (q (w 0x2c606c81e50162 0x14406cc31f1935 0x113c2cf85370b16 0x11640f2801d049e) (w 0x2c43a2845b170e 0x9041668375185e 0x1460e385e7030a 0x266418080530489)) (q (w 0x742ce859f01ce 0x57c54b82b30a2a 0xdc01981e9170e 0x179c0c28241059a) (w 0x2c60288617038e 0x219a073c4291331 0xe741fa415f9956 0x185c0af8535038f))) (q (q (w 0x2c605880510852 0x162a0afc1f102d9 0x36dc01a803308c6 0x904166828b02be) (w 0xc7e05880510c2e 0x353c43688890565 0x2c418f8251011e 0x90416680510c2e)) (q (w 0xa040cb4051830a 0xf6c514408f8456 0x1fd2058c7e9105e 0x243c1f44185940e) (w 0xc7e2118414832f 0x25ea1bac32b07f1 0x143c66b821f1516 0x16741e685c1169e))))) (q (q (q (q (w 0xa2c649836114d6 0xe7619584c900a2 0x7b455c851116e9 0x87c4bd89370ef2) (w 0x29ac1e68a6519ae 0x1d141ce8951003a 0xce44cc83f515fe 0xdd40468c070656)) (q (w 0x171219cc0510992 0x71e3a28039038e 0xdd404686290739 0x743148a6a873b) (w 0x301c1e9839d12a2 0xdd404681c7006e 0xf242f141c78672 0x36419ccc170bc2))) (q (q (w 0x1d145f983f30b16 0x17042e1801d073e 0x1440e385e7199a 0x82c2e740d9980e) (w 0x15d428641c78b96 0xec65cd8776873b 0x31fa1fcc4531a6d 0x254a20acc7b1192)) (q (w 0xf5c652444f87ae 0x13740b789c688a7 0x90409744638a72 0xd0c0a782aa825f) (w 0x1f9a248c4910926 0xd9226bc80913d6 0x20ca26ec4eb12c6 0x624417447d88fa)))) (q (q (q (w 0x106e1a1841a8a67 0x12cc2ab839d193d 0x14de64187be873b 0x15363f7853d0fd1) (w 0x104620b84110825 0xd6e19e832b06b5 0x20422a7cbe10b5d 0x154641e88010e26)) (q (w 0x178c65a84930555 0x124e49f88d3127e 0x1b1a2b0c86d0b81 0x296c24e80e1074a) (w 0x15962a18ca8874b 0xacc156812d0601 0x6462918190825b 0x241445789911169))) (q (q (w 0x19ec36283710a22 0x2f3403a83ad0bee 0x1c9c55c8be30872 0x56c3ba87790d5e) (w 0x252c32d8a990b96 0x29041eb89450a86 0xc0625483270016 0x13a41b0801b1bd1)) (q (w 0x15a42178de88ad3 0x142c41584070662 0xa2c1eb832512ce 0x110a2b4c5e70602) (w 0x15d655f850b00a2 0x1c0c2f7856907cd 0x37b43f78149093e 0x15d4055883d106a)))))) (q (q (q (q (q (w 0x142c41583d507c6 0x2afc07245698516 0xf542b48aff031a 0xa2c285882b07c6) (w 0x634666881e831b 0x2bfc2548602831b 0x1fbc214830b0156 0x85453e85ab107a)) (q (w 0x142c408882b031a 0x636274828b00a2 0x39622180e515fd 0x7405f836309b1) (w 0x138c66084230686 0x392221c18d06c7 0x110c185882b00a2 0x11a439840e587c6))) (q (q (w 0x2422221c4070816 0x2ff457e45699a12 0x9041594575846e 0x151459e85768b57) (w 0x17262f485a48b7b 0x17661a18c8d1025 0x170222fc03108bd 0x20b22edc5bf166a)) (q (w 0x222c3fb45f98e26 0x1896669843a8c33 0x2e121a7c34f0825 0xc1c4ea4629810e) (w 0x9ec4eb8a1e860f 0xb542b0462b812e 0x170c0ee85c08ac3 0x27cc5998bb883bb)))) (q (q (q (w 0x3f428a464785c2 0x9041668c630566 0x21841e484108a2b 0x104621184e30686) (w 0x200c4098d410c05 0x1936680882e8c07 0x177a0bdc17b103d 0x20d232ac5e1026a)) (q (w 0x205a32bc82b07b6 0x15d2333c82d07ae 0xce40f1457585b6 0x19b660c86bb026a) (w 0xde2340c36d1961 0x295c3f743798aba 0x128c5488a1e8d13 0x24f4022813a8947))) (q (q (w 0xa3c10a40458bc6 0x1446e08b4a8277 0x12d41df40e781ce 0x257c1e1856b009e) (w 0x170c2ce8b90842b 0x85429a886d03e6 0x39c05580310726 0x8541b98d98842b)) (q (w 0x209424787e8842b 0x39c5c08db486e7 0x21b46cc4215842a 0x85610a8035806a) (w 0x6161b983470309 0x138c43080bf0165 0x2aa059c0e70156 0x85405fc0e71982))))) (q (q (q (q (w 0xef4029824a842b 0x6141988b7907a6 0x2fc17c820101ca 0x2cc564858b0636) (w 0x39c05580311702 0x2ac271821508aa 0x7ac12b40b381ce 0xb4c059816b0516)) (q (w 0x39c10a8883017e 0x2fe2f48a088167 0x104449d40e789ca 0x2cc01885c8830b) (w 0x29ea0f5c4e90516 0x22c60d42018852 0x11bc1ef8b94842b 0x17f443b802b116a))) (q (q (w 0xae35886b50cee 0x24ea125c1351865 0xb4e271834308c6 0x61627184b50309) (w 0x1d2a18dc5e70b45 0x116c5a742d585aa 0x1d142df43478b86 0xb3e1a382cf1102)) (q (w 0x4b21b9c42f14f5 0x10b42d4412d809e 0x12cc374839c877b 0x10940048412873b) (w 0x156428140098686 0x10462ad83bf8556 0x33da231c5e916b9 0x18ac3f6448f9b96)))) (q (q (q (w 0x212440788290ffe 0x1f9c11586468a07 0x14d6404882d0ff2 0x2074401822f0fc1) (w 0x204c4ce85ae8ab3 0x2cac402455b9052 0x8ba2b5c8291046 0x5243f6459d85b6)) (q (w 0x1fe460f88088b93 0x19de17388488c57 0x1a463fb8aaf1059 0x20a224ac3db0929) (w 0x37d2355c83308d2 0x14e469c46b788fe 0x109420c46bd8c36 0x379c0714419867e))) (q (q (w 0x2c72071c8171006 0x155c51b46c78062 0x100e25784028d93 0xe7236cc237172d) (w 0x12a4556439d8aae 0x18e23980628db7 0x6922dec4a90b79 0x70c2ad41a58952)) (q (w 0x64601481908ab7 0x18da0beca9902f9 0x179c2f04637801e 0x17f410b86088dbb) (w 0x8ac4db80f50236 0x19ae33581828dcb 0x29ba374c47918dd 0x20451e46ed8a96))))))))) (q (q (q (q (q (q (q (q (w 0x138c1a1834e8e3f 0xd3e2118913003a 0x1ca6304814314a9 0x1dac3b78ab90c16) (w 0x1e143cf87df12aa 0x303a396c2750456 0x151c39680cf06aa 0x147c2b486db02ce)) (q (w 0x371440885e7101e 0x244c3f8817904ea 0x33e21185a70b52 0x7fe1db81ff0bf9) (w 0x3652089c1131021 0x19405545a788da 0x91402981a880cb 0x6c21784e906c2))) (q (q (w 0x2514198816f051e 0x169c3bb8a410436 0x20244088065100e 0xc4c57d849e8353) (w 0x304210dc6a70e06 0x30a4047852302e6 0xf9c040807d0efe 0x17bc3388b0f07d2)) (q (w 0xa04115821b0e22 0x30243f887df0292 0x1e143dc879f0486 0x201c40483d70bce) (w 0x1fc2047c8030156 0x202c29d85110db6 0x86e3b4895482e7 0x108c3ef89351009)))) (q (q (q (w 0x230c4a34245885e 0x9d40bc89b71376 0x8ac0b185470a8a 0x91448987f10696) (w 0x2ae4306860b114a 0x1db43b787111482 0x147c4aa87690ed6 0x20243c287b90f3e)) (q (w 0x200c047880f07ae 0x2552047c0ab100e 0x916234806180c2 0x20444048ded11ad) (w 0x23846ca434b811e 0x11b40a4849f0dfe 0x23c408834b0fbe 0x2e92047c0ab100e))) (q (q (w 0x15e43f8852302ee 0xf3c3ef8b770352 0x12740a481470282 0x1e143dc879f093e) (w 0x2024408854316a2 0x1de455c877b0c1a 0x150c2e587771482 0x5de404881108da)) (q (w 0x194490836f0fbd 0x150c04788090eaa 0x20440bb88071012 0x52e0a5826c80cb) (w 0xb61a3802d0c45 0x1dac0b381270e59 0x255428f81778ad2 0x2b40bc802d101e))))) (q (q (q (q (w 0x20240b987f10502 0x5e40bb4173811e 0x179c40789550a3e 0x194056828102e6) (w 0x32a0b9c8090fe2 0x19c40678a2d002a 0x5e413a8769051a 0x23c2f3880f12aa)) (q (w 0x1f7c40487f100ca 0x5cc3ef897902e6 0x23a032c08f0852 0x27ba032c065199a) (w 0x1c5a047c88b0b06 0x125408940cb94ee 0xe243b340cf86be 0x2164161855510f6))) (q (q (w 0xc4c681831505ce 0x330403241138756 0x1f7c067880482e7 0xd3c03240cf82e6) (w 0x19b2032c173019e 0x120c56f40cf9922 0x28c25a853682e7 0x25fa051c4170826)) (q (w 0xa341de4177948a 0x133c10484ca8353 0x8561448214868f 0xf6c2a784ef12a5) (w 0xd865448ca88697 0x28d21b7cb11081d 0xf6c67343bd87b6 0x87610e8d828907)))) (q (q (q (w 0x2102277c97514a1 0x2e0403245a798ae 0x178417a8cf28cdb 0x2cb463c47178bbe) (w 0x290c4a2472d88d2 0x11fc55545658aca 0xadc463447b88f6 0x137223fc0310b1a)) (q (w 0x30405e898b0832 0x353c41587730512 0xacc4748a050882 0x4240f4875300f6) (w 0x13e42c78bf3168e 0x11fc44184550bd6 0x163415b88110482 0x2f601883e3064a))) (q (q (w 0x20f2084ca730e01 0x210220cccd709c6 0x3682220c83b0a76 0x26dc5d28147058a) (w 0x1e3413a822b0c12 0x1f9a23fc7f90f4e 0x59c23f44dd848a 0x1c4455c860b1456)) (q (w 0x25543b4876b0ede 0x13a429d85410ff2 0x11fe6aa84e30882 0x542f0859b06b9) (w 0x1b940cd83cd05b2 0xcc413a86090456 0x1e3c3d48179099e 0x181c2fa83250f9a)))))) (q (q (q (q (q (w 0x1dac55c8a410ce2 0x1c445c6876f0c16 0x13a43fd89550ed2 0x151c2a284e3106e) (w 0x14e423f8843106e 0x355427184411b16 0x11fe66b883c802b 0x13e60a486ad197d)) (q (w 0x18aa2cdc53b1b7d 0xadc2cd87e70152 0x2cec4c840a983ba 0x8dc3778299036e) (w 0x37404a862c8b37 0x1abc2cd824910b2 0x1a9435183d10d2e 0x5241158cbf0d42))) (q (q (w 0x20b43f387f90a7e 0x20dc3c687c90f4e 0x1fec27b87e88b37 0x330c287859b0a76) (w 0x2cc27485610152 0x1c5c03282d908ce 0x181467981f70bce 0x106400a85390dba)) (q (w 0x542f38a5909c6 0x14460b40a98832 0x181405481e30dba 0x14e400a85e70caa) (w 0x138c6c540158832 0x14f44174015802a 0x10660c28d8a8153 0x352404f8b030871)))) (q (q (q (w 0xe5420a86af0c1a 0x193417387750ef6 0x11b41eb87cd0f52 0x14f45a68419104a) (w 0x2cc05485490a96 0x6a600a81a90153 0x209465f89210ff5 0xb9c3be835f0c16)) (q (w 0x171c0d4854d0c9a 0x2a629e80b30152 0x17a41af8a4f1049 0x14f40548d8b0b8e) (w 0x10bc054c5c70a9a 0x6a400a8bd88353 0x183419040a98152 0x124455b41a985b2))) (q (q (w 0xe5629d84968643 0xc544db81431151 0x1dbc306860b1366 0x150423383950eda) (w 0x52429d87a70f1a 0xa04115859f19d6 0x14e438b853b0fce 0x292a1cac0a908fe)) (q (w 0x1340324419802a 0x1fe420c8513072a 0x33d400a89710a76 0x15c54f8808872b) (w 0x1fe44aa876f0c16 0xe561ca853b19ea 0x208a20cc01512c1 0x10643f38395092a))))) (q (q (q (q (w 0x11fc0188837105a 0x9dc18943958152 0x17943b782d90c16 0x15cc2b784670b5e) (w 0x52429c84a5093e 0x125e054847f0212 0x5424b89610fd1 0x78a1cac3950a76)) (q (w 0x195402883390846 0x179c2d185390c0a 0x11fc1ca80150882 0xa341a783958152) (w 0x181224bc0151496 0x2c4420343c5878a 0x1da411d823912ce 0x11a42d7834b0a9e))) (q (q (w 0x330424a87ec89ef 0x1b722a6c3951066 0xa92125c6050496 0xa9657f8cc100a2) (w 0x15be24b83950152 0x1b7409a874d03c5 0x15342b781358c0a 0x14e400a8395092e)) (q (w 0x10a418d88328a9b 0x153432b830b07b6 0x153624b80a9002a 0x153401880b31091) (w 0xe2c1be454d8152 0x168c185842f09ee 0x1e5457685e9164e 0x132405480151086)))) (q (q (q (w 0x15342d68497072a 0x13c0f18c8a86fb 0x13dc3f2438b80a6 0x2c451485130f02) (w 0x1db40d489be89ef 0x1254417899f0ed2 0x6a601880970292 0x8ec11c89b710b5)) (q (w 0x11a43b7834b0c16 0x150429f8513133e 0x1fa43c0879b0fca 0xc429c81a90f62) (w 0x8ac2a68395002a 0xd2e20c837d0e92 0xdf624a8cc10fb9 0x10660a48109093d))) (q (q (w 0x2004018837d0fed 0xd2e1ca80a90696 0x11a43f282770351 0x1bd41858ded09ee) (w 0x125c26480a90a72 0xe541a580310a9a 0x2fc1a5828b002a 0x542a685ad0696)) (q (w 0x15cc23781128353 0x182c04084a5048e 0x1dbc2ad87110c1a 0x204c2d787690eda) (w 0x1f8c0a48277199a 0x1e8c3c487c10992 0x208441285130b5a 0xe546f6882b0062))))))) (q (q (q (q (q (q (w 0x44e24b81a90152 0xe2c0c384b509b5 0x44c3fa804d00ca 0x144c1ca80150a72) (w 0x6a4054882b104a 0x4d4414404d892e 0x14e40d4882b009a 0x125c1ca80a9002a)) (q (w 0x1da40b08d5a802b 0x44e4cf8848809b 0x87a072ccc101c9 0x39409ac18d00a2) (w 0x20aa072c8430226 0x324c28041a9854a 0x6a60d4821f91fa 0x2cc0d4821f0cad))) (q (q (w 0x44c09a881f09c6 0x1fba072c0e51086 0x37b440f8849048a 0x20d44158ccd031a) (w 0x44e145850b03d6 0x540898bdf1001 0x3943b58ab91086 0x15e02b806481cb)) (q (w 0x52a089c3610af9 0x22ec43789650346 0x52e4268768826b 0x370a0d4c39706b9) (w 0x20f402880d9056e 0x151c39440d98852 0x1b6c39a86a302ce 0x8ac28f81350ad2)))) (q (q (q (w 0x212404b827502f2 0x1fbc09880ab01b2 0x20f43ec87950f5e 0x301206cc82b1002) (w 0x2ac1fc808b1282 0xa341b94135851a 0x9162ba8064843f 0x4d432b821f00a2)) (q (w 0x20f40bc84a901b2 0x91206cc80104ea 0x29ec107805102f6 0x108c1468a59026a) (w 0x83e09480e4826b 0x83c2a882f910e1 0x9d406c81350fde 0x20f4254880102f2))) (q (q (w 0x9d40d186e481b3 0x89c26789ef076a 0x2ae433988950d4e 0x5e413a868f0d1a) (w 0x364120855105f2 0x1e543d7883d0952 0x221a06cc8010fb2 0x36407284e31592)) (q (w 0x3960a5895481b3 0xc9424e8bad1741 0x7f441641359426 0x19b20a5c46d0772) (w 0x1264346883313d6 0x20a42e680970eee 0x1dd2107c7ed0cee 0x87e032897b1712))))) (q (q (q (q (w 0x91606c820f1702 0x293c12288870151 0x2ac2718cc11592 0x2552054c5e901b2) (w 0x33041a882459142 0xa960548aff01b2 0x259c306842f0269 0x1ddc3bd86890bde)) (q (w 0x2ecc0d5896b06be 0x2a457f80d9054a 0x138c1228dc6826b 0x2a457f80d9026a) (w 0xb9c0a481d8826b 0x52c344874912d6 0x293c52c80cd1766 0x17a405481350846))) (q (q (w 0xda442c40a981b2 0x4d606f8b2916de 0x170a0a5c7b70b7d 0xadc05e881f08a2) (w 0x182c5a040bd8526 0x353c3ae80bd0512 0x328c16c8591197a 0x145454b82b304e6)) (q (w 0x7c402081e9189a 0x17042e1839f0072 0x13b412082cd0ac2 0x3042020c5eb108e) (w 0x241c25682d913ea 0x58428781010982 0xb3463185c103ba 0x25f43ec87950f5e)))) (q (q (q (w 0x1d743058753124e 0x207c51e807b0b22 0x35a46f840bd82f6 0x75c0af82d90626) (w 0x13541208c63120e 0xa4c2d687d90f2a 0x17040ee8101056e 0x28f403d80bd056e)) (q (w 0x1d74474860b161e 0x207c0a585910ea6 0x2f636b82cf02f6 0x9443f7808703b9) (w 0x9cc1428241059a 0x3bc1668b4e8297 0x319461f855481df 0x944144846f08d6))) (q (q (w 0x10ec2548241059a 0x1ac5198c310fde 0x1ebc05e806d00fa 0x2ae435788350fb2) (w 0x52c3a8886f0eb2 0x23a41f480ef00f6 0x207c423858f0ea6 0x210c36b82cf02f6)) (q (w 0x8b2020c5eb0082 0x23a467440bd87ca 0x23fa077c58f0ea6 0x21643f7816905be) (w 0x13ec2a080090366 0x1ebc6f18deb15d6 0x144442384330fb2 0x512004c8430956)))))) (q (q (q (q (q (w 0x1b2c0044145879e 0x17cc5a480030cbe 0x261ec87950f5e 0x53c6ac80d30835) (w 0x20f429c83670686 0x21e445784fb1002 0x240a9815502c6 0x3bc653830b028a)) (q (w 0x1c9c44a8d65017a 0x27fc3a98759124e 0x207c28884ab0b1e 0x211c53c8ca31086) (w 0x10440885ad0bd6 0x12b411e8a328013 0x170427f84e081a7 0x9e41348c0102de))) (q (q (w 0x162c17c8b1303ea 0x2c6421c40ef8686 0x20ac57f8c8d016e 0x20f407788350f2a) (w 0x17ac36684a70952 0x1d444b2886f0d5e 0xfa405e8843064a 0x25f42c7875311d2)) (q (w 0x2044004883507ae 0x10e2077c8470082 0x52e19a83ad0766 0x20f20a7c46f1881) (w 0x52c42c8887068e 0x53c3ab846908d6 0xc2f986350d7e 0x8d42c1823f1a26)))) (q (q (q (w 0x2f442180d301de 0x1abc44a860d07d2 0x1d443ad897d11d2 0x163c1eb87530eb2) (w 0x20d43ec87950f5e 0x211c02088110012 0x2a1450a802a8083 0x2d4445782d70af2)) (q (w 0x11fc5758d43024e 0x1f643ca87af107a 0x2ae442184ab0a22 0x336455b40bd912a) (w 0x2cfc19440ef981e 0x35240a9c3370297 0x3bc4158aff191a 0x259430680bd0992))) (q (q (w 0x1d443ad86af0e4e 0x163c0a287530eb2 0x210c40f8847106a 0xb44c48d65064a) (w 0x17ac4238041103e 0x268c42440098012 0x15fa004c8470012 0x6a2020c58f11b6)) (q (w 0x1c2400e80390676 0x2f620e8c0f1756 0x3be1e7846b0939 0x57e21c8b191741) (w 0x216a0bdc0310f49 0x4c20d4c7ab0f22 0x10bc0c680e70156 0x39e21480d90846))))) (q (q (q (q (w 0x366073891301b1 0x39e4198ac31051 0x10602e805f0081 0x1ef402084bd07dd) (w 0x248c05d87b10116 0x16543a9875b11d2 0x2d9403d805900b6 0x164448c8d308083)) (q (w 0x327c3dd87d88263 0x12cc12087b9067a 0x95415b8130831b 0x2384437818d0263) (w 0x58402085950ea2 0x1640cd8b6502de 0x16443ac867300ba 0x10427187d08083))) (q (q (w 0xbc0cd404184ea 0x2ae4339802f979a 0x16414185910eb2 0x63602084b300ba) (w 0xb842508bb117a5 0x17042f380d908da 0x1443dc805b00be 0x182c16d831283af)) (q (w 0x75c287857f0e82 0x1ee402e805b00be 0x2ae401741d780a2 0x16435386a90ce2) (w 0xbe02084b300ba 0xb8415b81d70795 0x1ee401783131a62 0x1f4402e805b00a2)))) (q (q (q (w 0x2d92017c275031a 0x1ee2020c59111aa 0x1cdc4808903153e 0x17402f851f0afe) (w 0xbe01787d50966 0xf2a098c2830261 0x2f4c12f82e708a6 0x2ec3d8808b0f7a)) (q (w 0x19cc491860b0336 0x163c3ac875b0eba 0x17402c805b0956 0x7c01d802f0e32) (w 0x8401f8023007a 0x4c6141813100f6 0x6360988cc10fa1 0x17c0cdc5110af5))) (q (q (w 0x19244e741d780ba 0x1ec02c805b0e72 0x75a0c6c18d0f62 0x7c01d8719002a) (w 0x8401f8023007a 0x1f44017818d03af 0x2ae40eb418d8262 0x9cc15b8d310d52)) (q (w 0x1f440c6825304aa 0x1ec2098c02f0262 0x6361398abf0502 0x19c439c80150335) (w 0x1c6402e805f16ca 0x8c01e801f0076 0x5840c68021007e 0x266a0c6c02f0262)))))))) (q (q (q (q (q (w 0x1020cdc58f07ae 0x1f4409881610506 0xcac1fa4041831a 0xc4c48d86a68263) (w 0x9d402e805b05b6 0x63602082410f72 0xb6c5e68ac70625 0x1f4400a805d00b6)) (q (w 0xbc12087b9031a 0x15fa017c2750082 0x17402f851f040e 0x2f3468287388083) (w 0x8c01786e10a86 0xf4010803f003e 0x18342a9418d8076 0xb20ebcbcd0e7e))) (q (q (w 0x1f640eb80150bce 0x76602087d5031a 0xe44284829f0389 0x143c2e085db006e) (w 0x181423381d90d42 0x75c29c80150dba 0xc402e805b00be 0x1f540c687d90bce)) (q (w 0x1d6447640418082 0xa5402087d10ce6 0x1b8402e80590506 0xfc00f8023005e) (w 0x1f4401d803d0042 0x24bc2a9401f8082 0x8e49580b88043 0xbe23484730795)))) (q (q (q (w 0x1f4400f850b0f69 0x7c3da828b0042 0x1ed201dc0210fa2 0x843e8801f1bda) (w 0xbc251401f8f62 0x1f0402d805f07b6 0x1f02010c01f0076 0xf2c00f803b06be)) (q (w 0x1254414401f8042 0x92a010c8330fda 0x1b8a017c4d9078a 0xf6c198844314e6) (w 0xc43f187ed0fca 0x12cc26c8d11005e 0x19201dc4e50aae 0xb641df82f7045e))) (q (q (w 0x4241238467148e 0x12cc1188d11092a 0xf601d827709ca 0x177401fca9f00c9) (w 0x3444018803d1042 0xf601d84e50966 0x1aac1ed8a35007d 0xec01e88291066)) (q (w 0x155c0178d110062 0x2afa01dc4e50966 0x20a201dc03b051e 0x28945e5403d88fa) (w 0x12a4373403f8b2a 0xf6c008800f0026 0x4c20640418f4a 0xc43d78473001e))))) (q (q (q (q (w 0x16601887af18c2 0x1eac008801303cd 0x10602c804080b7 0x179c3d680c712a9) (w 0x1e7a02cc0110026 0x2254028877910c6 0x7f42a189450f5a 0x16c02c87af0022)) (q (w 0x3c0a4802280b3 0x9ec5164023801a 0x1e6c33a8011001a 0x1043d1805b14b2) (w 0x2a64391879d00b2 0x1e8c02d8059022e 0x1e9a020c4a90082 0x1e9c1a780411982))) (q (q (w 0x5ec3d740598082 0x34007893280b7 0x31e4239805a80bb 0x4e0078013081a) (w 0x1e9c02e8cc10f35 0x1e8a02dc6450082 0x16c4b280590026 0xd0c21280a28027)) (q (w 0x8c3cd405989ce 0x4c01f87aa8047 0x1d742cb403f87b6 0x3c1738bc50d26) (w 0x3e00987ab0022 0x1e9c01f80590f45 0x1ebc01887a50082 0x4c3d58279001e)))) (q (q (q (w 0x4c3d582790046 0x34516400f8f3a 0x4c3d582790022 0x9e42c888d5001e) (w 0xdd2006c0130f56 0x13c2007c42b0116 0x1b3444c829d03a6 0x11c039806f0cfe)) (q (w 0x30e417983b7162e 0x218c3b082ed165e 0x7c0068697046e 0x4e08080348023) (w 0x8e27384b30821 0x203201ac3d7194d 0x19f43fe403f846e 0x20e42548839101a))) (w 0x16e00f885c8083 0x176006801f1321 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1841990940500213764),(2,153941828894725),(3,8458710629299623767840657154113542),(4,17047683198),(6,7),(7,1745049),(8,8458710684609197477786517288271896),(9,139103925674139),(10,16712024175),(11,17716936713),(12,17717067785),(14,11275534473),(15,17),(16,1135026967227334780),(17,129208119795870),(21,31608596902251279906180149597785447089935535357956),(22,140754468823253),(23,77078356174461071590744290),(24,2089179),(26,544994384891519026),(28,13691617436),(29,1148554809949610153),(30,9298140915524648796255),(31,136351925076019),(32,9150620990740089471058),(34,1153061707843354811),(35,14942214005766452543494),(36,959364588507529369),(37,209465354182697),(38,209468039077995),(40,16980582587),(42,136349643374649),(43,1441288782439489577),(44,127008022798489),(45,3800380581397592686596),(46,856686849419555600068040286212),(48,563001636306984985),(49,572004986129989654),(50,16711630906),(51,229255422844996),(59,1396146674166145055),(60,127242468005662085500534803),(65,1243008891927830546),(66,1396185707433099302),(71,108210298332287599078998057),(80,10256777031044749778962),(84,1144052860529049768),(85,136904634491092),(88,8634058094784834945111),(89,139104932937947),(91,1540282755445858323),(94,968391031027761320),(95,1144052860529213609),(97,199020128329802),(98,255943100267607752214412298516214284786196516058480644),(101,13171227496598783426568),(102,9372081033454244003964),(103,1153061708111863994),(105,227054654545955),(106,77682892826165798889537686),(108,17047691390),(113,76170960747892609088028756),(114,8389451812),(115,103372455717966319086174278),(116,188022595969049),(119,23623065679),(122,1441185969377509405),(124,140754200354985),(125,153937466564628),(127,112162871017627),(130,101167016452254),(132,2891901),(134,138550948364351),(136,3568263526443546791099684667418792828747341842),(137,4685968440714855055408),(141,6490571638195315222828735581437956),(145,572011035054719035),(146,9298113878536473116756),(147,233653469503535),(148,1925307),(149,122060220391577),(150,9371792768990681841823),(151,990912328102207637),(152,14765719765),(154,1104010762571534303660703532665869193321693188),(157,1153058409308037273),(159,37782990633100968016298044),(161,11806479187917081387033),(162,8121049167),(165,179775788908613),(166,196819493969958),(167,23623065631),(168,10805805208),(169,3763514136291501989957),(175,57496047646922601267340164850163793924),(180,1315075283132653602),(185,210015244476447),(187,170982581657659),(190,487301465229098893246622316507732029603844),(193,10847144907794660253730),(194,16711999703),(196,8121049124),(197,104466155413652),(200,7464808180701046178133228709347332),(201,572015983461122086),(202,1715904446598553625),(203,194069507227668),(204,8053252101),(205,66526561083412),(206,441399498229973042),(207,68726724976666),(208,170428262187030),(209,24025817135),(210,9298212947829717827687),(211,188572821504050),(212,614054530138036315000466980880),(213,1144052859253997654),(214,128655343566911),(221,1342130966160039973),(222,15503802564),(225,119861130461267),(227,210015244501039),(228,13208985778141923311654),(229,8633923006042299793562),(232,14899929246),(238,9445872496306011209884),(240,1914088669464338473),(241,122609909481630),(245,136904902926505),(246,128653061865505),(247,846779546229661850),(250,111063963566259),(254,8523849831),(255,117572131562575955409108998),(256,1144052860529057976),(262,128452426897000134244384806),(263,5152356036370852551662057208905838),(264,128654538793125),(266,7969952799482358997128),(267,1747456580682645508),(268,58829577011277),(269,3440765),(270,131405465510039),(271,1121498570320486510),(272,1396255526421463078),(273,1144052858179747964),(274,58827831894057),(275,1333096279047479334),(281,8539483772414987551983237996150834),(289,17181909161),(290,8523849822),(291,1585384726779904086),(292,14499483149046451929092),(294,11438035294467839049787),(318,544992183921819689),(319,193521361756192),(323,12987949039699693600800),(333,7220847336251385780447459607183366),(337,534977051501762795910669878080344730681348),(339,9335124487216131694765),(340,981902376712224791),(341,13825851550),(343,20871897182),(344,93699647064350406463651878),(346,61151384097750824571548839980612943878),(352,309518259229370525263004221444),(356,170432422961190),(357,13691756731),(360,1062978719844016332),(361,616563963369098786794354704434),(362,9334881258197744853140),(363,202317522362413),(375,210015244214303),(380,17047175231),(381,17047216314),(382,9372022453122037596330),(383,93700237486280253547135032),(384,127244128451356887637205061),(385,486442641329258546),(386,14094897809208229158973),(387,572015982387306518),(396,1720444883825385559),(397,1148557009912398040),(399,136904097587350),(400,9408911461311208661161),(404,178126521466949),(406,1892530),(410,179226167328839),(411,179227241070663),(412,140754602811578),(420,1121523315170263064),(423,136904701567128),(425,572025879535648830),(428,68726389440559),(429,1044962121640222928),(431,8523538457),(433,136904701567144),(439,56826565858343750584852921065794584580),(442,14497259668),(443,127248593063336578107744306),(444,140203773485214),(451,1486240109874995269),(453,1148544912935313583),(454,15385070990219155161156),(455,1712331),(456,140754468577483),(460,1058472920252842042),(462,9408897950511454011578),(466,58488181982713309811303459990177800210),(472,210563389603890),(478,423388398590844953),(483,1135028616763637933),(489,14027440332),(494,127556973543560),(496,14499546213186808733714),(501,186922815889413),(513,13355929156956256428111),(522,572007186294095894),(524,8389378073),(525,127008492937366),(528,120960709206169),(536,959370086669648025),(543,1135035764394229884),(544,1135035764393869423),(545,12618554814704822927430),(548,112162736734356),(551,4612172461069321281586),(558,138553297944788),(559,1148539415243096220),(560,139654620708927),(561,1144052860529205401),(562,64079931385045329512218708),(573,119687161433097691044380678),(577,29622040279827086118895641),(579,1531270608053313561),(580,70126220951346671775310022),(582,11438116335068922708006),(583,8671010170415783395503),(584,9408911461311745548457),(585,1153061707843297467),(586,6107619353),(587,136904902893679),(600,1139539913106489500),(610,1603372184301748292),(616,24764194924),(617,68726859595856),(618,307032101584110996091390001156),(619,11438017255878999982167),(622,69518843001045619871244373),(623,108203546873496219498995753),(631,1053968765165740140),(636,51681207590937),(638,139102986395757),(641,5152356025791718414207540389462098),(645,136903627571369),(650,1139530565042913444),(651,12544767872503233855508),(653,195720251088973),(658,25502392397),(659,202318529019949),(660,1603350193397997645),(661,25502392365),(664,16913375466),(665,1053962167693033508),(666,69521278246019214779342950),(667,8560329705974935371934),(679,4612172458870298001482),(682,2555858464789129534723152861593606),(684,76170148892961990068650040),(690,572013783632502822),(691,563006584109310011),(693,9298194958724137025622),(694,76775497467204114939756746),(696,11806416166660296114208),(698,441397847418929190),(707,237501088940082),(715,3080313),(718,68723436617753),(720,75264229390606602075578504),(723,13356577745123197026346),(725,103366643761306),(730,218256480714756),(731,1720492717882990702),(732,15533946492997081284612),(734,1657521482702315599),(740,138548666662945),(744,1720444884026638395),(745,10256777045888559407122),(746,38387453497865138430500914),(748,103371680927685376767328326),(749,9445872506202018709708),(759,3449173),(760,11806344093673095364656),(761,1769933346462285828),(762,8389410884),(763,1787947744971767812),(764,11438017273467024924713),(765,1823976541990731780),(766,14351918195407746891782),(767,14794631044877875544068),(768,15089787958356128956422),(769,4746653364357915760721237469970457),(771,15705358435),(772,202317387923497),(773,3547457),(774,3514721),(777,3252489),(778,3318025),(779,139104060407995),(780,767588717012674696737691467826),(781,1144052852139614311),(782,14610163604140780027908),(783,14794640053176776130566),(784,14942204997467551956996),(785,140754468823260),(786,1724930340436983834),(787,33249408106538926386593830),(788,8154433759264740941960),(791,22817710085),(792,126034501461787381667807268),(793,15052948535398095282194),(795,427415756355313198589835009883729748426756),(796,3252501),(798,3350805),(799,3186967),(801,3252503),(803,4685882854727131406361),(805,14462675240287337824262),(807,14351972229807048187922),(808,3219739),(812,233103042428978),(813,231453774987314),(814,235302065684530),(816,1769938845497073698),(817,3252517),(819,1035947775290556499),(821,14905428604010761609250),(824,3449129),(825,3481897),(826,3547433),(827,139654889177151),(828,210564866211899),(832,17780270328602092265278209970992627716),(833,3514711),(834,3514715),(835,3547451),(838,3449143),(840,569518310727121939144888483890),(841,3547447),(842,3383611),(843,3416379),(845,3383643),(847,1058470172212977850),(855,3416411),(857,3318085),(859,1540281106178940959),(861,1153061708111864030),(862,9298276010319128944743),(864,3187019),(865,3219787),(867,140203772371034),(868,1148547663124029642),(870,229254751731762),(871,1603340847884378153),(872,6937317024745032777343609151553577),(873,463903750927810601),(876,11437553330685313744921),(877,60480388128809),(879,199018987479114),(882,500948814809634285429364027884461503856644),(884,210030344265759),(886,25636626479),(887,270248416456818729),(890,136904701550776),(893,101167016509588),(899,25703464992),(903,170428262187046),(904,3449189),(905,170431215001641),(906,108207494967681380520935510),(907,1153061708313059515),(910,1896075923175522342),(911,4464494916889773056025),(914,3383659),(915,3416427),(917,3481963),(918,12988048108997702787093),(921,255039223659079492821659549700),(925,2089303612203088261587729672962052),(926,1032550203062307902871061282857),(929,12617996332616565530703),(930,139103053717676),(932,11275534393),(933,846777896559509652),(934,140203303690447),(943,140754200207529),(944,210015244501051),(947,195720318378052),(959,22971103372340579086237702),(971,2150128559605563366727380833026052),(989,945879890288464348213743673400),(997,1153061708111732943),(999,140212620121136942168407401222328949981188),(1001,481941790480973874),(1005,13577938637723626487916),(1061,230905831211037),(1063,9482765994898857951380),(1064,4685959442312767201359),(1066,195720318345284),(1068,14462598659850004201478),(1073,210015244632123),(1075,139104127639708),(1076,3375225),(1077,3137657),(1078,15906717853),(1079,3383607),(1080,170978219204633),(1081,188180185409898270404082974724),(1083,1751918947952803844),(1084,196819762864166),(1085,14499483139698522718212),(1090,23623090201),(1091,15772475570),(1093,11437445230550160130089),(1095,3481957),(1096,1148548761293119647),(1097,186926976639058),(1098,3481959),(1099,2941239),(1103,3088741),(1106,195720318345252),(1111,199018987479082),(1114,1342104578082299938),(1115,1121514519010205719),(1117,3383655),(1118,118211795796118),(1119,186923084324869),(1122,1040455773166313638),(1126,130857454854370),(1127,27649843256),(1129,140201558532283),(1136,3383679),(1138,572023680042254392),(1139,136904768684201),(1140,3416405),(1141,2924885),(1142,25233924137),(1145,544969643530698774),(1147,125736255201705019729969202),(1148,210015244476478),(1149,196819762864169),(1152,3416445),(1153,25502392379),(1154,572016533485371440),(1156,195721459195940),(1157,47832715567129),(1158,104466222637210),(1160,210015244378174),(1161,16711876777),(1163,1148556460089393342),(1167,69827377741884),(1169,3514649),(1170,25502392380),(1171,3416421),(1172,572023680512278584),(1174,210030344265807),(1176,382849953355268116),(1180,8523817070),(1185,210015244443710),(1186,196821105041446),(1187,196819494158374),(1188,196819964190790),(1189,196821105041478),(1190,3137899),(1193,563009333626552370),(1194,3113085),(1195,1071985919501590726),(1196,195729781760005),(1198,190221619224602),(1200,16712007833),(1202,3383639),(1203,3449175),(1204,14094267337698205089876),(1205,25636626526),(1207,25636626519),(1208,136904768675993),(1211,563003834994483250),(1214,66526158405700),(1215,210015244443707),(1217,1121527164602957990),(1219,129207516233947),(1222,13577839558530884788326),(1231,25502392427),(1233,1024121),(1234,229256563884091),(1235,14315015698961427202052),(1236,1071983720075411625),(1237,1261038683667218452),(1239,101167016476733),(1242,977384485179130009),(1243,175925618933791),(1244,11476992165),(1248,1441185969377484837),(1249,25233924121),(1250,23891632196),(1251,4685968424769855832102),(1252,972886380290646085),(1253,12987949040799339446304),(1254,1396185707432951830),(1257,116558433779769),(1260,136903694557337),(1261,1441185969646010393),(1265,202317388046415),(1266,68727597391928),(1268,11806488197316097802265),(1269,170430141259801),(1271,1612349146651181097),(1272,1396185707231723542),(1273,210015244476475),(1275,195720318378020),(1276,14899937495),(1277,544994935116857380),(1278,1441220604396503085),(1279,66527702040612),(1281,140754602934383),(1282,186922815889428),(1283,69826169520169),(1284,140754200363177),(1285,1139532766214004938),(1286,1044949475913695303),(1287,210015244607582),(1288,193520154107984),(1289,186922815889476),(1290,195720317820963),(1291,202317522370601),(1292,69827109437531),(1293,1315107718994124837),(1294,1720444883825385566),(1296,15772475579),(1299,22884892697),(1300,51682885648409),(1301,195721459228708),(1302,1333096278779019272),(1303,1144052859253768250),(1304,8120942617),(1305,227055728476210),(1306,423386199232045081),(1308,196819964190755),(1310,544982289659396116),(1312,3449191),(1314,3137847),(1315,1148547113099706558),(1316,196819762864175),(1319,140754200355031),(1321,963886878691065879),(1324,140754200223897),(1326,9150544430646607282340),(1327,6789163015433339715732),(1328,2892073),(1329,210015244574767),(1330,1925298),(1332,196819762864198),(1334,1540292101295194191),(1338,3121505),(1342,140754199847065),(1344,563010433741979690),(1346,178126521458757),(1347,128657088421972),(1350,8389599288),(1351,27985420396),(1353,140754200363221),(1355,139100973129898),(1361,1396146674166276143),(1362,1071985919501590743),(1365,14610172612439680614406),(1369,1531327239747706931),(1371,127008492937429),(1372,3481969),(1375,136904701313177),(1376,13355938164705535516714),(1377,1540300897656692806),(1378,572013783833788466),(1381,1071985919434211494),(1382,1004406083547447455),(1384,25636626463),(1385,1396176911138701359),(1386,140754602672223),(1388,9335110951675620638893),(1389,9408839380075791401135),(1390,7969822195093433688212),(1392,13135396890949443747880),(1393,1053937981793312933),(1394,138554169589859),(1395,207264854679577),(1396,1630362445917511754),(1399,16711925975),(1400,1441185969646010397),(1401,896339319089528878440542552106),(1406,1396149973305196582),(1407,139652608213087),(1408,119861129764959),(1410,981902380738797652),(1411,126458199302230),(1413,126458065084500),(1414,495452589362921513),(1415,186922681647181),(1416,3763473600043745951748),(1418,210563054059570),(1419,3456766605433942619774236212266476973188055046),(1420,445897599560597508),(1421,4605253625684767295239665535438140985753780228),(1424,56628875845673),(1427,140754200355029),(1428,1845887458651552692312483112730628),(1431,1396185707433099286),(1435,4683302148164747874172463977097869418901323780),(1436,202317522141225),(1437,15121652085187000624538223610226065412),(1442,131407344877727),(1446,1053958869560975444),(1447,1153060608599883932),(1448,24696963149),(1449,23623090205),(1451,756688306120753175),(1452,1540282755446382614),(1453,1892539),(1456,10920972421984172711972),(1457,136355146301539),(1459,1117021358972141679),(1463,1769969080590188548),(1464,202317522370607),(1465,9335124487216131555484),(1467,193141617527008043445176549380),(1469,1540282755445907475),(1471,15384863813639971684378),(1472,136903896236219),(1473,1035944471051493460),(1477,4686036004053235204121),(1479,8191336271657602695258),(1481,120960977551519),(1482,12765570287405265018909),(1484,23623090253),(1485,231454110531634),(1486,2892123),(1487,215510051045447),(1488,1540282755446382662),(1490,24482445145825900224364548),(1492,10256777031044749778965),(1493,120960709206212),(1498,1153058408100077721),(1499,1441185969377509401),(1500,1441185968840581145),(1501,1135028614817333413),(1502,11584834534455803854867),(1507,1878059875398467634),(1508,210015244607550),(1512,4685968450061173481513),(1514,69826169782340),(1517,1441185969646010415),(1519,202317522362409),(1521,1558297154224300058),(1523,120960709206221),(1526,10403119255),(1527,1121518367436087494),(1531,1067481767165255834),(1532,544996035299770424),(1535,3615931166055868022806),(1536,16980213949),(1540,17181909145),(1543,118211795779737),(1544,1724175665335251888982071854546948),(1545,69826169618494),(1548,1153061708111863998),(1550,210015244476503),(1551,175925887459369),(1552,1333096278779019300),(1554,1751954682080706564),(1555,1747420847360221218),(1557,66524614721561),(1560,1878060973702135858),(1562,170432825466915),(1565,68727597793340),(1567,13578199813512101249071),(1569,25636626511),(1572,102770500975310554949681181),(1577,11437553313642279329817),(1585,139100771614868),(1587,1540282755446382617),(1588,229254751756307),(1590,4612172441276031369264),(1596,188022595969046),(1599,1540300897656692758),(1600,1044943978355556433),(1602,193520354959385),(1604,69827109281854),(1606,188022595969094),(1608,1153061708111864023),(1609,16711622793),(1610,267919925828286292564210859373809248666995222676291588),(1614,1121499673255051412),(1615,1148547113099509926),(1616,1724948480298278938),(1618,66527030820914),(1619,66527634800690),(1620,1720444884026613847),(1623,1441211808303480877),(1627,6288116494234483329109414275072041),(1628,193522570027085),(1631,175926021529625),(1632,16711999641),(1634,23891640325),(1638,16711852201),(1640,1121517267924459716),(1647,65289890294403826093072520),(1648,1044962122311188519),(1649,1071983720075550886),(1651,29621892683356498305630233),(1654,130857387614374),(1656,193521361985568),(1657,140202699579566),(1658,16711868585),(1660,8523595801),(1661,1148544913002635438),(1663,1071983720075550889),(1664,25636626523),(1665,175925618925600),(1667,12819169447),(1669,1441218405373280297),(1670,846777896626626708),(1671,1139528917520294041),(1672,1148547113166889175),(1675,12987768866575594233864),(1676,139650795888798),(1677,1558295504554115098),(1679,68726859554886),(1683,1135035757280305188),(1689,1144052858179518559),(1691,14765695129),(1698,1603420021513486404),(1700,193520355352645),(1703,116558635663509),(1705,1720501515855061054),(1706,16913350765),(1711,13356478654934936109130),(1716,846774597823176852),(1717,9150639005131887558712),(1719,1153061707239121071),(1720,1148548761763045562),(1721,1144052860462088312),(1724,124834799207891881519792151),(1725,121507981590685),(1726,1135024768069632083),(1731,51682885672985),(1733,128658296529007),(1735,1053944575909773375),(1736,1135009369202589759),(1739,1116990575398289556),(1741,767586904288320802571554373688),(1743,3615985224646304251963),(1745,103371791617131180762841170),(1746,103371644043178590817992786),(1747,1144050659156230239),(1751,1657393389731930160),(1752,1144052859253620860),(1753,210015244574779),(1756,94003280755515051796291625),(1767,209464347910182),(1769,11437945212578613067835),(1773,84632703417240687384920084),(1777,1486237360290619461),(1778,1053945679448473754),(1782,16711491737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475784 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x269a02fc01f0e65 0x7c43d40a3803e 0x31e00f861c8173 0x17fa080c01f0c41) (w 0x7c0234117803e 0x7c30f4047801a 0x7c300417b801a 0x342fe418d801a)) (q (w 0x7c55541c5803e 0x7c42c41d3801a 0x3443b41d7801a 0x79e00685f683b3) (w 0x7a6006801f1675 0x81e00f800d166d 0xa116c00d0be5 0x342fd4003801a))) (q (q (w 0x3400f8b16845f 0x8f60068ba48463 0x1cea125c00d16dd 0x34325427b803e) (w 0x7c0068c94851f 0x3400f877e852b 0x3400f8b1a853f 0xb3e00f84d4854b)) (q (w 0xb0600f800d0581 0xb7e00f800d0f9d 0x2ca2179c00d1849 0x2dda185c00d003e) (w 0x16e21a3c00d003e 0x7c0be434b801a 0xd4600f863682fb 0xa6e00f800d0535)))) (q (q (q (w 0x46a15ac00d0569 0x34151411b801a 0x3400f80c48547 0x3400f8c10818b) (w 0x7c006855486c3 0x3400f800686d3 0x85e00f8216800f 0x16d2124c01f0491)) (q (w 0x7c0c84373801a 0x7c00686e48323 0x7c00681fe86fb 0x7c006868083ff) (w 0x3400f802a872b 0x3400f847a8057 0x3400f81348767 0x7c0068872826b))) (q (q (w 0x7e00f81a8801b 0x6a63bb85830e39 0x23a1dac1c50145 0x1712047c8bb10de) (w 0x135c41143b78e8a 0xefe6bc840a8773 0x51c0a0864f0145 0x11a40188830878b)) (q (w 0x28ca1e5c8271b4e 0x151c5b843e5807e 0xfe600a8b6687eb 0x1c9c26583ad15d1) (w 0x172c3bb87751482 0x102e257854310a2 0xff2206ca97100d 0x26c0ec43fd8856))))) (q (q (q (q (w 0x29609980a48137 0x4ce3f384951059 0x20c2208c6c303ad 0x114e233846d1416) (w 0x178a23dc24903ad 0x11f60f182ab1ade 0xae429c811b0225 0x5d460f822b09b6)) (q (w 0x1e043f287dd02de 0x3432089c6d90562 0xdc1e3447f8512 0x12662088370878f) (w 0x12863b088b7165d 0x128e0da81b30729 0x132e5ca8b9d1909 0x161445d8965077d))) (q (q (w 0x56c0ae820c877f 0x14c02781e282bb 0x8dc176869080a7 0x32fc04786a283c7) (w 0x6a42e6408f84ee 0x1fdc17381790d22 0x1820d4c82d0a86 0x244c211882115fe)) (q (w 0x11c468181d280c3 0x28a41a5860b08ea 0x12ac3b4876f04ee 0x1e2c01d882f12aa) (w 0xf8c21181c31042 0x18648980610292 0x110c0b281a304f5 0x281403e808102fa)))) (q (q (q (w 0x259c52088a50a52 0x2b43c587110bde 0x11c423a84a90a3e 0x14ac162823c8103) (w 0x1da425283f5124a 0x11d404087030e72 0x361c28f81490f16 0x20840e18061105a)) (q (w 0x1861f189130846 0x2082040c96718cd 0xa2c04081658a16 0x179c3b080d88103) (w 0x19404087770486 0x206030883300a2 0xffc57f85e70485 0x59404080611066))) (q (q (w 0x37b43f240618516 0x333440a406180c2 0x184c0e9406180c2 0xd3c6d9882c8103) (w 0xb8465f86a311c2 0x5963f280610fee 0x5f61f180610151 0x28d208dc11b0c11)) (q (w 0xb4c3f2882115fe 0x1840f184b31982 0x14403282ed046e 0x1fdc13a80d902fa) (w 0x2c545e4420d80c2 0x8dc106882f0956 0x5f4028806505da 0x33040f1420d81b2)))))) (q (q (q (q (q (w 0x8340e1827502ca 0x1843fb805100ca 0x59606c817d07c6 0x10b4258808907ed) (w 0x32fc18687e5056e 0x20bc1158165102a 0x1843fb80d9140e 0x334418b8bee8113)) (q (w 0x25bc2e7882108ce 0x205404486a311c2 0x1fdc13a82e702ca 0x192044c06101b2) (w 0x208429c84a1054e 0x1a34470896f0b9a 0x1fdc13a86a70d46 0x1f920bec2e700c2))) (q (q (w 0x5f40f1ccbf1982 0x59440a80890e8a 0xb9c503882f0966 0x3643fb82750352) (w 0x17a4593408980c2 0x20cc0fe882d02fb 0x59440a80d90112 0x147c1158c6c8113)) (q (w 0x542688a1682cb 0x6a628f80610fee 0x16c2106c1c11939 0x29940d44195832a) (w 0x90459080648353 0x2afc41682b70352 0x6a603087f7051a 0x6a4127824100ad)))) (q (q (q (w 0x2afc416890902c2 0x1c4403087f7051a 0x16bc3b7860b0ed2 0x82c14740578a3e) (w 0x50c5dc82c30172 0x50e1408885032a 0xf440a180570fc9 0x18343058a170c12)) (q (w 0x1dac3b6876f1572 0x8ac28f878b0b5e 0x77202bc0610fee 0x1920a1c5c110da) (w 0x1b2441680510da6 0x20cc2f385db0722 0x1fdc115808900ae 0x30020cac2b700c2))) (q (q (w 0x15c41981950a5a 0x1a3464885f8832b 0x2ee448586a71042 0x19414682db0fca) (w 0x14bc08580510e96 0x6542e085c303ba 0x22402b88330bce 0xb403087f70456)) (q (w 0x22402b88330bce 0xb6c0f1882c832b 0x182c39c8a4111f6 0x144411585790e82) (w 0x1fdc00a805100ca 0x20cc0ca882f00c2 0xac542405780ae 0x2ba45608b510af2))))) (q (q (q (q (w 0xc35a40618a76 0x6a64aa8828832b 0x6c14486290429 0x164444f84c683bb) (w 0x13a436d87f483c7 0x11f42ae88250a26 0x178c2ef82f70a72 0x11a423380451046)) (q (w 0x15aa10ac03100ae 0x11a42d684e309d2 0x85610a803100ae 0x11cc2d684e30355) (w 0x15a0d5c21501b2 0x11cc23480d90062 0x204a140c825042b 0x1b6c16087f50ebe))) (q (q (w 0x85423788230f12 0x11f42ae828100ae 0x1142f185df05ee 0x1162338aff1406) (w 0x6ac0228a931701 0x28242b540458a3e 0x85402281ab0b5a 0x1f8c09d87f4858b)) (q (w 0x16941398b8b02ca 0xc406c82e1057a 0x114032851f0356 0x2bfa09dc2c5042a) (w 0xa04162813b0d76 0x10dc09f413b88ce 0x6ae15e84ab033e 0x6aa162c22f0cd5)))) (q (q (q (w 0x5402280650a3e 0xc402b813b09da 0x54022821e85a7 0x11606c813b09da) (w 0x208a09dc2150fe9 0xb4c022421f842a 0x16b401885e8808b 0x9044d74045808a)) (q (w 0x6ac2558065027e 0x5402b85ad1aaa 0x11457f803b0502 0xbdc07542d38516) (w 0x32740e582ad01fa 0xe2c12082b715c6 0x6ac2558065027e 0x16b4169816b1aaa))) (q (q (w 0xec140801500ae 0x267a07ec04515fe 0x2bfc01d8281009a 0x3334582404d808a) (w 0x90402682531126 0x6ac3b480650bde 0xa0400a8519133e 0x10d41458aff0076)) (q (w 0x136022805701fa 0x3f626685271435 0x413885d304d1 0x4fe0b48ae11436) (w 0x7542bf849b0621 0x179416c813f0586 0x63c23380fd0a72 0x1a3438880e50952))))))) (q (q (q (q (q (q (w 0x1dbc30587691482 0xfd40e986630c86 0x16b40d4876b1572 0x2bfc28f804d043e) (w 0x11402b846b08de 0x136022805708d2 0xb6424d82750625 0x285c30485390bca)) (q (w 0x1dac3b78ab90c16 0x8ac233851f0b5e 0x11457f804d0276 0x13602985e4808b) (w 0x5e40328db90919 0x20ec029c12904ea 0x3f627487ff09c6 0x182c36889b70101))) (q (q (w 0x1c8439186830cea 0x13a40d2408184ea 0x3f46aa84e31076 0xc424a805681fb) (w 0xd3c0188020827f 0x69610981868043 0x2582010ccc10041 0x8421f41ab81fa)) (q (w 0x16f416b80608397 0x1cac09386851472 0x1974181871b0e6e 0x84e25486cd0cb2) (w 0x28e42de822d173d 0x94e38d87371292 0x3f42d4828b0395 0x108c09f88288397)))) (q (q (q (w 0x6ac3f681cb027f 0x72c02987fe8397 0x3f447380211076 0x860d587ed027e) (w 0x2ed2029ccc11b62 0x14e02980210bd2 0x338207ec177165d 0x1a340f589cd0966)) (q (w 0x18c3bb88330662 0x1946c8897f082a 0x18e27280211092 0x4fe02980210445) (w 0x14c20f80210199 0x5d44e34053827e 0x71c0eb40cd8a96 0x96c186413f82e6))) (q (q (w 0xd1c091865b059e 0x19dc04e809f05e6 0x14c6be87930146 0x31fc3be860b007a) (w 0x224424877712ce 0x10ea0b9c8290042 0x1ddc2f783e901e2 0x284a0bbc7750d5e)) (q (w 0x6442b241ab864e 0x71e42487930c36 0x1c4435c8173066e 0x259c07387791572) (w 0x35f4424803d02ee 0x2243bb85ef0356 0x14c40e88290042 0x14e44ab801482e7))))) (q (q (q (q (w 0x17a453e85c88397 0x72c50b87ff093e 0x148c0e3883b09c6 0x1c443c981730172) (w 0x1dec30687791572 0x5dc4b380e70662 0x6ac6be8849007a 0x8404487770bde)) (q (w 0x226029881d1052 0x844248ded041d 0x2ce43ff417380a6 0x2242a483a702e6) (w 0x1de44b38ab901ce 0x22601088490eee 0x224010896b1091 0xf60108849007a))) (q (q (w 0x23a43bb800707d1 0x18a003c6e312ce 0x118c3f68503012e 0x844148d7d1a66) (w 0x14c01e8b810156 0x14c01080a919ea 0xdac0d9800c8043 0x14e0818150807b)) (q (w 0x18e23687070ec1 0x22627485ad017d 0x2242d683e30151 0x1ac07880e08113) (w 0x2d4c03580828153 0x18341f4843b110a 0x1d8c3b685ef0d36 0x136a05fc3d70ed2)))) (q (q (q (w 0x1242026c04d030e 0x108c1a184130bae 0x3860448363149e 0x22bc0ec81b1022d) (w 0x1ac05886350c76 0x91c5a98d49017e 0x18bc1f483e70876 0x17bc395869b0c1a)) (q (w 0x1da43b587630eda 0x15c1eb801512aa 0x330407080450062 0x136a073c0890076) (w 0x155c259804d1a0e 0x2c414d87dc809b 0x22145a9806b1a92 0xfa41f3843b048e))) (q (q (w 0x1c442f7869b0c1a 0x25543b487630eda 0xc402b83d7009a 0x330407080450112) (w 0x153a026c4e301ce 0x75c29d846f06e2 0x8b42de82530d96 0x49c11d83270006)) (q (w 0x17d40ab8a411572 0x1da43b5890112a6 0xf5c4aa851f01ca 0x3862ce87dc80d7) (w 0x1da424f899f03d9 0x11447485ef0e02 0x2d4c15a824681cf 0x2ae4306814f01de)))))) (q (q (q (q (q (w 0x255428f876b0eda 0x114044803100ae 0x28345d040e781ce 0x40e24e8247079a) (w 0x2aca073c53901cd 0xd541ab83a10596 0x153c66f85ef06ce 0x16a4082876912a6)) (q (w 0x14c44aa86070a3e 0x2d14073842f051a 0x15c1eb83e308ba 0x90402680450062) (w 0xe92073c5ad0112 0x10ec0d4852516f6 0x1c043b4884b0872 0x23a42f789650d36))) (q (q (w 0x15c1eb83e90daa 0x22414980450062 0x276437d807b0b5a 0x13b4120842f051a) (w 0x353c0538136820b 0x2dc1d2405380a6 0x10e421d824716a6 0x259c34d860d07d2)) (q (w 0x1da43b1876d0bde 0xadc16585b30706 0x83205bc29307ae 0x2dc56682ad00a6) (w 0x9040228057020a 0xbdc1f1803109da 0x39c2af855d0556 0x17bc10d40e78112)))) (q (q (q (w 0xc742d083dc822f 0x7040f88509071e 0x94464e82551926 0xfa41f3807b064a) (w 0x13b408280b7022e 0x114018805707ae 0x2de07380890482 0x18bc0a782c10161)) (q (w 0x18343b485ef048e 0x322058c9550eda 0x127c048807b0272 0x1c54073cc7907d2) (w 0x2c4217828d13b2 0x17bc4b38a410c1a 0xf5c4aa87690eda 0x114044803100ae))) (q (q (w 0x2c605b8015009a 0x39a05bc56709b9 0x1db42f789670c1a 0x27644aa856b0ed2) (w 0x2c41eb828d085e 0xc402b804d008a 0x192073c5ad0112 0x15c02680b1016e)) (q (w 0x2de07380890062 0x2dc1238a751205 0x114058806501ce 0x2de31e80be8163) (w 0x1b2c1b8805d1501 0x17bc31782bf016e 0x1d8c34d84390ed2 0xa941b840bf87ae))))) (q (q (q (q (w 0xd8405184ad0d82 0xf9c5ca862f017e 0x37c21c87690bde 0xf5c3b1869b0876) (w 0xdc405b86ca817f 0x147c05f849709da 0x25543b1869b0872 0x42424e80ef07a2)) (q (w 0x224018805707ae 0x1aa05bc0650162 0x4a424b406b8952 0x285c03587f8817f) (w 0x2ae44ac89d9017e 0x147c3b4876b0e22 0x15c213897112aa 0xffc02680890062))) (q (q (w 0x1aa05bc0b70162 0x15c05b87e70f02 0x2c41ff804d0062 0x2c2026c4190112) (w 0x136026846715de 0x22600a8dcf12a9 0x42058c06904d5 0x23843a9808502e2)) (q (w 0x1ba205bc75110de 0x1d6c306875111c2 0x39e2af8cf2817f 0x416141817911e5) (w 0x190c6bc84050141 0x137c0e985830476 0x2254531810504fa 0xb9c488896b0eb2)))) (q (q (q (w 0xc52082c75111c2 0xc3a084c30d022a 0x1d4443782e500ee 0x9a208ac75d0c16) (w 0x200208bc18105c6 0x2f1a09bc7f70062 0x209a0b9c81b07ae 0x297c212809118f2)) (q (w 0x2a20d4c28915ba 0x196c10341b18ca2 0xc5c24782aa838f 0x12cc4c383fb0d3e) (w 0x100c03041eb86fe 0x4be09781ea83db 0x155c25984e71199 0x278c3a18bf883d7))) (q (q (w 0x25943ac8ab914da 0xdcc51941f18ea2 0x9a2107c4bb041b 0x3062111ca150472) (w 0xb940eb425b8bda 0x10ac0ee8d3684e3 0x15c4d1883083bb 0x314c049805a84fb)) (q (w 0x25405a4093965e 0x2ae45ef413d827a 0xa0e1a08c9e8503 0x5ee242817b0df1) (w 0xa9c28382a1076d 0x20bc2598557110e 0x20b214dc50f0a22 0xf8425a81d70b7a)))))))) (q (q (q (q (q (q (q (w 0x3ec05a80730b16 0x22c3f28149027a 0xf8c1208c6300f6 0x248c3ac88951572) (w 0x15c41885910eb6 0x10046a48328827b 0x76400186b10c66 0xb6c0d0822300e6)) (q (w 0x12fc0b0813d100e 0xf8c3c58c3f13f6 0x21bc3ac8ab9124e 0x1b343ad860d0ea2) (w 0x15c41885910ea6 0xa740ac81d8827b 0x148c0a383c5042e 0x9fc18942a18a42))) (q (q (w 0x1c3c0d080730542 0x1d44437869705b6 0x1d74305875b0c1a 0x1ce2c887530d9a) (w 0x145416c816b0c31 0x20b43a281c115b2 0x201c120829b0c2e 0x143c288882f00e6)) (q (w 0x1d44437878b027a 0x15c41888350b22 0x1444532882e80e7 0x199430a8018827b) (w 0x1f940b481490176 0x297403d808b031e 0x27ec0b089c118c6 0x182c3ad8923027a)))) (q (q (q (w 0x15c41885910eba 0x26ac3f240bb859a 0x27ea0e0c07b0116 0x62c0b0874509fa) (w 0xb6413081c118c6 0x8e411b88070176 0x1d6c4918073046a 0x9e402b88310b22)) (q (w 0x1b22039c0571062 0xc7418b808b109e 0x5bc6718c9f0552 0xb6c4378afd04d6) (w 0x9e42cb88070ea2 0x20b4417802d1442 0x160c25484ab0d8e 0x20c441a8073094e))) (q (q (w 0x9f4419407380ae 0x35a2039c0730177 0x35a40b6418b8116 0x201c12081cd18c6) (w 0xfa42c089fa82db 0x76c0ef816d00f6 0x9f441982b70572 0x20c42c9875311d2)) (q (w 0x5b6039881500ae 0xcec20b80910341 0x20c42c9875110de 0x145c0e0c42500ae) (w 0x20c42c9875311d2 0x1a40d041db80ae 0x31c31c81db0106 0x2b43c5816d059e))))) (q (q (q (q (w 0x164c3a8886f04fa 0x5b603980571062 0x4ac209833f0555 0x119c1208adb084a) (w 0x3dc5a988070a2e 0x1d4c47482b70576 0x70a095c75b0c1a 0x18e434e82c70382)) (q (w 0xc9c1ec83ef0106 0x4ac0b68029161e 0x23a413e80ad106a 0x15c41885930ea6) (w 0x20c413c8073102a 0x9e4418402980ae 0xd844be412b80ae 0xc3c657814702db))) (q (q (w 0x1294116828e8383 0x148c0b6814716a6 0x31a411c81c105c6 0x1d4c014878b0d9a) (w 0x1d74305875b0c1a 0x15c41888150b1e 0xa1a0b6c12b00e6 0x1643fb41c1828e)) (q (w 0x9b40bf8171105a 0x31c32181e70142 0x2b43c581150a46 0xf642c2875110de) (w 0x5b40e181c107aa 0x18343ae860b0256 0x15c418858f0eb6 0x31e03988150052)))) (q (q (q (w 0x31c2c085831861 0x1cc40a858f0ea6 0x31e29080571062 0x73c088851b0789) (w 0xa5c111814700de 0x684187830d0532 0x1e2c13c823705b6 0x21bc3a98697124e)) (q (w 0x163c3ae860b0ea2 0x205402b8831018e 0xfa2088c02900e6 0x1ec0b089ff0b02) (w 0x1d4c4748251049e 0x15c41888150b1e 0x6bc0b38630822b 0xb640a3840d047a))) (q (q (w 0x342c18a81090416 0x1e2c1158a170c12 0xa243fb80571062 0x904166812b022a) (w 0x2ae43058111100e 0x1d4c3ac875d1066 0xa4063858f1876 0xa602b883100e6)) (q (w 0x14ca063c2db100d 0x42602b883114ca 0x20b437e83f50319 0x278c08f841b090a) (w 0x70c1ea8a3108ce 0x1ec05a8091147a 0xa14084816104aa 0x248c3ac8ab90292)))))) (q (q (q (q (q (w 0xa43f289c30eb6 0x1cc40a80571062 0x31c1874073827a 0xa1403982b7059a) (w 0x270c3ae860b0292 0x15c41880290fca 0x12941d4817a80e7 0xc4c0fd8095110a)) (q (w 0xb6c38781a113d6 0xa140398241100e 0x18343a8886f0292 0x270c3ae860b0eb6) (w 0x15c41880290fca 0xa14546883280e7 0x15c41880290fca 0x2b9c5c7402980e6))) (q (q (w 0xae415d81ff0146 0x1e2c0a489e90626 0x218c3ae860b05c2 0x23843b08aff08ce) (w 0x1fda039c5c70ea2 0x1cc3f28d0f016e 0x23843b0894315fe 0x171c2c98751017e)) (q (w 0x15c418802905c2 0x8c2039c27d1066 0x244411b80110002 0x21bc05f87530003) (w 0x2384170894310c6 0x15c41885930ea2 0x33c403340118052 0xaec0ff80a3064e)))) (q (q (q (w 0x5244f483130572 0x2054170878b0022 0x1d6c30680bf0ea6 0x1d84431875d0c16) (w 0x1cc2c9875111c2 0x9e402b88310052 0x8c2008c0571062 0x9ba039c58507b2)) (q (w 0x18fc0e28ba90412 0x1b603680b0812b 0x1b404180f715e1 0x1cc51e80950c6a) (w 0x2b444b785cd1222 0x1d74470886f0c16 0xa440a85970ea2 0x1ce02b883104f2))) (q (q (w 0x41457f8ced1059 0x34644708ad112d6 0x103417e812d0ea2 0x29744dc87f711da) (w 0x2ec16680730316 0x15c41880ad05ce 0x201c12080290b8e 0x182c4e540118022)) (q (w 0x164c3ad875d0c1a 0x52402b8831050a 0xa400887e50b9a 0x1cc173802880e7) (w 0x1f9414288cf11c2 0x4602b88310022 0x2dc2014cb6106d1 0x2edc05040578a82))))) (q (q (q (q (w 0x19a40c180431546 0x9a40d0822d0c82 0x21bc30583db07be 0x1d4c3a8875d0d9a) (w 0xdac0064073846e 0x25606c88468107 0xc3a050c0651019 0x82056c14105d6)) (q (w 0x2d602680b180a2 0x183450983250205 0x1ddc3bd85ef12ce 0xcc40e540b79952) (w 0x238456185cb0177 0x2fe38186ff12ce 0xbe2598557005d 0x102205bc0b7048d))) (q (q (w 0x368a063c3db034e 0x3de4b3865b0956 0x3a432d84ab0fd1 0x1fd2081c96707b6) (w 0x912082c7dd01d2 0x28e40f6410988da 0x1fcc54386da8223 0x33d45ad80b5102e)) (q (w 0x36208ac129002a 0x4a428f8b5b09de 0x33441e380bc823f 0x1da438884bf064a) (w 0x47c01885ad0b5e 0x181c08a8cf50a3e 0x2f6058812916b6 0x281c3f38ded0ff1)))) (q (q (q (w 0x20dc41182e706be 0x4565ad80bd0252 0x208c21489d90265 0x2540188b5b017a) (w 0x2c208ac58d022a 0x4544c68737151e 0x4a441b80150a22 0x149c03040b196b6)) (q (w 0x8e439581270d36 0x1d8c39b836d0bea 0x2a3c2a782130ed6 0x7f409b83db12aa) (w 0x1fec3c180510042 0x2f436d813b0fea 0xf8c0948b5b0c0e 0x2c609480150162))) (q (q (w 0x4a405880511aa9 0x27f403040b1999a 0x9640c0872b0d36 0x1cdc1b6823904be) (w 0x2243b587630d4a 0x2a3c2a782130bea 0x147c00a8b05133e 0x440e186070042)) (q (w 0x4a440c87871702 0x2f40588b5b102e 0xbfa028c0b500a2 0x8dc65b8b2f16ae) (w 0x25da030c05100ca 0x1d240d040898952 0x1bac349805100ca 0x2c6666801118f2))))))) (q (q (q (q (q (q (w 0x5450b81030e71 0x14403282370a22 0x25c3f48ccd0fba 0x2c666080b10022) (w 0x8410a824501b1 0x255402580e0816b 0x8405a803b0e92 0x2c402880651982)) (q (w 0x138c3a481128077 0x12cc66083ff199a 0x1df4305868d0162 0x144032897f0eee) (w 0xb42f380d905f2 0xee05880510076 0x5401086790b6d 0x14403280b31aaa))) (q (q (w 0x4ba025c03101b2 0x5f2058c37f1726 0x12cc2c580b108a2 0xc402883ff0096) (w 0xae4062403b8076 0x312465c8c35183e 0x183430583d50fba 0x27c2f7868d12ce)) (q (w 0x1df40cc8a53012e 0x8dc07e87770ef6 0xa2c14682f90ec2 0x144032858d04e6) (w 0x12e06c821507fe 0x2d4c091809d06a1 0xfac1ea8b591972 0x85402880651ba6)))) (q (q (q (w 0xec01880d90866 0x259c34685ef07fe 0x18343ba86970eee 0x14403287610ef6) (w 0x330401880d9042a 0x16a418d804a812f 0x2dc05d84068097 0x8541ff8007017e)) (q (w 0xb6c10340b189c6 0xef407b87810fd2 0xbc0a182b7046e 0x163405880950bce) (w 0x14403281c3042a 0x138c1ff803b1982 0x57a017c0970022 0x2743ba81230d5e))) (q (q (w 0x1c63f85cb0332 0x16940e585e701b2 0x16340178c93069a 0x25c00881c3042a) (w 0x12c1ff805100ca 0x1f82017c03b09c6 0x144032802f146a 0x330404b81c3042a)) (q (w 0x374a017c3ff0076 0x240c3b4868d1982 0xec0178021009a 0xbe028806507fe) (w 0x1f8c37a82730b39 0xbc02880651026 0xd3c6608021009a 0xb6c2ac403b9982))))) (q (q (q (q (w 0x84026805100ca 0x340c23d89e88097 0x1eea04bc2770292 0x1a8c34688e1067a) (w 0x36402880650d4e 0x1c4412584c48163 0x14c381807d04ae 0xc9c29084a51262)) (q (w 0x25c0eb82b707a2 0x8c0588d0313d2 0x11dc23c80b30966 0x9dc67c84671602) (w 0x33043f182fb0292 0x179c06c8ccd1026 0x1943c4828b01f2 0x14e017803b00a2))) (q (q (w 0x12cc0b785391305 0x2384059822110c6 0x1a9c35180110d1a 0x8ac2e38cbf0c8e) (w 0x144032827505c2 0xec02987f50692 0x128c2794097805e 0xa0435440b189ea)) (q (w 0x1f8c16d80b5997e 0x209402987f500ca 0x179c02880cf002a 0x25c04a802f0076) (w 0xbe0c28cc10b1a 0xb5201dc2f3042d 0x205a019c033010e 0xf244fc405388ca)))) (q (q (q (w 0xd9c253856d0a0a 0x14c1eb84390246 0x1dd4357803310ce 0x2ac008846d12d6) (w 0x296421385e9001e 0x19406c828d005e 0x10bc064403380a2 0x127c048807b0272)) (q (w 0x14c5838415140a 0x2bfc2f7860d0246 0x1ddc3bd80110386 0xa340078d530156) (w 0xbc019806501b2 0xce6f6805105f2 0x84026851f0249 0x1446f68c090bce))) (q (q (w 0xde2019c00f0066 0xabc030405381aa 0x1865228060810f 0x14417c8749010d) (w 0x29445e408781b2 0x10a404bc9f90676 0x11404340a58066 0xee43898104808b)) (q (w 0x144032868d12ce 0x11401880110436 0x1846a940458042 0xb42f380d905f2) (w 0x1d24052802f00a2 0x2940228033199a 0x1860178033199a 0x84025804d13a5)))))) (q (q (q (q (q (w 0x1c2548da48097 0x179c06c8aff0246 0x1d241eb850b0486 0x144032827313a6) (w 0x2ac019804b0022 0x1f9a003c02f00c2 0x3bc03680af00b6 0x22fc1108b2f00ee)) (q (w 0x17bc346860d07d2 0x18c2e787770ef6 0x179c06c82f908da 0xf5c0288065046e) (w 0x173c1d8853480c7 0x4406c82f908da 0x1b60288065046e 0x196444a81a30931))) (q (q (w 0x3bc1c280dd0952 0x1c0c21c843b093a 0x19411b8b9b0de2 0x13e203bc3d700a2) (w 0x1dc3fc87e705b6 0x87a03bc05100ca 0x11ea043c467063e 0x1e0c1878d0316a2)) (q (w 0x1f72047c08f0292 0x1a9c39c808f161a 0xb6410e80871736 0x11bc56a85df1406) (w 0xce403b846708d6 0x144032823700da 0x12c008806307ae 0x13b403182430156)))) (q (q (q (w 0x4400380330096 0x12e01780610156 0x244c3f988711b35 0x2c2c24188130846) (w 0x12c40b87e105b6 0x2ac0088237000e 0x144032803300c2 0x544f74007805e)) (q (w 0x1a3c44a80338c0e 0x8dc003802f1116 0xb6c3a4805100ca 0x1b7a025c05100ca) (w 0x249c39384bf150a 0xf7c00182530d6a 0x189c0bf84830426 0x1fec16d80150a22))) (q (q (w 0x1d2402587830fba 0x8dc01780070c0e 0x180a025c05100ca 0x142c3f081c3160a) (w 0x144025828b199a 0x12e2198007005e 0x11411b89a511ed 0x80428f827305f2)) (q (w 0x36466684290042 0x19401880ab0166 0x116003802f00a2 0x12fc19884231391) (w 0x1f4c08285110aee 0x5400e8033049a 0x28cc386865b0e72 0x19743418659112a))))) (q (q (q (q (w 0x19411b85870d26 0x1c017860700a2 0x114008804b07ae 0x179c43180d88067) (w 0x196c3bb80330486 0x181c0288065046e 0x8400a83d7005e 0x114008804b009a)) (q (w 0x339c4114033800e 0x333428580ab0cce 0x14403282370516 0x20dc00a80b4808b) (w 0xb6c13b80450ff2 0x19430380330fce 0xce003802f00a2 0x2c2018c0310021))) (q (q (w 0x11b45e84045890e 0x2a1c3f985e701b2 0x54028806501c6 0xcc6f68c09000e) (w 0x5601780ab0022 0x179c06c846d0245 0x5402683d70042 0x14403280ab0022)) (q (w 0xbc60480070c0e 0x1e019800f0066 0x4d200ac3db05fd 0x126421c4021895a) (w 0xc9c0d18879005f 0x27c12e871b0d0a 0x1b3432e82df033a 0x2ffa019c4a9018e)))) (q (q (q (w 0x1c004404b846e 0x343c1658bba8013 0x303c1cd818b0092 0x37c06d80828093) (w 0x1c3c8880d107e 0x146003825a809b 0x152030c0070bd9 0x31202ac00704f2)) (q (w 0x1242104063895a 0xf7c0ec8c268093 0x254a032c6cd1116 0x1c020406d87b6) (w 0x77424a87ea8083 0x10f203bc007104e 0x1c275408386e2 0x23e0038838810f))) (q (q (w 0x206a052c0070fd5 0x1c41340ab800e 0x2ce0038844815f 0x17aa05ac007107d) (w 0x1c3c840b7800e 0x2f600387fc8177 0x297205fc0070521 0x1c6b540c5800e)) (q (w 0x3560038d728193 0xdda06cc00708c1 0x1c48b40e1800e 0x3de00381c881c7) (w 0x2d8a07cc0070d79 0x1c00f40fd800e 0xfe003803e803f 0xf92081c0071b2d))))))))) (q (q (q (q (q (q (q (q (w 0x1c2294105800e 0x45600383ca8227 0x6a208fc00702e5 0x25344574007800e) (w 0x362c04780b5143a 0x496184849e8247 0x42095c44d0021 0x9e405a412d888a)) (q (w 0x4ce22c8be6825f 0x8b209ac00b06c1 0x349c059400b8016 0x4ee1eb8176826f) (w 0x33204bc00f012d 0x940c840cd85e2 0xae0e7802a804b 0x18a09ec27506f9))) (q (q (w 0xdfc00840638b06 0x57e24580108287 0x420b6c4550021 0x115c008417388a2) (w 0x5ee223801082ef 0xe02008c44b0021 0x10cc075417d8866 0x3b621980ec81d7)) (q (w 0xefa04bc41d012d 0x1546ed41818b06 0x8606e80208307 0xaa012c0270049) (w 0x1604031402783f2 0x9e413a80bc8057 0x5fc4e0806480c7 0x1484194406584d2)))) (q (q (q (w 0x1ac403288a50986 0x249c134817f03b2 0x1d74305875110de 0x1d4c36683df07ae) (w 0x61613280658b22 0xe240a0849b005d 0xecc04d8408805f 0xf6c32f8663038a)) (q (w 0x62e63c87e28137 0x2d20c8ca611459 0x3740eb41998a22 0x69e14b829d0492) (w 0x6a60a381410769 0x32842e741c1861e 0x5cc008811301a2 0x44e01f85d48023))) (q (q (w 0x70e2d581ef0421 0x161423686250b95 0x72e51383e68393 0x73e21c8b9d093d) (w 0xc8a0edcd4f1bc9 0xf4a0efc4b5068a 0x741ae83970776 0x2eac6078343156e)) (q (w 0x27400f401d883a 0x1b405741fb813e 0xce199803280db 0x104a0fec19b0165) (w 0x2ef400f41ff8912 0x2c41b6804d0576 0x13d40da84f30176 0x80605080b50332))))) (q (q (q (q (w 0x4b40bd839101fd 0x3fe2df85c303e6 0x282096c32b0379 0xf427a41138226) (w 0x13b40cc80bb09e6 0x33ec2b18490807b 0xb8c138417b956e 0x81e23781d683e7)) (q (w 0x18a104c46d1251 0x170a105c05503ba 0xcbc1fe4213816e 0x86e64487ee842b) (w 0x2840a380b10021 0xadc166830f015a 0xca2008c2e70176 0xc4c3b38223004e))) (q (q (w 0x9e1b6836b0292 0x9c052808b08fd 0x442e181730e8a 0x2ec10583e3016e) (w 0xd9c0cc85c701fa 0x1c4450380bd1826 0x182c35787770d1a 0x1dd439388af0efa)) (q (w 0xfe405a82e71792 0x9e20e81308023 0x29424a8097015d 0x4404a80ad8062) (w 0x2b405b4011801e 0x460078011005a 0x2f22045c08b0429 0x307441280ad85ce)))) (q (q (q (w 0x13c07581ee8263 0x3a4415404f8062 0x259417c88f90436 0x8562c9875111c2) (w 0x86e234846d1055 0x1124081c16b0205 0x40c12a416b8482 0x11640b587448207)) (q (w 0x6160c281a0843b 0x127210fc0b70059 0x4c4004421b8436 0x84c3a888e102e6) (w 0x7fa098c0110b2e 0xd0c00e84b509ce 0x362c10441ff883a 0x44105800903fe))) (q (q (w 0x4c4109817307e6 0x82c10e82148263 0x84c09881730022 0x7fc20e837483ff) (w 0x2bca098c00f0262 0x7fe34d872512ba 0x3ee3f480fb1049 0x24340d780d103fd)) (q (w 0x82628781ff952e 0x13ec27982050135 0x19943598a851abe 0x88c1d189c102d2) (w 0x1c9410482d911a6 0x259407d84bf10de 0x181c2878927198a 0x61204dc03100f6)))))) (q (q (q (q (q (w 0xee40c18879046e 0x33144ff80fb0136 0x1d7449389230c16 0x181c2cc87530eb6) (w 0x21bc45d850f0062 0x5f204dc07b10d2 0x139c096874d0726 0x82c1f1818f0136)) (q (w 0x26e09880110062 0x5f41e083c31ae1 0x904096839302fb 0x6160988031065a) (w 0x8d412080150d99 0x181c4ff8161049e 0x2fc2cc8753030a 0x82c434886f0136))) (q (q (w 0x4c428780310022 0x4b200ac0270b8a 0x12d42c5824102fa 0x2a1427d40278062) (w 0xacc33281af0d66 0xbdc11180eb02d2 0x27fc25f81ff05b2 0x1d4c493886f0e4a)) (q (w 0xf8c12080310b32 0x26e3a281cd011a 0xee41fa853b0221 0x26c0c780c481d7) (w 0x12fc07581610482 0x1407d851113fe 0x1d6c4938ab91246 0x181c2cc87530eb2)))) (q (q (q (w 0x1c94437869b004e 0x82c1f188691176 0x116403d80310022 0x4c400a8745039a) (w 0xcac1fd4015812e 0x32345348824804f 0x3160be80308137 0x21bc4b2809b0771)) (q (w 0x16643ac8751112a 0x7d40de8331012e 0x874081832b018a 0x82c013874508b2) (w 0x5409880310022 0x2340134015801e 0x52013c0150962 0x139c0d2408d843e))) (q (q (w 0xcf41ad8b7309c2 0x19204dc4b70aae 0x12a411b80c585b6 0x141dc818301d7) (w 0x1664437875b1246 0x26c094809710d2 0xfc425b808d05a2 0x5cc008820b00f6)) (q (w 0xb42dd845b08b2 0x312046c015004e 0x3a4402409b8952 0x1bc14e40c58fbe) (w 0x1c3c16d81a100b6 0xee400280ef018a 0x21bc4b289230c1a 0x1d4c3a8875b0d2e))))) (q (q (q (q (w 0x2fc08789a90b32 0xdec18e82570556 0x14140d781e5037e 0x87c053805316e6) (w 0x162411a809701da 0x82c046816b0206 0x11643a281730022 0xb42dd845b02a2)) (q (w 0x3e0078015004e 0x1f8a00acc2b0fdd 0x182c00a894313b6 0x164c3a8875d11c2) (w 0xadc008820b0266 0x3c16682f91802 0x9e16d80c4802b 0xac41ed82631949))) (q (q (w 0x51c3f1818b0056 0xc3c11481490282 0x248c3058005061a 0x1d6c3ae886f12ca) (w 0x9a002c5970ea2 0x142cb875112ca 0x82c00a80310266 0xe0c16682b70022)) (q (w 0x1164045800f1802 0x6a2002c00f1802 0x127c24e80ef07a2 0x68c44b8116801f) (w 0x2c1c680b88023 0xf411e853f03ae 0x66405a804d036a 0x37c06e87270176)))) (q (q (q (w 0x2c2005c0a101b6 0x2f6a00ac0430a82 0x353c5fb402785ba 0xb643589688057) (w 0x28f201ec3d7161d 0x924151830f01e6 0x182c3a988e9007a 0x10e1eb85910eba)) (q (w 0x1361a382170af1 0x318c12782890055 0x7ea029c2cd0482 0xfc32d89f1095a) (w 0xd0c565406f8d1a 0x12041d684388117 0xc2c1d98be2811b 0x2d3401640a783ce))) (q (q (w 0x3246f180c2805b 0x14f4507886308da 0x2b4437681d70d86 0x73412481c08163) (w 0xe7c0338039064e 0x10c2e7846701fe 0x2c43c78d8f1016 0x1bb40eb886d0a1e)) (q (w 0x1d4c3938c4315a2 0x4ba01cc75d0c16 0x2dc2c78039015a 0x145ad8009005a) (w 0x5b4600402d90d6 0x363c47c85c10b7e 0xb400480b7015a 0x24e2016c86b16b6))))))) (q (q (q (q (q (q (w 0xb6004802d1b16 0x241fc80d90b99 0x1c409a4039805a 0xf541838b530d9a) (w 0x19e05580af022a 0xb5c192815503be 0xd9c27a87670982 0x2ae4306872709e6)) (q (w 0x1dd43bc877b0e22 0x1407e80390eee 0xb405a83f90332 0x183403340718012) (w 0x1dd43bd81590452 0x64c091890517aa 0x66405781150632 0x19e05a808f095e))) (q (q (w 0x55419a86610d71 0x29a45608bdf05ae 0x29043938ab90982 0x1ddc3ba87790e22) (w 0x102c03383ff0072 0x241fc8199000a 0x2d4038808f095e 0x2e64051402d805a)) (q (w 0x1d841cc403996a6 0xe62033c81308e6 0x2400283430f76 0x1d44437802d0966) (w 0xb403382790b2e 0x2d3a033c0050012 0x188c0bb816d1802 0x2f8c0d8813e80e3)))) (q (q (q (w 0x2b444f9846d0336 0x163c3a986af00e2 0x2dc0048549015b 0x1c2033c067005a) (w 0xb405b80091432 0x2b2033c86b00ce 0x1d6c470860d125a 0x2862056c58f0ea2)) (q (w 0x1403880ad1706 0x19c01680b70012 0x2b6680807080cf 0x22c057806300dd) (w 0x1c4dc81a50892 0x219c296810b020e 0xd9c05285050a1a 0x1abc3068439110a))) (q (q (w 0x1ddc3ba877b12ce 0x1c41eb846d015a 0x1405580b70c46 0x12cc2a585490a72) (w 0x19c0048543011e 0x2884050406f805a 0xb4038846d0ba2 0x2b60338009016e)) (q (w 0x2c4432d82e902b9 0x2dec1a38b19005e 0x2b0c24f83e701de 0x4ec01e814f0436) (w 0x259c3bc80bb015e 0x1ddc2f7877b0c1a 0x1dd4357843917c6 0x2c605583d708da))))) (q (q (q (q (w 0x148c01080630199 0x2f45e8803f0226 0x2c451080590142 0x2f8c21c8885014a) (w 0x1dd43bd86af0c1a 0x1c41eb846d015a 0xb427680b70012 0x19c00280ab0176)) (q (w 0x1c2010c4c900de 0xb405b800908da 0xb405b8070815b 0x234078879680e3) (w 0x10e45a8802502b6 0x2ae44a2894b07da 0x17bc52083010d5e 0x1de40e480750e22))) (q (q (w 0x172c56287770eea 0x24056807107ae 0x2ac05d802d09da 0x84047806f000a) (w 0x2704260400980ce 0x59c26040218a3a 0xc3a016c4ab0a3a 0xb12033c1470576)) (q (w 0x9c60f829901be 0x17641ae4027846e 0x205c1e683d102a6 0x26d406088fb0c12) (w 0xc4029802b0fe6 0x1454388190012 0xb341278c63064a 0x1764043402b8482)))) (q (q (q (w 0x3041ae83650662 0xe5c0ed8289136a 0x185c6bd845f006e 0x904631824f0056) (w 0x140048031059a 0x4f4039402b864a 0x8dc03280210446 0x584015880305b6)) (q (w 0x27140a2805704f2 0x206454384ab0312 0x2ae43a989270f0e 0x25944378759112a) (w 0x163c3ae860b0ea2 0x8600280090062 0xae02b814f03a5 0x14444e28145041e))) (q (q (w 0x2ae449387510312 0xf5c3ad860d0eb2 0x1d4c4748021117e 0xde00480310b1e) (w 0x6341b98c31187d 0x10f41b886cb0d8a 0x3bc63181c301a2 0x53c166824100f6)) (q (w 0xdc097880b0336 0x21bc3ac8ab90d5e 0xf5c3ad860d0ea2 0x23a401088bf007a) (w 0x24018858f0ea6 0x8fc0f3802a806f 0xf5c0778511194e 0x14e61f81d68057)))))) (q (q (q (q (q (w 0x53c11b80431862 0x3bc015812f035a 0x22fc01b829301a6 0x1d4c474802107ae) (w 0x1d4443787591572 0xc42c7875b0c1a 0xae09480218012 0x13042c1824b00a5)) (q (w 0x327c19885d8806f 0x259440b82c902de 0x8dc3a8809b10de 0x1e1c401858f04f2) (w 0x83c0e940438062 0x1b14054808280a7 0x1b3411b83730ca6 0xfa445f803d0d5e))) (q (q (w 0x132032c3d711d2 0xdc0e2836900fe 0x160c25c84bb187e 0x171c26480ef00ca) (w 0x22fc01e892709da 0xf5c47483e907ce 0x9e40048031029e 0x1a415c8134806f)) (q (w 0xb6c03380d3004e 0xf5c40482c90342 0x192013c27910de 0xdc07780270952) (w 0x1d6455c869709da 0x1d74305875110de 0x18340a783e9117e 0x1d4c47483e70eb6)))) (q (q (q (w 0x2401883d70b1e 0x2401080050086 0x234c54b40218056 0xe2c12782110e9a) (w 0x9e14482cd0482 0x1c041928c811421 0x367c366819d0662 0x3f401380a1007e)) (q (w 0x28a4052801b09ce 0x1405583d7022a 0x8405780090062 0x229200dc00903d6) (w 0x1ec0b083e911d6 0xb341208d69049e 0xc400280ab07ae 0x8404782890012))) (q (q (w 0x1bfc09282de804f 0xfc08282db038e 0x66405a80270142 0xf5c51480a50176) (w 0x2401880050156 0x9e010808f0952 0xfc16d80331b3d 0x12a401381290142)) (q (w 0x45405d801b011e 0xc400280ab07ae 0x6e01080af0012 0x65a013c0cb0981) (w 0x59c631803900f6 0x184400b802702c2 0x8ec11c822d03b2 0xe5421c40278456))))) (q (q (q (q (w 0x27c5a98057005a 0x1c0439b870d0d0a 0x1b34519865d018e 0x45451480bb004e) (w 0x2bc00280ab07ae 0x66400d80bd00c6 0xc401080b501fa 0xc9c053402b8012)) (q (w 0x5d404e868503c2 0x197432c819d02e2 0x28401f85750096 0x2ec05a80fd0056) (w 0x1405580af07ae 0x2f403180090062 0x15d2015c0210036 0xe14051817505e6))) (q (q (w 0x284415c823d01be 0x19c4db895d0872 0x1a9c3788703183e 0x28401f82db0466) (w 0xf5c05d85571442 0x1405580af022a 0xac11580630062 0x8400d80bd0012)) (q (w 0xe400b81908057 0x9c0ec85230c1e 0xa5200bc23b0472 0x1c3404e832716a6) (w 0x67438182e50cde 0xb7c3668a33018e 0x12a41eb80bb01c2 0x151404080af011e)))) (q (q (q (w 0x2bc11583d70db6 0x3082013c08f0022 0x17bc33883e7097a 0x9c291800f0e06) (w 0x5e41eb80bb0022 0x5c01f4011811e 0x23c25481790022 0x6c03180bd0056)) (q (w 0xf5c08a8a290176 0x2401880050156 0x112008c021015e 0x99c34588e90e4e) (w 0x26a4462853902de 0x11bc20d8091096a 0xd0c01883d708ce 0x69a00bc05900aa))) (q (q (w 0x1abc393805d002a 0xc9c380836d0d2e 0x72c2658885039e 0x1640528149002e) (w 0xfc01883d70176 0x2dfa00ac0a105b6 0x1a940db81b30016 0xb6c05a8c1f0dde)) (q (w 0x81a005c22b0142 0x14fc09e401788d6 0x1c2c55c82a50c16 0x5c00787050dfe) (w 0x86400582b90492 0xb6c00a80bd044a 0x2ec5ad80a1007e 0x14055801107ae)))))))) (q (q (q (q (q (w 0x2d40cc80090062 0x33fa005c02101fa 0x46a007c4b30aae 0x19c455c860b044e) (w 0x7dc37886f30dee 0x291c2338cf30872 0xd9c283850f1a0e 0x22c1ce816f034a)) (q (w 0x18c05e822b0686 0x12cc05082db001e 0x2ec0058a210aae 0x14055801107ae) (w 0x2e01080090062 0x13a007cb451121 0x74467981ef0026 0x4412082cd001e))) (q (q (w 0x802007c0090016 0x3dc29d817f004a 0xb6c05a808f0952 0x16c2ba40138142) (w 0x2ec052805500fa 0x1a1c0a78012802b 0x1bfc39a871b0e56 0x47c32c85870e1a)) (q (w 0x2d4007803f020a 0xc400280ab07ae 0x2c04784a90012 0x4e094800f8042) (w 0x4e44a485711149 0x92400383350376 0x1ec00a86bf0cfe 0x63402381d7034e)))) (q (q (q (w 0x68c0a780ef07d2 0x1a9c38186e30daa 0x223c44a83270d32 0x196c3668a330082) (w 0xfc16d8659033a 0x3c27680130142 0x2ec005808f0952 0x2ac00883ff07ae)) (q (w 0x2401880050042 0x1e5698368800b 0x4aa004c4e71549 0x2e20d8bed0286) (w 0x139c1a1815f0a6d 0x15e2005c4b30016 0x1d6455c81f1000e 0x247a003c75110de))) (q (q (w 0x1404a80b3022a 0xe1c0908410801f 0x283c5e48203075e 0x21046a285a70186) (w 0xbdc0284011800a 0x203a009c0050046 0x143ff4015800a 0x6e0028828802f)) (q (w 0x20ea010c0051091 0x1440e4023800a 0x9e00287ec804b 0x2ca015c00500c1) (w 0x14420402d800a 0xde00287928067 0x355201cc0051b21 0x146a24041800a))))) (q (q (q (q (w 0x11600280d48087 0x1f6a025c0051a65 0x1409b404d800a 0x15600280e2809f) (w 0x19da02dc00515c9 0x142e4405d800a 0x19600280f880c3 0x142033c0050881)) (q (w 0x140864051800a 0x1be0028a2e80d3 0x152002c00503f9 0x1f2c38b88d301ce) (w 0x1c608e843880ab 0x6e202ac02b00a9 0x144c5608a491472 0x279403740738a76))) (q (q (w 0x214049800080df 0x21bc2e6891105de 0x16443a9875111c2 0x540108039046e) (w 0xffc03780370046 0x238402587608003 0x5401085910ea2 0xc2000c00100de)) (q (w 0x54011803701d6 0x532000ca8d0002 0x2a01cc27b00be 0xac648400b80b2) (w 0x17e1ef829e80b3 0x5bc045897f0035 0x4443180850a72 0x249c01080150002)))) (w 0x21bc47087530e4e 0x1be54685910ea2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,126456320434232),(1,224852409729028),(2,68175828525076),(3,4203861992342714814123234540275815952092102686),(4,1071985919434350761),(5,1058472920454864986),(6,2804103276281033015300),(7,139652339007548),(8,115465772819316570627997786),(9,1148547113099419817),(10,12483264570),(11,11275305000),(12,17717067785),(13,14362312790),(14,1040449725718364328),(15,4427569883752276672530),(16,17046683772),(17,15436054630),(18,14228095060),(19,10201563160),(20,49183991702506676426975589881530843166),(21,257),(22,1015928),(23,7017976193657894494399385051709473),(24,2089050),(25,15704490090),(26,544994384891519026),(27,1015813),(28,59485042114989304943260010360971870212),(29,490946787088154628),(30,186923084324941),(31,12483231795),(32,1917037),(33,195728774234180),(34,17047535736),(35,222656339492894),(36,968391029819777177),(37,139652339040351),(38,1657417030171476076),(39,15704490020),(40,140203505017022),(41,1022563258307029056128987414532),(42,140203504885947),(43,202317388144687),(44,140203505017047),(45,15704490083),(46,17046667327),(47,3357681261968403767324),(48,10201563169),(49,1376313),(50,104461927047271),(51,128658296504431),(52,12483264575),(53,4612149939222558187524),(54,64682143575892423724458034),(55,1144016568054399032),(56,12765556771658043482139),(57,896376798298293305053200990252),(59,963887429588025435),(60,127242468005662085500534803),(68,563006583773552690),(71,15436021862),(74,17046683768),(75,1761493),(80,12483231802),(85,14228062292),(87,14362280022),(90,15704457322),(93,983045),(94,11275272232),(103,1153061708111863994),(108,17046634559),(114,8389451812),(116,188022595969049),(122,1441185969377509405),(126,15704457315),(128,1823999633479925764),(132,8523849819),(138,14362280031),(147,233653469503535),(148,1925307),(165,179775788908613),(169,3763514136291501989957),(178,562984042308763689),(180,1315075283132653602),(189,1148544913002635433),(192,1860043276791889971),(202,178672921362436),(207,68726724976666),(208,170428262187030),(209,24025817135),(213,186922815889485),(226,213860246470686),(233,217708537167902),(236,213857293451268),(238,14295572633),(241,544994933103591460),(244,225330175238654026754770034692),(245,140203505017001),(246,33618574564460443728468169660059800596248065753092),(248,113945723097181231442944056),(249,26307313727),(253,4427610433741914390551),(262,1860204905739468804),(263,15238798579020763275268),(278,216056316706820),(279,222653386473476),(317,255041944849009797557095907332),(321,1148547113099583654),(335,342296114151784466),(338,68623626614880074489707731238575890436),(352,4612181473215975243780),(359,37479504587904174327562244),(363,202317522362413),(386,14094897809208229158973),(400,9408911461311208661161),(410,179226167328839),(425,572025879535648830),(428,68726389440559),(436,38085258972482823352860702),(439,56826565858343750584852921065794584580),(441,26642636804),(473,1783477685348655150),(508,128651384258671),(536,959370086669648025),(551,4612172461069321281586),(585,1153061707843297467),(617,68726859595856),(679,4612172458870298001482),(734,1657521482702315599),(760,11806344093673095364656),(762,8389410884),(772,202317387923497),(773,3547457),(774,3514721),(825,3481897),(842,3383611),(845,3383643),(855,3416411),(859,1540281106178940959),(870,229254751731762),(871,1603340847884378153),(877,60480388128809),(879,199018987479114),(904,3449189),(907,1153061708313059515),(911,4464494916889773056025),(915,3416427),(917,3481963),(918,12988048108997702787093),(926,1032550203062307902871061282857),(1066,195720318345284),(1079,3383607),(1084,196819762864166),(1098,3481959),(1106,195720318345252),(1111,199018987479082),(1114,1342104578082299938),(1129,140201558532283),(1136,3383679),(1138,572023680042254392),(1140,3416405),(1148,210015244476478),(1153,25502392379),(1169,3514649),(1171,3416421),(1187,196819494158374),(1194,3113085),(1198,190221619224602),(1202,3383639),(1203,3449175),(1205,25636626526),(1207,25636626519),(1211,563003834994483250),(1231,25502392427),(1233,1024121),(1248,1441185969377484837),(1249,25233924121),(1253,12987949040799339446304),(1271,1612349146651181097),(1273,210015244476475),(1275,195720318378020),(1290,195720317820963),(1296,15772475579),(1301,195721459228708),(1305,227055728476210),(1312,3449191),(1346,178126521458757),(1350,8389599288),(1351,27985420396),(1372,3481969),(1456,10920972421984172711972),(1508,210015244607550),(1550,210015244476503),(1588,229254751756307),(1619,66527634800690),(1669,1441218405373280297),(1672,1148547113166889175),(1675,12987768866575594233864),(1677,1558295504554115098),(1679,68726859554886),(1751,1657393389731930160)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475784 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x238401089f30029 0x1bc54685910ea2 0x9401a803280df 0xc4273817b1a22) (w 0x329c1c4805e806b 0x13c02182bb0afe 0x342c11580330082 0xd400b805900d2)) (q (w 0x403782370062 0x2ae43a98927002a 0x16443ae860b0eb2 0xec0034035951a) (w 0x8ac04f809d0576 0x5c03481a11a16 0x1b3402d84ab03d6 0x132401a801b07b6))) (q (q (w 0x8dc01885c7006e 0x1d4c00a800100de 0x1d74305875110de 0x613c8a8d0b22) (w 0x1e010805d11f1 0x562c8875111c2 0x8c2e685390011 0x84008805d11ca)) (q (w 0x1d4447089270062 0x9e42c887530e4e 0x844b5804b1346 0x16443a888e10062) (w 0x602004c9a304f2 0x77401286b704f6 0x68c51982390476 0x1d6444a80370952)))) (q (q (q (w 0x9e42c8875112ca 0x244d1801b07b6 0x409480408023 0x268c13c8014806b) (w 0x27040b440158012 0x8bc116866503e6 0x22945198c690472 0xee49384a90b7a)) (q (w 0x8c025c02b0925 0x941eb80150076 0xdc00082410092 0x225455c87510ea6) (w 0x16443ae860b0eb2 0x240c789a304f2 0x15c0294015806a 0xdc019804f0086))) (q (q (w 0x1adc0f880130077 0x8c01081dd004a 0x6c00883db183a 0x40048035002a) (w 0x1d6455c8753124e 0x16443a8896511c2 0xb3a004c9a304f2 0x41498d0b01ea)) (q (w 0x464d1822b006e 0x8c254806513dd 0x4416c805d00a2 0x225402085210a46) (w 0x16443ae860b0eb2 0x268c004801704f2 0x1742f8896a8027 0x4200ac0310042))))) (q (q (q (q (w 0xd636788550712 0x54003802b0e2d 0x268c11582790002 0x564b78020800f) (w 0x58c172823b0071 0x229401a873d128e 0x21bc44a803702f2 0x14e41d580070036)) (q (w 0x1d6455c8609009a 0x182c00480170026 0x249c3a888e10eba 0x268c13c85910ea6) (w 0x74c255820c806b 0x171c17182e506d2 0x27dc5b0802e8073 0x904218816103c6))) (q (q (w 0x342c15b83130ce6 0xc41ed80350072 0x1c00d80150002 0x238411589270a72) (w 0x4c02686090756 0x1d4c35787591572 0x1d7430580370ea2 0x2400b82790b22)) (q (w 0x59c014402f9346 0x1adc01d801109da 0xe401780250356 0x171c01883db006a) (w 0xeac003801b002a 0x4c02686090a72 0x25943058009002e 0x23a455c867311c2)))) (q (q (q (w 0x1d643a8875d124e 0x9e401b85910ea6 0x288400040079346 0x8402e88e48013) (w 0x8c0038027050a 0x154074801a8023 0xc400380270002 0x15c50a81ec8027)) (q (w 0x19c02182d710f2 0xf8c01b80330082 0x1d4c39386af124e 0x16443ac88951572) (w 0x8c0038027050a 0x4c4d180110062 0xa142c8875112ca 0x268c0088007004e))) (q (q (w 0x2f22004c0090023 0x84004803300ba 0xa142c8875111c2 0x264d18007004e) (w 0xac07484930035 0x259400880090062 0x414285910ea2 0x264d18007004e)) (q (w 0x18402e89cb0b99 0x182c3ad860d050a 0x270c3a888e10eba 0x268c0108007004e) (w 0x14396801a8023 0x44018800100aa 0x1d6c306875112ca 0x9c00480250b1e)))))) (q (q (q (q (q (w 0x1c7a000c0071346 0x345c0e9400587ae 0x642bc853f0a82 0x76414f81d50c1e) (w 0x55c107823b001a 0x1040278043194e 0xdc00280010066 0x2ae4493875107ae)) (q (w 0x1d6c30689230eb2 0x163c3a988e9007a 0x240128007004e 0xa1400880311346) (w 0x600389a3004e 0x405d4005805a 0x454182800e800f 0x260008095015e))) (q (q (w 0x3f4050803f12ed 0xcd2006c001000a 0x17d41e783d10296 0x1403584d31a3e) (w 0x5540f4400f800e 0x1a5445285bd052e 0xd643888a411572 0x2243b4876b0ec6)) (q (w 0x240c15e82db033e 0x147c04780a1007e 0x1400380450062 0x11402a80118002) (w 0x1dc01840138002 0x4c00ac001008a 0x2a1411d8194802f 0x153c0b1806d0bea)))) (q (q (q (w 0x12a428f811501ca 0xc405783db011e 0x40028007008a 0xf8c0098017017a) (w 0x147c00740138002 0x14ec02280310952 0xffc0008005011e 0x540008013016a)) (q (w 0x2d429d86db017a 0x1428f808f0026 0x1c468d400f8002 0xb5c039401387ae) (w 0x7c00983710a76 0x1a6c33f86cb0b7a 0x290455c872b024e 0x1dac3b1822f0006))) (q (q (w 0x8ec11c83270ed2 0x2ac22785f50b5e 0xc40088293001e 0x23c022851f0952) (w 0xe0038001000a 0x147c002400f8992 0x564aa80048023 0x1db4470860d0011)) (q (w 0xc00580150ec6 0x1400080950212 0x592004c00303d6 0x2f417082bd00c6) (w 0x405080950012 0x2e0018a21000a 0x2c001802b019d 0xc028800a802b))))) (q (q (q (q (w 0x5417a8186802f 0xa0c0058009002e 0x2c00a801711a6 0x405a40098006) (w 0x3641a9400b8012 0x14008809507f2 0xc400ac0010012 0xc190801c802f)) (q (w 0xc942fa4019802a 0x400280fd0032 0x4640e240198012 0x54c358895d081e) (w 0x1b8c1b58a850d36 0x2a3c2a787630bea 0x14fc07e8115133e 0x5c05783db0a82))) (q (q (w 0x44002800b001e 0x14e400c80090002 0x401f401987c6 0x2ac07e844f0096) (w 0xc00080110032 0x5c0028009002a 0xecc1b780128007 0x83c11d81fb03a6)) (q (w 0x113c0ab8003015e 0x259c1eb85410a7e 0x1c4451587630d36 0x3f42fa89550ed2) (w 0x1c00780190156 0x140048001002e 0xb02001c00b0022 0x14003801708de)))) (q (q (q (w 0xf5c05082a50016 0x255400180fd0ec6 0x1c00080970156 0x1400b80110016) (w 0x1fc03c400f8012 0x404117809901ae 0x19fc33d8373008e 0x5541b682930372)) (q (w 0x1b7c0fc81d5001e 0x1cac5158daf115e 0x1dac1c487111572 0x255426985f50ed2) (w 0x3f404b80ab07ae 0x400380170006 0x44002800b0012 0x2bc1ed800c801f))) (q (q (w 0x5c0008009001e 0x22d4107867a801b 0x22bc0aa800d0526 0x2ae43958a2b1b5e) (w 0x1da43b587630e22 0xc07e89550bea 0x1c00780af07b6 0x1400580090002)) (w 0x2e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h32 h44 h46 h48 h50 h52 h56 h58 h59 h61 h64 h90 h97 h100 h105 h114 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u91 := (R u27 Z1322 27)
  have u96 := (R u32 Z1587 32)
  have u33 := (R u97 Z1640 97)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475784 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4047,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1122 7),Z2183,Z3328⟩,⟨Z434,(R u32 Z1392 32),Z2396,Z3525⟩,⟨(R u70 Z668 70),(R (R Z1585 u91 91) u96 96),Z2733,Z3759⟩,⟨(R u27 Z916 27),(R Z1902 u69 69),(R u57 Z2926 57),Z3903⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4123,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1163,Z2253,Z3378⟩,⟨Z496,Z1459,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3613⟩,⟨(R u7 Z706 7),(R u97 (R u65 Z1685 65) 97),(R u56 (R u50 Z2765 50) 56),Z3791⟩,⟨Z986,Z1952,Z3098,Z3957⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4160,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u121 (R u90 Z1249 90) 121),Z2306,Z3424⟩,⟨Z567,Z1491,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3661⟩,⟨(R u48 (R u32 Z749 32) 48),(R u100 Z1778 100),(R u56 Z2810 56),Z3832⟩,⟨Z1039,(R u71 Z1999 71),(R (R Z3206 u122 122) u125 125),Z3995⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u27 Z1334 27),(R Z2378 u112 112),Z3489⟩,⟨(R Z601 u5 5),(R u32 Z1538 32),(R Z2646 u123 123),Z3716⟩,⟨Z845,(R u100 Z1849 100),Z2849,Z3868⟩,⟨Z1079,(R Z2086 u33 33),(R (R Z3259 u123 123) u125 125),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4084,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1129 7),(R (R Z2193 u44 44) u59 59),Z3337⟩,⟨Z460,(R u90 Z1415 90),Z2420,Z3572⟩,⟨(R u70 Z676 70),(R u32 Z1599 32),(R Z2750 u125 125),Z3763⟩,⟨(R (R Z947 u67 67) u81 81),(R u6 Z1918 6),(R u121 Z2943 121),Z3919⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4130,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u56 (R u32 Z1178 32) 56),(R u100 Z2263 100),Z3385⟩,⟨(R (R Z525 u67 67) u91 91),Z1468,(R u57 (R u50 Z2490 50) 57),Z3617⟩,⟨(R u71 Z721 71),(R (R Z1715 u33 33) u36 36),(R u50 Z2770 50),Z3805⟩,⟨Z1001,(R u7 Z1967 7),(R (R Z3102 u122 122) u123 123),Z3969⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4167,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u90 Z1303 90),(R Z2326 u125 125),Z3434⟩,⟨Z576,(R u90 Z1512 90),Z2594,Z3668⟩,⟨(R u48 (R u32 Z758 32) 48),(R u100 Z1831 100),(R u56 Z2814 56),Z3839⟩,⟨(R (R Z1055 u69 69) u81 81),(R u71 Z2004 71),Z3231,Z4003⟩⟩,⟨⟨(R u1 Z370 1),(R (R u27 Z1344 27) u59 59),(R u48 Z2383 48),Z3500⟩,⟨(R (R Z627 u69 69) u73 73),(R u32 Z1543 32),(R u100 Z2693 100),Z3722⟩,⟨(R Z866 u26 26),Z1854,(R Z2855 u120 120),Z3876⟩,⟨(R u70 Z1093 70),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R (R Z3314 u96 96) u112 112) u120 120),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4089,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1144 71),Z2214,Z3352⟩,⟨Z474,(R (R Z1426 u91 91) u96 96),Z2425,Z3578⟩,⟨(R u7 Z688 7),(R (R u32 Z1611 32) u64 64),(R u56 (R u50 Z2754 50) 56),Z3778⟩,⟨Z952,(R u70 Z1940 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3933⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4137,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1214 u96 96) u120 120),(R Z2272 u112 112),Z3405⟩,⟨Z530,(R Z1478 u125 125),(R u57 Z2503 57),Z3632⟩,⟨(R u71 Z729 71),Z1746,(R (R Z2800 u114 114) u120 120),Z3823⟩,⟨Z1011,(R u7 Z1974 7),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3979⟩⟩,⟨⟨(R u71 Z312 71),(R (R u90 Z1318 90) u122 122),Z2361,Z3443⟩,⟨Z580,Z1517,Z2623,Z3699⟩,⟨(R (R Z791 u96 96) u112 112),(R u100 Z1837 100),Z2819,Z3858⟩,⟨(R u6 Z1063 6),(R u56 (R u48 Z2025 48) 56),(R (R Z3235 u61 61) u64 64),Z4009⟩⟩,⟨⟨(R u1 Z382 1),(R (R u27 Z1348 27) u59 59),(R u48 Z2387 48),Z3510⟩,⟨(R u6 Z638 6),(R u27 Z1552 27),Z2713,Z3737⟩,⟨(R u27 Z900 27),(R (R Z1875 u5 5) u33 33),(R u56 Z2863 56),Z3880⟩,⟨(R u70 Z1102 70),Z2156,Z3318,Z4034⟩⟩⟩,⟨⟨⟨⟨(R Z164 u36 36),Z4118,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u71 Z1153 71),(R Z2221 u123 123),Z3372⟩,⟨(R u27 Z486 27),(R Z1451 u61 61),(R Z2433 u112 112),Z3593⟩,⟨(R u7 Z697 7),(R u97 (R u65 Z1673 65) 97),(R u50 Z2758 50),Z3784⟩,⟨(R Z975 u52 52),(R u70 Z1947 70),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3940⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z4155,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R u57 (R u27 Z1231 27) 57),(R (R Z2297 u46 46) u61 61),Z3415⟩,⟨(R Z552 u44 44),(R u32 Z1483 32),(R u50 Z2547 50),Z3644⟩,⟨Z739,(R u100 (R u97 Z1773 97) 100),Z2806,Z3828⟩,⟨(R Z1025 u5 5),(R u71 Z1988 71),(R (R (R Z3184 u46 46) u58 58) u64 64),Z3987⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u27 Z1324 27),Z2372,Z3456⟩,⟨Z586,Z1534,(R Z2641 u123 123),Z3710⟩,⟨(R u1 Z804 1),(R u100 Z1845 100),Z2844,Z3862⟩,⟨(R u6 Z1073 6),(R u57 Z2074 57),Z3246,Z4013⟩⟩,⟨⟨Z391,(R u32 (R u27 Z1382 27) 32),(R u48 Z2392 48),Z3519⟩,⟨(R Z656 u46 46),(R (R Z1581 u91 91) u96 96),(R Z2724 u61 61),Z3754⟩,⟨(R u27 Z907 27),(R u97 Z1889 97),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3884⟩,⟨(R u7 Z1113 7),(R (R Z2167 u105 105) u122 122),Z3323,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4079,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u7 Z1124 7),Z2185,Z3331⟩,⟨(R Z442 u26 26),(R u32 Z1393 32),Z2398,Z3528⟩,⟨(R u70 Z670 70),(R u32 Z1589 32),Z2738,Z3760⟩,⟨Z921,Z1905,(R u57 Z2927 57),Z3905⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4126,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u32 Z1168 32),(R u100 Z2257 100),Z3380⟩,⟨Z507,Z1460,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3614⟩,⟨Z709,(R (R u97 Z1687 97) u105 105),(R u56 (R u50 Z2766 50) 56),Z3792⟩,⟨Z998,Z1958,(R (R Z3099 u122 122) u123 123),Z3959⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4161,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u90 Z1296 90),Z2317,Z3425⟩,⟨Z569,(R u32 Z1496 32),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3663⟩,⟨(R u32 Z751 32),(R u100 Z1780 100),(R u56 Z2811 56),Z3833⟩,⟨Z1045,(R u71 Z2000 71),(R (R Z3207 u122 122) u125 125),Z3996⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u27 Z1336 27),(R Z2379 u112 112),Z3491⟩,⟨(R Z602 u5 5),(R u32 (R u27 Z1539 27) 32),(R u100 Z2681 100),Z3718⟩,⟨(R u50 Z849 50),(R u100 Z1850 100),Z2850,Z3873⟩,⟨(R u70 Z1086 70),Z2117,(R (R Z3260 u123 123) u125 125),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4085,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1130 7),(R (R Z2194 u44 44) u59 59),Z3339⟩,⟨(R u90 Z463 90),(R u90 Z1416 90),Z2421,Z3574⟩,⟨(R u70 Z677 70),(R u32 Z1608 32),(R Z2751 u125 125),Z3764⟩,⟨(R (R (R Z948 u67 67) u81 81) u91 91),(R u6 Z1921 6),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z3921⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4131,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u56 (R u32 Z1181 32) 56),(R u100 Z2264 100),Z3386⟩,⟨(R (R (R Z526 u67 67) u73 73) u91 91),Z1471,(R u57 (R u50 Z2493 50) 57),Z3618⟩,⟨(R u71 Z723 71),(R u100 (R u97 Z1721 97) 100),(R u50 Z2771 50),Z3806⟩,⟨Z1002,(R u7 Z1968 7),(R Z3103 u123 123),Z3973⟩⟩,⟨⟨(R u71 Z302 71),(R u90 Z1307 90),(R (R Z2327 u105 105) u125 125),Z3437⟩,⟨Z577,(R u90 Z1513 90),(R (R Z2615 u52 52) u59 59),Z3670⟩,⟨(R Z787 u112 112),(R u100 Z1833 100),(R u56 Z2815 56),Z3840⟩,⟨(R (R Z1056 u69 69) u81 81),Z2005,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4004⟩⟩,⟨⟨(R u1 Z373 1),(R (R u27 Z1345 27) u59 59),(R u48 Z2384 48),Z3505⟩,⟨(R (R Z628 u69 69) u73 73),(R u32 Z1544 32),(R (R Z2695 u114 114) u120 120),Z3724⟩,⟨(R u90 Z882 90),Z1860,(R Z2856 u120 120),Z3877⟩,⟨(R u70 Z1095 70),(R (R Z2141 u44 44) u58 58),(R (R (R Z3315 u96 96) u112 112) u120 120),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4113,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1148 71),(R (R Z2217 u105 105) u123 123),Z3353⟩,⟨(R u27 Z477 27),Z1428,Z2427,Z3579⟩,⟨(R u7 Z691 7),(R (R u32 Z1612 32) u64 64),(R u56 Z2755 56),Z3780⟩,⟨Z954,(R u70 Z1941 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3935⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4138,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1215 u96 96) u120 120),Z2276,Z3410⟩,⟨(R Z549 u44 44),(R Z1479 u125 125),(R u121 Z2525 121),Z3639⟩,⟨(R u71 Z730 71),Z1763,(R (R Z2801 u114 114) u120 120),Z3825⟩,⟨Z1013,(R u7 Z1976 7),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z3980⟩⟩,⟨⟨(R u71 Z313 71),(R (R u90 Z1319 90) u122 122),Z2362,Z3445⟩,⟨Z581,(R u90 Z1525 90),Z2624,Z3706⟩,⟨(R u1 Z795 1),(R u100 Z1839 100),Z2824,Z3859⟩,⟨(R u6 Z1065 6),(R (R Z2061 u112 112) u120 120),(R (R Z3236 u59 59) u64 64),Z4010⟩⟩,⟨⟨(R u1 Z383 1),Z1375,(R u48 Z2388 48),Z3512⟩,⟨(R u6 Z644 6),(R u27 Z1553 27),(R Z2721 u61 61),Z3738⟩,⟨Z902,(R u97 Z1883 97),(R u56 Z2869 56),Z3881⟩,⟨(R u70 Z1103 70),Z2161,Z3319,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z4120,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u71 Z1155 71),(R (R Z2222 u105 105) u123 123),Z3373⟩,⟨Z487,(R Z1453 u61 61),(R u48 Z2444 48),Z3596⟩,⟨(R u7 Z700 7),(R u97 (R u65 Z1676 65) 97),(R u50 Z2759 50),Z3786⟩,⟨(R Z976 u52 52),(R u70 Z1949 70),Z3095,Z3943⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4156,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 (R u27 Z1232 27) 57),(R (R Z2299 u46 46) u61 61),Z3417⟩,⟨(R Z553 u44 44),(R u32 Z1484 32),(R u50 Z2551 50),Z3645⟩,⟨(R u48 Z743 48),(R u100 (R u97 Z1774 97) 100),(R u56 Z2807 56),Z3829⟩,⟨(R Z1027 u5 5),(R u71 Z1993 71),Z3198,Z3988⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u27 Z1325 27),Z2374,Z3460⟩,⟨Z590,(R u32 (R u27 Z1535 27) 32),(R Z2642 u123 123),Z3712⟩,⟨(R u1 Z806 1),(R u100 Z1846 100),Z2845,Z3863⟩,⟨(R u6 Z1074 6),(R u57 Z2076 57),Z3247,Z4014⟩⟩,⟨⟨Z421,(R u27 Z1383 27),Z2393,Z3521⟩,⟨(R u70 Z661 70),(R (R Z1582 u91 91) u96 96),(R Z2725 u61 61),Z3756⟩,⟨(R u27 Z909 27),(R u97 Z1890 97),(R (R u56 Z2883 56) u64 64),Z3885⟩,⟨(R u7 Z1116 7),(R (R Z2168 u105 105) u122 122),Z3325,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4080,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1126 7),Z2188,Z3333⟩,⟨(R Z446 u26 26),(R u32 Z1394 32),Z2408,Z3531⟩,⟨(R u70 Z673 70),(R u32 Z1590 32),(R Z2747 u125 125),Z3761⟩,⟨Z931,(R u6 Z1909 6),(R u57 Z2928 57),Z3911⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4127,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u56 (R u32 Z1172 32) 56),(R u100 Z2258 100),Z3382⟩,⟨(R (R (R Z521 u67 67) u73 73) u91 91),Z1462,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3615⟩,⟨(R u71 Z714 71),Z1693,(R u56 Z2767 56),Z3801⟩,⟨Z999,(R u7 Z1962 7),(R (R Z3100 u122 122) u123 123),Z3961⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4165,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u90 Z1298 90),(R (R Z2323 u105 105) u125 125),Z3432⟩,⟨Z574,(R u32 Z1497 32),(R (R u50 Z2566 50) u58 58),Z3665⟩,⟨(R u48 Z752 48),(R u97 Z1786 97),(R u56 Z2812 56),Z3835⟩,⟨(R (R Z1051 u69 69) u81 81),(R u71 Z2002 71),(R (R Z3209 u122 122) u125 125),Z3997⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u27 Z1339 27),(R Z2381 u112 112),Z3495⟩,⟨Z616,(R u32 (R u27 Z1540 27) 32),Z2682,Z3719⟩,⟨(R u50 Z852 50),(R u100 Z1851 100),(R Z2853 u120 120),Z3874⟩,⟨(R u70 Z1089 70),Z2126,(R (R Z3263 u123 123) u125 125),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4087,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1132,(R (R Z2195 u44 44) u59 59),Z3341⟩,⟨(R u90 Z466 90),(R u90 Z1417 90),Z2422,Z3575⟩,⟨(R u70 Z679 70),(R (R u32 Z1609 32) u64 64),(R Z2752 u125 125),Z3775⟩,⟨(R (R (R Z950 u67 67) u81 81) u91 91),(R Z1926 u46 46),Z3052,Z3927⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4134,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1190,Z2265,Z3388⟩,⟨Z527,(R Z1476 u125 125),(R u57 (R u50 Z2497 50) 57),Z3619⟩,⟨(R u71 Z726 71),(R u97 Z1724 97),Z2787,Z3808⟩,⟨Z1003,(R u7 Z1971 7),Z3158,Z3975⟩⟩,⟨⟨(R u71 Z303 71),(R u90 Z1312 90),(R (R Z2328 u105 105) u125 125),Z3439⟩,⟨Z578,(R u90 Z1514 90),(R (R Z2616 u52 52) u59 59),Z3672⟩,⟨(R (R Z789 u96 96) u112 112),(R u100 Z1834 100),Z2817,Z3841⟩,⟨Z1057,Z2011,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4005⟩⟩,⟨⟨(R u1 Z376 1),(R (R u27 Z1346 27) u59 59),(R u48 Z2385 48),Z3508⟩,⟨(R (R Z631 u69 69) u73 73),(R u27 Z1547 27),Z2700,Z3733⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),Z1866,(R Z2857 u120 120),Z3878⟩,⟨(R u70 Z1097 70),(R (R Z2142 u46 46) u58 58),(R (R (R Z3316 u96 96) u112 112) u120 120),Z4030⟩⟩⟩,⟨⟨⟨⟨Z141,Z4114,Z141,Z141⟩,(R u71 Z1150 71),(R (R Z2219 u105 105) u123 123),Z3357⟩,⟨(R u27 Z480 27),Z1449,(R Z2430 u112 112),Z3589⟩,⟨(R u7 Z694 7),(R (R u32 Z1613 32) u64 64),(R u56 Z2756 56),Z3782⟩,⟨Z963,(R u70 Z1944 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3937⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4139,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1216,Z2287,Z3412⟩,⟨(R Z550 u44 44),(R Z1480 u125 125),(R u121 (R u97 Z2528 97) 121),Z3641⟩,⟨(R u71 Z732 71),(R (R Z1768 u33 33) u36 36),(R (R Z2802 u114 114) u120 120),Z3826⟩,⟨Z1019,(R u7 Z1977 7),(R (R (R Z3182 u46 46) u61 61) u64 64),Z3981⟩⟩,⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),(R (R u90 Z1320 90) u122 122),Z2363,Z3446⟩,⟨Z583,(R u90 Z1526 90),Z2626,Z3707⟩,⟨(R u1 Z798 1),(R u100 Z1841 100),Z2832,Z3860⟩,⟨(R u6 Z1069 6),(R u57 Z2067 57),(R (R Z3237 u59 59) u61 61),Z4011⟩⟩,⟨⟨(R u1 Z385 1),(R u32 (R u27 Z1380 27) 32),(R u48 Z2389 48),Z3515⟩,⟨(R u6 Z647 6),Z1575,(R Z2722 u61 61),Z3739⟩,⟨(R u27 Z903 27),(R u97 Z1884 97),(R u56 Z2875 56),Z3882⟩,⟨Z1105,(R (R Z2164 u105 105) u122 122),Z3320,Z4038⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4121,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u71 Z1156 71),(R u100 Z2251 100),Z3375⟩,⟨(R u27 Z490 27),(R Z1454 u61 61),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3601⟩,⟨(R u7 Z701 7),(R u97 (R u65 Z1679 65) 97),(R u50 Z2760 50),Z3787⟩,⟨(R Z977 u52 52),(R u70 Z1950 70),Z3096,Z3945⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4157,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1234 57),(R (R Z2301 u46 46) u61 61),Z3420⟩,⟨Z556,(R u32 Z1485 32),(R u50 Z2560 50),Z3649⟩,⟨(R u32 Z745 32),(R u100 (R u97 Z1775 97) 100),(R u56 Z2808 56),Z3830⟩,⟨Z1032,(R u71 Z1994 71),Z3200,Z3993⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u27 Z1330 27),(R Z2376 u112 112),Z3465⟩,⟨Z596,(R u32 Z1536 32),(R Z2644 u123 123),Z3713⟩,⟨(R u1 Z809 1),(R u100 Z1847 100),Z2846,Z3864⟩,⟨(R u6 Z1076 6),(R u57 Z2080 57),Z3257,Z4015⟩⟩,⟨⟨Z425,(R u27 Z1384 27),Z2394,Z3522⟩,⟨(R u70 Z664 70),(R (R Z1583 u91 91) u96 96),Z2727,Z3757⟩,⟨Z911,Z1892,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3886⟩,⟨(R u7 Z1118 7),(R Z2169 u122 122),Z3326,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4081,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1127 7),(R (R Z2191 u44 44) u59 59),Z3335⟩,⟨(R u90 Z459 90),Z1395,Z2419,Z3540⟩,⟨(R u70 Z674 70),(R u32 Z1598 32),(R Z2748 u125 125),Z3762⟩,⟨(R (R (R Z945 u67 67) u81 81) u91 91),(R u6 Z1912 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3917⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4129,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u32 Z1174 32),Z2259,Z3384⟩,⟨(R (R (R Z524 u67 67) u73 73) u91 91),Z1466,Z2488,Z3616⟩,⟨(R u71 Z717 71),(R u50 Z1710 50),(R u56 Z2768 56),Z3803⟩,⟨Z1000,(R u7 Z1965 7),(R (R Z3101 u122 122) u123 123),Z3967⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4166,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u90 Z1301 90),(R (R Z2325 u105 105) u125 125),Z3433⟩,⟨Z575,(R Z1506 u26 26),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3666⟩,⟨(R u48 (R u32 Z755 32) 48),(R u100 Z1828 100),(R u56 Z2813 56),Z3837⟩,⟨(R (R Z1053 u69 69) u81 81),(R u71 Z2003 71),Z3211,Z3998⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u27 Z1343 27),Z2382,Z3496⟩,⟨Z622,(R u32 (R u27 Z1541 27) 32),(R u100 Z2683 100),Z3721⟩,⟨(R u50 Z858 50),Z1852,(R Z2854 u120 120),Z3875⟩,⟨(R u70 Z1091 70),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3291,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4088,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1142 71),(R Z2196 u59 59),Z3351⟩,⟨(R (R Z469 u66 66) u73 73),Z1421,Z2424,Z3577⟩,⟨Z686,(R (R u32 Z1610 32) u64 64),Z2753,Z3776⟩,⟨Z951,(R u70 Z1935 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3929⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4135,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R Z1213 u96 96) u120 120),(R u100 Z2269 100),Z3390⟩,⟨Z528,(R Z1477 u125 125),(R u57 Z2499 57),Z3620⟩,⟨(R u71 Z727 71),(R u100 Z1730 100),Z2788,Z3809⟩,⟨Z1004,(R u7 Z1973 7),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z3977⟩⟩,⟨⟨(R u71 Z311 71),(R (R u90 Z1317 90) u122 122),Z2360,Z3441⟩,⟨Z579,Z1516,(R (R Z2618 u52 52) u59 59),Z3697⟩,⟨(R (R Z790 u96 96) u112 112),(R u100 Z1835 100),Z2818,Z3854⟩,⟨(R u6 Z1060 6),(R u56 (R u48 Z2019 48) 56),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4006⟩⟩,⟨⟨(R u1 Z379 1),(R (R u27 Z1347 27) u59 59),(R u48 Z2386 48),Z3509⟩,⟨Z633,Z1550,Z2712,Z3735⟩,⟨Z898,(R (R Z1874 u5 5) u33 33),(R u56 Z2862 56),Z3879⟩,⟨(R u70 Z1100 70),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3317,Z4031⟩⟩⟩,⟨⟨⟨⟨(R Z163 u36 36),Z4117,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u71 Z1152 71),(R (R Z2220 u105 105) u123 123),Z3359⟩,⟨(R u27 Z484 27),(R Z1450 u61 61),(R Z2432 u112 112),Z3591⟩,⟨(R u7 Z695 7),(R u97 (R u65 Z1670 65) 97),(R u56 Z2757 56),Z3783⟩,⟨(R Z973 u52 52),(R u70 Z1946 70),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z3939⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4153,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 (R u27 Z1229 27) 57),Z2291,Z3413⟩,⟨(R Z551 u44 44),Z1481,(R u121 (R u97 Z2531 97) 121),Z3642⟩,⟨Z735,(R (R Z1769 u33 33) u36 36),(R (R Z2805 u114 114) u120 120),Z3827⟩,⟨Z1022,(R u7 Z1978 7),(R (R (R Z3183 u46 46) u58 58) u61 61),Z3982⟩⟩,⟨⟨Z315,(R (R u90 Z1321 90) u122 122),Z2365,Z3452⟩,⟨Z584,(R Z1531 u96 96),Z2627,Z3708⟩,⟨(R u1 Z800 1),(R u100 Z1844 100),Z2843,Z3861⟩,⟨(R u6 Z1071 6),(R u57 Z2070 57),Z3245,Z4012⟩⟩,⟨⟨(R u1 Z386 1),(R u32 (R u27 Z1381 27) 32),(R u48 Z2390 48),Z3517⟩,⟨(R u6 Z650 6),Z1576,Z2723,Z3741⟩,⟨Z905,Z1886,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3883⟩,⟨Z1110,(R (R Z2166 u105 105) u122 122),Z3321,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u6 Z255 6),Z4122,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1158,Z2252,Z3376⟩,⟨(R u27 Z493 27),Z1456,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3602⟩,⟨(R u7 Z704 7),(R u97 (R u65 Z1682 65) 97),(R u56 (R u50 Z2764 50) 56),Z3789⟩,⟨Z981,(R u70 Z1951 70),Z3097,Z3951⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4159,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1235 57),Z2304,Z3422⟩,⟨Z561,Z1490,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3651⟩,⟨(R u48 Z746 48),(R u100 Z1777 100),(R u56 Z2809 56),Z3831⟩,⟨Z1034,(R u71 Z1997 71),(R (R Z3205 u122 122) u125 125),Z3994⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u27 Z1333 27),(R Z2377 u112 112),Z3488⟩,⟨Z599,(R u32 Z1537 32),(R Z2645 u123 123),Z3715⟩,⟨(R u1 Z811 1),(R u100 Z1848 100),Z2847,Z3866⟩,⟨(R u6 Z1077 6),(R u57 Z2083 57),(R (R Z3258 u123 123) u125 125),Z4018⟩⟩,⟨⟨Z428,(R u27 Z1385 27),Z2395,Z3524⟩,⟨(R u70 Z667 70),(R Z1584 u96 96),Z2729,Z3758⟩,⟨(R u27 Z913 27),(R u97 Z1895 97),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3900⟩,⟨(R u7 Z1120 7),Z2170,Z3327,Z4046⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
