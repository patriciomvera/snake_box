import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 3959873587) (lf 122060220711062) (lf 3391803)) (node (lf 819742003801809042) (lf 1116994424628641944) (lf 811075) (lf 3187075)) (node (lf 12819095707) (lf 4228259873) (lf 8389501005) (lf 138552827412566)) (node (lf 8560081976655523119240) (lf 7315497029) (lf 2089087) (lf 8560081976655523119240))) (node (node (lf 1695919) (lf 12685041813) (lf 122610245001371) (lf 3490133)) (node (lf 7969822186296669536392) (lf 855787295844221082) (lf 1892455) (lf 100065759117336)) (node (lf 2617548835) (lf 1613893) (lf 69826438291503) (lf 2064508)) (node (lf 129205167022243) (lf 14027448523) (lf 17249059064) (lf 129205167022243))) (node (node (lf 801725406134829203) (lf 101717107957911) (lf 1826911) (lf 3490145)) (node (lf 837756402579759250) (lf 139100906021021) (lf 1044962122311188646) (lf 139649252048936)) (node (lf 11611218085) (lf 127007486173379) (lf 203416228479026) (lf 11611218085)) (node (lf 11879686309) (lf 5704933443) (lf 3260685) (lf 11879686309))) (node (node (lf 47832447000599) (lf 66524279136297) (lf 140202699612319) (lf 3285391)) (node (lf 12684861589) (lf 69823216672799) (lf 130307900334283) (lf 136351925076026)) (node (lf 127005875364007) (lf 120410416455883) (lf 140754200232120) (lf 127005875364007)) (node (lf 16040468655) (lf 120960776315076) (lf 3522841) (lf 16040468655)))) (node (node (node (lf 13020446866) (lf 3959840787) (lf 136903762026649) (lf 3375425)) (node (lf 963870386419851410) (lf 11584834534455804051498) (lf 7181459523) (lf 3416479)) (node (lf 14966841503) (lf 1441185969645944864) (lf 139104127639725) (lf 138553095848026)) (node (lf 1400875) (lf 15906480331) (lf 210015244501054) (lf 1400875))) (node (node (lf 3422724115) (lf 12684927125) (lf 120960977551514) (lf 3424599)) (node (lf 50031738724379) (lf 1548349) (lf 1612345298024710182) (lf 126454038577176)) (node (lf 15235063971) (lf 117111747289283) (lf 131407411994799) (lf 139654889193596)) (node (lf 1053944579064422562) (lf 16040714443) (lf 3195139) (lf 1053944579064422562))) (node (node (lf 86321931657363) (lf 105015642841239) (lf 6376087583) (lf 3424613)) (node (lf 981886983952621714) (lf 1564735) (lf 16644907238) (lf 119858981978166)) (node (lf 56628540153895) (lf 126457663250626) (lf 3080313) (lf 56628540153895)) (node (lf 15906218149) (lf 5839151123) (lf 3211535) (lf 15906218149))) (node (node (lf 10256777031044749778962) (lf 8120639513) (lf 1004422578034032798) (lf 3391859)) (node (lf 1302559) (lf 140200551866543) (lf 131407411962027) (lf 119860995244116)) (node (lf 1384489) (lf 129207314784459) (lf 208915598770236) (lf 1384489)) (node (lf 12819226791) (lf 1761367) (lf 3178789) (lf 12819226791)))) (node (node (node (lf 147339658756124) (lf 1466531) (lf 1794139) (lf 3547567)) (node (lf 10330428900450345598984) (lf 105016045559979) (lf 15772442819) (lf 3539325)) (node (lf 270367) (lf 97322144410151951708749891) (lf 138554371571884) (lf 136354877866086)) (node (lf 102816082665643) (lf 15906611405) (lf 141304358756543) (lf 102816082665643))) (node (node (lf 3422773267) (lf 103366039732372) (lf 121510733455517) (lf 3359067)) (node (lf 120407194837147) (lf 68723570860077) (lf 131407277777095) (lf 138548666662936)) (node (lf 15235113123) (lf 14228750533) (lf 140203773452463) (lf 15235113123)) (node (lf 7315267629) (lf 8781650092566125297862) (lf 3416479) (lf 7315267629))) (node (node (lf 14295408787) (lf 828762948696850582) (lf 8523604047) (lf 3408231)) (node (lf 4093911069) (lf 8523341883) (lf 16644907176) (lf 138550679928886)) (node (lf 100616656707747) (lf 5436383241) (lf 25233924152) (lf 100616656707747)) (node (lf 7449485359) (lf 186922681647172) (lf 3178773) (lf 7449485359))) (node (node (lf 118207768879251) (lf 16711622839) (lf 6376005665) (lf 3252619)) (node (lf 2080595991) (lf 860289795624386718) (lf 1071986469458493610) (lf 136353669906516)) (node (lf 92919941079177) (lf 981897982156300482) (lf 208915598770236) (lf 92919941079177)) (node (lf 1450033) (lf 1540282755446259734) (lf 3277107) (lf 1450033)))) (node (node (node (lf 13691617436) (lf 12282388627) (lf 1558295504352788506) (lf 3375445)) (node (lf 119307280507017) (lf 105015911276699) (lf 195720318304324) (lf 3441023)) (node (lf 270361) (lf 13624729795) (lf 61030076833839) (lf 136355146301546)) (node (lf 129205167038635) (lf 7449747535) (lf 140754602934462) (lf 129205167038635))) (node (node (lf 12013707411) (lf 11437260579666835947542) (lf 139103053717661) (lf 3318163)) (node (lf 102815008776339) (lf 12685107373) (lf 127008828350631) (lf 117659019165736)) (node (lf 1315075283132653602) (lf 6912860231) (lf 1144045712696787118) (lf 1315075283132653602)) (node (lf 11879686315) (lf 1712334) (lf 3547567) (lf 11879686315))) (node (node (lf 14295474325) (lf 3825655849) (lf 122610245099727) (lf 3539303)) (node (lf 14832345243) (lf 8523341855) (lf 13355938164705535475786) (lf 119859250413626)) (node (lf 127005875314855) (lf 58829979623499) (lf 141303956054201) (lf 127005875314855)) (node (lf 7449600047) (lf 121510599237829) (lf 3227927) (lf 7449600047))) (node (node (lf 100615985488019) (lf 12416524441) (lf 23622975520) (lf 3449251)) (node (lf 10805829783) (lf 1144019320927797406) (lf 8389501035) (lf 126458199326806)) (node (lf 128105521160357) (lf 1679437) (lf 140754468831452) (lf 128105521160357)) (node (lf 11879694508) (lf 122609976533143) (lf 3473719) (lf 11879694508))))) (node (node (node (node (lf 1335443) (lf 3691405347) (lf 136903762043093) (lf 3440955)) (node (lf 963857191877664914) (lf 1531963) (lf 811043) (lf 3219847)) (node (lf 14966579355) (lf 4094107681) (lf 8389500973) (lf 139652339056726)) (node (lf 8560118005452542083208) (lf 14027432139) (lf 69826438225983) (lf 8560118005452542083208))) (node (node (lf 13825851550) (lf 12013838485) (lf 122060556427466) (lf 3539285)) (node (lf 7969822190145161576584) (lf 855787295844155546) (lf 1612349146651181126) (lf 116558433779736)) (node (lf 2885984291) (lf 630853) (lf 13503584176538181550126) (lf 2080894)) (node (lf 837765199746654370) (lf 16040730831) (lf 17249042680) (lf 837765199746654370))) (node (node (lf 1220629) (lf 105015777091751) (lf 6376087639) (lf 3514795)) (node (lf 981871590655615122) (lf 16980091053) (lf 1071984270166769830) (lf 102266795671606)) (node (lf 94569275629730) (lf 127008023044291) (lf 1859763) (lf 94569275629730)) (node (lf 12685025453) (lf 5704933395) (lf 3293453) (lf 12685025453))) (node (node (lf 47832446984211) (lf 66524279136281) (lf 140202699579599) (lf 3309935)) (node (lf 14832345237) (lf 105015911309487) (lf 130307900334251) (lf 138550948364346)) (node (lf 819750800968704162) (lf 129206509478091) (lf 136904768684216) (lf 819750800968704162)) (node (lf 11745452199) (lf 120960776315028) (lf 3162395) (lf 11745452199)))) (node (node (node (lf 2751668233) (lf 11289668611578869858322) (lf 119311374647448) (lf 3408193)) (node (lf 1253401) (lf 11584834534455804051482) (lf 15772475619) (lf 3441021)) (node (lf 8191210140627843104918) (lf 1441185969377509408) (lf 138554371817676) (lf 139652607492186)) (node (lf 58827831877675) (lf 14832771277) (lf 1720444884026638398) (lf 58827831877675))) (node (node (lf 1812127763) (lf 103366442500260) (lf 122060489179290) (lf 3473751)) (node (lf 50031738707987) (lf 4094124077) (lf 131407277777123) (lf 128653061865496)) (node (lf 11476983971) (lf 13691822274) (lf 140203773485263) (lf 11476983971)) (node (lf 1417261) (lf 14966972615) (lf 3219847) (lf 1417261))) (node (node (lf 10268876947) (lf 105015642742935) (lf 6376054863) (lf 3457381)) (node (lf 2214830107) (lf 4228341815) (lf 136355080093864) (lf 126456051843126)) (node (lf 56628540137507) (lf 126458200178887) (lf 25233924152) (lf 56628540137507)) (node (lf 15906349229) (lf 6107586627) (lf 3244303) (lf 15906349229))) (node (node (lf 10256777044239291965458) (lf 66524279021593) (lf 1144036915530088606) (lf 3424627)) (node (lf 2214846487) (lf 140200551866527) (lf 129207851638955) (lf 126458065109076)) (node (lf 26940786663461) (lf 120410416439491) (lf 25502392380) (lf 26940786663461)) (node (lf 16040452263) (lf 1540282755446358086) (lf 3227943) (lf 16040452263)))) (node (node (node (lf 1417373) (lf 1466515) (lf 1558297154224275530) (lf 3391811)) (node (lf 10330428900450345582600) (lf 105016045559963) (lf 15772442787) (lf 3359103)) (node (lf 2214830105) (lf 13356277955) (lf 1957999) (lf 138553901154406)) (node (lf 129204361732267) (lf 8707854109071898132676) (lf 140203773386943) (lf 129204361732267))) (node (node (lf 5570256915) (lf 103366442385556) (lf 139103053766861) (lf 3391835)) (node (lf 102814874558611) (lf 68723570860061) (lf 131407277777063) (lf 139648178307096)) (node (lf 1351717) (lf 1630279) (lf 1144045712696983758) (lf 1351717)) (node (lf 4094009381) (lf 663631) (lf 3449251) (lf 4094009381))) (node (node (lf 10537345173) (lf 855785096552431766) (lf 8523603999) (lf 3424615)) (node (lf 4093878293) (lf 4228309023) (lf 1925227) (lf 139650191573046)) (node (lf 127004935774371) (lf 180325276237892) (lf 25233924152) (lf 127004935774371)) (node (lf 7449468971) (lf 186922681647124) (lf 3277077) (lf 7449468971))) (node (node (lf 100615985504407) (lf 101717107875993) (lf 23623090256) (lf 3375481)) (node (lf 6375596059) (lf 1144019321196298414) (lf 1062978719843958954) (lf 138552693194836)) (node (lf 128104447402149) (lf 1053955576194228418) (lf 141304224653533) (lf 128104447402149)) (node (lf 3288719401) (lf 122610110881991) (lf 3359031) (lf 3288719401)))) (node (node (node (lf 148439304618014) (lf 12550824099) (lf 122610379350219) (lf 3391829)) (node (lf 119309428007063) (lf 105015911211163) (lf 195720318304292) (lf 3506559)) (node (lf 10805821596) (lf 15235342531) (lf 69826438324303) (lf 138554169589866)) (node (lf 102816082649251) (lf 5302214727) (lf 140203706269886) (lf 102816082649251))) (node (node (lf 10403111059) (lf 11437233557518980268054) (lf 995415378645057692) (lf 3375457)) (node (lf 120407194820755) (lf 12685107357) (lf 131407143297191) (lf 126455112319016)) (node (lf 95119098552483) (lf 6912925767) (lf 1144045712428351662) (lf 95119098552483)) (node (lf 11611234469) (lf 1712332) (lf 3383707) (lf 11611234469))) (node (node (lf 954848893111279762) (lf 3825655833) (lf 140202699612375) (lf 3391851)) (node (lf 10805813397) (lf 69823216705591) (lf 13355938164705535475754) (lf 126456320278586)) (node (lf 100617059360931) (lf 58829979639883) (lf 136904835801273) (lf 100617059360931)) (node (lf 11879702699) (lf 121510599237781) (lf 3408153) (lf 11879702699))) (node (node (lf 118208171532435) (lf 16711622825) (lf 1859683) (lf 3473785)) (node (lf 12819112095) (lf 4228358201) (lf 7315742797) (lf 128657222615126)) (node (lf 128104447385737) (lf 5436448843) (lf 140754468831420) (lf 128104447385737)) (node (lf 11879694504) (lf 122060287959238) (lf 3506487) (lf 11879694504))))) (node (node (node (node (lf 1597587) (lf 3691405331) (lf 119311441764505) (lf 3522875)) (node (lf 963870386017198226) (lf 34638710399019) (lf 7181492323) (lf 3375485)) (node (lf 12819095703) (lf 1441185969646010416) (lf 13429788191944845393964) (lf 126458467762266)) (node (lf 8560118009301034123400) (lf 13758980293) (lf 210015244632158) (lf 8560118009301034123400))) (node (node (lf 1543675923) (lf 12685090965) (lf 122060556427418) (lf 3359063)) (node (lf 7969822190145161560200) (lf 846779546229620890) (lf 1612349146651181094) (lf 117657945423896)) (node (lf 11208532131) (lf 696389) (lf 140203773485287) (lf 138555109113976)) (node (lf 1053937981860438178) (lf 13893198023) (lf 3162371) (lf 1053937981860438178))) (node (node (lf 1243008891927830546) (lf 105015777091735) (lf 6376087631) (lf 3375461)) (node (lf 981886983952629915) (lf 16980091037) (lf 1071983720075411622) (lf 116560447045686)) (node (lf 1368103) (lf 127008023109831) (lf 1851570) (lf 1368103)) (node (lf 15906250925) (lf 6107619411) (lf 3326221) (lf 15906250925))) (node (node (lf 47832447049751) (lf 3825541145) (lf 140202699579551) (lf 3482023)) (node (lf 14832607389) (lf 105015911309471) (lf 130307900137643) (lf 139650460008506)) (node (lf 1035923583082487970) (lf 120410282221763) (lf 2072701) (lf 1035923583082487970)) (node (lf 12819226795) (lf 118761551593620) (lf 3195163) (lf 12819226795)))) (node (node (node (lf 1245321) (lf 1499315) (lf 136354006220952) (lf 3440961)) (node (lf 18143619768341) (lf 11584834534455803985946) (lf 15504007363) (lf 3473789)) (node (lf 1318945) (lf 1441184869865881632) (lf 138554371817644) (lf 128658296356966)) (node (lf 58827831894059) (lf 14832738501) (lf 141304358887647) (lf 58827831894059))) (node (node (lf 3422740499) (lf 103366442500244) (lf 121510733455565) (lf 3490135)) (node (lf 10404224882845128286226) (lf 4094124061) (lf 128108608643271) (lf 1245208)) (node (lf 12013854883) (lf 14228693186) (lf 140203773485231) (lf 12013854883)) (node (lf 3288703013) (lf 16040714439) (lf 3227907) (lf 3288703013))) (node (node (lf 117108257235091) (lf 855785096552530086) (lf 8523604055) (lf 3506533)) (node (lf 1946378261) (lf 4228341807) (lf 15638249640) (lf 128655075131446)) (node (lf 56628540203047) (lf 5436399685) (lf 25233924152) (lf 56628540203047)) (node (lf 8707709976289488486564) (lf 6107586579) (lf 3260687) (lf 8707709976289488486564))) (node (node (lf 87421443301523) (lf 12416639145) (lf 1144036915530023070) (lf 3473779)) (node (lf 4228128799) (lf 140200551833775) (lf 1071986469458690250) (lf 128657088397396)) (node (lf 26940786663433) (lf 129207314800843) (lf 208915598770236) (lf 26940786663433)) (node (lf 16040583343) (lf 1540282755446358038) (lf 3457321) (lf 16040583343)))) (node (node (node (lf 1679517) (lf 12550856883) (lf 1558297154224275482) (lf 3457353)) (node (lf 101715094462613) (lf 103916399648923) (lf 1053968771877191842) (lf 3383707)) (node (lf 2214830105) (lf 13624713411) (lf 69826438324327) (lf 139653412798566)) (node (lf 102815948431523) (lf 1695823) (lf 140754603065566) (lf 102815948431523))) (node (node (lf 10134659219) (lf 1499191) (lf 139103053766813) (lf 3440987)) (node (lf 120407060603027) (lf 8389107757) (lf 131407143526599) (lf 100066832859176)) (node (lf 2751766563) (lf 5839052867) (lf 1144045712696983726) (lf 2751766563)) (node (lf 7315234853) (lf 663629) (lf 3482023) (lf 7315234853))) (node (node (lf 117108525703317) (lf 855784546461073558) (lf 69825364451415) (lf 3457383)) (node (lf 10537361557) (lf 8523341879) (lf 61030211084363) (lf 116560715481146)) (node (lf 100617059377319) (lf 180325276221448) (lf 141303956185305) (lf 100617059377319)) (node (lf 4228243495) (lf 1531270608053633044) (lf 3162391) (lf 4228243495))) (node (node (lf 118208171548823) (lf 136901614297257) (lf 23623090208) (lf 3408249)) (node (lf 6375596055) (lf 1144019321196298398) (lf 1071985919098699946) (lf 139652204838996)) (node (lf 128105521160359) (lf 1053962173398221003) (lf 141304224653501) (lf 128105521160359)) (node (lf 1369121227842879528) (lf 122610110881943) (lf 3408183) (lf 1369121227842879528)))) (node (node (node (lf 1433759) (lf 12550824083) (lf 122610379350171) (lf 3424597)) (node (lf 6789122479188201341064) (lf 102816351084699) (lf 195719646969892) (lf 3539327)) (node (lf 10805821592) (lf 15235375299) (lf 69826438324271) (lf 139653681234026)) (node (lf 129204361715875) (lf 6375989319) (lf 141304359002361) (lf 129204361715875))) (node (node (lf 12013723795) (lf 11437260579666835849238) (lf 1135028616763637916) (lf 3408225)) (node (lf 120409073901723) (lf 16980091067) (lf 1071984270166999238) (lf 1376296)) (node (lf 11342749859) (lf 56630687883331) (lf 811091) (lf 11342749859)) (node (lf 12684992683) (lf 5839167571) (lf 3178765) (lf 12684992683))) (node (node (lf 1237015) (lf 8120639543) (lf 122610245099679) (lf 3457387)) (node (lf 12684894365) (lf 69823216705583) (lf 13355938164155175485482) (lf 128655343566906)) (node (lf 127005338427555) (lf 58829979607107) (lf 140754200363224) (lf 127005338427555)) (node (lf 11879702695) (lf 119311307415701) (lf 3424537) (lf 11879702695))) (node (node (lf 118209782145171) (lf 16711622809) (lf 843875) (lf 3506553)) (node (lf 14966595743) (lf 4228358177) (lf 7315742765) (lf 1753174)) (node (lf 6789194545579406164104) (lf 7315497035) (lf 140754468700348) (lf 6789194545579406164104)) (node (lf 11879678120) (lf 122060287959190) (lf 3522871) (lf 11879678120))))) (node (node (node (node (lf 1597603) (lf 3959840803) (lf 136903762043033) (lf 3350935)) (node (lf 963870386419859607) (lf 33539064487963) (lf 6913024067) (lf 3391869)) (node (lf 14966579351) (lf 1441185969646010400) (lf 139104127639757) (lf 1785946)) (node (lf 8560118009301034107016) (lf 14832738507) (lf 210015244632126) (lf 8560118009301034107016))) (node (node (lf 1812111379) (lf 12416491669) (lf 999920078253801626) (lf 3408215)) (node (lf 1269787) (lf 855786745484361882) (lf 13208364209366475784230) (lf 119856968712216)) (node (lf 11476967587) (lf 5704884293) (lf 131407411994831) (lf 139654620758136)) (node (lf 1053944578930204834) (lf 14966972619) (lf 3187075) (lf 1053944578930204834))) (node (node (lf 1243039678521843730) (lf 101717107859607) (lf 8523604059) (lf 3391845)) (node (lf 981886983818403986) (lf 1135011022429847708) (lf 136904835915945) (lf 117659958689846)) (node (lf 30239724216359) (lf 117661570228418) (lf 2039929) (lf 30239724216359)) (node (lf 12684992677) (lf 5839151171) (lf 3162383) (lf 12684992677))) (node (node (lf 10256632915856673923090) (lf 8120639529) (lf 1144036915530088654) (lf 3359091)) (node (lf 8117414157133615939732) (lf 140200551866551) (lf 131407411962059) (lf 117661971955796)) (node (lf 1035927981531652258) (lf 129206375243971) (lf 25502392428) (lf 1035927981531652258)) (node (lf 16040452267) (lf 120960574849172) (lf 3277083) (lf 16040452267)))) (node (node (node (lf 1376393) (lf 1532083) (lf 136354006204568) (lf 3522881)) (node (lf 10330428900450345598996) (lf 11584834533905444192282) (lf 15504007331) (lf 3506557)) (node (lf 2214846489) (lf 1597507) (lf 130307833036972) (lf 1884262)) (node (lf 58827831861283) (lf 15906480325) (lf 141304358887615) (lf 58827831861283))) (node (node (lf 5570224147) (lf 101167016476820) (lf 139103053766869) (lf 3539287)) (node (lf 10404368998033204142098) (lf 8389107771) (lf 128108608643239) (lf 136349643374616)) (node (lf 15235080355) (lf 116561924366530) (lf 140203773452495) (lf 15235080355)) (node (lf 4094042157) (lf 16040845519) (lf 3260675) (lf 4094042157))) (node (node (lf 10537312403) (lf 855785096552530070) (lf 6376054815) (lf 3359079)) (node (lf 4093878299) (lf 4228341791) (lf 136355080093864) (lf 1490998)) (node (lf 10846928735012546469922) (lf 5436399625) (lf 25233924152) (lf 10846928735012546469922)) (node (lf 1433647) (lf 1744981) (lf 3293455) (lf 1433647))) (node (node (lf 100615582834835) (lf 12416639129) (lf 1144036915261587614) (lf 3506547)) (node (lf 6375612447) (lf 140200551833759) (lf 1071986469458690218) (lf 1736788)) (node (lf 10920724719606218145800) (lf 129207314768067) (lf 208915598770236) (lf 10920724719606218145800)) (node (lf 8781505959783715651750) (lf 1540278906820018198) (lf 3309873) (lf 8781505959783715651750)))) (node (node (node (lf 1679533) (lf 12282388643) (lf 1558297154224209946) (lf 3195211)) (node (lf 119307280507029) (lf 103916399583387) (lf 7315677253) (lf 3408255)) (node (lf 270365) (lf 15235326147) (lf 61030076833871) (lf 1917034)) (node (lf 129204227498147) (lf 6376005711) (lf 140754603065534) (lf 129204227498147))) (node (node (lf 10403094675) (lf 11437260579666835947558) (lf 139103053717709) (lf 3490139)) (node (lf 120409073885339) (lf 8389107741) (lf 131407143526567) (lf 102265856147496)) (node (lf 3020234789) (lf 6912794691) (lf 1076488969238724782) (lf 3020234789)) (node (lf 7315365933) (lf 14027440332) (lf 3514795) (lf 7315365933))) (node (node (lf 14295441557) (lf 1515577) (lf 69825364451359) (lf 3506535)) (node (lf 12684861595) (lf 8523341871) (lf 61030211084331) (lf 117660227125306)) (node (lf 127005338443943) (lf 1663051) (lf 141303956185273) (lf 127005338443943)) (node (lf 7449468967) (lf 186922681532436) (lf 3211543) (lf 7449468967))) (node (node (lf 118209782161559) (lf 136901614297241) (lf 193520355377184) (lf 3424633)) (node (lf 10805829787) (lf 1144019321196232862) (lf 1941613) (lf 119861129461846)) (node (lf 128104984289445) (lf 1053962173263995074) (lf 141304224522429) (lf 128104984289445)) (node (lf 97318524526761) (lf 119311441649815) (lf 3424567) (lf 97318524526761)))) (node (node (node (lf 1695903) (lf 12416606357) (lf 121510733373595) (lf 3473749)) (node (lf 7969714099905612644488) (lf 855787295844221098) (lf 195720318058532) (lf 92369177608216)) (node (lf 10805805208) (lf 1017924579749298371) (lf 69826438291535) (lf 2031736)) (node (lf 129205167055019) (lf 7449862223) (lf 17249059068) (lf 129205167055019))) (node (node (lf 12013756563) (lf 11437260579116744491030) (lf 1135028616360984732) (lf 3440993)) (node (lf 120409073868947) (lf 139100906021037) (lf 1071984270166999206) (lf 138549740404776)) (node (lf 11611185315) (lf 118211393151171) (lf 679987) (lf 11611185315)) (node (lf 15906218155) (lf 6107603027) (lf 3195149) (lf 15906218155))) (node (node (lf 30238650343447) (lf 31339772715033) (lf 140202699612367) (lf 3342701)) (node (lf 14832378013) (lf 69823216705567) (lf 131407546245347) (lf 1523770)) (node (lf 127005875298467) (lf 12175328513094859710530) (lf 140754200363192) (lf 127005875298467)) (node (lf 12819243183) (lf 121510330671253) (lf 3490073) (lf 12819243183))) (node (node (lf 118209782210711) (lf 136901614182553) (lf 876643) (lf 3539321)) (node (lf 10671579287) (lf 4228325409) (lf 68726792478797) (lf 136353804124246)) (node (lf 8560118009301034123428) (lf 7315529805) (lf 139104060407996) (lf 8560118009301034123428)) (node (lf 1466419) (lf 118761685827734) (lf 3359035) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1542395c2670d69 0x15c1f2455184ba 0x1cbe09e822e8e5b 0x13b2398c07707fd) (w 0x19ca399c317062a 0x15042a586670d2a 0x1cde2d9868a8e6b 0x172400d47398ace)) (q (w 0x16a434185c88e77 0x52c0a680010036 0x1cfe1b5831e8e7b 0x108a3a0c2db0b0d) (w 0x1d161b6874388be 0x1d1e28485070031 0x1d262dd86730a91 0x17ca3a5c1330935))) (q (q (w 0x1a042de474d8d2a 0x1d3e00080110b4a 0x1d46248836f09e5 0x16fa3a9c5a50001) (w 0x17242dfc0110b56 0x72c1c480188b93 0x1d1a3aac4ef09ea 0x10cc00c47578582)) (q (w 0x1d6e2dd86188eb3 0x15123aec48b0a89 0x1d6c312475f89c6 0x1d8e0a482368ec3) (w 0x192a3b2c0610471 0x2fc21247678b6a 0xbac232859a8ed3 0x1db602183d28ed7)))) (q (q (q (w 0x17e43b7c6650ca9 0x1dc611b84a50bf3 0x1dce32386890ce9 0xa8a3bac3210939) (w 0xe242bc47778322 0x1dee1c484288ef3 0x13623bec1ed0045 0x13d23bfc47f09f2)) (q (w 0xeb401147818342 0xeb43be47838a62 0x1e1e20183fc8f0b 0x16ac2d484810001) (w 0x16ae1c387788903 0x12723bcc47d0935 0xe3400c4789864a 0x1e3634a864e8f17))) (q (q (w 0x1e3e106827104a1 0x18a43c8c6790d31 0x16ec33985528f27 0x17fe2dd85fe8f2b) (w 0x128a2f5c6710bd5 0x116c20043398672 0x1e663c686728f2f 0x19cc3cdc6950d25)) (q (w 0x1e7e2a985870f3b 0x186a3d0c27b0ac5 0x199430f47a38d12 0x1e9e1ea87a58c96) (w 0x9422dbc5b70c41 0x1532310c20d04da 0x117420047a98f3a 0x1eb622083fc8f57))))) (q (q (q (q (w 0x15823d7c4470b11 0x100c2b147b18806 0x16c4343856a8f67 0x1ede34486868f6b) (w 0x154c2b587b98cea 0x1ef619483e08f77 0x1efe22c836d0855 0x15aa2f6c5b50bd9)) (q (w 0x9c412747c1855e 0xaf415047c3841a 0x16ec34985888f8b 0x1e763ce85888f8f) (w 0xa822f2c6830bc9 0xe7c2c347c9841e 0x1a042f147cb8b12 0x1f362d986768bc7))) (q (q (w 0x17ce2f986950c11 0x177a3e7c7910b0d 0x1a2432345df8c86 0x1ea63d485848c8f) (w 0x15823e8c3990b09 0x1d6c34947d384e2 0x1f562d9863e8eb7 0x18ea3ebc1e90045)) (q (w 0x56431047d98f36 0x1a4e3a486928fb7 0x118c3a4c52f0b29 0x1f7e22685888fbb) (w 0x1f8610a82e70541 0x12a23f1c159097d 0x110c23a47e588fa 0x1fa639b861c8fcf)))) (q (q (q (w 0x1e223f5c47b0a89 0x7a417b47a78f4e 0x1fbe3cd86448fdb 0x147c2c247f18b12) (w 0x1fd605f82a68fe7 0xd223fbc2710ac5 0x1a2431e47f98626 0x110c20a47fb8c36)) (q (w 0xe5c3e847fd878a 0x1f4619d84a2872f 0x18923ffc78d0c89 0x1d841f548018d2a) (w 0x18a633c86289007 0x1f7c3c9c79307d5 0x1622402c33b089a 0x2026226880785aa))) (q (q (w 0x1a12405c4070ac5 0x192c24e480d8f36 0x157a2dac61f0b6a 0x9f42b0464b84fa) (w 0x20463d18674901f 0x1312409c2db0fbd 0x51426248158666 0x199430a481788f6)) (q (w 0x1a4e34985888c2b 0x20662d886750a91 0xc1a40dc7730a91 0x10d43ac481d8596) (w 0x1c0c20186f48eb3 0x20860058092903f 0x612411c38d065d 0xf4040482582b2)))))) (q (q (q (q (q (w 0xc541c2832e904f 0xd741ac874e9053 0x20b605480ab1057 0x62c0c784150826) (w 0x12643d283d08317 0x1a1a418c325105f 0x20ce2b388199032 0x126441ac7390c91)) (q (w 0xf4a41cc325106f 0x159a41dc67d0b6e 0x16c4343883d89f2 0x210619d83ea907f) (w 0x12623a9c5a70ea5 0xc9424c48439036 0x1ce639c8676908b 0x23a2dec5bd0021))) (q (q (w 0x17a409c408f8232 0x42d285a70273 0x444169830a8b4b 0x17a603083ee8b4f) (w 0xc12423c33307dd 0x6a0d6c1b3035a 0x172608b83058b92 0x17da2d4c6830b51)) (q (w 0x8aa424c2370f9e 0xc742a2484b8552 0x213e27c8568909b 0x11fc27d83270931) (w 0x214e02183d690a3 0x8e242ac1490951 0x216603088578596 0x1292191c3230931)))) (q (q (q (w 0x834115485b8a2a 0x1cdc324485d84e2 0x217e10082388e6f 0x15ba430c737109d) (w 0xef419283d50fd2 0x218e22685848adf 0x1a2c2d986490935 0x219e28a84a290cb)) (q (w 0x15122dcc5b90c1d 0xc002860f892a 0x21ae134854e90d3 0xb44436c119060d) (w 0x21c616887ae90df 0x1312439c3730855 0x206c24d487582be 0x21e61de83d290ef))) (q (q (w 0x1e2243dc27b0abd 0x9d4128487d9036 0x2206217842290ff 0xef4441c32507a1) (w 0x221e1de83d0910b 0xfb2444c1310a89 0x10c116488b80c2 0x223e4008672911b)) (q (w 0x18f4448c11908e9 0x11d2449c61b0b62 0x189631285bb0c76 0x2256030811907da) (w 0x19da401c80310f1 0x4642a684750faa 0x1d841e8467784d2 0xef419d832507d6))))) (q (q (q (q (w 0x1f56154888c8ec3 0x223600180050929 0x199e2dd86670a81 0x225e31686430bf5) (w 0x226623e814b0949 0x153a44dc48b09d9 0x16dc1e8454f9076 0x19e4329489d8d36)) (q (w 0x17da450c699113f 0x228e34c85f78cf2 0x1262452c1490949 0x186c44148a789ee) (w 0x1a642c2461b8b62 0x203a2d9c6530b66 0x13a415348a9880e 0x22b602b82809157))) (q (q (w 0x8c2457c2fd08e9 0x124c3c048b180a2 0x22ce13b80a28f03 0x1f0a45ac59f0ab9) (w 0x158245bc2c900ba 0x22ee13888b98b3e 0x1ce42a548bd8806 0x22fe40685848e73)) (q (w 0x159a460c80d0ad5 0x159a2d8c5b10d0e 0x193c27c85bb0d0a 0x126c099885c8b77) (w 0x230e02e83ec8d0f 0xa7a3dcc7b90ae1 0xc8424c48c5841e 0x23261078544918f)))) (q (q (q (w 0x21ce00280bf10e5 0x11d2320c6430c81 0x8342a247d98fb2 0x1f7c17f85529197) (w 0x46423c42ff88ea 0x199432a84a2919b 0xcec32ac3eb0c56 0x172e2e5801a919f)) (q (w 0x186e2a4861b0ce9 0x1512468c2d10b0d 0x20441e848d38426 0xf1442048118a92) (w 0x16143c8866a91ab 0xaf417847918a82 0x193e3ca864e91af 0x15123cac76f0c55))) (q (q (w 0xc941eb48d98422 0x2376292859491b7 0x141a180810801 0x238601f80c091bf) (w 0x1e7a471c4eb054d 0x17f23cfc2d504ba 0x34423a45fd8c22 0x239e275842a91cb)) (q (w 0x19222eec6790bb9 0x21943e046498cf2 0x8542a248e988fe 0x187633c861c91d7) (w 0x186a476c59d0b29 0x16d41e848ef877a 0x23c62d185948b6b 0x23ce25187ff0931))))))) (q (q (q (q (q (q (w 0x171a47ac31506e5 0x35c21445c78d02 0x11f423f870c91ef 0x23e608284008e1b) (w 0x23ee17784650b31 0x16d247ec40307c5 0xefc44148ff864a 0x240617485969107)) (q (w 0x1dc247fc13311fd 0xd342394771890a 0x19a633485409207 0x20be19283bf105d) (w 0x96410082cb046d 0x20c623e8830920b 0x16a483c2af0db9 0x2426117822b01c2))) (q (q (w 0x62485c10905ed 0x692486c439086e 0x1f3c329490f83ce 0x18fc472856a8ca7) (w 0x223c1f847cf8d16 0xbca447c33b0a92 0x1e1a179c2f5003a 0x6217ac1050212)) (q (w 0x108c0e580d70b56 0x10bc2be8911884a 0x54009850e9227 0x245e0af8254922b) (w 0x246610082db0515 0x143248dc1590499 0x1d52285c50b002e 0x1436153829f01ae)))) (q (q (q (w 0x1ba23aac47d0949 0x116c2cd491d878a 0x24860d0829e923f 0x166a491c5150b09) (w 0x6ec14f49258a4a 0x24a64068568924f 0x24ae096812b053d 0xa7a496c53f1115)) (q (w 0x16a4000492f833e 0x11541e283ea8b53 0x4431c85c29263 0x24ce22985888b87) (w 0x75c11b493585c2 0x11042cc493783b2 0x24ee0df81a49273 0xa7a2e3c5c70035))) (q (q (w 0xf14373493d8332 0x250608182a0927f 0x10a232dc6890cb5 0x1ee42a644e589ca) (w 0x1976332865c8f73 0xdb4245852709d9 0x250e10a891a8ccb 0x6924a2c1b903f1)) (q (w 0x130a4a3c13d0282 0x8e40a2853f108e 0xe1447a4847847a 0x1f1610787c491eb) (w 0x21a248bc217122d 0x11f44794869807e 0x16b62d6800091e7 0x42000c5af0001))))) (q (q (q (q (w 0x171400845af8b82 0x17062e6801a8023 0x82a00dc5cf0035 0x184c188420b8be2) (w 0x171633685408623 0x15022e6c66b0a81 0x190c31645418cde 0x17c632186368b9f)) (q (w 0x18122f0c6110bc1 0x1a5431846058c22 0x180634486008c23 0xc42309c6890c65) (w 0x1a2433443118d12 0x173633c85cc8c5b 0x185a2eac6810ba9 0x19c42ec46178d06))) (q (q (w 0x16b633885ac8bb3 0x16ba000c6610001 0x19842e045af8cc2 0x6e31c801a8b83) (w 0x2512008c6070021 0x6fc27a41db83b6 0xdbc18f460789da 0x106c19583e08c63)) (q (w 0x50a319c36f06d2 0x18de117822d038e 0x181c00c463980a2 0x2072321c41b0862) (w 0x9c435686cf0232 0x1442330c25704fa 0x302334c4ed0c0e 0x84c31c466b802a)))) (q (q (q (w 0xca433446398006 0x1f4127466d862a 0x190e21686428cdf 0x19c61f280e307c1) (w 0x19e6338843d07c1 0x1a0613282590d41 0x1a0435a825b0d3d 0x8cc10881428d03)) (q (w 0x4a41154683845a 0x12f2344c2110a8a 0x41c0414695891a 0x25162488544903b) (w 0x119e235801f08cd 0x11ba235c49311b1 0xebc29d8949803a 0x14ec25883fe9297))) (q (q (w 0xebc236801d020e 0xb6c2c4494d88ce 0x254627c8716929f 0x1b0a4a9c47f0931) (w 0x13e424c4955900e 0x254c38e49578e1a 0x256e08180c092b3 0x25664ac84f90e39)) (q (w 0x25544aec2d10b11 0x216e242885a92ab 0x68a4afc107010d 0xe9c4b0c4f50c0e) (w 0x57426249638042 0x259e27c86cc92cb 0x98e13182610d3d 0x98c35a826b0d41)))))) (q (q (q (q (q (w 0x9ae03083f084c7 0x1b7435ac2cb0515 0x14360d0850c92d3 0x25ae004831b07fd) (w 0x25b623184650045 0x8da4b7c19309e1 0x110c38549718402 0x113437b49738e06)) (q (w 0x25ce4b98975888e 0xfb24bbc79b12b9 0xc9c1e84979878a 0x253c316869692f7) (w 0x17662ec85ca929f 0x3ac01580cb0159 0x25fe16586d292fb 0x1582055c0ab0e9d))) (q (q (w 0x260e204898184ee 0x93a4c2c08d08e9 0xb7418249878a86 0x222c367498985be) (w 0x26361d683469317 0x1e4624285150f21 0xa224c7c2db0471 0x62e30186350316)) (q (w 0x93a31ac14910b5 0xed4239499180ee 0x26561e5862c9327 0x1dc1fe49978912) (w 0x15724cdc4051333 0x4432f499d8806 0xf342d640118a0a 0x110402e87868a0b)))) (q (q (q (w 0xf041e187528cbf 0xc9430e83d0933f 0x6418a88f69343 0x10bc1f3838f0656) (w 0xdc4ad48f78396 0x38400c85ab0852 0x15e40e5891311ee 0x23d247bc42f0afa)) (q (w 0x1d1c2bd4913874e 0x15f448885789347 0xd5600583549223 0x1a7a4d2c11708e9) (w 0xef41f649a780c2 0xf0424485cc9353 0x26ae192849e8913 0x11ca4d6c48b09dd))) (q (q (w 0x17640344397872e 0x8a49bc239126e 0x101c4c049af868a 0x26ce1de87029363) (w 0x16243d6c05d0f59 0x26d62fa86970472 0x26a24dbc12b0345 0x120c24049b9889a)) (q (w 0xe5e22883968903 0x16f24ddc4071331 0x179c05749bd8bc6 0xf2401583ec937f) (w 0x27062a184be8057 0x1a3c4e1c64108e9 0x271e2048560938b 0x21b24e4c80d0b11))))) (q (q (q (q (w 0x1edc3e049cb855e 0xac41bf8304939b 0x15ac2b38473072e 0x273e2c482dd05be) (w 0x182a4c7c201131d 0x58426249d18c02 0x2756081842893a7 0x105240ac1451029)) (q (w 0x124c2a249d78152 0x15124edc21713b3 0x11ec25249dd8432 0x27564ea842293bf) (w 0x10a24f0c3130655 0x15cc21149e392b6 0x1dc20388b293cb 0x279e1de83ea9167))) (q (q (w 0xf8a4f4c3c707d5 0x10141f149eb885e 0x27be012806893db 0xcaa4f4c33513d1) (w 0x27ce18a89f1870a 0xc2a4fac14912e1 0x15aa4fbc2650232 0x14f41f549f98566)) (q (w 0x18a419d89fb8946 0x16dc2a049fd913e 0x1816302869093ff 0x280634286110825) (w 0xf82501c3bf0829 0xeac3fc4a058642 0x150c4b04a0787fe 0x56413a818292c3)))) (q (q (q (w 0xf1c19a83ee9413 0xf1e2478008866b 0x3fc0404a0b891a 0x118c297859a941b) (w 0x284620183fa941f 0x20a509c2710499 0xb9c14f4a1585de 0xd41728082942f)) (q (w 0x2866138878f049a 0x281623d8a050931 0x1f2415281e51275 0xa840de82a69437) (w 0x287e31685f4943b 0x1262135c44b04d5 0x62225c68b0c92 0x15e415f82c1071e))) (q (q (w 0x288647b842f0afa 0x243400c838f0af1 0x1e2a511c2bf0582 0x15ec2bc82c3058a) (w 0xb0c16280188f17 0x244180823c944b 0x17b42f085fd02de 0x2c2f4862b0c5e)) (q (w 0x5be0a480610676 0x8b2180c7950951 0x3f408d45e980ae 0x17b608082f081fb) (w 0x19523cac3a70851 0x43423a4655890a 0x289e3338684821b 0x28a634786411121)))))))) (q (q (q (q (q (q (q (w 0x11d2515c5250b2d 0x9fc2b04a2d8ff6 0x1d408d4a2f880e 0x4e2518c0a50142) (w 0x1f344354139933e 0x21ae08c83070c1a 0x28ce08481030545 0x1e8c316849707a1)) (q (w 0xf9a24bc7b70ace 0x67c2774a35885e 0x28e61578568946f 0x19ca499c2df1265) (w 0x1941f64a3b8cce 0x1cd623f8734947b 0x15aa11dc5fd0475 0x28fe15488199032))) (q (q (w 0xa82520c5010acd 0x162420a82c9014e 0x17c11c4a43888e 0x146c2e342e185c2) (w 0x291e0b184c4948b 0x222524c4c70ac5 0xba41534a4b81f2 0x7b417c4a4d833e)) (q (w 0xe761ce84a2949f 0x130a528c19f054d 0x1a644044a5382ae 0x295e1df83d294ab) (w 0x8c23dac7b50c15 0x18a44234a59857a 0x48411b48478bee 0x8141e1862c94b7)))) (q (q (q (w 0x297e0f4816494bb 0x7e2530c2e70b35 0x92c2004a6383be 0x3b4077858894cb) (w 0x14ac22f859a81db 0x299e1d784ec81df 0x131c5044a698846 0xf1422183ec9413)) (q (w 0x29b622a858894d7 0xfb2537c2e70b2d 0x14542c34a7188aa 0x29c61e28a7094e7) (w 0x15aa53ac07f04a9 0x110c4204a77856e 0x110c1f54a79878a 0x3fc0414a7b878a))) (q (q (w 0x122c2948a3694fb 0x29fe03f824e946f 0x2a0609b81350e9d 0x8b4118827b0285) (w 0x122c29284c49507 0x2a1e0a1822a950b 0x68a544c0d90185 0x35c0604a8b8376)) (q (w 0x21ae134886a951b 0xdc2547c1c303f1 0x28ec2a44a91870a 0x2a4e22a85849477) (w 0xcaa54ac05907c5 0x3641514a97871e 0x27d436b4a9981ca 0x18435449f58df2))))) (q (q (q (q (w 0x27d411b82390292 0x166440e82549537 0x2a7e0828082953b 0x30a3cac7950849) (w 0xc12550c05100b2 0x11cc23a83b301a2 0x140419140d19326 0x2a8e0ab84be8647)) (q (w 0x2a963a382c50af9 0x17a2553c5e70159 0xf2c2824aa9841e 0xe4407280188797) (w 0x2aae20183e08a0b 0x2ab622e80bb0849 0x1e363c6880113f5 0x224fdc4c70f41))) (q (q (w 0x2ac610d8aaf843a 0x62559c1cb0031 0x8ac15dc2b90576 0x3845594ab5841e) (w 0x13ca559c22f0456 0x1402d4ab78342 0x94452f824e9573 0x27c639989f09577)) (q (w 0x1b0a462c2bd1189 0x15c1f14abd855e 0x2b061de8840957f 0x1512105c0010415) (w 0xc5c54b403d807a 0x2b1613d84cc9587 0xf4a563c3170655 0x2fc2144ac98a7e)))) (q (q (q (w 0x212e099884a9597 0xff2566c1190fb1 0x11342d94acf88da 0x2b4e02883e695a3) (w 0x103256ac0570819 0x13e424d4ad7809a 0x2b6e05f82a495b3 0x1dce2a487730939)) (q (w 0x11d256ec31b0691 0xd44844adf821e 0xb645224ae1845e 0xdbc2114ae385ae) (w 0x1d9616a876495cb 0xb5e16b85210b0d 0x2102573c25d0479 0x2952574c3c508aa))) (q (q (w 0xc641a44a558c52 0x2bb6223880695d7 0x11f40a486530949 0x4940a1465385aa) (w 0x213c425849a95df 0x284a425c4f908fe 0xb642c4484f841a 0x93a579c45315e3)) (q (w 0x6bc0fa4af584de 0x2bde1bf8478835f 0x6c60d881b70619 0x1d5257cc13310ed) (w 0x756290858703aa 0x1d7257dc2c91425 0xaa43f04afd841e 0x2c06106875c95ff)))))) (q (q (q (q (q (w 0x2c0e00181251211 0x217a582c4cd0abd 0x544126485f8596 0x2c2602b8230960f) (w 0x15fa585c0430465 0x49c0a14b0d857a 0x20e623e8838961f 0x58a11dc23b0cb1)) (q (w 0x9e41174659825a 0x11443f94b1180ae 0x2b840018aba9627 0x94258ac20d1212) (w 0x2c5e106807704de 0x2c6610a82e70499 0x188a088c1110b91 0xec53e45c98bc2))) (q (q (w 0x2c6e29284ee94fb 0x2a2a506c03b1419 0xe945754a8b824e 0x26de0f189b695d7) (w 0x2ada50bc215142d 0x123c4b24ab78926 0x219e242886692cb 0x19b24b1c3af12c5)) (q (w 0x85450c466d862e 0x5be12c816e9433 0x14ce29980210a69 0x19ba29ac0d50031) (w 0x134c4ab466f8432 0x1d9612d876492af 0x1e1258ec1eb0045 0x77c0c24b1f820a)))) (q (q (q (w 0x2c8e0f685369643 0x1652592c52d0b2d 0x2c92593c4630a56 0x4ac0b24b2585da) (w 0x932594c275054e 0xe3421f4b2b82aa 0x20a4215842301b2 0xe841c183b6965b)) (q (w 0x3641c5843e8707 0xe0e1c1842b0846 0x272a1d0c47d0931 0x3021dbc25b0596) (w 0x4c21f4b2f8076 0x108c06c80c09663 0x4141784b338856 0x289e5138566966b))) (q (q (w 0x20c259bc38706e5 0xdbc1a34b39877a 0x194e28a86529677 0x28e459ec80d12b9) (w 0x23ce28a88f2967f 0x11fc41b4b418676 0x2d164068a389687 0x62426d4b4791a2)) (q (w 0x1b603680089693 0x221a514ca290acd 0x19d25a5c68b0c3a 0x40421249cd939a) (w 0x2d3e05b82a4969b 0x2cba5a6c1091699 0xefc30d4b2f81fe 0x2d46298859a8c37))))) (q (q (q (q (w 0x9525a9c0050105 0x131c25f4b5580fa 0xe9418c837096af 0x2a96552857896b3) (w 0x10d45adca251345 0x7940d14b5d8866 0x2d7e27684f10926 0x13cc27681e70345)) (q (w 0x2d8e216842896c3 0x1e3c13880350c6d 0x58a5b2c2190006 0x130434a8b6783d6) (w 0x4244a04b698a86 0x2dae01a80809283 0x3645974b6d87fa 0x10ac3cb842316df))) (q (q (w 0x12fa5b9c3a916e3 0x2c7e12884c1163e 0x643ac83650845 0x2dde3a384ee96eb) (w 0x2de60e581c90465 0x71c5bdc0e5058d 0x9744e6854a96fb 0x2dfe1fc895e939b)) (q (w 0xf9a5c0c2d50e45 0x9525c1c38f0722 0x20e25c2c597163a 0x11840114b8789f2) (w 0x8c25c5c45f1713 0x28942bd8b8d8392 0x2b6623f8ad8971f 0x15c5c8c0df07c5)))) (q (q (q (w 0x2e5620283e49727 0x2e5e218842d0031 0x1f342a8895d0da5 0x2e66342879b0d16) (w 0xa7c544c1011511 0x65414f4b9b854a 0x30c00c8101057e 0x8ac4568230973b)) (q (w 0x2e7e1ac8304915b 0xb045d0c2bf0031 0xa9408080c29747 0x2e9e2988596974b) (w 0x13020cec19d0045 0x8aa4c6c4bf131a 0x16cc42d4ba9827a 0xac43a745b38a2a))) (q (q (w 0xa3410382090566 0xbb45a842b1851e 0x15e421b8a249757 0x9743504bad8af6) (w 0xafc49e46a184d2 0x2ebe266864a927b 0x108c05b83690031 0x190417f4bb1884a)) (q (w 0x1a1434787cd0f36 0x1f7a17fc44d0d16 0x113417d83030fb2 0x190445787de85f7) (w 0x1534339867d0f36 0x113417f856b05f6 0xbfe0ac825085f7 0x1002181c51d1489))))))) (q (q (q (q (q (q (w 0x14c401147d992da 0xbb412647df8a5e 0x50a522c161115f 0x2ece484805b0026) (w 0x2caa5dac48d0011 0x166a5dbc20d04da 0x7040fc4bb98a56 0x16a5ddc1850306)) (q (w 0x1ed44e54bbd81c6 0x168c2cc47b5855e 0x1ae012806a9397 0x2efe106826d1235) (w 0x10025a4cb49053d 0x12ee232807f0976 0x1df25e0c07d0801 0x1aca5e1c3af0212))) (q (q (w 0x2f1e2208bc58cee 0x282a516ca2d07a5 0xd0c2624bc980fa 0x2f3658e84c09797) (w 0x2253ac2ef14e9 0x1f7c5058bcf9796 0x8a5e8ca7516aa 0x1f7a5e9cbc108c6)) (q (w 0xd0c00447df80fe 0x8c19f87d897ab 0x2f042328bd297af 0x24ee098893a97a7) (w 0x2f661f3809707c1 0x2f6e4b6815504a5 0xbb45eec2ef0045 0x178e2f180ac97bf)))) (q (q (q (w 0x2d52302c6050515 0x2f8610c802302c2 0x9545e883f912c9 0x85c5e74bd182c2) (w 0x2f840b08bd10a86 0x6925e7c46508c6 0x8541538941037a 0x85c0044bd18206)) (q (w 0x282c2624be18432 0x2f9606b80c497c7 0x130a054c0a90155 0x15c5ca40ab89a2) (w 0x2fa60a0823297cf 0xf8c1c6890d144a 0x2fae2028be700ae 0x10025f6c405157d))) (q (q (w 0x150c117407b80f6 0x2fc6104866697df 0x221c1e883bf0ded 0x1e5447a842897e7) (w 0x29661078a5897eb 0x43c23a80f50121 0x43e327875481eb 0x22607f803b0111)) (q (w 0x193e08280ff054d 0x15125a7c2bb169d 0x2fe62648bf7891e 0x108c2a28361158d) (w 0x1dca5fdc45f0436 0x9e402d4bfd88fe 0x15e25ffc22b0462 0x1c1964c018b42))))) (q (q (q (q (w 0x301622686fe9807 0x1c3a603c3610655 0x16cc38b4c098676 0x1952605c7230e1e) (w 0x1c3c38b8c090a2a 0x303637e86558e46 0x303e391844d0df9 0x108a608c44d0df1)) (q (w 0x23ca609c007180e 0x1c3c38b86fd1812 0x8aa479c9510e46 0x9ec5d44c1584f6) (w 0x305e47987209753 0x304c22c83a7156e 0xa4c2bf8bfb0642 0x2fee10d8bf70f2a))) (q (q (w 0x204639388110de9 0x301e0038c070e85 0x1c9453987ef12ad 0x109a3f7c7190e22) (w 0xef437e4c1388be 0x129260dc6ef1833 0x4b42a24c1d890a 0x254424c412d898a)) (q (w 0x30260fc6470e42 0x8417b4c2181aa 0x301c612c01f1847 0x4042134bfb97f6) (w 0x152c39344278212 0x1d9c3cd867b0b12 0x1fbc3934c078c8a 0x7b40f284ee8fdf)))) (q (q (q (w 0x30a66078588984f 0x152a31ac8a10c69 0x25443904c2b8d42 0xba41758022985b) (w 0x30400a832a985f 0x74003800317ea 0x30ce2498c269863 0xfcc1a34c319862)) (q (w 0x2d346188022986b 0x1e746154c3197f6 0x30de10d8bf68f3b 0x1f1c4ac4c399862) (w 0x1a846158c070ce6 0x301c3ce8728980f 0x2aa413c84ce8f3b 0xc8461c87ef0f3a))) (q (q (w 0x8c17182e90592 0x23d42118441169a 0x2fd4149857f17f6 0x13323cecc311806) (w 0x86c3ce8bf71752 0x30cc6188bf50526 0x1e765fd8b4d0046 0x1fbe00a8017058d)) (q (w 0x19aa5fdc4410d25 0x19ae1968331000a 0x15a24acc9590e51 0x307c33a4c0392a2) (w 0xc5c2a24c078a92 0x19ae3358428983f 0x3082618c01d1052 0x2a342bf4c21806e)))))) (q (q (q (q (q (w 0x20a43a180229867 0x30c4414842705ee 0x307e60f8008884f 0xc5c21482990a89) (w 0x109e2138829065a 0x108a523c4c7148d 0x9e41164c3193e6 0x2ac19587ef1873)) (q (w 0xf8c43484ad081a 0x18da61dc03f11a6 0xf8c434855b098e 0x30ee004803f1876) (w 0x254438b88e90dbd 0x1c8411988e98266 0x35c26483e30ab6 0xc4c18b80c1098a))) (q (q (w 0x4046108c3b000a 0x117c2c9845b0fae 0x1e745fa81011862 0xc4c1a34c3b884e) (w 0x8447a8422987b 0x2fd461083e2987f 0xfd43ed80aa9883 0x1f4a055cc4107e6)) (q (w 0x2ae2cf80ab0806 0x133420182750ac1 0x167c23780ab0992 0x7b40f48c3f0042) (w 0x109c5a682f705e6 0xcfc00440ab9876 0x8a61fc07d1877 0x13e45a04c4188b2)))) (q (q (q (w 0x1c6439286ff0e22 0x310e106822e9683 0x1aba5e3cbc70e4d 0x1f342dc855310da) (w 0x2f1c2c486990d3a 0x11bc202825104ae 0xbdc179802103d2 0x27cc21184410b22)) (q (w 0x3045978555007e 0xaa461080d713d6 0x2ac2bf8bf50af2 0x2ae2138b4d0592) (w 0x2fd405f8299183d 0xbc2055c0ab0f3a 0x2b8412844278042 0x27d435c479d841a))) (q (q (w 0x30fc1fd486d8d8e 0x101c50649f587fa 0xa225e3c40107f6 0x84c4584c1f89ae) (w 0x8c1d38aca9163 0x22864508a72987f 0x31160f6896f16bd 0x27c605581ed13e2)) (q (w 0x2d344f887450045 0x2b1c5b04c478156 0x2d3462382f69893 0xa6c21449f193e2) (w 0xebc0114c4789e2 0x27cc5e18c469897 0x2ae4f88c310156 0x3024f8c2bb0461))))) (q (q (q (q (w 0x20da623c0d90202 0x1c3441b4c4d985a 0x311e623842a906f 0x221c37f4c4f800a) (w 0xbca378c5490de2 0x308c23742498492 0x308e1c6833085e7 0x23d42154c518156)) (q (w 0x1c7a629c01f0202 0xe341954c07980e 0x311a62bc0ab18ab 0x2ac62b8005062a) (w 0x11ec262870c98b3 0x206e40d895298b7 0xcac18b84c51589 0x1f5c62d8c070ac2))) (q (q (w 0x164c22d845f187a 0xc8462c81090b22 0x314421783d9071a 0x20dc3904c5b8156) (w 0x313c62b4837985a 0x313e055802111ea 0x313c62d8c5305ed 0x2b1c1248544989f)) (q (w 0x31441ec83ff18b6 0xbcc055838d13c2 0x92662d8c4f0212 0x22179c0410011) (w 0x31464698c4f88d6 0x40400482190081 0x312c3994c53820a 0x42420d8c4518ae)))) (q (q (q (w 0x2ae055824918b2 0x310a124c26f1885 0x3941184c4584da 0x9bc02d4c4b81c6) (w 0x2262cc2310456 0x311a62dc2110426 0x16a623c00506de 0x8ac1198c5d8426)) (q (w 0x218e43186d698bf 0x27c2630c1050045 0x116c1fd49f1841e 0x150c24982f298c7) (w 0x319e22686fa98cb 0x8a634c19909e5 0x31b61748c6b88be 0x2322620cc411421))) (q (q (w 0x2ac62b8c6f862e 0x1c3c28a87168157 0x15ac41e890698af 0x31ce44688d298e3) (w 0x1b7263ac42f1045 0xe3421146dd85a2 0x254a63bc9f30656 0x20f24b3c6cd12ce)) (q (w 0x1c7439489590e6e 0x18e452580a08e6f 0x58412a4959814a 0x31e60818c209497) (w 0x8c263dcbf513d6 0x31e42144c7d9842 0x124c0044c7f8846 0x32061ff854500fa))))))))) (q (q (q (q (q (q (q (q (w 0x13ca641c149021d 0x13ba642c493032e 0x1b0a643c493033a 0x168c2cb46c385aa) (w 0xf8c2308c209913 0x22645cc3117ea 0x31e41f14c8d8422 0x2fda647cc3117ea)) (q (w 0x11ec4694c918422 0x132c6488c070012 0x5e411844cb8642 0x8aa0bcc7ef045a) (w 0x23840bc4c938282 0x40c1ee832b002a 0xcb46188bf5191e 0x13120bcc4cb18aa))) (q (q (w 0x2d82265c53102ae 0x5c27989d5033a 0x1994411832f1052 0x78c011419d8916) (w 0x11842c68a8509de 0xcbe24586651456 0x2492414c48b18a1 0x40c011432f865e)) (q (w 0x31dc2768b630a52 0x122c0ce89f30656 0x2ec004419d8cca 0x1b8c468872896c7) (w 0x325e6438008992b 0x68a64cc52d12dd 0x13220d1c4f10042 0x13ca0bcc179033a)))) (q (q (q (w 0x2fba64dc4ed03ce 0x69c13c81ef02ee 0x2fe42a28157002e 0x2384011832b09a2) (w 0x15e406b840d0b1a 0x31fc196857f13d6 0x117c22d88f50852 0x5e463a8c310156)) (q (w 0x5e463a8c0082ef 0x18da0bbc4c902ee 0x6740bb41a78502 0x67601a800882ef) (w 0x6720bbc1770991 0x28942bf4bef8926 0x7c47a836917f3 0x5e463a817713aa))) (q (q (w 0x8c4b2800882ef 0x3006100862c82f3 0x1b3a63ac2cb0d89 0xb2c4364c9d8596) (w 0x23d2436c6d70d8e 0x327e212842908be 0x8aa4e6c9cd0da5 0x1b5a650c20d04da)) (q (w 0xdb453346d7889a 0x29a61b68a6894cf 0x1bd2431c8d110c5 0x3fc20049b39366) (w 0x301660287269947 0x204236dc2d10db5 0x25fc37248119366 0x329601d800892ff))))) (q (q (q (q (w 0x1c9c37289cd0e51 0x1b7428a86da939b 0x221c37646db8b12 0x1e643e846dd8df6) (w 0x1f0436f46ed8a2a 0x32a66388720994f 0x318c48f83ad0691 0x24160a489049957)) (q (w 0x20363e0880d11a1 0x238259ecb3d0f81 0x16a470c42913aa 0x32b6118822b04fa) (w 0x18da657c3bd0b69 0x310c658c5450252 0x8b2659c20d04e2 0x1fbc13d88e118fe))) (q (q (w 0xcac2668015071a 0x165a65ac17713e6 0x208c2bc4cb78aaa 0x208e0bb859d11ee) (w 0x15141f184ab196d 0x541c688e118fe 0x32d44f9832b065a 0x208e0bb80ab1046)) (q (w 0x2fd447a801f1841 0x302437e4cb598fe 0x32e60b0824c996f 0x21a265dcc7f07c5) (w 0x256c23780030346 0x108c21489d51296 0x5c1c68cbb0806 0x208c4f9832b002a)))) (q (q (q (w 0x25220d1c177065a 0x2fdc31b49498042 0x131c65d83dd0ab6 0xcac00a838d11c2) (w 0x5dc19681a313e6 0x13b464d853a82ef 0x1bec32986c68347 0xc12329c6f90d72)) (q (w 0x21844ab4cbd83aa 0x152424286ec90c3 0x1ca438987010e36 0x30dc00446ed8e4a) (w 0x27cc56584c90e27 0x1a34601471b82ee 0x30b41548a050ece 0x2adc098829f0e42))) (q (q (w 0x15140048b0d041e 0x27cc1f18051041e 0x255e0bb832d0156 0x22502cbf70011) (w 0x8bc2a28acb0252 0x255c1ee855b13e6 0xcb40bb820f0e36 0xaec49389f08e37)) (q (w 0x1c6c1c683df172e 0x5dc055820f065a 0x1c6e0d082a6865b 0x1b3a365c2d50d95) (w 0xebc26249279702 0x8742a249578756 0x2e0615f857e956f 0x1b3265fc0bd054d)))))) (q (q (q (q (q (w 0x218439246cd85aa 0x315c2c24cc18e32 0x1c6e10d871a9987 0x238a490c21b1241) (w 0x13ca471c5430842 0x326c0114cc5853a 0x255a534c9d514d2 0x974395495782c6)) (q (w 0x331e49385888e57 0xcb2664c2bb053d 0x132c2684c6f98de 0x15fc1948ba09997) (w 0x78c0f384c49743 0x1b6e36d8584999b 0x1edc2b48953120d 0x1c7c2a486750c8e))) (q (q (w 0x29a41908721185a 0xcb418a8c6f062e 0x5cc0ba8232999f 0x10a44ea8c3282eb) (w 0xc540028c6f199e 0x2a3463e4c33865a 0x278e00a89e298fb 0x1924616870d0931)) (q (w 0x1c8c1908cc30d32 0xc5c1898007148e 0x1a0c2638836999f 0x256c546855b0026) (w 0x10a44ea8c7f191e 0xebc29c4cd18642 0xc540028cd099a7 0x116422e802299a3)))) (q (q (q (w 0x18744a986dc99ab 0xaa42b4868b0c92 0x5c106814318b2 0x1c846168331002a) (w 0x1c0028ccf0642 0x1b7426388f28dbb 0x334c6688cd50e42 0x19aa36ec4410642)) (q (w 0x30cc36e8cd1003a 0xcb418a831714d2 0x23a40be466b98de 0x2c740f084cd0e42) (w 0x156c0068597174e 0xcc464584090aaa 0x256c00a846108be 0x117c2308023193e))) (q (q (w 0x140558c6f0cd6 0xc5418b8a691866 0xa54546466b865a 0x15fc21489d50a8a) (w 0x2a340098a828dbb 0x108a474c0c11842 0xc5418b86dd0cd6 0xa9a335c32d000a)) (q (w 0x1bfa36ec21b032a 0x1ea434c871113fa 0x2e643e046ff92aa 0x1bfe37f87270dca) (w 0x1c4639287a90e51 0x273412b87a90e3d 0x6ec4a2820d0466 0x2e5c2178199037a))))) (q (q (q (q (w 0x144c3a8844107be 0x299c01184610e66 0x19ac20d83171936 0x1f343784727865a) (w 0x20442c286990c3a 0x8c39384610882 0x299c64d851319aa 0x19ac20d83210e66)) (q (w 0x2872378c32d062e 0x20cc38f4727841e 0x2e2a394cc2d0e42 0x19dc35847a98996) (w 0x23ce21787289023 0xe3419886f10cd6 0xafc3bb46f18cd6 0x1b745578a1c8eef))) (q (q (w 0x6640bb46dd82ee 0x19ac20d873309e2 0x107405586dc93fb 0x27f460b46dd8cd6) (w 0x19ac5cb83211296 0x1c8459e86de9297 0x1d440cc89fd8e46 0x19ac5cb86dd0882)) (q (w 0x334c6598a4694cf 0xc5c4a584c714ce 0xf7c5cb86dd000e 0x19ac1c689e10de2) (w 0x19ac1c683311292 0x252e21783308dbb 0x1b76335838d0dba 0x30b4386844b1951)))) (q (q (q (w 0xc8439380231932 0x117c055841d0836 0x1b743358b9708c2 0x1c9e2b387208897) (w 0x1c5a533c7670d1a 0x30b45338a6992a6 0x2ac190844b065e 0xcc436e845f187a)) (q (w 0x1e2a197c66b071a 0x1bc436e832f0b3a 0x90413e8080865f 0x142a2859f0ac2) (w 0x27841958ac707fe 0xcbc22e845b071a 0x19ac21783d90de2 0x1b3c0a48c0a8483))) (q (q (w 0x19aa197c6bd0e1e 0x906120844b9846 0x1c4236ec1bd09e5 0xabc37246f18dfe) (w 0x1e6c64a88630ad6 0x30ac33a86730f6e 0x95c13c86f1180a 0x6f40dd8c450466)) (q (w 0x1ccc3a88c690a26 0x27c2378c317062a 0x1edc63887730266 0x1bb45a085490cea) (w 0x133c378870d0e6e 0xf7c1c68321065a 0xcb6335842f172e 0xe3419689e107f5))))))) (q (q (q (q (q (q (w 0xcb633583d90482 0x2ac196842f1395 0x3322196c66b0482 0x133e4f8820f0376) (w 0xe345cb83df0156 0x68c41b46ed8cd6 0xc5c21580c1003e 0x1bb40bb8005062a)) (q (w 0x19ac21784310642 0x50411746f18482 0x2e5c1ef84ce8dff 0x6f40dd82328e23) (w 0x7c00e85370ea2 0x1418a842b0182 0x166c2ab86ed1046 0x2e5c19686f10b32))) (q (q (w 0x19ac055843107be 0x83c656432d8482 0x52460e46ed8576 0x1ae437c86fb0d8e) (w 0x1bc6168897e8d73 0x2cb237cca2518b1 0xcb422547378482 0x2ac3888736865b)) (q (w 0x1c7a225c66b071a 0x218c34c87cd0a92 0x144c2688bbf139a 0x3043d587290e66) (w 0xc5421580d9165e 0x27842258177000a 0x904335838d0156 0x10bc6114177865a)))) (q (q (q (w 0x10aa0bbc66b02ee 0x5da225c023017a 0x252c05582411396 0x27f20bbc66b071a) (w 0x2784508842f181e 0xe34198824118de 0x25a2388c1770cd6 0x4cc0e682a908fe)) (q (w 0x19242ff8967093e 0x31c4626868b0d0a 0x94c0fd8721185a 0x166c0d485570966) (w 0x7438889250b32 0x7fc6378b2f0182 0xc842158545014e 0x131c56389f30156))) (q (q (w 0xcc42178b970862 0xcac00380050482 0x19ac1c6832d02ee 0xa940f281a48157) (w 0x5c59841778f92 0x7361b580228353 0x2e5a0fdc36b0011 0x14842e34241943a)) (q (w 0xf8456a83e6893f 0x19ae57584008967 0x10fa388cc27125d 0x10ac5cb80e5070e) (w 0x2fc3b48a1d0542 0x2dc1b280188e6f 0xf9a3b9c4250846 0x87456d478b972e))))) (q (q (q (q (w 0x30445398c668f9b 0x8a411c79b0f8e 0x1d0a41bc2e505c6 0x30fc3b441fb83f6) (w 0x252e5cb8424925f 0x1092089c1130609 0x1643c54967816a 0x2736037800892d3)) (q (w 0x1d0636f87410d9d 0x27f613382690d3d 0x212a533c05d0121 0x1622557c6470f6e) (w 0x126256ac58515c6 0x2c3a193c3270a02 0x229c1964adb8376 0x1d645d8432d8642))) (q (q (w 0x29063db8a40914f 0x2b8e33a87b714ed 0x114c39d8a770b7d 0x12443184a7788a2) (w 0x26264fc89888c63 0xc9a587cb971761 0x1cda598c501106a 0x86c2864b3d843a)) (q (w 0x67c011450d8926 0x1cdc3df82a708ba 0x6239bc0bf043a 0x181a5a0c20f169e) (w 0x2c2a5a7c49106de 0x33c4df4b0b8266 0x148414782890b82 0x48409187550b06)))) (q (q (q (w 0x148629f83c30272 0xae40a0820f0455 0x16f424f8586937f 0x114422989f91312) (w 0xac40798520893f 0x48c3aa8583073e 0xf4409c83c10242 0x227c30080f38f12)) (q (w 0x1a6434b86490c3a 0x3ca158c32508fa 0x192430e889f0bfe 0xac424f868b0d0a) (w 0x11f459888390a06 0x3b423a40f3864a 0xe7e10b8b068563 0x2ada008c1b50021))) (q (q (w 0xc02d449f911a 0x160e0c8829e8a43 0xa823aac0ab0725 0x86c152498983ca) (w 0x2ade1b482ba93f3 0x1d4a583c3330fc9 0x1d4e2de899f17e2 0x2e6606d80dd0459)) (q (w 0x2e5a5d8c9bf172d 0x181c5874bf196f2 0x12540948908980b 0x9b41fd888d0636) (w 0x2d7455249098a8a 0x30e4029874696bb 0x234436b4c0b8afe 0x30460a08c5e8daf)))))) (q (q (q (q (q (w 0x139605b84e51681 0x2ddc27983a90a75 0x14ee28481db03ee 0x70e0e381c302f9) (w 0x225a0c36f0011 0x2e8c2bd4c17817e 0x6643e64c338866 0x10d43ab857c987f)) (q (w 0x31fc1f34c598e8e 0x28941c7838918bf 0x10bc2be8579057a 0x31be038800898cf) (w 0x2512645c45b0b29 0x4c4b44c95843e 0x2fc47387cc92d3 0x32a661083e691cf))) (q (q (w 0x3326174850d0011 0x10aa667c6770d55 0x116c08281010cd6 0x335e176859699a3) (w 0x12a252dca5b0271 0x10741204cd98e7a 0x336e61884b28483 0xa2406681230ea5)) (q (w 0x140c29f83c10516 0x1e2441c83d107ae 0x1a142ff861d064a 0x15ac3458649064e) (w 0x113c39e4cdd88fa 0xdb460243c98792 0x32a66548424980b 0x10941f381011841)))) (q (q (q (w 0x33861c3842a99bf 0x338e1758b3d0011 0x17e648285f910a9 0x32a2672c3910845) (w 0x4042cd4c319862 0x306c60086ce99cf 0x19d43db8ca69803 0x3ec08280a299d3)) (q (w 0x33b6674854899d7 0x181a677c36d0cd1 0xeb45b94cf186da 0x10ac6428b6296e7) (w 0x33ce0e58230990b 0x33d600f801d0a6d 0xeb41d4831f0011 0x1d4e0c7875299ef))) (q (q (w 0x15dc67cc1411941 0x35c00c4cfb8eb2 0x3042154cfd838e 0xdae00f800506d6) (w 0x109a67fc2ed0b35 0x24542bf4427803e 0x340e59185989a03 0x1aaa682c42f1951)) (q (w 0x241435e46ab8232 0xdca683c70f0d9e 0xb2c3024d098752 0x181610082af1472) (w 0x109209dc13b17fd 0x10aa5b1cae516c6 0x2c8a5b7c42316de 0x2ffe2ca859916e6))))) (q (q (q (q (w 0x1f42685c42f1221 0x2bac5b74d0d913e 0x202688c3fb1a1f 0x26ec58a4d13800a) (w 0x345e1928b429a2b 0x216c539814515f5 0x83441f86510d2e 0x2b4656887d095f7)) (q (w 0x343e3c38d0f1421 0x6723e8c5bb0fa1 0x32cc2a28abb0922 0x3466138846b041a) (w 0x1e9a688cd1107f9 0x8b411580430266 0x2c2c1ea47a7864a 0x199c32286190f12))) (q (q (w 0xf5619287a703fe 0x15c13e840912b1 0x2bee57d871692b3 0x1bf43778c0f0ec1) (w 0x10c6214b0b8b02 0x2d2c6534d1b8266 0x2d2e37e86ef064a 0x15be37e856f0ddd)) (q (w 0x311268ecb4b0e41 0x10ac00f81731842 0x1f457583490f1e 0x151424880091782) (w 0x347e264846b041a 0x11d40a5808d047d 0x17dc320899f07ae 0x1a6c1ea85bd0c3a)))) (q (q (q (w 0x162415482b30d32 0x2cc40798cdd0a06 0xc9441c82db0402 0x1c8c37786cf0d5a) (w 0xc9437a408d88fa 0x101c68f808c81e7 0x1b7c68e84111a22 0x1324266827b02d2)) (q (w 0xace41c86ee811b 0x1c5c3918515168d 0x23636f808d185a 0x16546688b270ef9) (w 0x34442aa859917fe 0x347404682db8992 0xf561388d14811b 0x1952046c08d0e41))) (q (q (w 0x145637e8c1b181e 0x1af436786350e81 0x50462146358e2e 0x245698051172e) (w 0x11ac68c894518ee 0x1c8a32ac20d04e2 0x195632a872115f6 0x1654592852b17b9)) (q (w 0x144004477d8b32 0x155457dc3e5133f 0x11ac4a28c770efa 0x2dbc3e1477d841a) (w 0x15141b5831d17be 0x15c0414b31841a 0x1e3c5098c4305de 0x2cc424a812f0252)))))))) (q (q (q (q (q (q (q (w 0x142c44680ab12d2 0x195416d85450efa 0x8342648271011a 0x16542138b228cab) (w 0xdac1a5477d8b32 0x1bfc5cb436b8c62 0x1bfe569821300a2 0x9ec4b4836b189e)) (q (w 0x2de2509c4c91a1e 0x108c194851107be 0x2d1e4f98c770156 0x284e264827b1426) (w 0x1c8c62b87d10df9 0x343c38687170e42 0x1324266808d1426 0x1bfc1b580088fa3))) (q (q (w 0x11ac13d82db12d2 0x4bc0e142db8992 0xdae10886890a8a 0x10ac0b3801d0181) (w 0x1514649831d0386 0x48c2d240c186d6 0xb2c30282890066 0x1b7c3678779055e)) (q (w 0x1a2c34286490bfe 0x1c843868567144e 0x2418780c103fe 0x1554396800d06d6) (w 0x5a45cb81ab0efa 0xb6c61686ff12d2 0x1f44264827b168e 0xce0468655099a)))) (q (q (q (w 0xf8466f85550b31 0x9ec3e88b470066 0xce04684c9099a 0x302436784850bf1) (w 0x1b7c37e87170d7a 0x227c68686b8811b 0x48e1c885108183 0x70e61682b30e41)) (q (w 0x2bac2498bc10011 0xace57284230a8a 0x10942118aeb178d 0x17e619286ee85b7) (w 0xcc38746558932 0x18d662b86348067 0x7245bc8c5d0455 0x108c1b485148fa3))) (q (q (w 0x306c3d38a250866 0x11f401986ef041a 0x1d640a086f88a2b 0x24444468433086a) (w 0x34442a2855516ba 0x1be610684c90066 0x1be4264827b0a29 0x303c5604515899a)) (q (w 0x1bbc60086fd0c4e 0x101c5128c108df3 0x344421984350eb2 0x132413d803305b6) (w 0x145628a870e9427 0x133423e8a130df1 0x145628a86df0e1e 0x331a37cc9ff07a1))))) (q (q (q (q (w 0x121406086990dae 0x15ea060cc570e2e 0x10cc3ac8a250392 0x1df41388b148daf) (w 0xea421186d7175e 0x2d7447685991646 0xcc26485150b3a 0x27fc650877c93ff)) (q (w 0x108c21986d7144a 0x23b45ae8b230752 0xcc264859d0b32 0xc9437c45158a2a) (w 0x2ac3a38cb493ff 0xf8c21283e101aa 0x145447b842f0aaa 0x27fa019c4c90066))) (q (q (w 0x7c17b451588fa 0x19bc1a4878f03d2 0x16c0028bc100fa 0x27fe106822d01c6) (w 0x14fc3b6c76d0459 0xed41824a1383fe 0x234415582ad03a2 0xc2c1cb84791266)) (q (w 0x183431f869910de 0x158a182c11905a2 0x27fa560c40704fe 0x35402d49ff84e2) (w 0x1fbc67e4b47806e 0x2de65a3822d045e 0x80431685f50ec9 0x236c68d86ce97ff)))) (q (q (q (w 0x1ab423e83b70f12 0x1a44324861d0b72 0x1b7c3778ca70d16 0x101c5a54c118e1e) (w 0x2d2e01985631822 0x1a442dc82af0cc1 0x1c845a586df194e 0x80412d88588cc3)) (q (w 0x2d2e138855e90b3 0x2162608c27d0ac5 0x109c2cd45f38be6 0x3346025822c98bb) (w 0x157c5ae82710ef9 0x337633080330b3a 0x18d639186350e1d 0x2d2c66e803310f6))) (q (q (w 0x2b344684cfd8066 0x1b7c62b86ad181e 0x114439e4d0d8e46 0x297423a823705c2) (w 0x464100825b0912 0x1bbc35687170d9e 0x17dc34b870d0e1e 0x234434d86410d32)) (q (w 0x1b7c39186f118ae 0x15dc66e8d0d13fe 0x284a170ccfd0cc2 0x23443c886990c3a) (w 0x1bbc60d8717181e 0x1c8c62b86df0e1e 0xb8413e880b04fa 0x33f466e80330aee)))))) (q (q (q (q (q (w 0xe2428742e18cc2 0x80450f885888a3 0x1b9435989b30da6 0x300434b44898e06) (w 0x122462b86df11a2 0x8ba244ccdd0e1a 0x2d1c18e84950252 0x83421284230a8a)) (q (w 0x1226170848904e2 0x4f43c8c31d0929 0x8346598c430a8a 0x108c5a382db04e2) (w 0xb861708489084a 0x1bf43568c0f1315 0xb4440244899836 0x1c3c36f8c1b0dfa))) (q (q (w 0x202a4c5ccdd0e46 0xb844c5880b84fa 0x337439142e18066 0x1e244828a5a93ff) (w 0x1be40d586490bee 0x1d64100825b060a 0x1c3c23e82db0d9e 0xaca182c32505a2)) (q (w 0x2d741068d1919f6 0x1bbc18286ac8567 0x27fc68884070dbe 0x1984170898b0566) (w 0xb8622689228567 0xc1628c814d1839 0xe7c0a882ed1775 0x14160e585048a33)))) (q (q (q (w 0x30d2330c3151521 0x10bc1f049058756 0x1bc614186f09317 0x21d24ffc161135d) (w 0x8445d44875891e 0x296e0848c6c9427 0x3322548cc4715c9 0x116c5b84ba98a5a)) (q (w 0x2da60038b6896e3 0x133a61ac3df1969 0x7b45ee44cf802e 0x286e1078a1a988f) (w 0x2f425c7c017171d 0x123c0964bd1803a 0x2f3e2988bce825b 0x5da636cc7b1315))) (q (q (w 0x2e740634177841e 0x31ee3a88c84973b 0x62642c581198d 0x323c1f044e589ca) (w 0x1ad629f86b4991f 0x13d4613838916b1 0x1f5c262802303ca 0x28ac3ee859508ca)) (q (w 0x11962928c8b0916 0x2faa3eec21916a9 0x12446324b5584f2 0x2f460848bd096b3) (w 0x31b25e7c2ed179d 0xc5ce4beb885e 0x30a62c08c28973b 0x15822e2c65d0b89))))) (q (q (q (q (w 0x5144274c658816 0x32d610086ce98db 0x222e445889710b1 0xacc22087610df9) (w 0x225e38f870f0dde 0x61c0c181dd02cd 0x253e100894e83bb 0x8541278b2904a9)) (q (w 0x33260d481229653 0x6a4091829b09e1 0xdb429587430856 0x13d266ec45f01de) (w 0x2ea42488cfd86de 0x112a5d4c52d033e 0x11846718d0d86de 0x2f438d8d15803a))) (q (q (w 0x87405f8a4c9a37 0xbac68d4a4d9752 0x337452680231753 0x30ce61985789a3b) (w 0x21fa68fc88d13b9 0x45423a4d21842a 0x118417585989a47 0x23ac0a289de9a4b)) (q (w 0x9324efc2751632 0x28740d24d27842a 0x3bc68d80229a53 0x107c1514d2b949a) (w 0x2c3428384e49a5b 0x48c3bd44e58eb2 0x30fc004477b8a22 0x1c3a272c2bd09ca)))) (q (q (q (w 0x1f32585c7231616 0x71e56d8143038e 0x2c2c68e859d16b9 0x200a61fc547112e) (w 0x1e43e14803877a 0x2adc215407985ca 0x162a55bc0bf11ce 0x8a41524d1d98ae)) (q (w 0x34c63db87269a5f 0x1b5c0df87cd1959 0x15ec2be89150eb2 0x34ce10782bd0b3a) (w 0x15122d6c2050b59 0x1e4614b84290f22 0x34cc6168b390e1d 0x151c44b8c3f1616))) (q (q (w 0x225e173839e8a8f 0x1c822a3c5470ddd 0x151c37e456f8ade 0x2c2e3ad88788a8f) (w 0x2b6a59cc47d0f4d 0x34b46344947928e 0x116456e83fe987f 0x101c4dd807711d6)) (q (w 0x34ce3eb82509a5b 0x2fc03e82e50f7e 0x251424980090cde 0x34d610a88eb04ea) (w 0x15dc5d183691595 0x30ce62c8c329a6f 0x264462cc459106d 0x26ee10a89bb04ee))))))) (q (q (q (q (q (q (w 0x108a69cc1e10309 0x13c269dc3fb15d6 0xaec15c83690ef6 0x8c527819f0f9a) (w 0x2adc3df845d106e 0x13940048737017e 0x83c2358545128a 0x283421547378a8e)) (q (w 0xfec1fe83190ef7 0x347449186cc8f7f 0xa92365cd1d0d96 0x1d6420e85770322) (w 0x19243bc870e8d9b 0x110427b86cb0d32 0x5043ac8b75161a 0x305400480530266))) (q (q (w 0x83c15e86891872 0x151c13f8d2d0e46 0x13346084b758e6e 0x22844334b7596ea) (w 0x8541718b2a9143 0x2cac66a89089657 0x8545ba873704ea 0x91414f49098a8e)) (q (w 0x34ec2ae85630aee 0x4c41fe8215099a 0x23ac1fd831b0012 0x13dc2ba8b489823) (w 0x7bc09887909693 0x2d242bf82bf03fa 0x1c5c2c286970cb6 0x158c1ff86cd048e)))) (q (q (q (w 0x1c342668add0aba 0x116422088eb042a 0x315c2a38cd505c6 0x151c4848c110e46) (w 0x2cda0fec7370a66 0x2042158425003e 0x91e1fe87bf141a 0x1c34366c4a30e1d)) (q (w 0x315c3658699113e 0x2041ff83330e46 0x7f4123844108ba 0x7f639b854716ea) (w 0x108c1d884330775 0x155420f8910848f 0x5440988bbb054a 0xd8418e8ba30012))) (q (q (w 0x100403f8023048e 0x23ac10a8407001a 0x22098c2751656 0xfdc18d8d2102a2) (w 0x91c66a8130848f 0x4c647582751656 0x10040408105099d 0xb544504247880e)) (q (w 0xfde367870f0e2e 0xfdc02d8333048d 0x127c16d84350eb2 0x1d3a123c547080e) (w 0x1e2419b8499036a 0x297442889a5064a 0x128c44c87170dde 0x10020dacc570e1a))))) (q (q (q (q (w 0x4cc1ea433794ce 0x2442ed86470f12 0x1af408c82650016 0x1bb21eac5470d5a) (w 0x2405b84330252 0x19ac18d842b0846 0x1c341ea805d0802 0xf562a388eb093e)) (q (w 0x16cc0a28c5904a9 0xf5422083f50e2e 0x14cc10a81310dde 0x7f4391870f080e) (w 0x4c639b8547093e 0x192444f86410369 0x1b2c34c86970d36 0x1b3c38782470882))) (q (q (w 0x127c0fe87230262 0x70c38741318e6e 0x10ac59b8424836b 0x4c439b81b48387) (w 0x7f603e80088263 0x11ac1068621128a 0x4c41598cd502aa 0x10a2123cd190a8e)) (q (w 0x125447483d5863a 0x8343ce8545027a 0xffc03e807719f6 0x1a6444f84a30666) (w 0x1c8c62b870f1986 0x33542b081550e1a 0x151c159845d0882 0xfde13a8131048e)))) (q (q (q (w 0x188420fc7d70f85 0x117422c83f707ea 0xfde2a381310566 0x14ce13884cd0ac5) (w 0x107c3c743f787ee 0x11641fb83f5083f 0x151c09882b308ba 0xfdc12381b487ef)) (q (w 0x264c4d28010848f 0x192432087890932 0x11f419286990d36 0x1bbc26986df12ba) (w 0x462b287230e1e 0x18b44a984fd0271 0x1c5c10083250f12 0x1c3432486970dbe))) (q (q (w 0x1b2c34c889f1132 0x1b3c38786ef18ae 0x91c22080110e46 0x4609882b302d2) (w 0x1ab409ccacd12b9 0x96c36243f78dbe 0x167c45445b38d46 0x84c429822e8c43)) (q (w 0xcb409986310012 0x1c3c192847d0f12 0x9ec2b0855f07e6 0x1a64324861d08d6) (w 0x6d4377859f198e 0x4c41598441048e 0x4639180110a8e 0x1b7a0dac2d50471)))))) (q (q (q (q (q (w 0x1a642fb832d9a0e 0x4c4159844112aa 0x463918011048e 0xfec1fe8aeb0ef5) (w 0x9d45958cd48263 0x1f5c05f8c3a848f 0x93c0a8842b05ca 0x85469084010cd6)) (q (w 0x2762123c24704ea 0x2f1c21546c58436 0x1bb603883fe8d97 0x32cc56d8b471a5d) (w 0x83c4dd8271162a 0xc7418d86ca8e6f 0x1dee4c482a48e9f 0x2dfc0118041044a))) (q (q (w 0x2405f8ab708ba 0x1e4610785450d8a 0x26423cec8a312a9 0x1efe03b82771a66) (w 0x4c41fe833f18dd 0x1b2a429c45b18c6 0xb9c59187850752 0x23b461985991a4a)) (q (w 0x277a44cc45b0b3a 0x61c09987790ffe 0x27d40d4855503f2 0x8c616870f03f6) (w 0x34d41cf8b2b00fe 0x2cf42cc8275048e 0x2984289889905ce 0x116c1598d2d001a)))) (q (q (q (w 0xacc39b85470022 0x91e2a3801108b6 0x1dac1758d1b19e9 0x20fc3904737803e) (w 0xccc25186510e2e 0x2a6421f83870d96 0x1c3428981e70e1e 0x8c1748a4d123e)) (q (w 0x226439b824705b6 0x151c008845b0566 0x322c1d6879685b7 0x1de620385550102) (w 0x1a2421582931955 0x214c575833f04fa 0x1cdc3bc8c630262 0xb6c66e8247093e))) (q (q (w 0x4422d82b31132 0x2d1c11847798a8e 0x10ac094891f0526 0x1e5c3358009075a) (w 0x202c2a280810e9e 0x337424f8779041e 0x2264123873705b6 0x151c008845b0566)) (q (w 0x7400f8d0c8023 0xace266855c848f 0x66c0c887730011 0x24a42c441918ed2) (w 0x151e10e87f485b7 0x2caa335cb470549 0x21942b8473784ea 0x12f22b8cc2d0e1a))))) (q (q (q (q (w 0x12f23b9c3a9074a 0x250a3bcc4c1163a 0x66461f47f584ea 0x2e8c3ac84350e8e) (w 0x64446247ff8866 0x4ac65f80228323 0x282a0aec4bf02ba 0x5e2429c0110ed2)) (q (w 0x7ac29c4179979a 0x108a432c4c1097a 0x2266010801f039a 0x2cf43b48a1d0eb1) (w 0x12342478009017e 0x228600888c90a86 0x1cfa484ca0b0021 0xc64004473f8682))) (q (q (w 0x108c21280bd0ef2 0x21408f810a9253 0x26260f685389287 0x1de43eb8785097d) (w 0x21ce67088729377 0x122c4848853017e 0xa92429c0111192 0xe9443a4909832a)) (q (w 0x90c11549d98752 0x12bc5b249df8986 0x277c533c4c713eb 0x2e8c3e681bb05f2) (w 0x8400f88a10eb2 0xea43b483870a86 0x2405f842b074a 0x2324008848f091a)))) (q (q (q (w 0x3943e648a190a6 0x1f360d4843f034a 0x1da421583871142 0x123c2458009017e) (w 0x214c01088c9091a 0x21cc3b448538022 0xdbc3344873817e 0x321439148a18012)) (q (w 0xa9a55bc6850f36 0x2adc2b44acd9a52 0xe3c1984ab78e42 0x1bf460d83ea8663) (w 0xeac1d784bc9647 0x230646085849657 0x74004821d1599 0x79c2a38008966f))) (q (q (w 0x78c2a34b3d99a6 0x2cf401184c30012 0x1f5c4c484c2967b 0x15dc4ef4989967a) (w 0x90c0e3855f0b3e 0x24bc56682f902b2 0xebc00484c3017e 0x150c42989890042)) (q (w 0x2324245848f091a 0x8942b142438022 0xfe41f9877b0082 0x24011846f017e) (w 0x150c42982430756 0x44464848f091a 0x24be6168ab68487 0x24ba4c4c2f91599)))))))))) (q (q (q (q (q (q (w 0x122c4298441057a 0x1dec15480111192 0x122c24785431312 0x444648a0b017e) (w 0x445338a0a925f 0x90e121892f1192 0x90c05e8109166d 0x2324246848f0916)) (q (w 0x12f2121c01110a6 0x8a1a0c52f0682 0x241a089bb16a2 0x24be1748b5090a7) (w 0xdb41b088ed0f99 0x1da4011842b0a5e 0x90c4978003017e 0x23b459647cd8022))) (q (q (w 0x4429780090e7e 0x90c49780230486 0x1f3450587cd0022 0x2e6408d47cd8022) (w 0x4461b87cc9313 0x2424688c88f9b 0x14c40ae49df8022 0x123c10d8023185e)) (q (w 0x299e1a384c282bb 0x14c4174854703c6 0x5744ef80050046 0x1f3422f845b0022) (w 0x14c44b245478486 0x2ade0038023068e 0x30b411780430add 0x2e9c154859d0aae)))) (q (q (q (w 0x71c3bd82e9149a 0x277c10e80bf0046 0x117c2a384c7156e 0x90c00887cd08b6) (w 0x741078acc838f 0x30dc2a3c0bd05d6 0x71c23082eb124a 0x1b3a0e3c0110486)) (q (w 0x13d22b7c6df12e2 0xdbc59947cd8a52 0x2cf65d9863693bf 0x1de2198c3310155) (w 0x246a5a4c7730632 0x2dd60ac8275163e 0x33ba5bfc3470ef1 0x14a45514b998a4e))) (q (q (w 0x18411d88548a53 0x8ee19d814904be 0x1d2242ac50b0155 0x2343874aa388be) (w 0x2ece64f83e6811b 0xc845e3c8610e2d 0xaa415d84210726 0x90414f82a70a16)) (q (w 0xee42a1808d0e42 0x23a45cb83d4979b 0x5f409481410012 0x342a1801d04f6) (w 0x21ec3aa82ba87ab 0x90414f82a70842 0x2a745e683b907aa 0x142c2cc845b0a86))))) (q (q (q (q (w 0x7840f38c7318ce 0xee600e81ed163a 0x1e2a3aac20f0119 0x5f405581410446) (w 0x34285827b10f6 0x116c3aa878b98ce 0x20743e185450b32 0x784639859908b6)) (q (w 0xee400e81ed163a 0xee6204880e83c3 0xf5404641e183c2 0xba417681df18e6) (w 0x15143c5808c87ab 0x77c17682e907aa 0x165c64587d70772 0x2aa046c01d03c2))) (q (q (w 0x14fc0b741e19586 0x2e242ca416f8476 0x2d2a046c08d0a6e 0x23422f877d0066) (w 0x1b3c0b786bc8477 0x16ec37d43b98d5a 0x1c8438683b90d72 0xee66858baf0e1e)) (q (w 0xee41eac27b137d 0x108c5cb823b05ce 0x1e1428983a91882 0x8422f85990b2a) (w 0x13d2046c08d003e 0x33ca11dc9f31586 0xf6c27885430392 0xee65cb841b0c86)))) (q (q (q (w 0x16ee3188ad30011 0x1ae64f9823b09e1 0xbc40f283b90b76 0xee623584610b26) (w 0x314408083db16b1 0x31dc1788b3519be 0xee42ca8a910a5a 0xd2c04684cd0aba)) (q (w 0x14b40114593884e 0x165c07784610b77 0x116c68740ef8b32 0x2342c980ee8df7) (w 0x14ac61740ef8df6 0x164c63585948b27 0x30cc6958a4d1a4a 0x23468c808d01de))) (q (q (w 0xee42dd859681df 0xcc22f84610696 0x23413d887b0ac2 0x2c3a1dcc6fb01de) (w 0x34940778c6b07aa 0xca2c9c08d149a 0x2c9413a855f1716 0x23407785930772)) (q (w 0x3be2f983b6811b 0x1ab436786fd0dbe 0x21644e185fa8773 0x1b4435887010232) (w 0x11042ce83b90dc6 0x158a2c9c08d08b6 0x102413e872d0156 0x2afc02b827d17e2)))))) (w 0x5f38812 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220456510832658),(8,136904634491092),(13,222656339492894),(21,1540282755445907475),(25,1049465171914481850),(30,15167840403),(53,10256777044239291965461),(54,873787398823288983),(60,1121499123834675347),(61,999917328065093779),(68,117659959255191),(70,9445881520548904394965),(71,1261038683667218452),(84,27505866598602031528951835),(85,129758010237125),(96,5152311464787040517725577374851175),(104,12986931199794689179678),(118,210015244001311),(119,562997786136993817),(121,139652204838981),(122,12987768866575594233864),(126,14966595740),(134,23623639134),(135,544996034964029478),(136,351322555464122401),(137,23576857594774247088308249),(145,138554371711148),(150,130857387475107),(152,69521425968616984666357912),(156,69825297080345),(157,524943402738343230024247902354),(174,631419546256463752325141651614),(183,3800470679780097073177),(186,1049442078613102740),(187,8633923006041897058458),(188,574474002033355364092660138130),(197,8518876981115223087131133028556850),(200,76472749435906349638049967),(206,106663500767381),(209,76775497467204114939756746),(211,74960116232682942630133908),(212,138553297895597),(214,1441185969377484837),(215,1369127825113989160),(216,1441211807900737568),(218,11437553313642615029782),(225,8634076146023695663258),(227,136903896236219),(230,986399931912011934),(234,1720571878760570927),(237,1450155),(238,574473698252265855907775398024),(240,128108340142277),(253,9408830389920308936850),(254,968380584794800279),(261,2435231456198285082642),(285,1071987019214266538),(288,67405768890801585246396594),(289,1144051209248342203),(291,8670969634170376511647),(292,100616321048724),(305,819747501359702073),(309,12617964803020321906713),(344,1720568580225613855),(345,1153058409241313448),(349,13691756731),(363,210015244574767),(365,4686036004055584063548),(368,1720444883825385559),(377,7158138430403755819156),(378,1121514519010992287),(381,69827377963095),(383,8523224525002509721750),(384,1544791303614152742),(385,1751970081485447198),(386,1612347497383387183),(392,126034132625999394608021571),(401,195721459155021),(403,1603350193397997645),(406,1396242340805787816),(407,9371999958213309300830),(408,128107803214021),(410,188022327369750),(411,693313525315793261072505577480),(412,1612349146651181135),(416,9408884439714182586563),(426,1477224662806372377),(437,828757450534707336),(449,1135029166586626257),(459,210030344265807),(462,13208364209366475989071),(463,855785096552456355),(464,195720318345284),(475,1441220604195168281),(476,963872587053727869),(483,127008828309650),(484,255044363291111494552035713063),(485,218259165700130),(490,136901748433065),(507,102264782970974),(527,1121509569195131030),(531,113812272791734),(549,8191340770308690239662),(552,130307833028780),(562,1153061708111864023),(563,139652943790294),(565,1925283),(576,26374594578),(580,12618716978384658153624),(587,1878069769795158066),(591,128658297020563),(601,1117013668229980356),(605,77077839584549566758051999),(613,9408879933363896836265),(615,104466155413652),(626,9335110967619009077410),(642,15906611389),(645,16913375466),(646,1071985916682657955),(650,56630553755698),(652,77077581118445759212314760),(656,954852741670437013),(660,8671014676765800259753),(665,1121522765549461672),(666,112161730027669),(669,5152358508020281112645905367244956),(672,235302065684530),(675,9408893440313749946527),(679,544982289659396116),(680,25233924151),(695,11437819095290332250150),(696,9298212981914645004324),(705,7010609527555859275949),(713,5172631012592202939586929713660056),(722,2435168398105980977170),(723,1441182670775517215),(724,216058464321554),(725,140754468577483),(726,1787965339641208866),(727,220457182003228),(728,27985420396),(729,954863186761908281),(730,441399498229973028),(731,3514709),(732,3547457),(733,1148549312391266462),(734,213310356422684),(735,216059135492124),(736,220457316237342),(737,222656205258780),(738,199567937781810),(739,213860246470686),(740,2793753),(741,217708537167902),(742,231453774987314),(743,3514711),(746,3186967),(748,153387106943006),(750,3449113),(751,3514649),(752,3547417),(753,14351828114618972332050),(754,3219739),(756,959370087072415897),(757,3252519),(758,860289795624386715),(760,3514715),(761,136903896244377),(763,3449143),(764,1736773),(766,3547447),(767,3383611),(768,3416379),(770,563009331009085466),(771,1071985919098699949),(775,1053968769662468258),(776,3383643),(777,3416411),(778,3481929),(779,3219787),(781,8120918101),(782,3449173),(784,1144052860529074329),(786,23019110432),(788,3449175),(790,229254751731762),(792,1058466322244468931),(793,8670974137771413381323),(794,9371999958213577851048),(795,828760199246659732),(796,117110337765523),(800,3514721),(801,71939757254721205549359317),(803,3416421),(804,3449189),(805,140754200363161),(807,842270998262964375),(809,70730646913600100204798038),(810,195727297708130),(812,819753550150434983),(813,3416427),(814,3481963),(815,1121514519010205719),(816,119860593516741),(818,1062978720179642575),(819,227055728476210),(820,9298230999068712730826),(821,64080005257618059313741973),(822,9298230999067840258243),(823,968378385838825619),(824,118761551593629),(827,8120942617),(828,9298140916629932441796),(832,100066833662009),(833,846777896559509652),(835,13135203280154790821986),(836,12617973923),(841,69827109306430),(842,1071984270166769859),(848,100065759666233),(853,128653061865505),(858,11584929110047978872858),(860,130857655902378),(865,837769594772381754),(866,15772115107),(869,75263823611785922618114230),(870,1612415117818609734),(875,1153060607660613797),(877,14094366441083222614110),(878,8707921672961711906989),(886,972895730300821651),(888,139650191056955),(892,441399498229973042),(895,8080633278769902461075),(902,15705358435),(904,71335294344894647226482863),(905,127006613659794),(909,1058450378587398298),(915,25503432812),(916,16913465578),(917,100066833408057),(919,828760199313776788),(920,972895730301067417),(921,1071986469458452675),(922,544994384287301682),(923,1121499123834806441),(924,68727597793336),(925,215509513912350),(926,31132717844420014532444178),(927,8523413695980014960835),(928,1720477324451766382),(929,1148538865957069002),(930,1148547112361484495),(931,139104127639708),(932,1153061707843354831),(933,195724143591522),(934,3383607),(935,75264008092739658491388086),(936,1062978719374139562),(937,68623565742885812845198115810855706652),(939,1139541013624758459),(940,139103053766828),(941,3137877),(942,15772475570),(943,130307899932843),(944,56631157776469),(945,93695551328666912121307177),(946,11437553330685045260313),(947,3481957),(948,999920078253678739),(949,1148548761293119647),(950,12544632748019456581714),(951,3481959),(952,272379151208766884959312298022),(953,1044962122311262411),(954,195726290993188),(955,9334908288042316177562),(956,8560329705973794521246),(957,846779546229661850),(959,1630371791967707210),(960,1071985917487964323),(961,1148549312122773662),(962,131404995747998),(963,1121518367436087446),(964,195719647109156),(966,15237506057474258165830),(967,136901479940246),(968,39050514756261587397473790933752791192),(969,1724930340168548422),(970,120960977592474),(971,1148538315932745878),(972,3088743),(973,3383679),(974,1400721750908461150),(975,69827109437495),(976,136904768684201),(977,3416405),(978,2924885),(979,6936804531909339816018),(980,77077544414130789731057833),(981,986406529182982294),(982,118761684983831),(983,210015244476478),(984,1153058408234655928),(985,1121523864994226360),(986,562984042241654809),(987,3416445),(988,563016481123041336),(989,68727597400120),(990,990910679573176515),(991,75263565298804501731590297),(992,25502392379),(993,136901949841558),(994,139100973129882),(995,227057674731582),(996,104466222637210),(997,210015244378174),(998,8671010170415783207082),(999,230905831211037),(1000,71636677078431928077746328),(1001,140754200232119),(1002,101167015632917),(1003,113262516822174),(1004,1148536115768443030),(1005,127005875314838),(1006,968378385771577491),(1007,9408915964910835785879),(1008,1148521271623344282),(1009,8781695141208057634985),(1010,196819494158374),(1011,193520154107936),(1012,3121493),(1013,1458275),(1014,1144019321196175518),(1015,138552223965370),(1016,196271349153854),(1017,1720444883556876367),(1018,9187518984687434784937),(1019,136904768684215),(1020,126457663250629),(1021,2892117),(1022,190221619224602),(1023,76473229078274965308424379),(1024,3383639),(1025,423386199433461780),(1026,572013783364026430),(1027,210015244501047),(1028,210015244443703),(1029,136904768675993),(1030,69827377872955),(1031,140754200232089),(1032,1134990677303566430),(1033,1720444882482847799),(1034,1071983720074371111),(1035,1071983718195552295),(1036,8389599292),(1037,66527702114372),(1038,1004420374849577106),(1039,9372067505057135509588),(1040,10330428905398617710612),(1041,15238064573655093862462),(1042,70126220762173494508462216),(1043,819753549076562071),(1044,15772475586),(1045,32342123319906909152313362),(1046,32342123319915156160659483),(1047,59380205314133),(1048,59380540809298),(1049,8389599340),(1050,23958888556),(1051,113262516986039),(1052,68726725337173),(1053,207263646760980),(1054,25502392427),(1055,27985420395),(1056,1540287703718486098),(1057,66527702040644),(1058,195720318304341),(1059,8539483772722273414750446920589334),(1060,38387453335714659312222246),(1061,14021128878653619282027),(1062,13624697010),(1063,136901949841574),(1064,195720251088973),(1065,631419546256495286316948504722),(1066,1135035764595974341),(1067,11437247068867953836054),(1068,1396163717200535577),(1069,1612358492768493606),(1070,136901815623844),(1071,1396148323836420118),(1072,1035896640953155644),(1073,1720492717882990702),(1074,76775423666717570975252678),(1075,1612358492768493638),(1076,128658296758419),(1077,66524614721561),(1078,767592345487607844760214749240),(1079,11806488197316097802265),(1080,210015244476475),(1081,8634076146023695605907),(1082,1071983718196240547),(1083,66527702040612),(1084,186922815889428),(1085,140754200363177),(1086,66527030845476),(1087,9187302805307043135638),(1088,1139532766214004938),(1089,22817759317),(1090,22817726549),(1091,186922815889476),(1092,11946778787),(1093,3468379744108913549337),(1094,128658297348243),(1095,544992186069606422),(1096,23623090201),(1097,22884892697),(1098,423386199232012313),(1099,9408681751889541669027),(1100,999920078253842627),(1101,1071986469458731210),(1102,210562181644356),(1103,3449191),(1104,623993719557086377554543394962),(1105,3137847),(1106,13208364209366475661353),(1107,9335110969269954240684),(1108,140754200223897),(1109,72241988714110318246510746),(1110,74961259975859206551306404),(1111,9408668240540568248486),(1112,117110606168211),(1113,9187446923243293974664),(1114,1144052860529213656),(1115,136901479096343),(1116,1144052860529082552),(1117,1144052860529082551),(1118,9372081033454177394871),(1119,209465488818270),(1120,572025879535534140),(1121,1540314091997552722),(1122,139100973129898),(1123,195726291075170),(1124,1851579),(1125,1851575),(1126,23622975513),(1127,4058747620860099223634),(1128,210015244632123),(1129,1851539),(1130,1540287703718518871),(1131,9334912792741924946078),(1132,1851555),(1133,22817710100),(1134,1153061708111864030),(1135,69823657405494696363671704),(1136,8117553791813754970268),(1137,71032767728592055201939643),(1138,193520355221533),(1139,71032767724088454567911571),(1141,15168135351),(1142,1148557009912447198),(1143,8120885333),(1144,1148556460089524446),(1145,1117021365281186005),(1146,128656686538949),(1147,1153060607526346938),(1148,999917328065355935),(1149,1153061706769293471),(1150,1121517267924459668),(1151,90716286656594),(1152,1153061708312830127),(1153,193520355303493),(1154,122610110750914),(1155,1053944575775555645),(1156,6936818042713255731354),(1157,1144036913717919918),(1158,139103053717676),(1159,1076488965346123938),(1160,1153060607727730907),(1161,128657827389637),(1162,15906717853),(1163,1040435979809480854),(1164,11585127268431583174682),(1165,8523251547150365376681),(1166,981901272838471763),(1167,1148548761561784510),(1168,1058450378654703779),(1169,1720444883825385566),(1170,1148547113099706558),(1171,17047142463),(1172,38552297673997005107612626749622599826),(1173,855787295844130979),(1174,12617996332614753345561),(1175,1148544913472184495),(1176,1540300897656692806),(1177,210015244214303),(1178,210015244181535),(1179,421968579764885573702909716409178833223698),(1180,140754602672223),(1181,1067481769782395051),(1182,9335110951675620638893),(1183,963886874597425235),(1184,1004406083547447455),(1185,4503224827778176739569775680880786),(1186,15772180658),(1187,128654538793125),(1188,139652943757487),(1189,999919528095088794),(1190,9372022477863465468120),(1191,4685914399168258334775),(1192,15704498285),(1193,195720318378052),(1194,1720477324451766366),(1195,571996610686834115616328450210),(1196,75263528436841001277137032),(1197,1004404981955256466),(1198,210015244501051),(1199,1004420376862851223),(1200,71939757146614470708412578),(1201,8670987650768714547362),(1202,1071983718196175011),(1203,999920078253432979),(1204,120410819035293),(1205,8375794705192021311634),(1206,140202699579566),(1207,8781713157803979694253),(1208,11437260581316170539046),(1209,139652608213087),(1210,119861129764959),(1211,227057674731579),(1212,1540282755714834454),(1213,186922681647181),(1214,1270046982970499095),(1215,1144016572148334655),(1216,1153058408301519001),(1217,1153058408100192409),(1218,1585318747558830101),(1219,1022421581367271574),(1220,101167016452254),(1221,1139531116745236676),(1222,8560329705974331359398),(1223,11437553315291949621270),(1224,7932955736791659724953),(1225,23623090253),(1226,1878054926790713394),(1227,1878059874593038386),(1228,999917878961954969),(1229,999917329071923353),(1230,1153058409375523029),(1231,117111008805013),(1232,28253528146),(1233,1153060608599883932),(1234,23623090205),(1235,6198790603742216781847),(1236,1540282755446382614),(1237,195720318197796),(1238,1071986469458731178),(1239,1040449724778659998),(1240,1153058408234410137),(1241,1144031967324389459),(1242,1030031402612367521627907743794),(1243,102266125508775),(1244,1540300897388240918),(1245,8560329705973794463902),(1246,155585995964444),(1248,1071984270166614182),(1250,25569247264),(1251,1153058408100200601),(1252,209465488687166),(1253,1148556460089393342),(1254,873798943896707223),(1255,945901050953973773564513837084),(1256,2629947),(1257,8781690634857772146863),(1258,120960977551519),(1259,12765570287405265018909),(1260,1040445327000658083),(1261,15772082339),(1262,15168102547),(1263,71032583243123724316295314),(1264,13691838661),(1265,67405731997309040586080402),(1266,9482765994899462119626),(1267,1540282755446382662),(1268,188022797295683),(1269,1139531116745236628),(1270,990910129816936596),(1271,10256777031044749778965),(1272,112162736734356),(1273,1663173),(1274,75264229494205335551148179),(1275,1441185968840581145),(1276,846779545692692634),(1277,136904701575337),(1278,92369178271801),(1279,8523364145387386757278),(1280,1715923141182242890),(1281,1558297154224300058),(1282,127006613586066),(1283,8486506695384983183510),(1284,9187518980837935972488),(1285,15504007314),(1286,100065961246871),(1287,1148544913002586302),(1288,1121518367436087494),(1289,136901815509155),(1290,77076917067184301919101074),(1291,1148521271623344298),(1292,75263528319747960587092117),(1293,8744810636617775857818),(1294,855786745484386458),(1295,170980635459634),(1296,1153060607526346949),(1297,9445872493556225515707),(1298,16980213949),(1299,563009333626552370),(1300,68726725263385),(1301,1153061708111863998),(1302,423385099720196116),(1303,1153058408234295449),(1304,65289927187889774153334920),(1305,1004406083547381919),(1306,1139531116543770772),(1307,1062978720179380399),(1308,208915598770235),(1309,66527030820914),(1310,12617996332616565317663),(1311,12684599417),(1312,27985420365),(1313,945890769034245238156711125074),(1314,9408879910273146044591),(1315,5050909321196418182810300444950690),(1316,1121523315305283753),(1317,8523251546600273993878),(1318,1148547112294113455),(1319,1144045709810909342),(1320,8670825501388973662362),(1321,8781695141206178521257),(1322,188574767702071),(1323,186923084324884),(1324,139100771614868),(1325,1148540515224379579),(1326,1878054926387961875),(1327,1035932928931324066),(1328,1148548761762881719),(1329,12819243180),(1330,8191322751511396016295),(1331,71939646596769812619739302),(1332,195728774103108),(1333,188022595969046),(1334,1720444882751512638),(1335,1153061708312830135),(1336,1540300897656692758),(1337,1720444883825385534),(1338,9408807852129016660127),(1339,114852638899386679147479084),(1340,188023401308247),(1341,188022595969094),(1342,117658147291287),(1343,7932955736791659724959),(1344,2804202359321729925138),(1345,9187325323305381281940),(1346,1148547113099509926),(1347,6936804531914306551970),(1348,995415377235370130),(1349,102266259726501),(1350,851282594758877330),(1351,12685025454),(1352,8670969634170376544442),(1353,1720444884026613847),(1354,120960776315037),(1355,15906414786),(1356,995399983804268701),(1357,51512250320768887432064321741725777961),(1359,963875333819523218),(1360,981901827359596693),(1361,1153061707843330255),(1362,140754468823260),(1363,14757656484240582467602),(1364,959370087273791641),(1365,1121517267924459716),(1366,990912328974459027),(1367,1878102211629654123),(1368,13020651699),(1369,1067465274222330020),(1370,112162736898212),(1371,9408879926767363842206),(1372,954870333856481429),(1373,69520023853916902279889046),(1374,837769594638147638),(1375,120960776315033),(1376,1121523864993865881),(1377,15906660549),(1378,136904835907769),(1379,15235383493),(1380,186922681393172),(1381,990912328102273171),(1382,70729171052474814881349786),(1383,76774833298840820796080278),(1384,572017632728596567),(1385,120960574849171),(1386,1752110270291730526),(1387,9150562459341116579987),(1388,195721459228708),(1389,11476992165),(1390,126459072594119),(1391,193520354975769),(1392,7822248247451828027543),(1393,25301065757),(1394,1058467972988494019),(1395,11437526295343385591830),(1396,1540300898462031959),(1397,15436701895),(1398,210015244476471),(1399,94569275646117),(1400,210015244501023),(1401,25636626463),(1402,855784546460967062),(1403,193521361985568),(1404,90717830348898),(1405,972894630655312034),(1406,15772475579),(1407,1148520721598857277),(1408,15772475575),(1409,7822248247452029444248),(1410,1153058409241051304),(1411,196825936879654),(1412,959370086669648025),(1413,210562315886612),(1414,139104060407995),(1415,8670969634171584471212),(1416,959364588507529369),(1417,210015244574799),(1418,69521056876091378421235864),(1419,118209782268057),(1420,1148520721666203814),(1421,9408902456312051024042),(1422,131405465313438),(1423,574474002033287802400930152614),(1424,70124745022643199228035208),(1425,1540348734532730950),(1426,1153061708111470767),(1427,1153061708111732943),(1428,616563659809352239834249511062),(1429,1044962122311393487),(1430,1135029166586626245),(1431,102265051635863),(1432,631424683859155715124981325980),(1433,8191340768108593004690),(1434,860289795624386711),(1435,70729318639943150436868250),(1436,6936804531909675360338),(1437,8670956120623453659335),(1438,64079857643127574895984786),(1439,572025879401316411),(1440,1058466322579734674),(1441,68726725369924),(1442,210564866211899),(1443,116558635663509),(1444,8560329705973593170078),(1445,140754200363191),(1446,120960977461407),(1447,1071985918628880557),(1448,1148544913472209071),(1449,963877533245440151),(1450,1139528917520294041),(1451,9187550532427431878822),(1452,1058470717337813140),(1453,1153060608600015004),(1454,140754468823259),(1455,71939794188730202729169068),(1456,71335294344902343740719266),(1457,8670969634721742733471),(1458,1121496923804844179),(1459,1076460377775333538),(1460,70126220825230486764150952),(1461,819742003801809045),(1462,67103352950425747769720981),(1463,999919527357005975),(1464,9408825884121323061434),(1465,77077839544019371282784442),(1466,75264192600716638376313001),(1467,9335124487216131555484),(1468,76170148892979588563689624),(1469,1135028614817333420),(1470,1135028614817333413),(1471,70126220951341723301724318),(1472,1139540462862295213),(1473,130306423758996),(1474,633902376736029476273035395222),(1475,68726658228309),(1477,140202699612334),(1478,1067456477726613652),(1479,1153060604774555796),(1480,972894628306198676),(1481,972894628306198681),(1482,968391031027605652),(1483,121510733455532),(1484,76170997645892054930809036),(1485,66801195160903945496641682),(1486,76472601789873624123146395),(1487,264946674347497482404600463388),(1488,626468994619286449688080244892),(1489,139101912670395),(1490,539799590273130441112164728978),(1491,1153061707843092655),(1492,77078319217912082282799263),(1493,1148544913472151727),(1494,140754468831445),(1496,8154447286008555176105),(1497,77077655067571434797875348),(1498,127008828047506),(1499,104465886994601),(1500,1148547112495603902),(1501,8560118008201522495624),(1502,995412076083191954),(1503,127006345191593),(1504,999917328065290387),(1505,16040845503),(1506,1143997876692525150),(1507,1053968765031055420),(1508,1040456322922242199),(1509,8781690634858913095846),(1511,9408879931715770310831),(1512,8634080632029593223327),(1513,9408807860375689478291),(1514,1040449724778561682),(1515,9408807858725817925782),(1516,990909029164458135),(1517,631416825582943192566702874774),(1518,1148531167496429742),(1519,140201558532279),(1520,13020618931),(1521,1071983718196101266),(1522,981888635099136155),(1523,118211795779737),(1524,846777896626626708),(1525,76473192171274919294443706),(1526,120960709206169),(1527,1058470720022175893),(1529,1531343734435389508),(1530,1053963273782206618),(1531,15503605923),(1532,139104060408012),(1533,122604070314046),(1534,66527634685988),(1535,38387010726461174886883353),(1536,15385548444354470494267),(1537,208922913775676),(1538,589330491430671611160809824443),(1539,1135043461243486276),(1540,15435751495),(1541,76473229051235222850707609),(1542,9371999958215456178258),(1543,17047404639),(1545,9408830389920309264538),(1546,1121499673255026852),(1547,986394983572717723),(1548,14361993299),(1549,14363033683),(1550,1612349146919657510),(1551,777459896384585245913946480690),(1552,102265185853589),(1553,14832795845),(1554,139651869827258),(1555,1062978719843868847),(1556,210021083242558),(1557,206720401080441),(1558,16913350765),(1559,140201558532283),(1560,8191345281055881379998),(1561,1153060608600137915),(1562,8634062631925674623125),(1563,15503679651),(1564,846774597823176852),(1566,117661570228421),(1568,75263712913305982071062686),(1569,101167352021140),(1570,100616656683156),(1571,1148549310444986551),(1572,584378730461783266729005514914),(1573,121507981590685),(1574,1135035757347225668),(1575,15772172434),(1576,15772434626),(1577,7158196988744320671892),(1578,14832672962),(1579,128658296529007),(1581,1589427),(1582,9408911456362869244086),(1583,8117553797862142804154),(1584,113262516879511),(1586,9445854479708478439576),(1587,140754468692181),(1588,8707921672961711890605),(1590,136901949841447),(1591,968380583385440407),(1592,208922914275453),(1594,954863182198333499),(1595,122060489138370),(1596,122608030015637),(1597,584378731125942617324121309343),(1598,6862990526324183097490),(1599,990912328102264981),(1600,71032361864182091096711346),(1601,4464607518425329623081),(1602,210018935758942),(1603,8781713157804248031390),(1604,1148556460089524414),(1606,13020586130),(1607,8634067138825112166586),(1608,1892515),(1609,846777896962203817),(1610,129205704007829),(1611,71939794188732401953521810),(1612,9408902456310104449197),(1613,1062978719843958959),(1614,12214329403),(1616,103366375317668),(1617,999917328065093787),(1618,106663500800151),(1619,25502892157),(1620,67103500542409780936261790),(1621,77077507489113596361195710),(1622,75263454537272516463001746),(1623,441400597942927396),(1624,828760199246684308),(1625,136901479956628),(1626,12214296627),(1627,15436791879),(1628,8523251547150365376687),(1629,8117553799512148492474),(1630,7748766872050261587590893558546460),(1632,76171477274750962639601724),(1633,1720503715952058462),(1634,71335294344902343807885467),(1636,138554371711188),(1637,77078171634958891763679407),(1638,1040455772025512107),(1639,1053925883809448030),(1640,846777896962039955),(1641,1144045712696926382),(1643,1153061708312797359),(1644,7261357683376951388031920141221906),(1645,9150584980638191501525),(1646,77078319217912082685616315),(1647,67103500542409780936302778),(1649,631425590553520425547173478559),(1650,1067475172176011466),(1651,1148548761762652315),(1652,25301565565),(1653,7969853728537095381128),(1654,12483272825),(1656,8781708649257691111597),(1658,131407344877727),(1659,8818561594561559543954),(1660,103366375350441),(1662,8781708649257691013290),(1663,1148548761762848943),(1664,1139539363350675613),(1665,77380661371302828291375310),(1666,76472749431399451878441118),(1668,1076488967493869762),(1670,71032583243129772234465454),(1671,75264118773204100748845242),(1672,8486502193434690511034),(1673,878301993499820183),(1674,631425591033135778060691587231),(1675,68726725369941),(1676,1121525515268055208),(1678,14094366441079262920766),(1679,128658296987795),(1681,193520354959385),(1682,1153061707037761695),(1683,855786745887121574),(1685,9408974513905283350715),(1688,27986460780),(1691,77682819021207543148404883),(1692,72241877839982844467003528),(1693,8486502193984647659735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2458785 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ba2fdc04d07c9 0x164a0f7c19303ee 0x1f5c59041f78be6 0x34e22c9c42705e2) (w 0x1c82371c023163a 0x1bee2ce83b98772 0x17cc0fb8d0f011a 0x1af423e816e83ef)) (q (w 0x1c3c35686cf0dfa 0x9ac1e487e482df 0x19441f783f1066a 0x1c5c0308aaf0c4e) (w 0x1ab436786fd1812 0x5bc0fb820f04f6 0x7841f0426b8e1e 0x15145cb8bbb0aaa))) (q (q (w 0x59c10783d504f6 0x5bc1358a4d0d8a 0x5be0fb808d001a 0x2e420fbc01f1a29) (w 0x5ba135c11b01b6 0x124460b416f8be6 0x14ac1b68c050856 0xc4c63b433588be)) (q (w 0x100c2f981308793 0x1674390816f08b6 0xcd4011416f811a 0x9320fbc6c503ee) (w 0x9c4106878f142a 0x2aec40e859a87df 0xfc60b281eb14be 0x2e2c5988bb10845)))) (q (q (q (w 0xfc40aa831712d2 0xfbc0978009063a 0x8341388545111a 0x86440e43ef82de) (w 0x8c0aa8253049a 0xfc622f84610b22 0x34aa1f7c5f307dd 0x7bc5cb472d85ce)) (q (w 0x18cc0118cbb02aa 0x117c23085910b1a 0x9dc2b184cd0066 0x16740b7872d0812) (w 0xfc401941ef811a 0xf645724633899a 0x2514004475598ee 0x276c10686ff0efb))) (q (q (w 0x7bc31985630eaa 0x2340b7859d0e5a 0x18ce0b783ef1a32 0x23431983f11a31) (w 0x9c41f781ef02de 0x854120408d82de 0xfbe53e825483df 0xb9c475831b1955)) (q (w 0x2844201816f1a1e 0x22046c08d08b6 0x2b320b7c1cd13b2 0x123c1278a4514fa) (w 0xfc617388eb042a 0x277401a84af04a1 0x2cc450244af8432 0x19c41f284af041a))))) (q (q (q (q (w 0x1652319c08d0ac6 0x15545518599188e 0x5645dd46ff811a 0x5be0b78b328e5b) (w 0x107a3aac21717ed 0x12bc22f8461103a 0x2342b183e50c66 0x18e45988008895f)) (q (w 0x2eac37f872d12d2 0x2e9a319c08d0eaa 0x117c2aa802305da 0x270465c46ff88c2) (w 0x16442c6802302c2 0x117c23086ff0abe 0xfc400684af0c66 0x2152257c08d0be6))) (q (q (w 0x261a319c56313d6 0x30f42af87790b22 0x27543a18a7d0dfe 0x18cc1ec8bf50846) (w 0xfc425789f3186a 0x292a1f8c08d0be6 0x9c41f844af85da 0x16743368c5e87e3)) (q (w 0x25843038b25172e 0x2774475800906de 0xfc424585250eba 0x282a1f8c08d0eaa) (w 0x18e646486338c72 0x250a37fc08d1492 0x123442982eb017a 0xf6c020478b8012)))) (q (q (q (w 0x2fc67180870ed2 0x24a2020c005043a 0x1e2c24683410862 0x2eec0a980410012) (w 0x24bc263855f0b3a 0x18e40464041811a 0x17cc00686ff0082 0x1234482404187e2)) (q (w 0x55c5ab81538986 0x29242af858d0046 0x117c2308639098e 0x1512020c041011a) (w 0xfc41dc4639891a 0x1bfc2ce8c668dff 0xd1a020c5f30082 0x14bc62e46ff891a))) (q (q (w 0x19743bf87168f17 0x291a3f2cc710d1a 0x10ac003848d0632 0x742cd81010386) (w 0x215618c869490a7 0x166c08081c30856 0xae40dd82a4911b 0x8a474c20f13e2)) (q (w 0x14c45c549019202 0x2342ac89019202 0x2e2a4a1c46108be 0xf9410f82b90ef6) (w 0x250c1f0841d172e 0x3494011441d8082 0x1042ac8aa31287 0x282a4b0c08d125e)))))) (q (q (q (q (q (w 0x26fe464896980a2 0x23208bc117060d 0x10744b083e5137e 0x7a40a989ba883b) (w 0x16542cb846105e2 0x23dc1dc41539546 0x1041f884090ab2 0x2fdc5da441d883a)) (q (w 0x26fe02889618a8a 0xf94020808d043e 0x2ac3bc441d883a 0x10b42178ac70a16) (w 0x27065da8778885b 0x155c0558a210a15 0x10b456589c09387 0x27cc22f8461187a))) (q (q (w 0x270c04689c1986e 0x112a4ecc041083a 0x31dc1a0c48d0682 0x2344e189d9125e) (w 0x112e20e89f30082 0x1564011853102a5 0x118461e842d1976 0x27cc1f8808d08be)) (q (w 0x10420e89c30896 0x151413d8b6882a7 0x54c1e48c77091a 0x1041f8808d1386) (w 0x11845bf4041883a 0x2e2c686415388be 0x293410e83350012 0x23410ec75d0d8a)))) (q (q (q (w 0x31fc01c8b40866b 0x11843218ab707ce 0x1d74292848b08be 0xf260208335011a) (w 0x12f409681e9148d 0x1e2c5488347150a 0x4b6292848b124a 0x30f4666823b09dd)) (q (w 0x117c23083c90046 0x122c2928335025a 0x10604683f10082 0x30dc19a88730011) (w 0x116c5088343068a 0x54597412d811a 0x8ee5b783730386 0xd141a1812d1052))) (q (q (w 0x10422d87871422 0x168c4804041811a 0x12ca046c45f08c2 0x104046812d885e) (w 0x1c6427c8724811b 0x24bc2d18942866b 0x23402088f10a5e 0x1dcc24781fa8793)) (q (w 0x10409683c883f7 0x108c3b481fa825b 0xf26565800883f7 0xd021f8c9c10259) (w 0xd064978c7713e6 0x168a096c12d07e2 0x7843d443f1885e 0x104268808d187a))))) (q (q (q (q (w 0x1092046c45f025a 0x8c69280bd07e2 0x24bc020848d0e7e 0x86c004441d811a) (w 0x2343b48712885b 0x70c05e80228897 0x112c21788f10a5e 0x104046892f083a)) (q (w 0x27cc440850a883b 0x234096841d0156 0x123439f8022811b 0x23610e808c825b) (w 0xc4c18c8c7f1469 0x2fac665821d920a 0x317a20ec08d0082 0x132c05583470632))) (q (q (w 0x10422f84d10a16 0xf9a20ec08d083a 0x784647800915ae 0x234020841d091a) (w 0x8c22f8461156e 0x19d220ec45f08c2 0x1072225c5491a62 0x168a20ec04111e6)) (q (w 0x1e0c2cb8c7f146a 0x1de44dd8b490626 0x118422f808d02a6 0x15ba0a9c41d0082) (w 0x154c339874d193a 0x27412b871f0dbe 0x3c04480b501fa 0x5140ab81611766)))) (q (q (q (w 0x14c400484c3009a 0xd1c20e8461156e 0x103422f8153091a 0x226020808d17d6) (w 0x22426187d71911 0x12341a38b8b0a62 0x10422f846102a6 0x1bfc2614089883a)) (q (w 0x2d62988157097e 0x336c02088f30111 0x337c2cd40898082 0x300c3bf890681fb) (w 0x54e3db865b0e42 0x22602088f30111 0x55e178878b0169 0x56401183a50985))) (q (q (w 0x55e2cd815705da 0xbc43c581e914cd 0x12344dd441d8b36 0x10762cd878b083a) (w 0xd1c189821d1315 0x132e6658778843b 0x141b789e31141 0x1042658347043a)) (q (w 0x14943218b8b011a 0x118455b80890916 0x1041f8421d88be 0x249466f85250b2a) (w 0x24941f8ca9118ee 0x226044808d043a 0x1da405e81cd0e25 0x116c2128423125e))))))) (q (q (q (q (q (q (w 0x3f622d80fc811b 0x3f42588ca31861 0x108c21289f3011a 0x104479808908b6) (w 0x8c21781fa811b 0x24bc020876b11e2 0x2f40ae40fd88b6 0x5e20aec4251252)) (q (w 0x5e6297812d0f06 0x10bc0bc85a31a49 0x14bc4398a0b02ba 0x104497834101fa) (w 0x236044808d08b6 0x3f61a188d90011 0x2ab407f8a0b0f56 0x108c21289f31952))) (q (q (w 0x236046808908b6 0x23421780410e51 0x1e2c5e0816e811b 0x57622d8021068a) (w 0x24bc602876b0045 0xfc4292848b08b6 0x234044845b124a 0xd943bb80188113)) (q (w 0x1545c5831f0842 0x262c24f840d085a 0xd2c0208545146a 0x168c044845b08be) (w 0x1c34421408d8082 0x10b45d084f70e3e 0xc8402080890a8a 0x2fd405b89131596)))) (q (q (q (w 0xc846038597011a 0x2243868597011a 0x116c259408d8082 0x288c2be40b78082) (w 0x163405b8321180e 0x22452d870d011a 0x66c462408d8082 0x2e2c05b8317092a)) (q (w 0x5be0448a5b011a 0x5bc61688431981 0x12540cd829f0552 0x2e2c05b8321062e) (w 0x296c386808d0a86 0x10447980410112 0x2a34680895a811b 0x1c34603416f90d2))) (q (q (w 0x2dc1908bf502de 0x23423080890082 0xa7a046c04111e6 0x86c011819b185e) (w 0x32a41748190816f 0x23421188f5003a 0x340c2ca41798042 0x22402081790b46)) (q (w 0x336a0bcc021011a 0x34120c8c041011a 0xea44788a6113e6 0x101407f8023141a) (w 0x1040c88d3b0802 0x2342118aeb084a 0x112a046c1790112 0x236046842f185a))))) (q (q (q (q (w 0x5e6199834f066d 0x23604680410e3d 0x6020c8ccf519cd 0x29345c5419b8282) (w 0x14f41cc8cd8839b 0xd4c3c6802f00ca 0xcec44789e91082 0x200433d876f0c2a)) (q (w 0x2bd2017c5490ce6 0xbc02e86cf041a 0x32ec20686fd111e 0x12cc19089f30e1e) (w 0x11040468591039a 0x10bc020845b0112 0x10a44f98a34805f 0x15f43a380d701c2))) (q (q (w 0x234217802f0af2 0x2345268022805f 0x1c82032c46108be 0x1c7c017806519da) (w 0x2b9463b402f8082 0x23c4032c42f1a0a 0x234526852d003a 0x2e02044c041005e)) (q (w 0x2c3c0fb842f0a12 0x1e5a0e6c08d005e 0x2b94212834901fe 0x22604481cc83ef) (w 0x2427380bb0855 0x10bc5b18064839b 0x234017846b0e42 0x19645286bc805f)))) (q (q (q (w 0x1c7c0448ced005d 0x1fac57c402f8082 0x28945c640418462 0xba42c1408997f2) (w 0xe9418c81c2811b 0x14441b78c9683f7 0x87600a80130cd2 0x95219bc5051719)) (q (w 0x56e176815b042e 0x10aa1a0c1a5142d 0x122c4dd41fb83f6 0xd2e00e8021124a) (w 0x25821a9c9031645 0x165c2d187c5017e 0xe6629882e9041e 0x8da1f8c20d095d))) (q (q (w 0x300412e8201102e 0x1741f886cf193a 0x1b7c4f389a90666 0x14c422086ef0dfa) (w 0x19cc400874d0cea 0xbc22d83990a92 0x30244f343998e3e 0x152433988010dde)) (q (w 0x1bf401784410732 0x2d21ccc71f08b6 0x83452240b5898e 0x11ec40a43f184e2) (w 0x18a42e6823713ce 0x1be2210c3bd0bee 0xc941f886cf0402 0x306c38b86df08fe)))))) (q (q (q (q (q (w 0x71c008845b0dde 0x1bba216c399005e 0x2cec27a444b805e 0x116c0f481e5150a) (w 0x44245852d08be 0x131c294449f805e 0x167439044af8916 0xbc008849f1456)) (q (w 0x1a2a265c42d0732 0x1f0410082590842 0x14b436786bd193a 0x1b7c0178011095e) (w 0x10b452683990896 0x116c37e84cb0882 0x326c09188e08843 0x29141b78b4f043a))) (q (q (w 0x12fc2ab834713ba 0x117c22d816113a6 0x122c2968a4d08c2 0x4424f8a2b0b3a) (w 0x10b41cc8421005e 0x87622f84610046 0x259a1ccc3191665 0x122c2778b770ae6)) (q (w 0x12341cc84c48843 0xaac2df442d800a 0xba410e859a8557 0x116c0f388c488b7) (w 0x113c51e445b85d2 0x87417489ca889f 0x1c7c477844a88bf 0x116e22d845e8897)))) (q (q (q (w 0x1d4a225c44b0df9 0xa3c1e081ad055a 0x18b42dc88510516 0x19cc33f86470c02) (w 0x80412e854d0cea 0x1c5c367847f10fa 0x70c05386ef0dbe 0xb2417681e9085a)) (q (w 0x8740178b510a62 0xa3e22d801d0042 0x1e5c1a480050731 0x19cc3a6823900ba) (w 0x3274100825d0a92 0xa3c00e86df0d9e 0x874010845b0896 0xfec03b840e8733))) (q (q (w 0x128c199845f8f2e 0x1c3c67f8513005e 0x1c3c242867b0ede 0xa3c1cc87170a92) (w 0x313a147c21d0896 0x16540f28a910842 0xa3c296845b16a2 0x277c0044399843a)) (q (w 0x13844f24421803a 0x127e1a4879688c3 0x1e5c1fd8071081d 0xbc23584210692) (w 0xe64225891f1522 0x8422d828f0a5a 0xa3c29688f1043a 0x18da147c71f043a))))) (q (q (q (q (w 0x10740048557007e 0x16541768ab7016a 0x3084010853116a2 0x1814367403f803a) (w 0xfc0e140b58e42 0x7a400e81c7085a 0x44298821d16a2 0xfe010802f051e)) (q (w 0x8401f83471509 0x71c5a881e9085a 0xbc14780110a62 0x18da01fc21d003a) (w 0x342a1848f0b26 0x155420385591376 0x8ec0e183fd1842 0x10b42ca82ed0042))) (q (q (w 0x14c40e38b5103d2 0xfc0178011003a 0x2cba1ccc28f043a 0x14441fe84250026) (w 0x13d42aa8cc90712 0xe64245834b184e 0x7944768595007e 0x440e38b510a62)) (q (w 0xfe10e802f051e 0xbc44c8c230259 0x221a5ca05051f 0x8a147c21b051e) (w 0x1cc57a43998a5e 0x25ec3d2885080e7 0x1ce1068072883b 0x151c05e80070385)))) (q (q (q (w 0xbbc0ab87428843 0x123c31b41578b36 0x34dc47387fe885b 0x1c6c61980090ed2) (w 0x30bc0118247017a 0x15cc0cc84f088b7 0x16541b68743114e 0xfc01144cb8a56)) (q (w 0x139e5488c5089c3 0x232a27ccbdd1249 0x122c27345118922 0x31f46094529924a) (w 0x13d44ee87591516 0xdb4295801f19e2 0x308454582308a7b 0x1d1421584f10aee))) (q (q (w 0x2f8400f853d08c2 0x166c21385951522 0x58a230c52b06da 0x1084011453d8256) (w 0x1b3a210c03f043a 0x1d340ff86df10ae 0x1a8461586730a8a 0x12343d5805d00ea)) (q (w 0x14dc21080230686 0x151e01f844b123e 0x1e5c05d84b501f9 0x8c2a3823b0386) (w 0x247c10e85370842 0x2f5207ec03f0896 0x12ec3cb89170fba 0x14dc07e84218fbe)))))))) (q (q (q (q (q (q (q (w 0xfc2258023123e 0x4040fd879681fb 0x345c38b44b5820a 0x3f22a3cc2d0e42) (w 0x112c01f8023096a 0x1cc20740fd843a 0x116c2944583805e 0x14a610e803f01fa)) (q (w 0x6e4196827902fd 0x15cc0b38c7b1516 0x7dc20780070eb2 0x8c6888aeb0692) (w 0x166401f845b0066 0x112c10e86730e9a 0x14a407e8549005e 0x314423581cc82ff))) (q (q (w 0x8c0bf8b7106de 0x112c48f803f08b6 0xff20bfc0fd043a 0x8c0bf807f0b06) (w 0x5fe10e803f0896 0x116c5488529093d 0x8c0bf810501fa 0x5fe225821d007e)) (q (w 0x4040828b5909cd 0x10ac1b4843f01c6 0x2ea40178101084a 0x8c07e817f1396) (w 0xd2a07ec21d007e 0x1e5c00f8071051e 0x10cc4744071868a 0x28345b587690eb2)))) (q (q (q (w 0xfc3c580710102 0x3f41a28797003e 0x2f8a038c44b043a 0x1e5c0388bd30496) (w 0xfc50783450a5e 0x133a038c0fd0896 0x1e5c1fd8759012e 0x247c1d483ad0846)) (q (w 0x5fe07e844b043a 0x52435e813b0011 0x10d42bb80bf0532 0x108c21584a90eb2) (w 0xe9419f870f0b2a 0x8743868333075a 0x83c11640bf805e 0xfec04d8097057a))) (q (q (w 0x1dbc0bf80bf0f2e 0x1c436785490cf6 0x25e10e80fd0896 0x25c017840f0261) (w 0x25e038844b043a 0x25c5b982f1123d 0x112c10e801f007e 0x16c267409781fa)) (q (w 0x2f4c3ac843500ee 0xea41d684230f2e 0xbc01f82e714c2 0x87404b80fd0896) (w 0x4c668f8b32817f 0x2fc09883a508bd 0x87400f8071012e 0x1c601780fd0896))))) (q (q (q (q (w 0xfc03884cb08c1 0x572038c0fd043a 0x1c44784097803e 0xbc2a386ee817f) (w 0x3f40178cdd00e2 0x2dcc05f407180e2 0x1c410e844b01fa 0x2fe05e81c280e3)) (q (w 0x29d2038c0710e3d 0x1d2427040fd8976 0x1c4008821d0b3a 0x171426c4131805e) (w 0x4ee60d871708fe 0x32b42bd81ff09ee 0x1b5c00283570586 0x70c2158759086a))) (q (q (w 0x149428987491222 0x404017801111da 0x1c42ce85990262 0x149409884b5043a) (w 0x8742ce88ed0b32 0x4c601780710022 0xfc10e83990b35 0x576038802f0022)) (q (w 0xc0d48b7b1505 0x2f846108b330846 0xbc41a381fb074a 0x874596812d02ba) (w 0x71c0988011007e 0x55a0bfc02f00e2 0xbc0e38011098e 0x109461080231966)))) (q (q (q (w 0x2a0a0abc02f038e 0xd8421f81cd81c6 0x2dec0118be10762 0x5fc43a81570352) (w 0x71c0ae82f10b1e 0x874596812d0706 0x1c4008803f0262 0x1d24011412d805e)) (q (w 0xbc008803f043a 0x25c011415780e2 0x4401f8157025a 0x25e0178071038e) (w 0xbc00888531119 0x4b62cd82ef003e 0x55e0388097043a 0x32320aec7e50e41))) (q (q (w 0xd5c215831f0176 0x12ac258854502ba 0x1c404b81c70022 0x87459681570a26) (w 0x2d205dc02f0262 0x17411f40b5985a 0x130406f81450216 0xc7410082cb087e)) (q (w 0x54c2fa81c306ca 0x7ec215842506ae 0x2ec36f80b5014e 0x7c0e38011043a) (w 0x144c367858f012e 0xbc038813102ae 0x37e07f87c28177 0x37c0e1848d1195)))))) (q (q (q (q (q (w 0x1c404b801f0022 0xd1a06fc02f043a 0x37c05d415d8632 0x32b205dc1570b1e) (w 0x57c42740df9896 0x5fe263887a82af 0x1b3c36f82010275 0x165461682ef0a26)) (q (w 0x404098842b06ae 0x25c10e80bb0b32 0x2ee0178071038e 0x13042fa8145047d) (w 0xd5c02e855502a6 0x10ac3a7879707f6 0x80405381c303f6 0x71c36f80b50596))) (q (q (w 0x1b3c25a8599003e 0x2ec09681310a26 0x1c4008821d012e 0x12d40968421005e) (w 0x4410e80970176 0x4204bc02f00e2 0x2d601781c70f16 0x196400780a31605)) (q (w 0x131c2aa8557148e 0xd1c07d8a85097a 0xfc05a8b3505e2 0x71c4928a910916) (w 0x4404b85250b2a 0x2d60178071043a 0xdb43328ce51731 0x13ba05dc48b09f2)))) (q (q (q (w 0x4b60d48cc9136e 0x25c09880bb0169 0x1c401f821d0022 0x155425f40b5805e) (w 0x2d421283fd025a 0xfc05d85ed166a 0x122c4928131038e 0x4404b85250b2a)) (q (w 0xbe038821d005e 0xfe25187990aa1 0x1b62038c2e70b31 0x42a04bc42f088e) (w 0x6205ac58d0b1e 0x8b455a80590392 0xefc38540bb841e 0x10245c980a48217))) (q (q (w 0x27da096c05904fa 0x2c7a098c1f3059a 0x60a09dc91b02b2 0x1bda0a9c13d02a2) (w 0xf4c0d4c3bf077a 0x7de1c8843a83e7 0x876234802f08dd 0xc7a11fc9c50acd)) (q (w 0x41c10e428f8a86 0xc763b98372859b 0x1024377832517e5 0x33ac4c443478822) (w 0x1743e180a30693 0x9c4106800f14d6 0x18a434c8ad48147 0x110c0b485bd0146))))) (q (q (q (q (w 0x251c115434b8e46 0x29c15e877b054a 0xd864eb84150dbe 0xd1c407859d0696) (w 0x110c1f487a30c26 0x30b427d84fd078a 0xe0e138820d09a6 0xd861e2844306c1)) (q (w 0x1c3c535805d05fd 0xe66106827714f2 0x162416488c30f85 0x1a5c31383c50886) (w 0xfac4818b42877b 0x30b431e83c50886 0x1086313872109a6 0x13f435e81350151))) (q (q (w 0x126426386df06ba 0x32bc15e8413082a 0x1e9c30887670e1e 0x187c53c8325083a) (w 0x260c1a386ef0c32 0x10842ce89810c96 0xfa431383bd0e46 0x83413b83c50886)) (q (w 0xde4512413588fe 0x4cc09b822b0696 0x167430984d306c2 0x9dc323884b0e42) (w 0xd1c40787b7041a 0x126c1f481350f46 0x4d4323847f0706 0x1af45248c0c8697)))) (q (q (q (w 0x212c390859d0696 0x1e8c3db8347101e 0xfa426981350c8e 0x83413b83c50886) (w 0xb2463684a8826b 0x11f431588050ede 0x1c3c60487230732 0xf144078a490b3a)) (q (w 0x131c5ba434b84ee 0x1bbc3b0870f0916 0x834221834b0812 0x1c3a1a5c1350e2e) (w 0x1bbc3b083618eba 0x1c5c10684430812 0xaf45434379826a 0x1b7c289850d127a))) (q (q (w 0x16244ae85850592 0x1a6431480a28707 0x203c2ce87230706 0x9dc221834b06f2) (w 0x28e09a8717041a 0x185c240832706bd 0xe6c07880670bae 0x200440189a90056)) (q (w 0x21e430f87670c32 0x18643088413082a 0x1bbc0048879061e 0x18dc02180570096) (w 0x8d404583c50886 0x1c8409a820d04ee 0x4d438b89db0146 0x9341a480a480cf))))))) (q (q (q (q (q (q (w 0x2c442b1817302f6 0x83413b80570812 0x122c263813a8147 0x28c37787610e1e) (w 0x83409a871700ce 0x1c3a033c2770886 0x4d622180f18ec2 0x2eb209dc4c70abd)) (q (w 0x16445ed43278a0a 0xd2e44586d28693 0xcaa1afc4090bf5 0x2041f18005086e) (w 0x1fe4508408196d6 0x2041bcc01f020e 0x281c3c343838806 0x100c13d85608733))) (q (q (w 0xe6620183988737 0x841cf8b0d05ed 0x1fe40048437071e 0x242a1dec9e10626) (w 0x24236839f0042 0xe3c19480ab161a 0x28946498018883b 0x83447e8059083a)) (q (w 0x1f403f83bd07f6 0x16742ab84c70732 0x324a03ec4030736 0x83403e890d0aee) (w 0xe6c2ab83990706 0x227c366407d898e 0xef64aa83838d32 0x227c25184470e09)))) (q (q (q (w 0xef404b88d10d32 0x14ec386872318ae 0x59c508817d0666 0x1674413801d020e) (w 0xdac1ea898b0ce2 0x150c0a08ca1001a 0xe6c2ab85771926 0x2aac48684c70806)) (q (w 0x315c1de409780fa 0x2bac276870d0e46 0xffc220894d0666 0x32842a180970f0e) (w 0x15cc1ea81411926 0x2aac4c5890d0aee 0x155c2ce840300fa 0x242203ec4c70736))) (q (q (w 0x249c2c340978436 0xdae3868c570706 0x2daa03ecb5500f9 0x41c040438386f2) (w 0x6d2040c3ff07f6 0x18342fb89550cbe 0x1e820dac6090f36 0x46a03ec40300fa)) (q (w 0x24a06ec0dd01ee 0x1bc44b840f78b92 0xe6e44886a48237 0x1b0a1dec1a91239) (w 0x1b9a20ec97f0de2 0x293a0d4c3bd0352 0xef6152829f0202 0x6a2210cabd0da1))))) (q (q (q (q (w 0x1f02225c9b3005e 0x268434c445b8fd2 0x1186576845f877e 0x17dc314892d0ec9) (w 0x11a622688090d32 0x10a41fa83a70599 0x2cf2240c2ff084a 0x162224cc637006a)) (q (w 0xaaa17ec56b05fa 0x4c21e42ab855a 0x12ae1c6843c893f 0x110c369802f0d91) (w 0xa424b444d889a 0xe042d785d3008a 0x159c1e881b701a6 0x1edc3d183bf0ad6))) (q (q (w 0xc5436e80188703 0x14140728491071a 0x1dec271893a892f 0xaec4f88535054a) (w 0x2d9c26044b18a86 0x1f6c5e48b74896b 0x262225fc4c7041a 0x834459899101f6)) (q (w 0x15c51840fb84fa 0x1306201827d025a 0xf92265c2c918d9 0xe3447e44d398aa) (w 0x6645bb44e187ca 0x110c3b044e78026 0xefc44e8aec89f3 0x18452a89b88a0b)))) (q (q (q (w 0x14ee22188948a53 0x15fa2a3c7d50ad5 0x7140fc45518e8e 0x160e161857a8ae7) (w 0x8aa2c9c7fb1105 0x184452145bf95b6 0x2e9446245c58f36 0x10c1e986ee8b93)) (q (w 0x83c15e827d045a 0x3a2e6c6990c3a 0x17b640580fb02f6 0x17b42e6c1a90b99) (w 0x2aa40e3820f0456 0x1bf22fac27d057a 0xb9406145fb80ce 0x83c15e88c5054a))) (q (q (w 0x2a2403980c28c0b 0x1f24164858a8c13 0xd9c27685130c12 0x69424887471816) (w 0x25cc2fa8adb0e6e 0x49c004859d0bda 0x12c30281bb0032 0x14c1158aa9038e)) (q (w 0x83c15e827d045a 0x1c8a2c5c59d0e46 0xaf42e445ed8b3a 0x30c0bb45c9841e) (w 0x15144b5849100ea 0x71c2038009041e 0x8b402580531552 0x1f222fac20f04fa)))))) (q (q (q (q (q (w 0x83c061877b05f2 0x6ec2fa85cc8c0b 0x12c2e4822b024e 0x8b40298aa9038e) (w 0x161410782bd04fa 0xd9c24884ed0a26 0x181400e81a50e8e 0x162c2f685f512e6)) (q (w 0x240dd80190b3a 0x71c02985c9024e 0x8b4025822b1552 0x162e10782bd04fa) (w 0x162c2bd83910af9 0x12c2e481bb0032 0x8ac11681c700a6 0x83c15e827d1552))) (q (q (w 0x38c0938a828b17 0x6fc486801901be 0x15f41c8820f1736 0x7322e6c2bd0af6) (w 0xdc5c741cd8026 0x7344d180191436 0x15f41c8820f0006 0x90a2f6c2bd0af6)) (q (w 0x173401785f5885e 0x173615e857d0bda 0x6ec0e6805b1505 0x194a06fc0df024e) (w 0x1c3c391836b0676 0x250418d848d1422 0x2413886050a8a 0x6640dd81950456)))) (q (q (q (w 0x37c486843907aa 0x83c15e85f51736 0x37e2e6859d0b16 0x15644c58ac70a89) (w 0x4c0df80bb0b92 0x173410782bd002e 0x14d20cac0df161a 0x15641f083e3071e)) (q (w 0x1c3a0e6c20f054a 0x347434c889f094a 0x11ec0a2872318ae 0x15140048a190d2a) (w 0xbe466983ab0d12 0x11044a4846f0aaa 0xe3c2118aab1316 0x2ec55085070712))) (q (q (w 0xb2408081cd045a 0x83c15e88c5054a 0x37c586859d0b16 0x6120e6c5cd032a) (w 0x2b6c28381a503c6 0x8ac05d800d024e 0x83c15e85590aaa 0x49e2e681db0b16)) (q (w 0xf820edca950e8d 0x2c340ed850f071e 0x37c58681cd024e 0x841b84127832a) (w 0x5448a82f909ea 0x172400381290202 0x50c46282a5077a 0x83c15e81c915b6))))) (q (q (q (q (w 0x4c25885448253 0x9c40948cad002a 0x167410782bd04f6 0x49c0e380df161a) (w 0x14a435641298b9a 0x1b245858a6c832b 0x1aca0cac6ef032a 0x6a40ca86d3112a)) (q (w 0x1d7c152419592e6 0x8b402d8b47122a 0x37c58681270252 0x16e2c5820f057a) (w 0x11d406fc1190d59 0x4a634d81278c82 0x2b6c33541cd94da 0x92c3ed822b045a))) (q (q (w 0x1c1429486c904e2 0x83c0e686a70dd2 0xdae1e2889483b7 0x1b3a1c7c3c50829) (w 0x9c438386ad06d6 0xdae1078051045a 0x1a9c37485290d91 0x76c50c41cd839a)) (q (w 0xdac0e68271045a 0x2a0a0e6c973041e 0xaf43e28037099e 0x76e02d8003041e) (w 0x2b2c56984e51225 0x167412185f50ed2 0x16c00280030b9a 0x9c444a86d286d7)))) (q (q (q (w 0x1db21dec051045a 0x1b4c31f82710c3a 0xef437a889508ea 0x1c2c35983c50232) (w 0xaf40ed82c9039a 0x25cc02d858b041e 0x7362e6859d06d6 0x18ea1dec2710459)) (q (w 0x1c0c4b9839b0f8e 0x7340ed82c908df 0xdac2e6859d0b16 0x8401d8ace839b) (w 0x32cc56d82f9054a 0x22c4201807d05ea 0x167410782bd00a2 0x76c02d836b0b9a))) (q (q (w 0x4c21d808885eb 0x83c15e8a83002e 0x12c61b5805b0006 0x5c0df843b1619) (w 0xefc2238a2c837f 0x1c5437587050232 0x6fc0bb848b0d52 0x10c5a3804f054a)) (q (w 0x162c15e82f50962 0xdac00185cd0b3a 0x734107805b0a8a 0x5dc00981be839b) (w 0xbd610782bd054a 0xccc180c30107d5 0x1e3c20f81450762 0x6a4237819500f2))))))))) (q (q (q (q (q (q (q (q (w 0x1bba03cc97308ce 0x162434c861d11b6 0x6a62238706832b 0xefc2da4195832a) (w 0x654385881f01e6 0x8ac0b987a10266 0xfa4138878f1a32 0x151423d84e900f2)) (q (w 0x641c3838b0942 0x2c3410782a5037e 0x2d1c17a804f0e8e 0x12c402180350006) (w 0xdac0e681db0592 0x162c2e6859d00b6 0x2b7403d40f3857a 0x3cc17c801f1282))) (q (q (w 0x151423d84e900f2 0x1d1c58683870716 0x1dec17a81bf0032 0x2d1c0278035054a) (w 0x83c15e84b10086 0x16c001859d0b16 0x17340e684a106d6 0xbe2027c1db0592)) (q (w 0xcac1f240798042 0x2a0c2ac801700f7 0x140278051045a 0x83c2e6805b0006) (w 0xebc2cc404f857a 0x162202dc4270b2e 0x13d2079c58503b2 0x1e4c5364195936e)))) (q (q (q (w 0x3cc06841bf88aa 0x736137899081a3 0x166a0ecc20f18fd 0x320c35e41db96be) (w 0x1c8217ac70f0d9e 0x8fe08c8c2d047e 0x6fa058c0b10851 0x42447c41bf878a)) (q (w 0x2f5426287d70717 0x12f467b886487d7 0x14940ca8a848877 0x7240a141958916) (w 0x11be4ab802288ab 0x39a258c32b15f5 0x121c4ca40f981f2 0x13965008566890f))) (q (q (w 0x2227ac1a113f1 0x15ea294cae50ed2 0x173c5354535922a 0xa7c08082f88b33) (w 0x224c44145cd854a 0x167c51787070d5a 0x6a42c081c7009e 0x2ce41b045cf838e)) (q (w 0x9ec2b587170552 0xf4430e868b107a 0x151c52b4361864a 0x18fc31e861d0f6e) (w 0x17b630e88828a8f 0x1b7a2c1c7d10b05 0x17d6441861912ee 0xfcc3718a530045))))) (q (q (q (q (w 0x282302c45908ba 0x286204827d00ae 0x182602a80e507c5 0xf92306c2e314a1) (w 0x34645b64617871a 0x2d1c061840308b2 0xff2315c03701aa 0x118e2318b270ab2)) (q (w 0x17340808a0d0046 0xbe2321c29f054a 0xe2a17cc01f08c6 0xa8417c802315ba) (w 0x1244004819d006e 0x2b6c0d082310a8a 0x67610782710c86 0xa94080862b0045))) (q (q (w 0x8ac1168adb053e 0x220cec20f033a 0x1dec01b89450d8a 0xdc44b741a1841e) (w 0x11542488791002e 0x1b142a283ff0286 0xdc217cc021041e 0x100c00b896f038e)) (q (w 0xbe40a184550922 0x8c411686c50a8a 0xb8c0f68a0d0342 0x840cf877b053e) (w 0x1d740ce41a1841e 0x25c20cec20f0342 0xa920d0c201143e 0x7c03c42f9841e)))) (q (q (q (w 0x24c012804680f3 0x123c4c640478122 0x131c560438b800e 0x18ae1d7821c88c7) (w 0x190e025826f0459 0x2c9c59288fb0045 0x14d616285348c97 0x7de2be81f70af5)) (q (w 0x1e3a25ac4b50979 0x18f2329c84f153e 0x9ec116465f907e 0x42e08586f48ccb) (w 0x19a62cb81090b29 0xd2e372834b0d65 0x19ae38183c50e15 0x1a8636383c50d91))) (q (q (w 0x2040838b6b07c9 0x1a9a040c3fb07fe 0x682352c6a3077e 0x102c3e941a18596) (w 0x207400181648d4f 0xc02361c24f049a 0xeac43a43018676 0x42410e805b12c6)) (q (w 0x122c515852511ba 0x274c0ae87cc8d9b 0x2e7a0f2c48b03ca 0x2f5425a46d786b6) (w 0x16ea36cc20d0426 0xec06145bb8a56 0x79c50b82a70582 0xebc67a8537170a)))))) (q (q (q (q (q (w 0x85417380710b2e 0x1b7613f813a8583 0x28d421d831903b1 0x766004848d005e) (w 0x180436f89190d9d 0x180a21dcc850d2e 0x1ad412d8061108e 0x207c1a586b30da6)) (q (w 0xbc20e843b0dca 0x2b0c127857f0552 0x29c1e78b2b0a86 0x102453e85590aaa) (w 0xbc612844117ea 0x23f44ea821d075e 0x27ac4f9842311ee 0x5bc217836b186a))) (q (q (w 0x2fd44f989d50846 0x1c3a0b7c36b085e 0x60c32987230182 0x1514004812f17ee) (w 0x2b4c5fc822106ca 0x2aac01785750452 0x31fc47b85590aaa 0x34217836b146a)) (q (w 0x3060b7898b0812 0x1a2442e81d90c69 0x61c0178ad31566 0x143c0e48559038a) (w 0x15fc51a8c7f0712 0x23dc2aa842f0182 0x262c204800d06d6 0x282c5a440c182de)))) (q (q (q (w 0xea429c8d09003a 0x7161a1869482df 0x5bc42a83c70639 0x15f42ab87d082df) (w 0x5bc28789150396 0x304008802f0712 0x2462d8bf682df 0x3040088bf906ca)) (q (w 0x9ec397416f82de 0x23845fb80108393 0x5bc01780c10486 0xc7631c800883b3) (w 0xbc12188e103b2 0x5be0b780c10022 0x76600a891517f1 0x1fc4422416f82de))) (q (q (w 0x107423d86ef0e46 0x1b3c60d8bfe8697 0x1c8c36f86fd0d5a 0x110427b834a86cb) (w 0x31fc4698cb31222 0x15e42be81cb08a2 0xbc0b7824302fe 0x29221a5c0c10022)) (q (w 0x2d343f6436b84ea 0xbc3e1878f078f 0x131c24087a08877 0x9c421d84990076) (w 0x10ee001802f0486 0x1a642fb898f0d9d 0x10b412b8723190a 0x257c1fa89fb0dbe))))) (q (q (q (q (w 0xec01a84250882 0x10ec469824300ba 0x5bc017800518b6 0x4e201ac0c10022) (w 0x1ab41b283fd0882 0x11ec01dc7230dbe 0xd9601780c10486 0x1a042dc886f0d59)) (q (w 0x1c8c36f8c850d3a 0xdcc1c4857f0552 0x2d1c2128441074e 0xd942ac863718fe) (w 0x10ec46980030486 0xd2c017800518b6 0xd4060801102de 0x24644e883088697))) (q (q (w 0x1b7c35686cf0232 0x61415481f10e46 0x29c01b84b90cca 0x102c30284250802) (w 0x10ec20e88d3001a 0x90c0b7800518b6 0x9ec2638035005e 0x304008834b13f6)) (q (w 0x306c23f894e806b 0x5be38b86cf181e 0x61636782010dbd 0x304017816f0e45) (w 0xbc06082430dbe 0xa2c06683d683e3 0x12741e08a81055a 0x18043168a5d10a2)))) (q (q (q (w 0x9644da86470f46 0x1af40c2832508fe 0x1bbc39186df0d9e 0x4423184070e2e) (w 0x90c01a81f1083a 0x9420c2c02f0182 0x282c037824f078e 0x232c13b802f0a86)) (q (w 0x304008802f0486 0xc7201ac185006a 0x83442e8643027e 0xbc0b786de80df) (w 0xbc121816f8e46 0xd43ac82c300de 0xa3a037c0c10022 0x101c5ea83fb0836))) (q (q (w 0x234c62d8c2300de 0x4413e86890a8a 0xd43ac82c30182 0x150c6688a0a80df) (w 0x30400882c300de 0x1be13e80350eb2 0x4a639181291909 0x2d9410687551679)) (q (w 0x8c094827102c2 0xbc220845d08b2 0x4a6060806f0022 0x2d1c0028c250385) (w 0x32cc3aa8b3d0cde 0xbc1218271041a 0x4a4060806f0022 0x2e3c2ac842c830b))))))) (q (q (q (q (q (q (w 0x8ec0e1803b006e 0x1d64017806f0486 0x11ec0c28129006a 0x442a28a0b091a) (w 0xea4261403b8182 0x841a281630d96 0x3040088bf70076 0x1b6201dc1850252)) (q (w 0xec2a181638422 0x5ba01dc0c10022 0x90c01d816f805e 0x1fda0c2c0c1005e) (w 0x30401d81850816 0x27d42a2403b80de 0x9c41068755167a 0x156c2aa8582830b))) (q (q (w 0x28340fd41c38586 0x4a40e183fd07f6 0x90c01d818502de 0x1bc21a8011005e) (w 0xee06080350eb2 0x305411982131779 0xb0c01d814104f6 0x30401a875900de)) (q (w 0x131c2cf887a806b 0xd401780110077 0x102413f8a4880df 0x4a622686c68183) (w 0xee01a802f0075 0x28420b7c4031171 0x1c820c2c4410666 0x2b4438741c3806a)))) (q (q (q (w 0x7c6386872318ae 0x1c3c491818510cd 0x227c3cd87230e2e 0x1bf42b3868b0d0a) (w 0xd461681c303e2 0x1be01d806f005e 0x16743934185899a 0x1874387868b02fe)) (q (w 0x1bbc1df88831062 0x7c608489ba8387 0x7ee5ea83f9122d 0x213c337815f1679) (w 0x84e138820d097e 0x1e1410b821907d5 0xd144cc81090f7e 0x7ea10cc4070e62))) (q (q (w 0x150c3df41fb8cde 0xd140fd81090432 0x9dc20389990e62 0x282c25686ec83f7) (w 0x316c5ea86308433 0x151401a833111a6 0xc94282870711b2 0x3c26086ef0c42)) (q (w 0x101c40589fb0432 0x8ee39181fb0d9e 0x203a12cc59d0ab9 0x101c11d83098b3a) (w 0x220c26086ee863b 0x2324653868b0c3a 0x864007831d0e42 0xbc383880b098e))))) (q (q (q (q (w 0x1bba10cc4070476 0x18a43208353110e 0x1a2c34789590c3a 0x27ec007856b00ce) (w 0x1c8410c86fd0886 0x167439086df055e 0x1a2a11dc02f0e0e 0x1bbc3e0831d8bda)) (q (w 0x1c8436f823b0812 0x8ee01787070b3a 0x1c843d1838103e5 0x26f20f9c6ef0e0e) (w 0x15ac1bd80ad056a 0x18443458413082a 0x221a1a5c6190c3a 0x11cc031834b06a6))) (q (q (w 0x18f4535844f134a 0x22c37781f30c4e 0x1c8437e8443078a 0x18e36782190e0e) (w 0x286060800f0141 0x15ac154827d1551 0x29ac02e80a083e7 0x1a2c31482190dfa)) (q (w 0x1c1c390806303e6 0x167411d80670506 0xbc38382190dfa 0x1c1c10c85fa8143) (w 0x116c03141f3805e 0x1c1c2b283cf1106 0x28401789c70dde 0x1e02031c27d03e6)))) (q (q (q (w 0xba4237821d074e 0x28ac46e86cd0cd2 0x1bba11dc48b0a4a 0x1c5c23f8959105e) (w 0x3c01787070476 0x19c10c80a10dba 0x86401787070dfa 0x80430e818a8697)) (q (w 0x1b7c2218347193a 0x8ec38b880f0b16 0x15ec15481f30d9e 0x1c1c1e2834b09ee) (w 0x1c8436e86fd005e 0x18e10c80a100c6 0x1bf4404875b110d 0x1bbc19280630e46))) (q (q (w 0x28610c86cf138e 0x7ce3838b5d0069 0x7ca050c27d0141 0x28410c86fd00ce) (w 0x90c4e786de83e7 0x1e6c31e868b0f9e 0x18643d1861d0e0e 0x1c8c607888700ce)) (q (w 0x1bbc19282190dfa 0x7cc39080a11306 0x19c4ac40a180c6 0x3042f9800f0e0e) (w 0x1a0a033c2190dfa 0x221437e41f3858a 0x8ee10c80670dde 0x162c121c95d0dbd)))))) (q (q (q (q (q (w 0x8ec30c879b0e46 0x167c10c8063181e 0x268a031c0630142 0x15e2050c57d0872) (w 0x28415f8757121a 0x19b454b84ec8433 0x10242b1423b93e6 0x158c05184cc868f)) (q (w 0x28e031840904ee 0x2562124c0570491 0x12c21a5c00f0982 0x141af8abf071a) (w 0x621a9c4090006 0x50400483290c12 0x102458885e90392 0x620e4c05704fa))) (q (q (w 0x4b60a0817b025a 0x15dc24b8bc70e41 0xe3409682330552 0x158455f87a10012) (w 0x18c19081c90422 0xd4c02b827d0812 0x15c1f280a30696 0xbc38340a38812)) (q (w 0x5ee53c86fc825b 0xf8a0e4c59d0565 0x133202ac0550862 0xe041e9421180c6) (w 0xd4e00780fa8567 0x84428a81ff06c1 0x443838721077e 0x28c37780630e1e)))) (q (q (q (w 0xefc04582b28423 0x4438386ef0e42 0xace3d180630146 0x189c0bd82111015) (w 0x44383870f0566 0x5ee18480630146 0x4438384610ddd 0x5ec39180630146)) (q (w 0x18fc08680a48423 0x2ba440186290086 0x3c1a986fd0676 0x1c1c22386ef0e1e) (w 0x1c8c03180a30022 0x844367827702f6 0x17d42e786fc814b 0x1c8c22380a5026a))) (q (q (w 0x4438386ef02f6 0x1bf2052c0630146 0x1c1c052840709f2 0x1c3c05186ef0022) (w 0x4bc55d406380c6 0x652051c54304a2 0x303a052c48b0c0e 0x4361f48443025a)) (q (w 0x10bc02881bb0b91 0x22028c0e3121a 0x1df209ac66f073e 0x32743da417b91a6) (w 0x65639086df0d5a 0xfea01ec03d0109 0x18c356421192da 0xc261e2853a8567))))) (q (q (q (q (w 0xcee38484430e01 0x30a041c0030105 0xc063435f8006 0x21600280848007) (w 0x30a064c0050191 0x1406340c3800a 0xde01b8008800b 0x2201cc0390011)) (q (w 0x134004404b8096 0x1260248008809b 0x2205cc0b90011 0x149444d40098166) (w 0x31e10681cc8167 0x2cda0e6c2150c19 0x61426443618172 0x29629280a4830b))) (q (q (w 0x46a0c8c1030321 0x1284430411b846a 0xdce5f08c8086cb 0x6d2160c02f0581) (w 0x15942b841b5846a 0x3de07b83d286f7 0x295a1cfc59d0b2d 0x2b7a1c0c7a30702)) (q (w 0x114c15843c188a6 0xf1e5208cbc8563 0xfae4a4890b0d85 0x28605083271549) (w 0xc9e221862514f1 0x267a1fccc5b0a89 0x414041441b88d6 0x10ee126878f0863)))) (q (q (q (w 0x1d542a2848d133d 0x57c21d444d841a 0x2d4a0afc271041a 0x834126878f020a) (w 0x2c0401a443b84e2 0x114622b8af0889f 0xe763f9851f0739 0x11cc23a837f0221)) (q (w 0x329407f80c286ff 0x114c07f835e88a7 0x804130873481ff 0x114e1a18be084c3) (w 0x131222bc8a31025 0x21d40fe824b091a 0x118660b82f288b7 0xb42de82870bc5))) (q (q (w 0x11d4316841501d6 0x184c1e283ed11ca 0x2004320856b036e 0x19d4339867d0f6e) (w 0x46441042878886 0x118e13785e887db 0x1eea237c38d158d 0x132c5394473856e)) (q (w 0x2abc328869710b6 0x131c3f14481841a 0x6860a481a08933 0xbc43eb85310989) (w 0x4cc4d544a1884e 0x12e60f68c608963 0x1ea260c0d501fd 0xfe203dcb6b1a26)))))))) (q (q (q (q (q (q (w 0x25b2265c4ad0686 0xba62ca859705d2 0x13e6221898514d5 0xa3a1dec20d0779) (w 0x58c1b783430662 0xa3e245854518b6 0x1c8c1e0844701a1 0x1ab42b58567036e)) (q (w 0x18743cd863d0d16 0xefc1e886190f46 0x100c20385f90dde 0xc944a940d18e0e) (w 0x8c5a688e28663 0x305c0e684290f2a 0x251447589db0a52 0x2e0c19541cd842a))) (q (q (w 0x117420f43c187ce 0x7f41b987870756 0xdce28889db0806 0x1b7c1b98c0f0271) (w 0xdce01787230566 0x305c0cc82b90549 0x7344a2841f972e 0xdce4ed8373042a)) (q (w 0x32cc22684810e1d 0x1c5c017872304e2 0xdcc03780350e42 0x143e2268cb28903) (w 0x147e01780351175 0x8ba294c02f0e45 0x11d4099844116da 0x100c324864115b2)))) (q (q (q (w 0x1a3c3b5820f04f6 0x159c0ca81c30d16 0x1c5c03186bd185a 0x96c08c802f0e0e) (w 0x13320e1c2b30d9e 0xc9c37e81c302d2 0x1c1c38785130232 0x315c3918721005e)) (q (w 0x1cdc26641c38566 0x46419386fd12da 0xbc383870f14c2 0xf14180422f8566) (w 0x21743f7843c8603 0x100c55586710266 0x192437e832115b2 0x1a2c377832710c2))) (q (q (w 0x329c5c38119055e 0x1c1c0e1822f0dbe 0x1c5c391870f005e 0x1c8462b85130566) (w 0x4343c386fc8387 0x24423a805d0882 0x1a2c34785dd0c82 0x11fc41785670dde)) (q (w 0x1c1c13281190016 0x8be15987210d7a 0x1c5c0e18c2d098e 0x30b46078b3e8a73) (w 0xfa429c802f0e42 0x120423486ce8a77 0x14e429d86df038e 0x30b441a44818566))))) (q (q (q (q (w 0x44c049453b8e42 0x176c34b825f126a 0x147c2d880430d9e 0xc94377840307ca) (w 0x2b644a98323026e 0x2c24086fd0a76 0x147428d82b30d7a 0x142c0558c2d098e)) (q (w 0x14e438b872108fe 0x2ae29c85290386 0x1334287859d0d4d 0x23b42ce8cd712da) (w 0x232a089c0ab0a26 0x21fc21d8083092a 0xc0437e4083841a 0x20c0a2870f0e0e))) (q (q (w 0xd408984c70e1a 0x335c476896d0882 0x144c055859d0cd2 0x16a041c72300c6) (w 0x23b410e859d009e 0x144c391859d0cd2 0x3da089c0830156 0x1bbc0058119077e)) (q (w 0x20407bc2b30d7a 0x131c45486810ab6 0x44c2ce80830996 0x3da09bc0ab0e46) (w 0x1a0409b842d133e 0x150c4b284c71152 0x19a426584a1091a 0x25b42ce82e90106)))) (q (q (q (w 0x1c8c1cf88ed0226 0x62a07bc0ab0a26 0x4641df80910bba 0x1c5c35e86ef0016) (w 0x17404082a90566 0x2e3c179855b1506 0x1c1c07b80430c6e 0x1a0436f82c90882)) (q (w 0x14d406284c71152 0x12342a18965006a 0x20c33484cb0942 0x44c4b6859d05d2) (w 0x144c391839f11da 0x1b7c0418cb50156 0x1c8c089859d05d2 0x1c1a07bc0ab0a26))) (q (q (w 0x1e2432685b71106 0x5f409986ef0e1a 0x34266807d04f6 0x77c0f480f7006a) (w 0x1c8c1cf88ed12da 0x167445480ab0a26 0x109a07bc7230156 0x874041839f009e)) (q (w 0x167433488ed01ee 0x20e39185130156 0xacc02781390dbd 0x3de01a8707088e) (w 0x1b3a041c0830156 0x1bf42cf84691696 0x159415980830806 0x160404188b50b02)))))) (q (q (w 0x159462640ab8aca 0x1bbc192871708fe 0x3dc39040ab8156 0x12140d040f78156) (w 0x1bbc26183bf0e1e 0x7a410e899d07e6 0xbc402d86cf0d7a 0x13c5a5827b0dbe)) (q (w 0x19a42ae855f04ae 0x1c1c2ce88ed073e 0x307c2b6405b805e 0xedc30587b70c02) (w 0x1b3c1008c9d055e 0x227 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220456510832658),(1,981886984288174235),(2,981891933634003099),(4,873801142919995547),(8,136904634491092),(13,222656339492894),(21,1540282755445907475),(23,2089179),(25,1049465171914481850),(26,139104932937947),(27,106663500800149),(28,106664641708181),(29,1121524965579645097),(30,1017931175744962711),(31,4464607518428148318263),(32,846774596413628524),(35,693329840980671586912967008264),(36,873787398689071253),(37,106663500783765),(38,959373384130699413),(39,16980582587),(40,9335047913925221064853),(42,986407079945412761),(45,9408979025202767528043),(49,2039961),(50,13208625421993489743927),(51,136904701550745),(53,10256777044239291965461),(54,873787398823288983),(55,136904902926505),(56,1153061707239088311),(57,104465886863513),(60,139651869827254),(61,65289853490999765849276567),(62,1139547609352544425),(64,76472528052456168988524696),(65,136904903041135),(66,963877534856052887),(68,9335043405377187455124),(70,9408686257138100986029),(71,1261038683667218452),(75,846779545894019226),(80,140754468823253),(81,8486524692189158899862),(82,9408897950511454011578),(84,27505866598602031528951835),(85,1121524958599553135),(88,990912328102043805),(89,1148547663124029642),(90,77682892826165798889537686),(91,9408767322481753350302),(92,873801142920011931),(93,8744716069821761413304),(95,70730351788226114873680031),(96,1121523315103834265),(97,981891931754954907),(99,118210252169369),(100,981891933634019483),(104,9372067505612999286909),(110,12684894363),(111,1245217),(118,210015244001311),(119,562997786136993817),(120,126450146140245),(121,210015244501039),(122,12987768866575594233864),(123,136904902172783),(124,66497856770734982150938772),(125,1121514516997415048),(126,77077839584549566758142111),(127,119857237680279),(133,1144034166347645011),(134,778327),(135,544996034964029478),(136,351322555464122401),(137,6715177853813774573593),(139,1441185969646010397),(141,11438125272444625674278),(145,138554371711148),(147,28790947934),(148,117659958763574),(150,2089050),(152,1441184319506030617),(154,7932973754488771240105),(157,1153058409308160169),(169,8560118013149324796040),(171,1121523313560445091),(173,1148518522038804630),(174,117661570261191),(175,9187518997881305718936),(177,8560329705974398345384),(183,9372081033454177394872),(186,1049442078613102740),(187,8633923006041897058458),(188,693313525315266348164051107865),(189,129207784325282),(191,140754200354985),(194,128658498699483),(200,1148546563276267675),(202,1135009372893806648),(205,8560081978854747717768),(206,75264303209102596143120536),(208,31133455786242757116747817),(209,76775497467204114939756746),(211,74960116232682942630133908),(212,14630772831),(214,1441185969377484837),(215,1369127825113989160),(216,1441211807900737568),(218,6511270041899372280465039273943090),(223,572007186294161470),(226,1071984270166909123),(227,136903896236219),(228,9408979025202230526120),(230,1058466873409495223),(234,1720571878760570927),(236,139103926190237),(237,631421359829732681397136998572),(238,574473698252265855907775398024),(240,128108340142277),(242,589330491615103015952584204463),(247,67405768890801585246396599),(248,8560329705974935437503),(249,9334881258197744853140),(251,9445872496306011209884),(253,1121523315238166681),(254,968380584794800279),(261,2435231456198285082642),(264,1148536666665304238),(265,75264155635163200807690392),(268,1153060608600088763),(270,122609909481630),(279,9298280529314871869547),(285,9298230999068712804549),(287,138554169344025),(288,67405768890801585246396594),(289,210019204194398),(291,8670969634170376511647),(292,117110270623897),(300,1148557009912398040),(304,4464593996081776746537),(305,819747501359702073),(309,118761551306910),(323,113945870675643468664725580),(327,8671010166568365228200),(341,216059135631419),(344,210030344265759),(345,2039832),(349,13691756731),(352,77380661434353223074275511),(358,122609909481623),(363,210015244574767),(365,4686036004055584063548),(368,1720444883825385559),(372,1153061708313059515),(377,7158138430403755819156),(378,8486322021405672980536),(380,103366643761306),(381,69827377963095),(382,14095023909999875964961),(383,8523224525002509721750),(385,1751970081485447198),(386,1612347497383387183),(388,50033617985561),(392,126034132625999394608021571),(398,25569222741),(403,56630956449824),(406,1396242340805787816),(407,9371999958213309300830),(408,195720318378069),(410,1135043461243666541),(411,1067474619668471956),(412,1612349146651181135),(413,1135026967227105375),(416,631420149132809441467375648930),(419,1121523864859771033),(420,636378257441902125869734109334),(421,1121513417418801305),(425,1121514516997537945),(426,1477224662806372377),(431,981874339568910491),(432,8633950029289935356063),(434,563008784206168124),(437,1121523315305275561),(441,1121525514530103479),(444,75264118741675603613966487),(445,1053968765030989860),(447,12986998771933189095468),(448,1878069770197835800),(449,5050889508714959215060229928706197),(453,1044962121505620131),(455,1558297154224316442),(459,210030344265807),(460,9187514494833447706774),(461,1585384726779904086),(462,14094924830806597451855),(463,1148557009912447166),(464,195720318345284),(475,1441220604195168281),(476,1135024766325276824),(478,136901815623828),(480,1067474072261640340),(483,69293758047160790948467864244087668764),(484,8117553791814291906722),(485,218259165700130),(490,136901748433065),(501,42207654372565860764539925666202976408),(502,1261038684740984852),(503,64684541936387269961408664),(504,1148554809680781487),(507,102264782970974),(508,1851586),(525,129206912041109),(526,139650460467263),(527,581898619696295715135083135138),(528,1135009372893061174),(531,113812272791734),(534,8523418180336242458772),(536,963875334557728919),(549,117661972283475),(550,127007888695445),(551,1139547610426335415),(552,210015244476447),(553,1040449724778733747),(554,130303403532450),(555,1400689308939542583),(557,71939609631215274062962839),(559,25703440469),(560,66195846802872544347209876),(561,959370087005307033),(562,1153061708111864023),(563,139652943790294),(564,69824827285529),(565,1925283),(567,15235522757),(569,68727597367325),(579,1878057675569782834),(580,12618716978384658153624),(587,1058467421688979645),(588,9187550532427431993513),(591,1135028616763637933),(597,1135028616763580572),(599,1121525515335098537),(600,195724143591509),(601,1117013668229980356),(602,70126220951332925597876386),(604,131405465510039),(605,77077839584549566758051999),(607,1121523315238166697),(608,119857170538645),(615,104466155413652),(617,995414279200456852),(624,9187451444438664585364),(626,4612172458870298001482),(627,9335124487216131694765),(634,1058449279075770522),(636,12988048108997702787093),(642,572007186159927351),(646,1071985916682657955),(647,1121523315103948968),(648,15772180663),(650,56630553755698),(652,77077581118445759212314760),(656,954852741670437013),(665,1121522765549461672),(670,819750801170038951),(672,235302065684530),(675,13024230076235303837781),(679,544982289659396116),(680,1139539913106489500),(695,11437819095290332250150),(697,15906250926),(713,23690174549),(716,235851351777302),(722,2435168398105980977170),(723,1441182670775517215),(724,216058464321554),(725,140754468577483),(726,1787965339641208866),(727,220457182003228),(728,27985420396),(729,954863186761908281),(730,441399498229973028),(732,3547457),(733,140203773485214),(734,213310356422684),(735,846777896962187432),(736,220457316237342),(737,222656205258780),(738,124828527693253172456546386),(739,213860246470686),(741,217708537167902),(742,76773726363573865208463530),(743,75263565325828297914835029),(746,3186967),(748,153387106943006),(751,3514649),(752,3547417),(754,3219739),(756,959370087072415897),(757,3252519),(760,3514715),(761,136903896244377),(762,837739355988254805),(763,3449143),(766,3547447),(767,3383611),(768,3416379),(772,972894630185246873),(775,1053968769662468258),(776,3383643),(777,3416411),(778,3481929),(779,995414279200546964),(781,8120918101),(782,3449173),(788,3449175),(789,131406606549150),(790,229254751731762),(793,1040456322788032680),(795,828760199246659732),(800,3514721),(803,3416421),(804,3449189),(805,1153061708111732919),(807,842270998262964375),(810,195727297708130),(812,819753550150434983),(813,3416427),(814,3481963),(815,23690453099),(816,119860593516741),(819,227055728476210),(821,1144034166481862739),(822,9298230999067840258243),(824,118761551593629),(827,8120942617),(828,9298140916629932441796),(832,100066833662009),(835,13135203280154790821986),(836,12617973923),(841,69827109306430),(848,981902378725433398),(850,981901277200539672),(853,128653061865505),(860,130857655902378),(866,15772115107),(875,32342123319908009335046172),(877,14094366441083222614110),(893,77682892871231483789361304),(902,15705358435),(904,71335294344894647226482863),(909,1058450378587398298),(915,25503432812),(917,100066833408057),(918,70126220762173494374244488),(921,1071986469458452675),(922,544994384287301682),(923,1121499123834806441),(924,68727597793336),(925,215509513912350),(926,31132717844420014532444178),(928,1720477324451766382),(931,139104127639708),(933,195724143591522),(934,3383607),(936,1062978719374139562),(942,15772475570),(945,93695551328666912121307177),(951,3481959),(952,272379151208766884959312298022),(953,1044962122311262411),(954,195726290993188),(957,846779546229661850),(963,1121518367436087446),(967,136901479940246),(970,120960977592474),(973,3383679),(974,1400721750908461150),(975,69827109437495),(977,3416405),(982,118761684983831),(983,210015244476478),(984,1153058408234655928),(985,1121523864994226360),(986,562984042241654809),(987,3416445),(988,563016481123041336),(990,990910679573176515),(993,136901949841558),(994,139100973129882),(996,104466222637210),(997,210015244378174),(1001,140754200232119),(1004,1148536115768443030),(1005,127005875314838),(1007,9408915964910835785879),(1008,1148521271623344282),(1011,193520154107936),(1013,1458275),(1015,138552223965370),(1018,9187518984687434784937),(1019,136904768684215),(1022,190221619224602),(1024,3383639),(1027,210015244501047),(1029,136904768675993),(1030,69827377872955),(1032,1134990677303566430),(1033,1720444882482847799),(1036,8389599292),(1037,66527702114372),(1041,15238064573655093862462),(1042,70126220762173494508462216),(1043,819753549076562071),(1045,32342123319906909152313362),(1046,32342123319915156160659483),(1048,59380540809298),(1049,8389599340),(1051,113262516986039),(1052,68726725337173),(1053,207263646760980),(1055,27985420395),(1060,38387453335714659312222246),(1062,13624697010),(1063,136901949841574),(1068,1396163717200535577),(1070,136901815623844),(1071,1396148323836420118),(1073,1720492717882990702),(1075,1612358492768493638),(1077,66524614721561),(1078,767592345487607844760214749240),(1080,210015244476475),(1083,66527702040612),(1087,9187302805307043135638),(1089,22817759317),(1092,11946778787),(1093,3468379744108913549337),(1096,23623090201),(1099,9408681751889541669027),(1103,3449191),(1106,13208364209366475661353),(1108,140754200223897),(1109,72241988714110318246510746),(1110,74961259975859206551306404),(1111,9408668240540568248486),(1115,136901479096343),(1117,1144052860529082551),(1118,9372081033454177394871),(1119,209465488818270),(1120,572025879535534140),(1122,139100973129898),(1123,195726291075170),(1124,1851579),(1125,1851575),(1126,23622975513),(1127,4058747620860099223634),(1128,210015244632123),(1130,1540287703718518871),(1131,9334912792741924946078),(1135,69823657405494696363671704),(1140,918837139931873428),(1141,15168135351),(1142,1148557009912447198),(1143,8120885333),(1150,1121517267924459668),(1151,90716286656594),(1155,1053944575775555645),(1158,139103053717676),(1159,1076488965346123938),(1162,15906717853),(1168,1058450378654703779),(1173,855787295844130979),(1176,1540300897656692806),(1177,210015244214303),(1179,421968579764885573702909716409178833223698),(1180,140754602672223),(1182,9335110951675620638893),(1183,963886874597425235),(1186,15772180658),(1187,128654538793125),(1189,999919528095088794),(1192,15704498285),(1194,1720477324451766366),(1198,210015244501051),(1204,127008828465301),(1206,140202699579566),(1209,139652608213087),(1210,119861129764959),(1212,1540282755714834454),(1214,1270046982970499095),(1217,1153058408100192409),(1219,1022421581367271574),(1223,11437553315291949621270),(1224,7932955736791659724953),(1225,23623090253),(1227,1878059874593038386),(1228,999917878961954969),(1229,999917329071923353),(1230,1153058409375523029),(1231,117111008805013),(1235,6198790603742216781847),(1238,1071986469458731178),(1239,1040449724778659998),(1240,1153058408234410137),(1247,127007888654485),(1252,209465488687166),(1253,1148556460089393342),(1254,873798943896707223),(1258,120960977551519),(1259,12765570287405265018909),(1261,15772082339),(1268,188022797295683),(1270,990910129816936596),(1271,10256777031044749778965),(1272,112162736734356),(1273,1663173),(1277,136904701575337),(1278,92369178271801),(1279,8523364145387386757278),(1281,1558297154224300058),(1284,9187518980837935972488),(1286,100065961246871),(1287,1148544913002586302),(1288,1121518367436087494),(1289,136901815509155),(1291,1148521271623344298),(1293,8744810636617775857818),(1294,855786745484386458),(1298,16980213949),(1299,563009333626552370),(1300,68726725263385),(1305,1004406083547381919),(1306,1139531116543770772),(1307,1062978720179380399),(1308,208915598770235),(1309,66527030820914),(1311,12684599417),(1312,27985420365),(1319,1144045709810909342),(1324,139100771614868),(1327,1035932928931324066),(1328,1148548761762881719),(1329,12819243180),(1330,8191322751511396016295),(1332,195728774103108),(1333,188022595969046),(1335,1153061708312830135),(1336,1540300897656692758),(1338,9408807852129016660127),(1339,114852638899386679147479084),(1340,188023401308247),(1341,188022595969094),(1342,117658147291287),(1343,7932955736791659724959),(1345,9187325323305381281940),(1349,102266259726501),(1351,12685025454),(1353,1720444884026613847),(1355,15906414786),(1356,995399983804268701),(1357,51512250320768887432064321741725777961),(1360,981901827359596693),(1362,140754468823260),(1363,14757656484240582467602),(1365,1121517267924459716),(1368,13020651699),(1369,1067465274222330020),(1372,954870333856481429),(1373,69520023853916902279889046),(1375,120960776315033),(1377,15906660549),(1378,136904835907769),(1379,15235383493),(1380,186922681393172),(1382,70729171052474814881349786),(1389,11476992165),(1390,126459072594119),(1392,7822248247451828027543),(1393,25301065757),(1395,11437526295343385591830),(1396,1540300898462031959),(1397,15436701895),(1398,210015244476471),(1399,94569275646117),(1401,25636626463),(1403,193521361985568),(1404,90717830348898),(1406,15772475579),(1407,1148520721598857277),(1408,15772475575),(1410,1153058409241051304),(1411,196825936879654),(1412,959370086669648025),(1414,139104060407995),(1415,8670969634171584471212),(1416,959364588507529369),(1417,210015244574799),(1418,69521056876091378421235864),(1419,118209782268057),(1420,1148520721666203814),(1421,9408902456312051024042),(1427,1153061708111732943),(1428,616563659809352239834249511062),(1442,210564866211899),(1443,116558635663509),(1445,140754200363191),(1448,1148544913472209071),(1449,963877533245440151),(1450,1139528917520294041),(1453,1153060608600015004),(1455,71939794188730202729169068),(1456,71335294344902343740719266),(1467,9335124487216131555484),(1468,76170148892979588563689624),(1470,1135028614817333413),(1473,130306423758996),(1478,1067456477726613652),(1479,1153060604774555796),(1482,968391031027605652),(1483,121510733455532),(1486,76472601789873624123146395),(1489,139101912670395),(1493,1148544913472151727),(1494,140754468831445),(1499,104465886994601),(1500,1148547112495603902),(1501,8560118008201522495624),(1503,127006345191593),(1505,16040845503),(1506,1143997876692525150),(1509,8781690634858913095846),(1511,9408879931715770310831),(1512,8634080632029593223327),(1515,9408807858725817925782),(1516,990909029164458135),(1519,140201558532279),(1520,13020618931),(1522,981888635099136155),(1523,118211795779737),(1524,846777896626626708),(1526,120960709206169),(1527,1058470720022175893),(1532,139104060408012),(1533,122604070314046),(1534,66527634685988),(1540,15435751495),(1546,1121499673255026852),(1547,986394983572717723),(1548,14361993299),(1550,1612349146919657510),(1553,14832795845),(1554,139651869827258),(1556,210021083242558),(1558,16913350765),(1559,140201558532283),(1563,15503679651),(1564,846774597823176852),(1566,117661570228421),(1568,75263712913305982071062686),(1569,101167352021140),(1570,100616656683156),(1572,584378730461783266729005514914),(1576,15772434626),(1577,7158196988744320671892),(1579,128658296529007),(1581,1589427),(1586,9445854479708478439576),(1588,8707921672961711890605),(1591,968380583385440407),(1592,208922914275453),(1594,954863182198333499),(1595,122060489138370),(1596,122608030015637),(1602,210018935758942),(1603,8781713157804248031390),(1604,1148556460089524414),(1608,1892515),(1610,129205704007829),(1612,9408902456310104449197),(1613,1062978719843958959),(1614,12214329403),(1616,103366375317668),(1618,106663500800151),(1619,25502892157),(1624,828760199246684308),(1627,15436791879),(1628,8523251547150365376687),(1633,1720503715952058462),(1634,71335294344902343807885467),(1639,1053925883809448030),(1643,1153061708312797359),(1652,25301565565),(1654,12483272825),(1658,131407344877727),(1660,103366375350441),(1662,8781708649257691013290),(1676,1121525515268055208),(1681,193520354959385),(1683,855786745887121574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2458785 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16c390883f0c15 0x3dc39185130106 0x16c11f41378e2e 0x3dc39185130e2e) (w 0x289a09cc2b30106 0x198c27f8523090a 0x11242e3801b0b7a 0xbc3838139088a)) (q (w 0x74418382b7056a 0x1b3c12d81370616 0x144c38b805b0e42 0x3dc39182b30232) (w 0x30b4117401b8106 0xefc37787b304f6 0x1b3c18486fd0036 0x144c041871700b6))) (q (q (w 0x3dc391802f0e0e 0x2b420c401b8566 0x4de2e086d70bce 0x46409b844908e9) (w 0x1a3c32086850c22 0xd6c27241378ace 0xadc0e88137088a 0x16e4183830b056a)) (q (w 0x30b408c85670d22 0x96c00d853f040a 0x16c39086cf0226 0x1c1c28980830e2e) (w 0xacc07b8723005e 0x44e44882b28037 0xb242cd84410cbe 0x1c5c02d87210036)))) (q (q (q (w 0x20c07b87230a26 0xb9c1fa87c28037 0xc74638413794c2 0x1c1c3d986ef026e) (w 0x1c5c02d8721005e 0x9c407b87230a26 0x4de041801b0fee 0x28e42b68aff0dbd)) (q (w 0x104c20a84d5014e 0x11d431e87b70c26 0x4dc37e8443078a 0x1c8415981190036) (w 0x144c041871700b6 0x3dc391802f0e0e 0x23f423783e48037 0x1a2c393405b8806))) (q (q (w 0x7141fc40838c3a 0x4de1d588ec81ef 0x150c12681c114c5 0x12640ac8275104a) (w 0x9dc1a341399412 0x150c04c887e82fb 0x12640ac81390816 0x7c41cf418b86d6)) (q (w 0x20dc14f41c191da 0x13cc1d483708387 0x6f427841d189de 0x7c602683e283bf) (w 0x28441ff810700f5 0x994048407b8806 0x13343d942058232 0x8fe5588544845f))))) (q (q (q (q (w 0x1ab436788590df9 0x1c24981d084bf 0x2c41b782f283a3 0xcaa058c0e501c2) (w 0xade1f183e5092e 0x81e24182070ccd 0x267a178ca370045 0x297c4c84301928a)) (q (w 0x12aa191c20d162e 0x2afc2f983e50c12 0x9fe13f80570bd2 0xd1e38389310df9) (w 0x20ea1d5c9510e71 0x31421f9c549077e 0xfe62458525038a 0x4de25e81370381))) (q (q (w 0x131c1fc83090df9 0x13dc05941c18566 0x184c20983570ace 0x46423a863d0f6e) (w 0xbc0e086a10252 0x1494245849907f2 0x1b7a094c2b3098e 0x1b2407781c19192)) (q (w 0xfe401781290dee 0x131c292848b0932 0x222c0e040ef8566 0x1c2419d86d1078a) (w 0xbc15980ef0e02 0x149409b849907f2 0x1732077c4c70916 0x4a600e801f0386)))) (q (q (q (w 0xa8449089450171 0x7b40f2413785d6 0x16b20e0cc2505ee 0x53435d41e58406) (w 0x3fc1ff4147828e 0x7140ba8658829b 0x5d662d820d098a 0x71612884310499)) (q (w 0x80e37e84690d59 0x1c3a17bc1671775 0x8940c3433b88fa 0x16fc27743f98452) (w 0x1c6c05880188863 0x2f41508a1d06d2 0xa9c44483608163 0x7c05f8109017a))) (q (q (w 0x2c44ea40bf9562 0x2ac408481070482 0xae409440b1817e 0xbc55880bf0332) (w 0x2c605e80b11296 0xf9205fc9510acd 0x28ca04ac09b012a 0x2e5c0cc8c690396)) (q (w 0x91c1b7849113aa 0x2134215409b8162 0x26c1078acd0212 0x7405e80b1000e) (w 0x9b425b81648137 0x232c4c3859b04aa 0x1b0443886b68163 0x72e4fe85528213)))))) (q (q (q (q (q (w 0x1bf438383090d9d 0x43437e42418d5a 0xae64cf83e2848f 0xc2617383ef0fc1) (w 0x118a1b0c27917d1 0x4f462243ef841a 0x118e00b849e8877 0x32da0efc1df16bd)) (q (w 0xde41cc446980fa 0x2f840fe8aba86f3 0x71610b81c488df 0x24a10bc3830731) (w 0x464132820500d6 0x172c2f5814e80d7 0x38c162822c829f 0x8400e821c840b))) (q (q (w 0xc6419f81a2843b 0x2aac338843c8347 0x85c47e43838806 0x19b45f742179556) (w 0x2aac47e83990476 0x120606888ba8733 0x7de2bd891503ed 0x6c615a81b10f71)) (q (w 0x94215ac5c30bdd 0x742241c273139a 0x10dc486842f032e 0x2e8c5ce8096832f) (w 0x25e21b890d085e 0xf9224bc25d0d9d 0x7844b486330ab6 0x83c26381c70a8a)))) (q (q (q (w 0x4c42ec806a8933 0x163c129406b8016 0x3420480990316 0x2eac0ac836b0e5a) (w 0x30a04cc4c704ea 0xa7c06a803705d6 0x3561078177045a 0x1f0a0bbc4430df9)) (q (w 0x62e17387e10982 0xaa415783bd0dbe 0x62e0c583bc86d7 0x2b3224fc0d701fd) (w 0x166a250c01d05d6 0x1d43c344ab843a 0x326c295896d0046 0x5c1c3812309da))) (q (q (w 0x130601783831556 0x130411d83790b75 0x1244249804c8983 0x8ea026c4c100b6) (w 0x267a02dc383158e 0xf94276846b0922 0x16c201838d070e 0x30b427b802f0732)) (q (w 0x11ac4648b6080b7 0x2aac5758add08c6 0x8c4b683791422 0x30b402d852b0a5a) (w 0x59202dc02f09ee 0x12444644125824a 0xde60f1853c8477 0x263a1c1c37109e1))))) (q (q (q (q (w 0x220c379439988ae 0x130655c860e88af 0x311442e80e10a42 0x3cc39d40e1841a) (w 0x36c08f445188a2 0x1a8c352851481b7 0x14540bf870e8987 0xc9428287230b3a)) (q (w 0x1ed43908201077e 0x329a265c25b0596 0x1c1a272c3cf038e 0x1a5c3db84e508be) (w 0x1a2c17e847489ff 0x220c3d1861d0c7a 0xbf627f8723088e 0x74c05785e50e75))) (q (q (w 0xabc1458289019a 0xf441eb853f0786 0xc941cb87411266 0x71c20e86df09fe) (w 0x17fc345861d079e 0x139434786410d0a 0x2be39182fd0e0e 0x74e00d88bf017d)) (q (w 0x9e01380cd0159 0x1b7c00d880d0e45 0x111c38381c7051e 0x2bc1e784bf0e46) (w 0x1c8c14781d2815b 0x120405783cf097e 0x2b60578565015a 0x34600880d10a65)))) (q (q (q (w 0x4542de85031071 0x11d44c985c70566 0x16242a382dd05be 0x1b7c22f870f1626) (w 0x1c1c22380d10b9e 0x83413880ad0022 0x2b60578723079e 0x2b412380f10df9)) (q (w 0x16143ae80aa81a3 0x2bc10682470e46 0xf4a055c0ad01a2 0xaa41de80431832) (w 0x1a5c30e87b70ad6 0x2b405780ab0d32 0xd4c1a489988157 0x101c03b82771362))) (q (q (w 0x19243a540ad8156 0x10c34582711886 0x159404183d3017e 0x1c340178707077e) (w 0x2be055864b12a2 0x1a2c32484b115c1 0x8c5dc8951017e 0x93403f83f502aa)) (q (w 0x2ac05683cf049e 0xbca068c0af0ab2 0x2f5c1e9804316f2 0x2eec345824b0c3a) (w 0xb9c17682ef194e 0xefc1e7856501a2 0x155428c802f0e0e 0x2bc2ac80ad001a))))))) (q (q (q (q (q (q (w 0x34641bd40d18156 0x34458a813306d6 0xf3c0578559041a 0x2b605680ab005e) (w 0xcfc10840af8a66 0x213c0fe8bdf05da 0x311421d81730f1e 0x1a2c30e83d30086)) (q (w 0x1c1c1df836b0ad6 0x9d42b180ab005e 0x82a056c0ad015e 0x190408940af8152) (w 0x3c62b580d18d1e 0xdaa056c0ad048e 0x2b605680ab005e 0x26b2068c24701a1))) (q (q (w 0x62c5458c710a4a 0xaa427b83f110ba 0xbc068856b0ace 0x1002068c0ad0156) (w 0x2f7c08ac34508b6 0x84c5ef852f02e7 0x10020c5c3f112da 0x8c25d8a7508a6)) (q (w 0x71e29785310fbe 0x3440e381730b35 0x25b20b9c0ab015a 0x3440b981c7979e) (w 0x10c2056c0ad0156 0x329c15484f7041e 0x34618e856b0ace 0x20e4a880831105)))) (q (q (q (w 0x2ac01787070916 0x159404141738aca 0x74e01787070107 0x5cc0b1875d0156) (w 0x1c1c232808282c7 0x342105c0ab005e 0x1c1c29281630aae 0x82c0558173005e)) (q (w 0x2ac01787070106 0x2ac07781d28107 0xbc12040838106 0x18c04180ad0156) (w 0x34603182408107 0x3be05680ab005e 0x15ac1548c150339 0x16d434586df0266))) (q (q (w 0x18740ff820112a2 0x1454418847d064a 0xbc38383bf1106 0x20c38780ef0156) (w 0x20e03180ad0d9e 0x10b2012c0250471 0x2ae247848d0096 0xac2056c77302b9)) (q (w 0x19f432086730f36 0x576296896c81df 0xed423882ab060d 0x9e2f2802682c7) (w 0xa7a0b9c1e50ccd 0xe741e3419d893e 0x1ef415c41d388fa 0x7fe24f82a683cb))))) (q (q (q (q (w 0x2962105c2150386 0x84e13787c5168e 0xd7a11cc1030941 0x10e404b424d81ae) (w 0x9de02b8c38812f 0x19dc23c844102f1 0xf0c49b41798232 0x8f2145c54f1592)) (q (w 0x17542e389ef03ae 0x96014802483af 0x9402280d3022d 0x159a014c1d70ba2) (w 0x11623a8a7715ee 0x13bc2e683a90385 0x9aa069c71109e6 0x15c202809f01d2))) (q (q (w 0x1a602e86b300d2 0x46443582ad008d 0x174c00780690016 0x42c2d480010bae) (w 0xefc1e283cd0cd6 0x80442f89970c5a 0x1d3433a86c10822 0x633e85df0ce6)) (q (w 0xccc6048a110df9 0x27e2ce82c080d3 0x1bba085c04f0e41 0x13c08bc7210106) (w 0x138c00482a48387 0x167403841d78922 0x9ae2408720847b 0x18a43208a710735)))) (q (q (q (w 0xe6a158c68b0d1e 0xb06314864114d6 0x1a216ec6990d36 0x1a6444f886708ce) (w 0x1c8c38384471986 0x1a638b856504d6 0x22f205dc2bb0175 0x30a2135c1c30aca)) (q (w 0x18a43cd8a71116e 0x1bf423a863f0c76 0x260c356811904d6 0x1c8c0e181a90b3e) (w 0x7f20d4c5650e0e 0x9ae10a89450d8a 0x42a0f8c40903e1 0xb9c0ab41a98352))) (q (q (w 0x7fc49541578352 0x85442781ff8256 0xd7a16fc1a905ce 0x24ac59480d70322) (w 0x55c16f825502b6 0x55e0d482e7042a 0xb7e0d482e70f85 0x2874566890f0955)) (q (w 0xc5c5ec42fd854e 0xbf617e8ca514fa 0xbf40fe83171555 0x8540ab854505be) (w 0x55e0d482e70386 0x8540ab875d1a31 0x213c0ff87c282af 0x7fe0d482e7042a)))))) (q (q (q (q (q (w 0x78c0b2875d0349 0x1f8406c80ff04aa 0x3661738215142e 0x78c0b2875d1599) (w 0x213c3e180ff054e 0x85423180d901ca 0x7fc0ab81a905ce 0xafc046802281b3)) (q (w 0x243410c83af0472 0x3642ce839f047a 0x70c10a815703fe 0x27a06cc1a905ce) (w 0x1fd40e1859d0432 0x27e0d482e701b2 0x15ac34582c10d1d 0x273412387e10552))) (q (q (w 0x225c4a2826b194a 0x36413a824f00ba 0x1c840d482e7042a 0xd0204fc707013e) (w 0x2b3407f801301ae 0x1cdc44b824f013e 0x6a417380d904ea 0x366037809f842a)) (q (w 0xb6c32282a90d0d 0x151423d87231046 0xbc1238951042a 0x55e04f80350e42) (w 0x12545a9818502f9 0x55c1648d27025e 0x70c2a2809b0146 0x36606c809f042a)))) (q (q (q (w 0x55e10a8cb91599 0x55c16489c9017d 0x364247848d182e 0x8542a2802f0e46) (w 0x27c01a8721048e 0x284417181ee81b3 0x70c04f809b1882 0x55c256818482af)) (q (w 0x3643d981e11556 0x85404f81c30a8a 0x276c20f40d984e2 0x27c06c8945039a) (w 0xf9a04fc2150386 0xbe415d8387070a 0x16ec52740d989d6 0x13c45c182ba82af))) (q (q (w 0xa44541417d85f2 0x3640ab817d0332 0x232420d82f3020a 0x83c4a2809f0d8a) (w 0x5f620184e081b3 0x21c204861703e1 0x167410c418582fa 0x19841c383e68353)) (q (w 0x2e3400c41cd86e2 0xa4c0e684f11706 0xdc004810102ae 0xa644a286c5182e) (w 0x73604f80d90536 0x13c20f0c6b907cd 0x73421e83631706 0x55c0f08009182e))))) (q (q (q (q (w 0x251401b809f0202 0x36414d86c50532 0x10dc03c8382839b 0x7840e681a90e8e) (w 0x305c01b800902ae 0xa6c08089450d8a 0x1e604f80d90532 0x150c49e843d03c1)) (q (w 0xf9a06cc0790032 0x8fc5bb866d087a 0x1e40f08a9901b2 0xe441c384f081b3) (w 0xa9a06cc1e101b2 0x83c0abc945006e 0x36603c850d01b2 0x6a64a28c17054d))) (q (q (w 0x6a42a18cfd1561 0x36603c850d01b2 0x1e541e4829d1289 0x2c3c5cb8023074e) (w 0x7360cf81990136 0x66401b82971505 0x36403c850d128a 0x106c0c282f283c3)) (q (w 0x644a2809f003e 0x6640f082a101ca 0x61603c850d01b2 0x7be03c850d0601) (w 0x166c39182b10ad5 0x17403682cd048e 0x8c0f782f302fa 0x243400c8721030a)))) (q (q (q (w 0x1c1c0cf819901ca 0x14344a280d9039a 0x1e40f082a10552 0x1b3c16e880680db) (w 0x41c2cd8723013e 0x1b40f8805d010e 0x734383809f128a 0x91c03c850d01b2)) (q (w 0x106c17940d98806 0x14344a281e101b2 0x251403682b900f2 0x13b2036c0790a1a) (w 0xf8433c8391070e 0x1b6107806c81b3 0x39603684df1191 0x31a43a883190299))) (q (q (w 0xa7c15185431562 0x6a421e41078332 0x66400b86c5052a 0x100c0728107057e) (w 0x1d4421e414d80f2 0x5c0a68a1d1562 0x39408382bf0332 0x31a2083c0790806)) (q (w 0x55c2a18ab1062a 0x66408383e111fa 0x394362840300f2 0x12441b38cc4820f) (w 0x8fa01bc037128a 0x8ec0a6cab11156 0x640be803702af 0x1b140368079020e)))))))) (q (q (q (q (q (q (q (w 0xebc236403781ca 0xfec02a821100ea 0xc4c03d8c9b07fe 0x19c400a8491062a) (w 0x240a640558806 0x1b14072803700aa 0xde0368079013e 0x156036807902ad)) (q (w 0x27c36781f10405 0x2e42dd8723006e 0x1b436280550476 0x3965d1843c80eb) (w 0x39421b88c10e41 0x1d4154872312e6 0x2e427485bb053e 0x2ac411f8009182e))) (q (q (w 0x1e436280550476 0x2601b806d0a26 0x45a01bc54303ad 0x1ea004c04f0012) (w 0x5f41f2832b0626 0xec12040558806 0x27c06089fb0806 0x15201dc1c30012)) (q (w 0x902036c54512d2 0x83c017806d013e 0xec04f81c30696 0x1a5c4a885b080db) (w 0x1c8c0048447190a 0x1b403ac721013e 0x21c2304079809e 0x30dc4ce8969091a)))) (q (q (q (w 0x1c1c04d84990a8a 0x83c036859f00f2 0x27c01d81c30696 0x284c06a403b809e) (w 0x2a82027c27b0012 0xc1c16482a70322 0x96c08c804f0552 0x1c5c26d86ad0312)) (q (w 0x1b3c10783d500aa 0x6c4a8870d013e 0x1bc383872100ea 0x70c03e803b0012) (w 0x1a442dc868d0cba 0x1c8400489510ace 0x9fa027c1c300fa 0x1f4201804f041e))) (q (q (w 0x194387404f8386 0x6c04f86cf0e1a 0x13c4a885b10ca2 0x13e08580090076) (w 0x195a032c03b0e1d 0x18401787070b32 0x1af4159832f114a 0x13c36786fd048e)) (q (w 0x6c032870d013e 0x34201dc03b0012 0xec037804f013e 0x325420d40098012) (w 0x9643d9804d00aa 0xaca01dc403099a 0x28e434885b9076e 0x1c8461680090dbe))))) (q (q (q (q (w 0x13c03e81c8809f 0x132027c6fd0806 0x12445b0404d80fa 0x10f41c3846b0836) (w 0x118c02a812301c6 0xec03e804d042e 0x1bf401dc02f0012 0x1af2026c235009e)) (q (w 0x6fa027c2b304ca 0x21b2032c2d11812 0x80454d898f134e 0x1b600486df0d9e) (w 0x2c1203ac0f500d5 0x4e203cc2710b3a 0x4ec00680990b1a 0x5ba03dc4c704ea))) (q (q (w 0x1a0442f408780fa 0x17f400486df0d9e 0x143c3838a6b0c5e 0x1c8c03d86fa8133) (w 0x2640bf801b1526 0xfa453586290d32 0xaca03dc0090e0e 0x1ec367806180c2)) (q (w 0x2643ed850e8133 0x1ee033807b00ba 0xfa4106815f02f5 0x26603d848b00ce) (w 0x19c04dc3e90771 0x97a04fc0990012 0x204c05cc6990bee 0x27c050859d0e46)))) (q (q (q (w 0x2403383e90dbe 0x1ee04c86cf00f6 0x6c3908b4510c5 0x2436f8035185a) (w 0x257204cc02f0e46 0x1b7c04c8b010172 0x24033810d07d2 0x1ee03d802f0e46)) (q (w 0x9c436780610731 0x1c8c00486df04ae 0xfa42cf8c6480c3 0x1222030c07b00c2) (w 0x113c4ae86990c52 0xfa400486df00c2 0x1ec0178723021a 0x150c055406180c6))) (q (q (w 0x27e2c981128133 0x184383810d0dde 0x240ca406180f6 0x2ae405807b8d02) (w 0x2d2c3d9818b0b3d 0x1ed2060c80b04e2 0x1ecc3518c750b66 0x202c06080ab04f6)) (q (w 0x1c8404180090dbe 0x2ac263807a8157 0x1ec4377407b80c6 0x9c439080830b3e) (w 0x143c0c540c180f6 0x3c03d80fb0182 0x18437e80ab098e 0x1ee03086fc801f)))))) (q (q (q (q (q (w 0x1cec03582cb02c5 0x3d409881130766 0x17842dc863d06aa 0x187c31187a30c2a) (w 0xacc00580090dbe 0x30614780348157 0x30438380ab1105 0xc94030804f0d7a)) (q (w 0x13e007807b0dde 0x51401a84af1775 0x96c26588490e0e 0x1b3c20e87230402) (w 0x5fc26384bf0b3a 0x1b7c377804f04f6 0x1ec00682b30012 0x267a030c00f00c6))) (q (q (w 0x143c02a80810686 0x2ae201807d1922 0x1ec007806300c2 0x111c00483f680c3) (w 0x122c07b40d18e0e 0x13a06ac5130036 0x18406a84c70156 0x8aa027c00f00f6)) (q (w 0xa245e582a918b6 0x8040c4837915b6 0x2ae00486df0d9e 0x2ddc009805303e5) (w 0x255434b86010156 0x10743918707088e 0x19c0fd859d0182 0x131c027827d1152)))) (q (q (q (w 0x144c00d848b01aa 0x24007807b00c2 0x8cc3f782b6801f 0x6f40e8899e809f) (w 0x88416389451566 0x16401780090fde 0x18605a85ba80a7 0x14030866d01b1)) (q (w 0xec2a18c5b007a 0x164029885d0456 0x3c004804f01b6 0x1c3a01ec02f00c6) (w 0x18a4320839b11aa 0x13e653868b0d1e 0x3c01e8403048e 0xbc383800900c6))) (q (q (w 0xabc078403d8e42 0x1c8412380090dbe 0x19e111830080a7 0x27cc1c681231891) (w 0x4f403383e507c6 0x242b184cd0282 0x1ec201805280f7 0xee201ec00f007a)) (q (w 0x2401e82710076 0x1b201dc063001e 0x2420e86810f3a 0xec2cf403d8e46) (w 0x1ec4562899c8077 0x1c1a01dc03b001e 0x1bf4367806506e6 0x18c00787230406))))) (q (q (q (q (w 0x14e01d80090dbe 0x91c004800f009d 0x14c390802f0e0e 0xf201dc03b00c6) (w 0x3c68c803d848e 0xec050859d00c6 0x107405c8c28809f 0x14e00486df0e46)) (q (w 0x25d463b841b1469 0xdcc1a340658882 0x2842ce872308d2 0x19412186990c52) (w 0x24391820d128a 0x18c050859d00a6 0x13e007803b009e 0x1543d98c95133d))) (q (q (w 0x1f423584cd1a32 0x18c007803b009e 0x242fa86ee8077 0x443838723088e) (w 0x1584325840a809f 0x14c2ce811680a7 0x3c01d8063009e 0xec377405384e2)) (q (w 0xcec0d086bc80ab 0x1b7c1df84cb0e1e 0x1aa2032c6cf0012 0x19402a406d8986) (w 0x14c367820100da 0x4400486df0e0e 0x96c00780630076 0xec008806300da)))) (q (q (q (w 0x14c3678201001e 0x1c8a008c0090dbe 0xd4007807901a2 0x1dc438b40358022) (w 0x6c16586bd0292 0x1c3c00486df0402 0x3c01a86cf0d02 0x26c02640358022)) (q (w 0x1bf201dc0090d9e 0xacc08c8327045e 0x20c377803b04e2 0x1c840178707001e) (w 0xee007870f006a 0xca026c00f0e1d 0x8340348b4b07d6 0x44377803d04e2))) (q (q (w 0x3c00487210106 0x13401a803b0b3e 0x5241db869e8067 0x10741008849036a) (w 0x1ec43e982570d9e 0x167c02680330806 0x6c377803b0e46 0x20c00880090dbe)) (q (w 0x233a019c0350e42 0x1c3c386810d078a 0x3c01787070dfa 0x1c3a01ac0110036) (w 0x1bc38386fd15d2 0x91c36d86990c52 0xd400487230066 0x13a01ac011001e))))))) (q (q (q (q (q (q (w 0x27c383403b810e 0x44019806f0dde 0x235c47f80e0807b 0x24e40fb8cf503da) (w 0xefc390859d11da 0xd401d870d0106 0x3c01e844104f6 0xcc008806f0e0e)) (q (w 0x53c253403d8dde 0x11d41b28449069a 0x63408c88cd0e1e 0x136c1db835b031e) (w 0x16e4356871709b2 0x1a4444f865d0c82 0x28e4345868d0d1e 0x1f4390805b055e))) (q (q (w 0x1bc383803b007a 0x9ec01a801b0e1a 0x2436f803302d2 0x260318011001e) (w 0x25b2007c0a9082d 0x2df2008c59519ae 0x9dc5888b550576 0x1c6200dcbe7071a)) (q (w 0xce00486e1105a 0xc41ae8359015d 0x1c343168ccf0063 0x184c20984150066) (w 0x3222019c02f0e0e 0x12417940358012 0xa7c12682a68077 0x4c07f403d8c9e)))) (q (q (q (w 0xd2024cacd034a 0x15140978165096e 0xd610a82e704aa 0x854173826d049d) (w 0x1240ce4035806a 0x222401e4049959a 0xb9c01a802f0092 0x8745304035842a)) (q (w 0x84173820b03ce 0x1aba01ec035005e 0x110439283351452 0xf40f38a6100ee) (w 0xbc01082e70416 0x2042024c009006a 0xf403b80490756 0x2c6453082570882))) (q (q (w 0xbc10581e303ce 0xf601a802105ce 0xa9c30780d70185 0x56c0f18161053e) (w 0xd400e803d04aa 0xd61738215005e 0x2fb201ec0090b45 0xdc2a2401b8036)) (q (w 0x1d8c1e685a4806f 0x166a024c62d090e 0x12f2026c96d14ca 0x4045f2404f815a) (w 0x106c179824f045a 0x9b4106894503fa 0xae2017c46b005e 0x1052029c99f09a6))))) (q (q (q (q (w 0xb401585410be2 0x16c2015c979078a 0x2b72016c675050e 0x2426840558916) (w 0x18e00484c880b7 0x1032032c009081d 0x2438f40698012 0x1be00485a080db)) (q (w 0x22b203cc0090501 0x24259407b8012 0x20e00489ca80fb 0xea004c009034d) (w 0x1641e0403b98de 0x26e2158706810f 0xd0c5e58bc30801 0xbfc129854317c2))) (q (q (w 0x108c383409f82b2 0x27e03b809e8153 0x1b204bc21b012d 0x9cc04f40ab892e) (w 0x2b61368152813f 0xc8a057c01711d1 0x2f8424140b584de 0x30610a83088173)) (q (w 0x68a068c2f500d9 0x150c0ba40d58922 0x1c1a184b481af 0xda438340d9891a) (w 0x3861b7870681b7 0x1c1a071c4590e0d 0x117438340e586da 0x3d6219870681e3)))) (q (q (q (w 0x1c1a07bc42f0e0d 0x10d438340bd817a 0x3fe60b870681f7 0x1c1a083c4250e0d) (w 0x1044062410b8852 0x4362088370818b 0xdda089c41106e9 0x104406441178822)) (q (w 0x30e20880c28193 0x12001c4110005 0x5c04440058822 0x3561a180d48113) (w 0x48e58b81e9018d 0x4c624285170671 0x8dc0a581ad0091 0x2d4407e80228093))) (q (q (w 0x3f60e38a0f0b36 0x9bc4e682ff0131 0x266247848d041a 0x9bc37e84f90d59) (w 0x8341e980430c6e 0x19cc40086750f46 0x1bbc2a4867d0c82 0x32442c0844b025a)) (q (w 0x4e610680fd177e 0x11dc2e9834f008d 0x13ec08c8d230b5e 0x91c3568a7b09fa) (w 0x177c32087170dfa 0x154c339867d1002 0x151404c863304ae 0x83407e8bbf025a)))))) (q (q (q (q (q (w 0x1b45808139079e 0x14bc0e38114808f 0x20ac007411597be 0x81c10489d713d2) (w 0x19cc51d86131002 0x11fc1e285490cea 0x91c36f84fd09f6 0x1b408a87170dfa)) (q (w 0x2c04096804705ce 0x2d40258360808f 0xe9403281df03b6 0x12440fe840107fa) (w 0x298410689db0a8a 0x2d64b6859b17be 0x5408f800300c1 0x124c09584f3021a))) (q (q (w 0x4940b28213000e 0x1cc03f824f04da 0x14ac2dd858f14ea 0x192c106812d016a) (w 0x31400981da8007 0x2f7c173858f074a 0xbcc05884010202 0x25144ed841b03fa)) (q (w 0x834096864b0006 0x2c03a400392da 0x27f436f86bd0d5a 0x16e433e86410bbe) (w 0xfa411a81cb0cfe 0x2f7c1ca8a6100da 0x243426040078b36 0x8b4102813d0282)))) (q (q (q (w 0x9b4106857f1942 0xc6c03282108017 0x10ea009c545092a 0x4e10680130a42) (w 0xf9c02683130929 0x341fc8bbb015a 0x2a3c009854500c6 0x9b40058577058a)) (q (w 0x13dc001820d000e 0x1bba003c96d0022 0x1c4cd80118c36 0x1e036896d025a) (w 0x4e1d680770801 0x11e2026c01100d9 0x128c06f849d069a 0x191c3b786410e1e))) (q (q (w 0x19d433d867d0266 0x2c1ed81cb0462 0x83400b82c317f2 0x2e036870d09ee) (w 0x1af4252816b0619 0x1c5c3878bfd01be 0x19ec33f876f0b72 0x125421d89fd0396)) (q (w 0xaa4190832907ba 0x24345fc857f0726 0x1342a283fb0016 0xeb41d183a90026) (w 0x1b400385130a6e 0x83409680030e1a 0x192a003c96d09ee 0x1c005cc2d007a))))) (q (q (q (q (w 0x8941794007808e 0x541c380c50afe 0x78c46284f1021a 0x12440fe846f04aa) (w 0x4b42968c870a8a 0x2edc00e8021041a 0x49c33e401385da 0x48c03689fd0aa6)) (q (w 0xbb45db859b0882 0xab436b84dc809b 0xc2c18682cf050a 0x177c2dc809102da) (w 0x19d433e867f0cb6 0x4642a9810f09fa 0x1ab438786df0d7a 0x231412b805d0e2e))) (q (q (w 0x7ac0f388af04aa 0x1c34036804d0a26 0x48c5db800b0026 0x4b400381cf05da) (w 0x1e02384f7041a 0x1ab4123867700d9 0x1354103800e8017 0x5141738c1d0dbe)) (q (w 0xcf402e8251049e 0x1dbc4008a7b14d6 0x19ec339826f0c26 0x13f42a4800b0cea) (w 0x91c38783c509f6 0x83409687170dfa 0x2e0368007008e 0x3e15e820f1611)))) (q (q (q (w 0x11e0548c790215 0x8a026c1030189 0x161a032c0f101c6 0x2b6a03acaf30606) (w 0x2d1c116823104da 0x1fe15e88c50f8a 0x24600e89470251 0x147457987cb0e75)) (q (w 0x45407e40b18b0e 0x12341a1831e816b 0x149c07284ec81c7 0x3fc15240fd8916) (w 0x45a07fc5430922 0x3940544101870e 0xe601c860e8153 0x5ca072c00b0d9d))) (q (q (w 0x52c26a83cb0622 0x1124254803f0b96 0x19cc33a8d2302f2 0x4c433e86410bbe) (w 0x154c33d876f060a 0x2b9c0b581f4807f 0x17bc16985a700be 0xfc2de85c30b8e)) (q (w 0x13f437e80e5060a 0x2ff427d813114f2 0x1c5c38786ad1036 0x1dbc3a688010b72) (w 0x154c33d86730cfe 0x15f201fc70d025a 0xb0c1b0405f80de 0x40e04880c281cb))))))))) (q (q (q (q (q (q (q (w 0x11a085c1510389 0x11e2be85ab057a 0x4360068063030d 0x16400c814113f9) (w 0x28941f7822d0456 0x1b4055820d04ae 0x60c0aa8a8e821f 0x4560068063021a)) (q (w 0x83402b82571961 0x2e208bc0ab0492 0xbcc06e809d02e2 0x4f41f38329139a) (w 0x92402b83ef022e 0x10dc055820d04ae 0x1a41f1409d821e 0x1a408581e48173))) (q (q (w 0xaf402f40dd886e 0x8a44b481148217 0x17c03785791706 0x2744fe820d0a8a) (w 0x10dc12b80ab00da 0x314c0624117821e 0xca40fe813505e6 0x54106843b07ce)) (q (w 0xe41258bd6802b 0xbb401780151776 0x2b409682e705de 0x95c10680b500c6) (w 0x43c0068117086e 0x1b404e89fd0156 0x7e457c810c802b 0x1c05a8015176e)))) (q (q (q (w 0x8342a2847b002e 0x1b404e89fd022e 0x37408782570156 0x1b4087809d13fa) (w 0xf9a003c2570156 0x50a00acac312d2 0x224577805b0716 0x15c107800f04ee)) (q (w 0x26fc52c400f97da 0x4f401b4017841e 0x2ec02c807913e2 0x83c58685510a0e) (w 0x3e4413402f857a 0x14940274037941a 0x326410840398166 0x10144f9832b0626))) (q (q (w 0x21c2a8404f97ce 0x4c00140878afe 0x1b7a001c20d0eba 0x21c436f401384be) (w 0x154c339879b0113 0x1f204ec06d000e 0x83c27b87eb118e 0x1c2a986750c8e)) (q (w 0x59a055c57f00da 0x2b62b98181025e 0x2dc059c0c30929 0x4b4010801d0ef6) (w 0x89c09e82f68043 0x1a2422a40ad815a 0x84056807900f6 0x54561806307ce))))) (q (q (q (q (w 0x2ac5f68545001a 0x17c0ec857f041e 0x19d43238a68802b 0xc8403e40218aa6) (w 0x1c27b80218042 0x283a03cc57f00da 0x38c1c48113084e 0x2ae0968c91133e)) (q (w 0x1b7c64e82010091 0x19d443b874d0e1e 0x154c33f85b90ce6 0xf9c36780ab0e1a) (w 0x29a2024c4f7025a 0x19d432380490642 0x1c00a80790aa6 0x17c2bf84f700da))) (q (q (w 0x17404786ac802b 0x1ab41f686bc8093 0x10c43b81331942 0x15143f58ac307ce) (w 0xfbc2a9867d0bbe 0x15fc27b8015041a 0x28200ac06d000e 0x1e600a805f80de)) (q (w 0x7408e80c901cd 0xc4c2a280370fb2 0xbc05c83e70922 0x4b42a88059010e) (w 0x27cc00780a4805f 0x3e2bf8a970626 0xc8400783a10e1d 0x1e42a986750c8e)))) (q (q (q (w 0x15fc27b806d000e 0x3e5f6807d002a 0x3c0438511005d 0x1c0a007c01500f2) (w 0x2200ac443088e 0x83c4f880098282 0x260048230805f 0x19cc3cd84471909)) (q (w 0x3c07b87230aa6 0xba01bc00700da 0xbe21b890d012e 0x44c00f83a711bd) (w 0x4fc004405981c6 0x81c55340098462 0xd6401880cb0b5e 0x1cd40158413082a))) (q (q (w 0xf1453586ab01d6 0x1c3400a839b08ea 0x19d43098235089a 0x19f432086731002) (w 0xae003806d0aa6 0x3c07b809d0e45 0x1e601b88eb0063 0x2f4412280c30f91)) (q (w 0x8ac18d83fb07fe 0x3dc04b8051133e 0xc41ed820d0872 0x6ac07b802b00f2) (w 0xae007890d006e 0x100422087af1789 0x329416482e3135e 0x2bc2678091091a)))))) (q (q (q (q (q (w 0x834118813f11d6 0x264c08884748063 0x1e6c223839701e6 0x1e633e86410ce6) (w 0x19dc224844500d5 0x42403c86b30dca 0x19f42ef86730f36 0x2ca035c67f0b72)) (q (w 0x23ac05780910062 0x1a409f83e900d6 0x3dc01583e50462 0x83411a81ab0872) (w 0x33e42a986730f36 0x3c036890d006e 0x2ff4355402b800e 0x1f9c475806a8063))) (q (q (w 0x2b1c11881330062 0x1904015832107be 0x83467c85530cfa 0x1b40038037046a) (w 0x24340d5843701ee 0x541c7402b801e 0x29c16487af0e06 0x98200ac0af099e)) (q (w 0x1c0c37286c1078a 0x10743d7871d0da6 0x19cc309879b002a 0x2ba00ac5530cea) (w 0xc610789f10206 0x46c000812117f9 0x1c7436986e508fe 0x19cc3cd874d0f5e)))) (q (q (q (w 0xcac018854b083a 0x39400a8be70642 0x1c015805707de 0x10e448680f700da) (w 0x30a000c00f086e 0x6e417c88c505d6 0x1ec03181670302 0x234028899f002e)) (q (w 0x243407b820f012e 0x1d3400680130872 0x1c00785530ce6 0x2340b2401580da) (w 0x5e48680970182 0xf1422182070065 0x25a400b86df0dfa 0x8d41068cf90a8a))) (q (q (w 0x24340d580f7002a 0x42a986730cea 0x5e0368007001e 0x1ab433b87ad011d) (w 0x5c2a9867d0bbe 0x1c007804307b6 0x1d34009401780da 0x202009c5530ce6)) (q (w 0x3dc02c834307b2 0x9439e402b886e 0x3274387856f0126 0x112422283510dbe) (w 0x1d3433b8119119a 0x19f432085df0ce6 0x1b3c01f86ad0aa6 0x316c18780130056))))) (q (q (q (q (w 0x1b4003802f0012 0x3c000890d01ee 0x2c0204013802e 0x1b400b8013041a) (w 0x29ec37e40138002 0x4041d880178666 0xbac2c785910186 0x2bc2678b8f185e)) (q (w 0x1ff437e4025841e 0x123404a82f3014e 0x15c2f48545158e 0x5c25a402b9922) (w 0xcb4648802b0a86 0x184c3a68801004a 0x1c2a986750ce6 0xeec21c80f700da))) (q (q (w 0x39402d83ef086e 0x40098057121a 0x1d341964001801e 0x364107854b0ce6) (w 0x2f9c563832b0a8a 0xfbc072805b0002 0x1b4003801300ae 0x60078437121a)) (q (w 0x314200801f00a9 0x17c0004013809a 0x144c0ee80d0802f 0xc641a184ed00c6) (w 0x15140338081043e 0x267c24888cb002a 0x2434284819707b6 0x3c00b800d0002)))) (q (q (q (w 0x1843994015800e 0x7e034808507ca 0xd0c5bb819301ad 0x9662d85430a4a) (w 0x16ec5eb819316ed 0x1b7a015c543104e 0x1b3c339874d10be 0x6e4277806100ba)) (q (w 0xc40cd832c8063 0x18c015801d02ce 0x316c002801f004a 0x3dc01780090a86) (w 0x243428481970142 0x10e408f800d0002 0x5c2a986730e9a 0x54003800f00da))) (q (q (w 0x25140348052800b 0x65c002820d0006 0x4007890d0a12 0x14fc20c4003802e) (w 0x51c0bb837e800b 0x1b3c43b8005046e 0x13c41ca847b06ae 0x8c16480a709ce)) (q (w 0x24f404680af0b76 0xfbc0d580f7026e 0x19d4309805701ca 0x19f432086730e9a) (w 0x142421b804f0aa6 0x43ae806d000e 0x2c240dd8133002e 0xcb4007890d0006))))))) (q (q (q (q (q (q (w 0x15c07283ef0eba 0xc2a986730e9a 0x1c0078001121a 0xe4196400580da) (w 0x1d340028543041e 0x13c02d85530ce6 0xc02b83ef01ca 0x10dc0008509002e)) (q (w 0x1b4003800f121a 0x16e406f83068003 0x1b7a001c5530cfe 0x1c1548003193a) (w 0xe00082bd00da 0x1639182d10dbd 0x10dc0238b831759 0x154c339879b0112))) (q (q (w 0x1b4003872300de 0x260008a25057a 0x15140fe801305e5 0xaf44ed89450836) (w 0x82006c20d058a 0x1a40f2846b0016 0x289421b806d000e 0x2e00080030012)) (q (w 0x89408a80490145 0xc841f380430452 0x153433e85df007e 0x2c00680b50a8a) (w 0xc1068009025a 0x289421b806d000e 0x1fac51d40038002 0x1b3c194820118b6)))) (q (q (q (w 0x4b41e2805707ce 0xaf45f686fd0dbe 0x289421b80030012 0x1dd2004c00100da) (w 0x4cc46583e708f6 0x19d432380090492 0x10dc00180570aa6 0x1c0368001144a)) (q (w 0x14845a38a1a8003 0x1e063807e8007 0x2efc3ed81050381 0x1e10780068013) (w 0x2e18581af060d 0x12a006c2bd0af5 0x32442a28003091a 0x42c1c88019066e))) (q (q (w 0x448a82bd041e 0x1952001c06f001a 0x152423f86750c8e 0x334564400d8e2e) (w 0x16f41558289051a 0x234403a80b109ae 0x19cc3d186010f36 0x13ec27e85490cea)) (q (w 0x1c5c00286df001a 0x400187230dde 0x1b3c16480068007 0xb843cf85870dfa) (w 0x234438b86df0e1e 0x462b86730f36 0x1b42a487230006 0x3ec07a8b5a8007))))) (q (q (q (q (w 0x9c2284005954a 0x21c422383f31406 0x19d4309800515e6 0x1e6c32083970a92) (w 0x1bbc2a486730cfa 0xc03787230002 0xa4145400380da 0x5145838400800b)) (q (w 0x4b2003cb1700ee 0x1b400080030022 0xe1df893e8003 0x3607080d5063d) (w 0x2a408380bd0045 0x49458b400f80ca 0xe0433a40118246 0x3f417840138a92))) (q (q (w 0x15a40d9849a802b 0x11cc0e940178a06 0x2b8c15a800a8033 0x16e400c80ed05b2) (w 0x191c3db80170cfe 0x75433a8a4108fa 0x19cc3cd867b0ede 0x435f400b8a96)) (q (w 0x66000843e802f 0x1c8200ec0010e01 0x4379401f8002 0x8e00086b08043) (w 0x1b42012c0010079 0x43f740278002 0xae0008c2c8053 0x1082017c0010105)))) (q (q (q (w 0x45be40318002 0xde00084568067 0xba000c0010069 0x2c9c1748c2f02ba) (w 0xd61728a7e805f 0x1ff4535897d0fcd 0xf6012802e8073 0x1b52008c0110491)) (q (w 0x33a42a5403f8662 0x4e00986ee8083 0xfa020c041003d 0x1edc2b48907055e) (w 0x5a01fc9510c8e 0xc440c401784ce 0x9a018c04104ba 0x104013c03104ba))) (q (q (w 0x1e003870e8063 0x1dbc3cd84411852 0xb4433d86730d26 0x10e36f87230a92) (w 0x9241f7803317b1 0x19d4004803e808f 0x23bc00e40098a92 0x30f402380090042)) (q (w 0x1f6c61284b9098a 0x26404f8159177e 0x1ab2004c0310086 0x104004801d84d2) (w 0x2413386bc8013 0x2b1c46540098082 0x6c014803300fa 0x86106824907de)))))) (q (q (q (q (q (w 0x1e8c3db8ca7006d 0x4b401085490cea 0x2602080270012 0x240208ced002d) (w 0x10413480228013 0xfba004cced0012 0x28fc2f44017947e 0x8613c8009041e)) (q (w 0x161a011c2e500e5 0x1cac39c4005800a 0x9e004820f0036 0x34c576849301fd) (w 0x19cc56d87230f36 0x152c15d89f1005e 0xe3427b802b0d9e 0x27b45ca80270e56))) (q (q (w 0x83c02b801b0022 0x1a008c0250012 0x19ec3b7812300ca 0xb5400240078a92) (w 0x1b3a002c08b04ba 0x16e41cb8005000e 0x1e8c3cd874d0c82 0x19d4339867d0cfe)) (q (w 0x1c8c377854901de 0x1e00883e9025a 0x1c009c08b0025 0xdf42d740078022) (w 0x33c2f381b70826 0xe42b58443078a 0xa0c37e85670ffa 0xbec37e40118012)))) (q (q (q (w 0x18aa00dc723000e 0xb9c0388a6f00e6 0x6e096801a804f 0x184c40086410021) (w 0x19d4339867d0f6e 0x1e00d80070a92 0xb9c2008bfb0e45 0x1dc01a89ff0592)) (q (w 0x241078b171322 0x54015401184de 0x1edc2b3801589ee 0x1c01185490cea) (w 0xaa42e2401b8012 0x83c2a488190ce6 0x2401280270e46 0x1c008801b0006))) (q (q (w 0x2c6c2e64003802e 0x20641548b0915b6 0x13dc015848b146e 0x1c0018021041e) (w 0x19d43db85670012 0xc010872b0a96 0xe5c00286c68023 0x1d3432085b905f6)) (q (w 0x19f433f87a30f36 0x152400186750ce6 0xea001c0110dde 0x36c15d801909ea) (w 0x3c4611809b001a 0x3a405e8003001e 0xac00a848b146e 0x44003820f09ee))))) (q (q (q (w 0x20cc09687230012 0xc00880128007 0x740054003803e 0x5a4001870f0e46) (w 0x1e01e8008800b 0x1c37e802d0a91 0x4b4387850108fa 0x20cc4a88005000f)) (q (w 0x11416b870e800b 0x1ab439181190362 0x19042dc89fd0006 0x19f433f87b70f36) (w 0x142a486750ce6 0x98c39c400b8006 0x2a000c9510002 0xc4fe8739000e))) (q (w 0xc0048001000a 0x22000c00b000a 0x1edc05f800115fa 0x1b400f85490cea) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h32 h36 h44 h46 h48 h50 h52 h56 h58 h59 h61 h64 h90 h100 h105 h114 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u57 Z1229 57),(R (R Z2222 u105 105) u123 123),Z3591⟩,⟨(R Z521 u67 67),(R Z1426 u96 96),(R u57 (R u50 Z2496 50) 57),Z3866⟩,⟨(R u71 Z726 71),(R u32 Z1595 32),(R u50 Z2770 50),Z4130⟩,⟨Z1000,(R u6 Z1924 6),Z3211,Z1000⟩⟩,⟨⟨(R u71 Z313 71),(R u90 Z1301 90),Z2317,Z3713⟩,⟨Z577,(R Z1477 u125 125),Z2594,Z4017⟩,⟨(R u1 Z795 1),Z1693,Z2824,(R (R Z4163 u56 56) u120 120)⟩,⟨Z1048,(R u71 Z1988 71),(R (R (R Z3315 u96 96) u112 112) u120 120),Z1048⟩⟩,⟨⟨(R Z417 u105 105),Z1351,Z2382,Z3762⟩,⟨(R Z627 u69 69),Z1517,(R Z2644 u123 123),Z4047⟩,⟨(R u90 Z882 90),Z1784,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u90 Z882 90)⟩,⟨(R u70 Z1095 70),(R u57 Z2072 57),Z3376,(R u70 Z1095 70)⟩⟩,⟨⟨Z484,Z1384,Z2424,Z3823⟩,⟨(R u70 Z676 70),Z1553,Z2732,Z4087⟩,⟨Z942,Z1880,(R (R Z3101 u122 122) u123 123),Z942⟩,⟨(R u71 Z1146 71),(R (R Z2164 u105 105) u122 122),Z3439,(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z1235 57),Z2265,Z3614⟩,⟨(R Z526 u67 67),(R Z1450 u61 61),(R u57 Z2505 57),Z3875⟩,⟨(R u71 Z732 71),(R (R u32 Z1611 32) u64 64),Z2788,Z4138⟩,⟨Z1004,(R u70 Z1941 70),(R (R (R Z3234 u59 59) u61 61) u64 64),Z1004⟩⟩,⟨⟨(R u1 Z376 1),(R u90 Z1312 90),(R (R Z2327 u105 105) u125 125),Z3719⟩,⟨Z590,Z1481,(R (R Z2618 u52 52) u59 59),Z4026⟩,⟨(R u65 Z828 65),Z1724,Z2845,Z4167⟩,⟨(R Z1056 u69 69),(R u71 Z2000 71),Z3319,(R Z1056 u69 69)⟩⟩,⟨⟨Z448,Z1360,(R u48 Z2386 48),Z3778⟩,⟨(R Z632 u69 69),Z1534,(R (R (R Z2694 u100 100) u114 114) u120 120),Z4068⟩,⟨Z907,(R (R Z1795 u67 67) u100 100),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z907⟩,⟨(R u70 Z1102 70),(R u57 Z2080 57),Z3384,(R u70 Z1102 70)⟩⟩,⟨⟨(R Z496 u3 3),(R u32 Z1394 32),(R Z2430 u112 112),Z3835⟩,⟨Z686,Z1575,Z2739,Z4114⟩,⟨Z951,Z1886,(R (R (R Z3180 u58 58) u61 61) u64 64),Z951⟩,⟨(R u71 Z1153 71),Z2170,Z3488,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u121 (R u90 Z1251 90) 121),Z2276,Z3620⟩,⟨(R Z552 u44 44),Z1456,(R u121 Z2531 121),Z3879⟩,⟨(R u48 (R u32 Z749 32) 48),Z1661,(R (R Z2805 u114 114) u120 120),Z4155⟩,⟨Z1032,(R u70 Z1951 70),Z3247,Z1032⟩⟩,⟨⟨(R u1 Z385 1),(R (R u90 Z1320 90) u122 122),Z2362,Z3733⟩,⟨Z610,Z1490,Z2626,Z4030⟩,⟨(R u65 Z837 65),(R (R (R Z1745 u66 66) u100 100) u114 114),Z2850,(R u65 Z837 65)⟩,⟨(R u6 Z1073 6),Z2005,Z3331,(R u6 Z1073 6)⟩⟩,⟨⟨(R u90 Z457 90),(R Z1372 u123 123),(R u48 Z2390 48),Z3786⟩,⟨(R u6 Z647 6),(R u32 Z1538 32),(R (R (R Z2699 u100 100) u114 114) u120 120),Z4075⟩,⟨Z926,(R u36 Z1812 36),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z926⟩,⟨(R u7 Z1120 7),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3412,(R u7 Z1120 7)⟩⟩,⟨⟨Z504,(R u90 Z1405 90),(R u48 Z2444 48),Z3854⟩,⟨(R u7 Z697 7),(R Z1581 u96 96),(R Z2750 u125 125),Z4120⟩,⟨Z980,(R Z1900 u69 69),(R (R (R Z3184 u46 46) u58 58) u64 64),Z980⟩,⟨Z1163,(R (R Z2195 u44 44) u59 59),Z3559,Z1163⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u121 Z1258 121),(R (R Z2301 u46 46) u61 61),Z3707⟩,⟨Z562,Z1466,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3883⟩,⟨(R u48 (R u32 Z758 32) 48),(R u65 Z1679 65),Z2819,Z4159⟩,⟨Z1039,(R u7 Z1968 7),(R (R Z3260 u123 123) u125 125),Z1039⟩⟩,⟨⟨(R u65 Z402 65),(R Z1345 u59 59),Z2374,Z3756⟩,⟨Z618,(R u90 Z1512 90),Z2636,Z4038⟩,⟨(R (R Z866 u2 2) u26 26),(R u36 Z1752 36),(R Z2856 u120 120),(R (R Z866 u2 2) u26 26)⟩,⟨(R u70 Z1086 70),(R (R (R (R Z2062 u72 72) u100 100) u112 112) u120 120),Z3339,(R u70 Z1086 70)⟩⟩,⟨⟨(R u90 Z466 90),(R u32 Z1380 32),Z2419,Z3792⟩,⟨(R u70 Z668 70),(R u32 Z1544 32),(R Z2721 u61 61),Z4081⟩,⟨Z933,Z1860,Z3097,Z933⟩,⟨(R u7 Z1130 7),Z2154,Z3425,(R u7 Z1130 7)⟩⟩,⟨⟨Z512,(R u90 Z1415 90),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3861⟩,⟨(R u71 Z717 71),(R Z1585 u96 96),(R u50 Z2758 50),Z4126⟩,⟨Z992,Z1905,(R (R Z3205 u122 122) u125 125),Z992⟩,⟨(R (R (R Z1213 u72 72) u96 96) u120 120),Z2214,Z3577,(R (R (R Z1213 u72 72) u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z1231 57),Z2252,Z3593⟩,⟨(R Z522 u67 67),Z1428,(R u57 (R u50 Z2497 50) 57),Z3868⟩,⟨(R u71 Z727 71),(R u32 Z1599 32),(R u50 Z2771 50),Z4131⟩,⟨Z1001,(R u70 Z1935 70),Z3231,Z1001⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u90 Z1303 90),(R (R Z2323 u105 105) u125 125),Z3715⟩,⟨Z578,(R Z1478 u125 125),(R (R Z2615 u52 52) u59 59),Z4021⟩,⟨(R u1 Z798 1),(R u50 (R u36 Z1705 36) 50),(R Z2831 u56 56),(R (R Z4164 u56 56) u120 120)⟩,⟨(R Z1051 u69 69),(R u71 Z1994 71),(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z1051 u69 69)⟩⟩,⟨⟨Z421,Z1353,(R u48 Z2383 48),Z3763⟩,⟨(R Z628 u69 69),(R u90 Z1525 90),(R Z2645 u123 123),Z4063⟩,⟨(R (R Z894 u66 66) u114 114),Z1786,(R u121 Z2943 121),(R (R Z894 u66 66) u114 114)⟩,⟨(R u70 Z1097 70),(R u57 Z2074 57),Z3378,(R u70 Z1097 70)⟩⟩,⟨⟨Z490,Z1385,Z2425,Z3824⟩,⟨(R u70 Z677 70),Z1571,Z2733,Z4088⟩,⟨(R Z945 u67 67),Z1881,(R (R Z3102 u122 122) u123 123),(R Z945 u67 67)⟩,⟨(R u71 Z1148 71),(R (R Z2166 u105 105) u122 122),Z3441,(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z1237 u26 26),(R (R Z2271 u100 100) u112 112),Z3615⟩,⟨Z527,(R Z1451 u61 61),(R u121 Z2525 121),Z3876⟩,⟨Z735,(R (R u32 Z1612 32) u64 64),(R (R Z2800 u114 114) u120 120),Z4139⟩,⟨Z1013,(R u70 Z1946 70),(R (R Z3236 u59 59) u64 64),Z1013⟩⟩,⟨⟨(R u1 Z379 1),(R (R u90 Z1317 90) u122 122),(R (R Z2328 u105 105) u125 125),Z3721⟩,⟨Z599,(R u32 Z1483 32),Z2621,Z4027⟩,⟨(R u65 Z830 65),(R (R (R Z1742 u66 66) u100 100) u114 114),Z2846,(R u65 Z830 65)⟩,⟨Z1057,(R u71 Z2002 71),Z3320,Z1057⟩⟩,⟨⟨(R u90 Z450 90),Z1365,(R u48 Z2387 48),Z3780⟩,⟨(R u6 Z635 6),(R u32 Z1535 32),(R (R Z2695 u114 114) u120 120),Z4071⟩,⟨Z913,(R (R Z1797 u67 67) u100 100),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z913⟩,⟨(R u70 Z1103 70),(R u57 Z2081 57),Z3385,(R u70 Z1103 70)⟩⟩,⟨⟨(R Z500 u3 3),Z1395,(R Z2431 u112 112),Z3837⟩,⟨(R u7 Z691 7),Z1576,Z2745,Z4117⟩,⟨Z952,Z1889,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z952⟩,⟨(R u71 Z1155 71),(R (R Z2191 u44 44) u59 59),Z3501,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 (R u90 Z1252 90) 121),(R (R Z2297 u46 46) u61 61),Z3623⟩,⟨(R Z553 u44 44),Z1457,(R u121 Z2532 121),Z3880⟩,⟨(R u32 Z751 32),(R u65 Z1670 65),Z2806,Z4156⟩,⟨Z1034,Z1952,Z3257,Z1034⟩⟩,⟨⟨(R u1 Z386 1),(R (R u90 Z1321 90) u122 122),Z2363,Z3735⟩,⟨Z612,Z1491,Z2627,Z4031⟩,⟨Z845,Z1746,(R Z2853 u120 120),Z845⟩,⟨(R u6 Z1074 6),(R u48 (R u36 Z2016 36) 48),Z3333,(R u6 Z1074 6)⟩⟩,⟨⟨(R u90 Z459 90),(R Z1373 u123 123),(R u48 Z2392 48),Z3787⟩,⟨(R u6 Z650 6),(R u32 Z1540 32),Z2700,Z4076⟩,⟨Z928,(R (R (R u36 Z1820 36) u44 44) u52 52),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z928⟩,⟨(R u7 Z1126 7),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3417,(R u7 Z1126 7)⟩⟩,⟨⟨Z506,Z1409,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3858⟩,⟨(R u7 Z701 7),(R Z1582 u96 96),(R Z2751 u125 125),Z4121⟩,⟨Z981,(R Z1901 u69 69),Z3198,Z981⟩,⟨(R u32 Z1168 32),Z2201,Z3572,(R u32 Z1168 32)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u121 Z1260 121),Z2304,Z3708⟩,⟨Z563,Z1468,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3885⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u65 Z1682 65),Z2820,Z4160⟩,⟨Z1041,(R u7 Z1971 7),(R (R Z3263 u123 123) u125 125),Z1041⟩⟩,⟨⟨(R u65 Z405 65),(R Z1346 u59 59),(R Z2377 u112 112),Z3758⟩,⟨Z619,(R u90 Z1513 90),Z2639,Z4042⟩,⟨Z872,(R u36 Z1754 36),(R Z2857 u120 120),Z872⟩,⟨(R u70 Z1089 70),(R (R (R (R Z2063 u72 72) u100 100) u112 112) u120 120),Z3341,(R u70 Z1089 70)⟩⟩,⟨⟨(R Z469 u66 66),(R u32 Z1381 32),Z2420,Z3803⟩,⟨(R u70 Z670 70),Z1547,(R Z2722 u61 61),Z4084⟩,⟨Z935,Z1866,Z3098,Z935⟩,⟨(R u71 Z1139 71),Z2156,Z3433,(R u71 Z1139 71)⟩⟩,⟨⟨Z513,(R u90 Z1416 90),Z2488,Z3862⟩,⟨(R u71 Z720 71),(R u32 Z1588 32),(R u50 Z2759 50),Z4127⟩,⟨Z993,(R u6 Z1909 6),(R (R Z3206 u122 122) u125 125),Z993⟩,⟨(R (R (R Z1214 u72 72) u96 96) u120 120),(R (R Z2217 u105 105) u123 123),Z3578,(R (R (R Z1214 u72 72) u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z1232 57),Z2253,Z3596⟩,⟨(R Z524 u67 67),Z1430,(R u57 Z2499 57),Z3873⟩,⟨(R u71 Z729 71),(R (R u32 Z1609 32) u64 64),(R Z2777 u56 56),Z4134⟩,⟨Z1002,(R u70 Z1938 70),(R (R (R Z3232 u59 59) u61 61) u64 64),Z1002⟩⟩,⟨⟨(R u1 Z370 1),(R u90 Z1307 90),(R (R Z2325 u105 105) u125 125),Z3716⟩,⟨Z579,(R Z1479 u125 125),(R (R Z2616 u52 52) u59 59),Z4022⟩,⟨(R u65 Z821 65),(R u50 (R u36 Z1707 36) 50),Z2843,Z4165⟩,⟨(R Z1053 u69 69),(R u71 Z1997 71),Z3317,(R Z1053 u69 69)⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),Z1354,(R u48 Z2384 48),Z3775⟩,⟨(R Z630 u69 69),(R u90 Z1526 90),(R Z2646 u123 123),Z4066⟩,⟨Z898,Z1789,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z898⟩,⟨(R u70 Z1099 70),(R u57 Z2076 57),Z3380,(R u70 Z1099 70)⟩⟩,⟨⟨Z493,(R u32 Z1392 32),Z2427,Z3830⟩,⟨(R u70 Z679 70),Z1572,Z2736,Z4089⟩,⟨(R Z947 u67 67),Z1883,Z3158,(R Z947 u67 67)⟩,⟨(R u71 Z1150 71),(R (R Z2167 u105 105) u122 122),Z3443,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R u121 (R u90 Z1246 90) 121),(R (R Z2274 u100 100) u112 112),Z3616⟩,⟨Z528,(R Z1452 u61 61),(R u121 Z2528 121),Z3877⟩,⟨Z739,(R (R u32 Z1613 32) u64 64),(R (R Z2801 u114 114) u120 120),Z4153⟩,⟨Z1019,(R u70 Z1949 70),Z3245,Z1019⟩⟩,⟨⟨(R u1 Z382 1),(R (R u90 Z1318 90) u122 122),Z2360,Z3722⟩,⟨(R Z601 u5 5),(R u32 Z1484 32),Z2623,(R (R Z4028 u56 56) u120 120)⟩,⟨(R u65 Z832 65),(R (R (R Z1743 u66 66) u100 100) u114 114),Z2847,(R u65 Z832 65)⟩,⟨(R u6 Z1069 6),(R u71 Z2003 71),Z3321,(R u6 Z1069 6)⟩⟩,⟨⟨Z451,(R Z1370 u123 123),(R u48 Z2388 48),Z3782⟩,⟨(R u6 Z638 6),(R u32 Z1536 32),(R (R (R Z2696 u100 100) u114 114) u120 120),Z4072⟩,⟨Z916,(R u36 Z1800 36),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z916⟩,⟨Z1105,(R u57 Z2083 57),Z3386,Z1105⟩⟩,⟨⟨Z501,(R u90 Z1403 90),(R Z2432 u112 112),Z3839⟩,⟨(R u7 Z694 7),Z1578,(R Z2747 u125 125),Z4118⟩,⟨Z957,Z1892,(R (R (R Z3182 u46 46) u61 61) u64 64),Z957⟩,⟨(R u71 Z1156 71),(R (R Z2193 u44 44) u59 59),Z3512,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z1255 121),(R (R Z2299 u46 46) u61 61),Z3656⟩,⟨Z556,Z1460,(R Z2537 u114 114),Z3881⟩,⟨(R u48 Z752 48),(R u65 Z1673 65),Z2817,Z4157⟩,⟨Z1035,Z1958,(R (R Z3258 u123 123) u125 125),Z1035⟩⟩,⟨⟨(R u65 Z396 65),Z1322,Z2365,Z3737⟩,⟨Z613,(R u32 Z1496 32),Z2632,Z4033⟩,⟨(R u50 Z849 50),(R u36 Z1748 36),(R Z2854 u120 120),(R u50 Z849 50)⟩,⟨(R u6 Z1076 6),(R u48 (R u36 Z2022 36) 48),Z3335,(R u6 Z1076 6)⟩⟩,⟨⟨Z460,(R Z1374 u123 123),Z2394,Z3789⟩,⟨(R u70 Z664 70),(R u32 Z1541 32),Z2703,Z4079⟩,⟨Z929,(R (R (R u36 Z1825 36) u44 44) u52 52),Z3095,Z929⟩,⟨(R u7 Z1127 7),(R (R Z2141 u44 44) u58 58),Z3422,(R u7 Z1127 7)⟩⟩,⟨⟨Z507,Z1410,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3859⟩,⟨(R u7 Z704 7),(R Z1583 u96 96),(R Z2752 u125 125),Z4122⟩,⟨Z986,(R Z1902 u69 69),Z3199,Z986⟩,⟨(R (R Z1186 u8 8) u56 56),Z2203,Z3574,(R (R Z1186 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u121 Z1261 121),Z2306,Z3710⟩,⟨Z574,Z1471,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3886⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R u65 Z1685 65),Z2821,Z4161⟩,⟨Z1043,(R u7 Z1976 7),Z3291,Z1043⟩⟩,⟨⟨(R u65 Z408 65),(R Z1347 u59 59),(R Z2379 u112 112),Z3759⟩,⟨Z622,(R u90 Z1514 90),(R Z2641 u123 123),(R (R Z4044 u56 56) u120 120)⟩,⟨(R u90 Z873 90),Z1760,(R u57 Z2926 57),(R u90 Z873 90)⟩,⟨(R u70 Z1091 70),(R u57 Z2067 57),Z3372,(R u70 Z1091 70)⟩⟩,⟨⟨Z474,(R u32 Z1382 32),Z2421,Z3806⟩,⟨(R u70 Z673 70),Z1549,(R Z2726 u61 61),Z4085⟩,⟨Z937,Z1869,(R (R Z3099 u122 122) u123 123),Z937⟩,⟨(R u71 Z1142 71),Z2158,Z3434,(R u71 Z1142 71)⟩⟩,⟨⟨Z516,(R u90 Z1417 90),(R u57 (R u50 Z2490 50) 57),Z3863⟩,⟨(R u71 Z721 71),(R u32 Z1590 32),(R u50 Z2760 50),(R (R Z4128 u56 56) u120 120)⟩,⟨Z998,(R u6 Z1915 6),(R (R Z3207 u122 122) u125 125),Z998⟩,⟨(R (R (R Z1215 u72 72) u96 96) u120 120),(R (R Z2219 u105 105) u123 123),Z3579,(R (R (R Z1215 u72 72) u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z1234 57),Z2259,Z3613⟩,⟨(R Z525 u67 67),Z1434,(R u57 Z2502 57),Z3874⟩,⟨(R u71 Z730 71),(R (R u32 Z1610 32) u64 64),Z2787,(R (R Z4136 u56 56) u120 120)⟩,⟨Z1003,(R u70 Z1940 70),(R (R (R Z3233 u59 59) u61 61) u64 64),Z1003⟩⟩,⟨⟨(R u1 Z373 1),(R u90 Z1309 90),(R Z2326 u125 125),Z3718⟩,⟨Z580,(R Z1480 u125 125),(R Z2617 u52 52),Z4023⟩,⟨(R u65 Z824 65),(R u50 Z1710 50),Z2844,Z4166⟩,⟨(R Z1055 u69 69),(R u71 Z1999 71),Z3318,(R Z1055 u69 69)⟩⟩,⟨⟨(R (R Z446 u2 2) u26 26),Z1356,(R u48 Z2385 48),Z3776⟩,⟨(R Z631 u69 69),(R Z1531 u96 96),Z2682,Z4067⟩,⟨Z903,(R (R Z1794 u67 67) u100 100),Z3052,Z903⟩,⟨(R u70 Z1100 70),(R u57 Z2078 57),Z3382,(R u70 Z1100 70)⟩⟩,⟨⟨(R Z495 u3 3),(R u32 Z1393 32),(R Z2429 u112 112),Z3833⟩,⟨Z682,Z1573,Z2738,Z4113⟩,⟨(R Z950 u67 67),Z1884,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R Z950 u67 67)⟩,⟨(R u71 Z1152 71),(R (R Z2168 u105 105) u122 122),Z3446,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R u121 (R u90 Z1249 90) 121),(R (R Z2275 u100 100) u112 112),Z3619⟩,⟨(R Z550 u44 44),(R Z1454 u61 61),(R u121 Z2529 121),Z3878⟩,⟨(R u48 Z746 48),Z1640,(R (R Z2802 u114 114) u120 120),(R (R Z4154 u56 56) u120 120)⟩,⟨Z1022,(R u70 Z1950 70),Z3246,Z1022⟩⟩,⟨⟨(R u1 Z383 1),(R (R u90 Z1319 90) u122 122),Z2361,Z3724⟩,⟨(R Z602 u5 5),(R u32 Z1485 32),Z2624,Z4029⟩,⟨(R u65 Z834 65),(R (R Z1744 u66 66) u114 114),Z2849,(R u65 Z834 65)⟩,⟨(R u6 Z1071 6),(R u71 Z2004 71),Z3323,(R u6 Z1071 6)⟩⟩,⟨⟨(R u90 Z453 90),(R Z1371 u123 123),(R u48 Z2389 48),Z3784⟩,⟨(R u6 Z641 6),(R u32 Z1537 32),(R (R Z2697 u100 100) u114 114),(R (R Z4073 u56 56) u120 120)⟩,⟨(R Z919 u3 3),(R u36 Z1806 36),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R Z919 u3 3)⟩,⟨Z1110,Z2117,Z3388,Z1110⟩⟩,⟨⟨Z503,(R u90 Z1404 90),(R Z2433 u112 112),Z3840⟩,⟨(R u7 Z695 7),Z1579,(R Z2748 u125 125),(R (R Z4119 u56 56) u120 120)⟩,⟨(R Z976 u52 52),Z1895,(R (R (R Z3183 u46 46) u58 58) u61 61),(R Z976 u52 52)⟩,⟨Z1158,(R (R Z2194 u44 44) u59 59),Z3550,Z1158⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z1257 121),(R (R Z2300 u46 46) u61 61),Z3663⟩,⟨Z557,Z1462,(R u50 Z2547 50),Z3882⟩,⟨(R u48 (R u32 Z755 32) 48),(R u65 Z1676 65),Z2818,(R (R Z4158 u56 56) u120 120)⟩,⟨Z1037,(R u7 Z1967 7),(R (R Z3259 u123 123) u125 125),Z1037⟩⟩,⟨⟨(R u65 Z399 65),(R Z1344 u59 59),Z2372,Z3739⟩,⟨Z616,(R u32 Z1497 32),Z2633,Z4034⟩,⟨(R u50 Z858 50),(R u36 Z1749 36),(R Z2855 u120 120),(R u50 Z858 50)⟩,⟨(R u6 Z1077 6),(R (R (R Z2061 u72 72) u112 112) u120 120),Z3337,(R u6 Z1077 6)⟩⟩,⟨⟨(R u90 Z463 90),Z1375,Z2398,Z3791⟩,⟨(R u70 Z667 70),(R u32 Z1543 32),Z2704,Z4080⟩,⟨Z931,Z1852,Z3096,Z931⟩,⟨(R u7 Z1129 7),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3424,(R u7 Z1129 7)⟩⟩,⟨⟨Z510,Z1411,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3860⟩,⟨(R u71 Z714 71),(R Z1584 u96 96),Z2753,Z4123⟩,⟨Z990,(R Z1903 u69 69),Z3200,Z990⟩,⟨Z1190,Z2205,Z3575,Z1190⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u90 Z1298 90),Z2311,Z3712⟩,⟨Z575,(R Z1476 u125 125),(R (R (R u50 Z2567 50) u52 52) u58 58),Z4015⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R Z1687 u105 105),Z2823,(R (R Z4162 u56 56) u120 120)⟩,⟨Z1045,(R u7 Z1978 7),(R (R (R Z3314 u96 96) u112 112) u120 120),Z1045⟩⟩,⟨⟨(R u65 Z411 65),(R Z1348 u59 59),(R Z2381 u112 112),Z3760⟩,⟨Z625,Z1516,(R Z2642 u123 123),Z4046⟩,⟨(R u90 Z876 90),Z1783,(R u57 Z2928 57),(R u90 Z876 90)⟩,⟨(R u70 Z1093 70),(R u57 Z2070 57),Z3373,(R u70 Z1093 70)⟩⟩,⟨⟨Z480,Z1383,Z2422,Z3817⟩,⟨(R u70 Z674 70),Z1550,Z2727,(R (R Z4086 u56 56) u120 120)⟩,⟨Z939,(R Z1875 u5 5),(R (R Z3100 u122 122) u123 123),Z939⟩,⟨(R u71 Z1144 71),Z2161,Z3437,(R u71 Z1144 71)⟩⟩,⟨⟨Z519,Z1421,(R u57 (R u50 Z2493 50) 57),Z3864⟩,⟨(R u71 Z723 71),(R u32 Z1593 32),Z2761,Z4129⟩,⟨Z999,(R u6 Z1921 6),(R (R Z3209 u122 122) u125 125),Z999⟩,⟨Z1216,(R (R Z2220 u105 105) u123 123),Z3589,Z1216⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
