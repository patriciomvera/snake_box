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
private def s2474937 : Store4 := (node (node (node (node (node (lf 286739) (lf 34638307581975) (lf 195720318058532) (lf 3539313)) (node (lf 1187977) (lf 5033730115) (lf 140203773452495) (lf 442375)) (node (lf 14832378013) (lf 6375989319) (lf 3260675) (lf 139649252048936)) (node (lf 6789194545579406164104) (lf 1558295504352788506) (lf 3375425) (lf 6789194545579406164104))) (node (node (lf 188423) (lf 12416524441) (lf 16644907176) (lf 3375485)) (node (lf 117108525703317) (lf 696389) (lf 25233924152) (lf 16912449543)) (node (lf 14966595743) (lf 5839151171) (lf 3293453) (lf 16912449594)) (node (lf 3020251173) (lf 1135028616360984732) (lf 3162443) (lf 3020251173))) (node (node (lf 9887797121271134814212) (lf 16980091053) (lf 8389501035) (lf 1187845)) (node (lf 1253401) (lf 963883583311200390) (lf 141304224653533) (lf 14630469649)) (node (lf 88521290481808) (lf 120960776315076) (lf 3490073) (lf 128657491050586)) (node (lf 1433647) (lf 122610245099727) (lf 3539287) (lf 1433647))) (node (node (lf 647215) (lf 69823216705567) (lf 7449960527) (lf 15435874309)) (node (lf 50031738707987) (lf 129207314800843) (lf 141304358756543) (lf 117657945423896)) (node (lf 56628540137507) (lf 118761685827734) (lf 3506473) (lf 56628540137507)) (node (lf 16040452263) (lf 2883616) (lf 3408231) (lf 16040452263)))) (node (node (node (lf 1597575) (lf 1396149973036613654) (lf 1612349146651181094) (lf 3473779)) (node (lf 1543675923) (lf 13356277955) (lf 1144045712428351662) (lf 14227767303)) (node (lf 8117414157133615939732) (lf 14966972619) (lf 3416479) (lf 14630469686)) (node (lf 8560118009301034123400) (lf 999920078253801626) (lf 3506497) (lf 8560118009301034123400))) (node (node (lf 1237127) (lf 136351858360472) (lf 13355938164705535475786) (lf 3473789)) (node (lf 1237015) (lf 954875284410613892) (lf 141303956185273) (lf 10200743953)) (node (lf 12819095703) (lf 102157552558725185994768402) (lf 3260687) (lf 126458065109076)) (node (lf 7315234853) (lf 8523604059) (lf 3342675) (lf 7315234853))) (node (node (lf 1286277) (lf 4228341815) (lf 892973) (lf 10201636888)) (node (lf 10330428900450345582600) (lf 22012280900) (lf 140754468831420) (lf 15704342545)) (node (lf 2886000675) (lf 1761367) (lf 3277083) (lf 128658296356966)) (node (lf 7449485359) (lf 140202699612319) (lf 3408225) (lf 7449485359))) (node (node (lf 1695889) (lf 17047216302) (lf 7449927727) (lf 16643981317)) (node (lf 14631010459) (lf 1053962173398221003) (lf 140754602934462) (lf 136349643374616)) (node (lf 95668787273862) (lf 136903762043033) (lf 3309867) (lf 95668787273862)) (node (lf 401453) (lf 811043) (lf 3539303) (lf 401453)))) (node (node (node (lf 172037) (lf 8120639543) (lf 130857454854342) (lf 3408249)) (node (lf 5570224147) (lf 1613893) (lf 24696963120) (lf 14630469639)) (node (lf 4228128799) (lf 16040845519) (lf 3547567) (lf 16912449590)) (node (lf 58827831894059) (lf 139103053766869) (lf 3227975) (lf 58827831894059))) (node (node (lf 2751668233) (lf 1414164371881811994) (lf 130857723322570) (lf 3383707)) (node (lf 47832446984211) (lf 5839118407) (lf 140754200363192) (lf 442385)) (node (lf 1318945) (lf 186922681647124) (lf 3277077) (lf 139652204838996)) (node (lf 12684992683) (lf 6376054815) (lf 3473749) (lf 12684992683))) (node (node (lf 1679517) (lf 4228309023) (lf 139104127639725) (lf 475141)) (node (lf 7969822186296669536392) (lf 1663051) (lf 69826438225983) (lf 16912449553)) (node (lf 10773096719422698307588) (lf 1540282755446358086) (lf 3309861) (lf 136355146301546)) (node (lf 11879702699) (lf 1004422578034032798) (lf 3514795) (lf 11879702699))) (node (node (lf 1433759) (lf 11806195463340117327904) (lf 69826438291535) (lf 17046683653)) (node (lf 2214830101) (lf 1495254455082893380) (lf 17249059064) (lf 11274764328)) (node (lf 22542605918217) (lf 136354006220952) (lf 3473719) (lf 22542605918217)) (node (lf 97318457376912) (lf 7181459491) (lf 3285391) (lf 97318457376912)))) (node (node (node (lf 1220741) (lf 3825541145) (lf 136904835915945) (lf 3506553)) (node (lf 46731190542357) (lf 5167947843) (lf 2039929) (lf 15704342535)) (node (lf 86441664369572614550798358) (lf 6107603027) (lf 3178765) (lf 14630469690)) (node (lf 11678351531) (lf 139103053717709) (lf 3424585) (lf 11678351531))) (node (node (lf 237585) (lf 4094124077) (lf 130857655943338) (lf 3506559)) (node (lf 118208171548823) (lf 56630687948871) (lf 25502392428) (lf 14227767313)) (node (lf 2214830105) (lf 121510599237829) (lf 3375385) (lf 136353804124246)) (node (lf 15906250925) (lf 69825364451415) (lf 3408215) (lf 15906250925))) (node (node (lf 385041) (lf 34638576148527) (lf 138554371571884) (lf 14362001413)) (node (lf 17044376608787) (lf 12175328513094859710530) (lf 1720444884026638398) (lf 92369177608216)) (node (lf 30239321546787) (lf 1540282755446259734) (lf 3309863) (lf 139654620758136)) (node (lf 11745452199) (lf 2883678) (lf 3424613) (lf 11745452199))) (node (node (lf 1187857) (lf 1441185969377509408) (lf 131407411994831) (lf 10200743943)) (node (lf 10537361557) (lf 14832738501) (lf 3195139) (lf 126455112319016)) (node (lf 10920724719606218129416) (lf 52232909840411) (lf 3391803) (lf 10920724719606218129416)) (node (lf 1351829) (lf 195720318304324) (lf 3441009) (lf 1351829))))) (node (node (node (node (lf 548883) (lf 1396149973103861798) (lf 1892455) (lf 3359091)) (node (lf 1319057) (lf 5570601027) (lf 140203773452463) (lf 1105974)) (node (lf 12684861589) (lf 7449731143) (lf 3293443) (lf 475190)) (node (lf 8560118009301034123428) (lf 122610379350219) (lf 3408193) (lf 8560118009301034123428))) (node (node (lf 319495) (lf 16711622825) (lf 1925227) (lf 3391869)) (node (lf 14295441557) (lf 5704884293) (lf 25233924152) (lf 16912539772)) (node (lf 10671579287) (lf 5839151123) (lf 3162383) (lf 17046683706)) (node (lf 4094009387) (lf 1826911) (lf 3195211) (lf 4094009387))) (node (node (lf 1286289) (lf 16980091037) (lf 7315742797) (lf 1089553)) (node (lf 10330428900450345598996) (lf 1035941177349128326) (lf 141304224653501) (lf 14630920282)) (node (lf 88521156264080) (lf 120960776315028) (lf 3522841) (lf 136354072559706)) (node (lf 3288719403) (lf 140202699612375) (lf 3391835) (lf 3288719403))) (node (node (lf 9961593105864873607174) (lf 69823216672815) (lf 7449960495) (lf 15436128358)) (node (lf 10404224882845128286226) (lf 129207314768067) (lf 140203773386943) (lf 119856968712216)) (node (lf 56628540203047) (lf 122060220711062) (lf 3522857) (lf 56628540203047)) (node (lf 16040583343) (lf 843875) (lf 3424615) (lf 16040583343)))) (node (node (node (lf 13020217476) (lf 1515577) (lf 1612345298024710182) (lf 3506547)) (node (lf 1812111379) (lf 13624713411) (lf 7449976881) (lf 14228185172)) (node (lf 1302559) (lf 16040714443) (lf 3449251) (lf 15435874358)) (node (lf 8560118009301034107016) (lf 120960977551514) (lf 3522881) (lf 8560118009301034107016))) (node (node (lf 1368199) (lf 34638710399019) (lf 13355938164705535475754) (lf 3506557)) (node (lf 30238247673875) (lf 116561924366468) (lf 141303956054201) (lf 10201735192)) (node (lf 14966579351) (lf 1744981) (lf 3293455) (lf 128657088397396)) (node (lf 7315365933) (lf 6376087583) (lf 3375445) (lf 7315365933))) (node (node (lf 1417349) (lf 4228341807) (lf 8389500973) (lf 11275378728)) (node (lf 101715094462613) (lf 180324605132808) (lf 140754468700348) (lf 15704662122)) (node (lf 1351717) (lf 52232641470487) (lf 3359007) (lf 136354877866086)) (node (lf 4228243495) (lf 140202699579599) (lf 3440993) (lf 4228243495))) (node (node (lf 1302663) (lf 17047216286) (lf 8523735119) (lf 16644087928)) (node (lf 14631026843) (lf 1679437) (lf 140203706269886) (lf 138548666662936)) (node (lf 126455515504774) (lf 136903762026649) (lf 3359031) (lf 126455515504774)) (node (lf 401449) (lf 7181492323) (lf 3359083) (lf 401449)))) (node (node (node (lf 303109) (lf 31339772715033) (lf 130857454854310) (lf 3424633)) (node (lf 5570256915) (lf 5704818755) (lf 24696946736) (lf 14630838362)) (node (lf 6375612447) (lf 8781650092566125297862) (lf 3383707) (lf 17046683702)) (node (lf 58827831861283) (lf 121510733455517) (lf 3342663) (lf 58827831861283))) (node (node (lf 79790579942186610048679940) (lf 1414163272302936090) (lf 130857723322538) (lf 3408255)) (node (lf 47832447049751) (lf 6912860231) (lf 140754200232120) (lf 1187894)) (node (lf 2214846489) (lf 1531270608053633044) (lf 3211543) (lf 119861129461846)) (node (lf 15906218155) (lf 8523604047) (lf 3490133) (lf 15906218155))) (node (node (lf 1679533) (lf 8523341879) (lf 138554371817676) (lf 1089594)) (node (lf 7969822190145161576584) (lf 58829979623499) (lf 210015244632158) (lf 16912621692)) (node (lf 11611218085) (lf 12617996332616565440534) (lf 3162407) (lf 138554169589866)) (node (lf 11879702695) (lf 1144036915530088606) (lf 3539297) (lf 11879702695))) (node (node (lf 1695903) (lf 1441185969646010416) (lf 69826438291503) (lf 17046741118)) (node (lf 4093911069) (lf 13758980293) (lf 17249042680) (lf 116559507521576)) (node (lf 31339370061861) (lf 136354006204568) (lf 3506487) (lf 31339370061861)) (node (lf 1548473) (lf 7315677253) (lf 3342703) (lf 1548473)))) (node (node (node (lf 1351813) (lf 8120639529) (lf 16644907238) (lf 3539321)) (node (lf 10182728842672787832836) (lf 5704818755) (lf 3080313) (lf 15704580202)) (node (lf 10805829787) (lf 5704933443) (lf 3195149) (lf 15435874362)) (node (lf 15704899755) (lf 139103053717661) (lf 3457353) (lf 15704899755))) (node (node (lf 368657) (lf 4094124061) (lf 1941613) (lf 3539327)) (node (lf 86871620378758) (lf 98531217821735768159698950) (lf 208915598770236) (lf 14228267092)) (node (lf 270365) (lf 121510599237781) (lf 3408153) (lf 138552827412566)) (node (lf 15906218149) (lf 52232909938719) (lf 3424599) (lf 15906218149))) (node (node (lf 647185) (lf 34638576148511) (lf 1957999) (lf 14362386518)) (node (lf 32437673631771) (lf 120410282221763) (lf 1720444884026638398) (lf 10200989720)) (node (lf 30239724216359) (lf 122610110881991) (lf 3375401) (lf 139654889193596)) (node (lf 12819226795) (lf 23623090208) (lf 3457381) (lf 12819226795))) (node (node (lf 139273) (lf 1441184869865881632) (lf 131407411994799) (lf 10201653272)) (node (lf 12684861595) (lf 15906480325) (lf 3219847) (lf 128654135607336)) (node (lf 128104447402149) (lf 1558297154224275530) (lf 3440955) (lf 128104447402149)) (node (lf 12684927125) (lf 195720318304292) (lf 3457393) (lf 12684927125))))) (node (node (node (node (lf 9518817198302440767492) (lf 1396149973103861782) (lf 61029808136231) (lf 3391859)) (node (lf 1450129) (lf 6644342851) (lf 1076488969238724782) (lf 475143)) (node (lf 14832345237) (lf 7449862223) (lf 3326211) (lf 14227767350)) (node (lf 8560081976655523119240) (lf 122060556427466) (lf 3440961) (lf 8560081976655523119240))) (node (node (lf 581639) (lf 16711622809) (lf 61030211084331) (lf 3416479)) (node (lf 14295474325) (lf 117111747289283) (lf 25233924152) (lf 17046683655)) (node (lf 12819095707) (lf 6107586627) (lf 3211535) (lf 117661971955796)) (node (lf 3288703013) (lf 6376087639) (lf 3342667) (lf 3288703013))) (node (node (lf 1417361) (lf 138551150084252) (lf 1024109) (lf 1187973)) (node (lf 10330428896601853558792) (lf 1035945575395639430) (lf 141304224522429) (lf 15435874321)) (node (lf 2617548835) (lf 118761551593620) (lf 3162395) (lf 138553095848026)) (node (lf 3288719399) (lf 122610245099679) (lf 3318163) (lf 3288719399))) (node (node (lf 1302673) (lf 69823216672799) (lf 8523735143) (lf 15704342533)) (node (lf 10404368998033204142098) (lf 981897982156300482) (lf 140754603065566) (lf 126454038577176)) (node (lf 88859811084653856798556166) (lf 136903762043093) (lf 3195179) (lf 88859811084653856798556166)) (node (lf 1450033) (lf 876643) (lf 3457383) (lf 1450033)))) (node (node (node (lf 1089541) (lf 3825655849) (lf 131407277777095) (lf 3252619)) (node (lf 5570207763) (lf 13624729795) (lf 24696963180) (lf 14362001415)) (node (lf 2214846491) (lf 14966972615) (lf 3482023) (lf 15704342582)) (node (lf 1400875) (lf 122060489179290) (lf 3547567) (lf 1400875))) (node (node (lf 1630343) (lf 11584834534455803985946) (lf 131407546245323) (lf 3539325)) (node (lf 30238650343447) (lf 1630279) (lf 136904835801273) (lf 11274616849)) (node (lf 14966841503) (lf 46734814781461) (lf 3326223) (lf 136353669906516)) (node (lf 11879686315) (lf 6376054863) (lf 3391829) (lf 11879686315))) (node (node (lf 1679493) (lf 8523341883) (lf 8389501005) (lf 442373)) (node (lf 6789122479188201341064) (lf 22012280840) (lf 139104060407996) (lf 16643981329)) (node (lf 2751766563) (lf 47834326425623) (lf 3178789) (lf 138553901154406)) (node (lf 7449468967) (lf 140202699579551) (lf 3473761) (lf 7449468967))) (node (node (lf 1433735) (lf 139650795946142) (lf 8523735087) (lf 16912449541)) (node (lf 1946378261) (lf 5167996997) (lf 141304359002361) (lf 139648178307096)) (node (lf 1384489) (lf 136354006221012) (lf 3408183) (lf 1384489)) (node (lf 97318524526761) (lf 6913024067) (lf 3391851) (lf 97318524526761)))) (node (node (node (lf 565253) (lf 66524279136297) (lf 127558852591782) (lf 3449251)) (node (lf 1220629) (lf 565315) (lf 811091) (lf 15435874311)) (node (lf 2080595991) (lf 14027423888) (lf 3178761) (lf 14227767354)) (node (lf 10994736874783114616866) (lf 139103053766861) (lf 3375433) (lf 10994736874783114616866))) (node (node (lf 684626317392527492) (lf 1414164371814563866) (lf 1071986469458493610) (lf 3441023)) (node (lf 84022336846697872777953286) (lf 6912925767) (lf 136904768684216) (lf 475153)) (node (lf 270367) (lf 1531270608053633044) (lf 3227927) (lf 126458199326806)) (node (lf 11879686309) (lf 8523603999) (lf 3539285) (lf 11879686309))) (node (node (lf 918828892453732484) (lf 8523341871) (lf 138554371817644) (lf 14227767301)) (node (lf 7969822190145161560200) (lf 58829979639883) (lf 210015244632126) (lf 17046683665)) (node (lf 94569275629700) (lf 1540282755446358038) (lf 3211559) (lf 139653681234026)) (node (lf 12819243183) (lf 1144036915530023070) (lf 3375461) (lf 12819243183))) (node (node (lf 1695919) (lf 1441185969646010400) (lf 110621361574202983892762670) (lf 1187847)) (node (lf 4093878293) (lf 14832738507) (lf 3162371) (lf 117659019165736)) (node (lf 26940786647049) (lf 1794139) (lf 3522871) (lf 26940786647049)) (node (lf 1515669) (lf 6644342821) (lf 3375473) (lf 1515669)))) (node (node (node (lf 1613957) (lf 8120639513) (lf 15638249640) (lf 3187075)) (node (lf 10182981046450943836164) (lf 5704884293) (lf 25233924152) (lf 16643981319)) (node (lf 10805829783) (lf 5704933395) (lf 3244301) (lf 15704342586)) (node (lf 1417261) (lf 995415378645057692) (lf 3490121) (lf 1417261))) (node (node (lf 630801) (lf 8389107771) (lf 893035) (lf 1089543)) (node (lf 117657945956486) (lf 118211393151171) (lf 25502392380) (lf 14362001425)) (node (lf 270361) (lf 119311307415701) (lf 3424537) (lf 139652339056726)) (node (lf 15906349229) (lf 69825364451359) (lf 3473751) (lf 15906349229))) (node (node (lf 385055) (lf 69823216705591) (lf 7449960551) (lf 14630469637)) (node (lf 50031738724379) (lf 129207314784459) (lf 141304358887647) (lf 10201022488)) (node (lf 56628540153895) (lf 122060287959238) (lf 3424553) (lf 56628540153895)) (node (lf 16040452267) (lf 23623090208) (lf 3506533) (lf 16040452267))) (node (node (lf 270353) (lf 1597507) (lf 140203773485263) (lf 11274616839)) (node (lf 14832345243) (lf 15906611405) (lf 3227907) (lf 136350717116456)) (node (lf 128105521160359) (lf 1558297154224275482) (lf 3522875) (lf 128105521160359)) (node (lf 103366442385556) (lf 195719646969892) (lf 3482023) (lf 103366442385556))))) (node (node (node (node (lf 1597573) (lf 1396146674501730326) (lf 1612349146651181126) (lf 3424627)) (node (lf 1712273) (lf 5570617411) (lf 1144045712696787118) (lf 1105978)) (node (lf 14832607389) (lf 13893198023) (lf 3350935) (lf 14362001462)) (node (lf 8560118005452542083208) (lf 122060556427418) (lf 3473729) (lf 8560118005452542083208))) (node (node (lf 1122439) (lf 136901614182553) (lf 61030076801067) (lf 3441021)) (node (lf 954848893111279748) (lf 112163408068740) (lf 141303956185305) (lf 17046757502)) (node (lf 14966579355) (lf 6107586579) (lf 3244303) (lf 119860995244116)) (node (lf 4094009381) (lf 6376087631) (lf 3440973) (lf 4094009381))) (node (node (lf 1679505) (lf 1564735) (lf 893005) (lf 10200743941)) (node (lf 10330428900450345598984) (lf 1035945575865442438) (lf 140754468831452) (lf 15436226662)) (node (lf 2885984291) (lf 120960574849172) (lf 3195163) (lf 139652607492186)) (node (lf 4228259887) (lf 140202699612367) (lf 3375457) (lf 4228259887))) (node (node (lf 1433745) (lf 12819218590) (lf 7449927759) (lf 15704563818)) (node (lf 10604478619) (lf 1053955576194228418) (lf 140754603065534) (lf 128653061865496)) (node (lf 127005338443943) (lf 119311441764505) (lf 3260715) (lf 127005338443943)) (node (lf 401455) (lf 811075) (lf 3506535) (lf 401455)))) (node (node (node (lf 73733) (lf 3825655833) (lf 128108608413863) (lf 3375481)) (node (lf 1812127763) (lf 111063963566275) (lf 202317522370608) (lf 14362402902)) (node (lf 2214846487) (lf 16040714439) (lf 3514795) (lf 16643981366)) (node (lf 58827831877675) (lf 121510733455565) (lf 3162439) (lf 58827831877675))) (node (node (lf 1122313) (lf 1414164371881812010) (lf 131407411765419) (lf 3359103)) (node (lf 47832447000599) (lf 5839052867) (lf 140754200363224) (lf 11275477032)) (node (lf 8191210140627843104918) (lf 186922681647172) (lf 3178773) (lf 138552693194836)) (node (lf 11611234469) (lf 8523604055) (lf 3424597) (lf 11611234469))) (node (node (lf 1417373) (lf 4228309039) (lf 139104127639757) (lf 1089590)) (node (lf 7969714099905612644488) (lf 22012264456) (lf 2089087) (lf 16644186232)) (node (lf 3020234789) (lf 52232641372183) (lf 3227941) (lf 139653412798566)) (node (lf 7449600047) (lf 1144036915530088654) (lf 3490145) (lf 7449600047))) (node (node (lf 1695879) (lf 3825606689) (lf 69826438324327) (lf 16912523388)) (node (lf 4093878299) (lf 7315497029) (lf 17249059068) (lf 11274731560)) (node (lf 26940786663461) (lf 119311374647448) (lf 3424567) (lf 26940786663461)) (node (lf 97318457409680) (lf 7181459523) (lf 3457387) (lf 97318457409680)))) (node (node (node (lf 1122437) (lf 66524279136281) (lf 130857387475110) (lf 3473785)) (node (lf 46730922074131) (lf 46734412128323) (lf 24831082578) (lf 15436144742)) (node (lf 6375596055) (lf 5839167571) (lf 3227913) (lf 14362001466)) (node (lf 129204361732267) (lf 139103053766813) (lf 3408201) (lf 129204361732267))) (node (node (lf 756683911430455428) (lf 1548349) (lf 129758144315562) (lf 3473791)) (node (lf 84023517438318590189256710) (lf 56630687883331) (lf 2072701) (lf 1187898)) (node (lf 2214830105) (lf 186922681532436) (lf 3277079) (lf 128657222615126)) (node (lf 12685025453) (lf 52232909938767) (lf 3359063) (lf 12685025453))) (node (node (lf 253969) (lf 8523341855) (lf 130307833036972) (lf 14228168788)) (node (lf 1269787) (lf 12175256455500821782594) (lf 210015244501054) (lf 17046839422)) (node (lf 1368103) (lf 1540278906820018198) (lf 3227943) (lf 138555109113976)) (node (lf 16040468655) (lf 1144036915261587614) (lf 3391845) (lf 16040468655))) (node (node (lf 927837191354318982) (lf 1441185969645944864) (lf 140203773485287) (lf 1187975)) (node (lf 10805813403) (lf 15906480331) (lf 3187075) (lf 119858042454056)) (node (lf 10920724719606218145800) (lf 52232909905947) (lf 3359035) (lf 10920724719606218145800)) (node (lf 1548437) (lf 7315431461) (lf 3408241) (lf 1548437)))) (node (node (node (lf 73735) (lf 66524279021593) (lf 136355080093864) (lf 3219847)) (node (lf 10537345173) (lf 630853) (lf 25233924152) (lf 16644104312)) (node (lf 12819112095) (lf 6107619411) (lf 3260685) (lf 16643981370)) (node (lf 3288703019) (lf 1135028616763637916) (lf 3539273) (lf 3288703019))) (node (node (lf 368669) (lf 8389107741) (lf 8389501035) (lf 1106053)) (node (lf 117658348609670) (lf 127008023044291) (lf 208915598770236) (lf 14362484822)) (node (lf 88521290514576) (lf 121510330671253) (lf 3473689) (lf 126458467762266)) (node (lf 8707709976289488486564) (lf 69825364418639) (lf 3490135) (lf 8707709976289488486564))) (node (node (lf 647199) (lf 69823216705583) (lf 8523735147) (lf 14630821978)) (node (lf 50031738740763) (lf 120410416439491) (lf 141304358887615) (lf 116558433779736)) (node (lf 30239724199971) (lf 122060287959190) (lf 3457321) (lf 30239724199971)) (node (lf 12819226791) (lf 23623090208) (lf 3359079) (lf 12819226791))) (node (node (lf 401425) (lf 4765294659) (lf 140203773485231) (lf 11275395112)) (node (lf 10805813397) (lf 6375989323) (lf 3252619) (lf 138549740404776)) (node (lf 128104447385737) (lf 1558297154224209946) (lf 3350935) (lf 128104447385737)) (node (lf 31339772698647) (lf 1603340847549022244) (lf 3506545) (lf 31339772698647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3e4073806500a9 0x86c377475d8032 0x128e10884a28ebf 0xd1a3b0c0a30689) (w 0xa2c21847638982 0x180c318860e8ecb 0x189a3b3c497093a 0x1dae25c87698a16)) (q (w 0x14923b6c52500c5 0x1403184f90c3e 0x1dc60b081630edf 0xe123b9c25d09a9) (w 0x1dde1708775878e 0x1de6228844f00a9 0x126a3bdc5df080d 0x15aa3bec5130c1e))) (q (q (w 0x1e06307877f8c62 0x14623c1c4a10406 0x1402084f50c3a 0x1e1e17184368f0b) (w 0x10223c4c4f50009 0x13ec28d478b88ba 0x1496292851b8082 0x10e40de82f700a9)) (q (w 0xe5402a478d8866 0x1dee289877a8f1f 0x1e462db85130b55 0x8123c9c15d0405) (w 0x14342ed4795815e 0x17923ccc3f90f2f 0x1e762b8879b8bfa 0x1e7e05980b10ee1)))) (q (q (q (w 0x1e862eb86250c21 0xcbc1568291051d 0x1e9614883fc8f47 0x1da3d3c2f7098d) (w 0x18c42f547a983c6 0x10a23d5c6210bd7 0x10aa3d6c3e50882 0x1da3d7c3e5087a)) (q (w 0x1ea23d8c483061e 0xd941af47a9861e 0x13e41f380048f67 0xbd43d347b589f6) (w 0x1ede18c84968f4f 0xe7c17a82fd086d 0xf8c1fd47b9820e 0x1ef615083fc8f77))) (q (q (w 0x177a3dfc2f900a9 0x17c42b347c18c62 0xc6419945678a92 0x164630685908f87) (w 0x16ec3e2c6150c69 0x1676287859c8f8f 0x155a2bbc5130aed 0x17f430b47c98c1a)) (q (w 0xf8c1fe47cb8b36 0x1f3e15984068f9b 0x17e23e8c3c306c5 0x183a3e9c6130c2a) (w 0x18c431747d58f82 0x13543ecc60f0faf 0x12d23edc465094a 0x18942d647dd8446))))) (q (q (q (q (w 0x16c23f0c5970fbf 0xccc3f1c5db0bfa 0x16ce28785b28fcb 0x127a3f3c7d9093d) (w 0x1fa62d685090c22 0xd8a3f5c45b0825 0xe8c1af47ed878a 0x1fc61d484d68fdf)) (q (w 0x1f0a3f9c3a309ad 0x12ca3e1c0150022 0xd9425a47f586ca 0x142431184bc8fef) (w 0x1fee31286228ff3 0xe323fec2a50681 0x157a3ffc3c105c2 0x8f425e455f8a1a))) (q (q (w 0x4418b83329003 0x18bc26b4803802a 0x11ac26948058a26 0x202622287ba900f) (w 0x151a405c3a307b5 0xcdc32a45478c3e 0x135c18284d4901b 0x151630e8544901f)) (q (w 0x1602408c50b0c25 0x171a409c56b0c62 0x1f1426a48158f82 0x20662e88540902f) (w 0x206e24f80c90c32 0x175a2adc77f0ab5 0x207e2cb881d8c4a 0x208600a800f059d)))) (q (q (q (w 0x172a3f3c7e709a5 0x16bc1f088238a16 0x209e0ef8076904b 0x206a414c7d70b8d) (w 0x18ba40dc011001e 0x87440d477d8efa 0x1204272481b827a 0x135a416c3cb1057)) (q (w 0x1194204482f875e 0xf8c205483187c6 0x20d61f184069067 0x2bc326483788ca) (w 0x5400987cc9073 0x20ee3f287bc8f9b 0x157241ec7d70ba9 0x11c4269455d8c2a))) (q (q (w 0x158e2888562907f 0x12e2420c13d0191 0x21163138843888a 0x172c40587b31019) (w 0x14f4284850b0b5a 0x3c09e80c90a76 0x196405480150022 0x211e14482c2901b)) (q (w 0x1722424c8230b31 0xcda425c5ad0c4a 0x207c1674825904a 0x2034107864c903f) (w 0x177c3188594901b 0x203641c880c909b 0x141e03185070a59 0x19a2296c20104f1)))))) (q (q (q (q (q (w 0x12ea406c80d1036 0xad4203481b888a 0x1752427c3eb1073 0x7ac0bc48518f82) (w 0x21561a783d890a7 0x16bc42bc82307b1 0x216e31885b690b3 0xd4242ec6150b75)) (q (w 0x94c26b485f8f8e 0x12d2431c3af10c3 0x1f5c310486586d2 0xd42434c4b910cf) (w 0x12c2435c5130b6e 0x894259486d844a 0x21c60ab841290df 0x1842439c25309a9))) (q (q (w 0x97441748758fbe 0x21e60ab841690ef 0x126a43dc5fd0b35 0x1df426b487d9022) (w 0x1424308849a90ff 0x220e3d0849a9103 0x39a3c7c3970f1d 0x22161c68385072e)) (q (w 0x221e39e83650e61 0x222614582f30551 0x13622d0c61d0b41 0x1f8c197488b849a) (w 0x17623f1c2a107f2 0x223e1fc888d8ed6 0x16cc19848918542 0x110425c48938c32)))) (q (q (q (w 0x225e2848623112b 0x1e2244cc2b506a1 0x1f941fc478989ee 0x226e44183f88fcb) (w 0xa841fc489d8542 0x22863b58612913f 0x102451c49b0d9d 0xc6419748a58a32)) (q (w 0x22a609e80c2914f 0xd8a455c2230315 0x4f41ef48ad8152 0x22c610886b2915f) (w 0x22ce27b854d02a1 0x1b4a45ac00509ea 0x94413c48b7912a 0x1dec2fa48b9826a))) (q (q (w 0x1afc3bdc2b5091a 0x22ee15086bb06ca 0x184c28585f90919 0x1b3c45fc49b117b) (w 0x22ee2eb83f91176 0x22ea460c39107a1 0x1b2c1f2843d08ba 0x4dc297809c9177)) (q (w 0x81a04ec0c709ee 0x694139452f8422 0x28c1b648c3834e 0xdb60418081019a) (w 0x13aa292c52500c5 0xdb2405c45b1016 0x1aac05484990442 0x144c2b5852f015e))))) (q (q (q (q (w 0xdb635f849b0c1e 0x3641d882510231 0x14031813b0162 0x146427c85270082) (w 0x155c27b84fb09fe 0x11840b285530aaa 0x124c24681a50392 0xdb40a2829f052a)) (q (w 0x19d432080790d7e 0x144c2a583f702da 0x184c28585f90c1e 0x22cc2a940d98936) (w 0x12340d281c902ca 0x19d432081450926 0x81a08cc3f702da 0x1aec1b386ab042e))) (q (q (w 0x175c1f28119113e 0x183c289856b07ee 0x126c309850b0bf2 0x85e1d183d88233) (w 0x62c207836d86c6 0x52c04280810302 0x4e440544fb8152 0x148c27b85190082)) (q (w 0x80c056824700c6 0x117c23186ab0dae 0x1aec246836708c2 0x190403c889f053e) (w 0x15ac1fb83e50cea 0x17e42e5860f0a26 0x69424d86130a16 0x13e630f84f889ff)))) (q (q (q (w 0x59405580050aaa 0x13fc23186ab028a 0x1aec249848d06ce 0x13ec105889f052a) (w 0x172c2fc80d90232 0x190424d86130a16 0x5b42eb83e50cea 0x1b2c35983f70d8e)) (q (w 0x10f41fc40d99176 0x104227dc3e50233 0x175c27d44ff88b6 0x15ba06cc0d90d96) (w 0x1aea297c203102e 0x22aa2a5c3650542 0x1b1c06c86cf0832 0x52c04280811176))) (q (q (w 0x81c0b7849281b3 0x144c285856b0bf2 0x2bc06385390a7a 0x10409c86b30426) (w 0x1427a84f70a32 0x19d432080790646 0x125c1b586ab0d7e 0x53c30286cb07ca)) (q (w 0xa7c2a583f7029a 0xdac3558031052a 0x36435782a10d76 0x25c04c87848273) (w 0x154e33a864100f2 0x1b2a2abc4410975 0x18c429c480b89f6 0x4e440545398ad6))))))) (q (q (q (q (q (q (w 0x29c0fe41398bae 0x322405c0430c8a 0x16142a0827b02ea 0x184c30c850b0a1e) (w 0x22ae10f813d094a 0xf9422182a307f1 0x154c13e800a9167 0x22cc45586770c8a)) (q (w 0x52c35d880b046e 0x154e060814d029e 0x7f419d84570999 0x9d2405c047008a) (w 0x1acc28582490b0a 0x22ae09e84a50c26 0x154c40582370d6e 0x175c0a586cb043e))) (q (q (w 0x36435781390d9e 0x12843c082048aa7 0x1acc35b82150492 0x20c04080cd0152) (w 0xc6c18e87848f03 0x1e0404a83368f0b 0x1aac1b386bb0542 0x4e436785ad0aa6)) (q (w 0x1aea2a9c0d90d5e 0x22da3c0c367113e 0x154e31186cb0aa6 0x1292405c15d0815) (w 0x4f41f048b78416 0x231614883469177 0x231e28585cb1175 0x1b3c45b88c98c26)))) (q (q (q (w 0x4e435f85530d56 0x233609d83e09197 0x13d427b85190082 0xcbc046831b000a) (w 0x19d43208079066e 0x22dc309850b0b96 0x1e0435d844307ee 0x1afc2a988cb06ce)) (q (w 0x175c2d686cb07ca 0x4e4367814d029e 0x125a046c0d90d5e 0x1b2c1f286bb062e) (w 0x332221c08d0c0a 0x19433b80a3017e 0x1aca27bc0830102 0x86c45545198492))) (q (q (w 0x1aac09c86cf0d6e 0x2341a4844309ee 0x154e11b80d90d5e 0x2bc3c0c2490409) (w 0x31245bc6b31157 0x1acc057820702e2 0x15042a981fd012a 0x1864289850f0ad6)) (q (w 0x1aac10f84a10c1e 0x364357814b09ee 0x4e4367808d0692 0x82c454421f8886) (w 0x22a619087888aa7 0xa5614a82af0595 0x13d214fc29f07f1 0x142a98171013a))))) (q (q (q (q (w 0xc8419180af040e 0x19d432084970d66 0x53430286cb07ca 0x144c2b584430656) (w 0x186428785410c1e 0x1abc10f820b0942 0x4e4367808d01b2 0xe4446282ca813b)) (q (w 0x80c369834d02e2 0x92444a86c3040a 0x1acc24b86b7063e 0xf9404e86ab0146) (w 0x110c31186050d96 0x166c30785130ad6 0x82c25086170a1a 0x23406c86af043e))) (q (q (w 0x2204046c1390d9e 0x3663b485d8813b 0x55c20c878b0d8d 0x21404081810316) (w 0x5c606c85568273 0x17dc10fc1eb0925 0x142411186af087a 0x27436786cb011a)) (q (w 0x9c409e86aa869b 0x80c054816f019a 0x1acc1068249040a 0x20c04081fd046e) (w 0x86406444438296 0xda4355813d0062 0x1afc10c88b689eb 0x1adc221809509ea)))) (q (q (q (w 0x176c08c45418d5e 0xa8419985b10a1a 0x1aac1b586bb062e 0x25427a86bf0a82) (w 0x4e435786b70886 0x1b3c1a683e50296 0x15b42c185e1013a 0x1b2c04685090a76)) (q (w 0x4e61d784d2811b 0x189c28585d907f5 0xf9436984410aae 0x4e21a6c08d0d96) (w 0x13b436b844388be 0x142e237840689eb 0xdbc19d8457098d 0xd341a48047008a))) (q (q (w 0x17541fd4541846e 0x13d42a9c62f0a26 0x23436583e50a82 0xd3611b834d0182) (w 0xd3227ac5110b15 0x1b2a1a6c6cb087a 0x16c419b4511887a 0x14441ff85db0a1a)) (q (w 0x1afc1b2854b0d76 0x23436583e5069a 0x874250434d812a 0x175c28486110a83) (w 0x23436583e507f6 0x9d21a6c34d0d9e 0x162e1268557827a 0xd36365843d0699)))))) (q (q (q (q (q (w 0xe323b4c24d0fe1 0xf941fd488185ce 0x232e414888a918b 0x115c266833b014d) (w 0x11c02280430c8a 0xfea1a6c34d0182 0x127c30885090bae 0x234619d839c919f)) (q (w 0x154e22f855309a5 0x2342469c4570991 0x1d9a468c0470086 0x220c1fd48d5862e) (w 0x1b4c44683fa91af 0x223636583e5011a 0x12c246cc3170661 0xd3444648db8446))) (q (q (w 0x220c3de434d8a22 0x28c35d83e50a23 0x1b2c046834d0d56 0xa8441d48dd8d9e) (w 0x23741b486bf062e 0xd3435580a30d76 0x23436583e5012a 0x20ee22d84e4869b)) (q (w 0x10f42a948dd8746 0xe441c2455387ca 0x154e1d7855291bf 0x2232470c45f09a5) (w 0xcba446c6d30882 0x16c418b88e38542 0xf622edc5db0a1a 0xe4436188e5874a)))) (q (q (q (w 0x14242e485db0d76 0x11c22b84c70bae 0xcba2edc4a7008a 0x10f41fd48e7862e) (w 0x23436583e50bb6 0x223644686ca8bb7 0x2342a945db8bb6 0x123a046c6d70d96)) (q (w 0x194133455383d6 0x66421948e980ce 0x23b6033804511d7 0x227a477c0af06a9) (w 0xf9421e86170f2e 0x2362479c49f11e3 0x216c30748f58fd2 0x144c2d588e291ef))) (q (q (w 0x1afc18b83550b6e 0x23e635d83a30152 0x144c47dc5c707b5 0x4f41aa88fd8b6e) (w 0x1acc35588ff815e 0x1afc18b83a3044a 0x7ac0bb49018d76 0x240648084b29207)) (q (w 0x24041eb84ed0741 0x1a403280470086 0x208e41186129203 0x87409e849f07b6) (w 0x82c04a88f4920b 0x241435580d3019e 0x23e41d180830102 0x1aec35f89010d9e))))) (q (q (q (q (w 0xd443c8832e91eb 0x1e4618b82b50542 0x23e62dc86250c09 0x180e2898603092d) (w 0x24062df85d10ae5 0x1acc35b88ef116e 0x1aec35f83170d56 0x1e4436348b78416)) (q (w 0x16ac156886a920b 0xa84363832f082a 0x17fa435c3170f22 0x21aa287c4930a1e) (w 0x12b445b822702d2 0x1aec35f80670cee 0x1140cc843890d7 0x11dc48248b780ce))) (q (q (w 0x12c435f85db116e 0x21ae35d886b09da 0x22de1f181610811 0x16dc2d687a306a1) (w 0x183c30885130a12 0x22c424f47a3862e 0x21ac367800b0f46 0x23d41d186770c8a)) (q (w 0xf441c186bb0d7e 0x10c1d0806500d2 0x1a403283d7008e 0x11c02183a08f47) (w 0x117c21886ca90d7 0x128644984a091eb 0x241631c85b3065d 0x18d4483c6150bc5)))) (q (q (q (w 0x15be30a856e9213 0x574204490b8c6a 0x243e45786aa921b 0x144c488c5c707b1) (w 0x245626989138c5e 0xf6448bc8230935 0x246e21d83f89233 0x247628485ad11c5)) (q (w 0xfe422d843b0861 0xa84197849509a6 0x247c47086ca923f 0x142431785ad0bae) (w 0xf642e385c90a26 0x248631a84d2923f 0x1aea491c46509a5 0xe741c183a3123e))) (q (q (w 0x247e36b80470086 0x21ba492c77d09a5 0xf0c1ce492786d2 0x11c02187a3123e) (w 0x247e05180d48f47 0x173a476c8ed0d95 0x116c476450f8a1e 0x124c248843b087a)) (q (w 0x14342e683d891db 0x7ac476850d8bf6 0x88c35748ed8746 0x13b41b284b311da) (w 0x11741f5840691db 0x23b448c86ce9253 0xf0c1cf87a30746 0xf52476c043008e)))))))) (q (q (q (q (q (q (q (w 0x1e8c03480650722 0x142431188429257 0x24be3fd85c8925b 0x1ada498c4ef0965) (w 0x144c31084bd047a 0x1acc36b88610c5e 0x144c31088429267 0x24cc36949358c5e)) (q (w 0x24de31885f49267 0x24ee24689398c5e 0x23b449583a31265 0x19dc06580ba91db) (w 0x1f0431040cb80ca 0x24ce1f1880a9257 0x1274450c4451141 0x1a403288c0927b))) (q (q (w 0x12e23d1c8ed0f46 0x12e2460c5090c46 0x177c22085130c42 0x24fe42d85c691db) (w 0x25060238043073d 0x14244a1c5c907b1 0x210c1d189458c46 0x247a3d1c7a30da6)) (q (w 0x20c040822506d6 0x251e22283f8923f 0x14244a4c5f70919 0x252e25c85098c46) (w 0x2ea4a6c3a51231 0x253e03286770146 0x1afc1af80a90409 0x183c289856b129a)))) (q (q (q (w 0x84412387a3093a 0x17442e745138d66 0x18644a8c3e10ad7 0x183c1b588a292a7) (w 0x16dc31885c7121e 0xe9435f80a906aa 0x1292451c6bf063e 0x232425248239046)) (q (w 0x1b3c4aac8b1121f 0x228c1b383650d56 0x255e41483da9147 0x16dc31885c7115d) (w 0x25564aa86aa8b6f 0x25662fe85e5080d 0xad44adc3510b7a 0x17f42f2883492bb))) (q (q (w 0x257e15a83510b7a 0x18542dd88ef0d65 0xe9418f83d90b96 0x255436783650d7e) (w 0x208c1ec45bb8d56 0x25562e583d89047 0x208a309c8570c25 0x1afc3678857874a)) (q (w 0x3341b3836b0416 0xe7446888a30b76 0x20c0408043008e 0x228424d45bb8d86) (w 0x149e29380629143 0x228e102879f0405 0x1b2c21e809d1189 0x126c48e8610813b))))) (q (q (q (q (w 0x94c4808204918b 0x2346057820f11de 0xcba4b0c2b51069 0x13523f4c2a10fd2) (w 0x21d41974963849a 0x23a427448758936 0xad416448e989da 0x259e2fe85fa92cb)) (q (w 0x94c35949698922 0x25b645086d292d7 0x1b2c0f5843d0925 0x106417284310d5e) (w 0x20dc36382bf081a 0x18542fe85e30bf6 0x11c26b86350c6e 0xab436183a900d2))) (q (q (w 0x25be4b5835d096a 0x174431c896b105d 0x23d22e7c3d90b9e 0xea42e748f588b6) (w 0x250436184ed0dae 0x20dc48484d68b9f 0xa9c065834492e3 0xab44b886c7057e)) (q (w 0x1ecc4b5896f06ba 0x1b5c1d485cf0d7e 0x191402384c109da 0x25042dd86c30f46) (w 0x18bc43086b28197 0x124c2fa85cf8c62 0x12bc20c86af03d6 0x17f42fd848c92df)))) (q (q (q (w 0x119449d84d692e7 0x10ec4b5896f0d8e 0x25ae36183a90992 0x7ac35582270d5d) (w 0x82c13a8273027a 0x18c42c084b312df 0x1acc12988610c5e 0x1b0c1d4896b046e)) (q (w 0x134c3e286068c5f 0x16ec3174631892e 0x161a065c9410196 0x1f16246862f92ce) (w 0x4f42fe85cd07c1 0x23a436b496b8bf6 0x32e4a087a30196 0x2462474c79b0b79))) (q (q (w 0x144c27549418752 0x17f42f2840708b6 0x22c41f1849d0c2e 0x250436b835d055a) (w 0x16ec36180cb0d9e 0xafc00545138f46 0x19dc1ae85130d8e 0x144e3d185bb0c8a)) (q (w 0x1b3c289894d0d7d 0x11c1ce86c30196 0xa8416440cb8086 0xd742ddc2ad0a27) (w 0x126c30b85fd0b36 0x1e8c06583910d76 0x22c615083368bcb 0x25b24a0c45b0919)))))) (q (q (q (q (q (w 0x111444f45e58bca 0x11dc272494d87c6 0xafc05d836292eb 0x19402180e692ef) (w 0x17f42cd851292f3 0x191433b800a8b37 0x2214171809c92f7 0x18942eb806512f6)) (q (w 0x25b42f2849b0c22 0x123204ec7a30196 0x27435f45d7888a 0x15d62c68574813b) (w 0x189c2f2c6150b31 0x204c1024885859a 0x247c05d497d84ea 0x1afc1af80650cee))) (q (q (w 0x21ac04e86cf0f46 0x11c1b283a090d7 0x27436786bf0086 0x166c2b8404390d6) (w 0x82c10282ad0d76 0xe32435c6b30152 0x3543ae800b051a 0x256431b475d8176)) (q (w 0x94c435875c92b3 0x191433b80470d66 0x20c0408065008a 0x10c1ae835f0722) (w 0x1b5c3d180cb0d7e 0x21ae30a853c8ebb 0x1d74276826709d1 0x10c3d1806700ca)))) (q (q (q (w 0x1662021c09d0d9e 0x1aac2a582c9118e 0x1b3c156804306d2 0x2ea2a5c6bf013a) (w 0x1e8c2a5836300ca 0x1b3c02183690cee 0x232021c6bf013a 0x19c032826709d2)) (q (w 0x217a046c0430f46 0x117c20884d3055a 0x13b436b8487075e 0x1b2c0338069011a) (w 0xe4435d85db062e 0x1762046c0430196 0x234446409d8c2a 0x117c1d78914811b))) (q (q (w 0x10c25784ed0dae 0x160c28c896e8a97 0x8f425f86230c4a 0x1b4c21f84b50d6e) (w 0x12fe365808d0a96 0x5cc062834f0599 0xf6424980950062 0x1aec48f83450d56)) (q (w 0xfe41fd82910542 0x14f42cc85fb0b92 0x18542fe86250bb2 0x12e431386290c46) (w 0x10f41f286d30086 0x1aec18b87e282e7 0xf9421e81730722 0x23425f84190d5e))))) (q (q (q (q (w 0x23602180cb0d96 0x1b5c0b9c3af07b1 0xd3c2768974869f 0xcbc2d686250b92) (w 0xe4435d83170542 0x23402180cb0f46 0x12fe46085f6869f 0x19c475845b1295)) (q (w 0x1140238459011a 0x2361a786d3088a 0xa84197876b0b5d 0x146630a85ae869f) (w 0x1b5a1a7c445069d 0x14f622d846509ca 0x119436b826709d5 0x210c369454b88b6))) (q (q (w 0x101c2f086250c46 0xad404686c707c6 0x1666021808d0d8e 0x16622d6c43b043d) (w 0x1e8c03380650a96 0x1e422a5c08d0d8e 0x1b1c36b8599875e 0xe4435d8043011a)) (q (w 0x13922d7c0cb0a96 0x258402145d989da 0x1e8c04686c70a7a 0x2362a585af09da) (w 0xc5c046891d0bc1 0x32c02183910d76 0x1f84197408d8a96 0x14f615a82a10592)))) (q (q (q (w 0x152e35d83171189 0x16be22481e90925 0xe44046854b0d9d 0x14da021c0430196) (w 0x18c05a85290be2 0x32e27984e4816b 0x14de00c801d068d 0x152e24b88f906a1)) (q (w 0x176e203885107f1 0x1822311c28b05cd 0x187429146778f32 0x1d7607d838a8a47) (w 0x1dae1f183e50e91 0x1da3ccc12906c5 0x19dc3db48518d3e 0xd941a146778542))) (q (q (w 0x217e18c88e28f6f 0x223600c801d0689 0x125a413c02b104d 0x92410146058c0a) (w 0x1f8a471c20d118f 0x8f438e48f987c6 0x117421f848c923b 0xe6c1cc805492df)) (q (w 0x178e40b85e292ff 0x9a240bc93b0ee5 0x1eca134c26b00e2 0x152135c129025a) (w 0xe140de80fb0f4e 0xe442658981870e 0x14402784569307 0x261e12e8230930b))))))) (q (q (q (q (q (q (w 0x11522c7c61d0b1d 0x1452229c45300a6 0x17da22ac0630a46 0x123c25d861d8ff6) (w 0x262e1f184089313 0x177a4c6c31f0e4d 0x26222efc48d126e 0x55c0c04937888a)) (q (w 0xf0c275498f83ca 0x264e1d1835c9323 0x13aa492c3a91249 0x1f1c477499588ee) (w 0x60e0ab8182932f 0x266622d82ad0821 0x80a4cdc43d0e55 0x120e2c1c7038a))) (q (q (w 0x22b410341c789f2 0x22b63fd85b889f3 0x17ee2fd85fd0b99 0x12541fc499d87be) (w 0x268618f8350933f 0x148602085c50a41 0x9944d1c3b509ad 0x73c0e68202934b)) (q (w 0x269e1d184e8839b 0x17b2291c52300c5 0x17f42f745ed8c4a 0xc4e17083128bdf) (w 0x17f617084790861 0x7ba4d4c93909a9 0x7444449ab835a 0x188e17986229113)))) (q (q (q (w 0xaaa0aac01b02a9 0x7415342ab803a 0x7600e82a8854f 0x4fa0b5c02b02d5) (w 0x2140f7413f8106 0x2fe01480be83df 0x2f20b4c02b02d1 0xa405d40bd8052)) (q (w 0xaa601687a88177 0x50a01ac0270069 0x20c0a041438106 0x7c604281f08283) (w 0xc52053c019014d 0x9c01b4087810e 0xb0e01682c2806f 0xb12163c02d058d))) (q (q (w 0xb416042c5805a 0xc5601688468583 0x26a3d4c0851355 0x3c019409b8022) (w 0xaee01282ba8067 0x5420b2c02302c9 0x8405b41518026 0x1ec601687b0816f)) (q (w 0x25da423c45d109d 0x8c3b8484f8012 0x1e7e010879e8ee3 0x122edc3e30bb5) (w 0x140400244fd89fa 0x140e28180048a03 0x102002c5050009 0x147402045058a3e))))) (q (q (q (q (w 0x147629480628083 0xbc2031c52b00c5 0x16a419442f18b4e 0x147e30484968653) (w 0x125a294c607092d 0x17442df44978c16 0x150e2c685428a57 0x15e22bec58d0af9)) (q (w 0x18942e145798c4a 0x169e31286048b1b 0x1592294c6150a51 0x187c2d145658c3e) (w 0x145e30685168b47 0x153a29ac60d0a69 0x183427e454f8c1a 0x14062f8850089fb))) (q (q (w 0x1472282c5f10a09 0x1714281451d8be2 0x18e2e280628a07 0x2a002c57f0009) (w 0x1bc00540298052 0x9e013800a80df 0x2a015c02b0015 0x1ac005402d805a)) (q (w 0x1b6036800a80d7 0x2a2bfc6930015 0x19fc00545a98d0e 0x170e34b800a8b7f) (w 0x2a2e2c67b0015 0x1a9c00545d18d36 0x181634f800a8be3 0x2a303c6a30015)))) (q (q (q (w 0x1a2c00546098d06 0x2e347800a8c17 0x1da004c00900ed 0x7c01940778c7e) (w 0x5c01a403380f6 0xde00b8036806b 0x9a0e8c1d10f51 0x191403b4027802e)) (q (w 0x15fe32f857e80ef 0x16fa2d4c6530b51 0x198c2e145bf8c96 0x171632485c48b87) (w 0x17c22e8c6670ba1 0x19ac30245f18ce6 0x181e33786068c0b 0x182a304c64f0c11))) (q (q (w 0x196c005460b8cae 0x183628783dc8017 0x574101881304e5 0x10e230ac249041a) (w 0xa3a0d9c4310366 0x834139461f85c6 0x6cc02a46258492 0x116231fc3830726)) (q (w 0x105a32fc4310366 0x7f2331c02d0056 0x39a335c01b0032 0xa9432f466f80a2) (w 0xe3c31f467b8516 0x4141a0463f8f46 0xe7c1a0467f868a 0x2bc38446838cfe)))))) (q (q (q (q (q (w 0x83436d46878dc6 0x83c36c468b8432 0xda345c68b0dde 0x5540fe40378102) (w 0x1a4e09580be8d1f 0xf3e1e98073079d 0x12241e9c07107ad 0x10341b046978622)) (q (w 0xf54038812b0912 0x1c4a1e7c3cf0622 0x1a6e380874f1266 0xfe234fc25d09ad) (w 0x218438146a387ca 0x1dac22083f88d4f 0x1ea635187548f47 0x10a2499c12701cd))) (q (q (w 0x2384386497788ba 0x11043aa49ab8d3e 0x135a3d4c7a9135b 0x1a9e35389af849a) (w 0x1b924d8c21f0db1 0xa41b049b392de 0x6cc0cc49b5805a 0x110438649b78872)) (q (w 0x26ee05783589373 0x26f638e82490461 0x26fe1e583cd0011 0x1d1a21ac1970869) (w 0x1cca4e0c73d074a 0x27044e1c3a9075e 0x271618f83549383 0x271e39383a50e49)))) (q (q (q (w 0x1ca24e4c3e30e69 0xa8c19749cb87c6 0x164e0028592939b 0x1a7c4e7c5a70c65) (w 0x274e29a852693a3 0xf9439f84770e81 0x11dc39549d587c6 0x275e1f183e50e52)) (q (w 0x15fa4ecc1eb0c29 0xf7a361c6c30012 0x92438949db80fa 0xfac237863093bb) (w 0x277e12e82048c63 0x18ea4f0c20d0405 0x24fc1ec49e389ea 0x279e083839c93cb))) (q (q (w 0xf6248ac4651229 0x212c19749e98ad6 0x27b60f5849093d7 0xc9c19280df0edd) (w 0x27c60f5827293df 0xfbc4f9c3250b4d 0x1b1434a852487df 0x27de1b284ae93eb)) (q (w 0x16444fcc27f0575 0xc429382cd059e 0x27f619384fc93f7 0x27fe1d180a90f65) (w 0x280618d831d0f11 0x280e1508519065d 0xcb624a832d07f9 0x1d72502c45f0ee5))))) (q (q (q (q (w 0xbec15380550516 0x6f41c88537068e 0x281e499838a8ebb 0x1d7408180550f4e) (w 0x131c0de85371306 0x1322081c3910996 0x2604263475d8ef2 0x111c24649818996)) (q (w 0x282601882ce9307 0xf6a505c0090055 0xc5c1aa4a0d8276 0x28461f28736941f) (w 0x159e07285670329 0x2da509c2a10801 0x274e10281cd13a6 0xa5e18d8297065d))) (q (q (w 0x1d42142c2850b4d 0x1fc0bc4a1587ca 0xc5c39e4a1780f6 0x135c05487ee9433) (w 0x1fbe2b68633040a 0x149c27e82971149 0xebc49142978a46 0x286e1d78a0e9247)) (q (w 0xb2a3dac3e90f69 0x2640644a1d8542 0x28861d983d8943f 0x652511c30306a1) (w 0x15240724427884e 0x3c40680c4944b 0xdac370480d8022 0x15ac1ed4a2786ca)))) (q (q (q (w 0x28ae1b584b29453 0x45608a808f01c9 0x155a516c4650e51 0x1fec4004557847a) (w 0x1e0e0ae8782945f 0x261a518c24d0aad 0x6342194a33822a 0x28de01982cc946b)) (q (w 0xb3251cc2ad0599 0xb3a51dc025003e 0x27e601882cd13f2 0xdf251ec1270715) (w 0x28f41c24a3f81ba 0x290614482a6947b 0xaea521c449091d 0xc450482cd0526))) (q (q (w 0x291e18b8350948b 0x29262de887b1475 0x216c2ca4a4b86b2 0x293e1908350949b) (w 0x11c41598959107d 0x20fe1c8834288e3 0x293a4acc3670685 0xbbc24642af855e)) (q (w 0xf6408983e0949f 0x293652682c894a3 0x102529c4f50ba5 0xbcc1534a558a2e) (w 0x9e252cc28b14af 0x297610c8a5b827a 0x1db428d84470925 0x1db4223851a94bf))))))))) (q (q (q (q (q (q (q (q (w 0x298e49784b894c3 0x2996203849506a1 0x117c26a4a67856a 0x94010835694d3) (w 0x29b615084fa94d7 0x97e12f846d09a9 0x147a537c07f0921 0x20f44704a718f2e)) (q (w 0x1d2253ac4fb14e7 0x29de26988e108ca 0x29e6483885d14cd 0x125a53dc1e704e5) (w 0x15f431644978b66 0x16ce22284928afb 0x6840ca4a7d80fe 0xc641be4a7f828e))) (q (q (w 0x2a0e03d82ce9503 0x2a161b0830d0629 0x1e2a543c0090051 0x72c103478b87d6) (w 0x48c05d4a89840a 0xf2c24084ea9517 0x2a3e23285d6951b 0x12fe5478445097d)) (q (w 0x542547c36506b9 0xfe2290c5210aa2 0x20742fb455194e2 0x1f4e3e9849c94e3) (w 0x15b2548c23d13b1 0x2741fc4a938b4e 0x90c3df4a958c4e 0x1efe26484c70482)))) (q (q (q (w 0x2a5e120824300a9 0x2a6615b82b90edd 0x102a54dc84d0599 0x2a7e1ab8a9d91d2) (w 0x19ac265808d0f1d 0x2a8e1d786a69543 0x99c094811f0199 0x47e2ec84e903c6)) (q (w 0x1a4c1e4813f0199 0x1f5c5518673023e 0xa8418b832f0b56 0x195c25983690cb6) (w 0x23402a80170032 0x2a841218391072a 0x48409f4aa5844a 0x2aa634980cd154f))) (q (q (w 0x6400b811f06d2 0x25f208fc4ed0966 0x25f609e820f015e 0x2c1b1840d0585) (w 0x99c039812912fa 0x1c2ec84e903c6 0x92411b84ed0962 0x25f6327866b0ca6)) (q (w 0xf64555ca5304e9 0x15fa556c13d0746 0x283c18f860b0206 0x8142b9852b11de) (w 0x19163228007015e 0x9241078aad12f9 0x194c327866b046e 0x2ab61b2888c92fb))))) (q (q (q (q (w 0x15d410282490b51 0x99a557c20f000e 0x25f42e24ab1824a 0x12400381f3023e) (w 0x7ce27684cb023f 0x26da4bec3090715 0x4c41ed4ab388f2 0x46c5538386956b)) (q (w 0x2ad40664ab7827e 0x21742b58a0f0152 0x89435386350c72 0x23443248019002e) (w 0x195c3278317075e 0x7cc339865b0a6e 0x14de301862083e7 0x16fa507c8010b51))) (q (q (w 0x18b45074ab583d6 0x283e00380af155e 0x12411282450cd5 0x193c50786490096) (w 0x1c0f986070cb6 0x1dc092838c83e7 0x298c1ec4a0f85ce 0x12042418a0e94c7)) (q (w 0x19cc27284e908ee 0x1c02683a3075e 0x2abe2b588ba941f 0x2aee25c8ab98c56) (w 0xdac2e28abd888a 0x13425b83a1111a 0x2afe0f98049000e 0x1324242842d0719)))) (q (q (q (w 0x99c08f8073024a 0x13b427485d903c6 0x15fc2768a0f1583 0xe8c1d783a50ce6) (w 0x16dc44c4a0f800e 0x22341b585c50b6f 0x2b042bf839d063e 0x124003804d0b86)) (q (w 0x47c4694ac1941e 0x1764560847711a7 0x2b06276804b009a 0x4b4561c07504cd) (w 0x17141058644958b 0x193c08f8aa51542 0x91c0968ac507a2 0x2b042768a0f0096))) (q (q (w 0x7cc0038abf0c0e 0xad42a546458cb6 0x195c2a5c3eb062e 0xf4423f83910cce) (w 0x139c1888a0f00ee 0x181c56084ed0c8a 0x1c2e181f3157e 0xc7c4af40778cb6)) (q (w 0x170c03b83c90afe 0x196c0f98ac1141e 0x13b432284e708b6 0x1de0038abf0c0e) (w 0x13b4025804d11a5 0x1914273807708ee 0x1c55f860709da 0x1de23b84e6809b)))))) (q (q (q (q (q (w 0xf62322c8d10c9d 0x195c18b82a113d6 0xc7c3224667941e 0x22341b5857f0b8a) (w 0x283c0f986670722 0x19cc0038abf0c0e 0x4fa026c65b009a 0x7ce06a80d1023a)) (q (w 0x124a312c1eb0c49 0x1254199464592ce 0x199e11384b28cb7 0x74c0f7488d86d2) (w 0x5c00d81870316 0xfa43c4401b8096 0x2e409f48d187ce 0x160a469c0d501a2))) (q (q (w 0x16742c447f98ff2 0x7ac52e8a0912bf 0x17142df82490542 0x195c00382250446) (w 0x193c329804d155a 0x149c2c88a44941f 0x269412f808f13a6 0x8141188773101e)) (q (w 0x15bc2f285790fae 0x18542c285830b02 0x18f410681eb04e6 0x2ab432b83490c86) (w 0x194c1248237009a 0x12c122811f0ce6 0x193c507866b0092 0x29162a681508b23)))) (q (q (q (w 0xff445b8aa19402 0x112404e89070a52 0xa843b988170c6a 0x170c1f18465154b) (w 0x1644325801b0832 0x2ab432b863d001a 0x19cc3298007009a 0x1240258245023e)) (q (w 0x6e3278a0f0cd6 0x1502024c2c306c5 0x4f413a85851022 0x2a409880cc8097) (w 0x6c24f8604809b 0xfcc197411f800e 0x1d9a1f9c7df0b4e 0x94c1014541863e))) (q (q (w 0x193e1c883468b23 0x195e13181cd09a9 0x6c30282110c11 0x924329401b800e) (w 0x19ae11e84ba8ca7 0x19ce0f381cd091d 0x16a23b3c13507b5 0x134a507c0070472)) (q (w 0x9ca556c46b0766 0x186c27a81e9141e 0x283e329801b023e 0x124c0e6830514c1) (w 0x190c31e800d0922 0x183c3bf861712ce 0x192a006c01b023e 0x33400681eb0442))))) (q (q (q (q (w 0x44c09e813b0c92 0x5c1f083d90262 0x194c10280a90032 0x15ac507860f0efe) (w 0x3600d811f0c32 0x236200bc0f511b1 0x5e00b827501e2 0x6613c80f304e5)) (q (w 0x182200dc2611345 0x183a003c007001a 0x2cc1aa400d8c06 0x47e2ba820681e7) (w 0xd5a130c28105ad 0x2b410242d791ee 0x45c26b463d84ca 0x105a132c265040a))) (q (q (w 0x106425a464382d2 0x192e08e80be8c93 0x218a329ca550065 0x2abc2c448d98fae) (w 0xa8432d889e91ef 0x268e3fd85828cb7 0x135a507c2730976 0x13aa52ac1110226)) (q (w 0x10c2530c47d078e 0x2b061c28abf8622 0x2b1618f83a506a9 0x1fc2563c46f09a9) (w 0x21d2564c60f0fae 0xe9444c4acb8632 0xf141af4acd863e 0xc7c1d28350959f)))) (q (q (q (w 0x30e05780c295a3 0xc061ab830106a9 0x170a1aac6450b0d 0x191622d84650cc6) (w 0x1912569c477082d 0x116c20b4645800e 0x94c3044ad58b86 0x2b6607d80e695af)) (q (w 0x8740254adb870e 0x2b761b289b48097 0x1ac03784f107ae 0xbcc5034adf800e) (w 0x7dc1a38a970486 0x1ac2668adb12f6 0x6dc0f74adb800e 0x2b860d88198836f))) (q (q (w 0x1742179c2f305c9 0x2074179843709f6 0xd1c148849b0c22 0x2b6c037860503ee) (w 0x1c03684cd15c2 0x12a406985c485e7 0x1054098813d094e 0x9c15a85c307be)) (q (w 0x1c0158029005a 0xc7c42e856b06a2 0x136400586350c72 0x191456b83630752) (w 0xbcc27685f115be 0xb42638adb0afe 0x1242179c0070052 0x105c20c845b156a))))))) (q (q (q (q (q (q (w 0x259c44c85c3082a 0xf642e585cd10ba 0xe9418f802b005a 0x1c17983910afe) (w 0x2ad60038adc89b3 0x136655a84d90015 0x15ac1c888e50afd 0x1814179849b0c32)) (q (w 0xdb400542f389b2 0x126c30c856b05e6 0xa401684d90c0a 0x246430242f3800e) (w 0xb41b18ab50746 0x123226cc0070052 0x21744b3889915aa 0xb41ec85cb0b9a))) (q (q (w 0xc7c1d280070056 0x15fc21d84d90016 0x126a26cc2f30722 0x7dc1a34ad5801a) (w 0x2b6e1f28ad495af 0x13ea56ec3b909a5 0xbec1534adf9106 0x1364179834115c3)) (q (w 0x106c4a0841695c7 0xb424d861712ce 0x1814179843b0056 0x2b5c2654ae5800e) (w 0xbcc57284a715c2 0x2b5a572cae309b2 0x2b9e26c82f315c2 0x1744574c45d0919)))) (q (q (q (w 0xbcc21d897b0ef2 0x170c24d861712ce 0xac0168ae5082a 0x2b841a380a5000e) (w 0xf7a179c4d905e6 0x4f41d78837102a 0x2c2e285f1056a 0x181455a836b09da)) (q (w 0x136457384cb05e6 0x2b9420a85c315c6 0xbce003802b005a 0x1e3226cc0070ef1) (w 0x1c02a4605800e 0x1de6003878e80ab 0x198a3c6c00712fd 0x1c0164663800e))) (q (q (w 0x1e3e00389b4805b 0x1ba015c0070055 0x1c014406f800e 0x1ae003806a8053) (w 0x1b231fc0070c7d 0x1c505406d800e 0x25fe0038980902b 0x2a1a3aec0070eb9)) (q (w 0x1c54b4981800e 0x1e00387be936b 0x1cd23dfc1e90a49 0x242e24a0b8f26) (w 0x25f41c345c58d56 0x80c22d887892fb 0x13ea43cc25d0ee6 0x1002543c49d0f42))))) (q (q (q (q (w 0x1c4254bc0150026 0x1822571c721118e 0xa7a572c6b30012 0x59c209444d889a) (w 0x136412184ca95cf 0x27f619289fc95d7 0x2bb617e810700a9 0x2992577c3650681)) (q (w 0x1f72532c7c110b6 0x141c2f94af18832 0x17ce08280a68a0f 0x10a252bc76514ad) (w 0x28c1a14af3887a 0x2bde05f80d295eb 0xebc24d85cf0c1d 0x201e3eb88068b9f))) (q (q (w 0x20c040806515ed 0x2be6111841c95ef 0xa842468a7107f1 0x2bf609e895695f7) (w 0x223a57fc9a304e9 0x28c1b84b01888a 0x126c3d083fc9607 0x133411b82728f43)) (q (w 0xcba582c43b0916 0x4cc1ed4287850e 0x2c2621e88d6960f 0x105c208817d0841) (w 0x2c3617183849617 0x214a4bcc979070d 0x288a429c0310432 0x7a42474a23860a)))) (q (q (q (w 0x79c3df444b8896 0xc7c1dc88988f7f 0x10640b581808773 0xa244a78360961f) (w 0x2bbc1b287b7054e 0x23ea4a7c08d008e 0x2016129813d100a 0x89c57b4b11875e)) (q (w 0x1afc58886ab06d6 0x10424a7c6b3129e 0x116c36382ad0832 0x216c26d889906a2) (w 0xcba57bc3af0fae 0x94c1508af70b56 0x1aec35f83170d66 0x2ec1b14af7929e))) (q (q (w 0x179415082c9055a 0xf82589c0c100ca 0x20141d18b130b96 0x253c35d86b3027a) (w 0x23ac365480595ee 0xf8c57d843b087a 0x1064363848908ca 0x201435583690fba)) (q (w 0x1a44a786bb15ee 0x20162678067008a 0xaea143c2a1050d 0x14542c782870fb6) (w 0xa8416782c90066 0x185c43d86110fbe 0x127430787d7101e 0xaee1da8766850f)))))) (q (q (q (q (q (w 0xa1e0b68349050d 0x1b3c14385cf0d7d 0xd740198a38850f 0x218429183a30a2a) (w 0x218c35f8367134a 0x5b433a807908da 0x13543558253101e 0x21ec12982870d76)) (q (w 0x127430787d70c2e 0x1aca143c6cf0422 0x51446b451590e6 0x164405581650f6a) (w 0x1454232848b040a 0x79c293876d0f92 0xa1c09e82bb04f2 0x1dfc2b584f5101e))) (q (q (w 0x183c30c861b0fae 0x20143678211093a 0x94c33a80790c82 0xb0a03cc16d0d66) (w 0xea44304287851a 0x25e22c7c8690a2b 0x11622e7c8610746 0x154a320c045008e)) (q (w 0xb8c4bd46759352 0x1abc129867511ea 0x163c361864100f2 0x19c03486b30da6) (w 0x117c33a458f80ca 0x94c2c786cb0c83 0x111403c86af0d66 0x173c361458f8da6)))) (q (q (q (w 0x19403380690a2a 0x1a6359858f0086 0x94c0f58b050925 0x13d431b89670086) (w 0x1abc10680690c76 0x1a62c786b300f2 0x8dc266843b0ce9 0x1acc106825304e6)) (q (w 0x7ac034858f0086 0x161a2c7c0790d5e 0x1abc0f5858f12d2 0x1022034c06900f2) (w 0x94c1f1815d0bc6 0x163e22488a480f3 0x135a2e7c21b0939 0x19d61da85e384ae))) (q (q (w 0x5e450483f70925 0x17342ae85e512ce 0x4f40f583df0b96 0xcba0bcc0310432) (w 0x242426d46cb933e 0x1f6e1f28b088f93 0xfea23ac50708e9 0x1292283c3e9028a)) (q (w 0x201609e821d12a6 0x1aca430c2a11601 0x116c3e248eb841e 0x99c12484e704ea) (w 0x19c03286b70d66 0x132c47582370876 0x1b5c02184ed098e 0x2014367813d00d2))))) (q (q (q (q (w 0x92457f84ba8f8b 0x1adc359823d041e 0x1f143698445027a 0x1b1c13380768f8b) (w 0x19c032889f07c6 0x10ec022804708ae 0x1a436b8043098e 0xd9c27b40459106)) (q (w 0x20411080a301aa 0x1aec3e286ab0106 0x87a022c6cf008a 0x1abc023c21b0fa6) (w 0x10c263843b008a 0x207436540458d9e 0x2a43e844f78fbe 0x1b3c022896c8d97))) (q (q (w 0x1f4e04a81fc808b 0xca022c4f30089 0x16b4266445588aa 0x259c312823711d7) (w 0x1acc30d84f50c2e 0x23d411086ae91eb 0x10c3e286ab0d6e 0x23d636780450936)) (q (w 0x133435d843b0cb5 0x33404a80a303f6 0x8140ab80a90302 0x20c04082490406) (w 0x10c3e286ab010a 0x1dfc30887df103a 0x84447a849b0c1e 0x7ee35b80450d9e)))) (q (q (q (w 0x185c4b3804311d5 0x1abc0f58273046e 0x126c30d84f503f6 0x10e02286cf0422) (w 0x1acc02182490d6d 0x89c587818a8087 0x1aac042808100ce 0x2fa022c0430f8a)) (q (w 0x19406680d506d2 0x10c11280830102 0x26da032c7c50d56 0x1b1c23b8ad3051a) (w 0x16c43cb83f907c6 0x1afc18b82a10666 0x1a436b8369069a 0x10c48f86bb12f6))) (q (q (w 0x5a404a87c50d56 0x19c03281f9008a 0x2064d1862480cf 0x1b4c041c23d0cd6) (w 0x1aac033886f09da 0x1a436b80430f8a 0x11435786b70d66 0x1b4a022c06503f2)) (q (w 0x11421d84cd088a 0x10c046806503ee 0x11618b834e8087 0x17a2032c3e31121) (w 0x55c3f54067823e 0x21611e862480d3 0xf62046c36901a9 0x9bc1ef40bf8752)))))))) (q (q (q (q (q (q (q (w 0x7ee12e8202823f 0x198a1a6c043104d 0x170a32dc0430012 0xa1a355c0430012) (w 0x7640cc4287860e 0x142e1f5850a8d5f 0x27d2359c3e515e5 0x9454c46618cc2)) (q (w 0x1aee21187a28d6f 0x78435fc0431029 0x1b3e0a588088d8f 0x181a369c1d50311) (w 0x121236bc0430012 0x11f427247a383c6 0xbe41d047c58796 0x22241c6838501fa))) (q (q (w 0x20561f183f88fd7 0x155a413c0431301 0xe82448c20f0492 0x3f407348eb809e) (w 0x99a47ac38d070a 0x14dc25c491f8252 0x254e17a82e6929f 0x1e24b6c2e30581)) (q (w 0x219c4d7497988de 0x11bc2ed497b8cd6 0x219c33545db856a 0x13dc2e4486792c6) (w 0xd3a4c0c2a107b2 0xa844cfcb01092a 0x26a612e8208934b 0x18424fac3170019)))) (q (q (q (w 0x5840a84a39945e 0xf940064a9982ba 0x4b40928386801b 0x2bde09180e695e7) (w 0x13aa462c3191189 0x10642094aff8906 0xc1c14682e4960b 0x211c474835885cb)) (q (w 0x18dc49148e9856a 0x2bac26349238f36 0x26d43ae4aeb8086 0x2c260218395072e) (w 0x924451c2111145 0x10c00485a8961f 0x290e0f48a429627 0x10dc21881dd0331))) (q (q (w 0x2c5612984da8333 0x11943e4c7c91061 0x2c66484898a962f 0x1024181846914bd) (w 0x15c44b3879b0816 0x9cc00c82030472 0x57439083e31172 0x7ac36886a10cda)) (q (w 0x293652683568607 0x105420881e102d1 0x2c6e24d870e94bf 0xe1458ec0fd15ed) (w 0xc2c58fc38d0fa2 0x10c00485be9643 0x10c26c84329647 0x28c44d1866a964b))))) (q (q (q (q (w 0x6f40dd81fc9347 0x2c9e08382449463 0x2ca6494879d0409 0x28e61088a390939) (w 0x2cae17d82fd068d 0x10c1e383c910a1 0x21460218850965b 0x36e02080db0a4d)) (q (w 0x2cbe05181010685 0x152598c3670689 0x2cce0218393071e 0x204425189af0e25) (w 0x2cd631087d70c4e 0x2cde18d831d0ee1 0x181226cc04309b1 0x10c02a46058086))) (q (q (w 0xaa602182a880ab 0x1ec201ac0430069 0x10c3bc47b18086 0x1e36021878c8ef3) (w 0x224dfc043137d 0x10c08140098086 0x25fe021897e8207 0x26d23aec0430eb9)) (q (w 0x10c00349b58086 0x10e0218aec800f 0x2bb63198579130d 0x2ce610681590b21) (w 0x139a169c2d30a49 0x7ac52e45258906 0x124c30e866a9677 0xa844f588e4967b)))) (q (q (q (w 0x131c1cc89b493d7 0x84436d4b3f8992 0x255c417421d843a 0xc5c16b849a9683) (w 0x33407b813e85af 0x4fe4df836281ef 0x7ba069c03701a5 0x6d60c48187036a)) (q (w 0x7be11e87f90aad 0x2a3fcc4f309d1 0x7ac4c4400b8012 0x2d0e17181989313) (w 0x2d1623d8479104d 0x17c209bc137143d 0xafc20b4a1f8012 0x2d2615f802c968f))) (q (q (w 0xaf600482bd027d 0x5a22bec57d0461 0x86c4f84b4b83be 0x2cc60518b3093e3) (w 0x194e09d813d0ca5 0x26d45a6c15303f9 0x28c1a182f90f1a 0x2bd25a7c3671662)) (q (w 0xc643994b5186ce 0xe2a5a9c8e7065e 0x17824bec97d0c46 0x96c3b64b558bda) (w 0xf942a8425984b2 0xe4c3db425b887a 0x1c344b7870a8aa3 0x2d6627d873696af)))))) (q (q (q (q (q (w 0x29d63ad8a750ea5 0x1ce241ec83d07f1 0x26cc3734b5b875e 0x1d3449188469367) (w 0x2d763ad873b0ea6 0x1cea5afc3af0e69 0x25ba5b0c75b075e 0x1d543a787a914e2)) (q (w 0x2d8c41e8a7696c7 0x20f65ae876b088a 0x2d8e3ac88750e61 0x2d9638b83170e29) (w 0x1d4a5b3c3eb0811 0x20744a3c94709f6 0x2dae07c80e696d3 0xe2609681250711))) (q (q (w 0x10ca5b6c4f51675 0x2d7a5b7c1e303b6 0x2dc626b84d508ca 0x5742ea87c10f15) (w 0x1d3c3aa87130f52 0x12725b9c7010eb6 0x10f43a94b75843a 0x2744a34b77888a)) (q (w 0xa9a4a3c4d70c6a 0x207a5bcc0e700a2 0xd6c160481f8062 0x23a605788e886b7) (w 0x1d3439d86eb0e22 0x14c1224b7b8ea6 0x19bc1554b7d80a2 0x1ea63d4875a96ff)))) (q (q (q (w 0x1d6c3a789ad00c9 0x3643354b818e62 0x46608c87529707 0x251e3b589471701) (w 0x2da624d8b690c21 0xe2a5c0c6290cd5 0x1c44448b7f96fe 0x2e1e27d8754970b)) (q (w 0x21825c4cad90999 0x1d543ad8b8b87ca 0x19bc00e4b8d8e62 0x22243ba838b0012) (w 0x2e14444838904da 0xe260ae878a803b 0xe12321c4190c85 0x2a1c38f466f94b2))) (q (q (w 0x211c38d47758e3a 0x206c335891d0e2e 0x17543cb87c10c52 0x1e2e222876b07f2) (w 0x106c1a1836b16f6 0xa440368289082e 0x2de2444c12516d6 0xf0c1a688890012)) (q (w 0x19bc1d183c709c6 0x7600e897d024a 0x22263a9846f0e99 0x9a25bcc2890581) (w 0x11042ed401d803a 0x1d443ab87390e96 0x133456c897c8bb7 0x191a00ecaf3003a))))) (q (q (q (q (w 0x152c3a7480d901a 0x1bd22a5c7550e7a 0x196a505c7071416 0xda45454b85890e) (w 0x2b1a5c7c36306ba 0x78c21849099212 0x1d5c25f874a9723 0x295c5c84b938eb2)) (q (w 0x10c25cac01d03c6 0x7433784e314ae 0x765ca8af304da 0x9b607e812501cd) (w 0x223a52bcb77111d 0x9b41c6488f8ed6 0x1cb4473873884db 0xbe41554af38936))) (q (q (w 0x1d5a5cbc01d172b 0x2da65b48b999602 0x2e6e00e82f9054d 0x745cd828b04d9) (w 0x2e7e20b876a973b 0x174422088830d45 0x220e36b8b2d0012 0x2da4259841715f1)) (q (w 0xf1c5bc834d173e 0x4b427084e30786 0xe4419c8291173a 0x2d72270c01d172e) (w 0x9a2447cb77111e 0xc44004426989c2 0xe0c5c88b9b0eca 0x741348b9d025a)))) (q (q (q (w 0x9a60f184e4803b 0x1d4c39d88470e99 0x1c5c05786dc89c3 0x1cbc18b873a9723) (w 0x9b6171826c972f 0x7f210ac2150f05 0x1ac1334783814e 0x2e7609c87169737)) (q (w 0xc4e1e3847d0625 0xfe440e85f7091d 0x1d441f28b98973f 0x2a563b58a949733) (w 0x2e86232845f0e91 0x2e8e25e88951239 0x220e1e383c91105 0x1c825d2c24d0e39))) (q (q (w 0xbe41c24ba7849a 0x1a8a5d4ca59054e 0x22524dcc70d1372 0x1d543ad87a901b2) (w 0x35432580d081b3 0x49e0938b6a81a3 0x1c12325c97d107e 0x2e9441747a984ba)) (q (w 0x924388483f8e6e 0xe14093838a9757 0x2ebe1298702975b 0x25f41a183c916d5) (w 0x49c1a14bb18cde 0x105a093c66f12fa 0x196a5d9c48302ce 0x1374569843303b2))))))) (q (q (q (q (q (q (w 0x26542fe80770792 0x2ede0388488976b 0x2ee639089630eb5 0x287a21ac47f0869) (w 0x2eee36b86ab097e 0x2ef638d869f0e15 0x77421b4bbf88ca 0x26d42664bc18862)) (q (w 0x1c125e2c2dd1787 0x22643924bc78492 0x25943854bc98e52 0x1c1c1248a0a9797) (w 0x2f2c3834a0b8e2e 0x239c3f082c89797 0x23bc37247e1856a 0xf1c3114bcd8e6a))) (q (q (w 0x1c4a5e7c3870716 0x26bc50f4a399472 0xb8455f4bd19626 0x2b061708ac0957f) (w 0x134a5cec9631739 0x28643984bbf977e 0x2d6e5ad87589433 0x2d8a5e9c24d0e35)) (q (w 0x27743914b639432 0x2f562ce85fe93bb 0x28e63918a390eb5 0x26ae4d588e10e39) (w 0x20e25ebca390eb1 0x1cea5ecc46f0faa 0x238a5edc74d12ca 0x11944b148e382ba)))) (q (q (q (w 0xe2c51e80e697bb 0x1c543f0871697bf 0x92438547e18e36 0x1c0c474871c97c3) (w 0x23a638d87170dba 0xa9c02882f917bd 0x276437d4be394b2 0x2daa4ecc70d0e92)) (q (w 0x2eb44be862300e6 0x152e2a587308c47 0x1b4037806b1775 0x2f965d683429777) (w 0x12221e9c07507a5 0x1c3a5f3c4311782 0x25e43834be984a6 0x25e639a86f50e6e))) (q (q (w 0x2f620b8c1710d75 0x1cec3a9849b07d6 0x1aee3ab875b0e9a 0x1b4037806b1709) (w 0x2f6c42684e0970b 0x1d540b8875a909b 0x1fec40d811882e3 0x134c31a8633013a)) (q (w 0x4663b581711742 0x1cdc5d089231071 0x2c520b8c7490eaa 0x1c345d084911272) (w 0x2f040044bd98eaa 0x1d7a560ca3d1582 0x29cc351475f8422 0x2ecc2104a738ea2))))) (q (q (q (q (w 0x1d4421e8a7297b7 0x7640ee841694e7 0xf9422f8afa83bb 0x24725f6c43d17d7) (w 0x20743fd84bb0d46 0x2f5c539849b0c22 0xe8c539ca7516ee 0x2f8c1458ac10522)) (q (w 0x5ec0be81fc94eb 0x13cc292841a82f7 0x28f453a83c70012 0x5f65f1828b003a) (w 0x29d61c58a3d1711 0x5f65f1828b02fa 0xe125c4c3e50ea5 0x5f65f1828b02fa))) (q (q (w 0xfe2503c051140d 0x18d404e8b770ed6 0x190c5b9829114ee 0x223a5b9c2890522) (w 0x2fac3974bef8832 0x2fbc3474beb8ea6 0x2b642a884ad009e 0x28f45d681271266)) (q (w 0x121a093c2910716 0xa2c09345518622 0xf041e28008824f 0x8ac2f687ae97df) (w 0x1f840b889470c66 0x1dac5d08a770232 0x2fbc5b98419171a 0xe8c1488551024e)))) (q (q (q (w 0x8ae0388b7e8233 0x8aa4a3cb7717d5 0x2b040be8119024e 0x213208ccbe30516) (w 0x129c29281278f16 0xf0c14882ab1762 0x245e7893300a2 0x7408c83c70792)) (q (w 0x2f8c1458ac102fa 0x5f61b58af48233 0xe12115c6430839 0x2f8c1458a750232) (w 0x1d2c53c87388233 0x1e2e35387e70c6a 0x1d643918b351001 0x1f9c3ad478b8f16))) (q (q (w 0x244c35347e78eae 0xe8c1c88bd7109b 0x2f0455f80090792 0x29d65f181190706) (w 0x18d428c881115e5 0xf241d18b6309a6 0x116c5f7800914ea 0xa443b28abf1782)) (q (w 0x29d65f181190706 0xe8c5398bb31105 0xa441c8841b0842 0x29d45f182890232) (w 0x220e08c82f90556 0x1a5c41e876517c5 0x2e7234bc3a30522 0x5e4376483d9226)))))) (q (q (q (q (q (w 0x33c41ec83d0e02 0x116c1eb812b0242 0xce41d18765157e 0x1a5c20c8037067e) (w 0x48608c8be31106 0x1a5c09085510c85 0x46417c8a411106 0x46417c82ab07a6)) (q (w 0xf4e1c882aa8243 0x48608c82f90242 0x2f8c0048435024d 0xf241e383830522) (w 0x49e09081191666 0x1baa2a8c9e90bb9 0x21234bc6ff02f2 0x18b437d871d09ea))) (q (q (w 0x15445d186a31372 0x2a9c34980cf0d2e 0x10645da803716ee 0xce41c9833f024e) (w 0x220c08c83a30522 0x4841e38b79003a 0x49e08c82f90556 0x15460f589690b99)) (q (w 0x48409384ed000d 0x89405d40079106 0x29041b084ef0966 0x1c1e283c305f2) (w 0x4641c883391106 0xe243ce88e2800f 0x1c043aa87130e46 0x2e5408c41218e9e)))) (q (q (q (w 0x10da003c007024f 0x1e2c3f343c58362 0x1e2e11e87228d27 0x2ee45ce879d897a) (w 0x184430787fb0fae 0x8843498b5b16ea 0x6c40d781fd0416 0x1a4e3b2878708b6)) (q (w 0x126c30887fb1745 0x1a4c06c86bb0bb6 0xcfc1488be3083e 0x107e08c83911666) (w 0xbe420f8a4106b9 0x107e08c8339000e 0x1c822edc3910ff1 0x176c20f46939756))) (q (q (w 0x107e08c8007003a 0x15dc5ce82330e45 0x8ce25e86210fae 0x223a2edcb9d0f15) (w 0xe34073807317ce 0xe4c1488be30516 0xbe45208a8f0722 0x1aee20f80070232)) (q (w 0x1e1c0d881af03f9 0x39c0398071090a 0x12a45f1828b071a 0x107c35d84e909d6) (w 0x741c9833f1666 0x1c1220fc0070232 0x2d9a35dc6f302ba 0x1cd439b870702ba))))) (q (q (q (q (w 0x9344ee478b8dea 0x49e20f81268fcf 0x1d4a20fc09d0b95 0x12545cc825b1142) (w 0xf62441c29116d2 0x20442b5849b16b6 0x2f5c5ce86350c72 0x1fb4441876508b6)) (q (w 0xe3407e8af701ce 0xbe45208be30516 0x2e52441c0070232 0x1fe408c88830722) (w 0xbe41e9801d000e 0xf945cf43d38232 0x1064243822a8ff3 0x8cc49a85da8457))) (q (q (w 0x116c0c6883d16c2 0xe4411587650f0e 0x1cc06b8a41151e 0x39c08d80cf00e2) (w 0x2bdc19f8339054e 0xe4c52c8007071a 0xdc08c82f90556 0x33e09383d30832)) (q (w 0x6fc11b83e51379 0x15dc4dc84010296 0x295c3138621013a 0x1fe20c6cb771746) (w 0x6343a986ff03d6 0x2f54504418d96ee 0x116c0f8818c8457 0x33c4ca84eb0336)))) (q (q (q (w 0xe3406b80e700e2 0x106452c801d0522 0xaac1c88b330726 0xbe409383d3000e) (w 0x14c47540078232 0xd045818346803b 0x244138048819f 0x46614383628093)) (q (w 0xd1a0c6c2ad1251 0x21a426a41f19666 0xf4e15a873a8467 0x31a200cbe90eb1) (w 0x7c2089c1170226 0x145c51b4117814a 0x1e1e1f684068bb7 0x18da3fcc23d1311))) (q (q (w 0x258c38a48278bde 0x173e40885ce907b 0x49e148891b024d 0x204601280230815) (w 0x9e2434c07d07c1 0x1c6a441c07d00fe 0xcc167488f9002 0x1f4e0a587d291d7)) (q (w 0x8bc28e80ef1449 0x262c2688473046a 0xc745508145028e 0xf6e52a83da9237) (w 0x1ec35e82b50599 0xff448d832e926b 0x27428c89070af2 0xf8c26a86350c66)))))))))) (q (q (q (q (w 0x25a65e284309237 0x20ca4c4c3951369 0x280430149b9855a 0x280625f873a93d3) (w 0x2cca512cbdd0db9 0x2c245754a379462 0x1e0e0a987829483 0x2c9421b830b0911)) (q (w 0x74622881d103da 0x7b64b188730e05 0x5aa244c2e300d9 0x2eb41a3487383b2) (w 0x11a4528876c94ab 0x1cec400871694a3 0x29ce1e184e494af 0x2b0208bc04f022d))) (q (q (w 0x2dac1a34a7585c6 0x2a9e09e80c294f3 0x4a409281190719 0x2444041198786) (w 0x2584392488181ce 0x19bc0674abf8e52 0x24d649a86c48cdf 0x19ac117843b1469)) (q (w 0x28d611e87fb0af2 0x2daa53cca79070d 0x2b061c38347024a 0x17b425d89771239) (w 0x6c41224af38ff6 0xfac4bb41b18c0a 0x18161878b20848b 0x25de03980710909)))) (q (q (q (w 0xc3c185828f00dd 0x276648e89d8861f 0x1c5438b83e311a9 0xb7421848d58e36) (w 0x70c08685669607 0x152086c27304ea 0x39c1c640fb81f6 0x2b0a0e1c07305be)) (q (w 0x261426642df80e6 0x1c5c55386dc8acf 0x117439a4aa78e06 0x2c26108870c9587) (w 0x1c5a590c39114f1 0x2cd638d871d108e 0xb9a5b1c13d0dcd 0x11a449b4b678616))) (q (w 0x9242be493783ce 0x8c22bec23d0cd6 0x17ac2fa457b8af6 0x2da6586806a8bd7) (w 0x2c761c28b1d0719 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,129758010237125),(4,113262785314974),(5,963883581633183830),(6,25300918354),(11,102770500975310554949681181),(12,1441185969377509405),(13,210015244214303),(14,138553297895597),(19,1589385),(20,1589399),(21,1589415),(22,1630402),(25,145138219417609),(26,1245321),(27,1376393),(32,14610163604140780027908),(33,130306960498860),(34,8389320789),(35,8121057321),(36,8486502191234995830942),(37,66524614721561),(38,6789090951241090211863),(42,13691617436),(49,14942214005766452543494),(50,68726725337173),(51,1616823056242884630),(52,127558851878951),(53,1589407),(54,1589423),(55,1695938),(59,1153061708111863998),(60,572017632728244265),(64,1715904447336865833),(65,563009331009085481),(66,1441220604195168297),(67,1712332),(70,75263565199712663867916424),(77,1243008891927830546),(78,3449189),(83,116558702772373),(90,1582161660512826952449269436645382),(91,10256777031044749778962),(93,10604445847),(94,14362542231),(95,23623360603),(97,84628017358724685541613588),(101,1148556460089524446),(103,1117013668229980356),(104,7969957311328122208392),(105,7969822194543677874326),(108,1144052859521712196),(109,65798368007487139863547262943834980356),(121,12617996332616565317663),(123,55616417571542299204288648),(125,112162871017627),(129,140754468692181),(134,3568263526443546791099684667418792828747341842),(137,10330604554030355259400),(138,1270064574820999191),(139,120410819035293),(140,9408875425917119750303),(143,193520355188785),(144,1144042963648970878),(147,13135131245652913725538),(155,10330559518033947336712),(156,210015244632151),(159,9408807860376494784662),(160,10805821592),(161,10805805208),(168,1315075283132653602),(170,11544101029),(178,10847144907794660253730),(180,11678318759),(181,15436464295),(184,9371999958215456276578),(185,23623360599),(188,6308569113),(189,1049442078613102740),(190,136903963353241),(193,8560118009301034106919),(198,196825936912487),(204,129758144315564),(216,1135037963753201820),(217,130857655943341),(218,8560118008201522495624),(219,12685025454),(225,999919527692624028),(226,1396146674501820463),(227,14499438098204019703812),(230,1396176911138742319),(232,628950013186069444820230021276),(238,127006881996971),(246,25636626542),(247,562984042241654809),(248,986405429537243284),(249,7969822187946138304648),(253,11437553315291949621286),(266,544992183921860649),(267,2883807),(270,10201538617),(271,24696946729),(277,202864459063321),(281,572025879535648830),(290,1630362445917511754),(300,118477608298068373619736582),(301,7181320260),(303,210015244214319),(304,12175256455500821782597),(306,14094708658021329199135),(308,1153061707239121071),(309,1121514519010992287),(310,8670969635271498817727),(322,229253677883459),(323,15436701895),(330,180325745975304),(331,3791242392715865111832347824879312316426928132),(335,195720318304333),(339,13691822274),(340,131404995747998),(341,14228750533),(343,188022797295683),(349,23623360543),(350,9408807858725817925782),(352,117661570228418),(353,126457663250626),(354,126458200121538),(355,126458200178887),(361,145655974592827369775372087065332959723524),(363,544983389372465174),(367,1695935),(370,119860459299015),(376,1891571222291497028),(377,16980287682),(384,1540278906820091926),(385,792357792044535532703652962345),(391,16040714436),(393,9408897943914786971846),(394,126457663250629),(404,123313754401981196552126482),(406,1603328202158407701),(422,113262516822174),(423,8389304402),(426,21542830128),(429,1004422027741290690),(438,193528476516502),(452,1612347497383387177),(476,1540300898462031959),(482,1062978718233239725),(487,9372022477863465468120),(489,1135024762163880007),(493,1720568580225613855),(503,229255355785283),(505,229255489953874),(512,139654620708927),(527,2924897),(531,90069069184355891866329122),(538,9408902456310104449197),(545,210015244607575),(549,202318529019949),(550,195721459155021),(553,16913375466),(554,193132550251319538200571092998),(568,572013784102322255),(570,2555858464789129534723152861593606),(580,129207314768047),(587,22884925522),(592,544982289659396116),(593,25233924151),(607,8523849831),(620,139104127639708),(624,13209003792540433563772),(634,3547457),(635,229255422844996),(636,93699942342885263374999590),(637,23891632196),(638,14647012050793696116740),(639,127558852591727),(640,14794586003383372529668),(641,14942159955973048942596),(642,14794631044877875544068),(643,195720317820963),(644,25569378412),(645,1612358492768493638),(646,3022942),(647,23690313776),(648,66527030845476),(649,22012403782),(650,210015244476471),(651,3252489),(652,3449173),(653,14499483139698522718212),(654,14794640053176776130566),(655,28454961234),(656,188180185631299740482142339076),(657,14351918195407746891782),(658,1153061707843092655),(659,14610172612439680614406),(660,28253634642),(661,3514711),(662,96716131852230959848226839),(663,4685968424769855873062),(666,3252503),(667,25569280082),(668,2547993),(670,56630687998034),(672,544989437089210424),(673,3547417),(674,3186971),(675,3219739),(677,76775423657701024931496030),(679,3252517),(680,23690330153),(681,202317522370601),(683,11806479191216354689049),(685,2548009),(686,3449129),(687,3481897),(689,3547433),(690,3219755),(691,1139539363350675613),(693,3514721),(695,3449143),(698,3547447),(699,3383611),(700,3416379),(701,1891545932383084570),(702,563009331009085466),(703,14631321690),(709,11806488197316097802265),(710,3416411),(711,14315164335341316472836),(712,1396185707231764518),(713,12064467880474358890500),(716,69825901289557),(717,28521963590),(718,3514697),(720,3187019),(721,3219787),(723,27985199186),(724,1589306),(726,24698003497),(727,3014701),(729,24697086000),(731,463922444504809497),(733,22013337685),(735,13020495912),(737,15436628070),(738,927837191354384408),(743,28253823017),(744,15705063530),(747,24697086062),(748,1148557009912447198),(749,1788109376670990360),(751,24092983404),(753,210015244501023),(754,3449161),(757,3023211),(758,3416427),(759,3481963),(760,17047240830),(761,121510263193749),(765,3023201),(766,1062978720179642575),(769,27716763730),(770,9408915959963302158543),(771,16913023100),(772,1589302),(773,14228668500),(774,59379936526368),(777,3088478),(778,3800299527601094262825),(782,3121521),(783,1058466322244468931),(785,1053963273782206613),(786,1441184870067265577),(791,3023169),(792,572015983461122130),(798,11437553313642614874137),(799,8781708647608557986005),(800,572016533485109289),(801,9187550533527279288494),(802,13020160111),(804,1121523315305283753),(805,626468390267088644109179199685),(807,1139531116543770772),(809,22971214066318568870453252),(811,14094708658021329199151),(813,1071983718733037726),(815,1135037963753324746),(816,569483248557709473859642834972),(817,15973802178),(819,1153058408301404313),(821,208915598770235),(823,9150584980638191501525),(825,13578199813512101290031),(826,25636626463),(827,59380205314133),(829,9298230999067840258243),(831,118761551593629),(833,9298140916629932441796),(835,981868287690989591),(837,11275534393),(839,846777896559509652),(841,16912449599),(843,1134999475275661406),(845,13209012797536503578694),(847,1720444882952609847),(849,195720318378052),(851,25636626526),(853,1035941175671111782),(855,11544125607),(857,199018987479114),(859,2089303612203088261587729672962052),(861,954855486892179495),(863,113261375971486),(865,981897980142665818),(867,131405465313438),(869,1148538315932745751),(871,195724143730791),(873,70124745022643199228035208),(875,1135020367473262716),(942,1153060608599883932),(943,11275280441),(944,118761551593625),(945,9482765994898857951380),(946,1071986469458452675),(947,23623090207),(948,210015244476475),(949,15705358435),(950,14462598659850004201478),(951,1582191371073917402547305542893572),(952,2089281327771555914135819929124868),(953,1720444884026351671),(954,1117021355012210744),(955,1148547112361484495),(956,139103053766828),(957,495455339551670359),(958,3137657),(959,3383607),(960,1396148323836420118),(961,64080005244104511585484952),(962,1724210337328127398455371941068804),(963,1612349146650951747),(964,14351864145614343290884),(965,108207494967681380520935510),(966,139103053717676),(967,14497276098),(968,56631157776469),(969,11437445230550160171049),(970,11437373172956122243097),(971,3481957),(972,999917328065355935),(973,3481959),(974,208924255961213),(975,2089303614319446410256819423412228),(976,66527030706212),(977,1076488969238724799),(978,195726290993188),(979,140754468577483),(980,954832945628569659),(981,3121515),(982,1630371791967707210),(983,199018987479082),(984,1148549312122773662),(985,1121518367436087446),(986,1769969080590188548),(987,1121517267924459668),(988,9298217480572712231082),(989,195720318345252),(990,195719647109156),(991,193141617527008043445176549380),(992,3383655),(993,186923084324869),(994,1153061708111732943),(995,3137879),(996,4685968447312394436646),(997,3088713),(998,23891599365),(999,1612349146651181135),(1000,1148538315932745878),(1001,103366441345045),(1002,3088743),(1003,3383679),(1004,3137913),(1005,8121049124),(1006,136904768684201),(1007,3416405),(1008,1035945576267022394),(1009,59380205264978),(1010,3984938119419493122068),(1011,17046167611),(1012,66526158405688),(1013,1135029166586626245),(1014,986406529182982294),(1015,125736255201705019729969207),(1016,210015244476478),(1017,210021687222334),(1018,1153058408234655928),(1019,1121523864994226360),(1020,563010433809080361),(1021,3416445),(1022,990910679573176515),(1023,1058466323385409690),(1024,25502392379),(1025,186922815889413),(1026,991257),(1027,227057674731599),(1028,195721459195940),(1029,13208332681418425950249),(1030,153941828894725),(1031,210015244378174),(1032,196819494387719),(1033,2629943),(1034,195720318345284),(1035,572017633063821367),(1036,3514649),(1037,25502392380),(1038,3416421),(1039,196267389296665),(1040,2686981),(1041,8120942648),(1042,46733807845396),(1043,3137899),(1044,3137889),(1045,1153061707843354831),(1046,1153061707843297487),(1047,210015244443710),(1048,196821105041446),(1049,196819494158374),(1050,196819964190790),(1051,196821105041478),(1052,1612349146651181143),(1053,140754602934383),(1054,1720491614411800660),(1055,1720503714878316650),(1056,1261038683667202056),(1057,3113085),(1058,3440765),(1059,196819762864215),(1060,2892105),(1061,2892117),(1062,1040478),(1063,8523395679381676605592),(1064,1117005968963780728),(1065,162730472669209),(1066,193519885541399),(1067,66526561099832),(1068,2793566),(1069,3383639),(1070,3449175),(1071,22817759317),(1072,8389410901),(1073,210015244443703),(1074,1121523864993988761),(1075,572025879535648827),(1076,2883601),(1077,3449113),(1078,140754200363161),(1079,140754200232089),(1080,130857454854183),(1081,15436439719),(1082,66526158405700),(1083,1720444882482847799),(1084,945879890288338208386951086135),(1085,3481929),(1086,3448953),(1087,69827109306430),(1088,579423041849148338541872529564),(1089,175926021652497),(1090,25569050632),(1091,9372067505057135509588),(1092,9298212981914779746415),(1093,1720444884026638395),(1094,1153058408234295449),(1095,208922645340262),(1096,1441220604195168281),(1097,207263646760980),(1098,25502392427),(1099,27985420395),(1100,1540287703718486098),(1101,66527702040644),(1102,66527702040661),(1103,195720318304341),(1104,1024121),(1105,421970241644703555866608625087991760601092),(1106,14315015698961427202052),(1107,186923084324932),(1108,117571246064808974679588868),(1109,11437373171306854801433),(1110,3121495),(1111,23623090201),(1112,22817710100),(1113,195720251088973),(1114,163421384845592134983488684036),(1115,1612349146650828835),(1116,1441182670775517215),(1117,2883609),(1118,25300942956),(1119,8121073772),(1120,27985420396),(1121,1441185969377484837),(1122,8120918101),(1123,1396148323836420134),(1124,3088409),(1125,1589840494832894011),(1126,2883613),(1127,544994935116857380),(1128,1751954682080706564),(1129,65289927187889774153334920),(1130,8486466160783004221496),(1131,66527702040612),(1132,227057674674231),(1133,140754200363177),(1134,140754602025055),(1135,1139532766214004938),(1136,210015244607582),(1137,1396172513293557801),(1138,23623065687),(1139,186922815889476),(1140,8634112172068310859834),(1141,1477325817876119576),(1142,24093106283),(1143,12617996332616565317657),(1144,25300918357),(1145,66527634825272),(1146,122060489179294),(1147,2629657),(1148,59380540809298),(1149,27649622048),(1150,23019110432),(1151,423386199232012313),(1152,2810167),(1153,1333096278779019272),(1154,210562181644356),(1155,3449191),(1156,1616862092395864126),(1157,3137847),(1158,13208364209366475661353),(1159,8120631321),(1160,3375198),(1161,3137630),(1162,8523669598),(1163,2891897),(1164,991326),(1165,6378209738273277663058231157120769656682034388552838419628036),(1166,128651249926205),(1167,12819218583),(1168,230905965559902),(1169,197370860855383),(1170,69827109437531),(1171,140754200223897),(1172,196819762864198),(1173,3121511),(1174,3416189),(1175,3121505),(1176,1144052860529082552),(1177,14966554779),(1178,180335343747089),(1179,68726389440559),(1180,3137905),(1181,25703596140),(1182,8389599288),(1183,2892119),(1184,24698019948),(1185,3407966),(1186,3121246),(1187,1135035763185934460),(1188,27918188652),(1189,8389509228),(1190,195721459195989),(1191,68726725296210),(1192,3514400),(1193,1053963822665654466),(1194,3440734),(1195,25703464992),(1196,990910129816936596),(1197,33249260510085932840009798),(1198,4058747620860099223634),(1199,2695489),(1200,196819964190807),(1201,210015244632123),(1202,180326819881028),(1203,3481969),(1204,9335124487766491758811),(1205,3022873),(1206,8670956120623453659335),(1207,202318528995431),(1208,572013783833690174),(1209,28522168428),(1210,1153061708111864030),(1211,131407344877727),(1212,8634112172069384872022),(1213,572025879401316411),(1214,1053963273782206618),(1215,1153060607727730907),(1216,7248527445),(1217,24696963149),(1218,15906717853),(1219,11585127268431583174682),(1220,139103053766845),(1221,196819964190758),(1222,981901272838471763),(1223,6789163017631221293095),(1224,1148548761561784510),(1225,118761685827679),(1226,1148547113099706558),(1227,14130629346660748550169),(1228,127558851878983),(1229,128657088421972),(1230,24763940896),(1231,8389304388),(1232,1540282755714834502),(1233,4686036004053235204121),(1234,1024085),(1235,140754602672223),(1236,11437553315291882373142),(1237,210022425419870),(1238,1144042956669296749),(1239,210015244501051),(1240,1657417032050507800),(1241,13577857607017073451032),(1242,16980213949),(1243,130857655943342),(1244,196825936879654),(1245,12617996332615760011289),(1246,11585609178880546365466),(1247,1148540514955976878),(1248,139652608213087),(1249,119861129764959),(1250,1540282755714834454),(1251,981902380738797652),(1252,126458199302230),(1253,126458065084500),(1254,186922681647181),(1255,25703497810),(1256,4685914399168258334775),(1257,3456766605433942619774236396733917710283571206),(1258,1148549311249539162),(1259,1148549310846885972),(1260,8634112146777731579963),(1261,23623090193),(1262,17046683711),(1263,11437553315291949621270),(1264,1396149973036638246),(1265,3137857),(1266,2809950),(1267,995415378645057725),(1268,124835942883499303327809540),(1269,50033618231378),(1270,24696963113),(1271,15121652085187000624538223610226065412),(1272,1441218405373280297),(1273,229254751805507),(1274,207264519217237),(1275,1153058409375523029),(1276,99143944944950097180172313),(1277,54500416845910385767292343503034646534),(1278,14647124667723489001476),(1279,1121514519010205719),(1280,1135024762365206614),(1281,28253528146),(1282,1720444883825025079),(1283,1004423677881196746),(1284,180324470693913),(1285,11438017271273236381752),(1286,23623090205),(1287,4612172441276031369264),(1288,128657222557782),(1289,195720318197796),(1290,136355146301539),(1291,1333096278779002897),(1292,1144031967324389459),(1293,1540300897388240918),(1294,180325611782152),(1295,1144027566728003710),(1296,23623360591),(1297,1540292101295194191),(1298,1720458629062909976),(1299,1121515618521759768),(1300,28790472736),(1301,1153058408100200601),(1302,1035944471051493460),(1303,27985420347),(1304,130304477339796),(1305,6369374852115496924540640952549399),(1306,15385656543386085605435),(1307,8744752106866795282580),(1308,139654889193593),(1309,2686983),(1310,120960977551519),(1311,12765570287405265018909),(1312,140754468823259),(1313,24696963117),(1314,1747420847360221218),(1315,1540282755446382662),(1316,2809863),(1317,423386198426435591),(1318,391858252256149526),(1319,202317522116677),(1320,118487717330017739367120902),(1321,2892097),(1322,990912328840593604),(1323,208924122464342),(1324,1663173),(1325,1441185969377509401),(1326,1441185968840581145),(1327,127558852591784),(1328,1148547112294277310),(1329,8389492830),(1330,15237506057474258165830),(1331,13209409048328652177495),(1332,210015244607550),(1333,188022327492615),(1334,23891632213),(1335,24696963089),(1336,3023205),(1337,1153061708313092311),(1338,1062978719441445059),(1339,1720503715952058462),(1340,8191345281055881461918),(1341,1441185969646010415),(1342,24697085969),(1343,1342130966160039973),(1344,1558297154224300058),(1345,22012264465),(1346,8486506695384983183510),(1347,66527634686008),(1348,1396146674501804054),(1349,10403119255),(1350,1148544913002586302),(1351,1121518367436087494),(1352,563006582230016041),(1353,20871659602),(1354,1716000116324532292),(1355,23891640325),(1356,10773362440047520178213),(1357,24092655624),(1358,1544791303614152742),(1359,31133455808773400576704534),(1360,210474893512765293103008497668),(1361,25636626519),(1362,21103725753187211077675701471484624900),(1363,10331140535164382674964),(1364,67405510478727227789967496),(1365,1589804757349236768),(1366,25636626511),(1367,3514393),(1368,12819218587),(1369,1058472919918264494),(1370,136903627808962),(1371,120960977215644),(1372,3121177),(1373,8389492761),(1374,1024025),(1375,13208904702352306323540),(1376,8191345281055881461951),(1377,1035945569489346646),(1378,188022595969046),(1379,1720444883825385534),(1380,207266465407038),(1381,66526561083460),(1382,188023401308247),(1383,986407080079646870),(1384,188022595969094),(1385,1148547113099509926),(1386,8120975442),(1387,120960574849213),(1388,12684869787),(1389,8121049170),(1390,1720444884026613847),(1391,8121049156),(1392,15906414786),(1393,1396254431271911462),(1394,113261375897654),(1395,1071984270166581417),(1396,202317388144743),(1397,140754468823260),(1398,14130777950603501297690),(1399,1121517267924459716),(1400,136904701575337),(1401,126039150334060921495502922),(1402,120960776315033),(1403,10470252695),(1404,136904835907769),(1405,60480388087893),(1406,25703464985),(1407,1148544913472209071),(1408,8389410884),(1409,1071986469458632909),(1410,1121527164602491046),(1411,193520354975769),(1412,128650981490745),(1413,1117023564975358137),(1414,1058467972988494019),(1415,421970241644703555866608611577192878489604),(1416,69824827285529),(1417,113261375897658),(1418,1720444884026638391),(1419,572013783833624614),(1420,210563859537958),(1421,25234964534),(1422,122060489179287),(1423,9408839397120100876486),(1424,9335052420825128403102),(1425,927837192025522216),(1426,1139541563380416668),(1427,138553297707180),(1428,32342566019256577125965846),(1429,130306423758996),(1430,9408956492909703970936),(1431,972894628306198681),(1432,118211795779737),(1433,121510733455532),(1434,1612417324895879226),(1435,2089298664070889265111775794298884),(1436,1396185707164540963),(1437,175926021529625),(1438,68726724976688),(1439,140754468831445),(1440,572008835561537568),(1441,1062978719374139564),(1442,1076489519061254295),(1443,1071983719337189542),(1444,15503909063),(1445,12819169447),(1446,846777896626626708),(1447,9335020892327255548057),(1448,120960709206169),(1449,1531343734435389508),(1450,2974055),(1451,1657453321168855094),(1452,1603410124566347844),(1453,1144050659156230239),(1454,9372081025208846827644),(1455,1035945570563047519),(1456,1144052858179518559),(1457,128653061865505),(1458,117661971931194),(1459,1076488967493869762),(1460,1058467972988493983),(1461,10604470421),(1462,238048428498969),(1463,129758144225455),(1464,1720501515855061054),(1466,25234178169),(1467,16913350765),(1468,117661570228421),(1469,76170960747893706317594718),(1470,16913113277),(1472,233104854581307),(1473,196271215050811),(1474,139653682094274),(1475,1603421121025130564),(1476,138554169589859),(1477,8389484629),(1478,1144052859522416766),(1479,1121518367435964571),(1480,963853887033761815),(1481,1144052860462088312),(1482,14832795845),(1483,1135024768069632083),(1485,13020684462),(1488,128658296529007),(1489,25503285373),(1490,128651384143935),(1491,138546988941375),(1492,122060489138370),(1494,120960977551509),(1495,8523341882),(1497,1148544911861473449),(1499,1144045712428351647),(1501,139654890045634),(1502,1720501510016385118),(1503,210022156984414),(1504,129758144315567),(1505,139104060408012),(1507,116553870204987),(1508,103371644043211575629873234),(1509,1477307135976570934),(1510,846820508001719015980996902967),(1512,14094456499880825438302),(1513,126452360855615),(1516,9371999958208208420912),(1517,9408956498408067612847),(1519,120960977551516),(1520,126450682814523),(1522,990912329042010314),(1526,8523702357)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474937,get4 s2474937 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474937 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139427486050f45 0x2dfe483883896e7 0x11be395846f0e61 0xd745ccc2871639) (w 0x1ea63d48714973b 0x2e663d98b99151d 0xd7a41cc8ed1071 0x1f4c19948ed973a)) (q (w 0x180c2ea85ab0f7a 0xdac06847d38542 0x238a068c0a3044a 0x2a443824b9d9026) (w 0xbc4c74b9f8de6 0xb3441984930296 0x179448389671012 0x19ac3138629013a))) (q (q (w 0x25324c7c445056a 0x1114032494d9706 0x263c5c1c72500cb 0xa843f04bab8446) (w 0x106c20e8bab0e2a 0x2eae18b853c8fc3 0x1f843978bb18e76 0x2ed625f87228fc3)) (q (w 0x111425f894d0e61 0x2ee61508730929b 0x1224a6c94d1769 0x139408c87c503c6) (w 0x23b425384e916e6 0x1f844a681198836 0x1c845528710929b 0x1d6c23286a10cda)))) (q (q (q (w 0x10740b683e30232 0x1f863f0894d0e5e 0x217439283af14cd 0x2a6c203494d920e) (w 0x2a6e40b870494cf 0x1d52552cb9f0e29 0x1e8a5e2cba108ba 0x13a42728bcf85be)) (q (w 0x187c0e182c697ab 0x2e6408b8bbb17af 0xcfc5184bbb8836 0x1c1c282a508b2) (w 0x2eec5eeca591752 0x20e25ddc41b0446 0x28025f1c73d178a 0x2d745f18ba11072))) (q (q (w 0x2eec5cc876b02e2 0x20e620d841d0fc2 0x252c22d8b9b09d5 0x2f5c303806d088a) (w 0x2202303c119022e 0x2806035806f00da 0x8bc04981471169 0x1eec11e82490afa)) (q (w 0x5459a881116ae 0x17842fb809d0aee 0x2bcc3138621152a 0x24e3b584b9129e) (w 0x9122f0c20f1651 0x24c3a984e116aa 0x70c163828f05a2 0x2ccc0ce8a0104fa))))) (q (q (q (q (w 0x45c08c816d071e 0x88c5ee860716ee 0x1f8420e88390836 0x2b0425384e88127) (w 0x20e45ee80930682 0x1f8420d841d0446 0x241c5bf878a8127 0x91617e8458822f)) (q (w 0x6cc0738073176d 0xa1c5c740e7871a 0x1c5222cc387070a 0x248c41b478b931e) (w 0x269439447e1856a 0x1be241cc0930e9a 0x225c4a447f98ff2 0x10745dd87491742))) (q (q (w 0x1d34222874f1072 0x2f7430348b58126 0x22d420d841d0446 0x83c3ca46079072) (w 0x189c3b0856f0dca 0x2f543358249094e 0x88c5ee86070e16 0x1c6c08c8735083a)) (q (w 0x106c41c8445116a 0x1902049c0930e9a 0x10f42a94119887a 0x29e0538a308c0f) (w 0x1c52320c92312c1 0x1cc22ccc7170b32 0x29b455f479595f6 0x258c31a809d120e)))) (q (q (q (w 0x5c421e87950b32 0x1e0a0b8cbc50ed6 0xe5c3bc8369136a 0x24c22c88ed072a) (w 0x14a23c1c41b0446 0xfe40d481451542 0x1f3404e82a10f7a 0x241c4088abf0812)) (q (w 0xf8c4b18635013a 0x190438b483988ca 0x1cc241cc4651072 0x20e439e8a190a7a) (w 0x13245ac16d1073 0x286c1ef8095005e 0xccc1678bcd009b 0x14642f2885d0ad6))) (q (q (w 0xc5c41786350c72 0x1cd45af825d0542 0x1c6c394874f0e16 0x10741118783116a) (w 0x125c19747838836 0x1c944918abe892f 0xccc02682ce9247 0x14642f2885d0ad6)) (q (w 0x26d40dd84c8809b 0x2f524a4c3950ef2 0x1e0c4a7c4ed1482 0x125a3c1c0930836) (w 0x136431144978542 0xe1c1a080f9000e 0x40c1c884a70686 0x24e20d80930f06)))))) (q (q (q (q (q (w 0x155a07cc3e3092d 0x89c25a4623841e 0x64c550478386d2 0x2f1c3118704931f) (w 0x111425d862d09ea 0x1c54311c6df047a 0x1b92316c3e310c2 0x18b450dc8431572)) (q (w 0x1c943c58aa48c5b 0x24c25a83690e52 0x2ae60228b82952b 0x2a5455c80450e69) (w 0x24c25a862d06d2 0x19455287288c5b 0x89450d862d0446 0xda45d840658c5a))) (q (q (w 0x2ec43a6462d8e9a 0x7f40a587bc9437 0x20942e58095013a 0x741508b2707c2) (w 0x4f43a683e308b2 0x12d4397862d0dd6 0x1cbc50d80650126 0x2e7459d462d80ca)) (q (w 0x1bfc37582491437 0x18b411182250e22 0x19603287210e9a 0x12d2316c20f1155) (w 0x204c31648ab844a 0x1b7c2abc5571027 0x1b7c10787250e0a 0x1b6a54acbc70e0a)))) (q (q (q (w 0xb7c2754aa58492 0x2afe0a581fc9573 0x22a24a6c4651299 0x151407248a98646) (w 0x253e4a7806495e7 0x13da594c43d15f5 0x11bc4914b338542 0x14f2237c7290e62)) (q (w 0x1cc439e874f1432 0x18e42b581728a7b 0x1e5259ac9631247 0x1d3c3aa8bc5087a) (w 0x10f454d47958ed6 0x2d565d0872b1537 0x1ebc294898f07f5 0x19e43738079087a))) (q (q (w 0x22ec04e86db0c8e 0x17b431a876b033a 0x258c31c856b0c66 0xfec536874887f7) (w 0x258c31a809d16aa 0x1c721fdc7951742 0x2e841fd87151652 0x1de44a7876b0f2a)) (q (w 0xc5c29443fb80ca 0x11bc0b887350c8f 0x2e843b589630c6a 0xebc31841718a7a) (w 0x1c6c38b8b650e3a 0x219429e817182e2 0x253c04983fb044a 0x11be17b845687f7))))) (q (q (q (q (w 0x28643898a930c59 0x18c639e87230dda 0xfec266846f0709 0x18b4382446f80ca) (w 0x162a4c7c7250dbe 0x2a4e38386e1041e 0x11bc11b898f0c8e 0x18d431d856f09ea)) (q (w 0x1dac3188ba112c6 0x265c221446f929e 0x1b74381871d075e 0x60a221c71716ca) (w 0x1cd44bc88310446 0x258c31a89070c8e 0x2f0c4c781bb0372 0x11bc31a80530ade))) (q (q (w 0x18c45d0844312c6 0x253c3b583fb0126 0x60e1fd845900ca 0x11521fdc76b0b4d) (w 0x17e424881eb03ce 0x299c48383ad0762 0xfac15a88470a96 0x1a9436a875508ba)) (q (w 0x1d22221c73d0e9e 0x110a22ac7291652 0x60c060894f02e2 0x110e112886482e3) (w 0x5c6049818302e2 0x2cd20c1c94f0a79 0x1e14294446f88ca 0x260c1f182390476)))) (q (q (q (w 0x1a343838a93116e 0x263c23786590d7a 0x15bc483896709ea 0x258c31a86370c76) (w 0x21745e6446f88ca 0x2d7c3858635062e 0x11bc5b887290e6a 0x11be4a781830fce)) (q (w 0xf8c150890d1795 0x1794483894d1072 0x166423289630c6a 0x18e229ec94f0306) (w 0xa841128635009a 0x2d7c237831716e2 0x1c6c394873517a6 0x39a026c1830a7a))) (q (q (w 0x2c341718b43072e 0x290426085f101cf 0x60c58685f08307 0x60e0328171129e) (w 0x4f41f0882912c5 0x1ca436f846f88ca 0xed40ba891a8a7b 0xf6415982cf0922)) (q (w 0x204453782a10f7a 0xdd41f187cd106e 0x241c2f2809d033a 0x15ac31b89670c6a) (w 0x170c23289630c72 0x60c1b487e70a7a 0x11643bc84c101ce 0x5c40268a4111da))))))) (q (q (q (q (q (q (w 0x39c2d48065129e 0x13452084590982 0x136032894f02e2 0x9ea032c4670ed9) (w 0x124a073c07d00fe 0x10a0b8c1a50352 0xcfc2f94043837a 0x60e176826082eb)) (q (w 0xd02130c30d06b5 0x9b458642ed8722 0xcfe2018bc484db 0x194a1adc3c3163d) (w 0x192c176400f801e 0x4e0098aa088b3 0x27aa1dfc3bf100d 0x2dac07b453d862e))) (q (q (w 0x2dbc17b82e481ef 0x105c32d81db0872 0x20b427283cd069a 0x152e23b8a7300ee) (w 0x2d3a1c0c3190701 0x1f400745998442 0x11661c88458801f 0x147a181c20d0605)) (q (w 0x117439545c38bde 0x123453285f48c63 0x2ca2323c45d087a 0x24305464b88ba) (w 0x1e165da87208ca7 0x2a545cf82210f15 0xad4323478b8e4a 0x13b4520872b0e4a)))) (q (q (q (w 0x1341d1878b0e5e 0x26bc4a686348c8f 0x13432387310746 0x1e2e54886f48c8f) (w 0x1f363c8894514ad 0xc5c403c5371001 0x1341d187cc9053 0x23bc480862c8f9b)) (q (w 0x290432587369073 0xe8c3e684ed0f22 0xe8c3c847cd809a 0x246e02686471203) (w 0x15bc47188b50de9 0x1cf43838bbf0c6a 0x1f3402683a31236 0x240402646478c8e))) (q (q (w 0x191e32387170e2a 0x1d243e6c43d0fc5 0x20a43a684ed1482 0x1ca438d8735062e) (w 0x1d3c4e789ae9053 0x1cd438d83171052 0x1341d186470e52 0x13b4520876a8c8f)) (q (w 0x22d61f186469053 0x20a43a68945111d 0x248c4d748298746 0x1c6c414874f111f) (w 0xe8c32388b50e6a 0x2eac3964647809a 0x20a6323874b0e72 0xe0c3bc84c10869))))) (q (q (q (q (w 0x18b429c80c2916b 0x5aa061c13d041e 0x61e0c5818703a6 0x9120e9c4bf0e21) (w 0x79c24744bf803a 0x11742ef88468a73 0x246e15a85129203 0x1efa491c8cd0a35)) (q (w 0x24841da83b3119a 0x25362e585f90922 0x9ee247862f04f5 0x124215bc2b70f0d) (w 0x79c13c47878f7e 0x176c293494f849e 0x1e443a645db90f6 0x1cac08c86f292f3))) (q (q (w 0x83c05b498f8e62 0x27ae0eb8188932f 0x299e1ae82870709 0x1c32549c9670ae1) (w 0x192c3854a95887a 0x142a550c76b0e1a 0x5e437d450b9212 0x101c22a49098dce)) (q (w 0x2d8c1f04b1f8ed6 0x2a865508704966b 0x11525a1cb6307bd 0x8ac4f644558ed6) (w 0x8ae37386fb0542 0x254e1c68953070d 0x1bc25a7c6bf0369 0x3c1ef4b5593da)))) (q (q (q (w 0x111c224856b059e 0x248457d86390bca 0x1c0c15083e3162a 0x49c30f492188ca) (w 0x25c415683610052 0x93431a809d07c6 0x182a5abc921135e 0x25c400382ad0c3e)) (q (w 0x1c5423288170876 0x2d5e5ab87a90e0a 0x2d5e5ab89131779 0x274404e801307f9) (w 0xf8c31a81610892 0x1f2615087c9102e 0x144c156861f0be1 0x172c04e85e5024e))) (q (q (w 0x1d3c39883e307b2 0x2f62093c16d16ae 0x4c2d3411f823e 0x10f43d787bb031e) (w 0x277c08f80138bda 0x15bc04e86331242 0x1dac40886390ad6 0x29dc31a8907116e)) (q (w 0x2a6c38a411f9742 0xd84054811f0e56 0x11544838b1f055a 0x29dc5508ba10c6a) (w 0x89c43281270f2a 0x5b41d1864706d2 0x2a943e4411f809a 0x1b7451286790db6)))))) (q (q (q (q (q (w 0x255c4d7412788ca 0x49e093813d1242 0x1b9222acafd135d 0x49e0938bbd15fa) (w 0x1c5409e89570d3d 0x49e09386df0e0a 0x2b4159823b0f7d 0x144c13a8279088e)) (q (w 0x179427a83f9040a 0x172c2e9809d0ade 0x83c15083e307be 0x1b5438986ed027a) (w 0x1d3c39886710d4a 0xe8c093872313ba 0x47e08f804d02da 0x49e36f820f0e09))) (q (q (w 0x110a2f8c2530409 0x47c3238795883a 0x1bc403c87028f93 0x1ea435d8b1680f3) (w 0x1be459d86e48d77 0x5bc007486597a6 0x1ef452182cf07be 0x260c1f184910542)) (q (w 0x1aec03c824d162e 0x15ac27a886508ca 0x18ec04e85e512ce 0x2efc31a86370c72) (w 0x47c3e4804d0746 0x1c0450d86ec82df 0x1c8c4ee874f0e26 0x47e08f87c902de)))) (q (q (q (w 0x1c8437f88e30e21 0x5bc48586a682df 0xa41b146bb8eb6 0xf0c0264029805a) (w 0x1c2a026c647023e 0x12ba0e9c71303a6 0x1e1438d4647883a 0x6de0db818a8f0b)) (q (w 0x1f260ae84650a5d 0x2196160802b0829 0x242e18583070821 0x1042432c41910c9) (w 0x2bea490c4150d8e 0x2896382870d07ca 0x121a54dc45f0e55 0x78620a841103c2))) (q (q (w 0x1052550c0090051 0x105a015c02b005a 0x209c26a4b1783be 0x10f41f288278852) (w 0xaa42094b1f88be 0x209a154c921069a 0x197a413c3e508be 0xaaa32fc66305c6)) (q (w 0x144c39542ab85f6 0x2ca61f28b2896af 0x29c410f4b5d8ba2 0x1b7a538c43d14da) (w 0x70a5afc6f302f2 0x2dae1c6838501fa 0x1a5bfc2e311e9 0xa3449042ab8556))))) (q (q (q (q (w 0xb044904b839216 0x11ee23d8ae6971f 0x84c05780671015 0x1a033c2b502ba) (w 0xf1c415480b88a6 0x45c2fc896e973b 0x4f413d411793b2 0x45c37286f903d6)) (q (w 0x8f434589d9087e 0x1fe208bc8e916f6 0x45c4ec843f07d6 0xe8c08bcb7b11d2) (w 0x54c0fc81f084f7 0x88c46d8181000e 0x7c6081803508a6 0x40c27483c304f6))) (q (q (w 0x116c0f186c703ae 0xdac43741d780e2 0x155a0ebc1d703c7 0x2b0c372870b0d16) (w 0x23a408b89d908ba 0xe8c0818b7b03e2 0xd340f181d5048e 0x75c27284e714e6)) (q (w 0xf24133411780e2 0x45c24284e509ce 0x45c1e38bd4822f 0x75e1b58666822f) (w 0x1b720f8ca590871 0x1c5c38186f100ce 0x7c430f806c80cf 0xf24271826703b6)))) (q (q (q (w 0x9b423f8b9a84f7 0xb1c08b827b09ca 0x2a4457244e385be 0x1b5c3558b231626) (w 0x139c53083c908fe 0xf0c5cc455789d2 0x45c27185568ff3 0x1dea271c1030ff2)) (q (w 0x1aac005844507c6 0x139c22d847f0dae 0xf1c1e482c704f6 0x138c08b88db0126) (w 0x1cea08bc7f90206 0x1c8438886eb0186 0xad447e89ba84f7 0x204c04242c7827a))) (q (q (w 0x1be439a871b0e16 0x204c44840858dca 0x26c431686ee89c7 0x15bc4b38a0b043e) (w 0x19c33586270c52 0x1a2c04283e3088a 0x2164a2866a80cf 0x1c6c38182c70db9)) (q (w 0x21622280850e2e 0x4f43168a290ae5 0x1c8438886eb0e76 0xf0c1d184ed010a) (w 0x1c25a4085822e 0x28dc1b582250ec2 0xdac57a80a3044a 0x1b4a042c085058f)))))))) (q (q (q (q (q (q (q (w 0x155e16f8267069a 0x1b4e038816b0369 0x155e04982230aae 0x1b1e5a786c713d5) (w 0x24c363830b11e9 0x24c11186d309d6 0x21403385578aae 0x155c37f4067806a)) (q (w 0x16140638303005e 0x2bc2b9856f1032 0x92409e820f0c5a 0x1d3438886eb0e76) (w 0x45c27680670e42 0xb1c0428b99010a 0x2162e483e080cf 0x2ea208bc09d1011))) (q (q (w 0xf2400443038512 0x4f40424557878e 0x2d3c0b38b048d8f 0x59e20c84b109ba) (w 0x1b4e34b89451745 0xe8c36984ed0205 0xd41e383c902ce 0xaa20b3c067058e)) (q (w 0x120c57f84e5094e 0x120455c46d39102 0xe4c1c786d28ec3 0xe4e033876114f2) (w 0x259c0b489410825 0x1b4e5bb8ba30c52 0x9243fcc8131675 0x1bfc39086eb1027)))) (q (q (q (w 0x1b4e36987110e76 0x1aca437c5091745 0x1bfc3a985530bd6 0xe34168855390de) (w 0x13a4272812508b6 0xe445bb86d3094e 0x59c1c98071058e 0x2e0455346d380ce)) (q (w 0x225c359853b0bde 0x1c7406186e68a77 0x1a2c29d870d0e6e 0x13b422d8b7704f6) (w 0x25416884e909d6 0x1b4c1a383851582 0x2c5a29dc167058e 0x28042418aff051a))) (q (q (w 0x190a2f7c88111ea 0x4944a9838d051a 0x2504369c07109d6 0x259c03387610bde) (w 0x25413d8ba30c52 0x19fc1a28b77071e 0x14ec25a82ed0682 0x104213dc167058e)) (q (w 0x254c1c6853b851a 0x12322f7c4eb024a 0x1c84375862d1526 0x116c43787110e76) (w 0x13b45bb85ef10df 0x106432484b10726 0xb1c0b3876104f6 0x13b4405416780ce))))) (q (q (q (q (w 0x248213dc4b3096a 0x40c4054393894e 0x2de41c984b11017 0xce451e8385078e) (w 0x59c0338a5904f6 0x4f444b808482cf 0x139c1e482a884f7 0x2ddc4378b9d09ca)) (q (w 0xdac25584ad0206 0x59a1c9c16700ce 0xe4e1c9834503ea 0x2482405c4a91015) (w 0x19c1e383c916f2 0x21be0b383931016 0x21bc181822314bd 0xe4c0b380671016))) (q (q (w 0xf1c1e48b8e82cf 0xd1c2448bac8607 0xf1c1e4863f0cb6 0xe4e0b3806708ee) (w 0x2b4c20881df0c85 0x26543b0826d0582 0x7740f8448988ee 0xf241c9865b16f2)) (q (w 0x59c23b8489078e 0x14457b416780ce 0x7c658e82e712a6 0xd9454782bf0f1d) (w 0x19e03381670786 0x1baa0b3caa50db9 0x1cec37f87210ff2 0x252c3ab43938e22)))) (q (q (q (w 0x13ca3fccb770c87 0xf2432d480b8722 0x2eb4327465b878e 0x9861308289051a) (w 0x1166033845917b6 0x1c160828d14a9 0xf1c21084531766 0x22fa003c45900ce)) (q (w 0x2cb422d8453887a 0x155c2e8865b00ce 0x298c3ab4007800e 0x11661c88b771232) (w 0x1e03383a3000e 0x139c5d6864f09e5 0xaa45c182890f62 0xf241e383031242))) (q (q (w 0x2b9a003c00700ce 0x116400342a98906 0x19bc003c0670746 0x1acc3a9430380ce) (w 0x206c3d6891c8f63 0x1eb63fd85ed0f62 0x1c18183910195 0x22fc3fc400780ce)) (q (w 0xe445bb800708b6 0x190a003c0670606 0xbb2181c8bd0936 0x986160828904c2) (w 0x197a321cbdb1241 0xb0413082e3140e 0x18fc32d80670c86 0xf1c1e4800708ee)))))) (q (q (q (q (q (w 0x1394033880a84c3 0x2ea44ca8ac108ee 0x984321c99504da 0x116c1814007800e) (w 0x1c1e18b770196 0x48c5a487ec84c3 0xe141c38a5914f2 0x982181c0070786)) (q (w 0x986181839100ce 0x190a181c5eb0919 0x1e13080070786 0x1ce43a889010e95) (w 0x17ae5bb889b04c3 0x190e03383c3019d 0x159e56c85671265 0x25f42b3876b0bd5))) (q (q (w 0x1c03386430522 0x19c22c83c90786 0x10fc13044598746 0x19ba130c7510eae) (w 0x2a2a2f5c06708b2 0x190e533836306ce 0xe1414383870bd6 0x1cea2f5c00708b2)) (q (w 0xdc066465b92c2 0x1e6c25c84e0819b 0x126c30886170ff6 0x17ac1c8800716ee) (w 0x197e20282c889c3 0xe4403384f316e5 0x17ae00384590bd6 0xa4406744e189c2)))) (q (q (q (w 0x211c2f3859d0592 0x1d441c88739056a 0xe1414386430e96 0x1c0338391070e) (w 0x1c13084e108b2 0x9862f584e100ce 0x246222cc1530309 0x1e7c05a44e18746)) (q (w 0xc8c087813d0816 0xd6423383df092a 0x29942e68899055e 0x165443d87c110b6) (w 0x18fc06740b5856a 0xad405a82c90522 0x1d2c39c81c108fe 0x19a434e86cd165a))) (q (q (w 0x1c1d1826109c2 0x2ea205ac0670786 0xc8e1c88b21161a 0x21c189440b8196) (w 0xb845b5838f058a 0x2d413080070eee 0xb163cd865a810f 0x1f42189c9610e2d)) (q (w 0x2c341c382c30246 0xe3e5d480ce8247 0x32a2f5c391161a 0x185c162863f88b6) (w 0x1c2f5874d0936 0x22840338261016a 0xe445b48322858b 0x17ae27987c48647))))) (q (q (q (q (w 0xd9c321c8bb0dd5 0x2d4003832311da 0x17ac024465b84c2 0x2d4003832300ce) (w 0x259c2eb404984c2 0x32c22d849b0c2e 0x126c30c856b0cb6 0x98403382c50646)) (q (w 0x11fc20540cb816a 0x32c05a826110a2 0x12404342c580ce 0xe3a024c2c500ea) (w 0x2d41308b0d0246 0x1c033804900e6 0x111431f894a800f 0x2d400383910eae))) (q (q (w 0x206a003c0670196 0x254a024c4290f56 0x20ca033c307051a 0x19c1c640879256) (w 0xf6420f8a6c80cf 0x126a05ac7510e5a 0xe8c05a40cb91e2 0xaa205ac00709c2)) (q (w 0x143410f41238832 0x1cac21e81230de6 0x1c05a804d0746 0xf9418b87cc84c3) (w 0x564158876e8553 0xabc52388b90162 0x217427a82050406 0x8342fc86010ade)))) (q (q (q (w 0xaa453886f482b3 0x1341e182610246 0x1322157c0b5000e 0x2ddc27684c71312) (w 0x9240ac84930876 0x48c37d81eb0e1a 0x199402681c10746 0x1c38e86c90d32)) (q (w 0x2d415783c30e6e 0x291c52b40b584c2 0x184430787fb10b6 0x55c4f086fc8247) (w 0x9241568ad31766 0x1dfc39c870f06a2 0x16b44b4415990b6 0x98445a8a4084c3))) (q (q (w 0x16ec5d9426188fe 0x17d42ca82610dfa 0xc5c38f83a302b2 0x1c39683c30e72) (w 0x1c520acc4e1016a 0x48c3fd872f0cd6 0x22b425d41238c22 0x1d5c18b8351047a)) (q (w 0x126c39c872d0e3e 0x2b4c21d82ad0246 0x13cc03b81df16de 0x1c1e183a302b2) (w 0xc845874123816a 0x1adc532835108ce 0x8140b080b10166 0x183c3bf885b0406))))))) (q (q (q (q (q (q (w 0x1c145e38211094a 0x56634486b90caa 0xe8c1e189191051 0x1c52091c123000e) (w 0x10e2130c72502b2 0x77c0ed8ad312da 0x13423f83c70786 0x106423d41db800e)) (q (w 0x189451a8582855f 0x8f423f8705178e 0x1bcc38a84ed0e5e 0x2d40ed8077055e) (w 0xb160038123009a 0x2484155861f0cc5 0x13423f83c9078e 0x129c0694307800e))) (q (q (w 0x2a40988413044a 0x80c102827902ae 0x291c2e0857509ea 0x7ac1c98307055a) (w 0x1c4437f8249041a 0xf0c1d1873b0e42 0x76c03b84ed08fe 0x48c003804d055e)) (q (w 0x260205ac2c5016a 0x2d41d182c5088a 0x20611e8080816b 0xb45698a6d0ba1) (w 0x184440e85570d7e 0x1c3298211093e 0x2cb41e483c715ca 0x1e4432940d3816a)))) (q (q (q (w 0xe8c06986ab000e 0xf1c05a83c30016 0x116c59440d38792 0x1744329826709ce) (w 0xb4003804d15a6 0x155c1e483c70d7e 0x34e06984ed016a 0x2c06980450dad)) (q (w 0xf1c1e480b50ca6 0x23d2022c0070786 0x34e20b80b5851a 0x235a091c2390a35) (w 0x1ed428d81710892 0x259c30887df139a 0x9ca0b8c49f0c2e 0x220c3df851b0472))) (q (q (w 0x9cc0cf822c83b7 0x5c43b6422d8472 0x200c53580171106 0x186c3ef885b09ea) (w 0x84424f86110c1e 0x5c61d683b1062e 0x1b2162c01703b5 0x2bfc0ef807101a6)) (q (w 0x982183c483008a 0x1cb439483490382 0xa52130c307000e 0x238c3168b0f0066) (w 0x183c43d877f0e0a 0x1ca432a849b0c2e 0x1a241d885270a2e 0x9841d686b90382))))) (q (q (q (q (w 0x1c39683070e2a 0x1dfc15b8b0e8067 0x129430b860f0f36 0x11427542618422) (w 0x126c1fd8610852b 0x1dac4fa4321862e 0x200c162876c871f 0x5c41a882b1058b)) (q (w 0x92410280b30162 0x1c6c38589cd0422 0x1dfc30887df0d8a 0x216c535861b09ea) (w 0x2ce18b849b0c1e 0xd24381821111a9 0x2c3c00181708727 0x246a0b8c3ad0492))) (q (q (w 0x2cc24d861710f6 0xd2418380331052 0x3ca019c1c1000e 0x8ec45240f38762) (w 0x141c06b89e90462 0x230c151820312a6 0x20742bc877f09ea 0x186c21e87db150e)) (q (w 0x127c50886110c1e 0x77c38380d30422 0x1d457f8483048e 0x1a3435e865900e2) (w 0x1c5c39b80070e4a 0x1cdc56184528787 0xf0e01980450786 0x1bcc4f68425043d)))) (q (q (q (w 0xb3401780f70442 0x15e44b3887b046a 0x84425286110c2e 0x35c38a872b0e0a) (w 0x21ec0658b5681ef 0xdcc07b849b0c2e 0x254c3e8835f055a 0x91c0ef80d303e2)) (q (w 0x1140038aff0906 0x32e1e1807100ea 0x24a410282ad0d95 0x185c307879b0efe) (w 0x2f1c3828211094a 0x23c400387290e2a 0x3de24d83c30196 0x2a43e880b50585))) (q (q (w 0x924307877f040a 0x1c74584870d0936 0x32c038807501ee 0x1b205ac3c3008a) (w 0x2dfc03640cb84da 0xb0c3e840f780e2 0x11407b80b486e7 0x1f442ce85ba816b)) (q (w 0x34c53681f10bba 0x1d457f848303be 0x1d44003872d00e2 0x1d4325874a80eb) (w 0x1d44003872d07ca 0x2d402280330e72 0x11fc065899080eb 0x114019873900ea)))))) (q (q (q (q (q (w 0xc1c0264033816a 0x2d72019c0070066 0x289203ac6530012 0xac45ac40b5952a) (w 0x208415085130f0e 0x120403a40cb94de 0x118422940d388b6 0x8416b868c81ef)) (q (w 0x92438642b1804a 0xd2c48c42d78e3a 0x183c301877f040a 0x1c14108849d07ca) (w 0x1c9438a872b178e 0xc5c00685d0860f 0x2c0048211093e 0xf9444e400d95ca))) (q (q (w 0xf0e4798211152a 0xc5c0e68a230589 0x273400b80cb0492 0x21ec3bf885b09ea) (w 0x186c40e87df12ce 0x127c30886170c1e 0x1c3458483170492 0x1a6436487370e3a)) (q (w 0xc1c006810b0786 0x1c02287610066 0x32e1d68a46801b 0x1cb439c82a90ea1) (w 0xc02006c007001a 0xaa629187890162 0x562162c1631315 0x11741308061075a)))) (q (q (q (w 0x1a2439487150e0a 0x18619086550d72 0x20743cd88b70025 0xfac10a86110c2e) (w 0x2b0c39a82490936 0x1a3439287170e0e 0x4e006800700c2 0x1c395838f093d)) (q (w 0x58c127820280c3 0x32e15c80ca82b3 0x4c39b8b0900c1 0x340038829001a) (w 0xaa40588a88801b 0x4e02088a509fa 0x4c2a480e50459 0x4e10280b10a02))) (q (q (w 0x2734009829b11cd 0x1f7c00b8579062e 0x1c6c3858be10422 0x4e3ef88030d8a) (w 0x291a00bc2490725 0x9840b1840502e2 0x200c3bf80170406 0x216c06586110fbe)) (q (w 0x186108849b0c1e 0x99c072c26d00d5 0xa54022800d0066 0x101c15c826082e3) (w 0x1c54382872913ae 0x116c32a86b90d12 0x126c30b879b08ee 0x5c4514215800e))))) (q (q (q (q (w 0x1ad438d80cb056e 0x216c3bf86170f36 0x4a00bc49b0c1e 0x220c03080b302be) (w 0x1dfc1088249118e 0x216c079861b09ea 0x200c00b83170c1e 0x4e24d86110fbe)) (q (w 0xdd400989610e15 0x126c30b879b08b6 0x11dc00382150562 0x2652009c00d02e2) (w 0x2cdc43a401781ca 0x231c28982a10566 0x1c9435e86590422 0x1cd443d87170216))) (q (q (w 0x185c307877f002e 0x2c38380070936 0x4c022800d0066 0x18623e8ab88027) (w 0x4e022800d0026 0x2142059c4690589 0xcc065c99501ca 0x11400380131052)) (q (w 0x1140068061001a 0x4e229871c801b 0x4c3c086b30e19 0x184430785ed0efe) (w 0x2a405c821d16ea 0xafc1ad87ed05a2 0x114242845b1542 0x4e019800d1322)))) (q (q (q (w 0x1f42072cb290e39 0x121400981f11692 0xcc0068991008a 0x49403387d08027) (w 0x2a8400980f38252 0x4e022800d0066 0x3400980171541 0x1ca200bc0450066)) (q (w 0x185c3cd859b106a 0x344c8845b055a 0x42e00b849b000e 0x57e1ad82e300d5) (w 0x340198aa10216 0xdca085c013008a 0x4a4009826d002e 0x1140198aa10216))) (q (q (w 0x99c4c84013801a 0x5e03980330c0a 0x4e009800d008a 0x1cb2085c9ed0df1) (w 0x116c3a880071652 0xcc42880f31322 0x5c0098045001a 0xb0a00bc00d008a)) (q (w 0x4a6065899104da 0x101c2f3859d0a25 0x1cb41f1812908b6 0xab4065874b000e) (w 0xcc022885102be 0x18400b8013001a 0x1d2006c045002e 0x116c276882b0066))))))))) (q (q (q (q (q (q (q (q (w 0x13402285d908ee 0x1aca009c007001a 0x2bea00bc72b0606 0x25cc2d84061892a) (w 0x7f404a80610662 0x170c2144075844a 0x1064030822b07ca 0x5c03a836f095e)) (q (w 0x904264843b002f 0xe343bc894905a2 0x176423b845b12fe 0x4c0928007009a) (w 0x11400684ed09d2 0x13a423b801301e6 0x13402284ed0bb2 0x13aa009c007001a))) (q (q (w 0x134019804501a6 0x1c82030c00d000e 0x18203acb65069e 0x17ba030c03304ce) (w 0x1cc003804d0da6 0x3403080450197 0x4a65bb855281a7 0x4a4168828f00d5)) (q (w 0x1840268419081a 0x1fac069845b001a 0x4a60038013008a 0x1d4a0afc94b0e5d) (w 0x2ddc05a857d1652 0x4bc0548208816b 0xe8420a810102ae 0x15b44a982db0492)))) (q (q (q (w 0xe341c382d10f5a 0x1d405a80d700ce 0x134022812902be 0x289426f806100e6) (w 0x4c5bb80d308b6 0xb0203ac007001a 0x106446d40d3851a 0x116c00b81550203)) (q (w 0xb4402684e516ee 0x4c00e8b27071a 0x1d42748125070e 0x1c0068061008a) (w 0x15b40ab8208802f 0x2a425387ad082a 0xe343e8835d05a2 0x2d412480d700ce))) (q (q (w 0x3cc274815f01ca 0x4c5bb845b144a 0x11403080170196 0x5e003800d009a) (w 0x1c5438280830de5 0x122400b40618e5e 0x1c0068045009a 0x12fc357843280eb)) (q (w 0x129c209401d803a 0x1d41c3835f003a 0x4c0198ab1123e 0x5c23b84e5132a) (w 0x340228007009a 0x364388202800f 0x1ba2009c0090ba1 0x2e243f14017841e))))) (q (q (q (q (w 0x81200ec72f16ee 0x1aca019c111021e 0xea438c404588be 0x137c09740758722) (w 0x1c38c408389ba 0xd244e088fe816b 0x18b44a885728197 0x1c4c376813d0e46)) (q (w 0x88c324804c81cb 0xe8c1b4835c81e7 0x28241ec82ad0dda 0x1cf443d85c90a26) (w 0x14f42d887df0eb2 0x1c0418c832f10ea 0xb8c03586be821f 0x10cc218841703ba))) (q (q (w 0x27b4289845b055a 0x4462fe896710f6 0x25450c81310119 0x1cc419b832f07c2) (w 0x444046c5cd0b62 0x1cc45dc8225023e 0x1d1a088c0370e02 0x1cc45dc8111021e)) (q (w 0x44600783e0821f 0x1f7c43d85c9059e 0x54c3bc411f8b62 0x25418c81fd0e8e) (w 0x88c08f8337065e 0x21241f0412582da 0x43c376813d1412 0x111c22481250e02)))) (q (q (q (w 0x49639884cd1772 0x352094c3190e8d 0x294112836b165e 0x10f45dc87e4825f) (w 0x2864398809507ca 0x1cca098c7550146 0xe720aac319062e 0x1c1eb415f85fa)) (q (w 0x1f54419417187a2 0x242c17341dd8936 0x1cc43d4898e83e3 0x8ae49c8962842b) (w 0x12c2116c2a116a5 0x10c59f424f8832 0x9b641c871284c3 0x2a3a14ac4470b1d))) (q (q (w 0xa6e039812b062a 0x2a143d942a98176 0xd9411184b28563 0xac61b282b0856f) (w 0xae620c82a98552 0x1d544ee85e10e25 0xea439f42c18e9e 0x258c31a8907080e)) (q (w 0xb045d0884d00ea 0x1b9c3f3850a80eb 0x1d437686e50dba 0x60415681d10ed6) (w 0x1c4095816b151e 0x19fc27680a90176 0x12a40a9803505da 0x1e3420c8365056e)))))) (q (q (q (q (q (w 0x25c203ac2b915de 0x1bb437286dd0fce 0x4f421e860c83a3 0x7940e8884d0eaa) (w 0x10c4038819b037e 0xf3c156828707aa 0x1ecc1b083a3061a 0x1314260815300ea)) (q (w 0xae457782ed0f1a 0x106415b84ed06ca 0x4ac05d40758b32 0x7461b0835d0337) (w 0xae635389ff0be1 0x16043eb85850ade 0xd9403a87dc8583 0xb0e1d4870880eb))) (q (q (w 0x1b82162c7e70405 0x5544c642e7915e 0xc0e34387328603 0xc1e4ee87e7175d) (w 0x55618081550e49 0x291a180ca19000e 0xc361d7882f0f8e 0xc5638989571545)) (q (w 0x1452190ca030c69 0x4f41d4835b92ae 0x1bac388875b0e8a 0xc8618c832086e7) (w 0x27e4055827f0b25 0x31c59c82cd1412 0x4f4435856f0bca 0x2c4438b427f8062)))) (q (q (q (w 0x1c44588875a871f 0x1d1c18f80ca8727 0x32e389873d0dda 0x1d121c9c3930dd5) (w 0x48a1cec75b0752 0x1f5c35341238476 0x13c1cf43a18c42 0xf0e44a8740875b)) (q (w 0x240c16684050921 0x17342ae85e512ce 0xc409e83e10b96 0x1c38443c783d6) (w 0xf261d783a50e26 0xe0454082ff05b1 0x1b52001c0030116 0x15217fc6c1000e))) (q (q (w 0x41c17c828b078a 0x267c3a240438086 0xd5413b428b8542 0x148c45282390892) (w 0x203c00d825f0f7e 0x13444f64277849a 0x179427a85f91676 0xe060bc8a090b3e)) (q (w 0x89409780a311a5 0x207c536412f86ca 0x2fc38043c58542 0x1f7c43d85c91412) (w 0xc64150832f0b62 0x1f7c1d48942879f 0xa841e7832f0dda 0xf3e0808319124e))))) (q (q (q (q (w 0xf4615088a70e89 0x26e21c9c3930e75 0xe8c2b88a8f0f36 0x1c440ae86bb02de) (w 0xbe43db415d8dfe 0x5743a6416f868a 0x13bc333415d8726 0xf5e111893087ab)) (q (w 0x161434b83b304fd 0x94c350866d1676 0xd24375820f0eb6 0xf5c0ae84030dfe) (w 0xe020aec3930e22 0x1d6c37f83818542 0x2bc40ae86eb0e5e 0x5760ae8373009a))) (q (q (w 0x1452014c0290015 0x3421fdc319120a 0xe9447f4405804e 0x102e004878e880f) (w 0xda42e283c70d55 0xaa206c20b0816 0x236c2df402b8012 0x12b4255802b081a)) (q (w 0x2d3a206c40b0012 0x9e004840d004e 0x2c8c206c213078d 0x171401586ab004e) (w 0x9e572840b06d2 0x1aac1b4840d0b89 0x47a015c40b15ca 0xcbc224840d888e)))) (q (q (q (w 0xc6401582a111f2 0x182c355804d0d86 0x1a7a015c009156a 0x16a43eb8a1f0746) (w 0x4c2ca8ad31542 0x2c8c15083c51412 0x2b94013802b0832 0x182c20583690b8a)) (q (w 0x2401686bf156a 0x18dc4b389ec8027 0xebc013c64509a6 0x14f42bf8007143e) (w 0xae00480130016 0x1012013c009004d 0x9a016c0130012 0x9e009800b075e))) (q (q (w 0xac305802d0b89 0xe940bc402b8012 0x9c50f80070d86 0x9e009800b0056) (w 0x4c01388650b7d 0x279456640278012 0x1b0c016c3a50057 0x1aac009800b000e)) (q (w 0x1f8450f4405804e 0x2c01386ab080a 0x126c428400b8026 0x136426640138016) (w 0xe8c1d78028804f 0x1f5c2678bd08053 0x4c00480290c1e 0xa62278b028027))))))) (q (q (q (q (q (q (w 0x1c36183190fd1 0x21441088013143e 0x4e00486090016 0x2400982f30c15) (w 0x2422286d68013 0x126c30887fb0972 0x2436b800b10a2 0x2e12084c88013)) (q (w 0xf64009c84b10bd 0x10164e0891285e7 0x1b92205c53d0e8d 0xc7c47f441f915e) (w 0x109637387410e1a 0x13a21a8ca9d06a1 0x114e16f84e70622 0x73e26981cf09ad))) (q (q (w 0x1b9221cc6af0871 0x120638d870b0c5a 0x17f40d984d90489 0xf041c280fd08f2) (w 0x104207ec7ff05c2 0x1b400442e1885a 0x2aca035c06b00de 0x1e62036c0091706)) (q (w 0xc3c0f0406f825a 0x14641e8430f8822 0xbdc17282e08783 0x11dc21c8ad285c3) (w 0x1bb422f86e68873 0x47608e810888f3 0x22621f6c3ed13e5 0x1c940aa88e5127e)))) (q (q (q (w 0xf3400444858e4e 0x20b42748525079b 0x12ee28c885e8913 0x6da005c0a70015) (w 0x4940a584190446 0xcb4380843b055e 0x282427b832f0eaa 0x17945dc8a6d1162)) (q (w 0x172c2e4809d0a32 0xcac01a86ed1176 0x1d5421d810e824b 0x1e5c4b38a6d043e) (w 0x1c0401b8bb9011a 0x49411284430832 0x41c1a1408d8656 0xa6428d40a18142))) (q (q (w 0xfa40b2410f838e 0x119c246412587c6 0xa6649788e4836f 0x1d6c3a384bf8972) (w 0x137655588ba89b3 0x27b226fc4190f05 0x29640cc422b8456 0x25dc188817089c3)) (q (w 0xc4627684e909ce 0x1322280c43b0855 0x1cfa285c4c713ce 0x1a2c1e3452591c6) (w 0x26ba2a9c6dd0de2 0x57c26445579226 0x1544472415f8996 0x4f410784dc8aa3))))) (q (q (q (q (w 0x143e28788ba89bb 0x9343b489e314b9 0x336066836e8ae3 0x15ce38685150e81) (w 0x1392094c1290e61 0x1bb22bfc4e7025a 0x1be2136c72304da 0x1d1a2c7c6f51132)) (q (w 0x1c222c9c73d063e 0xd822cdc707063e 0xc64371419b8336 0xc6439445a98dbe) (w 0xea439345ad8e7e 0x170e1b281d08b7f 0x5c21a8c2b506a1 0x25d4096c12d08a6))) (q (q (w 0xb54169407780ee 0x165c40789fa85a7 0x2d2452f42d58c66 0x174642588ba8b8b) (w 0x178623e847f0011 0x1d6a2f5c4ed0a95 0x24fc47745ef869e 0x89c12745f187be)) (q (w 0xc3c1468bac8bfb 0xc3e03580070c9e 0x1cdc3a48ba10c81 0x159c1c246058eaa) (w 0xe444be8a59147a 0x159c0fb864e8acf 0x48441386048c13 0x2bbc003830f060e)))) (q (q (q (w 0x6e40c5843b05a2 0xbdc22b81bb0956 0x1824266864f175a 0xd408184a70722) (w 0x6e62b382ed06d6 0x121c5b380711705 0xafc20841bb8616 0x6ec29d81f08617)) (q (w 0x132c25480a68377 0x6ec22b8985037a 0x6e4026800705ee 0x2f0c16d806a814f) (w 0x2f0a053cbdf014e 0x29c028c051130a 0x1b741e286f0814f 0x205a0f8c71d0e2a))) (q (q (w 0xb6e39887051536 0x1d5437683c50e01 0xe8c0bc430f8e62 0x12ae534883e890f) (w 0x1d541808bb904b5 0x1c7408c86f084b7 0x159e1d785568a77 0x12aa302c71d0e6e)) (q (w 0x181418383e5139e 0x6e4003825b0c0b 0x182e4cd82da8c13 0x182c18b8a6d0e6d) (w 0x2d942558635013a 0x1c183825b0c12 0x36c4de44ab8372 0x53426684fd046e)))))) (q (q (q (q (q (w 0xff421d8449088e 0x125418d831d07f2 0x1c7433286c90d32 0x25455b80d481b7) (w 0x89402880db0666 0x11b440e87df0af2 0x8ac15087ef08d6 0x1c3437d872b041a)) (q (w 0xc1c1b487550e3a 0x12ac26f8037000e 0x35605381b9009a 0x29a406dc21f0e01) (w 0x20743eb85f7087a 0x1c52199c3070baa 0xccc536899b05b6 0x13426f80d505b7))) (q (q (w 0x1c0dc80a70956 0x1c942b38714814f 0xe3408d80cc81ab 0x129c0dd88f5163a) (w 0xe540dc804d000e 0xda45548225014e 0x54c0fc803703e6 0x1de411283971292)) (q (w 0x244c4d540cd814e 0x1cda08dc3a30262 0x354186813197da 0x10640f0825b055a) (w 0x7f408d81c3060e 0x1345c28225019a 0x1de41208007072e 0x1812066c1b9014e)))) (q (q (q (w 0x3560038131062e 0x1c066825b042a 0xe0c14740cd8372 0x3341b48b4906ba) (w 0x1340038b85172a 0x2d0a066c0a70372 0x26ac31c856b05b6 0x33400383a3061e)) (q (w 0x1714026411b8372 0x35418741bb8372 0x33406ac007042a 0x2a0ddc1b90376) (w 0x19a005c4ad094e 0x2c1af835d1516 0xe5c0dd80d50236 0x6e40538779019a))) (q (q (w 0x88c2f981fc8017 0x334120800b02a6 0x2e0dc80a70ef2 0x19e20c84ef11b5) (w 0x29e0058007009a 0x3361b480b9159d 0xdac06ac2270c91 0x6e61e487068237)) (q (w 0x6ee005800700cd 0x20da0e1c3651261 0xe8c54782ad0bbe 0x1d34003875b1112) (w 0x24ec53b41e18016 0x7845b041f39112 0x2c003875b03e6 0x7ce27789f683c3))))) (q (q (q (q (w 0x7860058b7703c1 0x8565bb8ba10919 0x8543aa8ae90e9d 0x78425c862912ce) (w 0x29c003800b16ee 0x78620e80a78376 0x220f9c07503e5 0x33405380fd055e)) (q (w 0x13b425740cd809a 0x856520800a81fb 0x1d72121c2430d1d 0x10c212dc4cb0736) (w 0xb6e52c867b15c2 0x342186c36b0969 0xc3e01b80d1825e 0x10e2199c4ed0c8d))) (q (q (w 0xea437141b38366 0x1c540f786de8707 0x1e2c38b43c98e5e 0x10e6383873b0e6a) (w 0x12020f7c24903dd 0x15bc42e8a0b1132 0x4f437544ab8d16 0x159e30e8492895b)) (q (w 0x1cfa2eac9bf06b9 0xf622efc6f70f92 0xc7c20343838706 0x138c38c86dd080f) (w 0x1d141d2873a8be7 0xf1e10c83c68c0b 0x182637c88530dc9 0x10c2305c00713a9)))) (q (q (q (w 0x78420d461d88ee 0x6ce23b81b283c3 0xd4231fc3e50c95 0x13b4273464187c6) (w 0x1d3443087288c8b 0x4ae0958b448c8f 0x642918295043d 0x592325c1eb1172)) (q (w 0xed4583464f8ab2 0xf6e1da83da8ca7 0x956236825509a9 0xc071805f05b1) (w 0x110418c837d06f6 0x16842a2837b0502 0xbbc35a81ab114a 0x12f407a832f0972))) (q (q (w 0xe32883190662 0xafc53a8b95051d 0x1c64035843b05c6 0x1c5424a831907f2) (w 0x11240a78a1280bf 0x13dc2fb8492829f 0xa06150844903d2 0x2efa05ac0b50e45)) (q (w 0xb1c02642ef8752 0xdf6189871a86f7 0xdf403a84bb0e29 0xbbc31a890708ca) (w 0x1c6c391837b0e32 0x1c5c598871485df 0x20541488acd10be 0x27428c885d088a)))))))) (q (q (q (q (q (q (w 0xdec38c87210e36 0x1c521bec721108a 0x223451587170a7a 0x89c1be82ef09da) (w 0x1e54177c37b0e32 0x1c5438d8bab0e2e 0x12ee2e8832e86fb 0x1c542a2c2a10632)) (q (w 0x13438c837d0dba 0x1c8c1d4891486fb 0xe3c36e45a18e36 0x1c0c03c837b00ea) (w 0x168438c837d0e36 0x1c6c5da84650e42 0x98457540798e46 0xc3c2a9425b84b6))) (q (q (w 0x2b32130c37d0e36 0x4b4273438f91fa 0x1e6c189845b09ca 0xc7c15a83570b7a) (w 0x1c38c87171722 0x98438182ef0e36 0x9841be82b700f2 0x13b455e8720825b)) (q (w 0x1e417786dd025a 0x1634001407984c2 0x172c2e485190ff6 0xefc47d400387b2) (w 0x7cc36e8717027a 0x133c03c84190236 0x2c54381412d8766 0xecc5aa85f50fae)))) (q (q (q (w 0x4b6096826188d6 0x240a15bc11b061d 0x134416a42ef8432 0x9fc2c242d582e6) (w 0xc1c5888b3b025a 0x1e420186510d0a 0x4b639187030426 0x1c840f584450a1d)) (q (w 0x9fe36e812d09da 0xc4e00384070e31 0x1f5c4dd89990271 0xebc2e585c710ba) (w 0x1c5c189872302e6 0x1bc420c8af106ca 0x1e436e870304fe 0x1c5c189812c8273))) (q (q (w 0x12cc12783650de2 0x1b7438180790272 0x2c4420380b4825b 0x31c2968902816b) (w 0x174c435855d09ea 0x7ac01888bb0b96 0x1c0c36e813d0de2 0xadc09682230416)) (q (w 0xe94001412d80f2 0x1c8427780070e32 0x171a001c12d0e2a 0x13b4391817311b2) (w 0x110c43687170006 0x6240ab85908007 0x2cec13c86f103ca 0x172c2e9856f09ea))))) (q (q (q (q (w 0xc1c09e80351176 0x83c25884ed0e46 0x1bc209cc0030dba 0x13d41838b3b0446) (w 0x5ce36e88bb0ba6 0x13b4080854b03e1 0xc03c813902e6 0x2d438b4139825a)) (q (w 0xe00186dd0272 0x1c8409689a50e29 0x17c38b40038006 0x27428c88e7065e) (w 0x14ec09687150542 0x94c03c80030832 0x27b4236864a80bf 0x94c10685850bf2))) (q (q (w 0x1a14130805f016b 0x106437886510d6a 0x1c7202fc0790006 0x111421e87210bd6) (w 0x1c6429e86770e2e 0x1c5402f8723000e 0x11d202fc079025a 0xf6418281cd016a)) (q (w 0x13d42e489ed1172 0x1f7c28c877f12ce 0xcbc2d585b10b6a 0x7ac02f849507ca) (w 0x106437882a1041a 0x194435a86850006 0x4b438a80790806 0x17e2a580768007)))) (q (q (q (w 0x178a001c0030e05 0x248c5284077877a 0x894186407988ce 0x4b61e583cc816b) (w 0x99c1a68483082d 0x11a4032413985be 0xedc1dd852680cb 0x2254495892882e7)) (q (w 0xafc155828e8313 0x73603585c505c6 0xa9a0f8c92d0b91 0x36a130c3471656) (w 0x1d6c44a862912ce 0x29c00387550016 0x1d4a133c00b16ee 0x1cd213fc74d08ba))) (q (q (w 0x15ac14888e51662 0x191c25c862b1602 0x2aec3b5873f0dca 0x1cda155c27f16ee) (w 0xa4442e8acd1662 0x218458086270c62 0x11743a086e70972 0x2ddc13f8abb0556)) (q (w 0x1d3a0f0c1e10ed6 0x159c25c42ab867e 0x190a19fc1eb0627 0x1cbc2ff80d10ad6) (w 0x1d145c48677043e 0xd365bb8037067e 0x3442b588bb0db1 0x218442186f30c56)))))) (q (q (q (q (q (w 0xdc1a686ff07ca 0x1bea1a6c1e10832 0x10641a68753067e 0x1caa1a6c1e116ee) (w 0xb521abc9a5058e 0xd5c23c83d90ca6 0x12e431587fb0ad6 0x11b437d86c90d32)) (q (w 0x2ddc20180070eaa 0xd340f087530832 0x7861a6826708be 0x1bb4133c1eb0a1d) (w 0x1d1c33b873101a2 0x1c0401b81e10016 0xaac1f2843d0832 0x2eac39b42d58eaa))) (q (q (w 0x1c9a1a6c45d0c62 0xd5e3a086f714e2 0x17640b884ed08a5 0xb541bec4ed0afe) (w 0x4e21dbc1e108b6 0xedc276857f1692 0x78422d82d50c8a 0x107c22e8b428273)) (q (w 0x1dac3de85dd0ad6 0xedc3188728876f 0x1d411181810296 0x4e41d18035083a) (w 0x176409681d503be 0x78422d82d50c8a 0x1b9c50d870c8273 0x4e20c0c45d0df6)))) (q (q (q (w 0xb540f084ed124e 0x60649381808273 0x4e40b882df0c89 0x784276857f0bb2) (w 0x155a09cc2d508b6 0x2c22f87410752 0x4e60f080030272 0x15ca0eac45f0e81)) (q (w 0x7541d4845f1226 0x4045d041d58016 0x77e26781d509de 0x2e940f0c8f71675) (w 0x11e422f81df0df6 0x26943a941df899e 0x22aa0eac45f03aa 0x75454d836b0272))) (q (q (w 0x9ec37241d583be 0x12fc39a41df88ba 0x1c39f81390886 0x1d2421f81d50556) (w 0xd320efc74903be 0x1b9c1128443061a 0x77c22e8139157a 0x16242b5841e83bf)) (q (w 0x1b9411186f91676 0x91c2ec83a30962 0x9fc276845b0c8a 0x75415581df0272) (w 0x9fc09c84ed10da 0x9ee0ea82ab03be 0x12bc1b4836b0699 0x77c09c827f09da))))) (q (q (q (q (w 0xb5613d81d50556 0x9fc2ec83a30849 0xaac003845b03be 0x9ec22e82d503aa) (w 0xb5613d845d0e6e 0xb5400182230301 0x1914258824704f6 0xaac0ef827f09da)) (q (w 0x6060ea813908b6 0x77e22d830b00d5 0x2e3213dc1810272 0x2c205427f83aa) (w 0x9ec39e873104fe 0x27042f8427f83aa 0x29c155c73d0b26 0x46c376813d0e26))) (q (q (w 0x9fc0ea827b0302 0x259c4d6849285ab 0x31c005853f0eb6 0x4f401880af0556) (w 0x7ac13d81d50e7a 0x34437642ab841a 0xdc13f87130556 0x9fe0ea82d50e02)) (q (w 0x22ec37a811b0dc1 0x18ac4b3856b043e 0x1cec21f88950c52 0x17cc37142ab8e6e) (w 0xc7c3a282b705ab 0x754180859b0556 0x9ec13f837d000e 0x1b8a0eac45b0302)))) (w 0x15ac47287fb0d8e 0x180c0070c56 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2039866),(2,15089733908562725355524),(3,2089179),(4,13825851550),(5,139104932937947),(6,93700532715274958090469431),(7,342297763620593673),(9,23690174549),(11,1116976278525124663),(12,1441185969377509405),(13,210015244214303),(14,1135035763185909842),(19,1139539913106489500),(20,1139541563380818125),(21,56631157809239),(22,6912958551),(25,1396146674501689375),(26,1245321),(27,1376393),(32,14610163604140780027908),(33,1058467421688979645),(34,199020128329802),(35,8121057321),(36,37782990633100968016298044),(37,66524614721561),(38,136904634491092),(40,139103926190237),(42,13691617436),(47,140754603040999),(48,1135023665605083220),(49,14942214005766452543494),(50,14462747309973788819462),(51,1144052860529205417),(52,127558851878951),(53,194),(54,8671014676763719876766),(55,118210789105823),(58,1139547609352544425),(59,210015244476447),(60,871543339148773596434758942724),(64,1715940181464768553),(65,77682892826165798889537686),(66,3407904),(67,209463877877798),(70,76776124719553564864659541),(73,128108541493467),(77,1243008891927830546),(78,3449189),(80,972894630185246873),(83,136904902926505),(89,196819494035503),(90,136904768659609),(91,10256777031044749778962),(93,10604445847),(94,14362542231),(95,23623360603),(97,391845606865444884),(101,1144034166482075774),(102,9187464955237479293081),(103,1117013668229980356),(104,136903493099656),(105,117661570261191),(106,1121523315305160857),(108,1144052859521712196),(109,1657464312124391532),(114,139648178307159),(115,175925887434769),(121,1121516718235746473),(123,8121049167),(124,6912909394),(125,112162871017627),(126,1148557009912398040),(128,140754200354985),(129,140754468692181),(133,1657451117984727142),(134,3568263526443546791099684667418792828747341842),(135,7971157823259966379557825250639876),(136,1585308853229387785),(137,10330604554030355259400),(138,1270064574820999191),(139,231455587098660),(140,69826169520169),(141,1121523315103834265),(142,66497856770734982150938772),(143,1535769258938957864),(144,1144042963648970878),(145,14499483149046451929092),(146,1324112719359836199),(147,116558433779769),(148,1144034166347645011),(149,1076489519061786775),(150,140202699579566),(151,1121514519010680968),(152,1053959969072398421),(155,10330559518033947336712),(156,136904903041135),(159,9408807860376494784662),(160,10805821592),(161,10805805208),(167,195718774366249),(168,1315075283132653602),(170,119861130461267),(172,1396172513092231215),(174,9372081033454244003964),(175,9445872496306011209884),(178,10847144907794660253730),(179,10201063448),(180,11678318759),(181,15436464295),(183,9187451444438664585364),(184,122609909481630),(185,119687161433097691044380678),(186,121509256560789),(188,6308569113),(189,1049442078613102740),(190,136903963353241),(192,136904903016559),(193,1486237360290619461),(195,8560325179281939660936),(196,68726658228294),(198,196825936912487),(204,129758144315564),(205,1004421478589448344),(216,1135037963753201820),(217,1148547113099542726),(218,8560118008201522495624),(219,202317388111951),(220,14362075190),(221,1121524965579645097),(225,9372081033454177394872),(226,1396146674501820463),(227,14499438098204019703812),(230,8671010166568365228200),(231,210015244501039),(232,118761685827736),(233,139654890045494),(234,136904902041683),(235,1153058408100077721),(237,534977051501762795910669878080344730681348),(238,66527366266918),(239,127558852730991),(240,4161085465),(241,140754200207513),(246,25636626542),(247,562982392772878361),(248,2891901),(249,9372067513309446447273),(253,11437553315291949621286),(266,140754468937947),(267,2883807),(270,10201538617),(271,24696946729),(277,69826370822185),(278,186931608207445),(281,572025879535648830),(289,9334881258197744853140),(290,138554371711148),(295,1153058409308160169),(298,25636626479),(300,118477608298068373619736582),(301,140754468823253),(303,210015244214319),(304,1067474072261640340),(306,14094708658021329199135),(307,7248093209),(308,1153061707239121071),(309,1121514519010992287),(310,9371630605863354032210),(315,7748194928336684021146908727754756),(317,136904902893679),(319,139654688751727),(320,696365),(322,229253677883459),(323,15436701895),(325,138553095569493),(330,1747456580682645508),(331,3791242392715865111832347824879312316426928132),(332,25569222743),(333,75264118741675603613966487),(335,195720318304333),(339,13691822274),(340,9187514494833447706776),(341,76171514168239666123939926),(343,1121525515335098537),(344,9187514494833447706774),(347,136904701550745),(348,945879890952497603517723639863),(349,23623360543),(350,9408807858725817925782),(352,97025484471013725023174711),(353,119855291031606),(354,11438125272444625674278),(355,136903896244377),(361,17780270328602092265278209970992627716),(362,8043465032006242066487),(363,15704342591),(365,1135037963753398469),(367,1695935),(368,8744815164409612288203),(370,119860459299015),(371,1585384726779904086),(374,1139531116745236676),(375,1333088032240377864),(376,1891571222291497028),(377,6308978773),(383,8456454161),(384,209474079096919),(385,981902376712224791),(387,2080831),(389,1071984270166909123),(390,1121523864859771033),(391,136903493222553),(392,77078356174458872433131710),(393,8389492784),(394,1143965988237525024),(400,25703440469),(401,1139539913240961237),(404,123313754401981196552126482),(406,1603328202158407701),(409,9408979025202230526120),(415,8389492777),(423,8389304402),(424,3800470683630535589926),(426,21542830128),(427,1053962173800579162),(429,572008835829915680),(438,193528476516502),(441,1144052858448183420),(445,136904634491033),(446,1148557009912447190),(448,69824692953113),(449,1585386925803429912),(452,1612347497383387177),(455,463922444773285920),(457,1144052858179747964),(462,1144052858447954015),(464,25569517662),(470,1135028616763637933),(476,1540300898462031959),(480,1896153996218826837),(481,1711496515891994714),(482,58829576675353),(483,6912548889),(484,9298113859839137923128),(487,77380624522849026870829141),(488,1531362426401816661),(489,1135024762163880007),(490,9372081033454244143257),(491,1144052860529082537),(493,210030344265759),(502,229255087349827),(503,229255355785283),(505,229255489953874),(509,572007186159927351),(512,139654620708927),(514,210573524156630),(515,50033617985561),(518,1535787400880816168),(527,1585393522872991838),(530,8634058094784834945111),(531,90069069184355891866329122),(538,9408902456310104449197),(540,1135033564297232470),(545,136904768675993),(549,202318529019949),(550,195721459155021),(554,69825297080345),(556,8560081978854747717768),(567,69825901060121),(568,572013784102322255),(570,2555858464789129534723152861593606),(573,1058473471284469929),(576,1396242338523430999),(578,8043744303012767318100),(579,14965612569),(580,1153061707843297470),(587,6577365074),(592,544982289659396116),(593,25233924151),(597,127247928980576316466905170),(598,138548666662945),(605,46734747664409),(620,9372081016405773615191),(622,34088887443481),(623,1121523315238051993),(624,129758144274604),(625,562997786136993817),(634,3547457),(635,229255422844996),(636,93699942342885263374999590),(637,23891632196),(638,14647012050793696116740),(639,127558852591727),(640,13356510122957723156522),(641,14942159955973048942596),(642,14794631044877875544068),(643,195720317820963),(644,25569378412),(645,9445872506202018709708),(646,3022942),(647,7248150553),(648,66527030845476),(649,22012403782),(650,210015244476471),(651,3252489),(652,3449173),(653,14499483139698522718212),(654,14794640053176776130566),(655,28454961234),(656,188180185631299740482142339076),(657,14351918195407746891782),(658,93700237504241868183363625),(659,14610172612439680614406),(660,28253634642),(661,3514711),(663,4685968424769855873062),(666,3252503),(667,25569280082),(668,202317522370607),(670,6107619413),(672,544989437089210424),(673,3547417),(674,6107602969),(675,3219739),(677,1153061708111864023),(679,3252517),(680,60479247147049),(683,8523595835),(685,2548009),(686,3449129),(687,3481897),(689,3547433),(690,3219755),(693,3514721),(695,3449143),(696,4685882854727131406361),(698,3547447),(699,3383611),(700,3416379),(701,1891545932383084570),(702,563009331009085466),(703,140754603065503),(709,11806488197316097802265),(710,3416411),(711,103371644043187386374045736),(712,1396185707231764518),(713,1144034166481862739),(716,1139528917520294041),(717,119861129404470),(718,3514697),(721,3219787),(723,27985199186),(724,981901277200539672),(726,1035947775290556499),(727,3014701),(729,24697086000),(731,463922444504809497),(733,22013337685),(735,981901275522916436),(737,1121514519011049624),(738,127558852731048),(743,28253823017),(746,9408812373322172489902),(747,24697086062),(748,1148557009912447198),(749,8620217221355987573371737276022790),(751,569518310727121939144888483895),(752,140203773485214),(754,3449161),(757,9408979025202566193367),(758,3416427),(759,1144052852273619026),(760,3468379744108644925465),(765,3023201),(766,1153058409308037273),(769,27716763730),(770,1135026967227105375),(771,202317522362409),(772,10921508411919527886884),(773,140203772371034),(774,59379936526368),(777,3088478),(778,3800299527601094262825),(782,1148547663124029642),(783,1058466322244468931),(785,954846692275552315),(786,1441184870067265577),(790,1396163717200535577),(791,3023169),(798,11437553313642614874137),(799,7181492309),(800,463922444504809510),(801,193530959167612),(804,1121523315305283753),(805,500948814809634285429696078284987530526724),(807,14905428604010761609250),(811,14094708658021329199151),(815,1477241707585634343),(816,569483248557709473859642834972),(821,208915598770235),(825,13578199813512101290031),(826,25636626463),(827,59380205314133),(829,9298230999067840258243),(831,118761551593629),(833,9298140916629932441796),(837,11275534393),(839,846777896559509652),(841,16912449599),(845,13209012797536503578694),(847,1720444882952609847),(849,195720318378052),(851,25636626526),(855,11544125607),(871,195724143730791),(942,1153060608599883932),(943,11275280441),(945,9482765994898857951380),(946,1071986469458452675),(947,23623090207),(948,210015244476475),(949,15705358435),(950,14462598659850004201478),(952,2089281327771555914135819929124868),(953,1720444884026351671),(954,1117021355012210744),(957,495455339551670359),(958,3137657),(959,3383607),(960,1396148323836420118),(962,139654890045498),(964,14351864145614343290884),(966,139103053717676),(969,11437445230550160171049),(970,1121522765482229913),(971,3481957),(973,3481959),(974,208924255961213),(975,2089303614319446410256819423412228),(976,66527030706212),(977,1076488969238724799),(978,195726290993188),(979,140754468577483),(983,199018987479082),(984,13356577745122995585098),(985,1121518367436087446),(986,1769969080590188548),(987,1121517267924459668),(988,9298217480572712231082),(989,195720318345252),(990,195719647109156),(991,193141617527008043445176549380),(992,3383655),(993,186923084324869),(997,3088713),(999,1612349146651181135),(1001,846777891592773714),(1003,3383679),(1004,3137913),(1005,8121049124),(1007,3416405),(1008,8523669591),(1016,210015244476478),(1017,210021687222334),(1018,1153058408234655928),(1019,1121523864994226360),(1021,3416445),(1022,990910679573176515),(1024,25502392379),(1026,991257),(1027,68726054076475),(1028,195721459195940),(1030,153941828894725),(1031,210015244378174),(1032,196819494387719),(1033,391845606865575961),(1034,195720318345284),(1035,572017633063821367),(1036,3514649),(1037,25502392380),(1038,3416421),(1041,8120942648),(1042,46733807845396),(1047,210015244443710),(1048,196821105041446),(1049,196819494158374),(1050,196819964190790),(1053,140754602934383),(1054,1720491614411800660),(1056,1261038683667202056),(1057,3113085),(1059,196819762864215),(1063,8523395679381676605592),(1065,162730472669209),(1066,193519885541399),(1067,66526561099832),(1068,2793566),(1069,3383639),(1070,3449175),(1071,22817759317),(1073,210015244443703),(1075,572025879535648827),(1076,2883601),(1081,15436439719),(1083,1720444882482847799),(1084,945879890288338208386951086135),(1085,3481929),(1086,3448953),(1087,69827109306430),(1089,175926021652497),(1090,25569050632),(1091,9372067505057135509588),(1093,1720444884026638395),(1094,1153058408234295449),(1095,69825297309755),(1097,207263646760980),(1098,25502392427),(1100,1540287703718486098),(1103,195720318304341),(1104,1024121),(1106,14315015698961427202052),(1108,14351958748145626693636),(1111,23623090201),(1112,22817710100),(1113,195720251088973),(1115,1612349146650828835),(1116,1441182670775517215),(1117,2883609),(1120,27985420396),(1121,1441185969377484837),(1122,8120918101),(1123,1396148323836420134),(1124,3088409),(1125,1589840494832894011),(1126,2883613),(1127,544994935116857380),(1128,1751954682080706564),(1133,140754200363177),(1134,140754602025055),(1135,1139532766214004938),(1136,210015244607582),(1138,23623065687),(1139,186922815889476),(1141,1477325817876119576),(1148,59380540809298),(1150,23019110432),(1152,59380809392215),(1153,1333096278779019272),(1155,3449191),(1156,1053934681982845022),(1157,127558852665547),(1158,13208364209366475661353),(1159,8120631321),(1160,3375198),(1161,3137630),(1162,8523669598),(1163,2891897),(1167,12819218583),(1170,69827109437531),(1171,140754200223897),(1172,196819762864198),(1176,1144052860529082552),(1178,180335343747089),(1179,68726389440559),(1180,3137905),(1182,8389599288),(1184,24698019948),(1187,1135035763185934460),(1189,8389509228),(1190,126941897027968527096659972),(1191,1441182670775509024),(1194,3440734),(1196,990910129816936596),(1197,33249260510085932840009798),(1198,4058747620860099223634),(1199,2695489),(1200,196819964190807),(1201,210015244632123),(1202,180326819881028),(1203,3481969),(1205,3022873),(1209,28522168428),(1210,1153061708111864030),(1212,9298194909239939096661),(1213,572025879401316411),(1217,24696963149),(1218,15906717853),(1219,11585127268431583174682),(1221,196819964190758),(1225,118761685827679),(1226,1148547113099706558),(1227,84023517559932823028293650),(1228,127558851878983),(1229,128657088421972),(1230,24763940896),(1232,1540282755714834502),(1233,4686036004053235204121),(1234,1024085),(1235,140754602672223),(1236,11437553315291882373142),(1237,210022425419870),(1239,210015244501051),(1241,13577857607017073451032),(1242,16980213949),(1243,130857655943342),(1248,139652608213087),(1249,119861129764959),(1250,1540282755714834454),(1251,981902380738797652),(1252,126458199302230),(1253,126458065084500),(1254,186922681647181),(1256,4685914399168258334775),(1257,3456766605433942619774236396733917710283571206),(1261,23623090193),(1263,11437553315291949621270),(1265,3137857),(1270,24696963113),(1271,15121652085187000624538223610226065412),(1272,1441218405373280297),(1275,1153058409375523029),(1278,14647124667723489001476),(1282,1720444883825025079),(1284,180324470693913),(1285,11438017271273236381752),(1286,23623090205),(1287,4612172441276031369264),(1290,136355146301539),(1291,1333096278779002897),(1294,180325611782152),(1296,23623360591),(1299,1121515618521759768),(1301,1153058408100200601),(1302,1035944471051493460),(1303,27985420347),(1304,130304477339796),(1305,6369374852115496924540640952549399),(1308,139654889193593),(1309,2686983),(1310,120960977551519),(1311,12765570287405265018909),(1312,140754468823259),(1313,24696963117),(1314,1747420847360221218),(1315,1540282755446382662),(1316,2809863),(1317,423386198426435591),(1318,391858252256149526),(1319,202317522116677),(1321,2892097),(1323,208924122464342),(1324,1663173),(1325,1441185969377509401),(1326,1441185968840581145),(1327,127558852591784),(1329,8389492830),(1332,210015244607550),(1334,23891632213),(1335,24696963089),(1339,1720503715952058462),(1341,1441185969646010415),(1342,24697085969),(1343,1342130966160039973),(1344,1558297154224300058),(1345,22012264465),(1347,66527634686008),(1349,10403119255),(1350,1148544913002586302),(1351,1121518367436087494),(1354,15704367158),(1355,23891640325),(1356,10773362440047520178213),(1357,1053958869560975444),(1359,31133455808773400576704534),(1366,25636626511),(1367,3514393),(1375,103366442254373),(1378,188022595969046),(1379,1720444883825385534),(1380,207266465407038),(1381,66526561083460),(1382,188023401308247),(1384,188022595969094),(1385,1148547113099509926),(1386,8120975442),(1387,120960574849213),(1389,8121049170),(1390,1720444884026613847),(1391,8121049156),(1392,15906414786),(1393,1396254431271911462),(1397,140754468823260),(1398,14130777950603501297690),(1399,1121517267924459716),(1400,136904701575337),(1401,14351972229807048187922),(1402,120960776315033),(1404,136904835907769),(1405,60480388087893),(1406,25703464985),(1408,8389410884),(1412,128650981490745),(1413,1117023564975358137),(1414,1058467972988494019),(1416,69824827285529),(1420,210563859537958),(1421,25234964534),(1423,69826169618494),(1426,1139541563380416668),(1428,7382851669),(1432,118211795779737),(1433,27985281109),(1434,193529751208042),(1437,175926021529625),(1438,68726724976688),(1439,140754468831445),(1440,572008835561537568),(1441,1585395721896280158),(1443,1071983719337189542),(1444,15503909063),(1445,12819169447),(1446,846777896626626708),(1448,120960709206169),(1449,1531343734435389508),(1452,1603410124566347844),(1453,1144050659156230239),(1455,954855490180595796),(1456,1144052858179518559),(1457,128653061865505),(1462,238048428498969),(1464,1720501515855061054),(1466,25234178169),(1467,16913350765),(1470,16913113277),(1475,1603421121025130564),(1476,138554169589859),(1477,8389484629),(1481,1144052860462088312),(1483,1135024768069632083),(1490,128651384143935),(1491,138546988941375),(1493,6912925781),(1497,1148544911861473449),(1500,139652204838981),(1503,210022156984414),(1504,129758144315567),(1507,116553870204987),(1508,103371644043211575629873234),(1511,131407344877759),(1520,126450682814523),(1522,990912329042010314)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474937 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc041d288950849 0x1c22180c27f000e 0x9fc003830105aa 0x1bac25685f085ab) (w 0xdf416a87110c0a 0x9fc003827b08b6 0x7c447242d583aa 0xadc1a787268603)) (q (w 0x1c0ea82d50602 0x1cba180c18104fe 0x1d14112830d0a7a 0xdf400382d50602) (w 0x116c09c827b04fe 0xaac1a787248273 0xdf40ea81390e76 0x116c0c0827b04fe))) (q (q (w 0x1d540c0cb290273 0x2704187826c83ab 0x784376427b8e7a 0x1c0413d8443060e) (w 0x1bb44b589ec83c3 0x1cf44e0826c84f7 0x7860f081f30236 0x7cc380844304f5)) (q (w 0x2c09c81e10b26 0x4e4068827a83c3 0x78420c80370e02 0x27044ae41e18e62) (w 0x48403a873d0b26 0x4e4005875507d6 0x48639881e10e9e 0x1d5409088950eb5)))) (q (q (q (w 0x211c3a741e183aa 0x12dc033426d8e7a 0x1d6c0ea812084f7 0x189c483826d04f6) (w 0x1d6a090c75503c2 0x29b439880751296 0x1d5409c843d0242 0x4860f08627013a)) (q (w 0x4e409086070e01 0x78431489670eaa 0x2a410b835e8243 0xa9c1a28095018a) (w 0x150c2e6869b057e 0x16542cf887b0f82 0xd9401882ad059a 0x1c0437687130426))) (q (q (w 0x66e0cd8a8e818b 0x2102062c0c50b85 0x1edc2cf80950a86 0x1bb414882f90596) (w 0x221442141d5855a 0x75457783990eb6 0x1c4c1098031055a 0x66c06287010dda)) (q (w 0x86406340c586ca 0xc1414b419b827a 0x27b404481cb029a 0x44c48188531676) (w 0x53c09b819b0192 0x150c2b184f50bf2 0x167c2f2881d0fbe 0x2ee40bc8a090b2e))))) (q (q (q (q (w 0xc436a86710d4a 0x1bb410c813d0e62 0x1d3a044c0c50e02 0x36c2238079011a) (w 0x1f7c4b385c913da 0x1b5433886a50b62 0x132062c2810e02 0x3141978129039a)) (q (w 0x316090832b1772 0x3640e681290bdd 0x32619580c51772 0x189c25e82370fa5) (w 0x4a442f8519044a 0x1d3c02683e30e8e 0x3143ad80890192 0x4bc39840c58656))) (q (q (w 0x22601b8089018a 0x17243c088550a25 0x16c43ef877f10f6 0x2ee400188e70b56) (w 0x1c4c39e8701041a 0x31618787310112 0x31404480e50e79 0x210c08b86268113)) (q (w 0x3261d08842818b 0xd0c1a28043054d 0x3661f486028087 0x2b6a072c3ab0ecd) (w 0x22ec37685990b26 0x96c3aa843d01b6 0x15ac30b89670206 0x1d64278849b0c32)))) (q (q (q (w 0x2b2c520874681b7 0x36c3988bb9170e 0x1d6424d8611103a 0x36e3ac8a3909e2) (w 0xb12081c3a707b1 0x116c1f0849104de 0xab420a841102ae 0x259c43d85c90a26)) (q (w 0x16ac2d887df0efe 0x33439e8bb911ce 0x106439187310e26 0x44e0038089009a) (w 0x404277808d06dd 0x13407987310112 0x44e08980070112 0xf5a08bc4e30e45))) (q (q (w 0x1c4c0448117110e 0xe44376875b0656 0x44c16380070226 0x4be14182848227) (w 0x1bb209bc3af0d79 0x28f4036414d9176 0x11ec035806d85c6 0x44c02684190242)) (q (w 0x23943a3414f8112 0x5341b4873d029e 0x53c5dc8b52829b 0x172c28c873106d2) (w 0x134094414f829a 0x2ee4398808d065e 0x2343ce875a811b 0x14643fd814f06de)))))) (q (q (q (q (q (w 0x2360a685cb0b92 0x221c3ad81170e25 0x2341b586ed0656 0xd1c40e87a4822f) (w 0x18b40a580950ada 0x1bb438981870186 0x44c39180890446 0xcac443874f07c6)) (q (w 0x96c253836b006a 0x30e04681170242 0x45e3a389c1071d 0xcac44383650186) (w 0xdac376813d0e9e 0x44c03640c3811a 0x48415780cb00d6 0x1064046836b06ca))) (q (q (w 0x1bb2036c0890186 0x4a425d408d87aa 0x224578804d1772 0x30e376873100da) (w 0x30c113806d0c91 0xa0420640c38112 0x1d3c5dc885f11f2 0x3cc3a381290186)) (q (w 0x1b4044816d0e62 0x172445d808c8187 0x1d6c222806d1182 0x23604480c300ea) (w 0xfe42ee859d12c9 0x1b408983410522 0xf8c046873d0186 0x13643ad84450e9e)))) (q (q (q (w 0x23439e875b088a 0x11a423385da8197 0x256c09a813d0b7a 0x164c4e08117159a) (w 0xad435286d50e8e 0x29645f240f38e7a 0x32c079811305da 0x1b4044816d07c6)) (q (w 0x2bc4046874f0186 0xd82036c08900da 0xafc20b835d0256 0x12640b684208113) (w 0x1f41248270811b 0x8dc2cf84f500fe 0x129c59f87b88187 0xd1c1a2842d085e))) (q (q (w 0x187c35c8417051e 0xb3414882a1055a 0x7dc35a80c31506 0x30e358807b00d6) (w 0x2b4c036845b102d 0xb341fb82ad082e 0x32e35a807b1506 0x96c21d8b330d71)) (q (w 0x22409b40f38992 0x13b425389db00da 0x17e453e86d101e6 0x165c43d85e50b9a) (w 0x1ac4061806b0196 0x30e04686cd142e 0xab420b845b14dd 0x15742ce85f9059a))))) (q (q (q (q (w 0x30e03d80c30ac2 0x29bc4ed84d100d9 0x1f412d84ed04f2 0x16cc36840cb80fe) (w 0x2a0c15086b90196 0x16742b585870bf2 0x5dc2b0855f0aba 0x1fc03d80c302ae)) (q (w 0x1ac2046c08d0d9a 0x23604680c3841a 0x1a6537806902ed 0x127430b89670abe) (w 0x23403f807b0436 0xf7452988828197 0x13b403683a9049a 0x3ce35a807d0992))) (q (q (w 0x13d413c82490d61 0x3cc21d84930c02 0x3ce35a807f00fa 0x161c2ae896700d1) (w 0x23403f807b0b0a 0x8dc07982fe80d3 0x1a413c80e7049a 0x1b3403f807d0d6a)) (q (w 0x1ad2034c0c30196 0x124c2fb87fb1002 0x1b4403dc07f088a 0xc64449406980d2) (w 0x173c2c2408d8936 0x1fc03e824904f2 0x32e35886b50186 0x924537862f04f1)))) (q (q (q (w 0x1b3409c807f00fa 0x1a435a86b10196 0x111418940698186 0xf8c48686b08187) (w 0x119453785f9120e 0xe401e80690cc2 0x15c02c803b00b6 0x17fc2b588688073)) (q (w 0x13b412d405794de 0x1b5402b813900b3 0x16e03d86d10072 0x10ec28587a70861) (w 0x17641d1805b0c1a 0x1f402b845b0272 0x1b54276800700fe 0xe603d86d10072))) (q (q (w 0xe601c80cb0d99 0xbfa02bc91710d1 0x236a02dc3a5075e 0x1b5403d86d109da) (w 0x1ab402b86cd0832 0x2c4435840698072 0x46c0f986a90d7a 0x1ab402b86cd0832)) (q (w 0x1ee03484cf0072 0x32e03e805b1681 0x83c541895f04f1 0x137c35886a90542) (w 0x1ad412680cb0d7a 0x1fc03e807b0d72 0xe435680570d9a 0x47c42f406980d2))))))) (q (q (q (q (q (q (w 0xa8401d803d0072 0x1b3435c804d0d82 0x1b4201dc06900ae 0x1fc01d80750186) (w 0x15c36680390d5a 0x172c2f289348073 0xe435e805b13b6 0x14c357403980d2)) (q (w 0x26dc17082e50866 0x11dc2098411000e 0xb6201dc419055e 0xf8c54f403d8b4a) (w 0xc7c0118021004a 0x1a941d7835880af 0x14ac02b8691000e 0x8401288330bce))) (q (q (w 0x940ee40578046 0x210a02dc69d0046 0x9427686a1010e 0x258c34240698046) (w 0x1194418879b0c6e 0x16c03486a50046 0x126c3e58a3a80d3 0x7c109890280f7)) (q (w 0x249c33c85630046 0x1a402b868d00b6 0x20442f4867d0d02 0x1fd450e868880fb) (w 0x7c012807d0446 0x15c346805b00d2 0xf8c40885e70b3a 0x16e222833e80af)))) (q (q (q (w 0x150c063820f0d01 0x19e409e8a3b0b3e 0x81a034c01f0042 0x19f410689030ab6) (w 0x8403484df0d02 0x15c34a8023003e 0xe945248352803f 0x940038691063e)) (q (w 0x8e00f868d0042 0x8401283af1495 0x7c34680230d4a 0x7c03d869c803f) (w 0x8d40778114803f 0x68c2134021845e 0x15a42d38987046a 0x274c0318091011e))) (q (q (w 0x277c32b8265060a 0x15e43b9869f04ba 0x5a2011c039003e 0x1ac20b830b02f6) (w 0x15e4838960804b 0x1e7a034c0390ee1 0xe4452407b8072 0x1fe01c851a80fb)) (q (w 0x1412020c0390081 0xe403140878072 0xe428e4063803e 0x7c29140c3803e) (w 0xe429340c78072 0xe43b640cb803e 0x7c3c440e7803e 0x3ce00f84fc81df))))) (q (q (q (q (w 0x44e00f803913dd 0x1208ac01f038d 0x7c2814005803e 0x7c01c89d2822f) (w 0x4a600f87b48243 0x2342095c01f13f9 0x7c12c4137803e 0xe43df414d8072)) (q (w 0x7c4a6414f803e 0x7c45441778072 0x66e00f81da82f7 0x9da0e3c0390a41) (w 0x11d20e5c039003e 0x43a0eac039003e 0xa52087c039003e 0xe409141db8072))) (q (q (w 0xe400f864a8247 0xe400f82d283bb 0x7c01c806483c3 0xe400f807880cb) (w 0x7c01c817280f3 0xe6063807c803f 0x1ef41fc81a9038d 0x1dfc3c941738542)) (q (w 0x71e45d86e08353 0x1f20fbc4810e69 0x1f609d813515e6 0x2d6c1d280070e85) (w 0x11a429c42138e72 0x4e422f8750842f 0x86e09a814e8433 0xe8c1d488df0e85)))) (q (q (q (w 0x9b609180e684b3 0x5c4004826909d1 0x1bbc0dc817882e3 0x143424642698db6) (w 0x13340df878c84df 0x8861108b4c837f 0x882138c0530759 0x9de051878d098a)) (q (w 0x9ee09d813503c1 0x13b40b887a30afd 0x17ec24641718622 0x1232141c41f04ff) (w 0xa56513828592d6 0x78214bc29b0561 0x22620c7c191031e 0x9742ef419191fa))) (q (q (w 0x97625b828a83c3 0x137214dcb1909a9 0x1fc11b8709029a 0xacc223844903fa) (w 0x20540a580950132 0xa843de88b10a26 0x197404e85190bca 0x25541f180030446)) (q (w 0x584384414d8e7e 0x27448381731316 0x2bec2e58099088e 0x197409e88bb104a) (w 0x116c150873f07c6 0x9743a2816d0bb2 0x1b20a6c14d0746 0xc39f814d08de)))))) (q (q (q (q (q (w 0x1f5c22381ca829b 0x17242e3809909ee 0x4f415088bb104a 0x404276806d0133) (w 0x1d14001865d029a 0x2eac399414d84ba 0x1b8c2fe888d0e7e 0xab44c94173829a)) (q (w 0x5dc2f28513122a 0x1ccc57d8369088e 0x19741f18bab08ca 0x2d4c4e0885882ef) (w 0x1b40bb873f09be 0x1b8c150817309da 0x1dea0a6c28b029a 0xf8c2228a6311ba))) (q (q (w 0x1dea0b9c7e100da 0x96c3a08139087a 0x1cfc1f181730e8a 0x88c3fa824f0e66) (w 0x62a0b9c14d0e4e 0x2140f2881d0d9e 0x1b8c01a813d0a1e 0x1114111836b094e)) (q (w 0x1f8403684ed0e8a 0x5de0b9814d0e4e 0x113440d823f00fd 0x2140f4881d0ff6) (w 0x1fe222813d0a1e 0x5fc0fe80a10361 0x1fc37180d10146 0x116c0328177096a)))) (q (q (q (w 0x6243bd83b10e82 0x13b43a2844514c6 0xf8c15a87e100da 0x1c9c0b982230cba) (w 0x1fec1e14065829a 0x4f427780850076 0x1cfc08d86e302e6 0x12dc0a6872700ca)) (q (w 0x1b44e0855680cb 0x1943a284ed0006 0x7f2032c73302e6 0x5fc17c839f020e) (w 0x34459880a302fa 0x1d140f888bb0dc6 0x88c03280750fee 0xe7a032c14d0e4e))) (q (q (w 0x1fe1b28aef0cfe 0x2bba042c2a915dd 0x2664523410785b6 0x46e3eb885b09b6) (w 0x1b8c03283810ded 0x21ec2dd8878829b 0x16ac2d887d70efe 0x1940f082a1065e)) (q (w 0x834384806d0006 0x5ce38480650dee 0x2d241ae83a30aad 0x8340a681e106d2) (w 0x1bdc001817302aa 0x1b4384832b00ca 0x19d44f188b8829b 0x218c15c873282e7))))) (q (q (q (q (w 0x16142c0856f0fae 0x5de03286f7041a 0x62659d830f0dc5 0x94c0a6872702ee) (w 0x1c24032806d0dee 0x5de23580e6829b 0x62e22281eb141d 0x17dc3fd88010005)) (q (w 0x1bdc0f584450926 0x26140af41b180ca 0x185438441cb8992 0x1e9c30e873f0006) (w 0x6c43a284ed0a16 0x19437b81eb029a 0x113c4da41e1846e 0x7860d8874503c2))) (q (q (w 0x1ccc2b7854b0a49 0x1b8c52e88130b0a 0xc38482250492 0x57c22881050d1e) (w 0x13b40f084c90996 0x7ac0a681b10e8a 0x13b412d80650dee 0x57e0a681b10e8a)) (q (w 0x13d438482490311 0x10f40f5848f0c02 0x19437b81390006 0x57c1ab815f0e82) (w 0x1424335406580ca 0xe8c41d844502bf 0x7ac59e41898006 0xc04984190dea)))) (q (q (q (w 0x1b41d789c10746 0x192049c189088a 0xebc1d2806d000e 0x10e20d8c7370313) (w 0x62404984b711b6 0x1b842fe86f483c3 0x12c410589a30316 0x1c036824d047a)) (q (w 0x62400184450126 0x25d44e0409383c2 0xe8c0d881e10126 0x15f41bc80488127) (w 0x193a024c23d07ca 0x1240dc4117822e 0x108c09c8003088a 0x62e00380650126))) (q (q (w 0x4e4001844510cd 0x24e03680930846 0x1cd20f0c1890de9 0x62c04941f18312) (w 0x189c1bb85288127 0x13ba0c5c66b0afa 0x24e04984b7000e 0x4e422080490005)) (q (w 0x27040dc803b0362 0x2a62024c09300ca 0x80a0d8c4090896 0x2a640008209132e) (w 0x694249420982a2 0x116c27582470412 0xf8c0b683a30362 0x189c483856f018a)))))))) (q (q (q (q (q (q (q (w 0x85c065854f0a6a 0x12dc52b862912ce 0x2704222804903e2 0x24c03283a70756) (w 0x24c03283a50372 0x12402d81e08093 0x24e1e085ca80b7 0xab45698b4b1329)) (q (w 0x21ec53682c90ea6 0xf4415085b10f2e 0x5b404983d90746 0x1d4a062c72f000e) (w 0x31437f803b0302 0x342062c2b70e5e 0x16f443d82cd005e 0x19439d83d3159a))) (q (q (w 0xbe062874d000e 0x4b400480b90f65 0x9142188bc108fa 0x1fc577805305ea) (w 0xa5c2f04053800e 0xbc029c05305b6 0x634547402f818a 0xf740e0827a8173)) (q (w 0x68405c83a3025a 0x15ac3d887af0f76 0x17fc04e89070bda 0x2ddc24685f90bee) (w 0x4e400380650cda 0x3143a6802f0ea6 0xf4c18f895a8173 0xfac05c86050e76)))) (q (q (q (w 0x19401787530272 0xbe062874d000e 0x111c4b389ed023d 0xa8447c82810b62) (w 0xbc397831907a2 0x3143a6800700ca 0x111c2e480788173 0xf4447c82810fbe)) (q (w 0xbc39783190172 0x19433680c50e9a 0x55c177402f800e 0x21ec16682ad15a6) (w 0xec37f80310abe 0x1e62e686428063 0xc601786eb0062 0x2ddc4b9802f00f1))) (q (q (w 0xc63a680310272 0x1e630281910e75 0x1c03fc2db00fd 0x10c205cc13908b6) (w 0x91405c80c585ea 0x116c003810704e2 0x24c32140b98272 0x31403f40938e5e)) (q (w 0x2ddc21d8007020e 0xa1c138819880ff 0x4b414b8a8f15de 0x1fc23e847f0012) (w 0x26003843b16ee 0x100c37580b9050a 0x1c01780930062 0x1cec18f807880ff))))) (q (q (q (q (w 0x1c03284ad00fe 0x5a2017c031005e 0xe741ec403183b2 0xbc27781d680f3) (w 0xbc1c9407f861e 0xbc0ae409380fe 0x24c1b2807f0173 0x11b40ad852e80ff)) (q (w 0xa841fd875a8127 0x1fc026814d0e5e 0x1e2083c711005e 0x1fc39783750026) (w 0x244c43b4013805e 0x1cec3ad8b6100f3 0x5b400e81cd023f 0x7603f8003005e))) (q (q (w 0x2e5c0a6c1cd128d 0x1d6c0098745003a 0x41c388807f005e 0x35437f401382da) (w 0x4e05c81070026 0x10645d3811b1221 0x1fc39d872f0eb6 0x4c017836916c2)) (q (w 0xda439d8b6112f2 0x4c03f872f005e 0x2e60178372803b 0x7600e807f009a) (w 0x7600e802f00cd 0xdbc05c814d0099 0x74009802f0eb6 0x47c001401d80fe)))) (q (q (q (w 0x1c44009801d06d2 0x73c0734013805e 0x3fc0a1401d80ee 0x1b7c2d480f8805f) (w 0x1de2df835a80cf 0x13240c983f10a01 0x1b402084ed01e6 0xa4c14e80970df6)) (q (w 0xcc43e189ed0a2a 0x17b44b387d7065e 0x8dc11c823b0a32 0x172c2e485cd0b8e) (w 0x92418c88bb09ba 0x3340e6407f8272 0x22c07680e2812f 0x2e60f786d88117))) (q (q (w 0x4600a80110669 0xf6a00ac90b01a5 0x18642b5860f0fae 0x1d342768926819b) (w 0xbca069c729134a 0x1cfc39480d303e2 0xcc13a40d3800e 0x13d4307877f04a2)) (q (w 0x151c04540338c36 0x89c01d89308117 0x239437786db144e 0x259c2b5821f1176) (w 0x252c314862b0272 0x269438284b71086 0xadc38240d5888a 0x40437740e3934a)))))) (q (q (q (q (q (w 0x13bc07186db04ce 0x12dc06a8065000e 0x14c36d40d5888a 0x15ac56688bb0e0e) (w 0x189c315813910ba 0x1c38488431296 0x111406a870b03a6 0x3564d28705096e)) (q (w 0x1c2c02682c31229 0x6e42ab40e38e26 0x2c38180970e26 0x1c144d2871109da) (w 0x1c2416182f2812f 0x1c442768713012e 0x13b40718705134a 0x25e38289a50e22))) (q (q (w 0x1c1c29e821500c9 0xda438289a50e22 0x25e11280970966 0x2d404b40e383c6) (w 0xa445808710816b 0xf8c57a834504ee 0x12a41b586490e16 0x25c05180e3016a)) (q (w 0x1b6a04bc097061e 0x13438480970a8a 0x16dc38540b58e0a 0x2d403a87070372) (w 0x2efa071c0970db6 0x166c003871315fa 0x1b6c03a81b901c6 0x1c4205ac0b5012e)))) (q (q (q (w 0x2d605a80e381aa 0x1b6c32680990e05 0x10640f98705012e 0x1c1204cc4cf016a) (w 0x4e438680751652 0x2d404c87130076 0x13b418a409981c6 0x26438381b90202)) (q (w 0x2d406a8711027a 0x1c4a04cc0970db6 0xf141c0870d0bd6 0x25c36d8269016b) (w 0x35438880990dde 0xe8c05d835e81ab 0x1b6c134817906ca 0x1c1404c86ef012e))) (q (q (w 0x25c13440d581aa 0x265418340e38132 0x162454a83a31676 0x9ac557826702f2) (w 0x38c06a80970db6 0x1c4206ac0990dde 0x35438289a5016a 0x1bbc04b86db01c6)) (q (w 0xf1c36d40b58132 0x1c2c04c86ef012e 0x26658d8097816a 0x2d604b887d0e1d) (w 0x2d42e588e50e0d 0x26205ac0070e12 0x2661b381b90c26 0x1c3c04c88050db5))))) (q (q (q (q (w 0xfd43014099812e 0x38e283820281ab 0xcdc04a8abf0659 0x1ff40354095865e) (w 0x3fe1488a8681db 0x277c31e80ab00d1 0x1534023815080d3 0x230c071809101de)) (q (w 0x4bc38c82490f02 0x207432e88cf07f2 0x186c27a860f0efe 0x1d0c24e86110b4e) (w 0x28340ed40ab80ca 0xca2083c17b0696 0x1ac13e8107000a 0x18642b5832b028a))) (q (q (w 0x1dfc3c08091118e 0x3ba083c49d0c1e 0x1f40ed82350292 0xf8422384490276) (w 0x24408383fd025e 0x207412488c70f02 0x15ac307877f0af2 0x127430885a70c32)) (q (w 0x1d0c32e80ab0e32 0x1c22048c70900ca 0x1d0c04880ab8422 0x1d8c30e409180ca) (w 0xc0c14682890146 0x8140ab8b4715a6 0x183c124877f0406 0x844251806b0e32)))) (q (q (q (w 0x1cfc3a0870904b6 0x2441f183e50c16 0x24603287430e8e 0x1fec04888430e89) (w 0x1943a1849b0c22 0x69c0d583fe8123 0xc7404d8531010e 0x20741978337092a)) (q (w 0x30432e82a10fbe 0x1943a1849f0c22 0x22c2043c0910e4e 0x18443ef872701ea) (w 0x1254223889e8137 0x207404d8087139a 0x1d0c24f86110fbe 0x2ac048872700ca))) (q (q (w 0x1d0a043c0650e86 0x1d0a04dc0650156 0x144207ac06515aa 0x3cc05b8207028a) (w 0xcc22480410a6a 0x1943a1865d0e12 0xc74307877f0182 0x3d4466831b062e)) (q (w 0x126c30c856b0136 0x1c9c04380650e86 0x12541f940338122 0x1c9c24d86110066) (w 0x111c03287430122 0x434459807c8067 0x38c09d808f033e 0x9d41398231045e))))))) (q (q (q (q (q (q (w 0x1c2410882490f02 0x18442bc881d0cba 0x186c27a860f0efe 0x1943a180330936) (w 0x1c6404380910e4e 0xcc40286e28067 0x482019c0650e86 0x640780230002)) (q (w 0x1dfc06686110e12 0x1f5c126882f12c6 0x1943a1849f0c1e 0x18642b588bb0066) (w 0x2ac0328743093e 0x8e38c80650e86 0x14e2019c15715a5 0x296c05b404188c6))) (q (q (w 0x15540b2805d038a 0x80c3c081150a66 0x1dfc27a831f064e 0x183c30d83ef0b4e) (w 0x1b43ac405d8c22 0x1f6001871e80cb 0x21e09a825704e9 0x2f22047c5290af5)) (q (w 0xbcc392409182aa 0x2ae4f686f48137 0x31205bc36502dd 0x3061a0868305fa) (w 0xd0c1a282a5073d 0x33608780e6818b 0xf9421e89730a3d 0x9fa07ac1390dce)))) (q (q (q (w 0x1cdc1738107887a 0xa9c14485c2821b 0x2de1b280b7068a 0x43e222805b14c5) (w 0x46e009811586ca 0x47e18882df02e1 0x14c090c1f5016d 0xd9420e80fd0fee)) (q (w 0x4c21f815e81fb 0x1cdc0018139023e 0x2ddc0af8002828b 0xcca0a6c0130272) (w 0x5141b2814d00ea 0x14e03a8052828b 0x4141cf82f50331 0x21413880b7048a))) (q (q (w 0x1c07e807500a6 0x43c02c801280a7 0x8a02cc14500a6 0xb043eb804d0a2a) (w 0x1e5437240858b02 0x2f840f5808514ba 0x1be404b820d0006 0x297422186e4810b)) (q (w 0x121c2ec40fd83d6 0x110c009845b0dca 0x1fec4b388010216 0x107407e85830b0e) (w 0x12645f0808500ca 0x201a042c6f90006 0x544db40fd87c6 0x70a082c45b09fe))))) (q (q (q (q (w 0x224035414580ea 0x1a2c3c0408986ca 0x17042ba8003012e 0x4a0a8c023158a) (w 0x2b7403284ed112a 0x54408081391686 0x21743fd85cb0c6a 0x62424c8ac50b72)) (q (w 0x2bc07a41518046 0x544011831f012e 0x32403640af856e 0x2e2064c0130312) (w 0x1a2c040c8430102 0xadc00980c90076 0x2e604b80af0006 0x96c276807900d9))) (q (q (w 0x2bc0c480030172 0x155c0014079812e 0x2be003806d0312 0x223c036407980f2) (w 0x2e60c4800309da 0xc02f855700d9 0x17da064c0b90312 0x1cac4f683e50b4e)) (q (w 0x32409c853d0de6 0x1e405781550046 0x2e61a480b90bfa 0xf642e585190459) (w 0x6241b78af116be 0xd2403c80b9015e 0x4c14c880080f3 0xc057802300f2)))) (q (q (q (w 0xc5e383c880f3 0xa057c013134a 0x4c34580970102 0x188a05cc4430103) (w 0x110c05c82230fee 0x2e600989a50006 0x32605c84190101 0x324068844500c1)) (q (w 0x106401b8013134a 0x28bc2e440618172 0x1c9402d82b705ce 0xc00989a500c2) (w 0x1a7c04b406180f2 0xb9c05cc5c70fae 0xc8c0dd40c98006 0xadc06483a31386))) (q (q (w 0x404276806d00f2 0x146404a40c980c2 0x131431a8095813a 0x1ac0828b0d12c6) (w 0x88c00183a31386 0x106408084ed00da 0x4c41508557055e 0x404276806d0006)) (q (w 0x1e4064872500c2 0x253c136858a8193 0x214a07ac20f027a 0x151c2b2802114fe) (w 0x277c534880f01ce 0x15742b785790fae 0x15c42c285830b02 0x24c0f581731676)))))) (q (q (q (q (q (w 0xc04b820d049a 0x2561508094820b 0x2542c285f903b9 0xfec0118029136a) (w 0x116c09c846b0542 0x89415b87250456 0x83404981050dc2 0x32437a8659012e)) (q (w 0xc03c824d00c2 0x10ac0c784288053 0x1cdc59487248127 0x13b402f813900f2) (w 0x18424c802900ca 0x18041248b6c812b 0xadc37080ab012e 0x13b402f8139012a))) (q (q (w 0x32437a802900ca 0x18403c80030932 0xadc09087f48053 0x10f4484405f8052) (w 0x1f5c4d54079891a 0x8c1d480790bea 0xa403a82b70016 0x18402f84ed00da)) (q (w 0x74420785c480bf 0xd9415b805f0112 0x17e014806100ea 0x2261e783a916bd) (w 0x734011854b00da 0x232c1ec40958052 0x2ae276806d0752 0xc0e68023012a)))) (q (q (q (w 0x326014806100be 0x15ac4d480a906d9 0xafc31a86390ade 0x6d4035877302ae) (w 0xec157809700da 0xc06482230832 0x40201dc029006a 0x2c01180030156)) (q (w 0x1e2055c0610076 0x9341d484db1272 0x8c00184ed00da 0x133c04440798016) (w 0x137436f40898052 0x1fc59486e68193 0x32400580230006 0x72c04b8247046e))) (q (q (w 0x1e404480650912 0xec00580230156 0x17c01480610932 0x2c05f80228077) (w 0x38409b81da80f3 0x2a044e88011147e 0x1bca008c3a90632 0x73401180110456)) (q (w 0x259c2b5848d00f2 0x18dc31c85190b1a 0x1b43b986350c66 0x249c26f84ed012e) (w 0x184001805f0076 0x73400540118052 0xd945a481d08077 0x15ac22a838280bf))))) (q (q (q (q (w 0xea400184d30c72 0x2e41ec40898046 0x8c001806d0752 0x17c20c803b0157) (w 0x184014801103be 0x4e402f809509da 0xa400881df0832 0x2d1c035403b80c2)) (q (w 0x27c12140318062 0x8940188b25009e 0x4e40ef84190076 0x184014801108b6) (w 0x1012014c7950023 0x1b41878b71009a 0xa618380110052 0x26941b4836b0121))) (q (q (w 0xea411280131262 0x1b4008837b0046 0x75c13b817c8063 0x13e17989ca8077) (w 0x44c002803d06fd 0x2cc45b84711306 0xc642d6865508ca 0x13c4e88325064e)) (q (w 0x16344b380310076 0x18cc31b885d120e 0xea404b86a70c6a 0x44014837b0046) (w 0x16001806d0846 0x8d2014c13b0435 0x91c2b280dd14fe 0xeac27580e7029e)))) (q (q (q (w 0x124c01483dd0746 0x1114226845b08ce 0x272c40489370bae 0x2744b385770ad6) (w 0x189c31486210c56 0x1ca432a823d1002 0x8c0088013134a 0x1212018c003000e)) (q (w 0x26a01ec729138e 0x4401180d30056 0xc42768927000e 0x125a015c423000a) (w 0xf401581891392 0xc4276892702aa 0x1400384230022 0x7f45be80428057))) (q (q (w 0x13b401b817f0063 0xc341b580a31456 0x894002802b01a2 0xae04185e0800b) (w 0x3a4015867b0181 0x294029806b017a 0x140088031005e 0xbe0098115000e)) (q (w 0x662018c10f0025 0xd141a18a59048a 0x12d420e815303f2 0xbe008802f0236) (w 0x239418f84ab0b95 0x88c029843900b6 0x440038023005e 0xbe2778013000a))))))))) (q (q (q (q (q (q (q (q (w 0x443fa8af913ed 0x3d2017c031005e 0xed432c86e11306 0xc600181890766) (w 0x1194018805705cd 0x259c2b584f503ee 0x18dc31c863b0ade 0x25c1838b710c6a)) (q (w 0x96c276806d0022 0x1fda018c02f000a 0x1d420e80b703ea 0x14008802f0062) (w 0xc602680aa805f 0x4c05789a5024d 0xfe405680cc8087 0x56419381b70a0e))) (q (q (w 0x180c21d87810406 0x132404e856f12ce 0x172c2e685c71396 0x22ec11b82390476) (w 0x1dc03284ed09ba 0x1b7c5e38127027a 0x8c24c87290caa 0x1340218003012e)) (q (w 0x10e01780050022 0x10a027c0670dc9 0x134011804f0a8a 0x160088005005e) (w 0x2c09c808900d9 0x1fc36c402f800a 0x2c01180030de6 0x6a42fa89ec8087)))) (q (q (q (w 0xc09c82490086 0x47c1a4808500b2 0x4404b868b005e 0x8a017c081000a) (w 0xc7c4ae4043800e 0xa52027c76b0312 0x13c14140538272 0x2cfc21d80530312)) (q (w 0x88c27684b306de 0x4e400880070046 0x26ca003c005005e 0x23042e485f7115e) (w 0x1c009805b16ee 0x4a003c0050022 0x2e02489c30016 0x8c08683b9083d))) (q (q (w 0x18d442e8139014e 0x2c53b86390ad6 0x44003806d005e 0x5140184007800a) (w 0x1cac21e826e8017 0xc417980228063 0x1409c802f014e 0x17645e789a68063)) (q (w 0x2c4d2801309da 0xc41d18223000e 0xc601780050022 0x1cac36f81071175) (w 0xc600281390062 0x1d4009800902bd 0x1c09c800b0062 0x44001802f0446))))) (q (q (q (q (w 0x2840624007800a 0x5fc01d81fd00d6 0xdac05182c7006e 0x1c11280d1061a) (w 0x2eac31f87368013 0x13b40698927007a 0x240268007000a 0x15ac03c40078022)) (q (w 0x1b41d4888b0c72 0x53409c8003000e 0x24008804d0046 0x1606d8003800a) (w 0x1c3a003c00309e5 0x26001821d002e 0x1e4c19380ef1489 0x1042005c5a707da))) (q (q (w 0xc2104011802a 0x56001841a8027 0x1ba200bc0030e95 0xc396402f8006) (w 0xde00187388063 0x1d5a01dc00306e1 0xc387403d8006 0x13600187508093)) (q (w 0x19a2027c00309e1 0xc37e40538006 0x166001822880af 0x1dd202dc0031615) (w 0xc5c9405f8006 0x19e00180ce80c3 0x2852036c0030801 0xc12c40758006)))) (q (q (q (w 0xe001821280ef 0x8a03cc0a504c1 0xe14011407f871a 0x20e584804c8103) (w 0x8a042c20d03b9 0xb8c011408985ba 0x2561ca80228123 0x8a04bc3910045)) (q (w 0xe1c011409b872e 0x8e1c58022813f 0x3aa050c37505d1 0xdd407440a786ea) (w 0x12410680568157 0x293c08840ad8ebe 0x290c4f682cd0592 0x4f452788ea815f))) (q (q (w 0x32c28b83e10052 0x2bc15983d90756 0x2be4f6849103ce 0x80c0b088c30015) (w 0x1eec46681da8017 0x80c0b080ef0016 0x15ac307877f103a 0xfb430d84f50c32)) (q (w 0x127430885a7064e 0x124a059c2010017 0x13200cc01903b6 0x10f45b140b7887a) (w 0x4d401c40b987c2 0x2fe13a80398276 0x1dc06b8aed09ad 0xa3a011c0970046)))))) (q (q (q (q (q (w 0xc5314077857e 0x11b40bb40c1807a 0x11cc0b1829a818b 0x1e9c07d40c984c6) (w 0x132c0de8081013e 0x13c3f9809f898e 0xfe2066c097099e 0x207430c856b0172)) (q (w 0x2e63b584a50c22 0x5c017845d0509 0x2cd2067c04d016e 0x15ac4b380af08ba) (w 0x21ec30c8819101a 0x1d22068c4a50c2e 0x34602180d115be 0x34e1f184670f9d))) (q (q (w 0xd1c06dc2a500d5 0x3ae4da839901d3 0x1e34077c04f0995 0x2b405180eb0442) (w 0x6e2075c4cf0012 0x1c4a07ac0030422 0x2b42cc8211016a 0x10a05ac0eb0012)) (q (w 0x90411040fb91ca 0x19040d980168203 0x10c0ff831f130a 0x1540328049006e) (w 0xbec14480eb016a 0x296407a84cd00d6 0x28c080878d068e 0x41600480ad0b32)))) (q (q (q (w 0xd1c08280db1369 0x2b405181010f1a 0x172c07d40db8012 0x3d402189c510ba) (w 0x240568599006e 0x192004c0b501b6 0x2605a800901d6 0x8a056c03b0685)) (q (w 0x21c03e813b0126 0x94c029823704ea 0xbc05182208047 0x8c265878d1176) (w 0x133c03a8009009e 0x15c58f82d1016e 0x13d431c856b0232 0x29a431985ed0c76))) (q (q (w 0x864026804904a6 0x21e4ce848c8047 0x4b409f891f09d5 0x24c5d980128127) (w 0x116c035830b057e 0xbc05b80cf050a 0x1372049c02300ca 0xc7c2f840b5846e)) (q (w 0x4f404980370006 0x1940218049005e 0x16c51840938046 0xbec570828900aa) (w 0x28c266805b868e 0x53c1aa819a819f 0x23c06f80dd01ce 0x26d403e82eb0492))))) (q (q (q (q (w 0x118c23080cf046e 0x240400b826f08b6 0xc7c001804900a6 0x24c0218b51006e) (w 0x2dc026800900a2 0x23e011806500ea 0x239400b85c5006d 0x17fc483856b0712)) (q (w 0x12400984930bf2 0x40402b81eb0086 0x23c3c680930146 0x8c03280b7009a) (w 0x179432f82028047 0xf7c04385cb0ade 0x2a2c08e80ba810f 0x21c1d18363011f))) (q (q (w 0x6cc1a180170076 0xa445708a590512 0x1334052843b068e 0x4f405a8049004e) (w 0x1f40248249005e 0x8c12d804f0012 0x544398184810f 0x213c15f806e8127)) (q (w 0x4b40358093132a 0x7940a981bf032e 0x13d459d827900ae 0x4f401a88bb0ba6) (w 0x101c01b807d0492 0x13040248043005e 0x24043878d098a 0x1be011825b009e)))) (q (q (q (w 0xd44233807b1499 0x5c1f1877b056a 0xa4452c82890366 0x14c035834704fa) (w 0xdc18f80030092 0x10ec02180a312b2 0x11dc0084003899a 0x13841a3407b8c3a)) (q (w 0x96c00182410986 0x10d42ea40038146 0xd9c52c82a70512 0x4430e40879662) (w 0xb42a8801708b6 0x10c0098087006e 0xe64260827700ae 0x13c03780030f1a))) (q (q (w 0x9a001c02304b6 0x2d0a008c4cd00f2 0x20743518b59074a 0x129430c856b0c22) (w 0x8c14880668047 0x11c2c740238876 0xc7c080801314be 0x2d6422b8289074a)) (q (w 0x10ec14882fb15c2 0x183c42d8611103a 0x8c0518067094a 0x133402180030012) (w 0xb7c546402381de 0x1ac03b82f70142 0x38c095402d8086 0x7241238ad50196))))))) (q (q (q (q (q (q (w 0x123422d849309d6 0x208c1d183ab074e 0xd0404c802d0ed6 0x1dfc30b89670086) (w 0x184440e8a970c1e 0x16a016c43b094a 0x74419e80b91282 0xb41488ae10512)) (q (w 0x2d44252861712ce 0x14400180090046 0x8e07784cd0876 0x8c016c04f04b5) (w 0x504053810880a3 0xa24047813f00e2 0x29400880ad068e 0x6ca008c043004e))) (q (q (w 0x1334570828914b2 0x205442b8734804f 0x20740218291004e 0x1445a884a50c22) (w 0x133421d80030012 0x445a880670046 0x26aa008c02300a2 0x129430787d70752)) (q (w 0x4404b8023800a 0x213a013c0090006 0x1dc05080730612 0xf641d281c680a3) (w 0x129430c856b012e 0x15e00180090022 0x1b9202dc05100d5 0x16c59a89291176)))) (q (q (q (w 0xe6404b81d1055a 0x18642b586170f36 0x5d40018009094a 0x16e02b80110676) (w 0xec1a280ff1669 0x19e25286190ad6 0x14415f833903a1 0x1e02028c399012e)) (q (w 0x1b7437288c70166 0x2034307877f121e 0x1dac25286191032 0xa4404c834480df) (w 0x19c02880d100de 0x25c001800900d6 0x9e02d8011004e 0x11a028c8e51415))) (q (q (w 0x2b4439b86f5087a 0x15ac0288a5f055a 0x183c30c877f10b6 0x25c0018009094a) (w 0x28c3c681010026 0x208a02dc011004e 0xa9c144835d0746 0x9c02d8b3106ce)) (q (w 0x441cc80030012 0x42a016c02d004f 0x5422d8187106a 0xab414682bf0862) (w 0x15c0fc81d103ea 0x1e34228833b00d6 0x1e6c4b38035004e 0x2400884a50c2e))))) (q (q (q (q (w 0xac3b240578006 0xee01d80bd068a 0xafc59281970049 0x2c92012c06b08ee) (w 0x2ec2f082bd032e 0x814464816680b7 0xac1a280a90132 0x6b421b843314b2)) (q (w 0x2ba015c60f0efe 0x6bc304843308b6 0x116402c81fd0296 0x16c038816b0056) (w 0x2ac01d8025002a 0x114412d809700d6 0x50c01a80270f1a 0x21ec2af89670736))) (q (q (w 0x2064406856b0c2e 0xc01684a50c32 0x5602b80090022 0x1dfc2b5807b00a1) (w 0x4c252860f0c32 0x540518101010e 0xe640138451005a 0x2400880970f1a)) (q (w 0x92400540118006 0x1f64066401587c6 0x8e0028023094a 0x8a012c04b0dd9) (w 0x8e0048003060e 0x2041d1887f0049 0xe6411b80030112 0x8c00889b5060e)))) (q (q (q (w 0xc1c5648b748047 0x8dc0018023004a 0xe2011c011060e 0x7a40f38b6301ee) (w 0x186c27a827304ea 0x129430c8819101a 0x2a1c1488ad6804b 0xbac11b802505ae)) (q (w 0x26d41cc80030012 0xab401940258022 0x34c16682030dca 0x7a409e8029001e) (w 0x21ec139827513e2 0x183c3bf86170f36 0x2064406861b09ea 0x3b404c84a50c32))) (q (q (w 0x243c0b3402785d6 0x26d41cc8025004e 0x8c0048003046e 0x28c07440038022) (w 0x444da83990006 0x26223829e8007 0x24069803907c1 0x261f180af08d2)) (q (w 0x20f2008c24b14f5 0x184440e845f14da 0x20f2011c60f0fae 0x4a406240258efa) (w 0x4940b68012804f 0x3610185a7001a 0x1282014c3191399 0x48c0cd827501e2)))))) (q (q (q (q (q (w 0x13d430887df0052 0xa618c849d0c36 0x92015c211118d 0x60c02240259536) (w 0x23844b183a900be 0x95407385a308be 0x48c05f402d8cea 0x13dc02a82a3033a)) (q (w 0x135c1d1809f05fa 0x19945d2871d0052 0x39c4c2843b005a 0x17b4556867504aa) (w 0xb630d84f50c22 0xc01680230105 0x14012804f0936 0x7b2011c77d0006))) (q (q (w 0x2544da402588be 0x2e943f884c9098e 0x8c002804f004a 0x2ca401840238efa) (w 0x1402682190006 0x5942c840238046 0x11c15d80630ab2 0x38c108846d08d6)) (q (w 0xaec06380190916 0x259c3bf856b09ea 0x183c30c861b103a 0x84425186110c2e) (w 0x11ac32a840304a6 0x1c14001800508da 0x14001883d0006 0x2544da875c8033)))) (q (q (q (w 0x72012caeb0136 0xea40468a810116 0x163401286750ed2 0x11ac00ec49b0c22) (w 0x64011804f000a 0x1449280248033 0x1df400c8023009e 0x15ac510801c8033)) (q (w 0x126c30786190fae 0x745168924803b 0x13c0028003004a 0x12200cc0190046) (w 0x9419080250a2a 0x140018031009e 0x45a002c0230032 0x44312823101c2))) (q (q (w 0x38c042805c8023 0x84438a82490016 0x1c141f280f70082 0x207432a872b1336) (w 0x1dfc30b89670c22 0x126c30d84f50c1e 0x2e00180050086 0x183c3ed80d509f5)) (q (w 0x18440058319103a 0x1c7400280430936 0x7618c8ada8033 0xa41f9867301cd) (w 0x1c3404182d701ca 0x1f0c00c8103003a 0x18443ef800b0632 0x183c3bf861712ce))))) (q (q (q (q (w 0x10c24d86190ad6 0x2314021400b800a 0x2d243924019800a 0x55c56982ad15a2) (w 0x1dfc42d87290056 0x126c108860f002a 0x10c32a87050e2a 0x1400580030032)) (q (w 0xc429e80368017 0x2c00280430006 0x2dc03a8676802b 0xc01880050086) (w 0xb4417840198016 0xab400781b3088e 0x172428982cf07c2 0x16c43ef851910f6))) (q (q (w 0x10c150885f0502 0x4c2e2400f82da 0x5400c800f0027 0x2c00280030062) (w 0x3c07c8016801f 0xc00580310632 0x752001c0050086 0x4b427c40058392)) (q (w 0x2e5698bb302ae 0x1cea007c0030e41 0xc3ad40158006 0x76001874c8033) (w 0xf2003c003000d 0xc38840238006 0xa60018752804b 0x2b8a015c0030cd9)))) (q (q (q (w 0xc5d3402d8006 0xd60018b768067 0x2d8201cc00300c1 0xc5c4403b8006) (w 0x10600182da807b 0x1e12022c0030d25 0xc06040478006 0x1fec40080468007)) (q (w 0x1e82023c49d0c22 0x1524097802114fe 0x30c00080690ad2 0x6c0fd89df00c6) (w 0x1fc426a880f158e 0x183c2bc87d70efe 0xf8c064849d0c22 0x3c00c80250066))) (q (q (w 0xd24023802b003a 0x1f5c01d89ae8003 0x3c00c849d0c1e 0x22000c001008e) (w 0x21ec3cd856b0b5e 0x185c30c881d12ce 0x4021849d0c22 0x649e801d0056)) (q (w 0x28ca003c0070a95 0x5240ca81a3007e 0x52411a40098042 0x2400683770256) (w 0x32c2a485590ad2 0x203c22d80c300c6 0x1dcc0fd89df04ca 0x940198a050d3e)))))))) (q (q (q (q (w 0x15e43eb877f04be 0x424e86110c1e 0x24f400c800f0056 0x2e5a4800a8013) (w 0x18442d380070079 0x141c02e4007893a 0x12540058029006a 0x5b40168045000e)) (q (w 0x94021802b0806 0x2074307877f001e 0x24f4004849d0c22 0x1e00080130002) (w 0x76c339801f1341 0x8ec09b80f3055a 0x55c00880b115a6 0xf9c01680450f02))) (q (q (w 0xc7c2a080d9007a 0x216c27a8007002a 0x186c2bc89670efe 0x127430886170c1e) (w 0xac0008403004a 0x24021893d001e 0x228410880248003 0x1e01180018002)) (q (w 0x44a004c00100a5 0x1eec0db822f028e 0x24dc04e89670aee 0x3f431386290c42) (w 0x200411e82490afa 0x1114024801700fa 0x1c00480390086 0x36201800b8002)))) (q (q (q (w 0x1a007c445000d 0x24403540119086 0x15f41d180d700fe 0x12403e800f12f6) (w 0x403280070002 0x384013818a8027 0x219c2be897b01be 0x3c02480070012)) (q (w 0x403e801300ca 0x40c09980048013 0x259c2b583e10926 0x2cc4314862b005e) (w 0x108c00188431296 0x10402184cf001e 0x1c006800908ee 0xd3a001c00b0002))) (q (q (w 0x10c00180310632 0xe00380010012 0x1600180010099 0x19410c806d0465) (w 0x40018007001e 0x2cc401740098086 0x2c042b582911176 0x403a88950c56)) (q (w 0x2e0018005000e 0xdc18f85370021 0x400480750016 0x2e2c01840038006) (w 0x1400380010006 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h32 h36 h44 h46 h48 h50 h52 h56 h58 h59 h61 h64 h89 h90 h100 h105 h114 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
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
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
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
  have u25 := (R u89 Z1216 89)
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u121 (R u90 (R u89 Z1246 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1249 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1251 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1252 89) 90) 121)
  have good : Claims4 f s2474937 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1339,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3832⟩,⟨(R u71 (R u70 Z342 70) 71),(R u1 Z1647 1),Z2849,(R Z3949 u91 91)⟩,⟨(R u70 Z674 70),(R u7 Z1976 7),Z3323,Z4047⟩,⟨Z998,(R (R Z2301 u46 46) u61 61),Z3614,Z998⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u90 Z1415 90),(R (R (R Z2699 u100 100) u114 114) u120 120),Z3873⟩,⟨Z460,(R u50 (R u36 Z1707 36) 50),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3975⟩,⟨(R u71 Z721 71),(R u57 Z2078 57),Z3378,(R Z4088 u93 93)⟩,⟨(R u6 Z1063 6),(R Z2381 u112 112),Z3661,(R u6 Z1063 6)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u90 Z1525 90),(R u50 Z2758 50),Z3900⟩,⟨Z527,(R Z1794 u100 100),Z3198,Z3997⟩,⟨(R (R Z790 u96 96) u112 112),(R (R Z2164 u105 105) u122 122),Z3437,Z4135⟩,⟨Z1110,Z2419,Z3724,Z1110⟩⟩,⟨⟨(R u7 Z297 7),Z1550,(R u56 Z2809 56),Z3927⟩,⟨Z599,Z1892,Z3247,Z4022⟩,⟨Z913,(R (R Z2220 u105 105) u123 123),Z3514,Z913⟩,⟨(R u71 Z1155 71),(R (R u48 (R (R (R Z2461 u40 40) u44 44) u46 46) 48) u64 64),Z3786,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1348 u25 25) u59 59),(R (R Z2616 u52 52) u59 59),Z3839⟩,⟨(R u1 Z370 1),(R u65 Z1670 65),(R Z2857 u120 120),Z3957⟩,⟨Z682,(R u71 Z1999 71),Z3331,(R Z4068 u91 91)⟩,⟨Z1002,(R Z2326 u125 125),Z3618,Z1002⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1426 u91 91) u96 96),(R Z2721 u61 61),Z3877⟩,⟨Z474,(R Z1744 u114 114),Z3096,Z3979⟩,⟨(R u71 Z729 71),Z2086,Z3386,Z4117⟩,⟨(R u6 Z1076 6),(R u48 Z2385 48),Z3706,(R u6 Z1076 6)⟩⟩,⟨⟨(R u70 Z274 70),(R u32 Z1535 32),(R u56 (R u50 Z2766 50) 56),Z3904⟩,⟨(R Z553 u44 44),(R (R (R (R u36 Z1820 36) u40 40) u44 44) u52 52),(R (R Z3206 u122 122) u125 125),Z4005⟩,⟨(R u1 Z804 1),Z2170,Z3446,Z4153⟩,⟨(R u7 Z1120 7),Z2424,Z3759,(R u7 Z1120 7)⟩⟩,⟨⟨(R u71 Z303 71),(R (R (R Z1582 u91 91) u93 93) u96 96),(R u56 Z2813 56),Z3933⟩,⟨(R (R (R Z631 u69 69) u73 73) u93 93),(R Z1902 u69 69),(R (R Z3260 u123 123) u125 125),Z4029⟩,⟨(R (R Z945 u81 81) u91 91),Z2259,Z3524,(R (R Z945 u81 81) u91 91)⟩,⟨(R u56 (R u32 Z1178 32) 56),(R u57 (R u50 Z2497 50) 57),Z3792,(R u56 (R u32 Z1178 32) 56)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u32 Z1382 32),(R (R Z2641 u113 113) u123 123),Z3859⟩,⟨(R u1 Z383 1),Z1693,(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),Z3961⟩,⟨(R u7 Z694 7),(R u71 Z2004 71),Z3339,(R Z4075 u91 91)⟩,⟨Z1019,Z2361,Z3645,Z1019⟩⟩,⟨⟨(R u36 Z161 36),(R (R Z1451 u25 25) u61 61),(R (R Z2747 u113 113) u125 125),Z3881⟩,⟨Z490,(R u36 Z1751 36),(R (R Z3100 u122 122) u123 123),(R Z3985 u91 91)⟩,⟨Z739,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3417,Z4122⟩,⟨(R u70 Z1091 70),(R u48 Z2389 48),Z3712,(R u70 Z1091 70)⟩⟩,⟨⟨(R u70 Z278 70),(R u32 Z1540 32),Z2788,(R Z3911 u93 93)⟩,⟨Z577,Z1852,Z3231,Z4011⟩,⟨(R Z866 u26 26),(R (R Z2191 u44 44) u59 59),Z3495,Z4159⟩,⟨(R u71 Z1139 71),(R Z2430 u112 112),Z3763,(R u71 Z1139 71)⟩⟩,⟨⟨(R u71 Z311 71),(R u32 Z1608 32),Z2823,Z3937⟩,⟨(R u6 Z644 6),(R (R Z1926 u40 40) u46 46),(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z4034 u93 93)⟩,⟨Z954,(R (R Z2274 u100 100) u112 112),Z3577,Z954⟩,⟨(R (R Z1214 u96 96) u120 120),(R u57 Z2506 57),Z3823,(R (R Z1214 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u32 Z1392 32),Z2682,Z3863⟩,⟨Z434,(R u50 Z1699 50),Z3052,Z3969⟩,⟨Z709,(R u57 Z2070 57),Z3372,(R Z4081 u93 93)⟩,⟨(R (R (R Z1051 u69 69) u81 81) u93 93),Z2372,Z3654,(R (R (R Z1051 u69 69) u81 81) u93 93)⟩⟩,⟨⟨(R u6 Z255 6),(R u32 Z1483 32),(R (R Z2752 u113 113) u125 125),Z3885⟩,⟨Z507,Z1763,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z3993⟩,⟨(R u48 Z752 48),Z2154,Z3432,Z4129⟩,⟨(R u70 Z1099 70),Z2394,Z3718,(R u70 Z1099 70)⟩⟩,⟨⟨(R u7 Z286 7),Z1545,(R (R Z2805 u114 114) u120 120),Z3919⟩,⟨Z581,(R Z1875 u5 5),(R (R Z3235 u61 61) u64 64),Z4015⟩,⟨Z900,(R (R Z2195 u44 44) u59 59),Z3505,Z4166⟩,⟨(R u71 Z1148 71),(R (R u48 (R (R (R Z2456 u40 40) u44 44) u46 46) 48) u64 64),Z3778,(R u71 Z1148 71)⟩⟩,⟨⟨Z315,(R (R u32 Z1612 32) u64 64),Z2844,Z3943⟩,⟨(R u70 Z664 70),(R u70 Z1949 70),Z3319,Z4042⟩,⟨(R Z977 u52 52),Z2291,Z3591,(R Z977 u52 52)⟩,⟨(R u90 (R u89 Z1303 89) 90),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3828,(R u90 (R u89 Z1303 89) 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z1344 u25 25) u59 59),Z2594,Z3833⟩,⟨(R u71 (R u70 Z343 70) 71),(R u1 Z1649 1),Z2850,(R Z3950 u91 91)⟩,⟨(R u70 Z676 70),(R u7 Z1977 7),Z3325,(R (R Z4063 u91 91) u93 93)⟩,⟨Z999,Z2304,Z3615,Z999⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u90 Z1416 90),Z2700,Z3874⟩,⟨(R u90 Z463 90),(R u50 Z1710 50),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z3976⟩,⟨(R u71 Z723 71),(R u57 Z2080 57),Z3382,(R Z4089 u93 93)⟩,⟨(R u6 Z1065 6),Z2382,Z3663,(R u6 Z1065 6)⟩⟩,⟨⟨(R u70 Z271 70),(R u90 Z1526 90),(R u50 Z2759 50),Z3901⟩,⟨(R Z550 u44 44),(R Z1795 u100 100),Z3199,Z3998⟩,⟨(R (R Z791 u96 96) u112 112),(R (R Z2166 u105 105) u122 122),Z3439,Z4137⟩,⟨(R u7 Z1113 7),Z2420,Z3735,(R u7 Z1113 7)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1552,(R u56 Z2810 56),Z3928⟩,⟨(R Z601 u5 5),Z1895,Z3257,Z4023⟩,⟨Z916,(R (R Z2222 u105 105) u123 123),Z3515,Z916⟩,⟨(R u71 Z1156 71),(R u57 (R u50 Z2490 50) 57),Z3787,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z1375,(R (R Z2618 u52 52) u59 59),Z3840⟩,⟨(R u1 Z373 1),(R u65 Z1673 65),(R u56 Z2863 56),Z3958⟩,⟨Z686,(R u71 Z2000 71),Z3333,(R Z4071 u91 91)⟩,⟨Z1003,(R (R Z2327 u105 105) u125 125),Z3619,Z1003⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1430,(R Z2722 u61 61),Z3878⟩,⟨Z477,(R (R Z1745 u100 100) u114 114),Z3097,Z3980⟩,⟨(R u71 Z730 71),Z2117,Z3388,Z4118⟩,⟨(R u6 Z1077 6),(R u48 Z2386 48),Z3707,(R u6 Z1077 6)⟩⟩,⟨⟨(R u70 Z275 70),(R u32 Z1536 32),(R u56 Z2768 56),Z3906⟩,⟨Z556,(R (R (R u36 Z1823 36) u44 44) u52 52),(R (R Z3207 u122 122) u125 125),Z4006⟩,⟨Z845,Z2183,Z3460,Z4155⟩,⟨(R u7 Z1127 7),Z2425,Z3760,(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 Z308 71),(R (R (R Z1583 u91 91) u93 93) u96 96),(R u56 Z2814 56),Z3934⟩,⟨(R (R (R Z632 u69 69) u73 73) u93 93),Z1905,(R (R Z3263 u123 123) u125 125),Z4030⟩,⟨(R (R Z950 u81 81) u91 91),Z2265,Z3572,(R (R Z950 u81 81) u91 91)⟩,⟨(R u56 (R u32 Z1181 32) 56),(R u57 Z2499 57),Z3801,(R u56 (R u32 Z1181 32) 56)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1383,(R (R Z2642 u113 113) u123 123),Z3860⟩,⟨(R u1 Z386 1),(R u36 Z1695 36),(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64),Z3962⟩,⟨(R u7 Z695 7),Z2005,Z3341,(R Z4076 u91 91)⟩,⟨Z1022,Z2362,Z3651,Z1022⟩⟩,⟨⟨Z162,(R (R Z1453 u25 25) u61 61),(R (R Z2748 u113 113) u125 125),Z3882⟩,⟨Z493,(R u36 Z1752 36),(R (R Z3101 u122 122) u123 123),(R Z3986 u91 91)⟩,⟨(R u48 Z746 48),(R (R Z2141 u44 44) u58 58),Z3424,Z4123⟩,⟨(R u70 Z1093 70),(R u48 Z2390 48),Z3713,(R u70 Z1093 70)⟩⟩,⟨⟨(R u70 Z279 70),(R u32 Z1541 32),(R (R Z2800 u114 114) u120 120),(R Z3912 u93 93)⟩,⟨Z578,Z1860,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4012⟩,⟨(R u90 Z882 90),(R Z2192 u44 44),Z3498,Z4160⟩,⟨(R u71 Z1142 71),(R Z2431 u112 112),Z3764,(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 Z312 71),(R (R u32 Z1609 32) u64 64),Z2824,Z3938⟩,⟨(R u6 Z647 6),(R u70 Z1938 70),(R (R (R Z3316 u96 96) u112 112) u120 120),Z4037⟩,⟨Z962,(R (R Z2275 u100 100) u112 112),Z3578,Z962⟩,⟨(R u90 (R u89 Z1296 89) 90),(R u50 Z2547 50),Z3825,(R u90 (R u89 Z1296 89) 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u32 Z1393 32),(R (R (R Z2694 u100 100) u114 114) u120 120),Z3864⟩,⟨(R Z442 u26 26),(R u50 Z1701 50),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3970⟩,⟨(R u71 Z714 71),(R u57 Z2072 57),Z3373,(R Z4084 u93 93)⟩,⟨(R (R (R Z1056 u69 69) u81 81) u93 93),Z2374,Z3656,(R (R (R Z1056 u69 69) u81 81) u93 93)⟩⟩,⟨⟨(R u6 Z256 6),(R u32 Z1484 32),Z2753,Z3886⟩,⟨(R (R Z521 u73 73) u91 91),Z1772,(R (R (R Z3180 u58 58) u61 61) u64 64),Z3994⟩,⟨(R u48 (R u32 Z755 32) 48),Z2156,Z3433,Z4130⟩,⟨(R u70 Z1102 70),Z2395,Z3719,(R u70 Z1102 70)⟩⟩,⟨⟨(R u7 Z287 7),Z1546,Z2806,Z3920⟩,⟨Z583,Z1883,(R (R Z3236 u59 59) u64 64),(R Z4017 u91 91)⟩,⟨Z903,Z2201,Z3508,Z4167⟩,⟨(R u71 Z1150 71),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3780,(R u71 Z1150 71)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R u32 Z1613 32) u64 64),Z2845,Z3944⟩,⟨(R u70 Z667 70),(R u70 Z1950 70),Z3320,Z4043⟩,⟨Z981,(R (R Z2297 u46 46) u61 61),Z3593,Z981⟩,⟨(R u90 Z1312 90),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3829,(R u90 Z1312 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1345 u25 25) u59 59),Z2613,Z3835⟩,⟨(R u71 (R u70 Z344 70) 71),(R u1 Z1650 1),(R Z2855 u120 120),(R Z3951 u93 93)⟩,⟨(R u70 Z677 70),(R u7 Z1978 7),Z3327,(R Z4066 u91 91)⟩,⟨Z1000,(R (R Z2323 u105 105) u125 125),Z3616,Z1000⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u90 Z1417 90),Z2704,Z3875⟩,⟨(R u90 Z466 90),Z1724,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3977⟩,⟨(R u71 Z726 71),(R u57 Z2081 57),Z3384,Z4113⟩,⟨(R u6 Z1069 6),(R u48 Z2383 48),Z3670,(R u6 Z1069 6)⟩⟩,⟨⟨(R u70 Z272 70),(R (R Z1531 u93 93) u96 96),(R u56 (R u50 Z2764 50) 56),Z3902⟩,⟨(R Z551 u44 44),(R Z1796 u100 100),Z3200,Z4003⟩,⟨(R u1 Z795 1),(R (R Z2167 u105 105) u122 122),Z3441,Z4138⟩,⟨(R u7 Z1116 7),Z2421,Z3756,(R u7 Z1116 7)⟩⟩,⟨⟨(R u71 Z301 71),Z1553,(R u56 Z2811 56),Z3929⟩,⟨(R Z602 u5 5),(R Z1900 u69 69),(R (R Z3258 u123 123) u125 125),Z4026⟩,⟨Z921,Z2252,Z3519,Z921⟩,⟨Z1163,(R u57 (R u50 Z2493 50) 57),Z3789,Z1163⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1380 32),Z2626,Z3854⟩,⟨(R u1 Z377 1),(R u65 Z1679 65),(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64),Z3959⟩,⟨(R u7 Z688 7),(R u71 Z2002 71),Z3335,(R Z4072 u91 91)⟩,⟨Z1004,(R (R Z2328 u105 105) u125 125),Z3620,Z1004⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1449 u25 25),Z2729,Z3879⟩,⟨Z480,Z1746,Z3098,Z3981⟩,⟨(R u71 Z732 71),Z2126,Z3390,Z4120⟩,⟨(R u70 Z1086 70),(R u48 Z2387 48),Z3708,(R u70 Z1086 70)⟩⟩,⟨⟨(R u70 Z276 70),(R u32 Z1538 32),(R u50 Z2770 50),(R Z3909 u91 91)⟩,⟨Z574,(R (R (R (R u36 Z1824 36) u40 40) u44 44) u52 52),(R (R Z3209 u122 122) u125 125),Z4009⟩,⟨(R u50 Z849 50),Z2185,Z3488,Z4156⟩,⟨(R u7 Z1129 7),Z2427,Z3761,(R u7 Z1129 7)⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1584 u93 93) u96 96),(R u56 Z2815 56),Z3935⟩,⟨(R u6 Z638 6),(R u6 Z1912 6),Z3291,Z4031⟩,⟨Z951,(R (R Z2270 u100 100) u112 112),Z3574,Z951⟩,⟨Z1190,(R u57 Z2502 57),Z3803,Z1190⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1384,(R (R Z2644 u113 113) u123 123),Z3861⟩,⟨Z421,(R u50 (R u36 Z1696 36) 50),(R u57 Z2926 57),Z3967⟩,⟨(R u7 Z697 7),(R (R (R Z2063 u100 100) u112 112) u120 120),Z3351,(R Z4079 u93 93)⟩,⟨(R Z1027 u5 5),Z2363,Z3652,(R Z1027 u5 5)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z1454 u25 25) u61 61),(R Z2750 u125 125),Z3883⟩,⟨Z495,(R u36 Z1754 36),(R (R Z3102 u122 122) u123 123),(R Z3987 u93 93)⟩,⟨(R u48 (R u32 Z749 32) 48),(R (R Z2142 u46 46) u58 58),Z3425,Z4126⟩,⟨(R u70 Z1095 70),(R u48 Z2392 48),Z3715,(R u70 Z1095 70)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u32 Z1543 32),(R (R Z2801 u114 114) u120 120),Z3917⟩,⟨Z579,Z1866,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4013⟩,⟨(R (R Z894 u81 81) u114 114),(R (R Z2193 u44 44) u59 59),Z3500,Z4161⟩,⟨(R u71 Z1144 71),(R Z2432 u112 112),Z3775,(R u71 Z1144 71)⟩⟩,⟨⟨(R u71 Z313 71),(R (R u32 Z1610 32) u64 64),Z2832,Z3940⟩,⟨(R u6 Z650 6),(R u70 Z1940 70),Z3317,Z4038⟩,⟨Z963,Z2276,Z3579,Z963⟩,⟨(R u90 (R u89 Z1298 89) 90),(R u50 Z2551 50),Z3826,(R u90 (R u89 Z1298 89) 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u32 Z1394 32),(R (R (R Z2696 u100 100) u114 114) u120 120),Z3866⟩,⟨(R Z446 u26 26),(R u36 Z1704 36),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3973⟩,⟨(R u71 Z717 71),(R u57 Z2074 57),Z3375,(R Z4085 u93 93)⟩,⟨Z1057,(R Z2377 u112 112),Z3658,Z1057⟩⟩,⟨⟨(R u6 Z257 6),(R u32 Z1485 32),(R u56 (R u50 Z2754 50) 56),Z3897⟩,⟨(R (R Z524 u73 73) u91 91),Z1783,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z3995⟩,⟨(R u48 (R u32 Z758 32) 48),Z2158,Z3434,Z4131⟩,⟨(R u70 Z1103 70),Z2398,Z3721,(R u70 Z1103 70)⟩⟩,⟨⟨(R u7 Z295 7),Z1547,(R u56 Z2807 56),Z3921⟩,⟨Z590,Z1886,Z3245,(R Z4018 u93 93)⟩,⟨Z907,(R (R Z2217 u105 105) u123 123),Z3510,Z907⟩,⟨(R u71 Z1152 71),(R (R u48 (R (R Z2459 u40 40) u46 46) 48) u64 64),Z3782,(R u71 Z1152 71)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1640,Z2846,Z3945⟩,⟨(R u70 Z668 70),(R u70 Z1951 70),Z3321,Z4045⟩,⟨Z986,(R (R Z2299 u46 46) u61 61),Z3596,Z986⟩,⟨(R (R u90 Z1321 90) u122 122),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3830,(R (R u90 Z1321 90) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z1346 u25 25) u59 59),(R (R Z2615 u52 52) u59 59),Z3837⟩,⟨(R u71 (R u70 Z345 70) 71),(R u1 Z1655 1),(R Z2856 u120 120),(R Z3952 u93 93)⟩,⟨(R u70 Z679 70),(R u71 Z1997 71),Z3328,(R Z4067 u91 91)⟩,⟨Z1001,(R (R Z2325 u105 105) u125 125),Z3617,Z1001⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1421,Z2713,Z3876⟩,⟨(R Z469 u73 73),(R (R Z1742 u100 100) u114 114),Z3095,Z3978⟩,⟨(R u71 Z727 71),(R u57 Z2083 57),Z3385,Z4114⟩,⟨(R u6 Z1074 6),(R u48 Z2384 48),Z3674,(R u6 Z1074 6)⟩⟩,⟨⟨(R u70 Z273 70),Z1534,(R u56 (R u50 Z2765 50) 56),Z3903⟩,⟨(R Z552 u44 44),(R Z1797 u100 100),(R (R Z3205 u122 122) u125 125),Z4004⟩,⟨(R u1 Z798 1),(R (R Z2168 u105 105) u122 122),Z3443,Z4139⟩,⟨(R u7 Z1118 7),Z2422,Z3758,(R u7 Z1118 7)⟩⟩,⟨⟨(R u71 Z302 71),(R (R (R Z1581 u91 91) u93 93) u96 96),(R u56 Z2812 56),Z3930⟩,⟨(R (R (R Z627 u69 69) u73 73) u93 93),(R Z1901 u69 69),(R (R Z3259 u123 123) u125 125),Z4027⟩,⟨Z931,Z2253,Z3522,Z931⟩,⟨(R u56 (R u32 Z1172 32) 56),(R u57 (R u50 Z2496 50) 57),Z3791,(R u56 (R u32 Z1172 32) 56)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u32 Z1381 32),Z2630,Z3858⟩,⟨(R u1 Z379 1),(R (R Z1687 u105 105) u113 113),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3960⟩,⟨(R u7 Z691 7),(R u71 Z2003 71),Z3337,(R Z4074 u91 91)⟩,⟨Z1013,Z2360,Z3642,Z1013⟩⟩,⟨⟨Z141,(R (R Z1450 u25 25) u61 61),Z2742,Z3880⟩,⟨Z484,(R u36 Z1748 36),(R (R Z3099 u122 122) u123 123),Z3982⟩,⟨Z735,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3412,Z4121⟩,⟨(R u70 Z1089 70),(R u48 Z2388 48),Z3710,(R u70 Z1089 70)⟩⟩,⟨⟨(R u70 Z277 70),(R u32 Z1539 32),Z2787,(R Z3910 u91 91)⟩,⟨Z575,(R (R (R (R u36 Z1825 36) u40 40) u44 44) u52 52),Z3211,Z4010⟩,⟨(R u50 Z858 50),Z2188,Z3491,Z4157⟩,⟨(R u7 Z1130 7),(R Z2429 u112 112),Z3762,(R u7 Z1130 7)⟩⟩,⟨⟨(R u71 Z310 71),(R u32 Z1604 32),Z2817,Z3936⟩,⟨(R u6 Z641 6),(R u6 Z1924 6),(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z4033 u91 91)⟩,⟨Z952,(R (R Z2271 u100 100) u112 112),Z3575,Z952⟩,⟨(R (R Z1213 u96 96) u120 120),(R u57 Z2505 57),Z3806,(R (R Z1213 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1385,(R (R Z2646 u113 113) u123 123),Z3862⟩,⟨Z425,Z1698,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),Z3968⟩,⟨(R u7 Z704 7),(R u57 Z2067 57),Z3353,(R Z4080 u93 93)⟩,⟨Z1034,Z2365,Z3653,Z1034⟩⟩,⟨⟨(R Z190 u100 100),Z1481,(R (R Z2751 u113 113) u125 125),Z3884⟩,⟨Z496,Z1760,Z3158,(R Z3988 u93 93)⟩,⟨(R u32 Z751 32),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3427,Z4127⟩,⟨(R u70 Z1097 70),Z2393,Z3716,(R u70 Z1097 70)⟩⟩,⟨⟨(R u7 Z285 7),(R u32 Z1544 32),(R (R Z2802 u114 114) u120 120),Z3918⟩,⟨Z580,(R Z1874 u5 5),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4014⟩,⟨Z898,(R (R Z2194 u44 44) u59 59),Z3501,Z4165⟩,⟨(R u71 Z1146 71),(R Z2433 u112 112),Z3776,(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R u32 Z1611 32) u64 64),Z2843,Z3942⟩,⟨(R u70 Z661 70),(R u70 Z1941 70),Z3318,Z4039⟩,⟨(R Z976 u52 52),Z2289,Z3589,(R Z976 u52 52)⟩,⟨(R u90 (R u89 Z1301 89) 90),(R u50 Z2560 50),Z3827,(R u90 (R u89 Z1301 89) 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1395,(R (R Z2697 u100 100) u114 114),Z3868⟩,⟨(R u90 Z459 90),(R u50 (R u36 Z1705 36) 50),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3974⟩,⟨(R u71 Z720 71),(R u57 Z2076 57),Z3376,(R Z4087 u93 93)⟩,⟨(R u6 Z1060 6),(R Z2379 u112 112),Z3660,(R u6 Z1060 6)⟩⟩,⟨⟨(R u6 Z261 6),(R u32 Z1497 32),(R u56 Z2755 56),Z3898⟩,⟨(R (R Z526 u73 73) u91 91),Z1786,(R (R (R Z3182 u46 46) u61 61) u64 64),Z3996⟩,⟨(R (R Z789 u96 96) u112 112),Z2161,Z3436,Z4134⟩,⟨Z1105,Z2399,Z3722,Z1105⟩⟩,⟨⟨(R u7 Z296 7),Z1549,(R u56 Z2808 56),Z3922⟩,⟨Z596,Z1889,Z3246,Z4021⟩,⟨Z909,(R (R Z2219 u105 105) u123 123),Z3512,Z909⟩,⟨(R u71 Z1153 71),(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3784,(R u71 Z1153 71)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u1 Z1644 1),Z2847,Z3946⟩,⟨(R u70 Z670 70),(R u7 Z1973 7),Z3322,Z4046⟩,⟨Z993,(R (R Z2300 u46 46) u61 61),Z3613,Z993⟩,⟨Z1330,(R (R u50 Z2566 50) u58 58),Z3831,Z1330⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
