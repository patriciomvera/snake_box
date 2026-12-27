import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s2195386 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 15033171973) (lf 141838207991812) (lf 141838207991812)) (lf 102816082649251) (lf 7315497029) (lf 62129856946257)) (node (node (lf 1695889) (lf 16643981329) (lf 1695889) (lf 1695889)) (lf 169328817668132) (lf 186923151294484) (lf 17114710238)) (node (node (lf 10330428896601853558792) (lf 15705309280) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 68723570860077) (lf 69825498701915) (lf 3162411)) (node (lf 10805829783) (lf 5167980613) (lf 136904835915977) (lf 3375457))) (node (node (node (lf 1122437) (lf 1105937) (lf 1122437) (lf 1122437)) (lf 11879686315) (lf 5436465223) (lf 1085498367919587504)) (node (node (lf 1712273) (lf 138548666662936) (lf 1712273) (lf 1712273)) (lf 105015642841239) (lf 52233044189211) (lf 3514795)) (node (node (lf 10404224882845128286226) (lf 139654083887216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 69823216705583) (lf 123710025195679) (lf 3506487)) (node (lf 10805829785) (lf 1035937878814244998) (lf 8389533805) (lf 3342703))) (node (node (node (lf 79791760533807327459983364) (lf 1884167) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228243495) (lf 14966972615) (lf 25233924152)) (node (node (lf 1677893651) (lf 123157516910646) (lf 1677893651) (lf 1677893651)) (lf 8120639513) (lf 999920078253801626) (lf 3293455)) (node (lf 1946378261) (lf 105015911309487) (lf 1585320401323032608) (lf 3342663)) (node (lf 335909) (lf 128107132035269) (lf 1135039063399415980) (lf 3391869))) (node (node (node (lf 1679493) (lf 12214255633) (lf 1679493) (lf 1679493)) (lf 62125695672361) (lf 132506252353743) (lf 139104664527037)) (node (node (lf 3691192343) (lf 119860189937736) (lf 3691192343) (lf 3691192343)) (lf 105016045559963) (lf 8389369933) (lf 3162395)) (node (lf 12684861589) (lf 12685025441) (lf 892997) (lf 3473749)) (node (lf 22542605918217) (lf 120410282221763) (lf 140203907735759) (lf 139269)))) (node (node (node (node (lf 1204359) (lf 1916933) (lf 1204359) (lf 1204359)) (lf 837765199746654370) (lf 13758980293) (lf 1657386792662171696)) (node (node (lf 1433759) (lf 17046683665) (lf 1433759) (lf 1433759)) (lf 1387141674337337364) (lf 22951804950) (lf 140203706269886)) (node (node (lf 119309428007063) (lf 139653010145376) (lf 119309428007063) (lf 119309428007063)) (lf 11658900734477227884572) (lf 6510338079) (lf 3178801)) (node (lf 12819095707) (lf 918844288368394372) (lf 136355080093896) (lf 3490145))) (node (node (node (lf 1105927) (lf 327687) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 6375989323) (lf 1085497268139327664)) (node (node (lf 1812127763) (lf 13422362664) (lf 1812127763) (lf 1812127763)) (lf 828762948696850582) (lf 1558297154224209946) (lf 3211529)) (node (lf 102815008792731) (lf 11732412989545260630046) (lf 140202699612319) (lf 3391803)) (node (lf 123705863938201) (lf 44535120453701) (lf 68727060930605) (lf 3482023))) (node (node (node (lf 368657) (lf 16107044871) (lf 368657) (lf 368657)) (lf 11879702695) (lf 1712209) (lf 136905574121688)) (node (node (lf 1946361877) (lf 136351656640566) (lf 1946361877) (lf 1946361877)) (lf 16711622839) (lf 6510321755) (lf 3522835)) (node (lf 4093911069) (lf 140200551866527) (lf 123710025179345) (lf 3457353)) (node (lf 11544076420) (lf 128107132035209) (lf 1957999) (lf 3506557))) (node (node (node (lf 918828892453732484) (lf 13422362641) (lf 918828892453732484) (lf 918828892453732484)) (lf 16174686383) (lf 132506252353737) (lf 139104597409980)) (node (node (lf 84022336846697872777953286) (lf 131954818023496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015911276699) (lf 139103322218715) (lf 3178785)) (node (lf 1302559) (lf 104466222612640) (lf 195720318058532) (lf 3408215)) (node (lf 10920688686960707141640) (lf 129206509461699) (lf 131407411994799) (lf 10200743941)))) (node (node (node (node (lf 1597587) (lf 16643981317) (lf 1597587) (lf 1597587)) (lf 3288703019) (lf 14832771277) (lf 132507192107185)) (node (node (lf 1187857) (lf 102264782405656) (lf 1187857) (lf 1187857)) (lf 1396149973103861798) (lf 123709622395033) (lf 3219847)) (node (node (lf 7969822186296669536392) (lf 16913318012) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 139100906021037) (lf 8523604059) (lf 3391797)) (node (lf 14966841503) (lf 1630279) (lf 130307900137643) (lf 3424613))) (node (node (node (lf 581639) (lf 12482723847) (lf 581639) (lf 581639)) (lf 15906349229) (lf 7449862223) (lf 16376283314)) (node (node (lf 14161191059) (lf 1916968) (lf 14161191059) (lf 14161191059)) (lf 3825655849) (lf 121510733439179) (lf 3244301)) (node (lf 120409073885339) (lf 12819325103) (lf 1144037465621381278) (lf 3277117)) (node (lf 11208532131) (lf 1477224663142154308) (lf 139104396091627) (lf 3424633))) (node (node (node (lf 630813) (lf 16912449543) (lf 630813) (lf 630813)) (lf 12819226795) (lf 62127843418185) (lf 2072701)) (node (node (lf 83572884127876) (lf 119859250413626) (lf 83572884127876) (lf 83572884127876)) (lf 1531963) (lf 8389369947) (lf 3277079)) (node (lf 6241624093) (lf 12819341497) (lf 123709890961569) (lf 3260747)) (node (lf 1324087980348203014) (lf 8560262138234951729288) (lf 1648386740299874350) (lf 3408255))) (node (node (node (lf 253959) (lf 15033171985) (lf 253959) (lf 253959)) (lf 12282388643) (lf 8855446076609906933904) (lf 2089087)) (node (node (lf 711652314142883974) (lf 123159932829786) (lf 711652314142883974) (lf 711652314142883974)) (lf 855787295844221082) (lf 139103322218701) (lf 3293473)) (node (lf 6375612447) (lf 13356277955) (lf 131407143297191) (lf 3359067)) (node (lf 1400875) (lf 1053955576194228418) (lf 140203773452463) (lf 12214255621)))) (node (node (node (node (lf 73733) (lf 17046683653) (lf 73733) (lf 73733)) (lf 4094042157) (lf 15906611405) (lf 132507057856689)) (node (node (lf 663569) (lf 15436283928) (lf 663569) (lf 663569)) (lf 101717107957927) (lf 123159866572952) (lf 3350935)) (node (node (lf 32437539397651) (lf 16913350780) (lf 32437539397651) (lf 32437539397651)) (lf 1135011022429847708) (lf 8523603999) (lf 3522869)) (node (lf 53328528777241) (lf 127007083520195) (lf 1071986469458493610) (lf 3342701))) (node (node (node (lf 1630343) (lf 14630469639) (lf 1630343) (lf 1630343)) (lf 4228259887) (lf 16040730831) (lf 3080313)) (node (node (lf 12013756563) (lf 17046683688) (lf 12013756563) (lf 12013756563)) (lf 66524279136297) (lf 122610245001371) (lf 3162383)) (node (lf 837756402579759250) (lf 12819292319) (lf 1585320401457348688) (lf 3350935)) (node (lf 12013887651) (lf 128106595147973) (lf 139104127639725) (lf 3539321))) (node (node (node (lf 1417361) (lf 10200743953) (lf 1417361) (lf 1417361)) (lf 16040583343) (lf 101553901283135817486237712) (lf 208915598639164)) (node (node (lf 30238247673875) (lf 131953878499386) (lf 30238247673875) (lf 30238247673875)) (lf 1414163272302936090) (lf 8389402717) (lf 3424537)) (node (lf 14832345243) (lf 12819308705) (lf 1013431976714764448) (lf 3342673)) (node (lf 127005875364007) (lf 181424653697099) (lf 132507192090799) (lf 57349))) (node (node (node (lf 647215) (lf 1916945) (lf 647215) (lf 647215)) (lf 837769598262853778) (lf 6241689621) (lf 210015244501054)) (node (node (lf 18143619768341) (lf 136354072559706) (lf 18143619768341) (lf 18143619768341)) (lf 1548349) (lf 1135030266232406172) (lf 3408169)) (node (lf 4228112407) (lf 14161633475) (lf 1071984270166769830) (lf 3195229)) (node (lf 129204361732267) (lf 7315497035) (lf 9372026984762365821102) (lf 13422362629))))) (node (node (node (node (node (lf 1204357) (lf 15033475168) (lf 1204357) (lf 1204357)) (lf 129204361715875) (lf 7315628109) (lf 62129856716849)) (node (node (lf 1302663) (lf 16644186232) (lf 1302663) (lf 1302663)) (lf 169328817668116) (lf 186923151294484) (lf 17114710206)) (node (node (lf 10330428900450345598984) (lf 131956428636256) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 68723570860061) (lf 53332690034719) (lf 3195179)) (node (lf 12819112095) (lf 598085) (lf 136905372803273) (lf 3408225))) (node (node (node (lf 1220741) (lf 1187975) (lf 1220741) (lf 1220741)) (lf 11611234469) (lf 6376005711) (lf 8892402629997261095088)) (node (node (lf 1204243) (lf 139648178307096) (lf 1204243) (lf 1204243)) (lf 105015642742935) (lf 1558297154291458122) (lf 3547567)) (node (node (lf 10404368998033204142098) (lf 138555109113976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823216705567) (lf 140202833862863) (lf 3522871)) (node (lf 123705863954585) (lf 1035941177416278150) (lf 7584194637) (lf 3408241))) (node (node (node (lf 684626317392527492) (lf 1884295) (lf 684626317392527492) (lf 684626317392527492)) (lf 7449468967) (lf 16040714439) (lf 136905641238745)) (node (node (lf 1677893651) (lf 15436529718) (lf 1677893651) (lf 1677893651)) (lf 66524279021593) (lf 990912328639266970) (lf 3326223)) (node (lf 4093878299) (lf 105015911309471) (lf 123710025212121) (lf 3375433)) (node (lf 368677) (lf 128107668906181) (lf 1080994218401956012) (lf 3416479))) (node (node (node (lf 1417373) (lf 12215001142) (lf 1417373) (lf 1417373)) (lf 11216124826914795126800) (lf 123709085556937) (lf 139104664395965)) (node (node (lf 2080563219) (lf 123158724870216) (lf 2080563219) (lf 2080563219)) (lf 103916399648923) (lf 8389369885) (lf 3195163)) (node (lf 14832345237) (lf 12416589985) (lf 892965) (lf 3490133)) (node (lf 31339370061861) (lf 129206375243971) (lf 140203907735727) (lf 1187845)))) (node (node (node (node (lf 1335431) (lf 1917061) (lf 1335431) (lf 1335431)) (lf 1053937981860438178) (lf 14832738507) (lf 1657386792661942320)) (node (node (lf 1695903) (lf 17046839422) (lf 1695903) (lf 1695903)) (lf 1499191) (lf 188022797156374) (lf 3162371)) (node (node (lf 6789122479188201341064) (lf 1917158) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12685107373) (lf 69825498701903) (lf 3211569)) (node (lf 14966579355) (lf 109964384813188) (lf 136355549880520) (lf 3514795))) (node (node (node (lf 73735) (lf 1105960) (lf 73735) (lf 73735)) (lf 15906250925) (lf 7449731147) (lf 2007251)) (node (node (lf 1234000593027235859) (lf 14630469672) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 855785096552431766) (lf 122610379350227) (lf 3227913)) (node (lf 120407194837147) (lf 11732696719070832476190) (lf 1144037465621479630) (lf 3440955)) (node (lf 15100813469) (lf 40136939708425) (lf 8389501005) (lf 3252619))) (node (node (node (lf 630801) (lf 16107233392) (lf 630801) (lf 630801)) (lf 12819243183) (lf 53331750412361) (lf 136905574121656)) (node (node (lf 204821) (lf 138550679928886) (lf 204821) (lf 204821)) (lf 136901614297241) (lf 53332555817037) (lf 3162391)) (node (lf 6241394717) (lf 140200551833775) (lf 123710025179297) (lf 3490121)) (node (lf 1368103) (lf 8560262142083443769540) (lf 69826572574799) (lf 3539325))) (node (node (node (lf 253969) (lf 13422960712) (lf 253969) (lf 253969)) (lf 16174686381) (lf 8265082710607389065360) (lf 139104597278908)) (node (node (lf 100615582834835) (lf 136352864600136) (lf 100615582834835) (lf 100615582834835)) (lf 105015911211163) (lf 123709890977949) (lf 3211553)) (node (lf 2214846491) (lf 104466222547104) (lf 131407277777095) (lf 3424599)) (node (lf 10920724715757726105608) (lf 129207314800843) (lf 140203773485263) (lf 10201636888)))) (node (node (node (node (lf 1597603) (lf 16644087928) (lf 1597603) (lf 1597603)) (lf 3020251173) (lf 15906513101) (lf 132507192074449)) (node (node (lf 139273) (lf 109961363914776) (lf 139273) (lf 139273)) (lf 1396149973103861782) (lf 136904298930329) (lf 3227907)) (node (node (lf 7969822190145161576584) (lf 17047535742) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 139100906021021) (lf 6376087583) (lf 3424565)) (node (lf 8191210140627843104918) (lf 5302198343) (lf 131407411765419) (lf 3457381))) (node (node (node (lf 1122439) (lf 12483354682) (lf 1122439) (lf 1122439)) (lf 8707709976289488486564) (lf 14027448523) (lf 16980582645)) (node (node (lf 10403111059) (lf 16107044904) (lf 10403111059) (lf 10403111059)) (lf 3825655833) (lf 121510733439131) (lf 3260685)) (node (lf 102815008776339) (lf 12819325087) (lf 1144036915530023070) (lf 3162431)) (node (lf 11476967587) (lf 1477220814650114056) (lf 132507057873101) (lf 3449251))) (node (node (node (lf 630829) (lf 16912539772) (lf 630829) (lf 630829)) (lf 16040452267) (lf 62128917192781) (lf 68726792364093)) (node (node (lf 85771907383428) (lf 123157785346106) (lf 85771907383428) (lf 85771907383428)) (lf 34638710399003) (lf 6241869853) (lf 3326231)) (node (lf 10805813403) (lf 12819341489) (lf 123709890896033) (lf 3342667)) (node (lf 100617059360931) (lf 8560262142083443769480) (lf 132507192090855) (lf 3441023))) (node (node (node (lf 647175) (lf 15033573472) (lf 647175) (lf 647175)) (lf 12282388627) (lf 14698569923) (lf 69826438225983)) (node (node (lf 819738705199775878) (lf 15436824666) (lf 819738705199775878) (lf 819738705199775878)) (lf 855787295844155546) (lf 139103322218653) (lf 3211559)) (node (lf 2080595991) (lf 13624713411) (lf 130857454854342) (lf 3391835)) (node (lf 32438747504683) (lf 1679437) (lf 9372026984762366017742) (lf 12214902838)))) (node (node (node (node (lf 172037) (lf 17046741118) (lf 172037) (lf 172037)) (lf 7315267629) (lf 8707854109071898132676) (lf 132507057660081)) (node (node (lf 1187977) (lf 15704719384) (lf 1187977) (lf 1187977)) (lf 105015777091751) (lf 136354476007576) (lf 3416479)) (node (node (lf 50031738724379) (lf 17047568510) (lf 50031738724379) (lf 50031738724379)) (lf 1564735) (lf 105785658228184424664121374) (lf 3359031)) (node (lf 10625473221738958618640) (lf 127007486189767) (lf 129758144315562) (lf 3162479))) (node (node (node (lf 1122313) (lf 14630838362) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 13893198023) (lf 25233924152)) (node (node (lf 14161240211) (lf 102266795671606) (lf 14161240211) (lf 14161240211)) (lf 66524279136281) (lf 120410684874907) (lf 3211535)) (node (lf 981871590655615122) (lf 17114325175) (lf 1585320401457348640) (lf 3547567)) (node (lf 801734203301724323) (lf 119311039013063) (lf 139104396091597) (lf 3187075))) (node (node (node (lf 1679505) (lf 10201735192) (lf 1679505) (lf 1679505)) (lf 1450033) (lf 123709085573325) (lf 1711436585126035516)) (node (node (lf 1677910035) (lf 136351925076026) (lf 1677910035) (lf 1677910035)) (lf 1414164371814563866) (lf 6510321693) (lf 3473689)) (node (lf 10805813397) (lf 12819243169) (lf 1013431976714698912) (lf 3375445)) (node (lf 819750800901554310) (lf 181425459019851) (lf 140203907735783) (lf 1105925))) (node (node (node (lf 9961593105864873607174) (lf 1917073) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4094107685) (lf 22817767492) (lf 1720444884026638398)) (node (node (lf 18143619768329) (lf 138553095848026) (lf 18143619768329) (lf 18143619768329)) (lf 4094124077) (lf 1826911) (lf 3424553)) (node (lf 6375596055) (lf 945866985711370435) (lf 130857387475110) (lf 3342685)) (node (lf 102815948431523) (lf 5436448837) (lf 9372026984762097385646) (lf 13422862408))))) (node (node (node (node (node (lf 1335429) (lf 1884165) (lf 1335429) (lf 1335429)) (lf 129205167055019) (lf 100344827939109294114947140) (lf 62129722499121)) (node (node (lf 1433735) (lf 16912449553) (lf 1433735) (lf 1433735)) (lf 169328549068820) (lf 22952001606) (lf 17114579134)) (node (node (lf 10330428900450345582600) (lf 136354475212896) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 8389107757) (lf 6510338127) (lf 3244331)) (node (lf 14966595743) (lf 630853) (lf 136355549880550) (lf 3440993))) (node (node (node (lf 1351813) (lf 10200743943) (lf 1351813) (lf 1351813)) (lf 12684992683) (lf 7449747535) (lf 1085498367919390896)) (node (node (lf 1543675923) (lf 12214255656) (lf 1543675923) (lf 1543675923)) (lf 855785096552530086) (lf 1558297154291458074) (lf 3383707)) (node (node (lf 10404369013426501156891) (lf 139654620758136) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 69823216672815) (lf 140202833862815) (lf 3178809)) (node (lf 15100813471) (lf 1035941177349128326) (lf 7584194605) (lf 3441009))) (node (node (node (lf 900799099506311300) (lf 1916935) (lf 900799099506311300) (lf 900799099506311300)) (lf 7449600047) (lf 16040845519) (lf 136905641238713)) (node (node (lf 172051) (lf 15704965174) (lf 172051) (lf 172051)) (lf 11511308765289750265880) (lf 999919527894007962) (lf 3391763)) (node (lf 6241361947) (lf 140200551866551) (lf 123710025212113) (lf 3408201)) (node (lf 11074289796) (lf 128106595131529) (lf 1135037413930401964) (lf 3441021))) (node (node (node (lf 1679517) (lf 12482723857) (lf 1679517) (lf 1679517)) (lf 11879702701) (lf 132505178579145) (lf 139104127525053)) (node (node (lf 3691175955) (lf 15436677192) (lf 3691175955) (lf 3691175955)) (lf 103916399583387) (lf 105181121531399715726917660) (lf 3244315)) (node (lf 14832607389) (lf 855787295642878112) (lf 565285) (lf 3539285)) (node (lf 89462576903014139050622984) (lf 129207314784459) (lf 140203773485287) (lf 1089553)))) (node (node (node (node (lf 1597575) (lf 16107044869) (lf 1597575) (lf 1597575)) (lf 1053944579064430763) (lf 15906480331) (lf 1657386792527724592)) (node (node (lf 1695919) (lf 10200875032) (lf 1695919) (lf 1695919)) (lf 34638441930775) (lf 188022797156374) (lf 3187075)) (node (node (lf 7969714099905612644488) (lf 16108011632) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12685107357) (lf 69825498701855) (lf 3309873)) (node (lf 12819095703) (lf 112163408068740) (lf 131407546245323) (lf 3375461))) (node (node (node (lf 188423) (lf 12214255623) (lf 188423) (lf 188423)) (lf 12684992677) (lf 6375989319) (lf 2007219)) (node (node (lf 10134659219) (lf 15033172008) (lf 10134659219) (lf 10134659219)) (lf 855784546461073558) (lf 122610379350219) (lf 3178765)) (node (lf 102814874558611) (lf 11732696719070564040734) (lf 1008928926708908190) (lf 3522875)) (node (lf 15100813465) (lf 44535120453641) (lf 8389500973) (lf 3375481))) (node (node (node (lf 630789) (lf 16643981319) (lf 630789) (lf 630789)) (lf 16040468655) (lf 62128917192783) (lf 136905573990584)) (node (node (lf 237589) (lf 139650191573046) (lf 237589) (lf 237589)) (lf 16711622809) (lf 68725987057755) (lf 3211543)) (node (lf 4093878293) (lf 140200551833759) (lf 123710025113761) (lf 3195211)) (node (lf 30239724216359) (lf 7969930299079227113608) (lf 69826572574767) (lf 3359103))) (node (node (node (lf 385041) (lf 14630469649) (lf 385041) (lf 385041)) (lf 1080961229026328720) (lf 8855378520966094717072) (lf 139104060407996)) (node (node (lf 100615985504407) (lf 138551887888456) (lf 100615985504407) (lf 100615985504407)) (lf 102816351084699) (lf 139103053766861) (lf 3244321)) (node (lf 2214846487) (lf 104465954111648) (lf 131407277777063) (lf 3490135)) (node (lf 10920724719606218145800) (lf 129207314768067) (lf 140203773485231) (lf 327685)))) (node (node (node (node (lf 873787397950718084) (lf 16912449541) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234859) (lf 14832738501) (lf 132507192074417)) (node (node (lf 270353) (lf 119856968712216) (lf 270353) (lf 270353)) (lf 1396146674501730326) (lf 136903761928345) (lf 3260675)) (node (node (lf 7969822190145161560200) (lf 16108044400) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16980091053) (lf 69825364451407) (lf 3473717)) (node (lf 1318945) (lf 1468216364308684806) (lf 130857723322570) (lf 3506533))) (node (node (node (lf 1237127) (lf 13422362631) (lf 1237127) (lf 1237127)) (lf 1433647) (lf 14027448519) (lf 16913465589)) (node (node (lf 12013723795) (lf 16643981352) (lf 12013723795) (lf 12013723795)) (lf 8120639543) (lf 121510733373595) (lf 3293453)) (node (lf 120409073901723) (lf 17114325179) (lf 1843297) (lf 3277119)) (node (lf 11476983971) (lf 1477224663142154248) (lf 132507057873069) (lf 3473785))) (node (node (node (lf 9887797121271134814212) (lf 17046683655) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226791) (lf 62128917192777) (lf 208915598770268)) (node (node (lf 85772108734596) (lf 15436562490) (lf 85772108734596) (lf 85772108734596)) (lf 1414164371881812010) (lf 68725718605853) (lf 3375385)) (node (lf 10537361557) (lf 12819341473) (lf 1013431976714764496) (lf 3490125)) (node (lf 127005338427555) (lf 8560262142083443753096) (lf 140203907735787) (lf 3473791))) (node (node (node (lf 385055) (lf 1884177) (lf 385055) (lf 385055)) (lf 12550824099) (lf 14698569875) (lf 210015244632158)) (node (node (lf 819742003734659206) (lf 15705260122) (lf 819742003734659206) (lf 819742003734659206)) (lf 846779546229620890) (lf 1008927827197264028) (lf 3227943)) (node (lf 4228112411) (lf 13624729795) (lf 130857454854310) (lf 3440987)) (node (lf 163830319906859) (lf 5436448843) (lf 9372026984762366017710) (lf 12482723845)))) (node (node (node (node (lf 303109) (lf 139271) (lf 303109) (lf 303109)) (lf 4094009381) (lf 1695823) (lf 132506789224625)) (node (node (lf 1319057) (lf 131951596797976) (lf 1319057) (lf 1319057)) (lf 105015777091735) (lf 136354006106264) (lf 3449251)) (node (node (lf 50031738740763) (lf 136355548954736) (lf 50031738740763) (lf 50031738740763)) (lf 34638576148527) (lf 123710025195727) (lf 3408183)) (node (lf 10625756950164884652048) (lf 127007486173379) (lf 130857655943338) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 15033171975) (lf 40134926082057) (lf 40134926082057)) (lf 4228243499) (lf 14966972619) (lf 25233924152)) (node (node (lf 7748434236364146507923) (lf 109963377180726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3825541145) (lf 999920078253867210) (lf 3244303)) (node (lf 1286173) (lf 17114325167) (lf 12986944728738600452128) (lf 3211591)) (node (lf 3020234789) (lf 128107132035271) (lf 139104396091565) (lf 3219847))) (node (node (node (lf 1286277) (lf 327697) (lf 1286277) (lf 1286277)) (lf 62125695688749) (lf 123709085573321) (lf 1711436585126035516)) (node (node (lf 30238650343447) (lf 138550948364346) (lf 30238650343447) (lf 30238650343447)) (lf 105016045559987) (lf 68725987057741) (lf 3490073)) (node (lf 12684894365) (lf 12685090993) (lf 1013431976446263456) (lf 3391829)) (node (lf 1035923583015338118) (lf 120410416455883) (lf 132507192058063) (lf 1089543))) (node (node (node (lf 1302673) (lf 16107044881) (lf 1302673) (lf 1302673)) (lf 4094107669) (lf 22817767444) (lf 1720444884026638398)) (node (node (lf 31338296188951) (lf 139652607492186) (lf 31338296188951) (lf 31338296188951)) (lf 4094124061) (lf 6510338139) (lf 3457321)) (node (lf 6375858207) (lf 1613893) (lf 136905372803303) (lf 3318163)) (node (lf 129204227498147) (lf 6241787981) (lf 9372022478413690945710) (lf 14630469637))))) (node (node (node (node (node (lf 1597573) (lf 1884293) (lf 1597573) (lf 1597573)) (lf 129205167022243) (lf 14027432139) (lf 1657386792662171728)) (node (node (lf 1695879) (lf 16912621692) (lf 1695879) (lf 1695879)) (lf 169328817504276) (lf 22952001558) (lf 140203706269886)) (node (node (lf 119307817394327) (lf 138553498501216) (lf 119307817394327) (lf 119307817394327)) (lf 8389107741) (lf 8523620447) (lf 3309867)) (node (lf 10671579287) (lf 112713432342723) (lf 131957033582792) (lf 3473761))) (node (node (node (lf 1613957) (lf 10201653272) (lf 1613957) (lf 1613957)) (lf 15906218155) (lf 5302214727) (lf 1085498367650955440)) (node (node (lf 1812111379) (lf 12482723880) (lf 1812111379) (lf 1812111379)) (lf 855785096552530070) (lf 1558296054712582170) (lf 3178761)) (node (node (lf 87421711769747) (lf 139654889193596) (lf 87421711769747) (lf 87421711769747)) (lf 69823216672799) (lf 140202699612367) (lf 3359035)) (node (lf 10805813401) (lf 1646665) (lf 68727060930637) (lf 3457393))) (node (node (node (lf 237585) (lf 1917063) (lf 237585) (lf 237585)) (lf 11879702699) (lf 8781650092566125297862) (lf 136904835801273)) (node (node (lf 1946361877) (lf 131953610063926) (lf 1946361877) (lf 1946361877)) (lf 12416639129) (lf 1810525) (lf 3490067)) (node (lf 2214830101) (lf 140200551866543) (lf 123710025212065) (lf 3424585)) (node (lf 94569074278532) (lf 128107668971721) (lf 1135039063399170220) (lf 3473789))) (node (node (node (lf 1679533) (lf 12483436602) (lf 1679533) (lf 1679533)) (lf 132503030849709) (lf 132506252353741) (lf 139104597410012)) (node (node (lf 3691241495) (lf 15705112648) (lf 3691241495) (lf 3691241495)) (lf 105015911276715) (lf 123709890977997) (lf 3277083)) (node (lf 8117414157133615939732) (lf 104466222612656) (lf 7315431461) (lf 3359063)) (node (lf 10920724719606218145828) (lf 120410416439491) (lf 131407411994831) (lf 1187973)))) (node (node (node (node (lf 1335443) (lf 16107217008) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 14027432133) (lf 132507192107241)) (node (node (lf 927837191354318982) (lf 100065759117336) (lf 927837191354318982) (lf 927837191354318982)) (lf 34638307581975) (lf 136904298930377) (lf 3195139)) (node (node (lf 7969822190145161576596) (lf 16644882552) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16980091067) (lf 6376087631) (lf 3375413)) (node (lf 14966579351) (lf 112163609419908) (lf 131407546245291) (lf 3391845))) (node (node (node (lf 319495) (lf 12214919222) (lf 319495) (lf 319495)) (lf 15906218149) (lf 7449731143) (lf 1728691)) (node (node (lf 10403094675) (lf 1884200) (lf 10403094675) (lf 10403094675)) (lf 1515577) (lf 122610379350171) (lf 3195149)) (node (lf 120407060603027) (lf 12819325111) (lf 1144037465621479582) (lf 3178813)) (node (lf 8264866511433774596240) (lf 44535120437257) (lf 13429788193594314162220) (lf 3408249))) (node (node (node (lf 368669) (lf 16644104312) (lf 368669) (lf 368669)) (lf 11745452199) (lf 53331750395977) (lf 136904768684216)) (node (node (lf 86321931657363) (lf 109963645616186) (lf 86321931657363) (lf 86321931657363)) (lf 136351858475160) (lf 6241869901) (lf 3227927)) (node (lf 6241361941) (lf 9371806279240076607646) (lf 123709890961617) (lf 3244363)) (node (lf 1324083581899038726) (lf 8560226109437932765320) (lf 1648379043718479918) (lf 3383707))) (node (node (node (lf 647185) (lf 14630920282) (lf 647185) (lf 647185)) (lf 12550856883) (lf 8855446076609906966672) (lf 1139544861982818492)) (node (node (lf 100615985488019) (lf 139651399532616) (lf 100615985488019) (lf 100615985488019)) (lf 855787295844221098) (lf 139103053766813) (lf 3277089)) (node (lf 4228128799) (lf 103366442483872) (lf 128108608413863) (lf 3539287)) (node (lf 10920724719606218129416) (lf 981897982156300482) (lf 140203773452495) (lf 1089576)))) (node (node (node (node (lf 1089541) (lf 16912523388) (lf 1089541) (lf 1089541)) (lf 3288703013) (lf 15906480325) (lf 132507191877809)) (node (node (lf 401425) (lf 123155503644696) (lf 401425) (lf 401425)) (lf 105015777091763) (lf 136354476007624) (lf 3326211)) (node (node (lf 1269787) (lf 16644915320) (lf 1269787) (lf 1269787)) (lf 16980091037) (lf 8523604047) (lf 3506485)) (node (lf 53328528793625) (lf 113812943986883) (lf 130857723322538) (lf 3539301))) (node (node (node (lf 1368199) (lf 13422878792) (lf 1368199) (lf 1368199)) (lf 3288719399) (lf 14966989007) (lf 2039929)) (node (node (lf 14161207443) (lf 16912449576) (lf 14161207443) (lf 14161207443)) (lf 31339772715033) (lf 122610245066907) (lf 3326221)) (node (lf 120409073868947) (lf 12819292335) (lf 53332555735073) (lf 3309887)) (node (lf 12013854883) (lf 1477224663142137864) (lf 139104127639757) (lf 3506553))) (node (node (node (lf 1286289) (lf 17046757502) (lf 1286289) (lf 1286289)) (lf 16040452263) (lf 101553310987325458780586000) (lf 208915598770236)) (node (node (lf 1237015) (lf 15704997946) (lf 1237015) (lf 1237015)) (lf 1414164371881811994) (lf 6510321741) (lf 3408153)) (node (lf 12684861595) (lf 12819308721) (lf 8302034753247350751392) (lf 3211601)) (node (lf 127005875298467) (lf 1663051) (lf 132507192090831) (lf 3506559))) (node (node (node (lf 647199) (lf 1884305) (lf 647199) (lf 647199)) (lf 12550824083) (lf 119860928987282) (lf 210015244632126)) (node (node (lf 1253401) (lf 131956025983066) (lf 1253401) (lf 1253401)) (lf 855786745484361882) (lf 1135028616763637916) (lf 3309863)) (node (lf 6375596059) (lf 14161600707) (lf 127558852591782) (lf 3490139)) (node (lf 102816082665643) (lf 5167996997) (lf 8855513644349823500462) (lf 12483338298)))) (node (node (node (node (lf 565253) (lf 1187847) (lf 565253) (lf 565253)) (lf 7315365933) (lf 5436465227) (lf 1085498367919587536)) (node (node (lf 1450129) (lf 136349643374616) (lf 1450129) (lf 1450129)) (lf 101717107859607) (lf 1794139) (lf 3482023)) (node (node (lf 50031738707987) (lf 138554572243056) (lf 50031738707987) (lf 50031738707987)) (lf 69823216705591) (lf 140202833862875) (lf 3424567)) (node (lf 10805829789) (lf 927851487757353094) (lf 1941613) (lf 3309935))) (node (node (node (lf 79790579942186610048679940) (lf 15033491552) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449468971) (lf 16040714443) (lf 25233924152)) (node (node (lf 1220629) (lf 119858981978166) (lf 1220629) (lf 1220629)) (lf 8120639529) (lf 999920078253867162) (lf 3260687)) (node (lf 2214830107) (lf 17114325151) (lf 1585320401457250336) (lf 3227975)) (node (lf 3020234789) (lf 128106595147913) (lf 1135039063399416012) (lf 3375485))) (node (node (node (lf 1417349) (lf 1187880) (lf 1417349) (lf 1417349)) (lf 62125695688745) (lf 132505178595529) (lf 139104664527069)) (node (node (lf 2080579607) (lf 139650460008506) (lf 2080579607) (lf 2080579607)) (lf 105016045559979) (lf 68725987057693) (lf 3522841)) (node (lf 14832378013) (lf 12685090977) (lf 1013430876934635680) (lf 3424597)) (node (lf 26940786663461) (lf 129206509478091) (lf 132507192058031) (lf 1106053))) (node (node (node (lf 1433745) (lf 16107315312) (lf 1433745) (lf 1433745)) (lf 4093943829) (lf 22817570836) (lf 140203773386943)) (node (node (lf 10330428900450345598996) (lf 15436873824) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 8389107771) (lf 53332690034767) (lf 3506473)) (node (lf 10805829787) (lf 5167980613) (lf 132506789404873) (lf 3342687)) (node (lf 129205167038635) (lf 6241755205) (lf 1974385) (lf 14630821978))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24a609c800300d1 0x1f12495c3730b29 0x24be32a892d8d3a 0x1aea498c6bb00f5) (w 0x403d868f0f7a 0x24d61f3837a9267 0x19da49bc38311c5 0x16dc0344939863e)) (q (w 0x1eb431c493b8b72 0x24fe3b3893d8d4a 0x1ab24a0c7cf0e35 0x250e02a868b0f76) (w 0x31406689458002 0x25261f6859a928f 0x3144a5c68b0001 0x1a44357494d8d1a))) (q (q (w 0x1aec4a7c0550d5f 0x254e12a81ba92a3 0x1674118840d00d1 0xc4c49d49558b2e) (w 0x2566276806892af 0x256e23a84730029 0x250e00081c31285 0xa0a4aec6a50eb5)) (q (w 0x19a24afc69b0e22 0x163c33f82f10c5a 0x258e4ae876692c3 0x32c4b2c48708fa) (w 0x25a6070829292cf 0xbc24b5c69f0f25 0x4dc25f496d8666 0x25c6065889692df)))) (q (q (q (w 0x1e3c4b9c7c30f5d 0x25de2f0868092eb 0x11ec1c8837d06f5 0x18bc17184be92f3) (w 0x25f6206866692f7 0xab415282cb01e1 0x260620684c292ff 0x23a4c1c20105ed)) (q (w 0x174c2ce498584b2 0x2626103859c930f 0x262e2f88443011d 0x24c2c4431309) (w 0x25f2347c6910d1e 0x124c32646918816 0x263617f828092fb 0x263e1d98421076d))) (q (q (w 0x263a4c8c57d0c91 0x1c424c7c01f0032 0x264e31f897392e6 0x1cfa4cac5db0c4d) (w 0x266635e89978f56 0x266e3b587b30fa5 0x19024cec4850cfa 0x1d2a4cfc69f0f6a)) (q (w 0x267c37e474b8d42 0x2686164864c933f 0x268e00e801b0509 0x1c9a4d2c7ad0c81) (w 0x269e16a87278d4a 0x26a634d87111345 0x18cc4d5c2c90c95 0x1bd63d586f4935b))))) (q (q (q (q (w 0x26be13982710029 0x1e924d8c7a90f69 0x18fa4d9c7b10f66 0x1684406497592ea) (w 0x26de3e787cc936b 0x25ac38a49b98f5a 0x26f63e1875c9377 0x1d8c4dfc78b0e2d)) (q (w 0x270e23f82851383 0x27163c987a90ec1 0x1a843b149c788fe 0x1f0c38882849393) (w 0x18f24e5c63f0f5e 0xc5403449cd9372 0x27463d7863c939f 0x1c624e9c75d0d36))) (q (q (w 0x6c4e546a38d46 0xfb42624719803a 0x27564c982809397 0x7aa4d8c9b10df9) (w 0x140433c499f933e 0x27664a0870e93af 0x276e00f801b08fd 0x1ebc4eec7c30f81)) (q (w 0x2786320865913bf 0x19d24f1c5db0d05 0x279638786a50f9a 0x1bf24f3c4d90905) (w 0x1d8c4ed46fd8d3e 0xa9a4f4c7170d42 0x172c33a49eb84de 0x1214217867493db)))) (q (q (q (w 0x27c64dc867893df 0x27a414249f38c7a 0xbc24f4c01d0036 0x141c4f949f5861e) (w 0x27d613789f493ef 0x1b8a07ec0fd13d1 0x48c35d86e38f7a 0xbe433549f980f6)) (q (w 0x19da4fec4c713f7 0x1b824ffc6790862 0x13ec4f946e18f76 0x280e34e87b09403) (w 0x1a236ec78b0db9 0x1f0c3c74a058b7a 0x281e22a880c8f1f 0x13ec504c9cd0ce9))) (q (q (w 0x1c463e187109417 0x283635087b70c79 0x14fc507c4250ce9 0x1f32509c50b1423) (w 0x1a843e4495d92ba 0x1e1250ac7630cb2 0x9540474a178d3a 0x286e38886d69433)) (q (w 0x19dc49ec93d0f99 0x287e2f78680943b 0x19e2510c4430c4d 0xcbc4f54a238a0e) (w 0x4144d486d693d7 0x1fb24d4c01b0032 0x3f607e89a9057a 0x276a4d4c92d0ebd)))))) (q (q (q (q (q (w 0x1c4a50ac4d9142a 0x16ec5024a25925a 0x28a65128658944f 0xbda37dc7b30df5) (w 0x168432a4a2b826e 0xeda517c7c5145b 0x1f0c3c145378a6e 0x1292519c75d1463)) (q (w 0x115429f4a3589fa 0x28e617f82d6946f 0x1a6603d86990d85 0x1b0e00f801b13cd) (w 0x1ba24f3c423141d 0x195a507c6cb0f76 0x116c20d4a3b8b42 0x1afc3ce8734947b))) (q (q (w 0x201239ac07b0652 0x285c29c4a3f8afa 0x1d9a520c4550ebe 0x258c2424a438f9e) (w 0x291e3d9876a948b 0x281a524c99b0909 0x1f345114a07947e 0x1f1432a4a4b8d4a)) (q (w 0x28fc4da8568949b 0x293e2ea8680936b 0x1a6c3a28a07076d 0x276c3fc88010eba) (w 0x26d2503c4950926 0x18cc40a801f003a 0x29464db87be936b 0xac43f64a538caa)))) (q (q (q (w 0xbfc3fa89eb0fe2 0x200415780d7142a 0x205407e87e90926 0xabc325864f0c66) (w 0x1a943b38484942b 0x7c00c8a0694ab 0x1a7c3b089da940f 0xabc32689b50f26)) (q (w 0x3f43f48a15140e 0x1eba4dac81113d2 0xc7c5114a07937a 0x295e27e853a942b) (w 0x1d2252cc1cb0af5 0x280c31c47498f52 0x297649e867894b7 0x1ebc31c4a5f8a0e))) (q (q (w 0x1d74531c69b14c3 0x276a533c47f14cb 0x93430f4a6594ca 0xad438c4a698c52) (w 0x57c20c8a0494d7 0x29b62e48674940b 0x1572537c39b0ae5 0xcec3424a718922)) (q (w 0x2566277895894e7 0x29d60c0818d06d5 0x41615e803d0209 0x199c334831512b1) (w 0x29e618b866a94ef 0x16f42dd895900d2 0x177c3134a7b94ee 0x29fe20a838c94fb))))) (q (q (q (q (w 0x106403484f30b89 0x1a1419f89849503 0x1a441f74a838d02 0x6ac2798558950b) (w 0x177c0ea8574950f 0x273e18b89ce9513 0xa1c15782f906dd 0x174c48b4a8b850a)) (q (w 0x10241c64a8d921e 0xaf41424a8f86e6 0x199a548c0cb0382 0x18c41bc8a850962) (w 0x1b043be879e950b 0x21aa549c07b0b9e 0x298c3e04a95879e 0xa0a54bc65514c7))) (q (q (w 0xcec1b64a998196 0x2a764e4847c9537 0xdaa54fca9b10c5 0x252a550c31b05f2) (w 0xb0c42f494b8d1a 0x2a5e26c8a969547 0x216c552c0cb08f9 0xcd41b54aa7892a)) (q (w 0x2aae49787b09553 0x220a556c2c10c79 0x2741b54aaf8c72 0x13ec2ad4ab1813e) (w 0x1ab635680549567 0x265255ac4fb097d 0x218a4cac0a1013e 0xcec3414ab78676)))) (q (q (q (w 0x2aee1c1886a9573 0xa0a55ec0cb08fd 0xad454f4abf818e 0xa52560c09f013a) (w 0xe442444ac381c2 0x25464a8807a958b 0xeae24483ab0201 0x25124cac57d1329)) (q (w 0x1f8c04880c30192 0xabc3204ac7903e 0x2b2e26c86549593 0xc7c1b5830f10cd) (w 0x11543034acd8636 0x24b64968790959f 0x19d2568c0e110b5 0xfc42614ad38a0e))) (q (q (w 0x2b5e1f884c495ab 0x13d256cc4e90cd5 0x15da56dc05b00ae 0x75c2bd4add83ae) (w 0x2b863e28aca95bf 0x11f2571c5071115 0x199a572c69d0ebe 0x218a573c4c70b3e)) (q (w 0x17243404ae98592 0xa9c18d867895d7 0x11d409c4aed90c6 0x2bc6521870e95df) (w 0x14e24ecc9d90525 0xe0c23d4af389fa 0x189257bc86b15eb 0x28404f85d50b62))))))) (q (q (q (q (q (q (w 0x2bee1a8864c95f3 0x8240dc8a850b29 0x1a0c334859705be 0x20403f80590c66) (w 0x121c57882828373 0xaec16fc0e10196 0x2a1617c833b10c6 0x3843528767090d)) (q (w 0x2bec4414af18eb6 0x2c40694a85950a 0x3d2058c0570fce 0x43408a829d016e) (w 0x27404d807d1046 0x13ec542885b0162 0x28343b6429d8c56 0x220c542c487141b))) (q (q (w 0x3d457dc2af0596 0x43408a80d7016e 0x26c03e88230162 0x2dc0784afd813a) (w 0xa0a57fc07d1046 0x3842434b01855e 0x11f44e08b009607 0x2a924e0c2f90196)) (q (w 0x2c063b386a50eb6 0x2bf442d89c106d9 0x131c04f809d053a 0x1f4040853309f6) (w 0x16c02b84f50a86 0x274c23e429d8956 0x27c04e836e9383 0xa6c2bd887695fb)))) (q (q (q (w 0x1214070839110c6 0x1d9c27d867f090e 0x2bf4558875b0d4a 0x2c4086429b954a) (w 0x27404d829b10b6 0x2ac652187ac8537 0x26c0588afb0229 0x2dc07a8aff013a)) (q (w 0x150c14e829b01ae 0x15c255853309ea 0x20403e882300b6 0x121a14dc4fb098e) (w 0x2b2408a429d92c6 0x2b416681148957 0x26c03e882301ea 0x34c08a4ac9813a))) (q (q (w 0x1f9c56480eb0596 0x2b2604e809b00ae 0x35c564896710b5 0x12aa4b3c4c709f6) (w 0x32c352885b0f5a 0x121c4b28767017e 0x27404d89671106 0x12ae06b84fb098e)) (q (w 0x1d9c24380e115d1 0x11f44b2c75b0d4a 0x70414249678196 0x1d8c35087171593) (w 0x43405f885f08fa 0x27404d896710b6 0x12ac27d84c7055e 0x259e522847c8d43))))) (q (q (q (q (w 0x29161428a9d0e2d 0x1d9c3e68b0315d9 0x11f4445875b0d4a 0x13e427b80cb0a3e) (w 0x15c326862d0c66 0x216c27d84c700b6 0x12ac04e86a10226 0x285c3d846a18136)) (q (w 0xabc05f89c0942f 0x27404d8113021a 0xabc15d8a9e953b 0x2a9254fc09f013a) (w 0x2bb63d7869b0eba 0x2a7442d8a9f0c7a 0x131c040807d0a62 0x2bee35088830956))) (q (q (w 0x216c57ecaed0c71 0x220c25584c7153a 0xf3a255c5430d42 0x16c3f383a5071a) (w 0x28404d80811046 0x12144b1847a8d43 0x2a7614d863092c7 0x2bfe3b6878b0e41)) (q (w 0x2a9a582caf1154d 0x259642d849912ca 0x6dc1cf857710ed 0x2c1e04088230026) (w 0x1d6c52ac39114a9 0xe0c43b847b0aee 0xb2c4358b0703b6 0x208c3238965092a)))) (q (q (q (w 0xb9c104496580fe 0x1fc02c86830b3a 0x2c1c2f28876960f 0x2c1424c4b0790f6) (w 0x218c07a810b10b6 0x2c1c007827101a6 0x208c02b87e712ca 0x131c04e809b00fa)) (q (w 0x1ba40cd853a960b 0x334000868b0d1a 0x121c23e80a501ce 0x1a743b3875d0f0a) (w 0x1ebc3d886a50d36 0x207c3f180910f5a 0xad4345c63d10c6 0x13ec263827110c6))) (q (q (w 0x126c07b888310e6 0x1a2a346c4ab15f6 0xad414584fb098e 0x25e4242468b9106) (w 0x1a9434d87670eba 0x1a2a34ec7ad0f5e 0xabc560468b81ee 0x5434e863d0d4b)) (q (w 0x1f9c345886304e6 0x220c27d84c71046 0x2a74582849b0d1a 0x21cc57d829b09f6) (w 0x204255852d095a 0x1614350429b80fa 0x17944b082090026 0x2be424b85950b36)))))) (q (q (q (q (q (w 0x21ec319865f0cc6 0x12b457d807f00b2 0x204255852d095e 0x13da14dc29b00fa) (w 0x15c14d84f90a3e 0x12ac298429b80b6 0xa6e040807d0536 0x11ea255c2b50c75)) (q (w 0x1c7a331c7d71392 0x115429c468b8f66 0x1a7606582848d1b 0x1ea350ca170c71) (w 0x1d7457a471f9332 0x29b42ca49798d36 0x2a7649e86749333 0x16c4050809f0c51))) (q (q (w 0x2bee2e486829583 0x1e9c34f87870a71 0x27c04e8a9a8d3f 0x2a6e0e082808f0f) (w 0x219a582c9dd0f05 0xc6c1b64b07865e 0x2aac31d4b098cf2 0x195452886749617)) (q (w 0x2c3e5288658961b 0x7043e586a30501 0x16845554b118cb2 0x1952589c63b1557) (w 0x82a34dc69b0f82 0x17543124b15836a 0x35c2434b1790f6 0x2c6e17f86589633)))) (q (q (q (w 0x27419d82c906d9 0x2b441494b1d813e 0xa02568c2af059a 0xbb42624a299452) (w 0xbb631783ed1292 0x2b5e008813715ad 0x218a3c4c78b0f11 0x1bbc0cd4b1f94e6)) (q (w 0x2c8603d86bf0f3a 0x1902591c7b10c71 0x2bb442d4a9f953e 0x2aee2488aba95db) (w 0x1f0c3ae847b15da 0x2b6c263863d0f5e 0x1f4c5844aed8d4a 0x27c04e8b230f66))) (q (q (w 0x2c26576888b055e 0x11ec1fbc3f707b1 0x1ec35d87bd0e9a 0x121c122842f02f2) (w 0x128c33a8679090a 0x1d743b987d30ece 0x1eb43e187b30f9e 0x2c2431e87af0f62)) (q (w 0x2442638aed1116 0x18e235dc86f103e 0x1af403d4aab9556 0x38455d885a8d7b) (w 0x11ec342831b0526 0x1f0c3e7875d0e36 0x1a9431e87af0f5a 0x1c6e43785111116))))) (q (q (q (q (w 0x18e455dc9790f5d 0x222c38d8b1e95db 0xa6c26386bb0a22 0x11da35dc86f15b6) (w 0xa4a23bc00f0026 0x292433a471b95fe 0x2c262f2887a9493 0x15a258fc68110ee)) (q (w 0x2c962cf8b238382 0x29b443d885f0b2a 0x222c28884a307ae 0x1dc43e68793163e) (w 0x1d6c3b087cf0f52 0x123c435838308f6 0xa6c26386bb1106 0x11ea35dcadb10de))) (q (q (w 0x26fc141479393a6 0x281c23d47638ec6 0x1ea43d349bf8c72 0x1ea63ea860b0f4f) (w 0x188c4e9c5d310f5 0x2b6e050809f0b3e 0x2b3604f809d1599 0xc6c5668ae906d9)) (q (w 0x19d2566c09f013a 0x176c3404ae99372 0x1aec2ae84f4963f 0x28404e805700b6) (w 0xc6c33b46bb8536 0x2ca61c183b0964f 0x17943404b2b88aa 0x1f9c41189ae965b)))) (q (q (q (w 0x2cbe539888a935f 0x15c598c0b90271 0xa6c3424b3380fa 0x2cde18d836a966b) (w 0x1c8a59cc5a10c0d 0x52429d47238e76 0x167c4e986248293 0x1d1a4e9c0a1013e)) (q (w 0x1ecc36c47478f66 0x1e2c3eb86748db3 0x1ecc3c84b3b8eda 0x2cf631986488f23) (w 0x1a3259fc26f0c61 0x2d0643f888b0a0e 0x1d743e18783165a 0x13a4439838308f6))) (q (q (w 0x21ec35d829b098e 0x2d0e2c0886b0afa 0x2d16303869b0f45 0x11ec497c92f0ebd) (w 0x221c5a3c5a10706 0x160443f886b1686 0x171a5a1c4c70afa 0xe7c1f685950c4e)) (q (w 0x1ecc3af4b498ae6 0x174c5a3887e8ebf 0x16c26383a71692 0x27c02c88230102) (w 0x13a44438b430142 0xe325a4c87b0d76 0x123c1e983d50732 0x1f9c02d8b4910d6)))))))) (q (q (q (q (q (q (q (w 0x2d265a180a10136 0x2d2402b805b09f1 0x1f3c3b384889697 0xe4442d875b01c2) (w 0xf541e78495154e 0x2d02553c0a10136 0x174c2f2875d1462 0xe7c1c1857308f6)) (q (w 0x26bc4318aa710d6 0x208c040805b071a 0x2b8c4b24a318fce 0xba459a86490c96) (w 0x28c41f684c51666 0x21ec14d84c70c62 0x1aec5a488731686 0x166c33282f492cb))) (q (q (w 0xe4454a4a31840e 0x1dac3c084850d1a 0x1f4c3e687b30f9e 0x25fa3e6c0a10136) (w 0x19e4431831b03ae 0x2b0443f87cd142a 0x1f4263888b0a0e 0x11d45a488731686)) (q (w 0x219c02d8473071a 0x256c25884b31462 0x259431787e71046 0x2cb443d86bb1696) (w 0x13e23e6c87b0536 0x16c5a487cd0c66 0x11f23e6c87700ae 0x1e74368482381f2)))) (q (q (q (w 0x256e03d80e90d7e 0x259614d8b2d10f5 0x1cfc3d586ed0335 0x10840b68147072a) (w 0x121424385390a76 0x1bb607b881f0122 0x1bb428389651115 0x1d743c2876708fa)) (q (w 0xe0c3e187b30f9e 0x26fc3d787b10f5a 0x21cc44184c70c72 0x21dc35d87cd09d2) (w 0x141c59788628ddb 0xe44244848501c2 0x1f3c43583cd0ece 0xdf41c1885b0936))) (q (q (w 0x18e44df86ed0f5a 0x21cc050809b098e 0x1f3444186bb09d2 0x1eec3cd449b8536) (w 0x21fc2bf8ada8ddb 0x21ac3e086550b42 0x26fc3d783830f86 0x1f3444184c70c72)) (q (w 0x126e43b849b110e 0x1cfe0118161144d 0xa023aec37307e1 0x1eec35c47679376) (w 0x13041bc83f08d73 0x213c0474379897e 0x2596187866a8f37 0x233a4bfc4110c49))))) (q (q (q (q (w 0xcf434149bb95ea 0x178c1a386829463 0x286601b8a18952b 0x11aa553c38311c1) (w 0x3b41534ac18826 0x10842424ae38672 0x2cce282853f165f 0x2cd627884f300d1)) (q (w 0xe7c21a84430c45 0xc9c28c86789683 0x137c0a486589687 0x122a0a4c7c50f0a) (w 0x170a5a4c63d1562 0xab25a5c06500c6 0xc7c16b4b4d83ae 0x2ee05d8630969f))) (q (q (w 0x16fe2df80670b81 0xbdc177815712a9 0x72c06b82aa8b83 0x195c4ee87a296a3) (w 0x189a5aac60916a7 0x16c431a4b5788d2 0x69409a819296b3 0x5fc0a981ae96b7)) (q (w 0x2d7e10382ee96bb 0x82a54ec5011539 0x2d8617882f304ea 0x195a5b1c5e50d11) (w 0x14ea5b2c7c30f82 0x133432a4b67898e 0x6dc0da82ee96d3 0x71e0d981c696d7)))) (q (q (q (w 0x2db6057815501a5 0x121a5b7c4950c9d 0x19a23b5c7b30ed6 0x8141774b71861e) (w 0x154357870a96e7 0x2dd60d5836a8d5f 0x122a147c28f01fd 0x384159829515fe)) (q (w 0x2dde0c2836c95ff 0x2de631084130c4d 0x1f063e187c11475 0x1ad25bdc5110909) (w 0xa0a35ac0550efa 0xc944a84b7d829e 0x2e06286867896ff 0x90c1484b83864e))) (q (q (w 0xc1c32c4b85848a 0x147c3424b8789be 0x1ae635c807a9713 0x1a25c5c1ff05dd) (w 0x19aa5c6c5b30b6a 0xbc2502c669140a 0x5641784b8f8316 0x2d965b287ae9723)) (q (w 0xda257fc50715fd 0x1ecc3894b9382a6 0x2e560af84f48e27 0x25a25b2cb650c79) (w 0x179c2ca4b978566 0xff43034b9987d6 0x2e763198b709737 0x2c9a5cfc5b10cd1)))))) (q (q (q (q (q (w 0x6b424e4b27939a 0x19e25d0c55b0aaa 0x1ecc3e98ba38a22 0x2b623d8c63b0f62) (w 0x28141b747b3861e 0xfac25e4ba5861e 0x2a3e0138a8e974f 0x2db23aec4090eb9)) (q (w 0x2745ae4b6d8046 0x71601281c496bb 0xe221c7c027071d 0x9c1c64389804e) (w 0x77601b81dc871b 0x3520e4c0250391 0xd407a40d58046 0x76e01b81da81eb))) (q (q (w 0x3c2079c03501e5 0xe44c240f1806a 0x6be04e81ae930b 0x9b2021c0330085) (w 0x8c069426d813e 0x34601180d081a7 0x11ba236c0a108d9 0x284235446f8142)) (q (w 0x116019804488d7 0xe8a1c5c0270715 0xe41d043a38072 0xe7e01c839e8743) (w 0x11c21d2c0390749 0x9c53f44718142 0x2b060508ac094ff 0x11620e3c223038d)))) (q (q (q (w 0x6401f42238132 0x10600c8040807f 0xe5222bc09908ad 0xbc0e843958062) (w 0x73e01781ce83a3 0x672074c02d01d1 0x2540cd419d812a 0x98e04b82628337)) (q (w 0x2b8a22cc0391315 0x9c45a6498b858e 0x2d36319866695c7 0x2b5a541c0391505) (w 0x2e405d4ad788ea 0x2ee01c8b408173 0x2412502c09d1409 0x1a4c0004b418c7a))) (q (q (w 0x1a5634a80008d27 0x152000c6970001 0x1ac402a46978d66 0x15635b80548d63) (w 0x1ea359c6bf00f5 0x1b1c055407b8d82 0x1afe36480aa8d6f 0x1012055c6c50155)) (q (w 0x1e2c3b644058eaa 0x1b163c587768d83 0x101235bc78b0d6d 0x1cec36f44058f16) (w 0x1b2639d872c8d8f 0x1dc235fc73b0d7d 0x1f0c39446df8f9e 0x1cb63e187728e53))))) (q (q (q (q (w 0x1b2a055c7c30155 0x1eec38046cb8f76 0x1cce3dd87328e03 0x1d32381c7bd0e05) (w 0x1ef43bc473b8f7a 0x1aae3d586aa8e9b 0x1a4a367c7ab0d9d 0x1e743a846938f56)) (q (w 0x1a563ce86948ea3 0x1aca34bc79d0d2d 0x1df437846b38f3a 0x1ee3be807a8de3) (w 0x2369c7390da5 0x1ce402a40018e72 0xd601a801480ab 0x52043c0870029))) (q (q (w 0xa400a47398fb6 0xce01980148053 0x5201bc0370029 0x20c00a40398072) (w 0x21604280148107 0x523aac8210029 0x20cc00a476d9076 0x1dce41580148ee3)) (q (w 0x523bbc8430029 0x20dc00a4779904e 0x1e2e42380148efb 0x523cec8570029) (w 0x20fc00a47ab909e 0x1ef642980148f77 0x523e1c82f0029 0x2404740159096)))) (q (q (q (w 0x2e005808e8013 0x23a006c00d011d 0xac01f408f8fbe 0x1060158040807f) (w 0x10201fc093007d 0x8402140418126 0x11601080448087 0x1ce2012c025038d)) (q (w 0x1f7401441c7802e 0xce01080328053 0x23a39cc7e50ea9 0xcbc4fa408f8fce) (w 0x1db63ff876c8eab 0x1dca3b8c7f70ee1 0x201c3bb47738fde 0x1de63f587788eef))) (q (q (w 0x1e2a3bec7fb0ef9 0x206c3ce478b9016 0x1eae40987aa8f3b 0x1ef23ddc8030f75) (w 0x1fcc3e147bd902e 0x5640780148f87 0x1f3e2ca82270b39 0x26323edc3ed06f5)) (q (w 0x1f3c2e347df8382 0xdc2bd48218b2a 0x19409c48278072 0xd401b82aa9057) (w 0x289432b482f84f2 0xbfc2d087df1067 0x20ee1108596906f 0x22fa41fc26d0456))))))) (q (q (q (q (q (q (w 0x236a421c89501c2 0x9e2423c8b5106e 0x1a2425c003000a 0x112427c8131106) (w 0x63c07a48538136 0x27d60c780f090af 0x2ea604380830a61 0x14ae297808b0a55)) (q (w 0x19e2297c0890a61 0x168448a4bab863e 0x2ebe0c58138975b 0xe925d8cbab1189) (w 0x15fc2b94bb38882 0x16743e78208976b 0x16525dbc08d087a 0x2e342cb4bb9971a))) (q (q (w 0x2eac4924bbb840e 0x15ea5dec8c911b6 0x95c0dd4bbf83aa 0x6140d74bc184a6) (w 0x242426688fc9787 0xb0c01e81ee978b 0xaec15c888c978f 0x2294161888e8573)) (q (w 0x38424542b98572 0x114c22689509793 0x2f3610385c09797 0x2f3e48484fd11f9) (w 0x2f3c283851111e1 0xa0416984a4979f 0x1ebc38882d38e5a 0xafc0e084c90c7a)))) (q (q (q (w 0x19e446088a5117e 0xad44524bd19756 0x2f5631d8bd3857e 0x2f465e887d31406) (w 0x14ec50984d712a1 0x72c58c82aa97af 0xd9c5ecc25b03ce 0x1bf40e0828105f2)) (q (w 0x1c443d68a430f6a 0xf625edc63d0f5e 0x2944994bdd8e76 0x1324243842f08fa) (w 0x217441488ab090a 0xc844d18bdb115a 0x26dc33c86750646 0x1eb44de87111486))) (q (q (w 0x24ca5edc63d0f5e 0x128c29c80a7083e 0x1cb43c4847d094a 0x13243d787b7137a) (w 0xc8c190863917bf 0x20a43f6885d0cf2 0xafc45688ab127a 0x1b8c4984bdb97b6)) (q (w 0x48420f824517c3 0x14ec0a380a702e6 0x128c24386790a72 0x26dc3c4847d094a) (w 0x1edc4de872d1486 0x18e454e87af0f5a 0x20c443288d10992 0x2f6e5ed8be391a6))))) (q (q (q (q (w 0x1c3c36f83d90945 0xbe44e7828107e6 0x65449883690e76 0xc8c29c853b13ce) (w 0xb4a5f2c6790642 0x2f943c287830e26 0x1d7c3ba42d38cf2 0x4fc0a384a508fa)) (q (w 0x279c35986ef0336 0x2f9626485390a76 0x1294053842f1265 0x291c396847d090a) (w 0x2f943c287830ebe 0xc8c19082d3057a 0x13240e086790cea 0x2f9e374819a85a7))) (q (q (w 0x504065894b023a 0x11f4252853b014e 0x1f5c3af872d0f12 0xb4c5f4c7d30fa2) (w 0x23e446d89230992 0x241445a884d1102 0x2f6c40888131106 0x2fae17d894497b7)) (q (w 0xa0425280a70282 0x1c44396838508fa 0xafc3d789bf137a 0x23f40e086390992) (w 0x215444488b911be 0x2f3c49289091032 0x225c5f2889497db 0x11f25f7c82510b2)))) (q (q (q (w 0x32c5644bf18992 0x2fbe3888bef17e7 0x21744148bdf1155 0xc844d18bef115a) (w 0x26dc3c486790646 0x1ebc3d687b70e22 0x2f6c15782c70c7a 0x2f8c5f68bcf17a2)) (q (w 0x29125e8cbed179e 0xb1c44f8a458196 0x20445de82d3055e 0x220442688831026) (w 0x2fa446d84c90382 0x23e446d89230992 0x204448288b5109a 0xb4e5e78bed17a2))) (q (q (w 0x2f4647f85e51201 0x2512169c68505a5 0x31417d80310132 0xa042428539019a) (w 0x1c44521878908fa 0x1eb43db8385137a 0x18f438c89bf0f5e 0x1d3a38cc2bf0382)) (q (w 0xe1423d4bdb8d26 0x1ab45f1c4d717bf 0x33406282fb1296 0x26f438882850502) (w 0x180c1d6822297d3 0x6544e7853f07e6 0x7ac12d836d06ce 0xaac3ac81cb03ce)))))) (q (q (q (q (q (w 0xc8421782c90d32 0x19d406b88bf0646 0x12142438bab0cf2 0x1be43b487830fa2) (w 0x21b441c87fd17d2 0x2fbe0e0886f0ffe 0x2b9e2b48ae708f5 0x66a5fac78f137a)) (q (w 0x1154346853f09b6 0x1acc2be86ef11ee 0xe4c191832111e6 0x1e0c3e884850cf2) (w 0x23841c18bf50ed2 0x2254325864d092a 0x18cc5f782af057a 0x21b445588fb0382))) (q (q (w 0x2f3c47e88f11072 0xe54000874097df 0x2fde018842717eb 0x66c1ec87510ddd) (w 0x14e429d841f0ea3 0x2fdc2428a430f02 0x33406580c5023a 0x12942518383070a)) (q (w 0x1cb44ed847b08fa 0x1bba5fcc4c9137a 0x2ff60cd8bfb8d2e 0x11f41c180c517e9) (w 0x2faa5fac03108f6 0xa0408d811f07ea 0x1b7c35184a50946 0x7045fa875b0eca)))) (q (q (q (w 0xfd604c84210062 0x47c0cd8a0f01d1 0x2fd2507c16d0236 0x283c25287750ebe) (w 0x26d41fa82b1057a 0x121c29c853b0842 0x2fe43b48783090a 0x131c5ef43f58992)) (q (w 0xbec349866b0d62 0xa0406680c505f2 0xe0c5734a0f850a 0xabc325858111c6) (w 0x26f438888ff141e 0x21c4400883d0f1e 0x10543334a0f8c66 0x2b9e348837b082e))) (q (q (w 0x273c3358b9506d1 0x9c4139882f15ce 0x230416482a70c5e 0x121c5d5839101ae) (w 0x283c3b487d1090a 0x241c40188730c66 0x2f3c31b83f51212 0x9c40ee482f8382)) (q (w 0x1264124858115cf 0x192c32682ab054e 0x2f9416480f706da 0x6540b68321114a) (w 0x14ec33c8bab01ae 0x1da43c187d1090e 0x22b4264882910ba 0x1604157864a972b))))) (q (q (q (q (w 0x159445788a917d2 0x2e544de847b0706 0x1fb441484c90c66 0x22b445c88b710ba) (w 0x20be5e78bef105e 0x24ea5cac32112b5 0x2f96333866b062e 0xf641c083f90ad1)) (q (w 0x192a5f7c42717ee 0xe9c1ca4bf98596 0x234446984c91376 0x2a409f812097ff) (w 0x1d7c5ff413f82da 0x1b9c09f84a50eea 0x91434c86b30e82 0x19e433a842102da))) (q (q (w 0x121424385390a76 0x20c43b487830fa2 0x234c46884c910ca 0x2ffe5fb8484827f) (w 0x10ac1228be10241 0x19e433a853b02de 0x1b0452187d70f02 0xe9c06680c517fe)) (q (w 0x26ec23e84a50946 0x132409f89bd0e5a 0x1fd4418886511a2 0x2f3c41788d311be) (w 0x283a169c2d30d0a 0x20be48388ad0382 0x1324251842717e9 0x1cb44ed8485105e)))) (q (q (q (w 0x1f4c3e8875f148e 0x24241fa88b8905f 0x20be31b882f0cf2 0x131c24a8aa708f5) (w 0x225447a8be50c9a 0x2fa43af82af057a 0x70431987d30fa2 0x22ac43788fb0cf2)) (q (w 0x1ff441c886d0ffe 0x2f3c41788fd11e2 0xe9c0628bfe905f 0x291c4dd847d0946) (w 0x4fc3e989bd0e5a 0x1fd446884c90cf2 0x4fe5e788d311be 0x22b448282bf1681))) (q (q (w 0x283e15f863a9377 0x2f864558b4191f2 0x11ec052838317ed 0x276c264847d0946) (w 0x2f8424284870e5a 0x1d7c5238a031376 0x2fb433c87d30fa2 0x4fe5e7813f105e)) (q (w 0x22c2417cbd10d01 0x26ee34088af0bca 0x2f46417863707ea 0x2f8647985e511e9) (w 0x2f465e88bed8d02 0x26ec264871907e9 0x18f45f487ae87eb 0x23e438cc1c1057e))))))))) (q (q (q (q (q (q (q (q (w 0x1ff441c886d1156 0xfd65e8882f07ea 0x34004800b0ed9 0x13f45f649bb90de) (w 0x235a1fac3f5105e 0x1932417c8d50bca 0x1a025e8c2cb092a 0x2ffc2514bed905e)) (q (w 0x2fb2600c72d17ff 0xb4c18d813f07ea 0x24ec4e78668827f 0x26404a853e85a7) (w 0x10bc38f839487eb 0x1c7e01883210cea 0xdb25f6c5810c91 0x1ac2601c25b032a))) (q (q (w 0x2f6c5f74c0585f6 0x2fbe08f894497b7 0x1932603c2c9054d 0x15f43254c098596) (w 0xc8c19089509817 0x14ac168813e981b 0x303e58188c6827f 0xa4a608c443073d)) (q (w 0x32c5f84c13863e 0x30560b284f497e3 0x14e252aca550f59 0x18f260bc7b70f12) (w 0x28cc23d4a5594aa 0x245422a88e69833 0x307616488bc9837 0xa0260fc1d103d9)))) (q (q (q (w 0xdaa610c2fb037a 0x113c29c4c23832a 0x1892265c4cb184b 0x21044a84c2784d6) (w 0x26e45d54c2990ea 0x1543cc49b98c76 0x15f44d545af8b5e 0x30ae065888c8f33)) (q (w 0x2272616c4c915e9 0xaf45224c2f8d1a 0xe0c3af847a9863 0x1b6e3a486da9867) (w 0x253a61ac2bf1841 0x2fa261bc4db09ae 0x174c2b94c398382 0x30f62678bde9877))) (q (q (w 0xb4a61fc93b0cd1 0xb4e5f284ed09de 0x2c8a4fcc23f13f1 0x2752620c7af0f1e) (w 0x29d405e4c438382 0x7e40fe88270012 0x12d41f583ed0442 0x197c4ac85950b2e)) (q (w 0x310a0fcc62d0c56 0xf41db4c4585f2 0x48a624c44f188f 0x7d416c8c4b814e) (w 0x7aa626c6e30e06 0x308c29e4c4f94b2 0x15a430683ff04b6 0x1e7c2e785a308a6))))) (q (q (q (q (w 0x14f6498807b129e 0x308e0068009006d 0xa0a628c18506d5 0x315617e8c53819a) (w 0x1fbc42f82d31161 0x11f262cc63318af 0x317626d8c5b819a 0x317e45885b11165)) (q (w 0x2a6a630c49517d9 0x13bc53c4a9b85f2 0xb34164888e98c7 0x319e1c1856898cb) (w 0x14ec0ca8bd906d9 0x2eac18d87f30592 0x290c4db87890cf2 0x1c5438787170dfa))) (q (q (w 0x131c3e6828112b2 0x19a433382f9062a 0x24ec4224bd98c66 0x268c1fa8be90fba) (w 0x1f443eb87130f12 0x31a63198c630fa6 0x31ae40387990fe5 0x14f2636c63314f6)) (q (w 0x30e229ec2fd05f6 0x1e0c00b87dd0fca 0x654115853b12b2 0x30c4632836906ce) (w 0xc6c5d584c70cca 0x31645ec8c690cf2 0xe0c2c088e698cb 0x2ec44d585691216)))) (q (q (q (w 0x160463387fa98df 0x2f943f988071356 0xa0438a896b18de 0x2eac632866b05f2) (w 0x2f642cf863318d2 0x1c4c1404bd998b2 0x19e417c87d318cb 0x2f643e68acd0cd6)) (q (w 0x31640e085070c66 0x19d461987d297b3 0x268424a87fb0a0e 0x1f344ac87f30fd6) (w 0x19a43338315098e 0x2f443fd4c338c66 0x26aa5e8c7f30fd6 0x242c4738c698b02))) (q (q (w 0xe0c5e8893b118a 0x167c3198c630ad2 0x30cc3e681c118df 0x1f4c3c882b1057a) (w 0x2c640854c718cea 0x31bc04d809d10b6 0xbe40e08287017e 0x1c4c5238c710cd6)) (q (w 0x18cc33a87d30f22 0xac415e8c33055e 0x1e0c3464c338a0e 0x31b44de880f18e3) (w 0x25645e8838308f6 0x19a43338315098e 0x31423f4c6d8c66 0x1c7c347838318e7)))))) (q (q (q (q (q (w 0xfd4018842f1262 0xc8c19089db090a 0x26dc4e487890cf2 0x31bc3c687951486) (w 0xaf415881c118da 0x319a619cc591866 0x1f4c43581c10f22 0x19e44d084950b3e)) (q (w 0x2b34431885b0cce 0xac43198c330f9a 0x2f642838c59057a 0x30ce4f3853897b3) (w 0x1ba437586b9186e 0xb5c4fc82d498b3 0x31be06289c098db 0x1a4a63acc390f5d))) (q (q (w 0x1af44988c3718de 0x1434285832118ef 0x1eb44db86750cee 0x2f2c4594c798c7a) (w 0x131c4ac853904d6 0x1fbc3f6885f10ba 0xe142414c7b9052 0x1ae449886ad186e)) (q (w 0x31f42e58c5e98fb 0xbe41b58c7b0cda 0x6540cd80cb0506 0xc8c1908bd718b2) (w 0x26dc4de86790636 0x31543db87890f5a 0x1ebc0e18c790e22 0x21743f688290c7a)))) (q (q (q (w 0x270413f8c6c98bf 0x1c4462a872918de 0xb6a13fc63d0f5e 0x24c408b8c6d847e) (w 0x9fc2638c37097e 0x13ec286850b0ce6 0x31e462b862b18be 0x1fb442e849f0386)) (q (w 0x18f43d787291052 0x22d431e87af17d2 0x9fe42e87ed1052 0x1b9c35e812318d9) (w 0x1f425f4c6950d26 0x21344088c5f9872 0x16c448e4c6d9102 0x24c433685cd122e))) (q (q (w 0x30841408c3705f2 0x131c440884d1022 0x8ec12181e698f3 0x31fe6368a2298f7) (w 0xe14074829d08f5 0x31e435680c50196 0x204462a8c21050a 0x9840f3429d9102)) (q (w 0x2fd461b81d10b9e 0x1bf452189c9090a 0xa7438a870f0e2e 0x24c437b879f0d9e) (w 0x204435c807b0d7a 0x141c33a8881109a 0xd9a14ec1c118da 0x7e413580d5058e))))) (q (q (q (q (w 0x273c33684ef12b2 0x29ec2d8859507ca 0x172c487891d122e 0x141c33a85c9053a) (w 0x2324441881318da 0xc6c191831f0642 0x25c0f741f998fe 0xbc0f5429d8126)) (q (w 0xa7461c86f78056 0x31da3cfc7111346 0x19e4286850b18f6 0x26dc3da86fd0cee) (w 0x1c4461089a30f5a 0x2f5a636c63d0f5e 0x1e7a5ebcc590336 0x18f43d787b50dfa))) (q (q (w 0x2f6413f81c103f2 0x9fe1c1847e83f3 0x1b3c07480c5072a 0x1b3e34c86bd0e82) (w 0x14e431684c717c9 0x245c3678421054e 0x204c243848501ae 0x141c440884d1106)) (q (w 0x1f4c523875f1192 0x245a3cfc7d70f12 0x318c53b8c599276 0x12f263cc8831026) (w 0xfb45db85950cbe 0x75c0ec80351846 0xa940758917121e 0x18ac316898b054e)))) (q (q (q (w 0x1e7c33a85c918f2 0xc6c19183210a0e 0x220c40988c905a2 0x10743cd4c79913e) (w 0x1e7c36783370672 0x220442688831192 0x2e9a3cdc7d30ebe 0x75c61185e7176e)) (q (w 0x18ac316898b0552 0x1e45fa84c717ca 0x135c602479f846a 0x2fd416b869309b6) (w 0x1e6c03b817301c6 0x35c48b890f0f3e 0x23241688487090a 0x213444188131022))) (q (q (w 0x291c3af889f1102 0x19e43e887290fa6 0xafc15e8c790a0e 0x7e41578bd90562) (w 0x141c49f848681c7 0x315c31682a701ae 0x2f4c52f82af0636 0x2f640fc80e3116a)) (q (w 0x215440c871881c7 0x24ec48d41f99112 0x222c40d8c6314ee 0x1d8c23e47198c66) (w 0x7e438c89248f37 0x38e09f80e31172 0x31545eb850b18ed 0x1eb44db87b70f12))))))) (q (q (q (q (q (q (w 0x70463683210646 0x1c44610885101ee 0x2054442863d0f5e 0x30e437c81e683f3) (w 0x268408382ab0396 0xd9c1b488cb04b6 0x2214428831b063e 0x19e238cc2cd102a)) (q (w 0x2144283871918be 0x1c6617c8815110a 0x35c61c8769090d 0xc7c46582a70a0e) (w 0x205444288510636 0x317c511479f8c5a 0x221442887190f3e 0x7e449182cd102a))) (q (q (w 0x10bc36741f9916e 0x121c33a83230642 0x141c5118485142a 0x290c07b888510a2) (w 0x1c5c4e4870f136e 0x1c640fc82808e33 0x14f20fcc8b70382 0xe4c0bc831b0642)) (q (w 0x12142438a230cea 0x26dc4b587a70f06 0x1d6c3b089bd1486 0x141c476838308fe) (w 0x2214428864d092a 0x31f229ec2f9102a 0x26f43eb87811422 0x121c3b486c11486)))) (q (q (q (w 0xda4153819501ae 0x141c18d83230642 0x75c20e8c228f3f 0xaa4508c1d9127f) (w 0x35c488873d072a 0x12142438c370706 0x1d7c523847d08fe 0x141c3cf8a230fa6)) (q (w 0x9ec29e862d1316 0xbe417e82fb04fa 0x205440b888510a2 0xac446582af110e) (w 0x22dc0fc82bf1246 0x1ac42d2891e84f7 0x135c48886930afa 0x1e3c4de8af50ad2))) (q (q (w 0xe0c40a888510a2 0x14f61918b9484fb 0x121424383931446 0x31413e87690fa2) (w 0x23b40e08287019a 0x19344d584950a0e 0x3dc44288510e32 0x2844498427d9196)) (q (w 0xa1c062868f1222 0x35c24387690e22 0xc8c19082a5054e 0x205c44288510636) (w 0x48a38cc887102a 0x31434981730dca 0xa1c24382d7019a 0x1f443898a470e52))))) (q (q (q (q (w 0x141c38c8a230fa6 0x9f4316898b0382 0xafc465892304f6 0x127c0fc82af0562) (w 0x7e645b881510a2 0x2ab213dc1b50411 0x2054442885118ea 0x2d4407f427d857a)) (q (w 0xda412d819503ce 0xc7c46582c906ce 0x1bf417c8a230636 0x1b7438789b70e2a) (w 0xaf406582850e2e 0x14dc08247198382 0x32c01e838315ea 0x1b744e487150e92))) (q (q (w 0x160448845378e2e 0x1e7e12d836c8e7b 0xf40828c0303dd 0xaf44d5873d11da) (w 0x96c0f34a118592 0x35c07f819506da 0x18b415282a70396 0xc7c46582c91422)) (q (w 0x1bf451182bd0636 0x1b7438789b70e2a 0x248c38c82830e2e 0x70406582bd04fa) (w 0x22dc49381f91142 0x24ca071c13f01c6 0xaac06b84870a2e 0xd9c12d81e70396)))) (q (q (q (w 0xc7c19088c1058e 0x200441e831b0646 0x2fa20fcca4310e2 0x19e433b84310a32) (w 0x314065889703f2 0x1ca437e89b7050a 0x1ebc3da87ad0e22 0x310c17c82fd0c76)) (q (w 0x20f424f8905057e 0x7e60e088711002 0x7e431982d31201 0x11fa0fcc8731006) (w 0x22b213ec47d07fe 0x38c483890903f2 0x141c24340e3827e 0xa9c0fcc0d7027f))) (q (q (w 0x284607c84868e33 0x1a3a52fc42f0909 0x142c6194b518186 0x22045d3c933172b) (w 0xa0c062863d109a 0xc8419182ff1346 0x26dc3e28a030e26 0x2c6c3e487890f7e)) (q (w 0x4f40cd4bd789b2 0x1ae411486e90632 0x654212836906da 0x109629d86750a72) (w 0xaf442688810a0e 0x1e245eb82af057e 0x2c6c3df87c9136e 0xc6c32882d109b2)))))) (q (q (q (q (q (w 0xb625ebc3210646 0x3144a24bd983ea 0x3154141840317d3 0x1c4458d8657186a) (w 0xafc17f87af13ba 0x241415f863b1807 0x301641e880110e2 0x298c58d4bd797ae)) (q (w 0x2f5c45688b509b2 0x30ce38987de97af 0x136461bcb1b0f8a 0xfd4016853c9873) (w 0xa1c0628507090e 0x291c389831f0382 0x1f243c48b950f8a 0x2c6c17f87bf136e))) (q (q (w 0x315e61c82bd09b2 0x317e2d685ab1289 0xa0c06289b7174d 0x1fb442e83210646) (w 0x2a941624ba79052 0x18dc5ca86b90e4a 0x315c5d3882910ba 0x1d7c38989b70f12)) (q (w 0x2c6c3e287bf0f92 0xc7c19182ff09b2 0x145c4f742c58642 0x16b435686b90e4b) (w 0x2c6c32b84e109c6 0x1a8c52189b70f96 0x20f417f87df0e1e 0x27be45688711002)))) (q (q (q (w 0x193a5d3c5830c9d 0x31b624a8c578b02 0x1d7c57a88e311fe 0x23fa63acb1b0f8a) (w 0x2a63cc9ab0afa 0x12f41f6803503a6 0xa944c580eb0a62 0x31e4315862d054e)) (q (w 0x1ab448186b9083a 0x195c2d685a11202 0x200c4388801107a 0x31e644b82c910e6) (w 0x24c40748517090d 0xa1c062868f0d9a 0x31e43e28713148e 0x31d426384e109c6))) (q (q (w 0x200441e82ff0382 0x225c46082c910e2 0xb1445689ef057a 0xc8c18f832117ae) (w 0x11f2162c0e30636 0x312c14146cd818a 0x33414349ef98aa 0x2c6c52587be97af)) (q (w 0xafc6214a4b89b2 0x301660288ac9897 0x308410a89a70e1d 0x27bc37086ac934f) (w 0x308458d82d709c2 0x1c4c4ee872918aa 0xa1a4f7c7d30fa2 0x6f40918c75818a))))) (q (q (q (q (w 0xb5c16a81f5009e 0x1f143df87130e4e 0x138c2d686ac809f 0x13c58d865709c2) (w 0x1ec35c86e70e0e 0x21c417f89ff0d66 0x7d263cc83d1002 0x138c10a86b50e0e)) (q (w 0x2c6c32b82d509c2 0x31f63e889dd0e52 0x200424f82ff18f2 0x1caa63cc8ad10e2) (w 0xbfc11f82d51866 0x1cac4f786768e57 0x1cae438880105fe 0x167c61184350c3d))) (q (q (w 0x1f2c31686571316 0x15d4364864b03ae 0x23fc16a857d0ae6 0x17242e6823f1206) (w 0x8d4439880305fe 0x9c44c5800a8d93 0x166c051843f0f76 0x252437385970246)) (q (w 0x7c40f986971202 0xb5427084e30b3e 0x1ca458d865705ae 0x1b2433b87d113ba) (w 0xac415e88c1112e 0x31e411a872b055e 0x21c4400849f05fe 0x7ce60288ad10e6)))) (q (q (q (w 0x1d428c8c7d0cf1 0x292c400887103e6 0x7ce07182ff058a 0x1ec162c19b1665) (w 0xcb619687370de2 0xb6409186930dc9 0x334366832d047a 0x5bc29d432d88fa)) (q (w 0xcb619686c982fa 0x48c284816b0a75 0xcb416b86930dca 0xaf423e86cd019a) (w 0x1c9c3c48c390562 0x1efc3e4875f148e 0x22e426c8b1b0f8a 0x242440c88551112))) (q (q (w 0x127c07182ff03e6 0x7ce4c98c3482d7 0x1a5c05386e70245 0x121a196cc210506) (w 0x30844a246f18152 0x1c5c36e81008e57 0x2cce052848693df 0x6c00c80fd0201)) (q (w 0x13745fe853e81fb 0x30162858b9513ce 0x92413581d70411 0x15fc31085750b2e) (w 0x30ce33a85c9121e 0x24c263cc1c1050d 0x195a602c94f180a 0x13746124c7d925a)))))))) (q (q (q (q (q (q (q (w 0x1f243c4853a984b 0x320653587f098ff 0x26d44d189d90fe1 0x276600587aa936b) (w 0x310a641c00b0ee5 0x5d41964c8585fe 0x112c1c983b4865b 0x5cc0548122990f)) (q (w 0x3226215893282e7 0x1d4c02a881d0001 0x294433c4c8b87b2 0x13342808c8d9636) (w 0x1ae40a38be6991f 0x2f9e61c80e2828f 0x30de47884d1186d 0x26dc16b84a10cf1))) (q (q (w 0x32463d787ad0e52 0x5ac0718be7186d 0x31464484a297cf 0x2846508853a986f) (w 0x26dc1418c370ce9 0x1f143df87130dbe 0x323c58d83230642 0x20a445584cd0a02)) (q (w 0x2f9c456885d0fda 0x2f9e0b580e305fe 0x20e44368bcf0849 0x14e41fd8750986f) (w 0x46c3a8c47b0a76 0xc8c25184a50856 0x140433a85010ebe 0x1b7c4db8789186e)))) (q (q (q (w 0x2c6c3e287bf0f92 0xc6c168865109b2 0x5ac07183210646 0x30de5f382bd055e) (w 0x19d4215811f1265 0x1b7c4db84a3094a 0x2f3c2688b1b0f7e 0x20f4400887111e2)) (q (w 0x38c1918321186e 0x294458d4c3782d6 0x2f3c26c8c8c9913 0x19e42688c88991b) (w 0x30dc64688f1179e 0x109261bc16b01c6 0x1e2428082af154a 0x1efc3e4875f136e))) (q (q (w 0xc6c19183210f8a 0x22ac2668c8f1636 0x30dc456885d1052 0xb44071865117ce) (w 0x107c3a8442582d6 0x129408d811d0a72 0x30e415e8bcf0946 0x1f143af88fd1212)) (q (w 0x1f243c487bf0dbe 0x109445c8bc51636 0x11aa071c0e302d6 0x16b432b416b880e) (w 0x279c21783b4883f 0xc8c1908930884b 0x195c10a82d48ea3 0xafc0f94bc58602))))) (q (q (q (q (w 0x18f44b98c5483e7 0x1c445644c37857e 0x2ab4644c7af1873 0x2afa646c0cb057a) (w 0x7d416d4abf85fa 0x181c201894e85b7 0x2df2647c6730ea2 0xc8c4994c9385fa)) (q (w 0xff44a74c958642 0x27e2647c751191e 0xb5c16a80c502ee 0x100c4a249f98506) (w 0x32266448a0e992f 0x100c5914c998196 0x327638f84849937 0xac01781c103d5))) (q (q (w 0x109601e8424993f 0x328629f83fd0a75 0x25a2651c18b0985 0x52c29f4ca5863e) (w 0x248a653c4550d1a 0x114c5fd4ca9941e 0x14ec29c816d0336 0x328e65184bc97f7)) (q (w 0x32ae1b883b90711 0x253a237c43508dd 0x32b615e8abf1842 0x28ea657cb19054d) (w 0x2645e54cb185fe 0x1ad42cb88789797 0x17242e681f50e0e 0x14f424641f183e2)))) (q (q (q (w 0x19e41918bab0e3e 0x6c00e82869967 0x9842d48608996b 0x32e60f1860a996f) (w 0x1232196c32d17b1 0xa0a65dc031005a 0xaf454c4cbd944a 0x28965128b1a9533)) (q (w 0x1acc38386e7009d 0x1c9c16a823f00f6 0x1f043e8404f8f7e 0x1d4265fc2ff0f83) (w 0x33061908323189a 0x138427185a91819 0x19d458d86570b96 0x1c3c35189b70f96))) (q (q (w 0xbfc1964cc385fe 0x1a3a196c6b50e0e 0x33160e08c7598ea 0x13842718cb71819) (w 0x3341bf8c0c998f 0x1f063e086789993 0x2c6a665c2ff1895 0x10241c44c7f98fe)) (q (w 0x3a42434ccd86e6 0x1ea63d48676999f 0x98c10d83010cad 0x1c2437a8c1f19a3) (w 0x1952669c6b90d7a 0x335629c8b05960a 0x291c3c48a1108f9 0x208c2434cd78ebe)))))) (q (q (q (q (q (w 0x195a411ca470ebe 0x336e1808cd98b52 0x1e140a48c250d59 0x173412f87a899bb) (w 0x7045a8828484bf 0x1c4415f881510a2 0x323c3668c948f53 0x145c38889bd18aa)) (q (w 0x20544428851191f 0x31409182da99bf 0xafc62a894f04fa 0x24c438186e3186a) (w 0xb6e2c5857284fb 0x2444670c4850722 0x26dc52186750b92 0x11b2671cca90f5a))) (q (q (w 0x26fa672c3eb07ca 0x31544a7837f1936 0x337c33b85cd1262 0x221442885190a2e) (w 0x1e3c48f88ed102a 0x338c15f87111842 0x1ed43d687a7136e 0x327264dcca90f5e)) (q (w 0x283c3d68a43136e 0x27cc1d3832310fa 0x1a3a4f9c91d057e 0x1c3c521848701b6) (w 0x1d4406581c1050a 0x213440882bd0b96 0xffc4a24c9d9102 0x2a94243847f01b6)))) (q (q (q (w 0x220442688110196 0x1c4c5238c21157e 0x19d466fc7d30ebe 0x327664682bd193a) (w 0x323464e8cdf0cf1 0x1bdc64a4c9d857a 0x70414e8285018a 0x268c33c86750b96)) (q (w 0x1eb438886fd136e 0xafc31d87af0f6a 0xda417c8cc48def 0xc842e582c71262) (w 0x19d45de831b0646 0x213440882d10cf2 0x337e07181ad1102 0x338e1c285a31645))) (q (q (w 0x308462a8be90509 0x2f5e17e8bd699cf 0x2cd430684490abd 0x33a610782610b4a) (w 0xc6c03c845704bd 0xbe40f4836903a2 0x314545828704b6 0x1bcc3ab894b0082)) (q (w 0x33a44a786ad0d52 0x339c15782b117ae 0x204429a81c119c6 0x220442688831026) (w 0x1bec3d3889f035a 0x1c4466f87d30faa 0x227c24883a70f1e 0x20fa03cc0e30dee))))) (q (q (q (q (w 0xdb418b8955048e 0x172448b82c706d2 0x19e433a8bbd0636 0x1f425dec8831026) (w 0x227c0d68bbd00f2 0x38c1688c9d0dee 0xb1c3cf8c1e80f3 0x1ea44508041035a)) (q (w 0x1af449886ab0dea 0xc8c19088cb0b96 0x19e45d586750636 0x1ed43d686fd136e) (w 0x248c65482bf0f5e 0x27cc03c8851110a 0x339a03cc3a701c6 0x1c442cf8b23070a))) (q (q (w 0xbe43d7866d0f1e 0x13a40e08c43141e 0x2034424851111ee 0x98a3cfc2bf10fa) (w 0x8de0f781eb046e 0x1ea648e879f123d 0x323c33b85cd04f9 0x1ed43d38729137a)) (q (w 0x30d44d187ad136e 0xafc31d87af0e22 0x9f628885170a32 0x27ce018802d0911) (w 0x704671829d19ce 0x290c3da86fd0f1e 0x1ebc38889a30f5a 0x15725dec2bf0c76)))) (q (q (q (w 0x1ada647c09d0142 0x2cd235bc0c5023e 0x32765f28c3f062a 0x118c4e78c590cd9) (w 0x220c4098a870aaa 0xeec5df800a950f 0x4bc095855b0f56 0x19b449d858d02a6)) (q (w 0xfac1f283ed139e 0xb4c31584bf097a 0x13a45438917121e 0x204c27d851111f2) (w 0x1ea45de89231106 0x243203cc0e300f2 0x1724242839105b6 0x1eb44db8a430cea))) (q (q (w 0x1e7c48e82bf0c76 0x157a097c91d123e 0x323c04e80a10536 0x1a3c4de8c728537) (w 0xb6c1c884850ed2 0x17242e58931121e 0x19e433a83230642 0xe0c440884d1022)) (q (w 0x16945f4479f91d6 0x338c591847f17ae 0x1f4c3c8875f0e26 0x213440883830f3e) (w 0x1bdc47581c11102 0x21bc274855a8def 0x9f23cfc09d0142 0x19b213ec83510d2))))))) (q (q (q (q (q (w 0xbe459184c70b3e 0x1e3c621838315ea 0xafc31d87af137a 0x6b416383688f53) (w 0x2a1e0e0829c90df 0x19da13ec7a904f9 0x2ef619087a98b9a 0x316604c80970c15)) (q (w 0x2f943158ce50979 0x23e42748ba1122e 0x220c40984fb0a22 0xa14062868e98e7) (w 0x11242ae4c8f8382 0x1bdc13e8c729953 0x326c491427d81c6 0x1e4071812f04fa))) (q (q (w 0x19e4191871e80f3 0x1eb452189b7090a 0x4be1d3885d0c72 0x9f65f284f31939) (w 0xe142b28bd709c9 0x1a3c06286cd08fe 0x26dc5de89310e9a 0x1ebc3d689bd0e22)) (q (w 0x146428b85110c72 0x1bde41487ed10ba 0x22cc45a8535025e 0x22ba097c07901c6) (w 0x26dc33a85c919c2 0x22d431c87ad1486 0x38c29a812f0dee 0x1e603c88b3116a)))) (q (q (q (w 0x21fc319827d1229 0x1bde48f812f901e 0xa6c403827d1215 0x1c7e319848f17da) (w 0x32c4e1c3831385 0x124c3f58c73857a 0x1fec3f981c11342 0x19e45d58acd04fa)) (q (w 0xac46734c9b8c66 0x18cc4d087f319c6 0x1f7400b87130f22 0x1a7264ec1c10fca) (w 0x327424987eb057a 0x216a64ec7130382 0x19ac24982f91532 0x327413e87cd0536))) (q (q (w 0x18cc64d87d30e26 0x31cc44d4c9b8e3e 0x239c4d081c10926 0xb3444d4bb19762) (w 0xac4149864d01c2 0x18cc4d088c5063e 0x2a4444d4c9d9936 0x1a2c64e84931523)) (q (w 0x326c5d887d30e26 0x22825d8c6330e3e 0xa4c32682cd01c2 0xac45d587d30d16) (w 0x326e4d088cb063e 0x6ac18c822512a9 0x327641f836d06ce 0xb2448882a503b2))))) (q (q (q (w 0xc6c46585c91232 0xb4433c8bab0cea 0x337e3168887102e 0x339c2c082af0c9d) (w 0x205444288511222 0x2c640894ce18382 0xabc15e88a1035a 0x338c6708ce710a6)) (q (w 0x1f4c3c88713148e 0x22144288c9b19be 0x326e37b81c1102a 0x123c4508c7311d9) (w 0x2ec40e08c9b0926 0x1bde03c80e30dee 0x2ec61ba843b073d 0x30841bf80db1289))) (w 0x1c4c23f8101157e 0x32c15e875f0db2 0x6d9807a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335888900),(4,927837191354343568),(5,927837191689978000),(6,927848737300267152),(10,1080970574069645424),(18,1400997),(20,106663500726279),(25,106663500726409),(26,873787398286360708),(27,873790147803627652),(28,896322989347455108),(31,145138219417609),(32,145140366901257),(33,10201727113),(34,13422952585),(39,518608772051561735741262378577630393925638),(42,15089778950057228369924),(60,9372063014101959278651),(61,14942214005766452543494),(65,873787398823231620),(66,873794545850138756),(67,932351786366419076),(71,113261375897733),(85,1878015339741216787),(88,14161191057),(92,16375832723),(93,72846488539929276753395888),(104,10201768082),(105,10470203538),(106,10470228117),(113,17047486523),(116,10256632915856673923090),(120,86871620378770),(121,100065759912082),(122,100066162565266),(126,153935386189829),(130,10330505466592283009044),(151,1139547611030364272),(159,188025011970070),(163,193132549993065121168972972038),(164,1891580569482674205),(181,1008921229322182856),(185,1270064574820999191),(205,1297054836638056472),(206,1297089471455674396),(215,1008894837821505688),(220,77078356174461071859212433),(226,1351842),(227,106663500726277),(228,1409189),(231,161631296618535),(232,161631833538599),(237,100067236438178),(238,126455515504802),(248,4786963137388022630236777208840196),(249,66524413272105),(252,188026622828641),(273,12396716465226540220488),(283,752757008528485587979675664392),(303,4685981945464745222185),(305,1369155862660497452),(310,131953275027628),(317,837765199746654375),(318,9335151508813828456580),(319,22817611796),(327,693265464647754940030610776084),(333,15101264017),(334,1333096278779002897),(348,100065759666233),(354,871613161440246243376700293144),(361,9335151508813425803396),(365,9150666055327894012102),(367,423371354080206873),(374,71335294326897291684176051),(406,234990830530852309424144806167572526122360073237954564),(444,70730351792736862132076698),(452,112163609419970),(453,13423386818),(454,13691822274),(455,13691846853),(458,179225630408775),(463,113263121064130),(464,126457260597442),(465,126457663258823),(466,126457663250626),(469,846835614372108545997116981268),(506,193520556818449),(507,181424653688901),(514,129661279064764051601571908),(527,208915598377005),(530,945885326617211867331729629209),(555,12396644407632502292552),(556,9408915964909761839248),(565,1008921229322191048),(566,1080978823360118984),(567,1080987069898653895),(568,1080987069898670280),(571,14631461027),(589,1810577),(597,25233924151),(613,12986944728738533318729),(661,139653010940122),(663,1144037465621381295),(667,1391665616070713369),(670,21103076617032902910794694382447624198),(727,307042983687456023623371980804),(735,138554573168874),(736,589330490102348389323889574020),(817,25703448644),(837,3449143),(838,12987016787982040137801),(839,216055242866692),(840,139104597156043),(841,218254266122244),(842,220453289377796),(843,14794631044877875544068),(844,15089787958356128956422),(845,229256563884124),(846,169328549068825),(847,1661881595122647120),(848,2891897),(849,3547445),(850,140197464318009),(853,3252489),(854,14315015698961427202052),(855,11252856182725641633796),(856,14610163604140780027908),(857,14794640053176776130566),(858,14942204997467551956996),(859,1932094271880609811),(860,14351918195407746891782),(861,14832844945),(862,14610172612439680614406),(863,1950072933779144723),(864,3514711),(865,186925366124549),(866,3514715),(867,3547417),(868,1585320401322893343),(869,3186967),(870,22817767443),(871,56493772024611817203029240442832158726),(873,3350807),(876,1042367578151398620474919403524),(877,2695449),(878,3514649),(879,3383643),(880,3186971),(881,3219739),(886,3187055),(888,188022796804115),(890,3252519),(891,76775644554709661884309545),(893,3449129),(894,3481897),(896,3186987),(897,3219755),(904,3416373),(905,3449141),(908,103370168168561752763523169),(909,1544768760807088150),(911,139104932864201),(913,3547447),(914,210029673177167),(915,3383611),(916,3416379),(917,51176819446942989743657393788861595652),(918,3416411),(921,3187007),(922,193137688850243785514731831302),(924,106663500726289),(925,3219787),(926,1135044010933035132),(927,9335137999112042094736),(931,3449161),(932,3481929),(933,3514697),(934,3219805),(936,118479416146543790858043398),(938,139100771770522),(942,128656686538949),(943,3449173),(945,187470759526420),(947,196266852548644),(949,28253601814),(950,981891382267494490),(952,873800593164091450),(953,106663500726312),(955,126456857641106),(956,873787398353469464),(958,900826588974825544),(963,140200082071697),(964,3514721),(965,128655880896658),(967,3416421),(968,3449189),(969,66526628053048),(972,1121530463808970935),(973,50581561868308),(974,1144020968852832382),(975,1139534415682216026),(979,3481969),(980,1720444884227702831),(981,1116999371088609400),(984,572023679236948024),(985,1139544861244612795),(989,1008912980031717472),(990,1135013769598091388),(992,4686036006804363132988),(993,873798394140835894),(998,16711917713),(999,130857655943341),(1005,8670956118423893475523),(1007,1387177408666730537),(1040,9298240007917838893258),(1041,1896067126343770137),(1043,8781690617263169880196),(1045,923340188796805266),(1047,140203773083706),(1049,169882935984188),(1051,563012079788163113),(1053,1071986469458288813),(1055,1080994768224657582),(1057,981884784526180375),(1059,9150422798818159239224),(1061,102266796662917),(1063,1117004869317918840),(1065,1638537),(1067,122607761547410),(1079,1013414382380966041),(1172,61662079763847515659788432),(1173,1071986469458452675),(1174,3121509),(1175,187475122028636),(1176,14462598659850004201478),(1177,23575750718057935685074948),(1178,8080619774019274047683),(1179,123158724870213),(1180,1720444884026351671),(1181,9335119983611806351492),(1182,3137657),(1183,571983612926312181947916386383),(1184,3383607),(1185,22970955757850095071051780),(1186,22971214012267127004774404),(1187,2804103269133402030084),(1188,1062978719374139562),(1189,213856219611140),(1190,213856420937732),(1191,14499483139698522718212),(1192,1582216129875072045039775274549252),(1193,7047457973109397946531),(1194,71939757088058877915824260),(1195,76473302905766062459060356),(1196,9335047917222749143172),(1197,1582161660512826952449269436645382),(1198,3137877),(1199,229252201381908),(1200,5172640918833043056620468260135066),(1201,51683221094468),(1202,139104597278907),(1203,51683221094420),(1204,1396149973103861785),(1205,3481957),(1206,846779546229530778),(1207,8191345281055680061587),(1208,123155503644693),(1209,3088693),(1210,23958855736),(1211,140203907596495),(1212,27985150025),(1213,8191345281054270775475),(1214,1121530462734844057),(1215,8892402629996522873008),(1216,8744747603266966757530),(1217,7010605019008228155546),(1218,1076469725167599760),(1219,1085496718316355754),(1220,1071985917487964323),(1221,100617260621977),(1222,1387177408666730532),(1223,180325209153541),(1224,1121530463808970968),(1225,20737630264),(1226,1148554810352263313),(1227,3252551),(1228,14094375451032330166366),(1229,3137879),(1230,572017632124387390),(1231,4464364289959383040008),(1232,136905573990583),(1233,20669988869),(1234,27649843256),(1235,32945516251012201988857897),(1236,3121493),(1237,136905574121655),(1238,139104932921527),(1239,106664910282897),(1240,3088681),(1241,3088753),(1242,819721107040305157),(1243,3383679),(1244,4686017981958144327735),(1245,981897980142665818),(1246,3416405),(1247,8120926276),(1248,66526627954708),(1249,40135932805140),(1250,2924885),(1251,23958421524),(1252,3514709),(1253,8670969634171383210138),(1254,25703686200),(1255,1139522868595523716),(1256,27918278712),(1257,132506654482541),(1258,66524480471076),(1259,1720444883154198590),(1260,614080526323379183558149144696),(1261,2785285),(1262,3416445),(1263,3121529),(1264,563016480049299512),(1265,140203907670206),(1266,169883070218334),(1267,210015244394575),(1268,458757),(1269,102816686727318),(1270,1720444884227965007),(1271,11400340052877007552520),(1272,207266465431614),(1273,2801671),(1274,122605748281490),(1275,572023679639601208),(1276,28685404098480700806667736711743037053865964994566),(1277,139104597278781),(1278,139104596238397),(1279,210015244378174),(1280,1004372544012664888),(1281,3449209),(1282,9335151512109880451204),(1283,3088725),(1284,572023680512278584),(1285,1004372544013058104),(1286,23019331640),(1287,25233924137),(1288,106398090135934631783112725),(1289,14094897809208430420000),(1290,1720444883153936439),(1291,3088737),(1292,927846537807249552),(1293,2531609),(1294,69827109437502),(1295,140203236507855),(1296,8892375593004656287920),(1297,210015244525630),(1298,169882935853115),(1299,9335137999109827461252),(1300,563000534983180324),(1301,8080529691030267969683),(1302,208915598811228),(1303,230905831366748),(1304,17114710191),(1305,2892117),(1306,1558298803558899738),(1307,12987016787982039982112),(1308,1414199006632304666),(1309,208915598811196),(1310,71334925383002021839847620),(1311,136905372803077),(1312,12581188418360430002249),(1313,3383639),(1314,50581293269017),(1315,3449175),(1316,69826371108934),(1317,572025878662856763),(1318,230905831325788),(1319,140203907703006),(1320,3137917),(1321,210564866211932),(1322,109409527906360),(1323,1585320401323122720),(1324,130857387474983),(1325,3448953),(1326,69827109306430),(1327,188023938203727),(1328,3407993),(1329,3121273),(1330,991237),(1331,8120729620),(1332,1085497268139327663),(1333,8120623109),(1334,210022760964190),(1335,1071984270166843593),(1336,8302034746649273958553),(1337,17114579127),(1338,103365905473687),(1339,9335151509363181617284),(1340,139104597278877),(1341,9335151512111960686724),(1342,8892375605649106927791),(1343,14832672962),(1344,71637488901824698408632452),(1345,140202632339600),(1346,66526762172438),(1347,162731479343121),(1348,1085495069048692899),(1349,1387205452991070228),(1350,136355617038456),(1351,1663173),(1352,169340495396905),(1353,33854018477700042127966214),(1354,140203907309743),(1355,68727597793377),(1356,169328817545241),(1357,169337474711593),(1358,572023680512303195),(1359,1693493657355624473),(1360,96767761178685),(1361,79722713653273),(1362,22817767449),(1363,119860189937733),(1364,1148521271623286944),(1365,68727597834332),(1366,25233924121),(1367,25234964625),(1368,3088727),(1369,1013430876397371487),(1370,990912328638873695),(1371,140200551522358),(1372,17114710199),(1373,25300795465),(1374,22817570841),(1376,1067476271016558792),(1377,1396146674501730329),(1378,22952861718),(1379,653063730363572245),(1380,169328549109780),(1381,208915598770273),(1382,1139547604654219327),(1383,13577312605488510935113),(1384,11438102823721694117943),(1385,210015244632161),(1386,579422437386256546727319847066),(1387,70730351788226115544768659),(1388,1139544861244612796),(1389,1085495069048447085),(1390,1044962120432017571),(1391,1071983718196240547),(1392,230905831325793),(1393,1040435979809480854),(1394,28253585428),(1395,1035928531623067815),(1396,207266465562718),(1397,17114579055),(1398,8120926281),(1399,8080624266071344644251),(1400,187473041219609),(1401,1585320401323122768),(1402,22817767497),(1403,186930399682652),(1404,1148557009375551633),(1405,17114316911),(1406,8120926233),(1407,4685909882372679319577),(1408,23019094041),(1409,188022797033497),(1410,194072191795292),(1411,105015642562618),(1412,140203773452433),(1413,563016481123303480),(1414,4686036005156035477596),(1415,210564866080828),(1416,563000534983180329),(1417,563016481458847800),(1418,1053937981860438183),(1419,9408924974858399776913),(1420,22952468574),(1421,208915598639163),(1422,140204444147857),(1423,140203907670238),(1424,193132549993065123368197554182),(1425,195720318058537),(1426,195728975101993),(1427,860257355937202232),(1428,180325276262470),(1429,1477242806694649926),(1430,140203505017054),(1431,188022797246543),(1432,837767947586076827),(1433,188022796754963),(1434,9335065932720770252932),(1435,103365905481791),(1436,1657393389933281360),(1437,188574767890526),(1438,139104932921560),(1439,134154512982199),(1440,1693489813963620393),(1441,210015244181535),(1442,4612194985665668808784),(1443,68727060791369),(1444,544987236656414742),(1445,131957302050973),(1446,139104932954332),(1447,11585127268431583174682),(1448,1769928398861287428),(1449,202868284817468),(1450,4612194985665668546608),(1451,8892402627797768020144),(1452,1117027413937463531),(1453,68010268694084402667577494),(1454,123156108107928),(1455,8670825501939333480611),(1456,70729171056983362311127194),(1457,1148547113099706558),(1458,563016481123041336),(1459,1585388571379613728),(1460,1711436585126076507),(1461,855787295844130979),(1462,1269909),(1463,1121523864054464665),(1464,139104597409979),(1465,8670825501939333480623),(1466,1013414382380908701),(1467,1004407182857732255),(1468,1085498367650930864),(1469,188025011920966),(1470,1387159816547794973),(1471,172876403910414769315985491131825022615556),(1472,1720444883153960991),(1473,1720444883153903647),(1474,1396176911138742319),(1475,208915598680093),(1476,140202833830078),(1477,8670825501939333480621),(1478,8892398125842777112708),(1479,8228103644170304241823),(1480,8154316667875466035357),(1481,855787295642722459),(1482,14094897809208430526543),(1483,170428463505433),(1484,1062978720179642575),(1485,13577312605488510902349),(1486,139104932954299),(1487,1139544862318485692),(1488,9150598492536652300488),(1489,210015244476478),(1490,626471413245571829303818190980),(1491,1121528812863561912),(1492,76775054691283354877313156),(1493,1720444882952609847),(1494,131957099831405),(1495,1004404981955256466),(1496,13624737991),(1497,126458804101314),(1498,1085498367583789254),(1499,8781708647607618191522),(1500,72846562340417467099250820),(1501,596759038692632340331748262020),(1502,1720444884227678255),(1503,1071983718196175011),(1504,1076458179221815459),(1505,1008928922883293336),(1506,14020939695025891532845),(1507,89464975092337560468619289),(1508,1540282754305286169),(1509,2292152470062705267505270049783812),(1510,589330490102348389323419811972),(1511,139653010899039),(1512,9187577500138790633496),(1513,12214804537),(1514,25234423929),(1515,169328750395421),(1516,94911671369464737429815322),(1517,107597165277088418942205956),(1518,216059269972043),(1519,22817767501),(1520,140203773345882),(1521,22817808461),(1522,9335151508813492912260),(1523,1144037459177726008),(1524,22971214012268776272216068),(1525,188185324266968836263553056772),(1526,1121530463137759433),(1527,1845887458651552665290885348507652),(1528,186923487027225),(1529,169328549109785),(1530,1531274456075919364),(1531,337809559236263940),(1532,1121530463204597913),(1533,479136349937748310581651186882163220021252),(1534,188180185373013794954013704196),(1535,856757873811462468080356179972),(1536,1032545359389986467116031819780),(1537,933444573017417485192437743620),(1538,285878490688016073626736040033316445072090396727754756),(1539,1121500773102272662),(1540,1121530462130856089),(1541,1121530463808970936),(1542,21103076649220553042591711637287256068),(1543,12618653910390977314841),(1544,131405062922434),(1545,11437553315291949621270),(1546,1008927827197264061),(1547,1697910392141611088),(1548,23690182724),(1549,1080992566851936337),(1550,1121506270793760822),(1551,732949361370965355011336642568),(1552,1387141124581597225),(1553,62266099929281262238433412),(1554,12987070831177568460873),(1555,1085498367919390893),(1556,569475994928869700700484108292),(1557,10200875029),(1558,186923487027273),(1559,871582328814331690534245572632),(1560,50580286636057),(1561,519992667611708397774500021082890246750302),(1562,1387175209643384873),(1563,66524413239325),(1564,229251932823572),(1565,1085496718383702214),(1566,22817759309),(1567,76473561160182542556594308),(1568,207265190150185),(1569,66524480471081),(1570,103911969456169),(1571,12101424440460393652249),(1572,99135496223567200024600601),(1573,8120664105),(1574,65304694192396882016498300664494129173),(1575,732932442866499698745286098952),(1576,1004407183126167711),(1577,169328817668125),(1578,169328750559261),(1579,1121523315305423032),(1580,202317723713553),(1581,22817767453),(1582,22817808413),(1583,37782953379275916636635140),(1584,1121530463137636505),(1585,139104597270685),(1586,231451224637476),(1587,195720318099492),(1588,1121530463137636535),(1589,1121530463808167990),(1590,1121523314298650777),(1591,66526627954707),(1592,15348200029416862744649),(1593,40134926172185),(1594,14500527983608702484484),(1595,20106541023113979576993762021455478788),(1596,169328817545236),(1597,10920972421984172711972),(1598,196271215050812),(1599,4612122919274463846432),(1600,12214804485),(1601,62266837830567208183529512),(1602,563016477834674217),(1603,1477234009393668104),(1604,66524211912724),(1605,23576857725378635946409988),(1606,8120508441),(1607,14500527981410014773252),(1608,113945944390558319227928635),(1609,1387159816480686109),(1610,314460346356524550655381127172),(1611,269899037712958529229006356484),(1612,66524211912729),(1614,343044507523974904143918361973277307568260),(1615,162731479343111),(1616,1585320401457225760),(1617,990912328639266975),(1618,11437553315291949621273),(1619,12987016787982039982109),(1620,1013431976445870161),(1621,128106796474565),(1622,973113960970590056640696942596),(1623,12618428731513885835358),(1624,208915598811195),(1625,520008283728112553293460912598007205199878),(1626,20670021637),(1627,13577366650333440614441),(1628,111225344864146485733040165),(1629,22952001543),(1630,209460992081940),(1631,210564866252859),(1632,3501389874567100806488516577733373959258374150),(1633,51344007512731204797074216073794994180),(1634,14500527983609038028804),(1635,33615953926090834850459269164345757952456909701124),(1636,172876403849582398203907009021298186698756),(1637,68727597391913),(1638,13624737989),(1639,103373414390123830748315666),(1640,114859169046798117036761134),(1641,284376797733340127839409975735451064584412764464807942),(1642,4612172460519766851664),(1643,15829202484018541199385),(1644,1711436585461317677),(1645,1711436585461309485),(1646,8519572712786697987837128723267588),(1649,195720653676585),(1651,6247170342644407927696950864953348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2195386,get4 s2195386 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2195386 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ac2aa8413139d 0x1fcc45f84e914ee 0x13a43ff4abf8536 0x23d23ffc27d0cd6) (w 0x1a3a3ffc7ff15b2 0xa4c4988c9b81ca 0x1bf44a0829d193e 0xbe414087150e1e)) (q (w 0x14645de81c10ffe 0xa7618f85110a2e 0x1ffa66fc2f90501 0x1f4c38987ff9536) (w 0x2afc18f89b5053a 0xa7614d84fb0a22 0xa6c3f9827d1189 0x268431b829c936b))) (q (q (w 0x26844da82b10c66 0x32c13f429d8c66 0x1fea55fc8e7136b 0x338655f827d136a) (w 0x339644d87eb04f9 0x1ffc38b89c919c2 0x33860a584e48fff 0x1e7c3ff82bd19c9)) (q (w 0x124c31984fb0a22 0x4be097829d091e 0xdfc08286db188d 0x3154656819d08a2) (w 0x67214ec0cb057a 0x1b7455281050296 0x1bbc14e87171392 0x1f4c5de89310d66)))) (q (q (q (w 0x1b6406585190a2e 0x124c24788a111da 0x205444288510a6a 0x6b4654825e8297) (w 0x32c49887511142 0x22144288285191e 0x3fa14ec1c1102a 0x31455280db19c2)) (q (w 0x1ace263847c88a3 0x114445081ad0ab2 0x24c4347874d018a 0x272436e8ce3177a) (w 0x1c3c38b896b136e 0x214429a829d0e2a 0x101214ec815110a 0x338c1c2879507b6))) (q (q (w 0xf6e39d894f0b46 0x97e498875104bd 0x1a3c5de811917b1 0x2f5c3878727136e) (w 0x97c38183db05fa 0x139c2248069041e 0x15642ae84c709d6 0xa7415e88a1035a)) (q (w 0x146428b851111f6 0x205c442885109f6 0x52c0e08887102a 0x11b208cc12f123e) (w 0x46437b412f8866 0x22c208cc07901c6 0x18cc3f7885f04fa 0x38c03c8119116e))))) (q (q (q (q (w 0x52e665891c8233 0x97e3df86df0945 0x303214ec2ff18f1 0x336c17ec4e309c2) (w 0x291c65943db9636 0x1141d383db0f8a 0xa7405f80c5022a 0x1232202c6750b96)) (q (w 0x182c16c842102e6 0x333a0f1c1e303ea 0x78c1434451818a 0x1b44383845109a2) (w 0x172c34b86b50dce 0x336c1ed84e309c2 0x277439487a71636 0x1f4c3e887d5148e))) (q (q (w 0xac415782ff080a 0x220442688831022 0x20dc15f82bd113e 0x28ea0f1c3210646) (w 0x78c202c6a30f96 0x47c4a541e385fe 0x6b40f187c0823f 0x20dc15f82bd113e)) (q (w 0x38c08c814b05fe 0x1146328863483c7 0x3143e2853d0ed5 0x19d42e5829d07b6) (w 0xf6a14eccc3063e 0x291c4ee84850726 0xa7614e87d30fa2 0xaf444f849111d6)))) (q (q (q (w 0x22044268811106e 0x5cc243453d9996 0x1ab4370811f0da3 0x336c16b85a7028a) (w 0x27743948b1b0cae 0x19e43e987d1148e 0x204442688810a7a 0x38c0f1814b1996)) (q (w 0x2f6208fc11905fe 0x1ab419687010942 0xbfc65a867318b2 0x7c433b41e39926) (w 0x167c2d381e305aa 0x336c65a8bbd1926 0x1e9c4db8b1b0cae 0x1eb44ee87110e52))) (q (q (w 0xafc31d87af0f6a 0xb4442341e385fe 0x2ce20f8c14b03c6 0x128626385570892) (w 0x1441fd8c4d0901 0x14462d8c0c80a3 0x13ac273884f041e 0xc8c40884490aae)) (q (w 0x1d4447c875f0642 0x2f5a028c84d1102 0x169c2d48c0d1972 0x145c25080510c0e) (w 0x213440884fb05fe 0x1f140d686731102 0x1efc39387c70f4e 0x78c15e889f1962)))))) (q (q (q (q (q (w 0x1f1438985110296 0x1460a581f11962 0x13e4db804f0ced 0x146428b8cb10f7e) (w 0x220442682ff03e3 0x144288814b03c6 0x2a6450d810480a3 0x145c1ed44a18196)) (q (w 0x14f6440884d1022 0x308462a85171981 0x1efc38987270506 0x213417f853d0f8a) (w 0x332423e453d9102 0x1e9c65b8cc708f6 0xf6c3e287c70ebe 0x227c24888eb0a2e))) (q (q (w 0x19cc288853d057a 0x14f6440884d1022 0x14429e851103e1 0x52c0f1884d1102) (w 0x46417f80e3023e 0x138c27086ae80a3 0x2c6c32b821b19a2 0x1a8c37e87cb03ce)) (q (w 0x70417f87df0e2a 0x52e114826c823f 0x6b41b683690492 0x72c08f82bd113a) (w 0xb244d0862d054a 0xc6c18f8321118e 0x1b4208fc87d101a 0x78e34b86e709a2)))) (q (q (q (w 0x2f1416b81450806 0x27743948b1b0cae 0x19e43e987d1148e 0xbfc406887d023e) (w 0x14f6662893083e3 0x1c4c65a83210646 0x19d42e582ff0f8a 0x32ec65887bf136e)) (q (w 0x7c465887c5148e 0x25c2d0860c8d5f 0x1f1c3d386af0132 0x7c43e081f11962) (w 0x10bc66941f185fe 0x19d424283230642 0x1bf452186791756 0x1c5438787c50fa6))) (q (q (w 0xaf454c86d9007a 0x203443e889d11d2 0x1dba357c2ff1092 0x128443446d18d8e) (w 0x224a250c09510b2 0xaf441287e9053a 0xa7617f84a1106e 0xb5c2d3814503c5)) (q (w 0x32d458d865719b6 0x1c4c52389dd0e52 0xa7433c87d30fa2 0x124c24786af0942) (w 0x6720f1c2ff03e2 0x1ba458d810509c6 0x1c5c35c87c50dba 0x2a6406585170db2))))) (q (q (q (q (w 0x124c247889d11d2 0x14d41918321023e 0x203442481e305fe 0x8fc498411f90fa) (w 0xb5c33b89ff02ee 0x1c3c39389b705aa 0x138c4d3894f0fbe 0xbfc58d865709c2)) (q (w 0x5dc11f893283e3 0xb5c33b89ff018a 0x1c9c4db828305aa 0x7c43e287bf0e26) (w 0x144402741f185fe 0x2c6c3df85190a2e 0x22740d68559098e 0x13ec17f81f1057a))) (q (q (w 0x13e43e880d1092 0x124c44e82bd03e1 0x203443e811f009e 0x115a027c1e31092) (w 0x253c4f383830eae 0x338c65b86071646 0x7042d08bd718b2 0x1c4c3d389b7196a)) (q (w 0x1f143e387bf0f22 0x13c17f85351962 0x40208fc1e30ce6 0x27cc29e41f18196) (w 0xb5c5de89ff02ee 0x1c4c5238727136e 0x168432b87c50f7e 0x101465a423f85fe)))) (q (q (q (w 0x16845a9860c853b 0xa7411f8099012e 0x78c027811f05fe 0x13e08c80e300a2) (w 0x22d45318cb11165 0x15b464e88b080a3 0x18b415288af03b2 0x217c328864d0c9e)) (q (w 0x292208fc2c90fde 0x9fa0f1c5cb0726 0x78c1ed87c50ebe 0x85c5aa423f8196) (w 0x2a9414382fd0b52 0xf6c3e2875f0e26 0x32c11f86730a2e 0x124c247888d1152))) (q (q (w 0xc7c4528051023e 0x217417f82d10636 0x14645988290fda 0xa0a08fc21303e9) (w 0x84e0658aad12e6 0x24c4383811f18e9 0xb5416b817700f6 0x1f143df87130e4e)) (q (w 0x19e45de89ff1962 0x1fb442e82ff197e 0x13c45980511052 0x79a028c0e30232) (w 0x157a08cc1d104c6 0x228208fc36b0c36 0x23ea0e8c8cb10de 0x9ac1b542178a22))))))) (q (q (q (q (q (q (w 0x1bcc3858118847f 0xa1464f80c50d1e 0x1ed438886fd1346 0xafc0e0863b0f5e) (w 0x289c0d5811e8233 0x46208fc29b0cda 0xc8418f85ff05f6 0x45214ec2bf1886)) (q (w 0x311217ec1ad058e 0x11a402243db857e 0x5940b0855f022a 0xb1c1b682290632) (w 0x9f448b4045835a 0x1892202c8831026 0x9ac1b58553151a 0x101408f865f166a))) (q (q (w 0x2a6208fc8831026 0x189444f85c913ca 0x157c27d8361035a 0x13c423385bb0aaa) (w 0x248c08f82f9139e 0x38c14e88131106 0x2cd208fc31b00a2 0x115e2a8836b04d6)) (q (w 0x245a08cc1f30231 0x220c22b866d0b62 0xa7618d829d1026 0x17fc14e81191245) (w 0x21a208cc321063e 0xa7604c8093076e 0x243c30f857f11d5 0x272423f8a8d0706)))) (q (q (q (w 0x115e54c80cb0e2e 0x1c4429e893f121d 0x9a406b84870ed2 0xdb415382a509f6) (w 0x6b4163898b1742 0x18b422b889f0922 0x13c423385bb080a 0x213444088c9139e)) (q (w 0xf6c40888131106 0xc8418f83230636 0x145c64a440585f2 0x214c08580d7090e) (w 0x228424881ad058e 0xa0c05f8213018a 0x1ebc3d687111486 0x232c49182bf141e))) (q (q (w 0x10144288885102a 0x38c08f811905f2 0x230a08cc31f00a2 0x18cc4c8831f1342) (w 0x101616488c4823f 0x226a250c1c118e5 0x2a4438b89c9157e 0x123c249863304fa)) (q (w 0x1b662be88068d5f 0x18cc5668c6b0d5d 0x1c5c4e4827e8d5f 0x47a36dc0cb1532) (w 0xa1208fc31f0d5e 0x23b40e081051436 0xaf4164864f0b06 0x26f413f46af8196))))) (q (q (q (q (w 0x123c47681050dae 0xda40ca80cb0d5e 0x232c164831b03a2 0x2442082c11f063e) (w 0x1abe32781d18afa 0x1b6c47646d78592 0x1b5c249848f1142 0x47c465810505f2)) (q (w 0xc7c02880e30232 0x2324437889e820b 0x253c0a28bd88233 0x3344384870b0e02) (w 0xf40e085ad03de 0x3214408888111d6 0x1f2c58d86570806 0x1c3c35186fd0e4e))) (q (q (w 0x47e15e82ff0e2a 0x227a0a2c5d30ae9 0xa7419646d79896 0xa0c26884e108f2) (w 0x1ca43a48b1b196a 0x7cc61b89dd0e22 0xc8431d87af0f6a 0x30ca0f9c2bf05fe)) (q (w 0x131c2cf855509f6 0x11a458d8657122e 0x1a8c08f89b70f96 0x84c54c88c90e1e) (w 0xc7c2ff82d1057a 0x462196c2ff0642 0x144071832d1896 0x41417f831f0636)))) (q (q (q (w 0x209442c8c028de7 0x1ebc17f8711196a 0x1bdc24881f28def 0xc7c18d8119141e) (w 0x195c2cf84568233 0x1a8c08f87cb08d2 0xaf4109811f9532 0x17fc07186f30232)) (q (w 0x41417f832100a2 0x7ce0b283188233 0x1b5a22bc1ad0229 0xcb40714045808a) (w 0x2324022810500a2 0xc7c18d829b1896 0x414328811905fe 0x11602880e305a2))) (q (q (w 0x243c30e86170ae5 0x122427d83911742 0xd2196ca43090e 0x47a379c00b001a) (w 0x17fc66582ff0642 0x1c3c20e853c823f 0x3b4075832d0de6 0x5940b0810b01ae)) (q (w 0xdb411482690632 0x12440d682c710a6 0x2204464811f0dae 0x20444098883109a) (w 0xb4408c80451996 0xc8c18d805101c6 0xbfc3288321063e 0x90414a4045820a)))))) (q (q (q (q (q (w 0x5f449841058526 0xbfc268879a8233 0xc86182841e823f 0x13140b2840b00d1) (w 0x1eea196c62b097e 0x107e439800b0012 0x155a29ec62d16e1 0x26cc31d46d782fe)) (q (w 0x89417b46f78c0e 0x257c38e470385e2 0x2f223a6c2930e13 0x11a42af45058a0a) (w 0xe961b883a48ea3 0x11fa3abc46907a5 0xf523cfc0cb0ec6 0x18c2e247c18b06))) (q (q (w 0x1b0458147cb80ca 0x1ffe07082930e42 0x14001830f04f1 0x18b4423c66b102f) (w 0xdb412b826c909f 0xc4fa8bc30556 0x24fe164805f00ba 0x42c12b81a1011d)) (q (w 0x257e01180210556 0x41c047824d06d9 0x111449f895f01da 0x26ac4d086830c1e) (w 0x213c53982c90676 0x42a427c62d0cce 0x8c01081a101da 0x1fdc42780e2927f)))) (q (q (q (w 0x213e316884704de 0xdfc1c9821f16fd 0x19545c38a231706 0x26dc23d84850cb2) (w 0x1e043af8a4713ba 0x1fec29d87850f06 0x19340858495032a 0x8c0108017059a)) (q (w 0x136431687e50fba 0x2c0458149738a0e 0x6041998368934f 0x1fac166897301ea) (w 0x140018279134e 0x26ce28387f309b2 0xd9c0d0824d011d 0x269c3f582cd0216))) (q (q (w 0x1a0c27d8857088a 0x26cc40d83350d0a 0x84002800304f2 0x26ce3f984d90046) (w 0x23c29685ed15a9 0x269c3f5810b0342 0x1a0c27d8857088a 0x1c03080030d0a)) (q (w 0x1fcc31780230042 0x291c58c897290af 0x19644d387c50fd6 0x1de24b9c4d90a0e) (w 0x215c27d82cd134e 0xb744b9881b0d0a 0x1fcc26c827905c6 0x213c3de89b305f2))))) (q (q (q (q (w 0x200c0018005000e 0x215e2c0877685bb 0x25ce00380050006 0x25124d9c5a10029) (w 0x27d606689e5870a 0xb2450dc62d0c95 0x15f44d98b2294c7 0x11ec3b0880712d6)) (q (w 0x1dcc4b987fb0706 0xc00384d914c6 0x213c3de82dd000a 0x200c00380050006) (w 0x213e582868c85bb 0x212a531c3350d09 0x1a14425c3350676 0x13ec283881b151b))) (q (q (w 0x2afe2c0839e9523 0xa6614c86470aed 0x1faa56ac5e50d05 0x31c400a4b05859a) (w 0x201c23d857d137a 0x1c00280030706 0x2d564e48aa496a7 0x29145b8c1c10ee5)) (q (w 0x1400182cd0ef2 0x2dfe15784c7000e 0x1841e8846f07a9 0xa62013c0270042) (w 0x12143e188070722 0x1c00280031606 0x11be5bf82dc8533 0x192a5bfc5b10b29)))) (q (q (q (w 0x2f163168bc38b02 0x2f143fd8b531435 0x2a4416e84c7100e 0x7ba16ec46f1006) (w 0xaf40e08b230c0a 0x1dcc00a803d188e 0x1400188070afa 0x1d2437e896b000e)) (q (w 0x11be1c1847b0ec2 0x1de43fd862d0c96 0x18b43268493091e 0xc0038005098e) (w 0x11bc582460585ba 0x1fca237c605098e 0x1a1418d829712d2 0x1de414c85111036))) (q (q (w 0x11bc32484930a86 0x11ec3ad89411486 0xabc263862d0706 0x14274876d0c0a) (w 0xa5e16e8003000e 0x1dda14ccbb30799 0xa5c3be848f17da 0x18b400380050006)) (q (w 0x18b4423829785ba 0xe0c3cf446f8592 0x211e15e87ee8c0b 0x123c3bc87fb0c0a) (w 0xbe4237864d0926 0x1400182970cd6 0xa5e16e862d000e 0x1fac237c49308ad)))))))) (q (q (q (q (q (q (q (w 0xb740118021108e 0x1a1440d4605855e 0x2a46316864c9437 0x2c1616682dd0926) (w 0x1e7c1c188570ef9 0x2f1600380050006 0x70401e89ef0509 0x201c2c087730ff6)) (q (w 0x1dc413787f301c2 0x32c3028bc505fe 0xa5c3de8b050ef2 0x27be0018005000e) (w 0xe0c38a896b1645 0x123c0e087fb050a 0x181431686490ee6 0xb7458287790196))) (q (q (w 0x1c14b87bd0b42 0xa5e4f78003000a 0xa0a4f7c7c50cad 0x2dc414248339066) (w 0xe0c23f87650d46 0x19242478b718ff6 0x32c14b880f0db2 0xb743028b050ef2)) (q (w 0x18b400380050006 0xb762d68944852f 0x206a302c7671645 0x270a3b3c4fb14e6) (w 0x14dc14249c38382 0x338c4a245378382 0x2c163f287dd002e 0x15cc2bb85df03b5)))) (q (q (q (w 0x2f6627d8486978b 0x42a601c2130ef1 0x8c01081a3031a 0x6440c582f29843) (w 0xa5c31c87aa9867 0x30de00380050006 0x76c40385dd0ae9 0x1dc41378331011e)) (q (w 0xdbc0d681a117ce 0x14001867106ce 0x13e425e4c43800e 0xfc4334876d1866) (w 0x184454e820b011e 0x15d42e485d30886 0x1dc41378807178a 0x174030880317ce))) (q (q (w 0x19c4317862d00be 0x1400182970f56 0x3d25e2c1cb000e 0xda40858c210542) (w 0x9a40f38bc5035a 0x32c3f58c4304b6 0x704140828505f2 0x1c4401180210ee6)) (q (w 0x30dc3da86fd0f5e 0x2f160028003000e 0x104610c4e115e9 0x1a3c4a586a90d5a) (w 0x33433487bd0642 0x7bc17c80cb018a 0x18640e08281050a 0x1f943ee801704b6))))) (q (q (q (q (w 0x1c00280030c5a 0x310e38889dd137a 0x35c2bf84970221 0x9bc3f98293100e) (w 0x840d68be70ee2 0x1eb44a086710046 0x310c1b3836f0636 0x1ed437e8bc50ee6)) (q (w 0x1c14b8c370f5e 0x1de25e2c0050006 0x1dcc3888bc517e6 0xc0038c370f5e) (w 0x1c443b98a9b000a 0xc0038c370f5e 0xafc3f74a9b800a 0xa5c3d58a9b178b))) (q (q (w 0x2a6e00380050006 0xda42f08185011d 0xcd454a86830d0a 0x19a43de82ff0ee2) (w 0xc003862d05f2 0x2f9e54d881b000a 0x1c4414081c10fdd 0x1eac621c63f0f5e)) (q (w 0x1c0028003052e 0x1c14b87ab178a 0x2f9e5f380050006 0x23a622c33b13c5) (w 0x178c2f0861116ee 0x2f9c42586830d0a 0x1eaa54dca9b1036 0x1400182970c7a)))) (q (q (q (w 0x16c44054b77800e 0x205c1638c0297cf 0x18b45f3866905f2 0xa5c3d58a9b055e) (w 0x2f9e00380050006 0x11ea241c5670905 0x19542b3c9bd0ac2 0x313623c82849807)) (q (w 0x11fa62ccb230382 0x32c635c2850aca 0x300e4ee8c0298e3 0x194c639c5630501) (w 0x1e3c6018c59055e 0xabc31e87af0e22 0x1400182970f56 0x2f9c3de87ef000e))) (q (q (w 0x2a6c00380050006 0x2f9e42586829537 0x19da63ac2050b2d 0x26ca63cc325170a) (w 0x1c00280031536 0x2f665ec8684991f 0x1b843de84d10249 0x131c1ff86ad0cd6)) (q (w 0x1c00280170006 0xbe4366862d0fca 0xa141418143043a 0xc9c06286bf08fe) (w 0x1ee45ec881b063e 0x290c3d78711137a 0x1eb44a082930636 0x1eac15a80e516ee)))))) (q (q (q (q (q (w 0x1c0028003052e 0x1db42638ab4824b 0x290c35b847d0de2 0x1eaa055c9bd0156) (w 0x1c0028297178a 0x31405546b78006 0x18fc3d787ad0f6e 0x24fc085892901ae)) (q (w 0x8403082c7035a 0x1f9c02f805d0046 0x1f0c13787f70c5e 0xc14b87ab024a) (w 0x2ae35b8007000a 0x1ef235fc2ff16c9 0x131c17c82ff0cd6 0x26f438886cd0506))) (q (q (w 0x1adc13787f70c5a 0x1de409287c30182 0x1c00180050156 0xc14b87ab13a2) (w 0x2ae35b8007000a 0x1fda370c5f1011d 0x2ac13787e781c6 0x1c00281250f86)) (q (w 0xb1c4af40ab8006 0x121c06b80db0fd6 0x212c27d8683088a 0x4943e180ab14e6) (w 0x1adc32087ad1486 0x1400182970f56 0x2a5c3d540ab800e 0x1c0028003052e)))) (q (q (q (w 0xbfc32b4125991e 0x30dc3d789dd0d6f 0xcd45c44929991e 0x156c248812e952f) (w 0x1832097c1ad0ab2 0x2ad62ad825b0892 0x38407f4c9586d6 0x32c64a8195193b)) (q (w 0x1e9c030812f0ef2 0xbe43db86dd0f6a 0x12fc17484bd0cae 0x13443b684c70c5e) (w 0x2ddc3d789dd0caa 0xad46478a9b002a 0x9bc3f982970f56 0x1c00289290ee2))) (q (q (w 0x145c0f140618006 0x172c1938930825f 0x13ec33a86790b9a 0x1db454b881b00c2) (w 0x13842688305129e 0x5c32a865702a2 0x277464787e50fba 0x2ddc3d689b70f5e)) (q (w 0x1eac15a8a9b002a 0x1dc413787f3052e 0x1c00287bd1252 0x49440140618006) (w 0x1400187bd00c2 0x17c43bb4061800e 0x140018525011e 0xdaa092c445000e))))) (q (q (q (q (w 0x2d9a0f1c061102e 0x205c0f1866b032a 0x182412d81251006 0x5431686830b92) (w 0x13ec14580611536 0x1edc3c487b50f4e 0x1c002800316ee 0xad43d541259096)) (q (w 0x1c0028003052e 0x18b440b866883c7 0x4942cf828b00c2 0x2ba45bb412583c6) (w 0x49440d84fb03c6 0x24a42e589329253 0x1f7400b8325064e 0x49440d80ab0fca))) (q (q (w 0x140018a9b002a 0x49440d8679000e 0x78c5bb87ad136e 0x5c347412589f6) (w 0x19d2055c0ab0fba 0x24c2494c5cb0a16 0x181c21180ab8156 0x543f287dd0b3e)) (q (w 0x19d43da87a71536 0x78c5bb87ad136e 0x19a400380050006 0x18414588170c5a) (w 0x2a5c2e580aa952f 0x2a6c00a87e50fba 0xc9c00380050006 0x17944034a97864a)))) (q (q (q (w 0x1c00280030f16 0x1f943ee80aa96cf 0x49418d86848157 0x11f254bca971036) (w 0x11ea0a8c151029a 0x314a647c3fb07fa 0x78c5bb87af0e22 0x2ddc3d789bd02a2)) (q (w 0x1244086415183c6 0x314e0118021035a 0x314c40185070a75 0x1e244df83830efa) (w 0x2a3440d80d70f6e 0x2a5c14980e10fd6 0x78c5bb87ad1282 0x1c00182970f56))) (q (q (w 0x200a64ac125000a 0x131c3354c9f9446 0x1841458817192a 0x145c33d48178c5a) (w 0x7343f74c958b96 0x205c3f287dd1642 0x384546881b192a 0x26dc54d801501ce)) (q (w 0x2a5c1498291024a 0x78c5bb87ad1282 0x54400280070006 0x190450386b2824b) (w 0xa5c3d582c10196 0x54600380050006 0xa842a185111435 0x6b40858115090e))))))) (q (q (q (q (q (q (w 0x1db40118021058e 0x1c002806109d2 0x1fac3d68a430006 0x4943e18c3702a2) (w 0x78e0018007000a 0x35c16381ad0215 0x1fac011802103c6 0x1409287c302a2)) (q (w 0x2ad20a8c003000e 0xa84243836d09f6 0xb1c0d6810b01ae 0x2a6c00a80230042) (w 0x1eb452187b50f4e 0x544333859f186e 0x4943e180610c5a 0x78e0018007000a))) (q (q (w 0x78c3bc82c10425 0x18b40a8866b05f2 0xc14b87ab00c2 0x2aa0a8c007000a) (w 0xc8c5c040ab8b96 0x32c4fd828283c7 0xa5c3d580610582 0x1c4400380050006)) (q (w 0x84e3168c370f5e 0x2a6c00a8bbd0155 0x30dc3d689b703c6 0x9bc3fb81511006) (w 0x1c00281250f86 0x19c403c40ab8006 0x1fdc03086511536 0xa5c09287c304de)))) (q (q (q (w 0x18600380050006 0x4943e184fb14e5 0x206c0028003000e 0x11144af407980c2) (w 0x2f9c1638a731096 0x18440d80791632 0x1c00281250f86 0x30dc3d68a430006)) (q (w 0x206a030c2130fd6 0x1e62e48be70156 0x1eb44db8ad31035 0x1e40a88803186e) (w 0x2ae126826c80f3 0x1dcc05583db06d5 0x2f9c27d853b032a 0x17c03c8a731096))) (q (q (w 0x1eac09287c31536 0x1c0028003052e 0x200c61b87b70f12 0x18603084c702a2) (w 0x47a03cc30f05dd 0x1494342411f8196 0x13645554125867e 0x84e2cf865c82a3)) (q (w 0x25f214bc0e7090d 0xd642ac42a1859a 0x19765b386808647 0xcfc0478bb71015) (w 0x143418335067a 0x200a32ecb670cba 0x1fdc3f9831f1496 0x204a405c65d1036))))) (q (q (q (q (w 0xacc15a87eb08de 0x205e0118021055e 0x115e011802108ad 0x193c36c80511035) (w 0x1c7438887de9097 0x1dcc40b80e10526 0x1de400380050006 0x1c0028003059a)) (q (w 0x212e40d831f1096 0x1de407080cb0e99 0x14001884b0926 0xbfc40d831f000e) (w 0x324c4fc474d902e 0x19dc5d589ff1922 0x1c4439489b71636 0x18f43d787ad13ba))) (q (q (w 0xbfc18f87e50fba 0xc40b874d0f56 0x1d3640d8007000a 0x202a425c4e10ca9) (w 0x1fdc32e87f30e9a 0x202e16684568e9b 0x124c3bc85110ffd 0xc7c00380050006)) (q (w 0x2fb45b847ff8fee 0x202c3bc80cb100e 0x1400180070c66 0xbe4384495f902e) (w 0x3840658ad90526 0x124c3ff87790eda 0x1fdc18f881712be 0x1400180070c66)))) (q (q (q (w 0x4440d080f48fff 0x8400182cd022a 0x141c5a948178046 0x18cc33584c70c96) (w 0x206c3ff87e692bf 0x1d343de87f30cba 0x1d360018005000e 0x2e143f3c0d91265)) (q (w 0x19dc4ff829302f6 0x1eb44db89411756 0x1f943ee8017155a 0x1eac40d82bb063e) (w 0x1ffe00380050006 0x15a24bec31f13ed 0x339c1c18af50806 0xa4c06b8c530ff6))) (q (q (w 0x1e3c4de87111282 0x70431f87af0f5a 0xc7c3f287dd002e 0x1eac15a897d1006) (w 0x1c3ff87eb1036 0x1d343f78003000a 0x1d363f9865d0fee 0x1cc618486970e61)) (q (w 0x129418d811705e1 0x2b0a3ffc5010cf2 0x2ac4244497d9282 0xc9c06e829293ef) (w 0x27ee1828cd893f3 0x3162503c9bd1369 0x1c44140878f0ca6 0xad40e0863b0f5e)))))) (q (q (q (q (q (w 0x292e60187ae9437 0x482546c2b50c76 0x286c5464a97814e 0x2c8c1ff86549437) (w 0x5ec33c4a8d8b56 0xa1254dc3270526 0x18ec3d78711129a 0x70415a87dd002e)) (q (w 0x1a9c0658040929b 0x87c0f78b230706 0xa040a683090432 0x1e3c38886fd050a) (w 0xad431d87af0f6a 0x286c4a6872f0382 0x131c32c494d85a2 0x25343b94a1b85f2))) (q (q (w 0x1fcc00380050006 0x76c2bd494d8e9a 0x2b0e0ed8574956b 0x27025a9c2050ba6) (w 0x25f438740c98192 0x67414789fe92fb 0x1a5c4a786ef1262 0x73418384d909c2)) (q (w 0x25f419088330caa 0x26dc3f287dd002e 0x1c4c3e287170dba 0xa14387894113f2) (w 0xa3e15980cb0382 0x1e2c2e98b530b2d 0xa3c2cf85a1101e 0x1dcc4e1877d0b02)))) (q (q (q (w 0x206c15980cb100e 0x1d344a688130cba 0x1fcc0028003000e 0x2e9c4b98026851f) (w 0x9e16684951016 0x2c8c06680c518bd 0x1f7400b82b11386 0x202a407c3830fca)) (q (w 0x25f6401880b8926 0x9c3fd880f0fdd 0x204c3f9828f0fd6 0x136423d428f929a) (w 0xe0c4058803101f 0x32c3f580270ff6 0x1dcc15881c1050a 0x1e543cb89c90d46))) (q (q (w 0x253440987f3051e 0xa3e0028003000e 0x1fea4fcc507134d 0x1fac166849512be) (w 0x18cc33584c713f2 0x32c29b4b53861e 0x2d4e5a988028a6f 0x2d4c40b89f90ef1)) (q (w 0x197440d87f31006 0x204c319866b098e 0xa3c3de830f129a 0x1d340018005000e) (w 0x2a942888af0902f 0x202c3b6877913f3 0x19ac263881715b2 0xa3c3de830f0c66))))) (q (q (q (q (w 0x206c3a6894d1026 0x1c00280030cba 0x1d8c552428f8fe6 0x1b741d5465d8196) (w 0xa0c38787171486 0x2c0a1d5c0cb0f3e 0x13ec340474d89fa 0x11ec64b85688ec7)) (q (w 0x1fce3f287dd002e 0x205e28b83930909 0x2536102834705ed 0x165a0e7c6f5039d) (w 0x17bc3704b53849e 0x2d9e10282f68dc3 0x19625b8c4d108f9 0x6545594b7789a2))) (q (q (w 0xb1c0d683649567 0x2f9e12b81dc9703 0x1a2261bc10701e1 0x5c433c4c53868a) (w 0x149c3444c5f82de 0x11142ca4c918bd6 0x115a64ac4bd1927 0x288c40d44578922)) (q (w 0x325e147831b0676 0xa3c15380d717b1 0x16525ecc061055e 0x192a654c3eb0bae) (w 0x2bd43fd4cad8c66 0x200c4de802709b2 0x257c5e84cb39016 0x32cc3de8633061e)))) (q (q (q (w 0x202c40180e30ee2 0xa2c3b982bd0fd6 0xabc5e28813051e 0x19c40028003000e) (w 0x23e222808e92bf 0x1a0c00286e117cd 0x18419d82a5127e 0x1de2370c28f055e)) (q (w 0x206c3708847908e 0x14001800712be 0xa3c19d8bd88dc3 0x25f24afc6e10ed2) (w 0x18415380d7027e 0x200a4bec2af051e 0x202c64f4bd1992e 0x2f14409897d0636))) (q (q (w 0x206c37087d10ed2 0x14001884712be 0x13f424346e1800e 0x257e3708640908f) (w 0x121a4bec4610c3d 0x3345824bc58a22 0xe0c2d2847f018a 0x26f43c783831646)) (q (w 0x5437086410f5e 0x2f6600380050006 0x79c224825b0c45 0x15d41c881cb0762) (w 0x201c3c585d31876 0x140018b230b3e 0x12221d8c1c1000e 0x1ab41c8894b014a))))))))) (q (q (q (q (q (q (q (q (w 0x201c3c5814d1876 0x5c0018281050a 0x1f943ee8007000a 0x79c12d80ba814b) (w 0x174c61d85750396 0x16c43de40bb800e 0x2943c583210176 0x7041d88381100e)) (q (w 0x1e3c00380050006 0x1bf43d7871113ba 0x1eb452187b50e92 0x1fec5ec86e10c82) (w 0x60461b40a58fde 0x9b4001864f06da 0x18405dc2a503b2 0x27ac197805f100e))) (q (q (w 0x1b8400a88370ee2 0x32b43de828f0ee6 0xe060018005000e 0xec23eec4d9168d) (w 0x1be43a2876112d6 0x1b84601847b0763 0x1ef43b984d90706 0xc0028007195a)) (q (w 0x26f41d84bd98702 0x202c3bc80cb08fe 0xe041c18bd91006 0xc05288130ee6) (w 0x1fec3708007000a 0x32c4e187ee814b 0xc002880b0ef2 0x2c121c0c7fb000e)))) (q (q (q (w 0x5406680c50b4a 0xc36c89c31646 0xec61c18007000a 0x1ef43198cdf0cd5) (w 0x1a8c23d84c709b2 0xec43ca87971392 0x1c1c187730382 0xec640180050006)) (q (w 0xa94154833901e1 0x1b6614780610006 0x7741b6857d04d9 0x3c415180890302) (w 0xa3c02f80050006 0x1b841c083b08547 0x2d4a052c0a50ff6 0x281c3d7438184ae))) (q (q (w 0x1de21d8c6e10c82 0x1ebc4de847f0196 0x2943d586e10c82 0xe0c00380050006) (w 0x7043f947978ff6 0xbe432b85ad0ee6 0x11ec0a789dd0f1e 0x140018007018a)) (q (w 0x1ebc4de838308fe 0x21ba3f7c6e10c82 0x1afa3f9c28f065e 0x1fcc3fb898d0ac6) (w 0x19043d787110fde 0x1c3fd87ab0dc2 0x12fa35fc0050006 0x2b643f9862b0272))))) (q (q (q (q (w 0xa3c49f805d0006 0x17417c8c4280bb 0x29cc40d8bc50eda 0x2c6427d86bf0f7a) (w 0x1e5c0d6810b01ae 0x290c14780230042 0x26f423d84c70f5a 0x1eac37086410f5e)) (q (w 0x1c0028003014a 0x1d9a02ec7fb0706 0x44406b8b19027e 0x200c24b83b10fd6) (w 0x19043d68a4300ba 0xc3fd80a50f56 0x8c0108007000a 0x1c62010c6e1051e))) (q (q (w 0xa3c030881b17a2 0x95c04740239006 0xcec53982a50d06 0x8a02ec28f00c2) (w 0xa3c49f805d08ae 0x159414240238042 0x26f43708c70811f 0xc00287790e22)) (q (w 0x290c01187af000e 0x1b8432087ad136e 0x1740c782a6814b 0x18402ec33b14e6) (w 0xa8c4f543b1851e 0x125402786d90ee2 0x160c31987730c9a 0x8414780a51026)))) (q (q (q (w 0x206c0028003000e 0x2fcc3b940a58762 0x26dc52180230ef2 0x18f43d787ad0e22) (w 0x1ef40528cad0f56 0x1b8400380050006 0x8c3708c848047 0x200c26c865c814b)) (q (w 0x204c5d3848f05fe 0x8c01086e1014a 0x1364580813e8547 0xec65d3848f1006) (w 0x98c11d82390ced 0x2e1c0f386b50e1a 0x5c0e08a8d0642 0x5e37e896b0fca))) (q (q (w 0x96c07881a506d9 0x70400b81e71006 0x1ebc3d689dd136e 0x72c1d887ab12be) (w 0xcbc4f582a501ae 0xc3bc82a30ee2 0xa3c0308007000a 0x17fc01180210dc2)) (q (w 0x115c401423b8dfa 0x26dc15281cb002e 0x1ebc3d6832f13ba 0x1eac052863d0ee2) (w 0x14001823b004e 0x1b841478061000e 0x5e2ff80230042 0x204c01383b10ef1)))))) (q (q (q (q (q (w 0xc4f5895f01ae 0x841478007000a 0x1f7c3fb40278046 0x5c38a87b5004e) (w 0x77200bc0230dc2 0x5c3b940278702 0x5e00380050006 0x1ebc3c7871118b1)) (q (w 0x168437086411626 0x1dcc00b80150046 0x29600380050006 0x1dc419780bb13d5) (w 0x2944098973106e 0x1dcc00b8015100e 0x17c00380050006 0x84370828f00c2))) (q (q (w 0x17440d40178046 0x5e1478061002e 0x8618380c70511 0x1dca011c4fd0909) (w 0x32c16487ab1912 0xa3c00380050006 0x3c2001c0170dc2 0x17a463a4005830e)) (q (w 0xc16387ea800f 0x2632001c28f002e 0x123c5d34017944a 0x17e06589c280bb) (w 0x1922030c48f17d9 0x3fa052c583091e 0x3fa05dc4871566 0x31e06f848702e2)))) (q (q (q (w 0x3fe244842d090d 0x5c6234857f079d 0x14e211dc3851285 0xc13e42638a0e) (w 0x1724413877684fb 0xa8e2f2857a851f 0x275208cc4230231 0x57c0d74381856a)) (q (w 0xec60ad836a870b 0x2852216c51115d1 0x115e31c87ad136e 0x4e2147c003051d) (w 0x144433a449782ae 0x5940ac82f28d7f 0x1b8650684848db3 0x1c3627d86a514a9))) (q (q (w 0x1c4438acac910bd 0x1a9438cc63f0f5e 0xa6c248885b0196 0x1e5e00189568ecf) (w 0x25523f2c0031275 0xc03447eb8006 0x1fbe001895880d3 0x273a3f9c00314f5)) (q (w 0xc51347f78006 0x200e0018a808ff7 0x1702403c0031719 0xc59a45c18006) (w 0x204e0018ba49017 0x209a40dc0031409 0xc01c48278006 0xde00180368073))))) (q (q (q (q (w 0xd2043c003010d 0xc04140358006 0x21be0018bb88107 0x21249dc0031751) (w 0xc5e640858006 0x250e0018bba927f 0x308a4aac00317c9 0xc53b49578006)) (q (w 0xb4e00182d292b3 0x1bca4afc003187d 0xc19646f38006 0xa4c07088988007) (w 0x114c26b8262865b 0x34004877888a7 0x29623bcc85b0016 0xc7c49c82910b92))) (q (q (w 0x7c00e856892e7 0x2400687c2939f 0x28c24eac8630016 0xcfc3424a058be2) (w 0xca439986ac940f 0xd9a194c2ff060a 0x67c034473384d6 0x1fea0cfc73306d2)) (q (w 0x1cce33586670626 0x202c3fd83110cd1 0x24ca506c73309e6 0x10ac0ba80a7048a) (w 0x1cb425184a50cf2 0x28960a9813a942b 0x289e20c816500d1 0x59a362c6c50fad)))) (q (q (q (w 0x1ab252ac30d0262 0x195432c85a70606 0x1ea611c87a894b3 0x29de13a82770f85) (w 0x163411789530b81 0x254e34c87a0845f 0x5e4242842f1525 0x29ee1228507027e)) (q (w 0xf52540c2070b35 0x3d21d2c3d3074a 0x2ace08a8113015a 0x2c0640f87e31935) (w 0x19ea582c9b713d9 0x30ea58cc3250b9a 0x2dac0ed4b358722 0xdb419a831896a7))) (q (q (w 0x27c04e8aa8971b 0x27c2cf8b169553 0x4dc2614b178142 0x2c0c58e8862974b) (w 0x134432a4ba98ed2 0x147c26889ba9773 0x1f404084d910e6 0x16ac32a407f80fe)) (q (w 0x2f3609b82f49777 0x1aea5e8c5b10ccd 0x29b416d46bb89d2 0x2af442d849110ee) (w 0x26dc3d789bd0c6e 0x1eb452184850722 0x32c38a4bd98c72 0x21ac248885b0582))))))) (q (q (q (q (q (q (w 0x1ebc3888bd90706 0x1aec2ad84fb0c72 0x1c5614d80a1013a 0x26dc38a8a6d0c49) (w 0x13ec04f86390f5a 0x1aec050809d0ab6 0x179416d4bd99116 0x2be43b3870d10ee)) (q (w 0x27435d855b10f6 0x1c365ec86370142 0x1aec3868b4d1105 0x1d9e15e879e8e1b) (w 0x2b641c1885f05f2 0x156c03e80810a66 0x18cc050809d0d76 0x124c42d848f10d6))) (q (q (w 0x2c8c42f479f8536 0x290c5818ab697b3 0x21dc56a8bd90f1a 0x167c42d838310f6) (w 0x123c249879f10d6 0x1aec2ad84fb0536 0x1e7e38680a1013a 0xcec18d829110c5)) (q (w 0x2b542f2857b0396 0x290c242839110f6 0x13ec31f87ad1282 0x1e7c44188770d4a) (w 0x1aec050809d0ab6 0x2c0406d86ce8d77 0x172c0bc89310d1e 0x1f8c33a86790b9a)))) (q (q (q (w 0x121c4db881f0122 0x1c5206dca43090a 0x220c386887b0b62 0x1aee35d888b0f3e) (w 0x181a367c3ed0979 0x11fa211c4230862 0x11d44b7470d958e 0x290c4db87248e2b)) (q (w 0x10c62188a5e8e4b 0x37e06f8519090d 0x146e34c877f0a35 0x1dfe2e683250ced) (w 0xdb23cfc4730c61 0x2741648051160e 0x25a24b7c671013e 0xeac39182f9166e))) (q (q (w 0x38458182b30ede 0x27c04e896f10c6 0x123c2ad886b09f6 0x216c050809d0f9a) (w 0x19d21d5c5ff0536 0x156c49884fb0b9a 0x131c27184e1129e 0x2443f18aa513f6)) (q (w 0x26f440f80a1013a 0x1c944db87af13ba 0x18e43d68a4301be 0x1aec44383ab1106) (w 0x30ec43d40df90b6 0xe4455788770afa 0x1f4c5238a03090a 0x156c27d80df10fe))))) (q (q (q (q (w 0xeae050809d0936 0x21da4b7c57d10ed 0x189c4b7849d0afe 0x13ec1d586750b92) (w 0x37c43f849b0ab6 0xa6c050809f013a 0x221c03f8aa481bf 0x37c445885b0d76)) (q (w 0x131c55243ab937a 0x28404e83ab0ab6 0xeae3d789bd10b6 0x13ec03f89791751) (w 0x1f34247855b10d6 0x1aec44380a1013a 0x37c445829b10b6 0x126c54f88828937))) (q (q (w 0x37c445885b0756 0x131c03f855a81bf 0x1aec44380a1013a 0x1244576886a80ff) (w 0x37c14d84931106 0x167c2ca407f80fe 0x128c32a83ab87ae 0xa9c57382aa8937)) (q (w 0x1fc28c888a92df 0x44c05680d292f3 0x27404d8057022a 0x297e2718658815b) (w 0x2a7e35d85ab110d 0x308443584910535 0x1d7c06f86bb110e 0x138454f86550f8a)))) (q (q (q (w 0x1da254fc6bb110e 0x124457b469b8d36 0x2d9255bc0df0536 0xdb44e982f9055e) (w 0x19e418d887706d6 0x27c04e8ba109f6 0x18e43d689b70142 0x220c248807f1116)) (q (w 0x221c06f829b0926 0x27ec4a840a18d76 0xb1c4318b430efe 0x274e40f80910fc6) (w 0x16a432b821d18cd 0x2d0c3bf8931129e 0x1e3c40f80910fc6 0x1c944db87af13ba))) (q (q (w 0x121a2d4c6390f5a 0x25e4563c67902f2 0x18e43d68a43136e 0x124c441807f1116) (w 0x34a4bcc0df0536 0x35c074810b0146 0x3dc04e809b00ae 0x217c15f81ec8147)) (q (w 0x9040518489075a 0x17343d486770c16 0x27ec35686cb0d72 0x28443f89d30b52) (w 0x1f8c55b84c709c6 0x277454f881f0122 0x1ed437e87a70f5e 0x1eb43928a43136e)))))) (q (q (q (q (q (w 0x221c248886b0c72 0xa6c24988830d76 0x25e403f888b01be 0x220c31c87af137a) (w 0x1fe06f829b0926 0x1ab2050c76b0fa5 0x15f456d40a38b4a 0x6ea06fc5a110fe)) (q (w 0x1a6c24241ed8392 0x19da14dc50709b2 0x250456843ad961e 0x218c42d869d0e1e) (w 0x70415782c9059a 0xc3c02888668b53 0x27c04e85a906de 0x1a6e42f8acd0ce2))) (q (q (w 0x1a6c2be85a90c95 0x21dc3198acd10be 0x91441181468b53 0x11f429d8b950d92) (w 0x1e242838a2315a6 0x1efc3e4875f136e 0x37c26c86550f8a 0x24443b85a9110e)) (q (w 0x2abc03f8873103e 0x19d406d8a7a828f 0x26f440f80911446 0x1eb452189b70f5e) (w 0x1fc4398507028e 0x13ec1c88bc881b7 0x21ec2f286890af6 0x222c32087ad1486)))) (q (q (q (w 0x2c242ba414781b6 0x16a606d888b0b02 0xc6c2d481471105 0x51e15981cb0526) (w 0x220c2c08ac50aed 0x1c8c36087b90c7a 0xacc07081470e42 0x2c7444541478396)) (q (w 0x2c242bd45a981b6 0xab234dc0db1116 0x2b144d780d70676 0x1eb4521869b0732) (w 0x222c2d488830c7a 0x16a44418aa301b6 0x51e0e5814710c6 0x14de03f853710e5))) (q (q (w 0x217c160814710d6 0x16a458e88828b53 0xe7a2d4c0db1116 0x2c24445469b8026) (w 0xf442f46bb81b6 0x15ec1c88747076a 0x21ac22a81cb0d76 0x1b2e03f8873028e)) (q (w 0x115430681df18cd 0x217c03f887310d6 0x37c0dc888683bf 0x77c06d888b0b3e) (w 0xed43a2878f10f6 0x15ec1c8885f007a 0x21ac22a81cb0d76 0x1e9403f8873028e))))) (q (q (q (q (w 0x174206fc87f0d96 0x1d8c29f41b992a6 0x1b2c3c2888b0d76 0x51c435887f08aa) (w 0x77e06d807f10e6 0x141440f80910371 0x1bdc12181df032e 0x220c31e87ad1486)) (q (w 0x16a443182b301be 0x72c35d857b0722 0x1fc439887f08aa 0x37e06d814710d6) (w 0x167c2ca8375073d 0x1aec2bd808101be 0x20643d81470396 0x84405382d90655))) (q (q (w 0x2f1c08082930432 0x1a3c39b81bf01b2 0x664498807b129e 0x207c04887e3032e) (w 0x1ebc394803d01b6 0x1eb44a087b50dfa 0x21cc31f87b70dba 0x3743f3407b80fe)) (q (w 0x36640f80910fc6 0x113c06c807b0205 0x1d2436e83b50896 0xf431f87b50f6e) (w 0x15f442f8883039a 0x15ec2ba83910102 0x51c43581cb0d76 0x218c159807f10e6)))) (q (q (q (w 0xcec56a407b8b52 0xe0c624870c8103 0x1bf43a481eb037e 0x18fc3d787b5137a) (w 0x1ec42f82c3007a 0x14da01ec07f10e6 0x222c58e88630566 0xf4441885f01b6)) (q (w 0x32c1608718807b 0x290c3b1848480f7 0x70406582850e1e 0x16042b98391057a) (w 0xf4435807b1106 0x36c445887b0bca 0x2aa201ec87710be 0x1a0a03dc86705f2))) (q (q (w 0x3762ea80d9866a 0x222c2d08b1710fd 0x2be443d40df81b6 0x51e06d888b0207) (w 0x65e31c8ab1108d 0x1e1a0ccc00f01a5 0x216c06d888b058e 0x2fac43341df807a)) (q (w 0xbe406280cd1552 0x77c4318381050a 0x1ebc3c7871119c6 0x1a9442f81c10c82) (w 0x2443f1814710fe 0x220c06d888b103e 0x1f7c03d86568123 0x277406f80db1116)))))))) (q (q (q (q (q (w 0x2e341b7407b8e22 0x27c04e805900ae 0x217c03d89d080af 0x36c44586a5110e) (w 0x165a03dc8830122 0xb3402b4091840e 0xf442d80db1116 0x704302405780f6)) (q (w 0x21ac1c1885f0562 0xbe416680ad092a 0x15c333866b0b3e 0x1ec3e6803d10b6) (w 0x15e0ef88630c5a 0x2dc2c3808101e9 0x1934325810b092a 0x216c04e809b00fa))) (q (q (w 0x170c02b8631007a 0x1f34319866700b6 0x16406d888b00f6 0x1ec01e885b059a) (w 0x18cc02b86310162 0x36c445810300f6 0x12543ee886a80af 0xf442d807f10e6)) (q (w 0xb34056405980f6 0x1ec02c803d10b6 0xf602b888710fe 0x1ec01e899510ed) (w 0x76a01ec0db1116 0xacc1414057836e 0xbfc41940598196 0x1f1466b87c880b7)))) (q (q (q (w 0x1f6008813880f7 0x1fe28084cd0a71 0x286204dc00b12ad 0x18cc464409d807a) (w 0x2c413409f9196 0x2b601e8009001a 0x15da002c0b30009 0xf42f78459013a)) (q (w 0x2de53780ac8163 0x2c004800d0eed 0x93c13d40db807a 0x40e10a81f481bf) (w 0x2eda08cc0990231 0x20146144147888a 0x7ae04a8b2083bf 0x38a108c2b305bd))) (q (q (w 0x7411d42158ce2 0x13e338804e8477 0x2fea121c3070651 0x2342fa427b87ea) (w 0x19c402842c38be6 0x26e01e809a80a3 0x70452242df84ae 0x3400487bc8653)) (q (w 0x2442195c03d0016 0x1c244b443b58c66 0x11f426380ba8897 0x1c844de86dd0d82) (w 0x32c15989690e3a 0x6b42ae40bb81c2 0x116612c85f6889f 0xda2282c2cd06cd))))) (q (q (q (q (w 0xcfc1954537859a 0x17462f686828b53 0x28c22f9c5eb0d01 0xd2c2e845f58bda) (w 0xbdc0da81dc8ba3 0x18b410285c08d4b 0x105427c46bb807a 0x2a3c26284bd02b2)) (q (w 0x136426888f08d97 0xf400486f28e13 0x1c3605981388de7 0x13e238cc5a111b1) (w 0x1f7c452473780c6 0x1d8e0e088a68e8b 0x15723b5c40b07e1 0xdc453f478786b2))) (q (q (w 0xb3402187c107a6 0x11a42478ba70aaa 0xe7a3dcc03d0b06 0x2a4a3e6c3eb07da) (w 0x19d425182450856 0x1f8e4db86df0cf2 0x15d42b984410139 0x7642ba47e78322)) (q (w 0x6ac4038624903f 0xa9a42dc03d0a9a 0x217e316818f0322 0x190c2aa48638592) (w 0x21ae224860690cf 0x1c6a439c17f0ab5 0x10cc0b5471b863e 0x11242cf8cd482d7)))) (q (q (q (w 0x2f243bc6270c42 0x1fdc336487b831a 0x187c13584671016 0xdba43fc03d0c42) (w 0x5dc54b488384d6 0x1ab20bbc4a70946 0x4c417a47018e02 0x61c38648878c5a)) (q (w 0x222e2f886888e1b 0x254e00983e90415 0x255e21d837507dd 0x2c004800d0ee1) (w 0x3cc0c94979807a 0x16541298208932b 0x95c0ed42098b36 0x274e0c88b8e935f))) (q (q (w 0x286601e800d1905 0x1a43f783e50981 0xf4189831105c2 0xf43f285969463) (w 0xf2c24a804294df 0x29ee01e8581079e 0x19e462f824503d5 0x2e1c29d8afd172a)) (q (w 0x277428384d915a6 0x1e243d689b70f5e 0x11b254bc6390f6e 0x2a7e2ac855d0822) (w 0x2a8e34182df0559 0x276601e800d13b1 0x3400580390af1 0x2aa601e809b0012))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224851335888900),(1,74054897792156997778620560),(2,10403119255),(3,1062978720179380399),(4,927837191354343568),(5,927837191689978000),(6,927848737300267152),(10,1080970574069645424),(11,563000534916071460),(16,11363757330147246841881),(17,188022998655046),(18,1400997),(19,1062978720112107682),(20,106663500726279),(25,106663500726409),(26,106663500767378),(27,106663836401810),(28,109414427410578),(30,145),(31,145138219417609),(32,145140366901257),(33,10201727113),(34,9372062951975256809513),(39,131949918642217),(40,16107167803),(42,15089778950057228369924),(43,100067572039847),(44,169328817659929),(45,563009331009093652),(46,1121528813467541688),(47,40135932846105),(48,1121530463137833161),(52,112161730035856),(60,1139515171880190122),(61,1715924790651093017),(62,878304192523108507),(63,12987079853770187432016),(64,140203505017015),(65,106663500832914),(66,106664373272722),(67,113812473921682),(71,169329421647892),(72,1071986469458370723),(77,113261375971486),(78,113262516822174),(79,1103481972586381366),(80,25703464982),(81,117269973957713831009583108),(82,1121530463808921801),(85,131957435801772),(86,1071983718733037726),(88,9408915965461665407134),(91,8781695141206379839646),(92,16375832723),(93,1013424269528850457),(99,12618833985101403201556),(100,544986136205041689),(104,10201768082),(105,10470203538),(106,10470228117),(108,17114710203),(109,126457663045790),(110,140203907702971),(111,102266125508775),(113,17047486523),(116,10256632915856673923090),(120,86871620378770),(121,100065759912082),(122,100066162565266),(126,153935386189829),(127,22951878678),(129,163834547781675),(130,1396146674501804054),(140,14462675240287337824262),(143,562999985160257561),(146,17114603679),(151,69826572312649),(159,188025011970070),(162,1085496718383702182),(163,1058468521871622306),(164,1891580569482674205),(165,131954080358574),(168,68727597834337),(181,123159329726664),(184,72846304040963891955007624),(185,1270064574820999191),(187,856739739850376759401481732117),(203,66526963785750),(204,10940022933),(205,1297054836638056472),(206,1297089471455674396),(207,72845307759150776915845264),(215,1008894837821505688),(220,38085258846351244239437830),(226,1351842),(227,106663500726277),(228,1409189),(231,218256145448999),(232,1135044011470168188),(237,100067236438178),(238,126455515504802),(239,69516112662215539636289564),(241,1720444883153936415),(245,23575750731575332442406918),(246,801735303081803939),(248,1261038683667218440),(249,1135028614817333420),(252,188026622828641),(260,8707921659766498492578),(264,51681073487897),(265,1711498158918041660),(266,15033425979),(267,1135026961388634207),(273,12396716465226540220488),(279,39383146244045170677085402582375227536),(283,752757008528485587979675664392),(285,2545817330752501710854),(287,1085471976418812064),(289,2535489386385262585722263803396100),(303,1715923141249425482),(305,1585336894333091920),(310,131953275027628),(317,58488323967010291819049217148701564932),(318,1139544861915750544),(319,22817611796),(327,106663500726383),(331,188022797033503),(332,569519823655648741109179891848),(333,572025879401340998),(334,180333329285137),(336,136905574064281),(337,1148547113099509926),(348,100065759666233),(353,1144046262788374758),(354,871613161440246243376700293144),(361,1139544861915701392),(365,9150666055327894012102),(366,309517955853960777259888459780),(367,131405465313438),(374,71335294326897291684176051),(382,8302007711304393064584),(400,25502392365),(401,8302034753247350612153),(404,50581293309977),(405,1135020367473262716),(406,11438017237181262135351),(444,70730351792736862132076698),(448,66524480462884),(450,1008927823371681944),(452,112163609419970),(453,13423386818),(454,13691822274),(455,13691846853),(458,179225630408775),(463,113263121064130),(464,126457260597442),(465,126457663258823),(466,70126184012814281074090120),(469,130857655181387),(470,4686036005154961473596),(472,855787295105851541),(474,136905641214076),(493,12684566569),(506,193520556818449),(507,181424653688901),(514,136904902647862),(527,8265069193209423577184),(529,1657386792527847503),(530,945885326617211867331729629209),(534,207266465562715),(536,22952140879),(549,2287666511907643400212),(551,1013431976446263449),(552,16645005437),(553,1585336895406874701),(555,572023679639576631),(556,8855513644349823500479),(565,1008921229322191048),(566,1080978823360118984),(567,9187491959788853690504),(568,1080987069898670280),(571,14631461027),(577,1531283802864001044),(587,851282594758877330),(589,940939010721994268070910853211),(592,4899282969),(597,25233924151),(613,12986944728738533318729),(642,1121500773437800601),(653,2555821323262962247516906628186118),(661,139653010940122),(663,1144037465621381295),(667,1121500773437669529),(670,139104060137651),(691,27985289308),(724,9408974497960485568636),(727,307042983687456023623371980804),(735,138554573168874),(736,71939757092571824868638864),(744,140203504623791),(761,140203504943311),(762,17114685615),(770,3984802997685031608356),(814,50581561868313),(817,25703448644),(837,3449143),(838,12987016787982040137801),(839,216055242866692),(840,139104597156043),(841,218254266122244),(842,220453289377796),(843,14794631044877875544068),(844,15089787958356128956422),(845,113263121064099),(846,169328549068825),(847,1661881595122647120),(848,2891897),(849,3547445),(850,69520245232860185706684570),(853,3252489),(854,14315015698961427202052),(855,9298280541962477437052),(856,14610163604140780027908),(857,22818824212),(858,14942204997467551956996),(859,208915598770235),(860,14351918195407746891782),(861,9039976582034362949807),(862,14610172612439680614406),(863,210015244632155),(864,3514711),(865,186925366124549),(866,3137883),(867,3547417),(868,1585320401322893343),(869,9298167941526634250437),(870,22817767443),(871,8670969634721743126723),(872,2810137),(873,3350807),(875,68010268698602297355395227),(876,995399983804268701),(877,40136201281561),(878,3514649),(879,3383643),(880,66526762287160),(881,3219739),(886,3187055),(888,188022796804115),(889,113261375897751),(890,3252519),(891,4464621033075992297528),(893,3449129),(894,3481897),(896,11031495253841127014404),(897,855786745484386458),(900,123159933067357),(902,102265051635863),(904,3416373),(905,3449141),(906,999920078253678739),(908,1080966173539803194),(909,12655038424156780027926),(911,139104932864201),(913,3547447),(914,27717001295),(915,3383611),(916,3416379),(917,51176819446942989743657393788861595652),(918,3416411),(920,307032101584110996091390001156),(921,9335151512112028147856),(922,193137688850243785514731831302),(923,1135030266232406189),(924,106663500726289),(925,3219787),(926,1135044010933035132),(927,9335137999112042094736),(930,11364014073260701843510),(931,3449161),(932,3481929),(933,3514697),(934,1540284404982013977),(936,8892344074404938457248),(938,139100771770522),(939,72846340934460285912662152),(942,128656686538949),(943,3449173),(945,12482723877),(947,37387422212121),(949,1053963822665654466),(950,981891382267494490),(952,873800593164091450),(953,106663500726312),(955,126456857641106),(956,927837191354384408),(958,900826588974825544),(959,1720444884227645487),(963,8302034751047790485689),(964,3514721),(965,128655880896658),(967,3416421),(968,3449189),(969,66526628053048),(971,9335119983614021296272),(972,1121530463808970935),(973,50581561868308),(974,1144020968852832382),(975,134155117027506),(979,3481969),(980,1720444884227596335),(981,1116999371088609400),(984,572023679236948024),(985,1139544861244612795),(988,1121528813467713737),(989,1008912980031717472),(990,1135013769598091388),(992,75264524574546076341141640),(993,873798394140835894),(997,138554371817629),(998,1058466322580046023),(999,130857655943341),(1005,8670956118423893475523),(1006,68727060832329),(1007,1387177408666730537),(1009,8376949636931509723156708956700678),(1010,1139541013624488080),(1011,1071984270166974655),(1013,8781708628913437245584),(1015,1139532216457855120),(1017,1139544862318354576),(1019,139101912670352),(1021,1139543212781961360),(1023,7748737179928536990979777939341403),(1025,8744810656961022754960),(1027,1085497818096042128),(1029,1139534415615328400),(1031,186925366124612),(1033,76473561187203592444313744),(1035,188025011822665),(1037,1139544862318100641),(1039,1071984270166646959),(1040,9298240007917838893258),(1041,1896067126343770137),(1043,1071983717927633042),(1045,923340188796805266),(1047,140203773083706),(1049,563009331076202516),(1051,563012079788163113),(1053,1071986469458288813),(1055,1080994768224657582),(1057,981884784526180375),(1059,188022998654998),(1061,208915598770253),(1063,37783101313559912447180873),(1065,1638537),(1067,9187527997934473068690),(1069,72846562340430115979526305),(1071,1103504516601798815),(1073,1121531012356432031),(1075,75264672225069206941171920),(1077,1657439569421647980),(1079,8892402629445491589264),(1081,8302034753246813479067),(1083,596759038581902315398909116508),(1085,63475652987732343903125651),(1087,9335137999664952705249),(1089,1085470876638748832),(1091,9039890987802718191773),(1093,1148544913472209071),(1172,1720444884227989583),(1173,1071986469458452675),(1174,3121509),(1175,187475122028636),(1176,14462598659850004201478),(1177,23575750718057935685074948),(1178,8080619774019274047683),(1179,123158724870213),(1180,1720444884026351671),(1181,9371954918369550155922),(1182,3137657),(1183,71939757092571824868581520),(1184,3383607),(1185,72846562340409221231902864),(1186,22971214012267127004774404),(1187,2804103269133402030084),(1188,1062978719374139562),(1189,213856219611140),(1190,9408897926320587399322),(1191,14499483139698522718212),(1192,1582216129875072045039775274549252),(1193,7637866384454172639403),(1194,1139544861915709584),(1195,119860459299015),(1196,1139544861982810256),(1197,1582161660512826952449269436645382),(1198,3137877),(1199,9335151508811345526928),(1200,5172640918833043056620468260135066),(1201,51683221094468),(1202,139104597278907),(1203,51683221094420),(1204,1396149973103861785),(1205,3481957),(1206,846779546229530778),(1207,8486358059002946240662),(1208,123155503644693),(1209,945879890288338208386951086135),(1210,23958855736),(1211,140203907596495),(1212,927843789497942074),(1213,8191345281054270775475),(1214,8892402629997261234383),(1215,8892402629996522873008),(1216,8744747603266966757530),(1217,7010605019008228155546),(1218,1076469725167599760),(1219,1085496718316355754),(1220,1071985917487964323),(1221,100617260621977),(1222,1387177408666730532),(1223,180325209153541),(1224,1121530463808970968),(1225,20737630264),(1226,549702808134476043133176184978),(1227,3252551),(1228,14094375451032330166366),(1229,3137879),(1230,572017632124387390),(1231,4464364289959383040008),(1232,136905573990583),(1233,20669988869),(1234,27649843256),(1235,51683220971545),(1236,3121493),(1237,136905574121655),(1238,139104932921527),(1239,131403854700706),(1240,3088681),(1241,8855310942778535420013),(1242,22817611801),(1243,3383679),(1244,4686017981958144327735),(1245,981897980142665818),(1246,3416405),(1247,8120926276),(1248,66526627954708),(1249,40135932846100),(1250,2924885),(1251,23958421524),(1252,3514709),(1253,8670969634171383210138),(1254,25703686200),(1255,23891640325),(1256,27918278712),(1257,1004406083547447455),(1258,927841590474686518),(1259,1720444883154198590),(1260,9150512897751291936888),(1261,2785285),(1262,3416445),(1263,3121529),(1264,563016480049299512),(1265,140203907670206),(1266,20855593827941525949038596),(1267,210015244394575),(1268,458757),(1269,102816686727318),(1270,1720444884227965007),(1271,230905831325756),(1272,207266465431614),(1273,2801671),(1274,20855593796416328557445124),(1275,25300615190),(1276,572007736318287897),(1277,208915598811181),(1278,139104596238397),(1279,210015244378174),(1280,1004372544012664888),(1281,3449209),(1282,17114652847),(1283,17114579103),(1284,572023680512278584),(1285,1004372544013058104),(1286,9335151512112363692176),(1287,25233924137),(1288,106398090135934631783112725),(1289,14094897809208430420000),(1290,567654461237064957555474871938106481754116),(1291,3088737),(1292,927837191354335272),(1293,208922041884797),(1294,69827109437502),(1295,140203236507855),(1296,8892375593004656287920),(1297,210015244525630),(1298,981873240057274514),(1299,1067474620406661264),(1300,563000534983180324),(1301,8080529691030267969683),(1302,208915598811228),(1303,230905831366748),(1304,76473229060259465408258235),(1305,2892117),(1306,1558298803558899738),(1307,12987016787982039982112),(1308,1414199006632304666),(1309,208915598811196),(1310,71334925383002021839847620),(1311,136905372803077),(1312,12581188418360430002249),(1313,3383639),(1314,50581293269017),(1315,3449175),(1316,69826371108934),(1317,25301065820),(1318,230905831325788),(1319,140203907703006),(1320,3137917),(1321,210564866211932),(1322,8117553783565672751252),(1323,1585320401323122720),(1324,7870515798429806254981881165643780),(1325,3448953),(1326,69827109306430),(1327,208915598376989),(1328,3407993),(1329,17114579131),(1330,991237),(1331,8120729620),(1332,1085497268139327663),(1333,8120623109),(1334,210022760964190),(1335,1139541563380416668),(1336,8302034746649273958553),(1337,17114579127),(1338,103365905473687),(1339,873801144262352950),(1340,139104597278877),(1341,9187518994583979081924),(1342,8892375605649106927791),(1343,14832672962),(1344,1062978718233223331),(1345,140202632339600),(1346,66526762172438),(1347,162731479343121),(1348,1085495069048692899),(1349,1387205452991070228),(1350,1711563579859771433),(1351,1663173),(1352,136903694680243),(1353,33854018477700042127966214),(1354,140203907309743),(1355,572025880273756166),(1356,169328817545241),(1357,14094708658021329199135),(1358,572023680512303195),(1359,72543851211628798138712224),(1360,96767761178685),(1361,77076621914775524683792534),(1362,22817767449),(1363,119860189937733),(1364,8781695141206715383966),(1365,68727597834332),(1366,25233924121),(1369,65288783480752204265234568),(1370,8781690619463535542434),(1372,17114710199),(1373,25300795465),(1374,22817570841),(1375,9187528014427953094850),(1376,1067476271016558792),(1377,8781695141205104771234),(1379,1720563082667474975),(1380,169328549109780),(1381,208915598770273),(1383,13577312605488510935113),(1385,210015244632161),(1386,140203505017022),(1387,70730351788226115544768659),(1388,1139544861244612796),(1390,1044962120432017571),(1391,1071983718196240547),(1392,230905831325793),(1393,1040435979809480854),(1394,28253585428),(1396,207266465562718),(1397,17114579055),(1399,8080624266071344644251),(1400,187473041219609),(1401,1585320401323122768),(1402,22817767497),(1405,17114316911),(1406,8120926233),(1407,4685909882372679319577),(1409,188022797033497),(1410,1860056472676450383),(1413,563016481123303480),(1414,4686036005156035477596),(1415,210564866080828),(1416,563000534983180329),(1417,563016481458847800),(1418,1053937981860438183),(1420,14093884491595489140783),(1421,208915598639163),(1423,140203907670238),(1425,195720318058537),(1426,195728975101993),(1427,860257355937202232),(1428,180325276262470),(1429,1477242806694649926),(1430,140203505017054),(1431,188022797246543),(1432,837767947586076827),(1433,188022796754963),(1434,1085496718383702087),(1436,1657393389933281360),(1437,188574767890526),(1438,139104932921560),(1439,134154512982199),(1440,1693489813963620393),(1441,210015244181535),(1442,4612194985665668808784),(1443,68727060791369),(1444,544987236656414742),(1445,131957302050973),(1446,139104932954332),(1447,11585127268431583174682),(1448,1769928398861287428),(1449,7010609527556127703207),(1450,28790456345),(1451,8892402627797768020144),(1452,1117027413937463531),(1453,68010268694084402667577494),(1454,123156108107928),(1455,8670825501939333480611),(1456,70729171056983362311127194),(1457,1148547113099706558),(1458,563016481123041336),(1459,8670825501388973662362),(1460,1711436585126076507),(1461,855787295844130979),(1462,1269909),(1463,1121523864054464665),(1464,186925366075412),(1465,8670825501939333480623),(1466,1013414382380908701),(1467,208915598630972),(1468,1085498367650930864),(1469,188025011920966),(1470,1387159816547794973),(1471,1139543212849717450),(1472,8301890620464873996441),(1473,1720444883153903647),(1474,1396176911138742319),(1475,208915598680093),(1476,140202833830078),(1477,8670825501939333480621),(1480,8154316667875466035357),(1481,855787295642722459),(1482,14094897809208430526543),(1483,170428463505433),(1484,1062978720179642575),(1485,13577312605488510902349),(1486,139104932954299),(1487,1139544862318485692),(1489,210015244476478),(1490,8117553796212875288723),(1491,1121528812863561912),(1493,1720444882952609847),(1494,131957099831405),(1495,1004404981955256466),(1496,13624737991),(1497,126458804101314),(1498,1085498367583789254),(1500,208915598770267),(1501,208915598639181),(1502,1720444884227678255),(1503,1071983718196175011),(1504,1076458179221815459),(1505,1121530463137636536),(1506,188025011920918),(1508,1540282754305286169),(1509,2292152470062705267505270049783812),(1510,8080520683831013228691),(1511,139653010899039),(1512,1139544862318485724),(1513,12214804537),(1514,25234423929),(1515,169328750395421),(1517,107597165277088418942205956),(1518,216059269972043),(1519,22817767501),(1520,140203773345882),(1521,22817808461),(1524,22971214012268776272216068),(1526,1121530463137759433),(1527,1845887458651552665290885348507652),(1528,186923487027225),(1529,169328549109785),(1530,1531274456075919364),(1531,337809559236263940),(1532,1121530463204597913),(1534,188180185373013794954013704196),(1535,856757873811462468080356179972),(1536,1032545359389986467116031819780),(1537,27985420380),(1538,285878490688016073626736040033316445072090396727754756),(1539,1121500773102272662),(1540,1121530462130856089),(1541,1121530463808970936),(1542,21103076649220553042591711637287256068),(1543,12618653910390977314841),(1544,131405062922434),(1545,11437553315291949621270),(1546,1008927827197264061),(1547,1697910392141611088),(1548,23690182724),(1549,1080992566851936337),(1550,1121506270793760822),(1551,732949361370965355011336642568),(1552,186925365960777),(1554,12987070831177568460873),(1555,1085498367919390893),(1557,10200875029),(1558,186923487027273),(1559,871582328814331690534245572632),(1560,50580286636057),(1561,1004406083547381919),(1562,1387175209643384873),(1564,229251932823572),(1565,1085496718383702214),(1566,22817759309),(1568,207265190150185),(1570,140203907670199),(1571,12101424440460393652249),(1573,8120664105),(1574,1387159817151774756),(1575,732932442866499698745286098952),(1576,1004407183126167711),(1577,1148548761762881719),(1578,169328750559261),(1579,1121523315305423032),(1581,22817767453),(1582,22817808413),(1583,210015244001311),(1584,1121530463137636505),(1585,139104597270685),(1586,231451224637476),(1587,195720318099492),(1588,1121530463137636535),(1589,186937646710804),(1590,1121523314298650777),(1591,66526627954707),(1593,169332106035256),(1595,20106541023113979576993762021455478788),(1596,14094708658021329199151),(1597,10920972421984172711972),(1598,196271215050812),(1599,4612122919274463846432),(1600,12214804485),(1603,1477234009393668104),(1604,66524211912724),(1605,23576857725378635946409988),(1606,8120508441),(1607,22817677389),(1608,1148547112294277310),(1609,1062978719642673354),(1610,71335294317890093436231882),(1612,66524211912729),(1613,1769944891669921796),(1614,10330428913095199105044),(1616,1585320401457225760),(1617,990912328639266975),(1618,11437553315291949621273),(1619,12987016787982039982109),(1620,1085497268340744399),(1621,128106796474565),(1622,139104932921528),(1623,12618428731513885835358),(1624,208915598811195),(1630,209460992081940),(1637,68727597391913),(1638,13624737989),(1645,1711436585461309485),(1646,8519572712786697987837128723267588),(1647,169337474711588),(1649,195720653676585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2195386 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc40ff813100d1 0x2abe01e862d05de 0x1f923cbc03d0f2d 0xf43f547e5807a) (w 0x1a601e80688fd7 0x10a4c2c03d1309 0xf43f74043807a 0x1fce01e87f28fdf)) (q (w 0x2a0a3fbc03d0fed 0xf43fd4a83807a 0x200e01e88028ff7 0x201a39fc03d0e7d) (w 0xf42e04807807a 0x202e01e880a8b83 0x32409c03d1025 0xf4004400d807a))) (q (q (w 0x2e01e800a8013 0x24fa437c03d10dd 0xf44a1493f807a 0x255601e89549287) (w 0xb4a4acc03d12b1 0xf44af42d3807a 0xe01e800292bf 0x1cca13ec03d04f9)) (q (w 0xf45064733807a 0x289e01e8a26941b 0x8ba0cfc03d033d 0x27fc549403d807a) (w 0x11042bd422f8cee 0x1a2558c5ef0d12 0x1a255bc3130622 0x1a0a562c30d0616)))) (q (q (q (w 0x80c0054acd8be2 0x2b4602183cc8407 0x2b6e2ba8c110aed 0x18c2573c5811959) (w 0x30645794aed8c66 0x2e2a57bc4c90706 0x11d43bb4af98622 0x1f3c06f4b0188e6)) (q (w 0x1a2584c59d160f 0x12fc25e813107ca 0x2c7626489c0962f 0x1bca253c4d1094d) (w 0x2c8654a86830bc2 0x1a0a4fbc9f70c71 0xb1c4f54b37867e 0x9b42d8820a9717))) (q (q (w 0x1b64178824704ea 0x1064115806902b2 0x9dc274813a971b 0xbcc1778b5d02fe) (w 0x57c1668069044e 0x10645c6836b06ce 0x2e36124826c844f 0x136c26b81c30e61)) (q (w 0x269c34e821109b2 0x136e429811289af 0x79a5c7c435073d 0x176c34349b19362) (w 0x17a42f386f29743 0x24006879c9753 0x2f1e3fb866c976f 0x15da5ecc32f05e1))))) (q (q (q (q (w 0x3b41554be585be 0x178c341434d869a 0x2fae16382aa97cf 0x2fba5fdc25503b5) (w 0x11a45384bef8236 0x264e4c9828294e3 0xd9c1b582c7035d 0x13a43aa832f026a)) (q (w 0x30463f7831509de 0x157a60cc33706d9 0x2eda611c40f082a 0x11cc3674bb78016) (w 0x30a613b82f68d9f 0x30de03280670631 0x30fe48884d111e5 0x310e03483e510dd))) (q (q (w 0xabc15a82a913a9 0x3126189806893ab 0xe2c20783b9088d 0x26fc48b4c59871a) (w 0x246a63ac4d918e3 0x320e3ad89b70cf2 0x9d4318866d0c69 0x325e31a8630990b)) (q (w 0xb8626182e11909 0xbac161856d03d9 0x2a0413a84c118b2 0x2a3c009838d00ce) (w 0x136448041ed866a 0xc6c641847b18b3 0x321626c88fe9907 0x19ba641cc831231)))) (q (q (q (w 0x14746418c9f861e 0xb8431581ed09f6 0xcd41be8a8f1502 0xb86283890483db) (w 0x2422641c4d9137d 0x288c4804cb3901e 0x26f44db8cb3196b 0x245c31c87af0f5a)) (q (w 0x16044854cb39232 0x2a3c1c58a81196f 0x240a0f6c1ed0026 0x23fa65cc9210a0e) (w 0x141c4834cbb8a0e 0x2a044854cbf924e 0x7b4547838b0afe 0x320c48441ed8026))) (q (q (w 0x245a660c925124e 0x1f4c33c4cc394ba 0x331e29384c0998b 0x18ac2ca86671965) (w 0x1304261851d088a 0x4e4663831b06fa 0x3c009838d00ca 0x32ce0f6808b151e)) (q (w 0x32cc261862b1341 0xf0c09c8cc7069e 0xe34547838b00ca 0x2340458013001e) (w 0x56c06941ed83da 0x18c20adc1110226 0x229a659c57b036e 0x33265d686b71646)))))) (q (q (q (q (q (w 0x23520aac1550271 0x6242604ccf81c6 0x4c1c54cd18322 0x16545df890a99a7) (w 0x2a3c668800b04b2 0x7b60f68cd30772 0x334e12c82510b2d 0x246266ac3310015)) (q (w 0x8040dd4cd7975a 0xee41b8838a99b3 0x338620786248773 0x33961e0840f071d) (w 0xe2c1c780111055 0x33a65d6865699cf 0x212675c3590abd 0x552676c47308ea))) (q (q (w 0xee42bd40af815e 0x556485825504b2 0x330e27d8cc31235 0x34004882b0719) (w 0x33be004878a9057 0x33ce6638cf1801a 0x33d62398475010d 0x33ca67bc527097a)) (q (w 0x33ce5478cf71056 0xdc1e18ceb0551 0x11d41c580351276 0x130c260862f08e6) (w 0x333a154cce5151e 0x12f428e8cc30b02 0xaa4673882b19ea 0x334418d8cf3069e)))) (q (q (q (w 0x18ac33342a9951e 0x33ae07188d699cf 0x5560f681550551 0x33dc67842a98662) (w 0x1e2a678ca8f19a2 0x330c38a84bd08e6 0x33c66788a8f0636 0x11cc42bc8570715)) (q (w 0x33ce5478715097a 0x242a67bccb70715 0x342228cf9956a 0x33c4679832f19ee) (w 0x2a3c66883b903da 0x23320aac2a902aa 0x23429842a9856a 0x3f607e87e899e3))) (q (q (w 0x249c679c04f116d 0x33cc46e4cfb91ba 0x249402788b499e7 0x17e40564cfd91b6) (w 0x2f565ea8cfc99ff 0x18ea680c05111ad 0x2e92154c9250552 0x29743ce4ba588ea)) (q (w 0x9642ca4d038f56 0xe3403382089a0b 0x12f2683ca8f001a 0x34146838cf5028e) (w 0x5540f68a8f19a2 0x1304175859a9a0f 0x96449580849a13 0x160c2c085fa9a17))))) (q (q (q (q (w 0xe2c0438d031a1b 0x19fc222800d09f6 0x2e946848d0b0b2a 0x7b418d8a8f19a2) (w 0x4e20aacd0702aa 0x320c4c1590312 0x13140c88527067a 0x7b6008818908e6)) (q (w 0xd662ae83590c99 0x624668c4730989 0x5545478a7f0022 0x340c65b8cc29a07) (w 0x29fc547831b03da 0x7b60aa8415071e 0x33ba661c57b1215 0x341e0068cef8016))) (q (q (w 0x2c32684c415071d 0x51c0064d0b8a0e 0x34140c88a7f0026 0x7b40aa8d03095a) (w 0x7b6222800c828f 0x2242681c9bf19f9 0x13ac0344d0581c2 0x344607188de9a1f)) (q (w 0x12b42ca84450bf5 0x166c1f585fa9a27 0x345666981ff0b2e 0x71268bca7f02a9) (w 0x7fc2cd4d1984ea 0x131c1be8c709a37 0x7b268fc1551a3b 0x24ac17584c50322)))) (q (q (q (w 0xdcc239859b19a6 0x51c68b8d1f03db 0x94412582329a3f 0x348e28e84469a43) (w 0x55420a8cb7071d 0x51c68b81ed1a3e 0x55631c88da828f 0x147c0f6ca7f0aa9)) (q (w 0x149c2948d069a2f 0x349613486249a3f 0x105425e4d278bc6 0x15521c4cccd0712) (w 0x235a694c3c30782 0x26dc33c88c5063e 0x7641564d2b8f5a 0x34be2ef8d249a5b))) (q (q (w 0x34c61c5857f1215 0x2ba699ca8f0979 0x174c2ca40af8316 0x130a69acccd0b12) (w 0x2822057c4bd015e 0x7f42cd4d378a0e 0x34e617f82d883fb 0x34a269dc1a50ea1)) (q (w 0x175c1018ccf0a42 0x16542cd82090baa 0xe2c54780670afe 0x34a66988a7f071a) (w 0x130c6518b310c61 0x34f621f875c9a63 0x34fe48c8c751201 0xdf454784bd0a3e))))))) (q (q (q (q (q (q (w 0x34b63168d2c9a83 0x24626a1ca7f1a65 0x1ebc3c789dd1992 0x4e2664c9170c72) (w 0x3516260855702fe 0x3326694837d1991 0x166c65182030411 0x29fc1c68a8f00ce)) (q (w 0xafc4ba4d479732 0x229c3b187190ad2 0x25d667d80e319fa 0x2aac6a4cb1b11b1) (w 0x352e55e88a09557 0x2ebc6a6c00f0411 0x2a3c03280670986 0x33243658a7f071a))) (q (q (w 0x351e6a38cc89a9f 0x35462ca82530b35 0x14746a380db151e 0x350e6648d4f1a86) (w 0x12fc1e183c10dad 0x29fc6a185210712 0x111426043899a9e 0x25d2101c1390406)) (q (w 0x321455546d78bca 0x352c31c87af13ba 0x18e43d789bd021a 0x13040bf818701a6) (w 0x1b5c2fd890f0a52 0x3512086c08b08ea 0x824101810d0a42 0xf142ca859b1aa2)))) (q (q (q (w 0x2a3c03280670786 0x29fc1c6838b19ca 0xdf4664838908ea 0x2814415410d9a52) (w 0x34cc293875d0986 0x80e4858ceb14fe 0x34b448d8d2b17a9 0x20ac032870d0cce)) (q (w 0x130c48584fb071a 0x80c28f851d0eba 0x29fc69481471a66 0x353409c4203821a) (w 0x2a3c03280670986 0x80e1018a7f071a 0x328c3ae83e50719 0x80e53f82030116))) (q (q (w 0xe260568bbf104d 0x43453f8ce70405 0x80e1fa8870821b 0xec21e2c0cb14cd) (w 0x2f0467643b182c2 0x74c15646d78c5e 0x320c19541d38c5e 0x2e4a386c9d9083e)) (q (w 0x8f40fa415782ae 0x181a0fac2d905ae 0x130210dc60b0436 0xda11ec6891a7a) (w 0x18bc156809b03a6 0xb66581889883a7 0x12fc26185270eb9 0xfac28e84bc8c0f))))) (q (q (q (q (w 0x1d7628388d28c17 0x8ca415c3eb1925 0xfac64a497584ca 0x148443984c09557) (w 0x2e4e0c384c090e7 0x2e4a170c2e11249 0x13644694b93831e 0x2cc01a4bd591ba)) (q (w 0x320e02888d88167 0x324e04d86f30555 0xdb264ac51d0aa9 0x5e44984cc98c3a) (w 0x34a607686f299cf 0x18bc2618ca31661 0x321664289109663 0x34ae48f84d91205))) (q (q (w 0xd9c1b582cd035d 0x1a0c61b85290156 0x19403385830d0a 0x4345c4838d0716) (w 0x29fc33341af828e 0xe2a699c10d0c66 0x34cc0d74d3d8b02 0x244c02888d4835f)) (q (w 0x16042c181af1a67 0xa92086c10d0716 0x23429741af83b2 0x3c65c980f08a5f) (w 0x2a5c9c5d51885 0x1b5c67f4c438a52 0x33640054d438712 0x8f46638c4299b3)))) (q (q (q (w 0x1302621c2e50402 0x1c32663c1350a42 0x1c3604280870106 0x17e417b81b50af5) (w 0x35160458089026a 0x8f609a85290479 0x1a226a3c20705ed 0xbdc0dd84b70ada)) (q (w 0x3362344c62f1886 0x8f43448b6b1562 0x31d43de423d8c5e 0x2b545c4823d0f76) (w 0x11d4086814706fa 0xe3403381c9151e 0x21c0418cfe847b 0x325469f4689810a))) (q (q (w 0x18bc3448d451a86 0x168462047bb88ea 0x1ef400a87730c72 0x8f43dd8a810f56) (w 0x11d4086814706fa 0xf0c1dc8a8f19ca 0x19c1c581c90afe 0x18ac0868c9f071a)) (q (w 0x347a3ddc585047b 0x2e4c38684b71306 0x18bc1be8d170d0a 0x19c0328ce508ea) (w 0x260e1c583c3071a 0x242a558c1c1116d 0x2754505423d847a 0x1c343ce85c90aaa)))))) (q (q (q (q (q (w 0xdc01a80870106 0x2a046a885950f56 0xdf43dd8983047a 0x11d4317810d028e) (w 0xe2c1e18a8f19ca 0x8f6315810d193e 0x2a04580470d99ee 0x8f469e8a8f0e1a)) (q (w 0x9d4344423d821a 0x1eee0fd81ba8e1b 0x260e66c81d50015 0x34fc2bd830f16d5) (w 0x260a4eac51d088a 0x1e2c4ea898384ea 0x2e9465184bd0392 0xe3454783b900ce))) (q (q (w 0x8f4086814706fa 0x1104222857a8773 0x23140e0838093ab 0x2b52505c9171162) (w 0xafc5044b01828e 0x1eac3ce8773051e 0x1eac5478ba48f57 0x1026204838c8f57)) (q (w 0x1eaa5c9c23d097a 0x2c040868b9309f6 0x15fc69a47ab8772 0x310609a82f69603) (w 0x1eac13a82070016 0x51c1dc8b99000e 0xaac3e143b9821a 0xd401b82af056a)))) (q (q (q (w 0x310e187866c8f57 0x34fa63acba50eed 0xee44854c958a3a 0x345e13a8d4699b3) (w 0x130c68fc2e50b35 0x2d7e13a8b5e9a6b 0x34fe54084b91a2d 0x2e4c69f840918e9)) (q (w 0xee40a3810d19b2 0x160413b87768773 0x102625c8ccd05e2 0xee42048ba510ad) (w 0x10260a3810d16be 0x165c5318d0d1999 0x2c5c042808703fe 0x2d7c2048715097a))) (q (q (w 0xee411e810d028e 0x8f45478d348813 0x226a086c409021a 0x1026462823d8422) (w 0x4361dc810d19ed 0x34ac46389a71139 0x2aac6a8800c8773 0x1a242bc4731946)) (q (w 0x2aae0fb825319c2 0x2e4e21b84450c49 0x8ca5d2c445184d 0x2e9400681f704ce) (w 0x1a45628013038a 0x4c42c483c1070e 0xdcc23984c31946 0x15c4ea43c1821a))))) (q (q (q (q (w 0x2e4c11082ef04de 0x2aac1194ba5801a 0x2752555cba504ce 0x2e96009800d03b6) (w 0x177c31282490af5 0x103c31a8b3f174a 0x7141b88aab00d2 0x2cfc505440f8026)) (q (w 0x103c17c84730c6a 0x328c42b8131028e 0x4341b984730986 0x1bb466e43c18782) (w 0x215c485440f8b9e 0x25d2376c10d06e6 0x2aae185897583ee 0x2e964ba8d1905dd))) (q (q (w 0xe1c2c54c7583ee 0x340a38c7500d2 0x31d61be8131192a 0x11cc63a82e3192d) (w 0x11cc2618ca30782 0xf06086837310ae 0xf061e0830f0cda 0x31d612782530af5)) (q (w 0x14741b582690019 0x54c651849719d6 0x11cc2618011175e 0x4341e0837310ae) (w 0x340448d4c95828e 0xf0442b8c95192f 0x350264ac10d06e6 0xdcc42b8c9508e6)))) (q (q (q (w 0x125c3364c95821a 0xf0464a84c31946 0x4341b984730022 0x4341b98473097a) (w 0xf042be86ec8783 0x32560ab8bae8ddb 0x1a2666c26906d5 0x226a4bacac512ea)) (q (w 0x17e47388b100be 0x19340d68cd9855e 0xda2670c38f1846 0xb8c67086470a96) (w 0x338648585810c62 0x33de177824706cd 0x246269acb231161 0x34d44b587c719d2))) (q (q (w 0x18b43228cf705f2 0x1f1e66b837d19c2 0x1f1a670c7911a69 0x51c1e084c30dda) (w 0x328c28e800d10ae 0x1f1e086847306e6 0x33e61b8801319f1 0x33a4670cce10f89)) (q (w 0x19c10582ef05f2 0x335c48c8581071e 0x9bc16482a503ba 0x1114009837d19f2) (w 0xf040a38cf1001a 0x11cc65186ed10ae 0x1f1e3e3810d06e6 0x7142c3838712e9)))))))) (q (q (q (q (q (q (q (w 0x2b344854ce98026 0x51c3e38527001a 0xdcc2398ca310ae 0x148400647c7821a) (w 0x11142fc4cf18a3a 0x34fe6808d1099f3 0x191c2af4d4199e2 0x130c5d78c9502a6)) (q (w 0xdcc239801119ca 0x350404680890a62 0xdcc42b83c1028e 0x191e3e386ed021a) (w 0x32561b580ab0d05 0x2ebc24b806302a6 0x1f1c32386070a52 0x215c2398011028e))) (q (q (w 0x12f4376810d06e6 0x11cc1b983c1169a 0x54e53f810d821a 0x1fbc66086630ce9) (w 0x14a427d84c703fe 0x894110836a86e7 0x340c283730412 0x20ac6a885c919e2)) (q (w 0x51c1be892b1292 0x54c009810d095a 0x82656282f282a7 0x54e0a98d1d0219) (w 0x321b9c62d0fe5 0xf062938529159a 0x1054303c583071d 0x32da323c10d02a6)))) (q (q (q (w 0x29fc678838f1aa2 0x54c08684ad082a 0x82c36c8d3e895b 0x4c2c080631a26) (w 0x14bc1c6838f09f2 0x43420a8147095a 0x2562256c64702a6 0x54c25686638c66)) (q (w 0x57c0b28c94895b 0x43420a84f900c6 0x12b40a38b890c8e 0xe3a0a9c1530cc6) (w 0x118469144ad8b02 0x1b662a9836a8c8f 0x1bb631784b30e05 0x13ac2a8823f00d1))) (q (q (w 0x1a468d8d1c847f 0x11cc0a986cb09d6 0x43420a8a8f071a 0x4e40bf855c8f8f) (w 0xf0c67287c70273 0x2a3c2628011071e 0x11cc0a986cb09d6 0x20ae0868415071a)) (q (w 0xb0c2238ce90019 0x13ac09a80691a36 0x32ac0a986cb098a 0xe342398ce5151e) (w 0x43420a882b0c0e 0x131427581388c0f 0x339454781530d96 0xe3423980110786))))) (q (q (q (q (w 0x181c0868415071e 0x4e45c486ca8273 0xe342398153028e 0x243a09cc10d082a) (w 0x434263837d137e 0x31c209cc1390cc6 0xdf468143c39a36 0x1f1c68e8b010c0f)) (q (w 0x1f1e09c810d098e 0x131c1be8a8f0785 0xf0e08687c70fde 0x15fc1e184c70c0d) (w 0x4e40868415071e 0x3409a84c48787 0x1a141e1460788e6 0x12b20a3c153028e))) (q (q (w 0x4e40a3810d082a 0x4e60338736821b 0x33320a3c3e70019 0xcbc5f541538662) (w 0x12b62ec86ba8787 0x139c687473799a6 0x20ae6698b728f8f 0xbda495c26f14ed)) (q (w 0x11d404149598c5e 0x244ec4a7788e6 0x156c1e3855893b3 0x18b400182f0878f) (w 0xc2c5b587ba8007 0xf1e3e383c68f77 0xe31687030005 0x1f1c0b2840b09f1)))) (q (q (q (w 0x1c5438182f1098a 0xf840344a8f826e 0x11cc25f84bd0262 0x294e52986769603) (w 0xfac2cb82570bf5 0x17ee54082070376 0x13125b9c2771799 0x25da1f3c2e907ce)) (q (w 0x9bc5ec4baf8a4e 0xa9416380f0979b 0x164417a40f1855a 0x164658b84c10c5e) (w 0xb525eccac51799 0x3ac01a42d585fe 0x138c27086ac97d7 0x29c60d68a7098e3))) (q (q (w 0x24c41118c5f0a7d 0x88e02a894f0eb2 0x297a3acc4dd1775 0xf943fb4a5f860e) (w 0x2f44336862b097a 0x2c5a5ddc5b109d2 0x139c20d4c958fde 0x33062d983e51957)) (q (w 0xf1a666c1ff00d1 0x309a1e3c0690356 0x339623483c70b6a 0x33062d9810d1981) (w 0x6941b58a1b0ab5 0x176433b80db0636 0x33942e486150bae 0x1ebc4ee84691982)))))) (q (q (q (q (q (w 0x13ec50dc7ad136e 0x8e412081e699cb 0x32ea11ccc7b0cee 0x1624488863919ca) (w 0x2eec65d42419216 0x90648584fb0482 0xbc417781311999 0x2eec57c8c489777)) (q (w 0x31ee07188d29893 0xf9423284ed0835 0x2450c4ce58b62 0x36c2e48d249433) (w 0x26dc290851d0cea 0x33a623487ad1436 0x19e432b885b1541 0x26dc2cf86190c1e))) (q (q (w 0x1eb450d8ce913ba 0x88a50dc6390f5e 0x2e542d585ad048a 0x52456586750cf2) (w 0x280c4ee89b70f12 0x32143d787ad0f6e 0x17fc50d863911fe 0x20144208875074e)) (q (w 0xf6c33642239222 0x31221edc5b109d2 0xc6c07188d506e6 0x18e43d689b70cf2) (w 0x16c40868ce507b6 0x162412088af0446 0x9dc54742239216 0x2d7c1f28ac48483)))) (q (q (q (w 0x9d449f43739502 0x1fbc1358c1087b7 0x88e111890e927f 0x2250dc1310989) (w 0x21ee13b8a8f10f6 0x156a547c3e51501 0x4c43e3859102ba 0xfe01f83b682bb)) (q (w 0x2eea1dbc4671981 0x2542a04591958a 0x1aa401f40958132 0xa761c1829c807f) (w 0x1506562833106d5 0x19b220fc00d083d 0x2b42550c5bd062a 0x111a568c54b035a))) (q (q (w 0x2bbc26044478c1e 0x176442d4aef897a 0x111c20d485b84d2 0x944178444787ba) (w 0x18b444381311777 0x30460c88c50910f 0x2492628c27505e9 0x88c4894cc194b6)) (q (w 0x139c23185548447 0x33a610381ba99cb 0x1392681c2b50525 0x21a02ac0550ef6) (w 0x35c08944e5826e 0x343e19980da8ef7 0x2dca111c2230b09 0xb04448458583fe))))) (q (q (q (q (w 0x8ee062823a9a27 0x1f6a68ec27b090d 0xfb442b47db88e6 0xd1c1ed808490af) (w 0x35060d5855a9a7f 0x178c1a5c34b0d05 0x351662c89189a87 0x9bc1a28b211545)) (q (w 0x2c8619e8be69547 0x1312654c8071951 0x11d41204d478816 0x352e1a480830483) (w 0x196032841915dd 0x16a26a6c7190ca9 0x321451645a9867a 0x2c4d94d4f921a))) (q (q (w 0x63408949b38012 0xfac4104d518306 0x355634082229aa7 0x9646abc33f01b5) (w 0x356e1f587ce9ab3 0x17de04580890bed 0x110c21f837b010d 0x357e552888e9abb)) (q (w 0x17b46abcd570d09 0x88e1118d550bd6 0x12f421f84590d09 0x88e111890a9aab) (w 0x35526b0c43f0981 0x11626aac68109d2 0x2b6434284971ac2 0x17dc6aa862b08ea)))) (q (q (q (w 0x226a24bc4e90d02 0x10fc1f84d5592d2 0x8ee066823a9ac3 0x1fbc25885b903f9) (w 0x178c5d78d5683fb 0x6341b444b18d02 0x6b424981131566 0x3ac27580d28bc7)) (q (w 0x124c08981150ab2 0xb242c18853035a 0x2acc0c68cc89ac7 0x6b424981130aba) (w 0x33262c18853059a 0x3322604c4931811 0x1d9c44c8d639ac6 0x23941c188af01c6))) (q (q (w 0x235417f82230b06 0x1d9e488890b149e 0x11b26b2c38311dd 0x9b41b64d67880e) (w 0x197632e88a29ad3 0x171a6b5cb4711dd 0x2a944504d6d8832 0x1bcc004815a9adf)) (q (w 0xac415e888e82b7 0x23543b380509ae3 0xac44614d739226 0x35d6457883714e6) (w 0x244446a8767121a 0x17ac48547679ae6 0x4fc4804d7381b6 0x35e631982d29aef))))))) (q (q (q (q (q (q (w 0xb4e31982d31215 0x2bba111c2230ece 0x1fdc348841310e6 0x1d9e56c84e918c6) (w 0x4423a8d610989 0x1934085849895b3 0x1fce31987f295df 0x199a05cc0b915b1)) (q (w 0x42a3b3c4e90ece 0x10443144ad996da 0x8b40344b6d8832 0xacc0658cbc98c7) (w 0x231c44e8d4905fe 0x12145ca8bf4997b 0x1e2448988051976 0x291c3df89b70f92))) (q (q (w 0x32146a787c50ebe 0x12c46674cbb9222 0x131421f8d588963 0x1a043938a39022e) (w 0x192c31586850636 0x168469547278446 0x1c9c3df86590cae 0x20bc66784b105fe)) (q (w 0x32f2393cccf0d02 0xb3464288d51aea 0x333c53984b10e4e 0x1b6c47244b19222) (w 0x123c17f88af1132 0x12c4111864f0926 0x233c25088a68db7 0x124c36d87279122)))) (q (q (q (w 0x12c4111864f091e 0x226425088e48db7 0x1ee41668cbd915e 0xf2a36dc4b10db6) (w 0x29fa6a4c3910892 0x1e1c1e8845d001a 0x2a0c503833d0646 0x193c16680431712)) (q (w 0xc8e1118d33091e 0x124c1e8c2cd0c9d 0x2af44d48656940f 0x1684472838305fe) (w 0x1b6c48683231132 0x235411184b1140e 0x1c745cb43239222 0x32c159844a8963))) (q (q (w 0x2c6c4d48aa48897 0x2e263f983228db7 0x2e40c48cd114fd 0x10c24c866b079e) (w 0xd4421c843f00ca 0x17dc33182cd1506 0x1a14340849708b2 0x88c3248b890c96)) (q (w 0xc8c6bc83230c66 0x2e45c48c968173 0x62616c88c28173 0x88e44e8cb9181d) (w 0x2e61918d790171 0x289216cc231144d 0x2344a9417f82fe 0xf3e220839e8647))))) (q (q (q (q (w 0x34fa24bc5bd184d 0x132457949538bda 0x26ce00689b2944b 0x89a01ec2070079) (w 0x139c11f42278cca 0x199613a87ba847f 0x281a3ddc33119ed 0x15345684a279992)) (q (w 0x116338804495a3 0x572579c5171609 0x4dc43d415d80c6 0x135e15984d690f7) (w 0x255a50ac01b1429 0x9442ce8cd3081a 0x64404e857b015a 0x1a0428f85230d06))) (q (q (w 0x9d401e42518bca 0x89e1138b9c807b 0x2962386c2770e19 0x2e44874a5999b6) (w 0x440098278960b 0x2e2624a864884f3 0x27f610889fd134d 0x24006800b0ef9)) (q (w 0x325e55288a2981f 0x2e9e1668495174d 0x1882497c92f1549 0x242a560c6271582) (w 0xcf43418cc98bda 0x333c293852901b6 0x11a45344ccf960a 0xcdc1d84a698b06)))) (q (q (q (w 0x3ac37980d304d2 0x214c55981150226 0x6b41668493174e 0xe9602183a48763) (w 0x1d42668c48f08d2 0x216c1b64cf7891e 0x230c16483371216 0xec413488990422)) (q (w 0xbfc02880db09f6 0x148416989131222 0x333c46a851f0a3a 0x216e48782d3960a) (w 0x2aca582c9ab1175 0x286c6544ccf8926 0x8ec1404a1b87d6 0xc6c2e483da9953))) (q (q (w 0xab2699c6790cea 0x19a269fc26f0d4a 0x13b42778ab70ff6 0x4e46b647338e66) (w 0x254c1f6859c9a9f 0x181a4a9c5ed040a 0x14a46a58d5987da 0x352e09a8d170112)) (q (w 0x254c13b81371299 0x14a41a48684929b 0x1040de81ee92a7 0xa920dec6a70d5a) (w 0x1c0c1054d6184de 0x32446a580da9aeb 0x12d4179494d929a 0x171c6b689809923)))))) (q (q (q (q (q (w 0x260616684988b8f 0x257423e4d4b8c92 0x1da438884d692bb 0x32ec47f44d79606) (w 0xcd44a64cbb9af2 0x18dc42d8d791976 0x2a3c013494d9216 0xb246b085910b66)) (q (w 0x18dc42d832f04de 0xa345c28a92951f 0x2e545698b831446 0x1da43c187d1027e) (w 0x32144618c030e3a 0x21d447f89131222 0x17fc3f98a8f1082 0x36a146c90b129a))) (q (q (w 0xa345908baf12a6 0xa364a6863710b6 0x346a42dc62b0c95 0x8c42e3494d9922) (w 0x2ebe11681c8951f 0x1dae262876b097d 0x23b2642cd450cb1 0x324645088b70942)) (q (w 0x4c45ddcbbb05e9 0x29465288c849977 0x89e319822712c9 0x181c105840b0411) (w 0x22c04481350106 0x35f6159869c9af7 0x2024422887912a1 0x2946528867492a3)))) (q (q (q (w 0x356205cca630171 0x20a6acc0890116 0x356409a82411a2e 0x33d401a81d29aff) (w 0x35741d141d388e6 0x139c1c788210fb6 0x35763bb83ed0d9e 0x17ea6c0c7c7162d)) (q (w 0x2c01e882b045a 0x12f43058b171aba 0x161c4d5403d8e2a 0x27bc38980588bf7) (w 0xbe42aa84931132 0xdcc5af84130b3e 0x9d414689110b22 0x16638a86cf0eee))) (q (q (w 0x156c0d680bb1131 0x36c1f589890872 0x16418d83330662 0x1b3c3bb85fb1186) (w 0x2ee14687b30e2a 0x16145af86ed1ab9 0x294c48945fb8f8e 0x34546a9859f0b92)) (q (w 0xccc19880db0636 0x139c3e38ac50bf6 0x2ec2fdc911098e 0x43a05dc28d0f66) (w 0x182e16681ad0926 0x156205dc0bb1215 0x324a415c1ad0926 0x152c1b68d610492))))) (q (q (q (q (w 0x294e4d0832f0592 0x333a2f1c2cd0bc5 0x281a667c2cd035a 0xacc0474d5d8b0e) (w 0x26f43888abd0196 0x357444c8b030ed2 0x148452984fb1186 0x23e14680bb0a3a)) (q (w 0xb4a05dc2650a81 0x212047c637011e 0x1c5410081f71602 0x233410888a284cb) (w 0x9944ac84be9b07 0x36163e38b0092b3 0x17f60458d7f0bf9 0x1de450c84a1181d))) (q (q (w 0x5760ae88068ef3 0x212323c3a10c8d 0x4c461483db0fb6 0x165c2d98807071e) (w 0x14843bc47db840a 0x57430f4c298a3a 0x30a46bf877908c2 0x2c041ee86469b0f)) (q (w 0x187c13587c70b8a 0x2d6c3bc84610c4e 0x30a41208d8701e6 0xa345068a071356) (w 0xa9400286a48b8b 0x9bc1648c0913d6 0x286c6bf87788c8f 0x16442f1862f1852)))) (q (q (q (w 0xede42983b7158a 0x178e5138521199d 0xe840d5844700d1 0x4343e38b010ab6) (w 0x242a1d0c461184e 0x28342e28647076e 0x192a1dbc08f051a 0x9ac3e3855b06c6)) (q (w 0x1de42eb890a888f 0x214c2f18c290bfa 0xa3450683b70c8e 0x1f6c48543b7811e) (w 0x23c1db808d0746 0xe8c2ec890a8747 0x156a1d1c08f076e 0x189c135835b0f8e))) (q (q (w 0xe841dbc4610a3a 0x118448585d702ba 0x214c2f187791852 0xe8c199832f0662) (w 0x18dc169808f051a 0x57613b8a2a811f 0x348a1d0c5211afd 0xe5e22e8397028e)) (q (w 0x2eec5b982750109 0x118c1f0841a8747 0x244449788988b8b 0xb34263859f0bc7) (w 0x1ddc32686cf05da 0x3394562859116be 0x23c24782270482 0x25243bb42ed851a))))))))) (q (q (q (q (q (q (q (q (w 0xa621b9c15d06e6 0x16443cf8463082e 0x12343688c9c8533 0x230c44c80e10196) (w 0x22645788abc882f 0x105c1c88ad106fa 0xb8c126836b032a 0x1ddc1f684c30b3a)) (q (w 0x131c14c862f04ea 0xabc16680430bc6 0x13ec4d088c30c9a 0x8141b9859f02ba) (w 0xe84176851d01b6 0xa34047848f044e 0xb8e10888988533 0x117406d82651749))) (q (q (w 0x3cc2638b5b0aaa 0x19341e382cd0bc6 0x16fc66b89a10c92 0x2b1411382410532) (w 0xa34047848f19ca 0x1ddc1cb80da85db 0x9403486651556 0xdce12382ee804b)) (q (w 0xf342318ac50a82 0x1e7c5d9439795a2 0x6ac52a4397872e 0x3443bb85c512ea) (w 0xe5c13a82771a32 0xb342f18043098e 0x335c324864d021a 0x147406d82990b7e)))) (q (q (q (w 0x1484047848f044e 0x1a2068c28d05da 0x153456280bb1976 0x281c1d240bb88c6) (w 0x345466b4299891e 0xd62176c5e30b3e 0xcc406d851d08ba 0x23c24780d10666)) (q (w 0x14743dc40d1851a 0x3445d3858319a2 0x18dc169828d011e 0x19c2738b16811f) (w 0xd662e483ac81a3 0x18b40018005054d 0x281c6b18586872f 0xb24197828d072e))) (q (q (w 0xdb40d68004874b 0x18b4127824905ee 0x33945628368875b 0xe5c1d281ad0922) (w 0xe5e164832f051a 0xe5c28e85211925 0xb244f58d61075a 0xf21cbc28d065e)) (q (w 0xccc02c403d8bf6 0x230c48585fb007a 0x18cc316862b051a 0x164201ec08f072e) (w 0x166316862b01a2 0xe964588d7100bd 0x16d402c87371a1d 0xf44858a1b1b02))))) (q (q (q (q (w 0xf6047862b051a 0x4c416185bf0049 0x90402c82ef026a 0x96562862d0006) (w 0x131c3e381ad05d9 0x36c22e85550aba 0x339401283330662 0x18cc01e848f0f72)) (q (w 0x242a012c08f051a 0x84417c82ef040a 0x230c06d8d5d1132 0x1de4256890a807b) (w 0xf6316803d0762 0xf601e833101b5 0x139c2af81ad05c5 0x19143dd82f9158a))) (q (q (w 0x230c06d80bb0532 0x1474290803d091e 0xa341cb802509f6 0x18dc169808f0c5a) (w 0xa3428f80b8804b 0x110c2bb4025804a 0x10ec2b9403d8aea 0xb7c2b94059887e)) (q (w 0x16e4337408f8aee 0x2e63188c9512f6 0xf943378d1f0981 0x2e43178c490b6e) (w 0x1f940ff894c8173 0x13b455b87ef09de 0xe240da8c408177 0x3104554428d8af6)))) (q (q (q (w 0xb0e2ba81d5036a 0x52169c5f91569 0x303c20f832b0fba 0xe7c1c485e90016) (w 0xbb65f2838885c7 0xe5e1ed85e90015 0x12ec177841b18c5 0x256413286d70262)) (q (w 0xe2c318828d0bf2 0xeb6012870d0d12 0x15dc2b982570bf1 0xf1e00682e28763) (w 0x34005803905d9 0x105e1208d7f000e 0x179c36783db010d 0x128445144438e2a))) (q (q (w 0x12f2231c8ef1172 0x2340458473028e 0x123663388e6828f 0x12b65cc80bb1a9d) (w 0xb8a28fc63312c9 0x2142bb85c59a1a 0x2d7c01b8039104e 0x943678b170616)) (q (w 0x12fc09a851f0e2a 0x34642df8aaa8bc7 0x147c580830b05de 0xa6c48c426584ca) (w 0x19c0e445fb9202 0x99434483f11306 0x12fc09a85e319fe 0x99638a8025097a)))))) (q (q (q (q (q (w 0xe441385c505d9 0xbb6239802519da 0x1c540128d7f072e 0x22821f8c2650a3e) (w 0x84665f88cb0422 0x1c54238839f0759 0x16fc13284730c56 0x7221d6c51f07e2)) (q (w 0x94c238c2ef0616 0x160416185f90dae 0x11cc1f88689075a 0x1c5401282650c5e) (w 0x2b145a9857a84cb 0x10fc1ee843b15be 0x10d42b943ad811a 0x2dac562841b0872))) (q (q (w 0xe0c47343f1807a 0xbe464285c599c2 0x15ea2f1c91919ae 0x1a420d8439086a) (w 0x178c5b582ef03f6 0x147c2df870d0716 0x24646a28d0a8bfb 0x246c323ccd71202)) (q (w 0x17f42c080b70b92 0x1a241d684c10262 0x22c0468443028e 0x9438a851f04ca) (w 0x1c2c083c6828f 0x9046bf8d4f082e 0x9960a38025044e 0xec41c885fb1235)))) (q (q (q (w 0x171432a43ad99ae 0xeb42c083c79232 0x89c0a38cd7098e 0x24d2132c265004a) (w 0x1a2436583ad873a 0x29ea221c02519ea 0x10442f185c58736 0x29fc1138b6b158a)) (q (w 0x14141c245fd8026 0x160413685e306d6 0x12b422185fd007a 0x4e4132808b011a) (w 0x941138241028e 0x9963198732828f 0x209c0988ced1395 0x105c2e98807015a))) (q (q (w 0xe21c2c2411afe 0x12fc09a808f06ea 0xe42bb4417897a 0x177c5604037806e) (w 0x23c006839904d2 0x11cc20b81391af6 0x942be8385006e 0x26521c2c2650482)) (q (w 0x26ac32582cd06be 0x2c09a800305e2 0x15f41c282751512 0xe1328241004a) (w 0x10641ae885b0979 0x2dac562861f0c4e 0x15cc1ce8435010e 0xc2ee803d00b2))))) (q (q (q (q (w 0x99412080250afa 0x9dc5764003828e 0x9542bd414788ea 0x1a241ba82d304b2) (w 0x2cfc17484c51af2 0x9560a3863315da 0x9542398d790d11 0x4c43f24255828e)) (q (w 0x7f4103866f05ea 0x17e20fec2751462 0xccc04e42e984b2 0x18c40fe82e90aea) (w 0x18cc012825504ea 0xccc1c4435f8006 0xba41af8581073e 0x4c13a863103fa))) (q (q (w 0xc012814704aa 0x26142ba41fd8c66 0xda04ec08f013a 0xb8a12ac47308ea) (w 0x334c0b1887b0106 0x102c1f68d4f09f2 0x7f400184c5097e 0x25221afc0250b02)) (q (w 0xbac17186cf1a9e 0xc1af8135026e 0xb8e012858103fa 0x11cc23a808305d9) (w 0x1a220fec1fd05c6 0x33fa171c47308ea 0xccc198809d03fa 0x33520fec003004a)))) (q (q (q (w 0x7f600181fd0666 0x21a175cd4715ad 0x33d40a38aed07ce 0xfac6a784bc828f) (w 0x110a176c0251732 0x51c17684c5026e 0x51e00181fd19ea 0xbb621f843b1569)) (q (w 0xc012832f028e 0xbd20a3c1fd011a 0x13b43f78ab703f6 0x147c259835f84ea) (w 0xe160a3827515da 0x24021f3c5e71311 0x26dc65a44438a0e 0x246c48c86550f7e))) (q (q (w 0xf9a256cd4519ae 0x9425683e787d6 0xc18d8147070a 0xccc04e414783fa) (w 0xc012857d03fb 0xe742724385828e 0x177402c8573098a 0x51c2be8255070a)) (q (w 0x2b6424c44b3804a 0xd5c1a9864f05ea 0x214c07a862706b6 0x15cc0eb81b5171e) (w 0x22c2ee803d016e 0x4c13a8a89070a 0x15f400184b3001e 0x1c52001c025028e))))))) (q (q (q (q (q (q (w 0x1eca07ac13705d6 0x17a441041478c66 0x90401b83ed001a 0xccc1d042eb813a) (w 0x9412a80d105d6 0x1572175c003028e 0x21ec0c180d50926 0x2246ac83a10106)) (q (w 0xe166c08063028e 0xe8641383ed1041 0x161400482d9000d 0x182c3bc44b38e2a) (w 0x34c1d085e91752 0x11b403183850966 0xc0a380d11b02 0x34601282eb0b02))) (q (q (w 0x74c1c2cccf0ef1 0x11d40418ced10a6 0x1e4459141d388e6 0x74c18d86770fa6) (w 0x1df42e485a10706 0x543de879d0ee6 0x3442398475104e 0x51c01282eb0b02)) (q (w 0x35fc1cb40d18006 0x51c06881fd03a7 0x74a0fec0250006 0xc06881470666) (w 0x17a41c441d3804a 0x16041cf81d30016 0x344007801303fa 0x348417940d1804a)))) (q (q (q (w 0xdd43e382d303ee 0x51c2df84c5097e 0x2f6407a8689038a 0x2aac1858cff026a) (w 0x7143448d8500ce 0x34401285bf01ea 0x941718003028e 0x27423841d381a2)) (q (w 0x2c100898304ea 0x7f6009876b026a 0x7260e4822d0f75 0x2c4c181fd0c8a) (w 0x94318876b026a 0x74c13a801301a2 0x15ec17482ee83fb 0x6ce13a81b10366))) (q (q (w 0x8b6324848f073d 0x17e414642d38762 0x4c00780890666 0x2ebc0d9428d84ea) (w 0x16041cf828d1306 0x4c0fe862b05a6 0xc01280d103a6 0x7fc2da859681a3)) (q (w 0x3614315822c8367 0x174c61d81b31b02 0x18b432441b38afa 0x2742a782ef03a7) (w 0x2241338a7d03ee 0x29d45ad41f78afa 0x9ac0fb800d0666 0x105c6c284e7158a))))) (q (q (q (q (w 0x15f412a80f5006e 0x9400180d10366 0xbd41a882f681eb 0x123c1cf8577036a) (w 0x1dac315864b0c92 0x9d4544800b026a 0x15f40d980f50026 0x346001802501a2)) (q (w 0x356c67a87c70979 0x3d61f383eb0bce 0x6ce1c181c11151 0x281c247804307a5) (w 0x15cc21c838f03ef 0x4dc043839d06f6 0x16425e84c509ce 0xbb20feccf5004a))) (q (q (w 0x4dc12084c5065e 0x16fc08683ad0d12 0x2340a38cf503fa 0x9400180d101ea) (w 0x8b622e85c483fb 0x90625e843310cd 0x99e1c18aa51125 0x29343c8875f1a6a)) (q (w 0x29fc11682d39922 0x16450384bd098e 0x3d40fe8cd70026 0xc01280d1028e) (w 0x22cc25088e8845b 0x333c16942e3913a 0x2b140fd82ef065e 0x22c26384e70f8e)))) (q (q (q (w 0x51c0fe827519ae 0x214c00180d101ea 0x904012822d0b02 0x3440018631045a) (w 0x1a2116c1fd04ea 0x7ec09884bb147a 0x7ee13a82ef05e2 0xfc2120c3dd1479)) (q (w 0x6c402c86650f8e 0x90403442d3807a 0x8cc17a87c70262 0x16fc169835106ae) (w 0x6c40da848f0716 0x9401e864b0c92 0x6c631582750026 0x7ea119c6ed0f8d))) (q (q (w 0x7ee1198241158a 0x7ec1978ccf0749 0x160469e85bf10a6 0x7f4009822d0362) (w 0x34407a808b028e 0x111a07ac0250006 0x8ac3e384bd0c56 0x118402c86270c3e)) (q (w 0x34407a857d0bba 0x15d2001c003004a 0x192202cc24f04a6 0x9242ba40d18a92) (w 0x2401b40f5849a 0xe20a3c52119e2 0x8142ce815d07da 0x35d417b41b18bd2)))))) (q (q (q (q (q (w 0xfb454783a283f7 0x17a4102859d0972 0xe7c5df41fd800e 0x27412c8581045b) (w 0x806005820105ee 0x8ce22084450ae5 0x32ac2a48cd90c9d 0xc5038ac50b7e)) (q (w 0xbbc2a581d28483 0xe641ba824106d6 0x23c01c853106e2 0x33fc02c815d01ea) (w 0x940018233013a 0x9d4238898283a7 0x27467f805903a6 0x74e01280030466))) (q (q (w 0xdec25c83e10411 0x1022120c33118ea 0x191466787bb05f2 0x214c27d863101e2) (w 0x33fc19881d30b02 0x3c601280030a3a 0x9bc3268ccf19b1 0x106c2a480f10c5a)) (q (w 0xdd4261813100d2 0x214c00882410ade 0x74c2df810d0b02 0x94001851d19fe) (w 0x31d40ae40f18f8e 0x2aac0788689073e 0xc28e8cff0662 0x74c0e285bf0b02)))) (q (q (q (w 0xeb429840f1804a 0x27545e681da838b 0x4dc298852f0bc6 0xc07881c50d12) (w 0x74c2df810d0b02 0x7244c140f1804a 0x12b20e2c27519fe 0x75c2f18b530636)) (q (w 0x71404689d50a3a 0x3c413a86310c8a 0x940e985810006 0x6d42f182f481e3) (w 0x1a2410089d50a3a 0x18bc2398475096e 0x940e9858101e2 0x110455a40f18006))) (q (q (w 0x12bc67f8cf906be 0x89c28f832f0662 0x3c6001802501e2 0xe5c28e81b1028d) (w 0x27628e809d011e 0x1bcc3bc83c3199d 0x16040fe88530136 0x946bc851d013a)) (q (w 0x71611985308363 0xcbc16482e506cd 0x76c2ce883f0b8e 0x10f42228b991ab6) (w 0x7266bc81fd13aa 0x26cc00a84551689 0x2460785c909b2 0x107c056832b001a))))) (q (q (q (q (w 0x7140fe85810392 0xc0788d790362 0xf9c00541b1804a 0xc01281fd0362) (w 0xe120d8c0f11af2 0x8042c08ced0066 0x9428e809d14a6 0x11d4239862f0c56)) (q (w 0xf9c298409d896e 0x11cc23a809d1276 0xc01280f10362 0x131c66b83c6813b) (w 0xec41cc83751946 0x7ec38682270116 0x940448191026a 0x82a078c003013a))) (q (q (w 0x30cc1b581b18442 0x22407885810bc6 0x64411381850a42 0x3c60128003013a) (w 0x9d41468abf0585 0x22404585f90026 0x7ec31780f0838b 0x4d40448025038a)) (q (w 0x3c6001809d0322 0x1d7c4ee8a2d1add 0x71633a87d30fa2 0x72646689a71145) (w 0x2abc63083b9038a 0xdec20a8ac517b2 0x131c09a84fb0732 0x4e46b685950b92)))) (q (q (q (w 0x940c882271946 0xfb4001809d0a42 0x168442741c581e2 0x2424490892711de) (w 0x217c59f41d39492 0x2c3c33a41fd8592 0x29ec1c889668403 0x328c2638a7f0822)) (q (w 0x2f42c880bf07ca 0x13ec0e2808304ee 0x3c468b8025031e 0xc04e8191026a) (w 0xdec6848ca2838b 0x290423e424187da 0x247c4768907049b 0x248412688ee84a7))) (q (q (w 0x131c12982011212 0x164c05f82f91946 0x9dc0ae80bd13a6 0x15cc2e482410106) (w 0x94113818f09f6 0x64409a80f11a2e 0xc04e8521038a 0x16542e481d2817b)) (q (w 0x328c26381391ada 0x2f41c8839f06ea 0x148404584fb038a 0x2740788191044e) (w 0x19146b440bd8006 0x16520aec6310e06 0x328c2b581391ada 0x9dc49d83ed0482)))))))) (q (q (q (q (q (q (q (w 0x22405e858102ba 0x9411381850a42 0x64409a80f11a2e 0x345c53b8003013a) (w 0x27409a819101e2 0x15342a0409d8006 0x177c1348a7d16f2 0x2f40058146817b)) (q (w 0x15f411985310466 0x2f60128003013a 0x18b44c889810c95 0x15dc2e9839903f6) (w 0x15f400981db0aea 0x20c13b81fa81e3 0x294410841398112 0x15dc1cf8ba71b06))) (q (q (w 0xbdc2e482f9036a 0x4e413a82c313a6 0x3c4119826509f6 0x4d40c8857d03fa) (w 0x2f404480030a42 0x2b0a078c025013a 0x7f407885d31a2e 0x15f40c881350112)) (q (w 0xc05e8025013a 0x18a42cf85fa81e3 0x360c2bb84650722 0xbe456281b50932) (w 0xbdc68b82cd06ba 0x26444d5864b13a6 0x3c4315862f04aa 0x2f429081350322)))) (q (q (q (w 0x9404e857d04ca 0x15e2001c00309f6 0x149c677409d83b2 0x298c56683c115aa) (w 0x254c0018025066a 0x2d1c47340bd8006 0xcec164896e81e3 0x149c294800c828f)) (q (w 0x71600282ac82bb 0x222a0e9c2750c61 0xbfc48841fd867a 0xffc1fd85388423) (w 0x84610888d48483 0x93648f82ff11b1 0x7aa129ca8710b9 0x242a07cc16d01f2))) (q (q (w 0x5b44ad4255940a 0x9562fa825484cb 0x14e429d842101f1 0x11f4242848713e6) (w 0x26f452187890292 0x1ebc3d687b71406 0xa8c3c540f989b2 0x24005809b0072)) (q (w 0x9540ae85290a4e 0x954293852901b6 0x9561cf857a82bb 0x574146c33d0d09) (w 0xb4e28482968587 0x299a172c38311d5 0xb44fb42e98706 0x39407f42eb8062))))) (q (q (q (q (w 0x341a176c6b91296 0x5743428a1f067e 0x4121a8c90b0586 0x1ab434982ed01ca) (w 0x2ec05c42ed8d62 0x2ee0ae86808173 0x17940ae82c31aad 0xd442f983510176)) (q (w 0x6d40ed40bb82ba 0x336c6388a5882bb 0x1c44654847a8587 0x169c4254351937a) (w 0xdc61a2868486bf 0x1bdc20084030f25 0x20ec3104385991e 0x5b4149438b8b6a))) (q (q (w 0x72c2bc416f82de 0xe5e02d88da871f 0x15721d0c6b711a1 0xa121d1c439088a) (w 0x1a1a1d2c2c10182 0x24921d6c0bb0a5a 0x106427a43c18c72 0x14b405d85308787)) (q (w 0xf4e4de847e878f 0x1a643a083950909 0xf9e0c783c687c3 0x22ec4698aff1121) (w 0x30b447443f191be 0x202a20bc4950813 0xc4633486670622 0x1c2447d84c9120d)))) (q (q (q (w 0x169412e860c8833 0x7ac0cd86eb129e 0x1154653853f02da 0x106e0e08c6484bb) (w 0x10e633585b91015 0x246c223c63304f9 0x11fc5f18be888e3 0x215440c81c318ba)) (q (w 0x11fa256c75f1112 0x168c2d28c5d17d2 0x215440c84ad18ce 0x12b63c8875f1112) (w 0x15a40e1894708fd 0x11c44938c210b42 0x206449084ad1212 0x1d7c3c8888910aa))) (q (q (w 0x118a238c3a71aca 0x244c2be84ad940e 0x2f42257c471074e 0x131c26c89270c66) (w 0x12bc484847b1236 0x1d7c1d38d6508e2 0x28e2d180a288e3 0x29f2238c4711981)) (q (w 0xe0c47644af81ea 0x249c28088fa8967 0x80617c8200896f 0x2c8a25ccc6513dd) (w 0xf6225dc655125a 0x29c25384a50852 0x129e319864c8853 0x19d2262c9af0aed)))))) (q (q (q (q (q (w 0x12cc23d44e5942a 0x13e626c892689eb 0x337460284250d71 0x29ba282cc250292) (w 0x1d5a284c06303fe 0x341a293c48f0b06 0xe406d857d1876 0x14a6005800d0012)) (q (w 0x1dda296c57d1875 0xcec155452f806e 0x311c12e813e8a63 0x291c3d3878917c6) (w 0x1f543eb875f0e8e 0xa3c09786750fa6 0x1db405d8bb70a0e 0x71c014838315ee))) (q (q (w 0x14a400a84550e72 0x9760058009001a 0x1dca294c2a31a0d 0x2c004800d04ba) (w 0x36c2c0803684bb 0x303c0058009001a 0x124c3bc403784ba 0xde01b841f091e)) (q (w 0x36c0ad85810ef1 0x3400580090066 0x56e5f680da8067 0x9765e285111675) (w 0x1914166815b0ef1 0x3429780370066 0x10e2019c00b0012 0x17241c440378f2e)))) (q (q (q (w 0xe262648a4482b7 0xa3a21cc1eb0a75 0xa3e0058009001a 0x14be0198a1d13b1) (w 0xc422a4c92b0559 0xcbc2a44037806e 0x2a744dd43118f86 0x53410f87308a93)) (q (w 0x107a2a5c2850502 0x276413e80b90a92 0x1afc4dd40b98066 0x18ac3168af9192a) (w 0x19d418d84fb0172 0x283c3d689b70cee 0xcc4ec8d07051e 0x11433b40b99432))) (q (q (w 0x26dc14780b90ee2 0x2c0048a0f0f5a 0x286401989d9001a 0xe40ad86768173) (w 0x18e43d689b701b6 0x24005803313b2 0x243b88045001a 0xcc50c800d0016)) (q (w 0x297c1c2894e82b7 0xa428b893113f6 0xafc4de8739038e 0x26dc33a817d1432) (w 0x56c18883250f5a 0x26c147852f0de6 0x36c05685d3002a 0x27740058009001a))))) (q (q (q (q (w 0xcc4ec86390f5e 0x5668380b90656 0x26c00a8529176d 0x34004803901b6) (w 0x16845b440098016 0x365198af48017 0x564db86df0ffd 0x2332014c3831125)) (q (w 0x148c2f940398d7e 0x26e09285f50012 0x2b622a84cd1689 0x19e205cc57d00a1) (w 0x20b206dc675048a 0xbe016802f052a 0x2f120adc0df0b39 0x9b20e3cba31336))) (q (q (w 0xe6c5da42458442 0x27545838986851f 0x177459680dd087a 0xcae3fb83688623) (w 0x156c2ac84690939 0x177c2ee8008870b 0x187c1ba8b8e883f 0x246c2e98c3b0b2a)) (q (w 0x14a62be859f174e 0x14be06582b11385 0x1526562833306d5 0x15662d984670c3d) (w 0x277427c8655124d 0x15ca2b5c9090f5e 0x214004456f8b1a 0x2302041c083010e)))) (q (q (q (w 0x20a042c8bf0992 0x22043c47508e6 0xccc17745858666 0x10344ab856e8b23) (w 0x17940ad82a28adf 0x7545e0857482b7 0x133412f8b6883ab 0x169e1038c508b27)) (q (w 0x16d65dc89a916e1 0x30fa2dfc0eb054d 0x23cc4fc84c70a3e 0x269c44a45c5804a) (w 0x178e4d388968b8f 0x30ca2f9c4770c61 0x2bd447445f992c2 0x17f616684a68bf7))) (q (q (w 0x210a305c34116cd 0x1226242848909fa 0x1a0c54a81910011 0x10341f746658d02) (w 0x166a344c5970b3a 0x23ba2cdc597087e 0x97c32a447188e2 0x1a963198c0884bf)) (q (w 0x17662eb85d90011 0x1b2e1cf8b8f1441 0x22367c2770105 0x92c13646d18a4a) (w 0xf1a36bc36906de 0x1a0c2fb86ed888a 0x148c36845f78d0a 0x2d3460a86688da3))))))) (q (q (q (q (q (w 0x1c361668cac8de7 0x2c0a0dbc1b70be5 0xade07082b70e36 0xf0e33583c30cd1) (w 0x15ca08dc11b05ad 0x12442af44c5898a 0xf9c4b745f3835a 0x1c5655c85db0bc2)) (q (w 0x306238dc6d114e5 0x217c333473384d2 0x13c423385bb0ab6 0x1cde0d683390656) (w 0x1ce633683531725 0x22c23abc3151105 0x22c239cc7390b62 0x1ce419585bb0b2a))) (q (q (w 0x11842ad843d088a 0x6b439987370012 0xfe40ba82428657 0x196432a8ba301b6) (w 0x1f143e984a50946 0x22e42688a5b0eea 0x13ec28e85231156 0x1fb442e84610ab6)) (q (w 0x136a1fcc8b7035a 0xc6226dc1ad0ea2 0x42c0b085239716 0x8a426d849110a6) (w 0xce4076836906da 0x1ccc19583f90012 0x8a4291432b835a 0xda41b6816507f3)))) (q (q (q (w 0x6b419c80ed0e6e 0xdb226dc88d0656 0x59444681ad07f2 0x22e41ac862487f3) (w 0xfe418d833b06a6 0xcac26382f905b2 0x1ccc26d800908c2 0xfe645b888d035a)) (q (w 0x22ac3df89b71745 0x22e445387c71636 0xc6c19d832f04d6 0x22dc1fc836906de) (w 0x22340d6832b098e 0x148e3ab880a87f3 0xc6c19d81c71171 0x13ec2f08c52838f))) (q (q (w 0x291c5e284871172 0x5945bb83190f8a 0x22ac0e3836905f2 0x71e29188b70f8e) (w 0xc6c45c8359184d 0xdb405d82f905b2 0x18c13584f706de 0xfe406b81c700ce)) (q (w 0x1ccc26d800908c2 0xcac29188b7098e 0x229a031c88d035a 0xcec19788b900a2) (w 0x1446b088a680cf 0x1a0c45c41c780ce 0x8a40558b8d038e 0x71e1b6836900ce))))) (w 0x22340d6806300ce 0x9bc1b9826c80c7 0xc6411082ee8633 0x18cc26f06ca)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,224851335888900),(1,139654688628923),(2,10403119255),(3,1062978720179380399),(4,13825851550),(5,1711436585461620827),(6,23690182729),(10,1022595298863129988764430729307),(11,563000534916071460),(16,11363757330147246841881),(17,188022998655046),(18,16711991515),(19,1062978720112107682),(20,109961363890200),(23,170436516577287),(25,136903023509662),(26,106663500767378),(27,1139544861915750587),(28,14094456486682390388790),(30,127558852665510),(31,118486831746674119514849304),(32,145140366901257),(33,1245321),(34,1116962530804588585),(39,131949918642217),(40,16107167803),(42,2515256503451195987853398637674500),(43,100067572039847),(44,127558852403371),(45,563009331009093652),(46,1121528813467541688),(47,128656283467832),(48,1121530463137833161),(49,68008866579367272078704664),(50,71637046152936537535758494),(51,131954214625320),(52,13691617436),(60,1139515171880190122),(61,1715924790651093017),(62,878304192523108507),(63,12987079853770187432016),(64,140203505017015),(65,13020446866),(66,1008926175512993846),(67,14698569890),(71,1044962120969011358),(72,1071986469458370723),(74,193520556802065),(77,17114685665),(78,8781695141206178586799),(79,1103481972586381366),(80,25703464982),(81,14315182367881767813124),(82,1121530463808921801),(85,131957435801772),(86,37783101322573159217193033),(87,8117553796212875280533),(88,9408915965461665407134),(89,106663500800151),(91,8781695141206379839646),(92,1121524415823077435),(93,2089179),(94,16711901371),(99,12618833985101403201556),(100,544986136205041689),(104,9187577554574885249233),(105,10470203538),(106,10470228117),(108,17114710203),(109,210015244501039),(110,140203907702971),(111,102266125508775),(113,17047486523),(116,10256632915856673923090),(120,1053952272357007452),(121,100065759912082),(122,127558852419759),(124,1697925785505742894),(126,153941828894725),(127,22951878678),(129,163834547781675),(130,1396146674501804054),(134,129758010237125),(140,14462675240287337824262),(141,11584965139944576606237),(143,562999985160257561),(146,17114603679),(151,69826572312649),(156,70729318639943150436868250),(159,188025011970070),(162,1085496718383702182),(163,9408961000355206119574),(164,1891580569482674205),(165,131954080358574),(168,68727597834337),(169,1085470876840091808),(170,206724830543930),(171,104465953955995),(173,77077692010589831262847148),(174,100067236470951),(181,123159329726664),(183,1396146674501689375),(184,72846304040963891955007624),(185,1270064574820999191),(187,856739739850376759401481732117),(191,119857573224594),(196,1540357528612962398),(203,66526963785750),(204,10940022933),(205,1297054836638056472),(206,1297089471455674396),(207,8892249482318210072735),(215,8523251547150365376687),(216,1053939631262097570),(217,13422338085),(219,134155049689251),(220,38085258846351244239437830),(222,528167416438781947352371425273775267119108),(226,7010587004609114628248),(227,8855292940477137158184),(228,9371765728147973849180),(231,218256145448999),(232,1135044011470168188),(233,134154512982179),(234,8560329679583434801315),(237,100067236438178),(238,126455515504802),(239,69516112662215539636289564),(241,1720444883153936415),(245,23575750731575332442406918),(246,8302034751047790534850),(248,1261038683667218440),(249,1135028614817333420),(250,11585897383967863439386),(251,9187523507529925075142),(252,188026622828641),(253,70729171052474814881349786),(254,140203236507823),(256,6973441285741746045020),(257,193529079644177),(260,918838790138970266),(264,138553901662269),(265,1711498158918041660),(266,15033425979),(267,1135026961388634207),(269,1657386792661942317),(273,103372529604027306975887472),(275,139104932577467),(278,71939609590683977129517219),(279,945824577541153215477845196806),(281,127558852796623),(283,752757008528485587979675664392),(284,115463336817676664395079716),(285,310768716663095302),(286,1053925881997131831),(287,72846082662030505810575548),(288,1585320401457225797),(289,2535489386385262585722263803396100),(290,131953275027627),(294,1135039059975864381),(296,140203505017057),(297,19864682513),(298,8781690623862790176934),(302,69826371084310),(303,4612172458870365184074),(305,1585336894333091920),(306,1582161660512937632913711693955078),(307,1531333834670047301),(310,131953275027628),(316,107214867447987),(317,58488323967010291819049217148701564932),(318,139104597401825),(319,22817611796),(326,17114579119),(327,1085498367583838409),(331,188022797033503),(332,75264192596212490671079625),(333,572025879401340998),(334,180333329326097),(336,136905574064281),(337,1148547113099509926),(340,1693493114512523390),(347,4685896365526483279897),(348,100065759666233),(353,117279824591127128993562628),(354,871613161440246243376700293144),(361,188022998360095),(362,1414199006632304682),(364,15906611389),(365,9150666055327894012102),(366,309517955853960777259888459780),(367,131405465313438),(368,1144050659827318879),(369,131954818351216),(370,136352864600133),(372,8120770580),(373,991239),(374,465557787074282279294251868604045226721284),(382,8302007711304393064584),(392,1148550411903099087),(396,72542559786405306744365216),(400,25502392365),(401,932356736383549611),(404,50581293309977),(406,11438017237181262135351),(421,140203705950383),(422,9408668240539762811033),(424,126033911165981419397840902),(431,208915598811213),(440,140202632241335),(444,70730351792736862132076698),(448,66524480462884),(450,74962293160182513549967512),(452,436899195392393241),(453,1085498367852478637),(454,13691822274),(455,1071984270166769703),(458,179225630408775),(459,74960263567918360152178708),(463,113263121064130),(464,14020507383000996872282),(465,1076484020496883872),(466,1387175208099717139),(469,130857655181387),(470,9408911457462313795742),(472,76775645036654204835971270),(474,136905641214076),(475,72846562326919316829233343),(476,76171182081783400881848414),(480,206725233705086),(481,9335151502766045102236),(482,8120729625),(483,123160269275294),(487,122608969900226),(488,136904768684185),(489,27984953364),(493,1071985916682657955),(496,846779399505977411779248128006),(499,123160269275287),(504,628941246665880133002255089702),(506,193520556818449),(507,181424653688901),(514,136904902647862),(516,12544866943991743783003),(519,4683326651486334857597840336775809468423340036),(523,841874491201744118217410617435),(524,138553499271261),(525,231451224637481),(527,132507192058014),(529,1657386792527847503),(530,945885326617211867331729629209),(532,856754248177701756763092721683),(534,207266465562715),(536,22952140879),(540,58487999441028388177200519263866257414),(545,128657893875807),(547,139104932946145),(549,34088887443481),(551,1013431976446263449),(552,16645005437),(553,1585336895406874701),(555,572023679639576631),(556,8855513644349823500479),(561,139651399745662),(565,1008921229322191048),(566,1080978823360118984),(567,9187491959788853690504),(568,231464244936830),(571,14631461027),(577,1531283802864001044),(580,12618554831201859543110),(582,1603410123627003940),(587,1139543212849496237),(589,940939010721994268070910853211),(592,4899282969),(595,139104932790456),(597,25233924151),(598,9372067513310117429374),(599,1085495069048963247),(600,228702579777561),(601,138551887888453),(603,9372081016405639307359),(604,563009331076202532),(605,563009333223784489),(610,1044962120432009378),(613,12986944728738533318729),(619,29319919374779631517433860),(626,8458710629299623772347555316367366),(634,1531362425193857116),(636,1144052852273717341),(642,172797163499629148002887555412462980156377364968068223864510922756),(644,1139541563380555949),(653,2555821323262962247516906628186118),(655,139104932823227),(657,9335137992517120098464),(659,9187564039926101622920),(660,76775977109572174008533101),(661,139653010940122),(662,1121528814138876102),(663,40135865737241),(664,1148519072331514006),(667,1121500773437669529),(670,139104060137651),(672,918837140133372064),(676,918837140133249183),(677,6247289200000490015721344370606084),(684,8892402629447505420493),(691,27985289308),(693,13909989084435852542060),(695,8744815164409612288203),(706,113262516986030),(712,846779546229620895),(713,4612172460519766843466),(717,129758144356522),(723,1058449279075770522),(724,1148556457270567036),(727,307042983687456023623371980804),(730,68726725238804),(735,7010591510958326358163),(736,8781708629464334090410),(738,9187514479434512392217),(739,8043465014963946078263),(744,140203504623791),(748,132507192090782),(753,8264825944948106559543),(761,1013430876397707417),(762,17114685615),(763,9408920470160737566910),(764,5172640918833043056620468260036762),(765,1531355828123992156),(766,139104932790425),(770,3984802997685031608356),(771,67103463590368790980288686),(773,8670811988391068295322),(803,9298240005718076809326),(814,9371630605863219593272),(817,139104932954331),(818,1148550412104220859),(836,8781708644858772078762),(837,3449143),(838,12987016787982040137801),(839,216055242866692),(840,139104597156043),(841,218254266122244),(842,220453289377796),(843,14794631044877875544068),(844,15089787958356128956422),(845,113263121064099),(846,169328549068825),(847,1661881595122647120),(848,2891897),(849,3547445),(850,1139547610023387289),(853,3252489),(854,14315015698961427202052),(855,9298280541962477437052),(856,14610163604140780027908),(857,22818824212),(858,14942204997467551956996),(859,208915598770235),(860,14351918195407746891782),(861,9039976582034362949807),(862,14610172612439680614406),(863,210015244632155),(864,3514711),(865,186925366124549),(866,3137883),(867,3547417),(868,1585320401322893343),(869,8892375588606072864944),(870,22817767443),(871,106665178718370),(872,140202833862830),(873,3350807),(875,1080967277011370144),(876,8302030243598664433840),(877,68725651234841),(878,3514649),(879,3383643),(880,66526762287160),(881,3219739),(886,131406673731742),(888,188022796804115),(889,76473745668182069141520588),(890,3252519),(891,4464621033075992297528),(893,3449129),(894,3481897),(896,11031495253841127014404),(897,855786745484386458),(900,123159933067357),(902,139104932921497),(904,3416373),(905,3449141),(906,631422266081321473811066314926),(908,1080966173539803194),(909,140202833535150),(911,139104932864201),(913,3547447),(914,27717001295),(915,109963646271546),(916,3416379),(917,51176819446942989743657393788861595652),(918,3416411),(920,307032101584110996091390001156),(921,1085468677548400800),(922,193137688850243785514731831302),(925,3219787),(926,1135044010933035132),(927,1139543212782231701),(930,11364014073260701843510),(931,3449161),(932,3481929),(933,3514697),(934,1540284404982013977),(936,8892344074404938457248),(938,139100771770522),(940,208915598680141),(942,1008908579635978298),(943,3449173),(945,12482723877),(947,9335151503316069605562),(957,7969822190145161461783),(959,1720444884227645487),(963,8302034751047790485689),(964,3514721),(967,3416421),(968,3449189),(969,66526628053048),(971,1139541013624758459),(972,1121530463808970935),(973,50581561868308),(979,3481969),(980,1720444884227596335),(981,7158192473598747156537),(984,572023679236948024),(988,1121528813467713737),(989,846779546632339631),(992,75264524574546076341141640),(995,123709890977964),(997,138554371817629),(998,1058466322580046023),(999,130857655943341),(1006,68727060832329),(1007,1387177408666730537),(1009,8376949636931509723156708956700678),(1010,139104127639708),(1011,1071984270166974655),(1013,1071985916615409820),(1015,139103053766828),(1017,139104932995291),(1019,16980213949),(1021,139104396091548),(1025,1067481769648562348),(1027,132507057873052),(1029,139103322218668),(1031,186925366124612),(1033,9335151512109813530800),(1035,188025011822665),(1037,1139544862318100641),(1039,1071984270166646959),(1040,9298240007917838893258),(1041,1896067126343770137),(1045,1121520017173348505),(1047,140203773083706),(1049,563009331076202516),(1051,563012079788163113),(1055,1080994768224657582),(1057,981884784526180375),(1059,188022998654998),(1065,1638537),(1067,1062978719441445059),(1071,1103504516601798815),(1073,1121531012356432031),(1077,1657439569421647980),(1079,1085498367852232860),(1081,8302025745497803276447),(1083,596759038581902315398909116508),(1087,9335137999664952705249),(1091,9039890987802718232733),(1172,1720444884227989583),(1175,68726725247001),(1176,14462598659850004201478),(1177,23575750718057935685074948),(1179,123158724870213),(1180,1720444884026351671),(1182,3137657),(1183,9335137990317962649783),(1184,3383607),(1185,8892402629444485013660),(1186,22971214012267127004774404),(1189,213856219611140),(1191,14499483139698522718212),(1192,70725038481830168810995740),(1194,139104597401820),(1195,119860459299015),(1198,25703448596),(1199,1139544861915447452),(1201,51683221094468),(1202,139104597278907),(1203,51683221094420),(1204,1396149973103861785),(1205,3481957),(1206,846779546229530778),(1207,8486358059002946240662),(1208,123155503644693),(1209,945879890288338208386951086135),(1211,140203907596495),(1212,927843789497942074),(1214,8892402629997261234383),(1215,8892402629996522873008),(1219,1085496718316355754),(1220,1071985917487964323),(1221,100617260621977),(1222,1387177408666730532),(1223,180325209153541),(1224,1121530463808970968),(1225,66524480471060),(1227,3252551),(1228,14094375451032330166366),(1230,572017632124387390),(1231,4464364289959383040008),(1232,136905573990583),(1233,20669988869),(1234,27649843256),(1235,51683220971545),(1237,136905574121655),(1238,139104932921527),(1240,13909097259547165507620),(1242,22817611801),(1243,3383679),(1244,4686017981958144327735),(1246,3416405),(1247,8120926276),(1248,66526627954708),(1249,40135932846100),(1250,2924885),(1251,23958421524),(1252,3514709),(1254,25703686200),(1255,23891640325),(1256,27918278712),(1258,127008559980710),(1259,1720444883154198590),(1260,1117005968963780728),(1261,2785285),(1262,3416445),(1263,3121529),(1264,563016480049299512),(1265,140203907670206),(1266,20855593827941525949038596),(1267,210015244394575),(1268,458757),(1269,102816686727318),(1270,1720444884227965007),(1272,207266465431614),(1273,2801671),(1274,20855593796416328557445124),(1275,8120746006),(1276,572007736318287897),(1277,208915598811181),(1278,1139544852452007961),(1279,210015244378174),(1280,1004372544012664888),(1281,3449209),(1282,17114652847),(1283,136904768757913),(1284,572023680512278584),(1285,136355146809404),(1286,1139544862318403771),(1287,25233924137),(1288,106398090135934631783112725),(1289,14094897809208430420000),(1291,3088737),(1295,140203236507855),(1297,210015244525630),(1298,193520556793936),(1300,563000534983180324),(1303,230905831366748),(1306,1558298803558899738),(1307,12987016787982039982112),(1308,1414199006632304666),(1309,208915598811196),(1311,136905372803077),(1313,3383639),(1314,50581293269017),(1315,3449175),(1316,69826371108934),(1317,25301065820),(1318,230905831325788),(1319,140203907703006),(1323,1585320401323122720),(1325,3448953),(1326,69827109306430),(1327,25502392349),(1328,3407993),(1329,17114579131),(1330,991237),(1331,8120729620),(1332,9187564045975026213039),(1333,8120623109),(1334,210022760964190),(1336,1085491220154228889),(1337,17114579127),(1340,139104597278877),(1341,9187518994583979081924),(1343,14832672962),(1344,1062978718233223331),(1345,17114579143),(1346,66526762172438),(1347,162731479343121),(1349,1387205452991070228),(1350,1711563579859771433),(1352,136903694680243),(1353,33854018477700042127966214),(1354,140203907309743),(1355,572025880273756166),(1356,169328817545241),(1357,14094708658021329199135),(1358,572023680512303195),(1359,72543851211628798138712224),(1360,139104395952301),(1361,9408924958364316131486),(1362,22817767449),(1363,119860189937733),(1366,25233924121),(1368,16912449573),(1369,65288783480752204265234568),(1370,8781690619463535542434),(1371,139101912670395),(1372,17114710199),(1373,25300795465),(1374,22817570841),(1376,72846562326918766200946864),(1378,13691756731),(1379,1720563082667474975),(1380,169328549109780),(1381,208915598770273),(1382,140203236245679),(1383,13577312605488510935113),(1385,210015244632161),(1386,140203505017022),(1389,1044962120566325414),(1390,1044962120432017571),(1391,1071983718196240547),(1392,230905831325793),(1393,1040435979809480854),(1394,28253585428),(1395,1139547610426187960),(1396,207266465562718),(1397,17114579055),(1399,5050924173755662625936036380967048),(1401,227057674887247),(1402,22817767497),(1403,53332421509193),(1404,9335110951675620638893),(1405,17114316911),(1406,8120926233),(1409,188022797033497),(1410,9187577554572266651702),(1412,1071985917487956135),(1413,563016481123303480),(1414,4686036005156035477596),(1416,563000534983180329),(1417,563016481458847800),(1418,1053937981860438183),(1420,14093884491595489140783),(1421,208915598639163),(1422,544988887333142548),(1423,140203907670238),(1424,17114734767),(1425,195720318058537),(1426,195728975101993),(1427,860257355937202232),(1428,180325276262470),(1429,1477242806694649926),(1431,188022797246543),(1432,8117553791813754970268),(1433,188022796754963),(1434,1085496718383702087),(1435,17114710175),(1436,1657393389933281360),(1438,139104932921560),(1439,134154512982199),(1440,1693489813963620393),(1441,210015244181535),(1443,68727060791369),(1444,544987236656414742),(1445,131957302050973),(1447,11585127268431583174682),(1448,1769928398861287428),(1449,7010609527556127703207),(1450,28790456345),(1451,8892402627797768020144),(1452,1117027413937463531),(1454,123156108107928),(1455,1058450378654703779),(1456,70729171056983362311127194),(1457,1148547113099706558),(1458,563016481123041336),(1461,855787295844130979),(1462,1085495068377850032),(1463,1121523864054464665),(1464,186925366075412),(1466,1013414382380908701),(1467,208915598630972),(1469,188025011920966),(1470,1387159816547794973),(1471,1139543212849717450),(1472,8301890620464873996441),(1473,1720444883153903647),(1474,1396176911138742319),(1475,208915598680093),(1476,1121530463204745369),(1477,102816619372694),(1478,131953275011239),(1479,114912388505794),(1480,8154316667875466035357),(1482,14094897809208430526543),(1483,170428463505433),(1484,1062978720179642575),(1485,13577312605488510902349),(1486,139104932954299),(1487,1139544862318485692),(1488,1148550411634589886),(1489,210015244476478),(1491,136905372541081),(1492,1076489519061254295),(1493,1720444882952609847),(1494,131957099831405),(1495,1548453),(1496,13624737991),(1498,1085498367583789254),(1500,208915598770267),(1501,846779546229661850),(1502,1720444884227678255),(1504,1076458179221815459),(1505,1121530463137636536),(1506,188025011920918),(1507,139104060408012),(1508,1540282754305286169),(1509,2292152470062705267505270049783812),(1510,103366643867802),(1511,139653010899039),(1513,12214804537),(1514,1135030263882686522),(1515,169328750395421),(1517,107597165277088418942205956),(1518,216059269972043),(1519,22817767501),(1520,140203773345882),(1521,22817808461),(1523,140203907334319),(1525,873798943896707223),(1526,1121530463137759433),(1527,225328058917425861911772184580),(1528,186923487027225),(1529,169328549109785),(1530,1531274456075919364),(1531,337809559236263940),(1532,1121530463204597913),(1533,105015575634082),(1534,188180185373013794954013704196),(1535,856757873811462468080356179972),(1536,1032545359389986467116031819780),(1537,27985420380),(1538,285878490688016073626736040033316445072090396727754756),(1539,1121500773102272662),(1540,1121530462734835865),(1541,1121530463808970936),(1542,21103076649220553042591711637287256068),(1544,122608164405407),(1545,11437553315291949621270),(1547,1697910392141611088),(1549,1080992566851936337),(1550,1121506270793760822),(1551,732949361370965355011336642568),(1552,186925365960777),(1553,1013428677173092512),(1554,12987070831177568460873),(1555,1085498367919390893),(1556,8302039256296148287640),(1557,10200875029),(1559,871582328814331690534245572632),(1560,50580286636057),(1562,1387175209643384873),(1563,138552223965370),(1564,229251932823572),(1565,1085496718383702214),(1566,22817759309),(1569,139104060407995),(1570,140203907670199),(1573,8120664105),(1574,1387159817151774756),(1575,732932442866499698745286098952),(1578,169328750559261),(1579,1121523315305423032),(1580,128657893859421),(1581,22817767453),(1582,22817808413),(1583,210015244001311),(1584,1121530463137636505),(1586,231451224637476),(1587,195720318099492),(1588,1121530463137636535),(1589,186937646710804),(1590,1121523314298650777),(1591,66526627954707),(1593,169332106035256),(1595,20106541023113979576993762021455478788),(1596,14094708658021329199151),(1597,139653010636896),(1598,196271215050812),(1599,4612122919274463846432),(1600,12214804485),(1601,131953878622320),(1602,14020660531783250452540),(1603,1477234009393668104),(1604,66524211912724),(1605,23576857725378635946409988),(1606,8120508441),(1608,138551888117884),(1609,7600914343464887763102),(1611,1531363521484275804),(1612,66524211912729),(1613,1769944891669921796),(1614,10330428913095199105044),(1615,1139544861982818491),(1616,1585320401457225760),(1618,11437553315291949621273),(1619,12987016787982039982109),(1621,71334925378498971968291012),(1622,139104932921528),(1623,12618428731513885835358),(1624,208915598811195),(1625,9003083091689262858403),(1627,136904903041225),(1628,1144046261780742239),(1630,15436677272),(1631,1144052858850607199),(1633,130857588801702),(1634,230905965428798),(1635,8302025745497400500383),(1636,140203773444271),(1637,68727597391913),(1638,1058458075168858268),(1639,9187491958689677648008),(1641,129758144225455),(1643,138554573144173),(1645,1711436585461309485),(1647,169337474711588),(1649,195720653676585),(1651,118477608298061224646672390),(1652,8670811985641483829411),(1653,139653682036922),(1656,1013432526403297454),(1657,1135039059975987324),(1659,9187564039927376715936),(1661,1144052859924856956),(1662,1144050660901601400),(1664,131957100331135),(1665,1396182409099534358),(1666,837753097467387927),(1668,14832697541),(1672,139653010636926),(1673,837753101695270969),(1675,1058450378587398298),(1677,1062978718233223341),(1678,58492968678424516077076338711212523524),(1681,71939388288306286689861830),(1682,1085498367919390895),(1683,1148550411970019503),(1684,927842140230459543),(1685,1135039062526001245),(1686,9039945032097489870998),(1687,1085497268072218799),(1688,73752592550288592532357276),(1689,14094370921041806483550),(1690,195728774103108),(1691,572023680512303160),(1692,1414199006430838810),(1693,8892344074404938457247),(1695,69520245232862934485647510),(1696,1013431976714698909),(1697,140203907276975),(1698,138554170409053),(1700,8560262138234816569415),(1701,9187577554574817951929),(1702,14020606462192798892090),(1704,7969853728537095381128),(1705,76171182144862937220243660),(1706,11438035251579771617335),(1711,1531323939065397302),(1712,855786745887121574),(1714,139651399532613),(1715,1080978823360110792),(1717,9371846778647548403804),(1720,100065759141929),(1721,1148549312055459998),(1723,1540359730454585366),(1724,139104932946139),(1726,169328481959961),(1729,9371765728147973849148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2195386 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f4c16082b500c5 0xc644534063855e 0x196458d819505f2 0x1f143c284cd0a76) (w 0xc642df817e8657 0x1bb4341417f8eaa 0xd96539898b06b3 0x38c453830f02fd)) (q (w 0x296c19588b706ca 0x22b445584fd00ce 0xf1c0d081c682ff 0x19c5398683088a) (w 0x5fc13788a701c6 0x22b40a888b282ff 0x285c51b41c780c6 0x215c3d5432b8c72))) (q (q (w 0x1fbc3f2836596be 0x4c409b88b115f2 0x71c45b830f0eaa 0x2ec07188a704de) (w 0x2f4c157806702fe 0x19e03182c1111a 0x22e44568829152d 0x2f4c033893f116e)) (q (w 0x18c05d80e3114e 0x36c132853a82ff 0x1c943c486cd090e 0x1f243af8a47136e) (w 0x136432c87c50f7e 0x22dc283885d1052 0xb0415a82f9061e 0x2ec45c80e3114e)))) (q (q (q (w 0x22c20e3c063115a 0xd944584265900e 0x71c5e6813104ca 0x229c197806702fe) (w 0x18c05d8bd301c6 0x229c137832f0b7e 0x2f4c15780bb01c6 0x5fe03182c1111a)) (q (w 0x22ac5c580d7032d 0x2f4c160888d02fe 0x1c520bfc063115a 0x38c19d8a7317ce) (w 0xabc033817f114e 0x22031c06317a6 0x1882033c685067e 0x2db20bfc2570492))) (q (q (w 0x1fdc319864b06ba 0x65e31986670cd2 0x15a0e3c5c51131 0x1b2c56d857304ae) (w 0x11dc262405784f2 0x1312124c6cb0c62 0x924009863106ee 0xc6c4ce891a8493)) (q (w 0x107c5e7852b0326 0xe7456085c90bb6 0x9dc26280830722 0x924317805703a6) (w 0x19243258c610212 0x1a2c6aa8d5e80af 0x72433e87d30ebe 0xc6c2e485db179e))))) (q (q (q (q (w 0x189c1dd8bb48213 0x226a084c4990212 0x72645881c1148a 0x131c02b810906d5) (w 0x1fbc2d8880305b2 0x1fec0af81590b7a 0x192c1578649032e 0x3bc01a40578c66)) (q (w 0x18cc4d58056806b 0x3be2d8890a80af 0xe3a02bc19700ae 0x269c44d41098722) (w 0x302c5e782cd080a 0x200c3f784c70c66 0x74e0cb85b10b7a 0x242a124c3570c95))) (q (q (w 0x74e0cb85b103a6 0x18440e982490d05 0x15e0cb863300ae 0xe220e9c6d10d09) (w 0x15c53c42498382 0x15e31981970ff6 0x235c45882b71135 0x14bc44a4197918a)) (q (w 0x22fc132c8e11156 0x223c25088bc84ef 0x99c23d4279914a 0x1a0c2ea890a84cf) (w 0x242a1b2c0570afa 0x17844bb843d16fe 0x2c841b2833f0012 0x16521b2c0570afa)))) (q (q (q (w 0x293c59b83c7087a 0xac439543738baa 0x1b344f98c5d17c6 0x131c43a88d5115e) (w 0x242c13e895511fe 0x1c444de857d0c66 0x1c7451f87210d82 0xe0c472437780ae)) (q (w 0x147c263838f88f6 0x15f438e89bd06ee 0x7221bbc0570b06 0x186440982af059a) (w 0x147c5ce84c70b62 0x18920e4c0570c66 0xd840d0839d8bb2 0x2fc19682cd0216))) (q (q (w 0x15f4149879b01ae 0xbe402b858310a6 0x22ba196c633173e 0x244c18f832d0562) (w 0x235448586f30822 0x131c07783770c66 0x15f43f983650392 0x255448540ef80ae)) (q (w 0x18cc02b857d01de 0x3bc13e890a81df 0x3be02b857d0c66 0x24076833912dd) (w 0x1ccc08382aa8393 0x19f212bc25904ae 0x41c1b6831b0142 0x2fc57240a181ae)))))) (q (q (q (q (q (w 0xd5433e8aef0fa6 0x246c050896f0636 0x131c12b81c90bae 0x183c30a86690cce) (w 0x15f416488530b92 0x12643f98365179e 0x18cc4d080570b06 0x1bcc1a9897e8143)) (q (w 0x1fcc31986690cce 0x2bbc39f836e84af 0xb242c188530c66 0x1fec0d380570c32) (w 0x268402b85830932 0x34944b742ab8c66 0x199c37982570822 0x15c2be86330556))) (q (q (w 0xaae05082c90fe6 0x186434885951215 0x18cc1b4836d0fee 0xcb616480570afa) (w 0x16ec30c87f706dd 0xaac083832d04ae 0x15c2c184990142 0x28616486331342)) (q (w 0x18643fb881b06dd 0x13c43fb41078b76 0x19a433380a104af 0xb2402b8633020e) (w 0x41e2a885228143 0x15f405080ef1185 0x26d4446405780ae 0x23cc5f888fe8143)))) (q (q (q (w 0x2fc447a40ef9132 0x2a7a155c9011136 0xe2445141838306 0x86a196c90911fa) (w 0x168425d421b8b9a 0x249a1b2c4d10706 0x221bbc9211ad6 0x1a1450f81fd0692)) (q (w 0x170c118866a83fb 0x198c02b8633081a 0x22c11980648463 0x21cc07183f080cb) (w 0x1941d880090722 0x75410681bb0396 0x104c18a8baf1356 0x11cc041866b0fee))) (q (q (w 0x198c5a58b310c62 0x18cc11880bb0006 0x8b2032c057004a 0x1d9c614851d1782) (w 0x1604675863108e6 0x18c4239808300ca 0x2d2c3358b31175e 0xc31982310cc6)) (q (w 0x19602b80250176 0x19ac3fb86911a61 0xc31986631696 0x19423a80570176) (w 0x2ec0018cea80cb 0x18cc03282a10377 0x19427481ba80cb 0x6ee63e856880cb))))) (q (q (q (q (w 0x247c48184cd1805 0xcd41b441d591ee 0x5c51488d905f2 0x65445982b10382) (w 0x231c0ea87830a76 0x23dc26684fd0ca2 0x5e48182cd0176 0x5c19d8ad51229)) (q (w 0x214c38d8ab2802f 0x6b42c08a05024a 0x75624982cd140e 0x6d455a4017802e) (w 0x17942fa82a30b3a 0x17bc1a68c92841b 0x8b619d86830ada 0x12141c8820d1229))) (q (q (w 0x1b7c25183d7045a 0x132420b875b1486 0x32b4253890309fa 0x247c1668a0503aa) (w 0x5e05d88f7002e 0xe441eb8b090af5 0x19f424284a30b92 0x1d6c4db8a430dbe)) (q (w 0x35e426388f70bf6 0x236418f891512aa 0x2714591422d8c66 0x167c26385fb0463) (w 0xe0c3198b9d12ca 0x2b9c490822d11d2 0x129c2498cb91166 0x10e2116c017059a)))) (q (q (q (w 0x1e0c0a48b4301b6 0x26f43af89b70e4a 0x203c1d8c5070eb6 0x247c42489031a56) (w 0x11bc05f89c28777 0x22cc42982b107e3 0x31b447483830776 0x248407b82cd045a)) (q (w 0x2f6a116c8c7002e 0x121425184a50152 0x290c36f896b090e 0x23dc23d875b0ec2) (w 0x24544aa8d79098e 0xe0c424880d0382 0x5c3528cb911d2 0xb2c63686331166))) (q (q (w 0x1b2412140a9845a 0x19e406d8c250cb2 0x1d7c4db87830f8a 0x1364407875b137a) (w 0x221c47b42438a0e 0x34c17c824d107e 0x2ea41438a8b178a 0x44c05f80d701d6)) (q (w 0x2a444c581ad08de 0x1a8c3ad8a4310a6 0x70424989150eca 0x90c4818c091166) (w 0x23a41c180a9123e 0x5c490828b18da 0x8b4165880d10fa 0x23dc0018c8281d7))))))) (q (q (q (q (q (q (w 0x247c075847b09a2 0x31b447483830152 0x5c490822d0596 0x262c22282de8007) (w 0x18b415286850d06 0x5e166864d0676 0x2432054c0bb11ed 0xc045fe40038006)) (q (w 0x196416984cb0a76 0x277452187890292 0x1ebc3d687b71406 0x2ff2075c4cd09fa) (w 0x26dc06d422d843e 0x19ea07cc7ad01f2 0x56a126c325170a 0x2a465c415b8f9e))) (q (q (w 0xd9a054c53509fa 0x1e418787bb048a 0x179c05b43bb865e 0x9d436743f98012) (w 0xaf4065805a880b 0x103646f88a31172 0x2422208c4d91549 0x140444a441789f2)) (q (w 0x17b43684439912e 0x442239c6850d06 0xca088c0bf01ae 0x1a0434285eb067e) (w 0x13444fc44758bea 0x225c21c8c2e894f 0xc44e44399126 0x10e621c88a28977)))) (q (q (q (w 0x132e47d84fd120d 0x1c6a14bc513052d 0xdfc4df44db8ba2 0x3c09d44cf899e) (w 0x3ce00880f2801f 0x34a09dc0110275 0x9cc04140118022 0x2d605a808281a7)) (q (w 0x20a09bc1370105 0x4cc04140cf819e 0x49e09380828267 0x34a041c12d0105) (w 0x35e403240d384e2 0x9c605d8be0825b 0x21ba139c26f0c15 0x4cc09c44f98ba6))) (q (q (w 0x56e2f2815a8273 0x11ea289c9db17e9 0x1d8c1c043a98752 0x1fd4432854a8aa3) (w 0x1ebc388878f19c6 0x18cc46d82bf0c76 0x6f22dfc8dd0ec6 0x170e4a589e50432)) (q (w 0x3142df8b2318ce 0x338c1428d7d029a 0x1ed43c787110dfa 0x20c431d85510f5e) (w 0xafc3b187f510ca 0x154646e863311b6 0x2bd436684fd1801 0x234426d88d30992))))) (q (q (q (q (w 0x26f445d87f50176 0x1ebc46b87ad1486 0x2fca2dfc2bf0c76 0x36c67345c5857e) (w 0x31434789291446 0x237c5648507027e 0x219441882bf0b7e 0x26dc3d787110fea)) (q (w 0x236c31c87ad1486 0x31414245bf8c66 0x17ee2b28a668bc3 0x237446985bf114d) (w 0x16bc10f8c728b7f 0xa12305c2bf1646 0x170c140460f857e 0x182c1c1860f0196))) (q (q (w 0x1e3c3fa88651062 0x1c442f087b50dfa 0x317415f863f0f5e 0x18fc3d789bd17c6) (w 0x16fc4538763057e 0x234c46e863311b6 0x16fc31b84508b7f 0x143462f853a88a3)) (q (w 0x66e62f819a8a1b 0x1d6c1648a43195d 0x170e283862d154a 0x203c190814913c9) (w 0x291c4de89dd0d9a 0xa9c06b813f0ed2 0xc6c2e188910596 0x219441885071446)))) (q (q (q (w 0x22ec46f862d0fea 0x114446d8bd511a6 0x1bb22e1c5bf0ca2 0x29cc19d868310c6) (w 0x114446d88bb0b86 0x2e9c38c8aca8b87 0x203c4488383119e 0x1f443af89dd154a)) (q (w 0x236c5ea85c30fa6 0x234c2df865108a2 0x281c2be88d488a3 0x235463688ce8b7f) (w 0x16fc46c85c3968e 0x237422888bb0596 0x17439345bf8c66 0x1d7c3e28d4d0592))) (q (q (w 0x22ec2df8891154a 0x16fe31988dd08a2 0x1554257818512f1 0x123c2348cf70736) (w 0x15f402187270a4e 0xb2c249864e8c1f 0x131c228857d0c1e 0x237426888d1004a)) (q (w 0x2ba308c8bb0c66 0x214c08a855f1ace 0x20ac63681ad0a3a 0x2be012862b0926) (w 0x2bc393848f18ad 0x234401286110592 0x22ec2df84c709a2 0x45631988dd08a2)))))) (q (q (q (q (q (w 0x13843c984010ca9 0x16fe31e87af13ba 0x322308c1d70069 0x41435c40c989c6) (w 0xaec64e819d0dd2 0x145c28c850716a2 0x1b743d68941150a 0xaec064863d0f6e)) (q (w 0x22443fa88651062 0x24c2064cd0511b6 0x26dc4a080c918f2 0x2a143d685190a2e) (w 0x341443288310c7a 0x237446d88910576 0x48403b83d88193 0x1de25284a30852))) (q (q (w 0x6762d281bf18cd 0x326a15dc9b71685 0x25e2214c8310fea 0x18563688a1f024a) (w 0x18660d682c706d9 0x2a2fec4950bf9 0x1ee27e84d100f6 0x2342317c7631af9)) (q (w 0x145c4f64649825a 0x290c5a182ec8cc7 0x1c3c18289b71282 0x1c643b18d7d1066) (w 0x32c3078115055e 0x281c44880610c9e 0x138446880bb11be 0x2cf446e84d109c6)))) (q (q (q (w 0x1fd44328831091e 0x1c9a307c4c711aa 0x183e469860f140e 0x2bc0c784370a65) (w 0x754089855f0c9a 0x124c41581ad059a 0x16044298727015f 0x131c46a860f0afa)) (q (w 0x19245ea41d591a6 0x7560ea85350992 0x14ce3e4878904c5 0x2c7a307c5810ae9) (w 0x237c41789e30fce 0xb3432581150762 0x7544188383101e 0x15c46e88d50afa))) (q (q (w 0x1c9c24988d301ee 0x18bc45d4649919e 0x2a943b286a31356 0x125444888d50afa) (w 0x237a317c64903aa 0x13ec283831b0d0a 0x45426b82b312d2 0x2a943ad89410c5e)) (q (w 0x123c24a88d31122 0x7543fa88650c92 0x35f45aa87168c5f 0xb3416488911176) (w 0x15f40ea864f0ec6 0x170a317c62f11aa 0x18bc46c82cd03aa 0x170c38688dc8b87))))) (q (q (q (q (w 0x1af40f081ce8b87 0x3fc08080c71afa 0x1b1c3518295020a 0x1d6c3b289411486) (w 0x20c406582b3154a 0x224468281d510ca 0x141c46f40c78b86 0x75434684fb08ea)) (q (w 0x235c4de8783119e 0x31c31788d90b02 0x154413e410191aa 0x4044698b4711ba) (w 0x23640ea847b11ae 0x233c1c188a70c5e 0x31e46a80c70b02 0x11ec4de878304c5))) (q (q (w 0x1c9a080c38308aa 0x41606388bb1812 0x235a0e7c2c90c9d 0x31c45d88d50102) (w 0x31c08a81048103 0x41408088d2820b 0x233c31788d903aa 0x2c12040c08111be)) (q (w 0x23540408581018e 0x3262040c0c7022a 0x224404088db1a26 0x4060408634818f) (w 0x2da063c0c7114d 0x41623484af083e 0xfe408ac337035d 0x18b4063898b058e)))) (q (q (q (w 0x8a063c8d71176 0x179446885730722 0x281430a41d58176 0x290c0ea88d683c3) (w 0x20446d86390f5a 0x24c20eac1e111a6 0x2c0c21486eb058a 0x20c415a8c5d150a)) (q (w 0xaec52189bd10ca 0x236c28389b71632 0x1eb43db87890102 0x20446d86390f5e) (w 0x5520f0c8df11a6 0x29b45da41558102 0x26dc52184850722 0x78446c81550f5a))) (q (q (w 0x237c06388d30a0e 0x174c43f41e183aa 0xa5604088d716b2 0x3242f984c71805) (w 0xa5446e84690102 0x7840ea88df018e 0x11ec36689f48193 0x159462641d588fa)) (q (w 0x19442a888a683c3 0x31c06488d90202 0xad446d40c98f5e 0x32431d42958102) (w 0x31c14a808111b6 0x2ea462740c791aa 0xbf4087803b077e 0xb1c4c58491035a)))))))) (q (q (q (q (q (q (q (w 0x19442a888bb08a2 0x18d446b8891017e 0x1d8c15f85c51592 0x229c316808111b6) (w 0x31c46a857f11b2 0x1ed437e87af0e22 0xe2c06f403b82aa 0x2782063c5d3028a)) (q (w 0x32615a830716fa 0x1eba087c2b51535 0xe0c066815507a6 0x297a0aac03b119e) (w 0xfa14ac63913be 0x100c1fe868f1646 0x169430588a6807f 0x1c4432881c30ad2))) (q (q (w 0xf1453380c5007e 0x1e3c3da8749137e 0x4041c186390f5e 0x233c04088db02aa) (w 0x20c443287f50076 0x299c062803f128a 0x1e3c3a489bf078a 0xe0c31c87af0f6a)) (q (w 0x20c401d88cf02aa 0x20446d87f510ca 0x28c0e185688077 0x61c09d41018d5a) (w 0x61c00740b38166 0x176c06c400f8166 0x15fc22f861e8167 0x187c21b8b1e8277)))) (q (q (q (w 0x1b4434341558bb6 0xbf615e88b0858b 0xce400443bf9136 0x10d40044337866e) (w 0x107c30f881f0ae6 0x15f4605862d1316 0xafc46289171216 0xabc66b859f0562)) (q (w 0x2b1a1dfc8b1077e 0x12443a843c58a32 0x1a0c3768a7287a7 0x1a43e38d4087fb) (w 0x11466558c270853 0x147461383dd0851 0x25421eec4611a46 0x202420744298b5a))) (q (q (w 0x280c5d685ff0b5a 0x1eb44db867501b6 0x3ec0cd440f8c7a 0x16b434b8c870dde) (w 0x284c1c988090916 0x1ed43a484df081e 0x80c3d689b71486 0x18f420187b70f12)) (q (w 0x2e5420740fb8886 0x26dc3c4820301f6 0x240431e87ad0f6e 0x1a845ca40fb8886) (w 0x10a452d81488337 0x66c3508c250d92 0x110c480867901b6 0x9a4310419b927a))))) (q (q (q (q (w 0x2e82101c41f0012 0x25f4101440f867e 0x38c040448b883e 0x2ec2a8c0bd09bf) (w 0x170e2688c028acb 0x171629a80bb01c5 0x171447a84cd1621 0x19441df88b105fe)) (q (w 0x101c24e85568b8b 0x331c1bc80ed0302 0x1c0c0fd87c715c6 0x220fdc26f026a) (w 0x107c2bc81d90276 0x7665d6857f0b3e 0x18a41148ac503e5 0x5c41c38369070a))) (q (q (w 0x7ce2bf852708d2 0x18f447a8565122d 0x7cc2218ae904ba 0x17242ed829f1236) (w 0xd402185730aee 0x3b40c0818d031e 0x15fc2cf8add03b2 0x35c32883bf175a)) (q (w 0x80c30882a48303 0x63619b80d30592 0x2e8448d84431691 0x76606b8bad07ce) (w 0x246c3e3825d11e9 0x18a45d085c904d6 0x6940c7861f0ab6 0x245c0ec848b08d2)))) (q (q (q (w 0x15fc2cf8337031a 0x35c32883bf175a 0x6041cc839b0722 0x123c0f687c08303) (w 0x2c9c156418d88d2 0x17242ed85711236 0x60432883bf175a 0x167c0c689170c3e)) (q (w 0x11a402180d30afe 0xefc370418d975a 0x76627d83910ca2 0x1f040c28c230719) (w 0x245c534848f0012 0x167c234818d03b2 0x246a0c2c043175a 0x1d6c5218b7b0166))) (q (q (w 0x2eb405e841111ea 0x63648085c50102 0x2ec48d84430dc1 0x1eb4521802311ea) (w 0x24040c689170c82 0x19441df889b030a 0x31b20c2c39111ce 0xcdc153418d8596)) (q (w 0x76616380d30302 0x19020c2c8e7030a 0xd0c09c41ed885a 0x4e65d6857f15ba) (w 0x149c31785c51201 0x1f7c46b41f3975a 0x22c455687af0e22 0x7cc48b8651077e)))))) (q (q (q (q (q (w 0x764021889b0272 0x107c04e80088273 0x239c2bf81850272 0xdf455e409d975a) (w 0x26dc569890102e2 0x10c3d787ad137a 0x17241df80f70c82 0x15cc2ed891b122e)) (q (w 0x19445d683990afe 0x1e4c2638d3a8273 0x11a424883cb06fa 0x2eb41cc857f077e) (w 0x226c69b89010ca2 0x23c1df89170272 0x15cc2ed891b0b92 0x19445d683990afe))) (q (q (w 0x149c0c680428273 0x9bc1a18c0682e3 0x4e40b880e30102 0xe642b9808f0bb6) (w 0x6045d6857f013a 0x177409d408f91ce 0x2eb42cf88e7011e 0x22c4250889a811f)) (q (w 0x235c02288b0813b 0xc6c47a84fb03f6 0x19dc35f86751202 0x18e43d689b715a6) (w 0x172404783a7122e 0x246c20f85df0bba 0x17a022cbad0bb6 0x15f43288a07077e)))) (q (q (q (w 0x68c0894139975a 0x27407684930596 0x107c04783a710a6 0x300a022cbad008a) (w 0x2b4c3e8890109b2 0x176c48d85c91202 0x10a2022c045175a 0x11455c409d81b6)) (q (w 0x606268896682e3 0x26dc0c2c1c10471 0x18ec3da87ad0dfa 0x4e44c58498831b) (w 0x18b42b984350012 0xb244d5861f0c9e 0xe9c5d6859f0afa 0x245a022c045011e))) (q (q (w 0x246c11a8045031a 0x19441df88b102e2 0x205c14a84288273 0x16ac31d87ad1486) (w 0x23c1df81711236 0x452047c1390ca2 0xb244d580450c5a 0xf12022cbad0afa)) (q (w 0x23c3d689b71486 0xefc02289170c76 0x11632881711236 0x18ec3d787110191) (w 0x235c0d68540811f 0x2eac50484251136 0x26dc3da874904d2 0x145c5d6863b0f5a))))) (q (q (q (q (w 0x34bc233808f0852 0x16ac2cf80fb1686 0x239c4588045118a 0x1eb44db82350afe) (w 0x19445d683bf0c76 0x28242d68504811f 0x1bc039850b131e 0x26dc3da87491406)) (q (w 0x18ec3db87890f5a 0x3ee422822e80e7 0x133408acc170c75 0x1c4463941399202) (w 0xdac17c863f0f5e 0x13ec22481390a9a 0x2ec5d08d2711ea 0x9a432883bf0b3e))) (q (q (w 0x23c48d4139975a 0x11c07d408f8272 0x25044ff8a9b0852 0x246c31d87ad136e) (w 0x8d4047831b067a 0x11446285ab0bfe 0x23e3288bad077e 0xa4c329817b0949)) (q (w 0x1ca4396894105ae 0x18ec08e87af0f5a 0x5a41a780bb11ea 0x47646b831b118a) (w 0x10744a883030235 0x2ec19f88f50012 0x46e2d6831b0b56 0x73408d822f1235)))) (q (q (q (w 0x211443c811d0522 0x11446285ff11ae 0x25044db87af0e52 0xefc047863b0f5a) (w 0xc6c5d688b10ca2 0x1145a188c48237 0x21e463c80fa823b 0x250402288c50bfe)) (q (w 0x2cc48d831b023a 0x18ec3d689b70236 0x3ee5d68651077e 0x11841ee843b08a1) (w 0x47628888f48237 0x13544f081430949 0x19e419384290273 0xb1448d811d01b6))) (q (q (w 0x1cb402288c50b56 0x18ec3d689b70f5e 0x23d407d83bf011e 0x2eb42ee841d0ca2) (w 0x16ac5c1809c823b 0x2c0c40480ea813b 0x246c05988d701d7 0x1144628149013a)) (q (w 0x1eb452189b71406 0x23d42668095083a 0x239c31d87b70f12 0x19445d683bf0afe) (w 0x246a04ac11d1202 0x25427d85011742 0x3ec5d6811d1202 0x324214409591ea))))))) (q (q (q (q (q (q (w 0x2e8448d851518f2 0x11446285ab09f6 0x25044db87af0e22 0x2eb41df863b0f5a) (w 0x5a432888f501f6 0x27604780950012 0x10a44f3842f1651 0x16ac06d8a090272)) (q (w 0x1ed43a487af0e5a 0x239c31d87ad136e 0x23d45d683bf0afe 0x25400481690ca2) (w 0x3aa04ac09d011e 0xb1446b890107ea 0x25448d85db0166 0x11446288f5013a))) (q (q (w 0x1edc3c487ad1486 0x15fc473808f0c76 0x3ec5d68651077e 0xdd46788606812b) (w 0x1cc202857b1202 0xbe421482f116a6 0x22c09a8a0b060e 0x31e407d86370b56)) (q (w 0xc9c50485c91282 0x26dc5d588d70cf2 0x239c047863b0f5a 0x2eb445883bf0afe) (w 0x2ec48d8045118a 0x2a4a039c0950ca2 0x21e40398009083a 0x250463c85ff108a)))) (q (q (q (w 0x26dc33c83271412 0xefc047863b0f5a 0x25405d891b175a 0x1ce3288045118a) (w 0x282c18385170851 0x31e431b85ab02d2 0x250404a80bb1236 0xefc31d87ad136e)) (q (w 0x1cc3288045118a 0x2408d8442813b 0x1cc27d809d083e 0x25405d810d1236) (w 0x1ce5d6859f011e 0x10bc5e485ad1809 0x36c01783f50852 0x290c15d87890292))) (q (q (w 0x1edc50189b71282 0x34dc535863d0f5a 0x246c48085ab0886 0x23e02288c5056a) (w 0x167c5d680730916 0x4ec47340958176 0x3260aa8202813b 0x1e1450183bf0c79)) (q (w 0x9a4311844900fe 0x32448d809511ea 0x1cc24589010ca2 0x3ae5d6841f0b3e) (w 0x3ac004819b0139 0x23d426680c91236 0x107c2458901012a 0x2560398bad0b3e))))) (q (q (q (q (w 0x23e3388535011d 0x13341df84490229 0x103c47a861f09f6 0x1944047891b0176) (w 0x2540398bad0b3e 0x276292840e811f 0x235c562812916c1 0x31e4117831b063e)) (q (w 0x26dc4a0809d1236 0x211443c863b0f5a 0xefc233826b00d2 0x23c480861f0c42) (w 0x23145d685ff0b3e 0x2240398651008a 0x1522047c09502d2 0x2760d2861708ce))) (q (q (w 0x2dc428a814d0851 0x9ac32c87c711ea 0x2742ad8629098e 0x19dc46b84fb064a) (w 0x27744db89390cea 0x167c3d787ad137a 0x2eb42e481690b56 0x11446284ab034a)) (q (w 0x176c48d809500e6 0x10a2039cbad011e 0x19dc2858325170e 0x1eb44ee89b70cea) (w 0x18e40b485ab0f5e 0x172404a8045118a 0x2eb404785db1236 0x1a02039c0731202)))) (q (q (q (w 0x188407a808f8da2 0x1cc48b857d0b3e 0x10dc3324095975a 0x1714317409d83fa) (w 0x187c04a8901013a 0x1cc48b857d0b3e 0x112c4624095975a 0x226a04ec2ff008a)) (q (w 0x1714480809d140e 0x231404a891b063e 0x1cc48b857d008a 0x15f4503409d975a) (w 0x3260398917175a 0x1a8c075c5630d39 0xacc0658b710eca 0x2f447a80c91136))) (q (q (w 0x2740408045118a 0x1d32064c073122e 0x231403f8785148e 0x2f447a407f808a) (w 0x2404039891700fe 0x239a03fc91b1136 0x1cc48b849515ee 0x1fc2b288f507a2)) (q (w 0x27404080c91202 0x15f42cf861f0892 0x2545d68073122e 0x159c3e886be80ff) (w 0x246c2e48a070832 0x15f447a807f0bb6 0x19440398917175a 0x1344241869c812b)))))) (q (q (q (q (q (w 0x11446282b30196 0x1afa04ec7130ebe 0x25444d809d0fa6 0x176c48d85c911ea) (w 0x20204acbad00fe 0x1cc48b8939017a 0x1fc2ed891b0b92 0x25402288c5175a)) (q (w 0xefc5f988b0808b 0x194402287d30e26 0x226c5038564808b 0x245c2be8095008a) (w 0x1164858bad00e6 0x1ce54a86d114c5 0x252a03fc32f1ac1 0x2563af847f0186))) (q (q (w 0x74a04ec0510101 0x278c48540c3959a 0x30c239890a8193 0x22c415e811e81f7) (w 0x2af2086c8f51136 0x230c1c184b1137a 0x123c24988e51132 0x3ec19d80fb0636)) (q (w 0xcfc50f8008822b 0x3ee07d833d0da2 0xe0c4544115822a 0x2436889768237) (w 0x1b4208ec33d067e 0x1b4209cc6810696 0x1a0c09dc681067a 0x13dc20a83cc8293)))) (q (q (q (w 0x155422781ab0086 0x964004845d0746 0x18cc34281251506 0x11620aac1150176) (w 0x2fb4342878708ba 0x11d40aa864d014a 0x202052c149022a 0x55617c82ff05de)) (q (w 0x1b442f685f11215 0x60a052c149014a 0x4746b981718116 0x52408a868504b2) (w 0x3324368411d814a 0x2208ec149023a 0x17bc06186d102e2 0x45408e85db0be2))) (q (q (w 0x2842052c0a50292 0x145450440c389fa 0x136452241158b96 0x31c2e98596823b) (w 0x5ee31989a082e3 0x3c201bc633006d 0x246448a88f509a2 0x14cc32a4183996e)) (q (w 0x306c62c80bb1236 0x246465b8cd70a6a 0x1464662418d8306 0x336c35c8095181a) (w 0x674356419b8586 0x66c3e28791012a 0xe0c5a384e109c6 0x22c443c8809108a))))) (q (q (q (q (w 0x20447380bb1236 0x131c0574095817a 0x2f404a889b01e2 0x17342e5818d1202) (w 0x214c48a89191236 0x242c0c180bb196e 0x172455c891a812b 0x2ad423b8cb281e3)) (q (w 0x23403284410c66 0x1a0407880a5078e 0x25448d85c9166e 0x124c1e140f19216) (w 0x2e74187864d1696 0x2540328633059a 0x22c447384a11136 0x3c204ac90b0b02))) (q (q (w 0x89a04ac0951a02 0x131c28f40f1865e 0x231428889f9032e 0x32b44d582cd1136) (w 0x19447a8633012a 0x60e1c88b7a80cb 0x14ec300882315c1 0x2b2a0c6c50704c6)) (q (w 0x6343c189dd19ae 0x14d403289191a8a 0x123c02f418d9136 0x240444d88b1057a) (w 0x1c4c6be405f831a 0x231432a81c10f8a 0x17c32782c919ae 0x226c0328919012a)))) (q (q (q (w 0xbf402d405f9162 0x23d405e808119ae 0x2464065805f09a2 0x240202fc89b00ca) (w 0x15cc1c8829b140e 0x242c04a85c919ae 0x17e02f80651232 0x1963ad8a431789)) (q (w 0x1a0202fc05f1229 0x246c0c6c6830fce 0x242c02f80950b92 0x65e6a5864a812b) (w 0x214a0cdcaf711f9 0x5842af846f0792 0x30dc114806902ca 0xb340d6836d06d2))) (q (q (w 0x29fc69d4161940e 0x10c082839907aa 0x123c2348ba703ee 0x272464b41058b02) (w 0x228c6be84d10e2e 0x2f450381c111fa 0x160459e89271172 0x146a0b2c8cd091e)) (q (w 0x5f418e8a4301fe 0x112c38780e109a2 0x2634451865d1b06 0xac40408a0705fe) (w 0x222442a88cd02ca 0x160459e89270a6a 0x73c45c81c1091e 0x3fe489848f0b02))))))))) (q (q (q (q (q (q (q (q (w 0x2d1a0b2c1a50a91 0x23bc05e88fd09a2 0x214c05741d381fe 0x131c26888fd004a) (w 0x3fc47781d3168e 0x16840e9840d0bfe 0x74c223892683a7 0x3fc25641d39236)) (q (w 0x74c49089130afa 0x66e096819a81ff 0x11540cd841706ed 0x66e47789091242) (w 0x105c23885291499 0x66c02b8913124e 0x23f20cdc46301fe 0x20dc04080bd00f6))) (q (q (w 0xaf407f8909124e 0xcb20e9c9211172 0x70407f81d3025a 0x74e45c88a3057a) (w 0x74c02b811d124d 0x3fc48488a3057a 0x1da08ec8b90382 0x23f45e786e50e9e)) (q (w 0x38c68880bd0d26 0x338c62e86cd08fa 0x1efc3c8875f0dbe 0x105c2d086550f8a) (w 0x2e9c2fe8921124e 0x242440c8855023a 0x3fe0cd88b901fe 0xdf429c8d490909)))) (q (q (q (w 0x129c463411d88f6 0x25720cdc4bb11ee 0x29c34741d38832 0x24c439d83f70902) (w 0x19e406d85cb02ea 0x26dc3e2875f0cea 0x12942d086550f7e 0x17e02f864683b3)) (q (w 0x13e455804f11a1 0x6be0d78d29054d 0x1cc410c894b0379 0x1e5c33541f3857e) (w 0x15ac1e041fb8cce 0x7f649089270b42 0xa9a101cc5d13c9 0x13fc29c422f81a6))) (q (q (w 0x292c5074235889a 0x22e415f8924853f 0x2fac11742c581fe 0x26fa008c0d50022) (w 0x1ebc4de86cd0406 0x1f8434940d58c72 0x40c69c4203903a 0x80c37287050246)) (q (w 0x1b403580470e52 0xa1a101c9dd0d6e 0x1c4410180c50ac6 0xbfc26889dd0d6e) (w 0x23a101c9dd1636 0x23e09285d90bea 0x1c02092c9dd1961 0x158c5f781f517ae))))) (q (q (q (q (w 0x80c394871105fe 0x23ca117c5ab0b5a 0xb5e4ee82ff16ee 0xbf632884191635) (w 0xbfc44a8a991155 0x15f465888f68607 0x1c444ee8303140e 0x15f465880028607)) (q (w 0x8bc32d431d940e 0xbfc406884909a2 0x15644ab422f93ba 0x174c61d80c70b3a) (w 0x32c4117857d021a 0xb5c181831d05a2 0x1f7c615410d93ba 0xbf2117c2ff0506))) (q (q (w 0x8ba086c9dd021a 0x22ca117c2af059a 0xb5e2be84bb1532 0x9fe54c827f1151) (w 0x193c24789bd0196 0x1c4411782ff05ae 0x2c8c06282dc85fb 0x2234610847f09c6)) (q (w 0x2094014889308f6 0x193c24782fd0fd2 0x8bc65882d7140e 0x27744de878f05fe) (w 0x43401282030e22 0x32142cf8170845f 0xbfc32882d10d6e 0x277465882d7045e)))) (q (q (q (w 0xbfc388810d004a 0x19446958b1a821b 0x27741178cb1021a 0x1d603a8122821b) (w 0x35c445282b31119 0x23404483ac845f 0xace1b5826d0156 0x1a0c0a385eb07cd)) (q (w 0x3d434d81da828f 0x15d42b9846108d2 0x1ada07ac61f0c42 0x40a16bc9dd0ac6) (w 0x5d416a8a3900ea 0x1adc39480c50246 0x7d426889dd14be 0x1a5c35a86e70e0e))) (q (q (w 0x6c10187290642 0x19640a786b70806 0xbfc14389dd05fe 0xe7203ac2d70e22) (w 0x94a081c1a50aa6 0x48e31d87b50dfa 0x94c37f874b0539 0x48c440858110d2)) (q (w 0x1d1c14e886882eb 0x21f42d0860d0f4a 0x25c04c857d0b02 0x7d415f888083eb) (w 0x21b20fac88502ea 0x7d404c812d15ee 0x94e2c0886910e2 0x94a0bac2bf02e9)))))) (q (q (q (q (q (w 0x7d40ba8881088e 0x48e15f812282eb 0x564316896d018d 0x1fdc0348b9f0cda) (w 0x91c21984070012 0x1654310861f0716 0x31e2e985b10b2e 0x21620fac1cb0289)) (q (w 0xb34438886d0492 0x32b4223812d055e 0x48e0ba81231102 0x7a2124c1750289) (w 0x94e0e080970126 0x165c40381310add 0x80c43282f5130e 0x9240e582530df2))) (q (q (w 0x5d42e98123110a 0x219403a86f88493 0xdd40e5840504a6 0x221461d8145130e) (w 0x1faa14ec1750246 0x1be41018865061a 0xb540fa825285ab 0x22140ba829d0492)) (q (w 0x21b20fac5d30246 0x283c44080bd16ee 0x1bf43da86f913ba 0xbe40a281cb04a6) (w 0x37c0ba8123110a 0x7d41128175028a 0x55e0ab800e844b 0x220405e82c913d6)))) (q (q (q (w 0x1ed41978bcd141e 0x1be410188650dfa 0x5d40a281cb04a6 0x6d40ed8123110a) (w 0x7d40ba814500b2 0xcdc6b041f5844a 0xac40e58861007a 0x2a1c0f48865055e)) (q (w 0x1e943d186fb0406 0x7040ba80970126 0x16843068123110a 0x25c04c81f510fa) (w 0x254201ec123110a 0x12c036804700d6 0x77c01e804900de 0x12403780470096))) (q (q (w 0x274201ec06b00da 0x20c034404780ea 0xf601e885c8093 0x258a025c4e117bd) (w 0x1ae20c84cb0966 0x1e14346800b11c1 0x1da4523893713ba 0x632036c48512c6)) (q (w 0x1da4242406f8bca 0x24e5a388928107 0x19636680e500c9 0x95204bc57f018d) (w 0xc5406f83e307be 0x16542cb830f0fee 0x26604b85d30b62 0x2fac6138b8b01bd))))) (q (q (q (q (w 0x262c4ec83e90866 0x6d4127889f03b6 0x23ac4ab857b0942 0x15c04b88b50b2e) (w 0x19b420586690c5a 0x16c42e985950132 0x13a42358c26818f 0x102c0638b990fde)) (q (w 0x174c2ca80990cda 0x15c48785b1012e 0x4a41f18068812f 0x26610381ff0266) (w 0x31e2428c390ed1 0x26dc39280db1265 0xf4521848701ca 0x50e0a18c8a8247))) (q (q (w 0x1d0c0baca4313e5 0xac01883830766 0x14ec1fd822c83bf 0xa6c20882630cb2) (w 0xc442884d9101e 0x1e043df80710fb2 0x1d6c62e88550a0e 0xabc0174071807a)) (q (w 0x1c8c0388cad135a 0x160401884850ede 0x141c42081df106a 0x31b2017c83d10aa) (w 0x2fc44128031859a 0x20f401780bb1072 0x1d6c42081df106a 0x20946b881f0805f)))) (q (q (q (w 0x123c5038829039e 0xac01686d5005e 0x21040ef88350b02 0xbac426402b82ea) (w 0x6b41e9402b8056 0xdbc11586d6805b 0x1efc36f81d8805f 0x13442d0825f0caa)) (q (w 0x912038c03d0056 0x63c2ae4175848e 0x124c089864f0c26 0xf435641a38346) (w 0x77e01e894e83b3 0x1a620f4c03d0d61 0x1ae20f8c02b007a 0x1af20fac03d0056))) (q (q (w 0x24c2101c02b007a 0x252a112c02b007a 0xac349422b8056 0x916015868e845b) (w 0x2123c02b0d29 0xac5e540018056 0x7ae01581ea8493 0x94e015803d1809)) (q (w 0x95601e802b1819 0x97e015803d18ed 0x1f8a08cc02b0231 0x152131c02b007a) (w 0xac11d4055807a 0xf40de423b807a 0xa7601e85ae837b 0xb0a16ac03d09ad))))))) (q (q (q (q (q (q (w 0xac1a842c3807a 0xf417642d7807a 0xf42a542dd8056 0xac01e89e485d7) (w 0xac01e83e085db 0xf401581b885fb 0xac01e84e48373 0x28e01e80a28607)) (q (w 0xec2121c03d0485 0xf439a43158056 0xac0ea431d8056 0xf408041d5807a) (w 0xfe015803e8203 0x7ce01e802b03e5 0x35218fc03d17f9 0x48a01ec02b007a))) (q (q (w 0x304116402b8056 0x1c44546828503d2 0x3060e0878f13ba 0x76206ac1f503b1) (w 0x91c37341238456 0xcf63af8512865b 0x232208ec7890239 0xd2e5e988b50562)) (q (w 0xb8427e80bb11f1 0x11432a42e1920a 0xdbe3d4860886a3 0xa361e3828d0011) (w 0xdde22a869f159d 0xde647084fd11c5 0x56a1c2c7330011 0xf0a1c3c43d0882)))) (q (q (q (w 0xcec159439d9696 0x23404483c68567 0x9942f3860e811b 0x169c16681db11e6) (w 0x16e40ac815f0dae 0xc3c02b863312be 0xccc004832f117e 0x147c5ce82270662)) (q (w 0x51a1d1c8f911ea 0x51e2fa80a50676 0x2a8c0c7818b1a7d 0xd1434184451a86) (w 0x15c1d1804e868b 0x31a447943a38c6e 0x1d7c523811c875b 0x4fc6018768823b))) (q (q (w 0x20416489eb01ae 0x23ec20c813f81c6 0x3fc29a83ad0c66 0x1ff412188fa875b) (w 0x13a1d8c38301fe 0x23841d8805701e2 0xeb614580ff075a 0xc545d38aa7101d)) (q (w 0xeb445f89a7112a 0x2f3c47d841901fe 0xc5428943b18a6a 0xa6c58689a7085e) (w 0x2f3c1d888f70b42 0x22fc29a88fb0832 0x3fc1d180ff075a 0xeb62e582248747))))) (q (q (q (q (w 0x23d2060c2bd0181 0xde1d188f1006e 0x281c1d8c4a11129 0x22ac082857d11c2) (w 0x2e5c060871c8767 0x214c1998cce8183 0x6b4166858106d2 0x1ff40608895140e)) (q (w 0xc1c1d188f111e6 0x22fc15884b9060a 0x22ac0e088f70b42 0x14da060c03711f6) (w 0x4cc00443bf835a 0xbc41cd839900b2 0x160431684c502aa 0x2d7c1df827700c2))) (q (q (w 0xac425c80c10636 0x23cc2d081c1117e 0xdc47d88f711ea 0x1661d188f11156) (w 0x27ac19781571799 0x16602c80618592 0x3062be85d30c41 0x118423381650011)) (q (w 0x174c47941558c4a 0x514479415791ea 0x414503826482cb 0x18445f88f30afa) (w 0x1661d188f100b2 0x3062d980c111e5 0x22ac2ec81a30761 0x17602e885311c2)))) (q (q (q (w 0x1742ac857d11e5 0x23c447a80c106ba 0x17602c8ac50746 0x1fc1978b8d0c31) (w 0xaf41588895117e 0x23dc2d084b9055e 0xe8c478830b00ba 0x22ac0e0803711f6)) (q (w 0x3fa01bc05905f2 0xde2ff8037009e 0xe8c47883b311e5 0x63201bc03711ee) (w 0xdc13888f30afa 0x17621e815a80b3 0xdc06c85e511e5 0x125400b40c191ea))) (q (q (w 0xac444a88e1117e 0x20441b86db168e 0x16447b88ab0182 0xdc05286510832) (w 0x3061ce8668802f 0xbc45f82cd0b8d 0xf0c2dc815f0566 0x131c02c80a50cd2)) (q (w 0x5c47d863312aa 0xdc47a847509f6 0x1a441388594805f 0x255401782d90fee) (w 0x5c47d863311ea 0xafc6444017806e 0x1662c080b6805f 0x13f407f80bb002d)))))) (q (q (q (q (q (w 0x168448140b78a0e 0x2de05b890082b7 0x68e06280cd0245 0x9961c189c718cd) (w 0x2f4138c2150101 0x13ec23a80ff179e 0x1742d44277816e 0x11d42f28ad501b2)) (q (w 0x1d2459589190722 0x106448884f50ec2 0x23b405289070176 0x52c1b4405d923e) (w 0x7460e8805c8297 0x2444159c5db0319 0x17da02ec1d100ba 0x11d20e8c33b014a))) (q (q (w 0x1720a3c1d1028e 0xf9c15341d18e7a 0xe76018805c85b3 0x18b42f782d90d09) (w 0x26ac1648ab90676 0xe7445089a71196 0x29405d84190996 0x93c0ae42d983a2)) (q (w 0xe6c1cc868902bb 0x2ec2f285750ae6 0x7445c4805c873b 0x232a02ec2d9076a) (w 0x132c20c89a71356 0x29405d805d1142 0x17616c83b503a2 0x241c20c84b70d19)))) (q (q (q (w 0x23b429788b683a3 0x74216cc8cb1142 0x193a006c419001a 0x249c16680810172) (w 0x2e648882d900ba 0xb3442983f111d9 0x247c02e88ed001a 0x2f446582d90562)) (q (w 0x15f432740b98172 0x244416c82cd0172 0x3448f40b9916e 0x15f461d8918801b) (w 0x1ac1c88911001a 0xb64249805d11da 0x174071406b8172 0x20405c82d90926))) (q (q (w 0x1542035c06b017a 0x281c64840b980ba 0x2ea46a9833683a3 0x262c0b0811309ce) (w 0x2f464881ad015e 0x15f403582c910a6 0x190c01280b903a2 0x3242057c0b903a2)) (q (w 0x2ba0b0c06b1812 0x246405c81610c5a 0x2f14088847e815f 0x1e343ca8a431392) (w 0x6b43bd8bc48173 0x68c23f875b1486 0x124c05c8ce3033a 0x249c40a891f001a))))) (q (q (q (q (w 0x17405780370966 0x214c0358c910596 0x1aba006c8ed116e 0x1ac64882cb0926) (w 0x24441c8852c80d7 0x85c035841912c6 0x2bc259805d124e 0x892006c00d1232)) (q (w 0x2ccc115406b81b6 0x2e62e48572815f 0x2922088c13305e1 0x15dc2ba83910b92) (w 0x174493800d0b02 0x17449382171222 0x1f4c08e87d68267 0xe6c0d781da823b))) (q (q (w 0x2e418d83db0d76 0x1afc33c85c9012a 0x241c20c8271023a 0x16046308a070c5a) (w 0xb3424a81331222 0x1744938217006e 0x73c465411d801a 0x9740e980e1091e)) (q (w 0x85c01b800d0cea 0x160405c805d124e 0x85c15e80c70722 0x228406588b7124e) (w 0x2444006805d023a 0x1f4c181847c806f 0x2e63b48a47137a 0x33ea063c0bd0139)))) (q (q (q (w 0xde01b80bd00ba 0xb52070c2f900c1 0x2cd448c411d856e 0xa143878a43090a) (w 0x32fc45b8ab1057a 0x2e9c45080cb020a 0xdc488800d0b06 0xde38f800d80ba)) (q (w 0x22c202ec6330541 0x239c319827d0942 0x17444d863304fa 0x3401b863304fa) (w 0x17605088a8806f 0x2862688b4711c5 0x277423f80af0585 0x1f4c3e8875f148e))) (q (q (w 0x22b40df81ba815f 0x2bc33c82550602 0x9dc09784e309c2 0x238c49b8801168e) (w 0x20405d80ff0b42 0x5a057c903017a 0x28648180af0142 0x23fc2be8b3512c5)) (q (w 0x28449b890104ee 0x9dc04140af8e12 0x20461d810d0722 0x2bc01280bd0afa) (w 0x107a041c9010142 0x18b45da82a70672 0x2c0c46089ab0592 0xe442c18ba7112e)))))))) (q (q (q (q (q (w 0x121c24280a181ae 0x2f4040810d0ed2 0x2f12057c2770106 0x290c07f8b7b0142) (w 0x2dc4460875b188a 0x20c5d389710bc6 0x2bc384801704ee 0x31c07f40a191fe)) (q (w 0x2402057c0a10176 0x4360e78083073a 0x9dc086807101fd 0x5c05089031002) (w 0x24bc44b410d815e 0x2bc384810d092a 0x28448185a10106 0x160447f40a191fe))) (q (q (w 0x88a041c0830142 0x1f4452389dd0016 0x194402f40a18fa6 0x76c0da868880bf) (w 0x11400381450ba6 0xe6c1cc829b0b3e 0x1d7c15540af8722 0x2bc61d83510f8a)) (q (w 0x2e9c0718081017a 0x160404180ff09b2 0xb7c1008590815f 0x9d40da85c90bce) (w 0x43626285730aee 0x2844ee800b0005 0x9c405e80170fa2 0x28604180ff015e)))) (q (q (q (w 0x15d4344820503b5 0x28433a8d330b92 0x2f4086839b0732 0x9dc057805f04e2) (w 0x160404180ff09b2 0xe242b185b480bf 0x28644c822f0196 0x284001880500e1)) (q (w 0x3fc01280170a02 0x2be2e187d08143 0x64c17880f30169 0x117c03480090252) (w 0x167c5af861f08ca 0x3ba05ac65506a2 0x22079c7c50ebe 0x119422f8363033e))) (q (q (w 0x167c17c861f016a 0x9a4079865516ee 0x172418d887704d6 0x20405786750cf2) (w 0x140426c8ba701c6 0x2842c180ff002e 0x17c012852b0106 0x286371822480bf)) (q (w 0x1d7c4ee800b0811 0x1c2057c7d30fa2 0x1e24204868d0ff2 0x13643e287c90ebe) (w 0x98a05ac0ff0a02 0x231c3ad80f39706 0x2bc05a800b0812 0x2be07f850109b2))))) (q (q (q (q (w 0x5ac0ed81b50b31 0x174c0a2861f02fe 0x15f432a83510b3e 0x3cc57a88bc816b) (w 0x1f143df875f136e 0x136405785ff016a 0x154400b850100be 0xe3a057c08301fe)) (q (w 0xd4205ac08309b2 0x1f1425186550756 0x2d43ad875f0dbe 0x140426c86750b92) (w 0xe3a05ac08301fe 0x136405a87d30ebe 0x154400b80af0106 0x504090405f80be))) (q (q (w 0x2fc421c40a7814e 0x32c44940af802e 0x1c941e282fc816b 0x3fc26c813e81e7) (w 0xdc202fc05f0106 0x217c1ac410d868a 0xb244d081218d0a 0x4fe02f81338676)) (q (w 0xb243258583028d 0x43458d8080828f 0x1d7c3e2800b0006 0x5c04184d915ea) (w 0x1254472805f0176 0x4840a3410d827e 0x12640a3c33b0592 0x43602f813f021a)))) (q (q (q (w 0x4cc0908bc30931 0x17c086833b0592 0x4fe539805e8267 0x4845fc856d0699) (w 0x586165867f0dda 0x434099813f0d06 0x43602f833b00be 0x11404a80ad11cd)) (q (w 0xa34220843d041a 0x2ec00b80830006 0x17c0c88c61021a 0x2541668c0a812b) (w 0x1141bb88e6812b 0x2bac23a8277015b 0x318404a8b1f0006 0x25602f808309b2))) (q (w 0x2c2099c1b717f5 0x202058c18d067e 0x17bc0ca8c7f01b2 0x190c6a8828d1566) (w 0x136442980b10c8a 0x254086805f0106 0x4ac03104ee 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,27447672836),(1,136905305038960),(2,10403119255),(3,1062978720179380399),(4,13825851550),(5,1711436585461620827),(6,16913473660),(7,119857237680279),(8,7010591510957252640917),(10,1022595298863129988764430729307),(11,16711893082),(16,11363757330147246841881),(17,188022998655046),(18,16711991515),(19,1062978720112107682),(20,109961363890200),(21,15237582613717503426564),(22,1085491220020011161),(23,8120508436),(24,136904701452441),(25,136903023509662),(26,873798943896756375),(27,16711950460),(28,14094456486682390388790),(29,16443195450),(30,544988887400153092),(31,7221349935676132313813192670330884),(32,145140366901257),(33,1245321),(34,15704498285),(35,68727597391928),(36,7527145383217088184475),(37,22818037837),(39,1080983769819635802),(40,16107167803),(42,307038147393944822736010575876),(43,16980582641),(44,9187550532425754198174),(45,563009331009093652),(46,186930399739944),(47,139654688669821),(48,1121516166600679607),(49,8120639528),(50,572007736318287891),(51,140202632396974),(52,13691617436),(53,14463967798671241232414),(54,554663031436280002010787053638),(55,140203505025255),(56,4686036006804363370500),(57,140203907621051),(58,27985420347),(59,471005632193353982865811515071353000787989),(60,1139515171880190122),(61,563012082338586649),(62,878304192523108507),(63,102816686727334),(64,16711630906),(65,136904231067744),(66,1008926175512993846),(67,14698569890),(70,15034212527),(71,140203907703009),(72,1071986469458370723),(73,7379382245354241753112),(74,9187519003379400646781),(75,139104396075128),(76,8670884048183659585691),(77,17114685665),(78,136905305309311),(79,1103481972586381366),(80,155586130198558),(81,1747458785141817348),(82,17114800353),(83,1270046982769172501),(84,131948912320607),(85,131957435801772),(86,579416389288733685776456073308),(87,479174069966850821491932566240945639268444),(89,140203907670203),(90,109961363914773),(91,136904902967391),(92,1544804497485430875),(93,2089179),(94,16711901371),(96,76473561182725834024894652),(97,106398090135933532204376085),(99,136905305579647),(100,140203907694782),(103,873787398689071253),(104,9187577554574885249233),(105,13020618931),(106,23576857594774246886965252),(108,17114710203),(109,210015244501039),(110,140203907702971),(111,102266125508775),(112,1121516166533537853),(113,17047486523),(116,10256632915856673923090),(117,169332106002457),(119,1531350332177334424),(120,139104932552887),(121,124835685727983674243743790),(122,72846562344937564434866358),(124,1697926886896443486),(125,17114652897),(126,153941828894725),(127,17047691390),(128,117278939093348055045603332),(129,72846488553453821007102113),(130,1121528813870391497),(131,9335137992517120368824),(132,1071984270165729319),(134,136904231542909),(135,14094708658025691275295),(136,58639912860837070832418975),(138,4686017992405652463672),(140,1765463286167887918),(141,13422338088),(142,38386973864483380244193284),(143,562999985160257561),(144,9408942982658631598263),(145,342297762815164420),(146,229256563925051),(147,873787398823321755),(150,16980582619),(151,69826572312649),(153,1098998168665112743),(155,986394983572717723),(156,140203706294455),(157,140203706294463),(161,193141618486378355663353036804),(162,1085496718383702182),(163,9408961000357957804215),(164,17114710241),(165,8855292940476734619808),(168,68727597834337),(169,1085470876840091808),(170,72846562344933713190977710),(171,132507191951450),(173,1080987064260730976),(174,12215214247),(176,631424684486399072772036157593),(178,8892389116998415859802),(183,1396146674501689375),(184,8892393622248250728634),(185,1270064574820999191),(186,16107577515),(187,856739739850376759401481732117),(189,139104932790455),(192,563001636575297556),(193,188029844054107),(194,14094645607626545946665),(196,1540357528612962398),(203,1121530463204933832),(204,10940022933),(205,75264487690050829558980720),(209,41784394817540),(216,1053939631262097570),(217,13422338085),(220,567514581178892318),(222,64473561576999749432662527499240144900),(226,7010587004609114628248),(227,9187514479436190703671),(228,8486430116596984168601),(231,136904768684215),(234,186923151097860),(236,1747438439814627332),(237,100067236438178),(238,126455515504802),(239,1769956437951479812),(240,169331032367160),(241,1720444883153936415),(244,1783467236833591300),(245,2877899259225504448536),(246,572023680512254008),(248,224855362748446),(249,3300679089542640088083698158630403647947816964),(250,213860246470686),(251,9187523507529925075142),(252,188026622828641),(253,1139544861915709627),(254,9372081032906099392638),(257,217708537167902),(260,918838790138970266),(264,138553901662269),(265,1711498158918041660),(266,15033425979),(269,13577375657530682105901),(274,215509513912350),(275,139104932577467),(277,26105495556),(278,26642366468),(279,12215058489),(280,187473980850217),(281,127558852796623),(282,12987016787981905911887),(283,752757008528485587979675664392),(284,115463336817676664395079716),(285,4630814741),(286,1053925881997131831),(287,72846082662030505810575548),(288,1585320401457225797),(289,38388006895672204278022148),(290,26373931012),(291,26910801924),(292,279803768318201326599764410372),(294,115463853326531619587547183),(296,140203505017057),(297,4259921471596003675859213471909112409831440388),(299,139103322218685),(303,299610808836131983652617961476),(305,124826276852660026001285150),(306,59378527141908),(307,186930399739996),(310,131953275027628),(313,1058448729051619482),(315,16711942239),(316,109963377836086),(317,58488323967010291819049217148701564932),(318,139104597401825),(319,12545173188762914725908),(326,140202766614686),(327,1085498367583838409),(330,8389599261),(331,188022595706911),(332,75264192596212490671079625),(334,37480832969660159133712388),(335,68727597662249),(336,136905574064281),(337,1148547113099509926),(340,1693493114512523390),(345,140203907678439),(348,100065759666233),(349,227057674412063),(354,17046683705),(361,188022998360095),(363,1878051626175365141),(365,9150666055327894012102),(366,6937351630244885076496777960718340),(368,136354475212895),(369,131954818351216),(370,136352864600133),(372,8120770580),(373,762608544921934816372234420228),(374,310772565423570948),(382,12617996327668091830302),(392,1148550411903099087),(394,103065612158145145279537176),(396,72542559786405306744365216),(398,2877975834164675854366),(399,22971214034791723016847364),(400,25502392365),(401,932356736383549611),(404,50581293309977),(405,4464621025928227135520),(406,18991955972),(411,13825990839),(414,231453372301383),(421,16644489273),(424,208922913775708),(431,208915598811213),(434,563012081935786025),(439,115465993148854618880311343),(441,1148550411970240736),(444,1008926176720969800),(448,66524480462884),(450,8892258486218594189470),(451,9408897950512863371450),(453,1085498367852478637),(454,13691822274),(458,179225630408775),(459,74960263567918360152178708),(462,9408897951063156007094),(463,113263121064130),(464,14020507383000996872282),(466,1387175208099717139),(468,1531274456277262407),(470,14462819373070820950046),(475,72846562326919316829233343),(476,76171182081783400881848414),(477,9335133468024288764082),(479,1121520015025602713),(481,9335151502766045102236),(482,210029673177119),(483,123160269275294),(487,122608969900226),(499,123160269275287),(508,8671014676764122529950),(510,1148541063033970846),(514,13020651699),(524,138553499271261),(525,231451224637481),(529,1657386792527847503),(536,22952140879),(551,1013431976446263449),(553,1585336895406874701),(555,572023679639576631),(561,139651399745662),(566,1080978823360118984),(567,9187491959788853690504),(570,140204444573918),(580,12618554831201859543110),(582,1603410123627003940),(587,1139543212849496237),(589,940939010721994268070910853211),(599,1085495069048963247),(601,138551887888453),(615,66526561017929),(621,140203504967863),(623,139654688669882),(636,1085496718316355740),(644,1139541563380555949),(646,14094897809208430526495),(649,186923151376455),(657,9335137992517120098464),(661,139653010940122),(663,40135865737241),(664,1148519072331514006),(670,139104060137651),(684,8892402629447505420493),(706,113262516986030),(713,4612172460519766843466),(717,129758144356522),(723,1058449279075770522),(730,68726725238804),(735,68727597539384),(736,8781708629464334090410),(737,27985420379),(744,140203504623791),(748,132507192090782),(752,169328549068819),(753,8264825944948106559543),(764,5172640918833043056620468260036762),(765,8120475668),(766,139104932667545),(770,3984802997685031608356),(817,210015244656719),(837,3449143),(838,12987016787982040137801),(846,169328549068825),(849,3547445),(853,3252489),(857,22818824212),(859,208915598770235),(861,9039976582034362949807),(863,210015244632155),(865,186925366124549),(866,3137883),(869,8892375588606072864944),(870,22817767443),(872,140202833862830),(873,3350807),(875,1080967277011370144),(876,8302030243598664433840),(878,3514649),(879,3383643),(880,66526762287160),(881,3219739),(886,131406673731742),(888,188022796804115),(890,3252519),(891,4464621033075992297528),(894,3481897),(904,3416373),(905,3449141),(914,27717001295),(916,3416379),(918,3416411),(921,1085468677548400800),(925,3219787),(930,11364014073260701843510),(932,3481929),(938,139100771770522),(940,208915598680141),(942,1008908579635978298),(943,3449173),(945,12482723877),(959,1720444884227645487),(964,3514721),(967,3416421),(968,3449189),(969,66526628053048),(971,1139541013624758459),(972,1121530463808970935),(973,50581561868308),(979,3481969),(984,572023679236948024),(988,1121528813467713737),(989,846779546632339631),(997,138554371817629),(998,1058466322580046023),(1006,68727060832329),(1010,139104127639708),(1019,16980213949),(1021,139104396091548),(1027,132507057873052),(1029,139103322218668),(1031,186925366124612),(1035,188025011822665),(1039,1071984270166646959),(1040,9298240007917838893258),(1055,1080994768224657582),(1057,981884784526180375),(1059,188022998654998),(1065,1638537),(1077,1657439569421647980),(1087,9335137999664952705249),(1172,1720444884227989583),(1180,1720444884026351671),(1184,3383607),(1185,8892402629444485013660),(1205,3481957),(1207,8486358059002946240662),(1209,945879890288338208386951086135),(1219,1085496718316355754),(1220,1071985917487964323),(1222,1387177408666730532),(1224,1121530463808970968),(1225,66524480471060),(1227,3252551),(1228,14094375451032330166366),(1231,4464364289959383040008),(1232,136905573990583),(1233,20669988869),(1234,27649843256),(1235,51683220971545),(1238,139104932921527),(1240,13909097259547165507620),(1243,3383679),(1244,4686017981958144327735),(1246,3416405),(1247,8120926276),(1248,66526627954708),(1249,40135932846100),(1252,3514709),(1254,25703686200),(1255,23891640325),(1256,27918278712),(1258,127008559980710),(1259,1720444883154198590),(1261,2785285),(1262,3416445),(1265,140203907670206),(1267,210015244394575),(1268,458757),(1269,102816686727318),(1272,207266465431614),(1275,8120746006),(1277,208915598811181),(1278,1139544852452007961),(1279,210015244378174),(1280,1004372544012664888),(1281,3449209),(1282,17114652847),(1283,136904768757913),(1285,136355146809404),(1286,1139544862318403771),(1287,25233924137),(1289,14094897809208430420000),(1295,140203236507855),(1298,193520556793936),(1300,563000534983180324),(1303,230905831366748),(1306,1558298803558899738),(1307,12987016787982039982112),(1309,208915598811196),(1313,3383639),(1314,50581293269017),(1315,3449175),(1323,1585320401323122720),(1326,69827109306430),(1327,25502392349),(1328,3407993),(1329,17114579131),(1330,991237),(1336,1085491220154228889),(1337,17114579127),(1340,139104597278877),(1341,9187518994583979081924),(1344,1062978718233223331),(1346,66526762172438),(1350,1711563579859771433),(1357,14094708658021329199135),(1358,572023680512303195),(1360,139104395952301),(1368,16912449573),(1371,139101912670395),(1373,25300795465),(1374,22817570841),(1378,13691756731),(1381,208915598770273),(1386,140203505017022),(1391,1071983718196240547),(1401,227057674887247),(1402,22817767497),(1403,53332421509193),(1404,9335110951675620638893),(1405,17114316911),(1406,8120926233),(1409,188022797033497),(1413,563016481123303480),(1417,563016481458847800),(1418,1053937981860438183),(1421,208915598639163),(1422,544988887333142548),(1423,140203907670238),(1425,195720318058537),(1426,195728975101993),(1431,188022797246543),(1433,188022796754963),(1435,17114710175),(1436,1657393389933281360),(1439,134154512982199),(1440,1693489813963620393),(1441,210015244181535),(1443,68727060791369),(1447,11585127268431583174682),(1451,8892402627797768020144),(1454,123156108107928),(1455,1058450378654703779),(1457,1148547113099706558),(1458,563016481123041336),(1461,855787295844130979),(1463,1121523864054464665),(1464,186925366075412),(1466,1013414382380908701),(1467,208915598630972),(1469,188025011920966),(1471,1139543212849717450),(1472,8301890620464873996441),(1473,1720444883153903647),(1474,1396176911138742319),(1475,208915598680093),(1477,102816619372694),(1479,114912388505794),(1480,8154316667875466035357),(1482,14094897809208430526543),(1485,13577312605488510902349),(1486,139104932954299),(1489,210015244476478),(1491,136905372541081),(1495,1548453),(1496,13624737991),(1498,1085498367583789254),(1500,208915598770267),(1501,846779546229661850),(1502,1720444884227678255),(1506,188025011920918),(1507,139104060408012),(1510,103366643867802),(1511,139653010899039),(1518,216059269972043),(1521,22817808461),(1525,873798943896707223),(1528,186923487027225),(1531,337809559236263940),(1535,856757873811462468080356179972),(1536,1032545359389986467116031819780),(1537,27985420380),(1540,1121530462734835865),(1541,1121530463808970936),(1544,122608164405407),(1545,11437553315291949621270),(1550,1121506270793760822),(1551,732949361370965355011336642568),(1560,50580286636057),(1562,1387175209643384873),(1565,1085496718383702214),(1566,22817759309),(1569,139104060407995),(1573,8120664105),(1578,169328750559261),(1581,22817767453),(1582,22817808413),(1583,210015244001311),(1586,231451224637476),(1587,195720318099492),(1589,186937646710804),(1591,66526627954707),(1593,169332106035256),(1596,14094708658021329199151),(1597,139653010636896),(1600,12214804485),(1601,131953878622320),(1606,8120508441),(1608,138551888117884),(1612,66524211912729),(1615,1139544861982818491),(1616,1585320401457225760),(1618,11437553315291949621273),(1619,12987016787982039982109),(1624,208915598811195),(1630,15436677272),(1631,1144052858850607199),(1633,130857588801702),(1637,68727597391913),(1638,1058458075168858268),(1639,9187491958689677648008),(1641,129758144225455),(1647,169337474711588),(1649,195720653676585),(1652,8670811985641483829411),(1653,139653682036922),(1657,1135039059975987324),(1662,1144050660901601400),(1664,131957100331135),(1665,1396182409099534358),(1668,14832697541),(1672,139653010636926),(1675,1058450378587398298),(1677,1062978718233223341),(1678,58492968678424516077076338711212523524),(1686,9039945032097489870998),(1690,195728774103108),(1696,1013431976714698909),(1704,7969853728537095381128),(1714,139651399532613),(1720,100065759141929),(1723,1540359730454585366),(1726,169328481959961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2195386 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x164c3e284270679 0x15cc2f2804506a2 0x2ec26c806d0722 0x2b5457d80ac80db) (w 0x136413b89e30006 0x25604a805f0106 0xdb41b482290155 0xc404a40ab859a)) (q (w 0x1ec26c80928063 0x19442be85810772 0x17c05d80170106 0x1ee0188277021a) (w 0x1944159806d0771 0x17c05d80170106 0x1ec13b8031021a 0x29ec1c8848880db))) (q (q (w 0x11ec29c837d0892 0x1f243af8a470f12 0x20c26c8acb0f8a 0x11401882770176) (w 0x1ec086805f073a 0x1b644c803180da 0x2fc43ad8a430311 0x17c05d80170106)) (q (w 0x1b4086803104ee 0x1ee5d388e480db 0xf5c2ca82110425 0x242c25185d501ba) (w 0x1d6c3af86df0f8a 0x1ec26c865115ea 0x17c05d80170106 0x1b4001803104ee)))) (q (q (q (w 0x12143668bf68063 0x1b0c251868d00db 0x1d7c52386df0f12 0x2c3e287bf0f92) (w 0x20c13b803109b2 0x2e02f80bb002e 0x1202018c3d902ed 0x2c5202fc01f0036)) (q (w 0xc3400782f7049e 0x18415382a50616 0x1ee31682c9065e 0x3c68b827303b9) (w 0x18415382a5061a 0xa62007c2c9065e 0x4143dc81f70882 0x1c2030c58308d2))) (q (q (w 0x7046be40718a22 0x1d7c02f80708107 0x3fc0cd8a2f09a2 0x2c052801709a2) (w 0x1ec2c0800e8127 0x123c4d0826f039e 0x2c05e80610126 0x29402880fe801f)) (q (w 0x18400780810016 0x1f344c3400f8016 0x51461d838b01be 0x8fc2ad40618ba6) (w 0x1b2c1db835d06c6 0x1ee1e7839f171e 0x1f4068854f0981 0xdd40ed8089095e))))) (q (q (q (q (w 0x3d43e5807b0026 0x18460585730aea 0x1d1203dc57d1322 0x1efc38989b71272) (w 0x11435b407d8f8a 0x1f42e4807a8113 0x20415780610112 0x9405e857d1816)) (q (w 0x2c05280ff0ca2 0x174c07a4061801e 0xd440078cbd0afa 0x5c5dc859f09a2) (w 0x98a03dc00b00c2 0x17fc13c8a9b0a22 0x1a2c4db80a501fe 0x2c03d87c50f7e))) (q (q (w 0x18400b84d1001e 0x2f40494061845e 0x29407f80510102 0xa84030807b8016) (w 0x2c60480618016 0x2ddc070808080fb 0x2d1c17140899636 0x5c268807d001e)) (q (w 0x2d42d085b48127 0x1f400b809311d2 0x29407f80c7001e 0x1e6401240938016) (w 0x222049c09300c2 0x99a044c01709a2 0x3c04487c50ebe 0x5c268806100fa)))) (q (q (q (w 0x1c4c13f40618126 0x20417f800f0ebe 0x5c203ec0cb017a 0x320c2cf80450afa) (w 0x29407f8cb10d6e 0x2f404080250016 0x24c03e87c48127 0x16b42d581a280fb)) (q (w 0x7045918287012b 0x1f43f4888d0052 0x24c3e287910e26 0x3c05e808105fe) (w 0x2c8c04a848080fb 0xbb2014c05f0052 0xa242f08021060a 0xa406582bd0902))) (q (q (w 0x1c4c02f805d0382 0x1202010c7910ebe 0xa638b89c90ac2 0xa1202fc0cb01d6) (w 0x31411540298052 0x7640e080290127 0x8bc02f87e9111a 0xc845dc85ab0112)) (q (w 0x134401087c514be 0x86007807d002e 0x22bc4728365002d 0x84001800f004a) (w 0x75c18680108007 0x1fc19783bf08de 0x29407f82cb013a 0x8400788530016)))))) (q (q (q (q (q (w 0x2faa001c07b0006 0x34240b1837b0332 0x113c2af843d0882 0x11bc0458461199e) (w 0x124c0d682cd0226 0x6b41c28cce8023 0x18742274025859a 0x946a8818f06da)) (q (w 0x6b416681130022 0x214c0018493140e 0x2c030862b0042 0x32c44d4003801e) (w 0x3e24b880a8017 0x1e243d689b70a19 0x4943d740118f6e 0x6400e81ee8043))) (q (q (w 0x762d888f48033 0x31aa012c1e108fd 0x32c1608711137a 0x22e2014c01711f2) (w 0x126a02fc8ab0176 0x22ea030c9dd0e5a 0x2ec05e88cd042a 0x230422a8af7002e)) (q (w 0x232c02b88c7006e 0x193424a88bd0006 0x18dc001809f059a 0x1f6001803680f7) (w 0x2144528d710651 0x1ec44788cb025a 0x2203dc003006e 0x2e5418e4085840a)))) (q (q (q (w 0x2263db87890022 0x33a204ac0030019 0x16fc06a409d84ea 0x18f43d68725013f) (w 0xa4c0be8a84815b 0x2cbc37b40b181ce 0x1ed43d384310846 0x22aa05ac7ad1486)) (q (w 0x5c47c80c7857e 0x5c31d88f881a3 0x131c14f88fa81ab 0x23e42ae855b020e) (w 0x22ac1ad8357002e 0x23e44f88a0e81bb 0x13ec36888fd002e 0x92c18d88ab01ba))) (q (q (w 0x297c54d809e81bb 0x1eb44ee894113f6 0x1ff43bf863d0f5e 0x23d204fc01711f2) (w 0x37612580dd107e 0x19b42cb82211015 0x167c2d088f511f6 0x18ec3da87a70c1a)) (q (w 0x96c00b88f911ee 0x23ec66588d081bf 0x22ac004887f0666 0x37c230861d0c36) (w 0xd4c125801711f2 0x23ca06ec0dd0892 0x118422e843505b6 0xef42bd40df802e))))) (q (q (q (q (w 0x250414881cb0aea 0x5c47c863b0f5a 0x3ae198858481c3 0x17fc23680e111e5) (w 0x131c55d863e81c3 0x11a4470801d0cda 0x19b207ac01711f2 0x23da082c4f10826)) (q (w 0x38608280e101ea 0x340c0a080a102e5 0x2d3c54d8bbd13fe 0x1eb439489b71282) (w 0x23dc4c9863b0f5e 0x38417c87f708ce 0xcdc45f80eb11a2 0xc6c00b88f901be))) (q (q (w 0x156a050c13b11fa 0x1fdc1aa84f11402 0x1f9447a40df8636 0x156c0d587e481c3) (w 0x142402740f58cda 0x23d427d80f51016 0x26942ff89b70cf2 0x23e406f801711f2)) (q (w 0x4ec47e831b002e 0x7431240df8142 0x37405080df11ee 0x340c0d688428143) (w 0xcbc27d88bf0ab6 0x26dc4a083a10cf2 0x131c3d787ad13ba 0x18942cf8b0b0c76)))) (q (q (q (w 0x28447d80dd0636 0x5c47c813b11fa 0xcbc04f88be81bb 0x844db88d113fe) (w 0x35447d831b0f5a 0x28447e80dd11ee 0x116c410409f8276 0x234407588f50866)) (q (w 0x23ec2ff80d50042 0x234206ec09f0142 0x23dc23080eb008e 0x28447d809f01ba) (w 0x23e4063801711f2 0x34406a4047802e 0x77c08c86f6813f 0x19d433b8b9b06de))) (q (q (w 0x5c47c80d10ffa 0x2e0401488948143 0x22fc13782ef02ea 0x1ff40ec81f5021e) (w 0xbe400b88f90bfe 0xa454688aa8053 0x195405085cb0b9a 0xa64ee878f0cae)) (q (w 0x241ef83230091 0x12610281ff0132 0x250446885a10051 0x1eb401087a7136e) (w 0x11c04f87af0f6a 0xa604d88f48043 0x8204cc3071475 0x1ebc4ee809913f6))))))) (q (q (q (q (q (q (w 0x8601488fd013e 0x1f940d5883f06d5 0x1aec284880b0cda 0x9f42ff8047061e) (w 0x23f4027802111f6 0x8647a85ff0292 0x3c3368d410ff5 0x2f1c30e86d88133)) (q (w 0x2dd206ac46710fe 0x26406a87fb0c36 0x156c1b0862481bb 0x1fdc27884670b76) (w 0x312c45540dd81ba 0x37e00b88f905f2 0x23dc007801d0cd9 0xdaa00ec0df0042))) (q (q (w 0x7406a854d0c36 0x8447b80dd01be 0x31cc32b401d808e 0x18ec3d789dd0e22) (w 0x23ec068801711f2 0x2d0206ac2f9003a 0x15fc47940dd802e 0x78432a40df8c3e)) (q (w 0x1c4406f859f1646 0x3743d7878f13ba 0x23ec06884691156 0x37601088f7003a) (w 0x167c45581c118cd 0x238404f87af0f1e 0xdd42bd40df81ba 0x165402482f1080a)))) (q (q (q (w 0x16240e081e70396 0x187c312825b1156 0x4162cb8b5f002e 0x4a45e6815d02c9) (w 0x55400480690c3a 0x8140ff846108ce 0x34406f8597020a 0x23443da86fd01aa)) (q (w 0x37404f87af00ea 0x23ec023802111ee 0x55c00ec8f5003a 0x64422280088043) (w 0xc1c050404784b2 0x1e9c4db89fb0cae 0x1ebc3da87ad13ba 0x5c47c8b0b0c76))) (q (q (w 0x23dc00e85c901a2 0x13cc07040a18042 0x354435855a81ab 0x742e487b50f4e) (w 0x28447d802111ee 0x6ac07040d58b3e 0x167c05088fb01aa 0x35600b88f90c72)) (q (w 0x2be468d843f01d5 0x14f4336880b11ea 0x8400e804f061e 0x168405040d581aa) (w 0x8447b80d511f6 0x8407d88fc8043 0x34431d402191e6 0x172433a87d31406))))) (q (q (q (q (w 0x23f400e802109f6 0x7600b88f90052 0x860bc817d090d 0xcec298818f07f9) (w 0x28656a88f48053 0xe9411540d58676 0x277419081c103b2 0x37631e87af0e22)) (q (w 0x1a0c376818b0bf1 0x37e187833514c6 0x19e5028a1f00cd 0x23cc00e84fb179e) (w 0x3843fe802a81c3 0xad431e87ad0576 0x19c47e801711f2 0x1d52082c8bf11e6))) (q (q (w 0x2b7c2cb88d10092 0x174c2d88b7f01c6 0x4144798067003a 0x384370839111ea) (w 0x892083c01711f2 0x107412280db078a 0x4a401780091666 0x1d5452187fd0fca)) (q (w 0x9bc18782ef040a 0x22ac4db88f5065e 0x23f431e87ad009e 0x23cc08280e100ce) (w 0x266400b88f9020e 0x1d541778b5f0092 0x13c187832f04de 0x23f4070810711ea)))) (q (q (q (w 0x1eb44db810500ce 0x5c47c88f30c7a 0x13e00b88f9018e 0xf1c22082a311e9) (w 0x250414881cb067e 0x23e415a863d0f5a 0x14ac06a88bf002e 0x14ac05088f3003a)) (q (w 0x31e479801d009e 0x14ac063831b0141 0x13e02788f3003a 0x28600e86710a55) (w 0x23f4059815111ed 0x23cc47c88f10142 0x27c3d7807511a2 0x13c47d8017003a))) (q (q (w 0x23f4494806a813f 0x18f43d689b711e2 0x5c00e88f901a2 0x28619a8b6280d7) (w 0x9240ef84dd0a71 0x1edc3c487fd00d6 0x27744fd88f1170e 0x26dc47e80db0f5e)) (q (w 0x23e4068863d0f5a 0x5c00e804f11f6 0x307c06e804080d7 0x180c45586ab0dea) (w 0x328429f8a3703d2 0x36c0358b8318be 0x1ed437e87fd0cea 0x1edc3c487ad136e)))))) (q (q (q (q (q (w 0x27ec4788b8711fa 0x34431e87af13ba 0x23ec00b801d11f2 0x1ae00e8bcf009e) (w 0x1ebc4ee875911e1 0x7447c80d10c7a 0x31e02788fb002e 0x1245e68c79117d)) (q (w 0x165c0ef8207044a 0x167c10f82f90b2a 0x4432a8659172a 0x1eb44a089b70ffa) (w 0x2e1c47e87b70f12 0x23dc2e988f113ba 0x1d446880a100d6 0x23e4068863d0f5e))) (q (q (w 0x13c47d8017003a 0x106406388f3013e 0x5e47a804f003a 0x236a00ec0ff1249) (w 0x3c404a404f8102 0x27e5c883c280d7 0xca050c6330129 0x1672019c349068e)) (q (w 0x89c17380eb07d2 0x17ac01940c7880a 0x1b5c16681c68067 0x3fc02b806b00f6) (w 0x3442f380ea81a3 0xbcc019815f0b72 0x7ec0ac87970b1e 0xce06387e50c66)))) (q (q (q (w 0x1e24057805901dd 0x19e43e987d70ebe 0x22c36b82cd0bc6 0x3fc5e7831b00f6) (w 0x36405e806b01d6 0x27c5dd82f50b1e 0x57c0ac80bd0066 0x1e5c2dc87e5098e)) (q (w 0x2e7431981fb00ae 0x302019c07d012a 0xdc05e8033061e 0xc00680570c66) (w 0x16602b80948067 0x5a035c03309bd 0xdc071408b8176 0xcc04080950ca2))) (q (q (w 0x2be05280b6813f 0x2de31989fd1131 0x1be001800d00de 0x2f606082f90479) (w 0x34319805700de 0x1be05280bb0006 0x2ba060c2cd16dd 0x1bc057c4fb08ea)) (q (w 0x2bc05b406f8182 0x1bc2c080950bfa 0x16040a3406f813e 0x48416480a50c96) (w 0x1bc03d82c90676 0x1262037c09f014a 0x3403d817b006e 0x25ba04fc06f0006))))) (q (q (q (q (w 0x27c0b083e7011a 0xcec5398683088a 0xc01b807b183a 0x684055408d80de) (w 0x15c34186850dda 0x27e001800d006e 0x239a052c06f11c9 0xa340528067070e)) (q (w 0xdc019809f067e 0x27f204fc06f0006 0xdc096863306f2 0x224c0468003001a) (w 0xdc071806f013e 0xce01980810006 0xcc1d38587032d 0x3402b8633006e))) (q (q (w 0x15b401440378006 0x26b419d80670d06 0x15e0a5836c8053 0xb2400180290019) (w 0x6843764003806e 0x330a006c68300ae 0x11c00180bb0266 0x3419f828d0882)) (q (w 0xcc1d3864d0932 0x19c02c80a1140a 0xa3422082a3006e 0x1264006833f0266) (w 0x16401983a70c9a 0x281400180a10176 0xa32006c03700ce 0x2b5459b813313aa)))) (q (q (q (w 0xc05080bb0bca 0xb3405e803700ce 0x16403384fb001a 0x1ec01b80a10176) (w 0x1f403580950006 0x362ed81388007 0x442014c1f10f41 0xc48b4033880a)) (q (w 0xc4459b83c6806f 0x11e04785d5163e 0x18e43d780611221 0x5c26680bb002e) (w 0x13f402385d50176 0x11c05d80171222 0x15e047804711fe 0x1662d8808f06e5))) (q (q (w 0x16402b8047121d 0xc2c540478006 0x166001890e80af 0x23aa030c003113d) (w 0xc491406b8006 0x1ee001863480df 0x232203ec0031239 0xc16740818006)) (q (w 0x2560018810811b 0x22d204fc0031209 0xc16d40a18006 0x2ae0018cfc814b) (w 0x282a057c0030551 0xc17240b78006 0x2f600183968177 0xb82060c00303f9)))))))) (q (q (q (q (q (q (q (w 0xc1a540c78006 0x34626080168007 0x28206ac4bd002d 0x299404a406380c6) (w 0x376640809481b3 0xa3a024c2070091 0x18e403740e18bba 0x7e00f82ec81df)) (q (w 0x68a078c26f0775 0xb1c0e4401b8036 0x416163831881ff 0x1e6a083c2b518f1) (w 0x640de410d85ae 0x446283811c8033 0xfa03bc4d100ed 0x21c00b403f87fe))) (q (q (w 0x44e1f28016810f 0x5a08cc3ed002d 0x139c00b411d87d6 0x49627480168243) (w 0x5a096c4eb002d 0x148400b41338a3a 0x4ee27680168273 0x5a09ac135002d)) (q (w 0x4ac00b41318262 0x4fe25a80168257 0x5a0a0c4ef002d 0x12fc00b4137826e) (w 0x5e2618016828f 0x13da0a4c49f07dd 0xcbc082414b893e 0x3e628380f8820b)))) (q (q (q (w 0xfa05cc5110171 0x1bc4252403f809a 0xe543a086d301d2 0x10f40a4404d8842) (w 0x165c2ce80130b6e 0x1fda009c15d03b6 0x3a633486670276 0x1a20a4c13505e1)) (q (w 0x2dac0d841518276 0xbbc03f87bb06ce 0x2adc3374155865e 0x5460a0815082af) (w 0x156a0aec08701a9 0xdaa0afc4610266 0x3c1358445066e 0x19b440585470a8a))) (q (q (w 0x4840968068801f 0x5860c382ac8243 0x5720b1c137028d 0xafc031415d824a) (w 0xc7c10d81ea80c7 0x290c579848702da 0x1ed43d680d90f4e 0x18e422a8ca70656)) (q (w 0x5a06cc4530a0e 0x202c2af41658262 0x5b608980d482d7 0x5a0b8c11d0b29) (w 0x59c04380cf0232 0x504067c1310b4e 0x2ccc1224173834e 0x5ee268815e82ef))))) (q (q (q (q (w 0x5f6192832704a5 0x26dc3928b430449 0x61e092866c82ff 0x6262ca811300d1) (w 0x19d20b8c5e702e1 0x62e3bf8b83075a 0xca0c6c5cd0759 0x44c0758009158a)) (q (w 0x2442ca811d0232 0x5240044033800e 0x1c31685e701d6 0x1e1878c9f0066) (w 0x62c1bf842b17b9 0x26dc23d84a30cea 0x1e0c3c0875f0e5a 0x1404264868d0f0a))) (q (q (w 0x3ac09f82088067 0x1652048c1ff1a36 0xc54407413f8232 0x4fc4a181368293) (w 0x143c24241378262 0x290c08a88ef0726 0x34d20c7c6410f5a 0x4d42ec41918f1e)) (q (w 0x44c00b8137826e 0x58e0438162802f 0x173a0cbc0c50489 0x26240ae40298052) (w 0x58c09885a682bb 0x44c08c8ab700d2 0x17020aec12502ba 0x4cc00482050682)))) (q (q (q (w 0x1424137815d0272 0x6263f2818882c7 0x39e28c80e71509 0x44c2c6862b02ad) (w 0x2409a80d1028e 0x572068c5e90bce 0x55e09280d10a12 0x1fc40aec17705d1)) (q (w 0xf642544177917a 0x6663cb82f1022e 0xf5c25480a705d1 0x9bc26781990b2a) (w 0x58e18d816305fa 0x58c3fa815d119d 0x634371873b02ee 0x1cb42e485cb0ce6))) (q (q (w 0x18e43d68a430f5e 0x5de09c800882c7 0x3462f485e701a2 0x10120aeca4302b9) (w 0x8145dd859d0232 0x62400483130262 0x34409c81330a12 0x22068c12502ae)) (q (w 0x100c23d41198266 0x14444dc41338802 0x4d409c814682af 0x4640a34199824a) (w 0x1fec33081311776 0x28343158199024a 0x1acc107801a8233 0x134c62d41999016)))))) (q (q (q (q (q (w 0x1c4466f866c8337 0x18fc3c987af098e 0x66661e8198833b 0x12920b6c13b02d9) (w 0x26f4396847d014e 0x50409d8ccc814f 0x4740a08164833f 0xd0c0ff800900d2)) (q (w 0x169c17882f5010e 0x476139826f156e 0x44c00b8a81010d 0x16c409b811d0276) (w 0x1b3419680a6802f 0xea40264113937a 0x8c4238a250186 0x136264847d09fa))) (q (q (w 0x30e00d85fb0509 0x6e2036c06d0945 0x5bc29d411d970a 0x31411641418a06) (w 0x205c174877f0406 0x26dc46288e701ce 0x59631f87ad1486 0x5920b7c1c30035)) (q (w 0x246c001891501ba 0x70c17d828082cb 0x34402a88d90343 0x68e40685350ca2) (w 0xa5c122824d0449 0x31401f81a30a22 0x11ec23f8abd029e 0x231c4748383102e)))) (q (q (q (w 0x1c444de878f101a 0x26dc3da87490f5e 0x18fc3d68a431282 0x2ec406a41a38006) (w 0x3564dc897309f6 0x3740cbc19705d1 0xf140978225034f 0xec5de80d5117a)) (q (w 0x290c4a089b701a2 0x18ac001863f0f5a 0x144401540d584fa 0x6be0728bc4825f) (w 0x2a6c1128a43048a 0x1eb44a089b70efe 0x17340b141b18c7e 0x26dc01c87b1078a))) (q (q (w 0x6c431f87ad1486 0xc0c780dd05a2 0xf140d3818c82c7 0x290c0ab88bd0072) (w 0xc31f87ad136e 0x68c06a81630076 0x40206ac16504fa 0x53c062803f0456)) (q (w 0x23bc23d847f157a 0x35440c89211aca 0x1ed43c789bd0e92 0x356001863f0f5e) (w 0x1040e08c35046d 0x914354870b1166 0x25046098ca501ca 0x1ed43d687110dfa))))) (q (q (q (q (w 0x20341d3863f0f5e 0x2f1c09587e4829f 0x4ae09c816d028e 0x51e068814f11b1) (w 0x167c0e181e10ad1 0x6bc33682dd1802 0xc3c0cd8c3d052e 0x26f438889411486)) (q (w 0x1ebc3d6803b0f1e 0x20341d3863f029e 0x53e288891504fa 0x19b417881290fc9) (w 0x51a094c30f0666 0x24844638915029e 0x27da0a3c0d50006 0x265c116839501ca))) (q (q (w 0x53e073877f0406 0x18f43d689b70cc6 0x246c462800301ba 0x3560a380d5074e) (w 0x304c0c680e50489 0x26dc4a08a9b1272 0x1782072c63d0f5a 0x89412280c50bf6)) (q (w 0xec5de8725078a 0x1c4406e827d01a2 0x1eb452189b70f5e 0x4ba0abc0030c7a) (w 0x4be31e87ad01ce 0x17340b1c0510639 0x4bc01c83c50f62 0x26dc06e8157022a)))) (q (q (q (w 0xc31e87ad1486 0x4aa01cc0d5028e 0x752095c27d0c56 0x17c6718c3500aa) (w 0x194406888df18aa 0x26f43c788190a6a 0x15631f87af0e22 0x1b943a7850f0061)) (q (w 0xbec23c822d0226 0xa0414285e10ad2 0x1e3c16e81c30b4a 0x30f44a0872d0e22) (w 0xa5c3d789bd0336 0x15431f87ad1486 0x35401c8819119a 0x7a01cc003028e))) (q (q (w 0x27043c980cd018a 0xe4263880b041e 0xb1c00540398006 0x340445880f1005e) (w 0x14401d40558072 0x15413e80d101ab 0x51e5ba87e4825f 0x2be43368d2d04da)) (q (w 0x9f4316830f065e 0x59661a812282af 0x7042f0815711b2 0x66c5e280d71166) (w 0x26f43888a43187a 0x63e40687af0f5a 0x1ebc0c789bd0331 0x265c1ca418f8c7e))))))) (q (q (q (q (q (q (w 0x36c0c6820302ba 0x14441e286bf16f6 0x1eb452189b7022a 0x18f43d787111346) (w 0x2e8c06d816282bb 0x58e1458511078a 0xe402a815d031d 0x48a02ac063025e)) (q (w 0x338c61a81238bc2 0x237c62a805f0382 0x1202fc81901a2 0x1d540788157058e) (w 0x20640b288de81a3 0x202c068412f8e22 0x9f4316832f15f2 0x7042f0812e81a3))) (q (q (w 0x17c62a8c3d1172 0x1ebc3c789bd0e22 0x34416288df0c7e 0xe402a89211236) (w 0x5fa02ac90b0073 0x230c3bf814f032e 0x20143d689b70e4a 0x17e48680030c7e)) (q (w 0xb1c10281dd0389 0x1d54078807916be 0x18b406a830f065e 0x15401c805f04fa) (w 0xc2201cc0391226 0x3142f08283043a 0x24c08040558ca2 0x24e1c182e900bf)))) (q (q (q (w 0x51a042c1290109 0xcbc03c866d02ea 0x34613e862d061e 0x21202fc05f08fd) (w 0x3ac57c80791016 0x5aa042c27d0c5a 0x2142f3845d0a12 0x230407288d281ab)) (q (w 0x17ec34e40e59206 0x225c04188ac81d7 0x323445240839182 0x2e0c01540f1911e) (w 0x20c078802b936e 0x3f43d687af0e22 0xae431c87b70dba 0x141c04140f18072))) (q (q (w 0xe431c87af0e22 0x132400a408381e2 0x3c60bc8846802b 0x14044eb80db063a) (w 0x2c8c1d780188203 0x28c02981ef0c1a 0x53439783090432 0x70401781f50702)) (q (w 0x1ebc3c78651021e 0x25043da86fd0f4e 0x18ec3d689b70efe 0x1bdc2d182ea80a7) (w 0x70402985cb13ce 0x19444608801115a 0x1ebc38882d101ee 0x14e31d87ad136e))))) (q (q (q (q (w 0x26f462e80550489 0xc3c0b940558e22 0x4ec04880688147 0x1e3f2800702e2) (w 0x7d4112872f00a9 0x26dc494877f1706 0x1ebc38889a30f5a 0x14c16880558c76)) (q (w 0x402048c0390106 0x1eb452189b7022a 0x1c46141018c76 0x14c04881010146) (w 0xc16880830072 0xb4402a890080a7 0x14c00188c50072 0x1c94083802880a7))) (q (q (w 0x1eb44db89410576 0xc46381ed0c7a 0x28c003890c8053 0x245402980830052) (w 0x24c0f9402980a6 0x17845f18c5d00a7 0x38c3b188a70702 0x1ed437e89bd0ca2)) (q (w 0x1e3c38889a301ca 0xa4001863b0f5e 0x15601c808301ee 0x78c49481a104bd) (w 0x39402a88bb177a 0x1eb44db87111346 0xa4001863b0f5e 0x115c46c40558072)))) (q (q (q (w 0xa402a88c71206 0x323445640298072 0x1a744484055912e 0x5b2041c0630ec6) (w 0x1f940348595088a 0x4d409880870012 0x81402480150123 0x9bc5af8af900f2)) (q (w 0x20c187832f0eaa 0x1eb401480e300aa 0xe431c87af0e22 0x2c01788b080ab) (w 0x24202ac0550017 0x2be403c82050092 0xcbc3aa826f16be 0x1c940b14083861e))) (q (q (w 0x18e43d689b71486 0xa401c8c7b0106 0xc7452180f08123 0x17342e58a5d0f5a) (w 0x20c54e85010c72 0xbf2049c28b05a2 0x297406d80d90042 0x1e2452180f70eba)) (q (w 0x1eb44db89290f6e 0x15404880930c72 0xbf2010c0390052 0x78c494850701b2) (w 0x26dc5218789177a 0x3dc31c87ad0f6e 0x8602a80910042 0x18e43d68a431aed)))))) (q (q (q (q (q (w 0x340401c8b8b01ae 0x8601080550052 0xc7203cc32f00f1 0x36c33c8a13078a) (w 0x1edc4db8a430f12 0x18ec05481950f5a 0x38c031830f020a 0xe4481828b1906)) (q (w 0x86010802900aa 0x1c4400180cb01d5 0x8445180af0f5e 0x2d408e86088053) (w 0x1eb44a087b50f4e 0x1784066805280ab 0x7040178ce30502 0xa407b88b901c6))) (q (q (w 0x1e3c00188190ca2 0x1ed437e87af0e22 0x844908039015e 0x132408b8a348053) (w 0xa468880830eaa 0x242431c87af0e5a 0x8448d80210072 0xc7c17d88d48043)) (q (w 0x2fc462e814114ae 0x30f408688c30992 0x22c06f89bd0992 0x1e24402890b0006) (w 0x1ebc3d689410f6e 0x8447f80030c76 0xa404d890a8053 0x275400440398042)))) (q (q (q (w 0x22c2f28b370026 0x152009c067140a 0xb4c0a682dd04c2 0x231445880b7005e) (w 0x25040318d350482 0x1edc3c487ad1486 0x24043d7878f139e 0x14e031863f122a)) (q (w 0x132442385a504f5 0x2c0c4f48c5d122a 0x4c0298901118a 0x1edc4de8a430f12) (w 0x13ec31f87af0f5a 0x18c045867100ce 0xe2014c0290042 0xa6010802901f6))) (q (q (w 0xa2c045804d1201 0x2814004816915aa 0x29cc19d8683088a 0x1ebc39689bd0052) (w 0x1edc3c487ad1486 0x8403180fb0c7e 0x22642648afc8073 0x136c2e880ff11fe)) (q (w 0xcec34184450116 0xe4010802914e6 0x29e2010c0391216 0x3a42de87fb02a2) (w 0xe618781548053 0x91425186c50315 0x25403e84c917ee 0x25c01b404d8042))))) (q (q (q (q (w 0xc5c2ec818880a7 0x4940c38aa10256 0x1b8c0bf40558b62 0x1eb406d80a70112) (w 0x1ec400889cd0f5e 0x4628884c90c7a 0x18b41878119030d 0x1f440b14089941a)) (q (w 0x28d43c0872d046a 0x1f426480150172 0x45c137830f013e 0x2ac041801d0eaa) (w 0x5601080370042 0x3fc03084c91861 0x27c05085d115aa 0xcec34184450116))) (q (q (w 0x540e0803714e6 0x14c00ac0210142 0x20e071803a80a7 0x5402380170052) (w 0x38c0318010802f 0x2ffa048cc7b0023 0xe0c062872d1486 0x27043d787ad0127)) (q (w 0x7042648641033a 0x242416288b909fa 0x582048c0911032 0x2dfc27c85d9004e) (w 0x310c5af804902b2 0xcbc3aa826f00f2 0x16c400b8091061e 0x5e0298015008e)))) (q (q (q (w 0x54675833b0191 0x9ac1054027802e 0xab40a9836b036a 0xe4163800516ba) (w 0xcbc3aa826f00f2 0x5400b8027061e 0xb442638112800b 0x2424048866d0a22)) (q (w 0x11c2d8829705f2 0x24043888a430502 0x19040e087af0f5a 0xc40088ad1182) (w 0x4400ac021000a 0x1e4c04989c08023 0x190426487af0f5a 0xc27e80111032))) (q (q (w 0x8a008c015000a 0x1eb44de8a430a26 0x107431f84c90f5e 0x19c4f1833f078e) (w 0x5400880471216 0x4601080050006 0x37446285070055 0x2404001863d0f5a)) (q (w 0x44045891b000a 0x310c0cf82f4802b 0xa4316830f026e 0xa400a80830b62) (w 0x4601080110116 0x1342424015806e 0x132401980b900ca 0x28c0038058802f))))))))) (q (q (q (q (q (q (q (w 0x2ac0888061002e 0x5404b807d018e 0x140408095003a 0x1e008809f0142) (w 0x1c00a801300b1 0x226a002c011000a 0x167c0c840079932 0xe0c31e819d0f5e)) (q (w 0xb1c291802d11ce 0x6b446280630382 0x4645880050016 0x1e1458003000d) (w 0x30f461a801b0509 0x19043d789bd0e22 0xc46b80138382 0x6200ac0110516))) (q (q (w 0xbac0ec821918ce 0x66c2f082810456 0x26f438886fd187a 0x19043d787b50f1e) (w 0x5416881c11012 0xc328800701ee 0x1e45880110516 0xbe400f8b25030d)) (q (w 0x70461a82810bc2 0x1ebc3c7871118aa 0xa4044803b0c82 0x22c40038063000a) (w 0x118419b4007806e 0x152008c00f0aba 0x4e00280970026 0x21440585d70a11)))) (q (q (q (w 0x26200ac5b11886 0x3c19c854f0bb2 0x16c4081836b0022 0x3e405826b04ae) (w 0x9f400a80130075 0x25c0318007000a 0x5bc1414011800e 0x18fc3d787110502)) (q (w 0x19b45e382f907e6 0x1e4a009c0970b62 0xd3c6088a710236 0x2234081836b19a6) (w 0x202c0078afd04d6 0x4400984c704ae 0x16c404b801500c6 0x1e0028007011e))) (q (q (w 0x3e0038021006d 0x3c04d80510039 0x460038021000a 0x294119843501e9) (w 0x2142f3830f00ae 0x4c24880d48027 0x6ac36b8059011a 0x34433687e50b72)) (q (w 0x166a009c30f0042 0x4c405865f03fe 0x84008804f010a 0x14007827d000e) (w 0x7044d88640800b 0x2fc2da8005116e 0x150c09c835d02ce 0x6941ea8193054e))))) (q (q (q (q (w 0x34c1c68127006a 0xfe412d859f100e 0xcdc1cc81cb03ae 0x156440f86270c3e) (w 0x11a40708bb5028a 0x18c02185d30afe 0x1c9411c81f4800f 0x12c0e081d9078a)) (q (w 0x27744de805d0642 0x26dc3da86fd0f5e 0x1b7407e87ad1486 0xa5403186390f6e) (w 0x118c007c0051922 0x4e2003c00b000e 0x6940c984fb0302 0xfe44038035024e))) (q (q (w 0x51440f861f03ae 0x11a419b83910732 0x1ac0708bb50afe 0xdc15e89c30ba6) (w 0x1bc03080cb0142 0x2462003c005000e 0x32c012400b800a 0x18f43d78711137a)) (q (w 0x1ebc4ee83511136 0x4600580030c7a 0x32c002802f116d 0x5da009c0051142) (w 0x4840d58d4102be 0x15641c5826900d2 0x174c2bf846916ae 0x26f45b8800f002b)))) (q (q (q (w 0x3e001863d0f5e 0x223c2df80e705b9 0x5c065800e802f 0x25045218a5f0642) (w 0x18f43d787ad13ba 0x44001801301ba 0x326445c400f800e 0x1c001800f1146)) (q (w 0x1ac2688014801f 0x1bc0e0852f148a 0x20401b80a1000a 0x1c001800f00c2) (w 0x226c08f88d6800f 0x11c005800d0006 0x1e003808b00e6 0x27741a884c70059))) (q (q (w 0x36003863d0f5e 0x1e3c24681b31a69 0x34022863f0f5e 0x170c3d7400d8016) (w 0x18c006400f8c7a 0x460438630801b 0x5141cc81d701a6 0x4e2e9857f176a)) (q (w 0xe7c0698adf0021 0x2ed2008c171027e 0x5e2e980130306 0x31cc099821f0539) (w 0x23b44e18c67019a 0x26f43888a43002e 0x18fc3d787ad0f1e 0x20542ff88b71562)))))) (q (q (q (q (q (w 0x7340bf4019800a 0x9143538041133e 0x1eb438885e10456 0x22dc558863f0f5e) (w 0x3dc1d38005102a 0x249c00c88cb000e 0x1403d800d00c6 0xa0410f85688033)) (q (w 0x31401f801b0386 0x26f4388874908fe 0x1e4c3d787b50f1e 0x6447684b30c7a) (w 0x14031800701ee 0x18c00780148033 0x319a007c019001a 0xbe406788cf0ec6))) (q (q (w 0x201c5b281a9025a 0x174c2e180110b3e 0x1ec31f87af0f1e 0x18fc3d78075000e) (w 0x64031800f001a 0x614452400d800a 0xf14056400f820e 0x18f43d68a43136e)) (q (w 0x26dc3da86fd001e 0x297c19087ad1282 0x3e31e87af13ba 0x233402580b105b9) (w 0x290c1908a5f001e 0x1eb44de89dd1282 0x18c06e863d0f5e 0x6a006c00d0032)))) (q (q (q (w 0x2bd41408403043e 0x22dc55889c31646 0x1e3c47684b3000a 0x3e0028711137a) (w 0xc8452f8a8d0245 0x1ebc3c789dd0e22 0x235a00cc1c1141e 0x11c00fc9d100ea)) (q (w 0x11c005806300e6 0x8601b800d801a 0x4c00b84d10171 0x12c03b847c8047) (w 0x964de872d00ea 0x1da40f2810916f5 0x1b9c02080250df2 0x412386a70ea6))) (q (q (w 0x96c0a5813d0456 0x156426384fb00ca 0xb4538801516ae 0x15fc1d385d301ee) (w 0x1bc04a80050382 0x2840028081003a 0x1c03d80230006 0x84006801d00de)) (q (w 0x131c0bd4001800a 0x319c2cf8010802b 0x1d84521896b178a 0x2400a847b0eb6) (w 0x1ccc08580d701da 0x214c2e981ad058e 0xa1c37881428013 0x134428884a50946))))) (q (q (q (q (w 0x1b7c3518011102e 0x167c2d685ab1486 0x11fc132875b0eca 0x2840e08009017e) (w 0x174c00e806f012a 0x1812004c00500d6 0x460e085ad060a 0x6c2d582310095)) (q (w 0x1ac03789c30022 0xc05080050176 0x8400080bb0012 0x14006800700f6) (w 0x1e02380368003 0x2442000c00d0002 0x44884009800a 0x64457400d800a))) (q (q (w 0x18c000800d100a 0x138c066879a801b 0x402c4011860e 0x12c0614001801a) (w 0x32fc06d80f2801b 0x18f43d68a43136e 0x41d38005124e 0x36190800c802b)) (q (w 0x26f44ee8711002a 0x2a00ac63d0f5e 0x5402380b3003e 0x1c4400680088017) (w 0x18f43d789bd13ba 0x2e031800b002b 0x2c31e800f0f5d 0x1c444ee800c8017)))) (q (q (q (w 0x3631e87af137a 0x5a005c0630016 0xdc009c0130172 0x74037809f09b2) (w 0x5f433c4017800a 0x300c5f187830fa2 0x2540638111062a 0x74037809f09b2)) (q (w 0x445148305000a 0x13640e080170102 0x5e002806f013e 0x27c26c80c7134d) (w 0x28200cc00500de 0x1ec02c8007002e 0x5e002800b0002 0x1bc04a828b0485))) (q (q (w 0x1400e809f00d6 0x136400c8148803f 0x204002806f013e 0x7400b80bb003e) (w 0x2c00380010016 0x27ac52381f8802f 0x8541a8804f0f8a 0x27c26c807b0026)) (q (w 0x2c00e82af00de 0x1400b80030002 0x4c05d801e8027 0x5c001800b0002) (w 0x400580588003 0x21a000c00b000e 0x1e1978b3f16be 0x75c5af8baf0139))))))) (q (q (q (q (q (w 0xcbc59f8163010e 0x249c392891919e6 0x290c4db800100f6 0x18f43d6800d000a) (w 0x232c392814e8017 0x1eb44db891f124e 0x143d789bd13b6 0x18f41d3800b001a)) (q (w 0x3a005c0630002 0x2c31d87af001a 0x52007c0630017 0x3ec007c00f00c6) (w 0x1344589890c8027 0x4c00780090116 0x136c48540098002 0x3c00980090006))) (q (q (w 0x1b943a780308013 0x8ec140822d05f6 0x8d463789bf007a 0x132458e819b187a) (w 0x3e3968711137a 0x2054007808b0015 0x1e243d78907123e 0x400480ef0f6e)) (q (w 0x18c0068063000a 0x3600289110017 0x23fc06080f90c71 0xf40ad400f800a) (w 0x277440283210caa 0x3c04584d114c2 0x40058009001a 0x1e00380368013)))) (q (q (q (w 0x1c444de81e100bd 0x168432a8a5f0f1e 0x1f404a89dd06be 0x14004806f0002) (w 0x3194182801a8017 0x1d7c025847b0476 0x13445dc85b50f8a 0x13c17c8006801b)) (q (w 0x1bc2d08cb10cae 0x8ec02f400f800a 0x1e442d0898d00b6 0x138c27087130ebe) (w 0x28417c841a8027 0x8ec23d4007800e 0x13c05e898d0026 0x1f143af8713000e))) (q (q (w 0x16840068095001e 0x2ce2003c00500de 0x36112818d13ce 0x3e190835f03bd) (w 0x4e18281c318c9 0x1d7c009804b03bd 0x44006800f0f8a 0x1c0408a9b0efe)) (q (w 0x1400e806f012a 0x2c38e87a30fa2 0x1ec004800100fa 0x94401b4007800a) (w 0x1c2005c009000e 0x7403e806f012a 0x360048001000a 0x9bc31881d7010d))))) (q (q (q (w 0xc15780ab00fe 0x24000807b001a 0x2c07d8003800a 0x4c0638d1c8017) (w 0x1e243e28a47012a 0x27c26c86550f92 0x1403780110b42 0x1d7c003808b17e2)) (q (w 0x168426c86550f8a 0x27c037800100fa 0xc00280090016 0x22c063806c8007) (w 0x1d7c52386df0006 0x1f7432a87c50f7e 0x254005809f09b2 0x1bc000807d0b42))) (w 0x2402c80050012 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h32 h42 h43 h44 h49 h50 h52 h58 h59 h61 h64 h84 h90 h96 h107 h114 h123 h125 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u49 := posOk (f:=f) (i:=49) ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mpr h49)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u113 := (R u49 Z2488 49)
  have u57 := Z2912
  have u121 := Z2913
  have u41 := (R u57 (R u49 Z2926 49) 57)
  have u25 := (R u57 (R u49 Z2927 49) 57)
  have u5 := Z3893
  have u69 := Z3894
  have u51 := (R u57 (R u50 (R u49 Z2490 49) 50) 57)
  have u53 := (R u57 (R u50 (R u49 Z2493 49) 50) 57)
  have u33 := (R u57 (R u50 (R u49 Z2496 49) 50) 57)
  have u17 := (R u57 (R u50 (R u49 Z2497 49) 50) 57)
  have good : Claims4 f s2195386 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3923,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1041,(R u6 Z1924 6),Z2862⟩,⟨⟨(R u71 Z303 71),Z4009,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R u26 (R Z1291 u25 25) 26) u58 58),(R (R u42 (R Z2142 u41 41) 42) u58 58),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z551 u44 44),(R Z4142 u53 53),(R Z551 u44 44),(R Z551 u44 44)⟩,Z1490,Z2385,Z3517⟩,⟨(R u71 Z717 71),(R u50 Z1705 50),Z2681,Z3758⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3941,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1086 70),(R u7 Z1965 7),(R Z2907 u128 128)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4030,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1360,Z2280,Z3337⟩,⟨⟨(R Z601 u5 5),Z4164,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1549,Z2412,Z3578⟩,⟨(R u96 Z771 96),(R Z1796 u107 107),(R u50 Z2764 50),Z3825⟩⟩,⟨⟨⟨Z163,(R Z3967 u51 51),Z163,Z163⟩,(R u7 Z1127 7),(R u71 Z2002 71),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u26 Z424 26),Z4069,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u26 Z1391 26),(R Z2326 u125 125),Z3388⟩,⟨(R u6 Z638 6),Z1571,(R (R Z2461 u44 44) u64 64),Z3651⟩,⟨(R u50 (R u26 Z860 26) 50),Z1837,(R Z2801 u114 114),Z3874⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3985,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1176,Z2045,Z3202⟩,⟨⟨(R u43 Z484 43),Z4104,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1457,(R u42 Z2346 42),Z3441⟩,⟨(R u70 Z676 70),(R u96 Z1627 96),(R u50 (R u49 Z2547 49) 50),Z3712⟩,⟨Z954,Z1883,Z2840,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3929 u53 53),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1051 u69 69),(R u70 Z1938 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z311 71),Z4013,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R u26 Z1295 26) u58 58),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z563,Z4146,Z563,Z563⟩,(R Z1505 u32 32),(R u43 Z2389 43),Z3545⟩,⟨(R u71 Z726 71),(R Z1742 u114 114),(R (R Z2697 u84 84) u114 114),Z3762⟩⟩,⟨⟨⟨Z88,(R Z3945 u84 84),Z88,Z88⟩,(R u70 Z1097 70),(R u7 Z1973 7),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z379 1),(R Z4036 u84 84),(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1372 u123 123),(R (R Z2302 u41 41) u61 61),Z3352⟩,⟨Z609,(R Z1555 u32 32),Z2424,Z3591⟩,⟨Z778,Z1800,Z2768,Z3830⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3971,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1142 71),Z2011,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨(R u42 Z434 42),Z4074,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u96 Z1408 96),(R u42 Z2330 42),Z3410⟩,⟨(R u6 Z647 6),Z1576,Z2466,Z3656⟩,⟨(R (R (R Z897 u84 84) u90 90) u114 114),Z1844,Z2806,Z3878⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3991,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u96 Z1198 96),Z2054,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z495,Z4109,Z495,Z495⟩,Z1466,Z2358,Z3469⟩,⟨Z686,(R (R u96 Z1636 96) u128 128),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3718⟩,⟨(R Z974 u52 52),Z1890,Z2845,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3933,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1060 6),(R u70 Z1946 70),Z2889⟩,⟨⟨Z315,Z4018,Z315,Z315⟩,(R (R Z1344 u25 25) u59 59),Z2267,Z3320⟩,⟨⟨Z577,(R Z4156 u51 51),Z577,Z577⟩,Z1516,(R u43 Z2394 43),Z3564⟩,⟨(R u71 Z732 71),Z1746,Z2736,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3951,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1103 70),(R u7 Z1978 7),(R (R (R u121 (R Z2945 u113 113) 121) u123 123) u125 125)⟩,⟨⟨(R u65 Z403 65),(R (R Z4043 u53 53) u84 84),(R u65 Z403 65),(R u65 Z403 65)⟩,(R u26 Z1377 26),Z2307,Z3375⟩,⟨Z616,(R u96 Z1562 96),(R Z2433 u107 107),Z3602⟩,⟨(R u65 Z821 65),(R (R Z1820 u44 44) u52 52),Z2781,Z3860⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3975,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1150 71),Z2023,Z3158⟩,⟨⟨(R (R Z471 u90 90) u106 106),Z4081,(R (R Z471 u90 90) u106 106),(R (R Z471 u90 90) u106 106)⟩,Z1428,(R u42 Z2335 42),Z3427⟩,⟨(R u6 Z653 6),(R u96 Z1614 96),Z2474,Z3666⟩,⟨(R (R Z924 u17 17) u51 51),Z1849,(R (R Z2832 u51 51) u53 53),Z3882⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3999,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u121 Z1257 121),Z2062,Z3211⟩,⟨⟨(R Z522 u107 107),Z4132,(R Z522 u107 107),(R Z522 u107 107)⟩,(R Z1477 u125 125),Z2369,Z3473⟩,⟨(R u7 Z695 7),(R u65 Z1670 65),Z2639,Z3733⟩,⟨Z1004,(R Z1901 u69 69),Z2850,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3937,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1071 6),(R u70 Z1951 70),Z2898⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4026 u51 51),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1350,(R (R Z2271 u106 106) u107 107),Z3328⟩,⟨⟨Z586,(R Z4160 u53 53),Z586,Z586⟩,(R Z1532 u90 90),(R u43 Z2401 43),Z3570⟩,⟨Z752,Z1775,(R Z2750 u125 125),Z3817⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3961,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1118 7),(R u71 Z1994 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z411 65),(R Z4047 u84 84),(R u65 Z411 65),(R u65 Z411 65)⟩,Z1384,Z2317,Z3382⟩,⟨(R Z627 u69 69),(R u96 Z1566 96),(R (R Z2456 u44 44) u64 64),Z3613⟩,⟨(R u65 Z835 65),Z1828,Z2788,Z3864⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3979,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1156 71),Z2034,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z477,Z4086,Z477,Z477⟩,(R (R Z1453 u25 25) u61 61),(R u42 Z2341 42),Z3434⟩,⟨(R u70 Z668 70),(R u96 Z1619 96),(R Z2484 u128 128),Z3696⟩,⟨Z942,(R (R (R Z1875 u5 5) u33 33) u53 53),Z2836,Z3895⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z4005 u53 53),(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1263 u90 90),(R u42 Z2135 42),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z528,Z4137,Z528,Z528⟩,Z1481,(R Z2381 u106 106),Z3509⟩,⟨(R u7 Z703 7),(R u65 Z1684 65),(R Z2645 u123 123),Z3743⟩,⟨Z1034,(R u6 Z1915 6),Z2856,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3924,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1043,(R u6 Z1925 6),Z2869⟩,⟨⟨(R u71 Z308 71),Z4010,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R u26 (R Z1292 u25 25) 26) u58 58),(R (R (R u42 Z2143 42) u44 44) u58 58),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z552 u44 44),Z4143,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1491,Z2386,Z3519⟩,⟨(R u71 Z720 71),(R u50 (R u42 Z1707 42) 50),Z2690,Z3759⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3942,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1089 70),(R u7 Z1967 7),Z2908⟩,⟨⟨Z368,Z4031,Z368,Z368⟩,Z1365,(R (R Z2297 u41 41) u61 61),Z3339⟩,⟨⟨(R Z602 u5 5),Z4165,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1550,Z2416,Z3579⟩,⟨Z772,(R Z1797 u107 107),(R u50 Z2765 50),Z3827⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z3968 u51 51),(R Z188 u84 84),(R Z188 u84 84)⟩,(R u7 Z1129 7),(R u71 Z2003 71),Z3092⟩,⟨⟨(R u42 Z425 42),(R Z4071 u51 51),(R u42 Z425 42),(R u42 Z425 42)⟩,Z1395,(R Z2327 u125 125),Z3390⟩,⟨(R u6 Z641 6),Z1572,Z2462,Z3652⟩,⟨(R u50 (R u26 Z863 26) 50),Z1839,(R Z2802 u114 114),Z3875⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3986,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1187 u32 32),Z2048,Z3203⟩,⟨⟨(R u43 Z487 43),Z4105,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1460,(R u42 Z2348 42),Z3443⟩,⟨(R u70 Z677 70),(R u96 Z1630 96),(R u50 (R u49 Z2548 49) 50),Z3713⟩,⟨Z962,Z1884,Z2841,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3930 u53 53),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1053 u69 69),(R u70 Z1940 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z312 71),Z4014,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1322,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3317⟩,⟨⟨Z574,(R (R Z4153 u51 51) u53 53),Z574,Z574⟩,(R u96 Z1509 96),Z2390,Z3546⟩,⟨(R u71 Z727 71),(R (R Z1743 u106 106) u114 114),(R (R Z2699 u84 84) u114 114),Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3946 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1099 70),(R u7 Z1974 7),(R u121 Z2933 121)⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z4039 u84 84),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R Z1373 u123 123),Z2303,Z3353⟩,⟨Z610,(R Z1558 u32 32),(R Z2429 u107 107),Z3593⟩,⟨(R u96 Z781 96),Z1803,(R u50 Z2770 50),Z3854⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3972,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1144 71),Z2016,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z4075,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,Z1411,Z2331,Z3422⟩,⟨(R u6 Z648 6),Z1578,Z2468,Z3658⟩,⟨Z898,Z1846,Z2814,Z3879⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3992,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u96 Z1204 96),Z2059,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z503,Z4110,Z503,Z503⟩,Z1468,Z2359,Z3470⟩,⟨(R u7 Z688 7),(R (R u96 Z1637 96) u128 128),Z2626,Z3719⟩,⟨(R Z975 u52 52),Z1892,Z2846,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3934,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1063 6),(R u70 Z1947 70),Z2891⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4020,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1345 u25 25) u59 59),Z2268,Z3321⟩,⟨⟨Z578,(R Z4157 u51 51),Z578,Z578⟩,Z1517,(R u43 Z2395 43),Z3566⟩,⟨Z735,(R u43 Z1751 43),Z2742,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3952,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1105,(R u71 Z1988 71),(R u121 Z2973 121)⟩,⟨⟨(R u65 Z405 65),(R Z4044 u84 84),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u26 Z1378 26),Z2309,Z3376⟩,⟨Z618,(R u96 Z1563 96),(R Z2434 u107 107),Z3606⟩,⟨(R u65 Z824 65),(R (R Z1823 u44 44) u52 52),Z2782,Z3861⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3976,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1152 71),Z2025,Z3178⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z4082,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,Z1431,(R u42 Z2336 42),Z3430⟩,⟨(R u70 Z661 70),(R u96 Z1615 96),Z2476,Z3670⟩,⟨Z935,Z1850,Z2833,Z3883⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4000,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u121 Z1258 121),(R u121 Z2107 121),Z3231⟩,⟨⟨(R Z524 u107 107),(R Z4134 u51 51),(R Z524 u107 107),(R Z524 u107 107)⟩,(R Z1478 u125 125),Z2371,Z3500⟩,⟨(R u7 Z697 7),(R u65 Z1673 65),(R (R Z2641 u113 113) u123 123),Z3735⟩,⟨Z1006,Z1905,Z2853,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3938,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1073 6),Z1952,Z2901⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4027 u53 53),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1353,(R (R Z2272 u106 106) u107 107),Z3331⟩,⟨⟨Z590,(R Z4161 u53 53),Z590,Z590⟩,Z1534,Z2406,Z3572⟩,⟨(R Z760 u32 32),Z1778,(R (R Z2751 u113 113) u125 125),Z3818⟩⟩,⟨⟨⟨Z141,Z3962,Z141,Z141⟩,(R u7 Z1120 7),(R u71 Z1997 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z412 65),Z4063,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1385,Z2320,Z3384⟩,⟨(R Z628 u69 69),(R u96 Z1567 96),(R (R Z2458 u44 44) u64 64),Z3620⟩,⟨(R Z840 u113 113),Z1830,Z2793,Z3866⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3980,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1163,Z2039,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u43 Z478 43),Z4087,(R u43 Z478 43),(R u43 Z478 43)⟩,(R (R Z1454 u25 25) u61 61),(R u42 Z2342 42),Z3436⟩,⟨(R u70 Z670 70),(R u96 Z1621 96),(R Z2485 u128 128),Z3707⟩,⟨(R Z945 u84 84),(R (R (R Z1878 u5 5) u33 33) u53 53),Z2837,Z3896⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4006 u53 53),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u26 Z1280 26),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z532,Z4138,Z532,Z532⟩,(R u26 Z1486 26),Z2382,Z3510⟩,⟨(R u7 Z704 7),(R Z1687 u113 113),(R (R Z2646 u113 113) u123 123),Z3749⟩,⟨Z1035,(R u6 Z1918 6),Z2857,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3927 u51 51),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1045,Z1926,Z2875⟩,⟨⟨(R u71 Z309 71),Z4011,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R u26 (R Z1293 u25 25) 26) u58 58),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z553 u44 44),Z4144,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u26 Z1499 26),(R u43 Z2387 43),Z3521⟩,⟨(R u71 Z721 71),(R u50 (R u42 Z1710 42) 50),(R (R Z2695 u84 84) u114 114),Z3760⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3943,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1091 70),(R u7 Z1968 7),(R Z2909 u128 128)⟩,⟨⟨(R u1 Z370 1),(R Z4033 u84 84),(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1370 u123 123),(R (R Z2299 u41 41) u61 61),Z3341⟩,⟨⟨(R Z604 u5 5),Z4166,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1552,Z2418,Z3581⟩,⟨(R u96 Z775 96),(R Z1798 u107 107),(R u50 Z2766 50),Z3828⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z3969 u53 53),(R Z190 u84 84),(R Z190 u84 84)⟩,(R u7 Z1130 7),(R u71 Z2004 71),Z3093⟩,⟨⟨(R u42 (R u26 Z431 26) 42),(R Z4072 u53 53),(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R Z1400 u32 32),(R Z2328 u125 125),Z3403⟩,⟨(R u6 Z642 6),Z1573,Z2463,Z3653⟩,⟨(R (R (R Z895 u84 84) u90 90) u114 114),Z1841,(R Z2804 u114 114),Z3876⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3987,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u96 Z1191 96),Z2049,Z3204⟩,⟨⟨(R u43 Z490 43),(R Z4107 u51 51),(R u43 Z490 43),(R u43 Z490 43)⟩,Z1462,Z2353,Z3445⟩,⟨(R u70 Z679 70),(R u96 Z1634 96),(R u50 (R u49 Z2551 49) 50),Z3715⟩,⟨Z972,Z1886,Z2843,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3931,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1054 u69 69),(R u70 Z1941 70),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z313 71),(R Z4015 u84 84),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1328,(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3318⟩,⟨⟨Z575,(R Z4154 u51 51),Z575,Z575⟩,(R u96 Z1510 96),Z2392,Z3550⟩,⟨(R u71 Z729 71),(R (R Z1744 u106 106) u114 114),Z2729,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3949,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1100 70),(R u7 Z1976 7),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z396 65),(R Z4040 u84 84),(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1374 u123 123),Z2304,Z3372⟩,⟨Z612,(R Z1559 u32 32),(R Z2430 u107 107),Z3596⟩,⟨(R u96 Z784 96),Z1806,(R u50 Z2771 50),Z3858⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3973,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u71 Z1146 71),Z2019,(R (R Z3101 u123 123) u128 128)⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z4076,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,(R u96 Z1420 96),Z2332,Z3424⟩,⟨(R u6 Z650 6),Z1579,Z2470,Z3663⟩,⟨Z903,Z1847,Z2815,Z3880⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3997,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1212 u84 84),Z2060,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z506,Z4111,Z506,Z506⟩,Z1471,Z2363,Z3471⟩,⟨(R u7 Z691 7),(R (R u96 Z1638 96) u128 128),Z2627,Z3722⟩,⟨(R Z976 u52 52),Z1895,Z2847,(R Z3905 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3935,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1067 6),(R u70 Z1949 70),Z2892⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4023,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1346 u25 25) u59 59),Z2269,Z3323⟩,⟨⟨Z579,(R Z4158 u53 53),Z579,Z579⟩,(R u96 Z1522 96),Z2396,Z3568⟩,⟨Z739,(R (R Z1769 u33 33) u51 51),(R (R Z2747 u113 113) u125 125),Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3955,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1110,(R u71 Z1991 71),(R (R (R Z2998 u90 90) u106 106) u114 114)⟩,⟨⟨(R u65 Z408 65),(R Z4045 u84 84),(R u65 Z408 65),(R u65 Z408 65)⟩,(R u26 Z1379 26),Z2311,Z3378⟩,⟨Z622,(R u96 Z1564 96),Z2435,Z3610⟩,⟨(R u65 Z830 65),(R (R Z1824 u44 44) u52 52),Z2783,Z3862⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3977,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1153 71),Z2028,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z473 u90 90) u106 106),(R Z4084 u51 51),(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,(R (R Z1450 u25 25) u61 61),Z2339,Z3432⟩,⟨(R u70 Z664 70),(R u96 Z1616 96),(R Z2482 u128 128),Z3677⟩,⟨Z937,Z1851,Z2834,Z3884⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4003 u51 51),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u121 Z1260 121),(R u121 Z2109 121),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z526 u107 107),(R Z4135 u53 53),(R Z526 u107 107),(R Z526 u107 107)⟩,(R Z1479 u125 125),(R Z2377 u106 106),Z3501⟩,⟨(R u7 Z700 7),(R u65 Z1679 65),(R (R Z2642 u113 113) u123 123),Z3737⟩,⟨(R (R (R Z1027 u5 5) u17 17) u53 53),(R u6 Z1909 6),Z2854,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3939,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1074 6),Z1958,Z2904⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4028,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1354,(R (R Z2273 u106 106) u107 107),Z3333⟩,⟨⟨Z596,Z4162,Z596,Z596⟩,Z1545,Z2410,Z3574⟩,⟨(R Z763 u32 32),Z1784,(R (R Z2752 u113 113) u125 125),Z3823⟩⟩,⟨⟨⟨Z161,Z3963,Z161,Z161⟩,(R u7 Z1124 7),(R u71 Z1999 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z417,Z4065,Z417,Z417⟩,(R u26 Z1389 26),(R Z2323 u125 125),Z3385⟩,⟨Z633,(R u96 Z1569 96),(R Z2459 u64 64),Z3644⟩,⟨(R u26 Z856 26),Z1831,Z2794,Z3868⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3981 u84 84),(R u70 Z274 70),(R u70 Z274 70)⟩,Z1167,Z2042,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z480,Z4088,Z480,Z480⟩,Z1455,Z2343,Z3437⟩,⟨(R u70 Z673 70),(R u96 Z1624 96),(R Z2486 u128 128),Z3708⟩,⟨(R Z947 u84 84),Z1880,Z2838,Z3897⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4007,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u26 Z1281 26),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z533,Z4139,Z533,Z533⟩,(R u26 Z1487 26),(R u43 Z2383 43),Z3512⟩,⟨(R u7 Z706 7),Z1693,Z2678,Z3756⟩,⟨Z1037,(R u6 Z1920 6),Z2858,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z3928 u51 51),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1048,(R u70 Z1935 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z310 71),Z4012,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z560,Z4145,Z560,Z560⟩,(R u26 Z1500 26),(R u43 Z2388 43),Z3524⟩,⟨(R u71 Z723 71),Z1720,(R (R Z2696 u84 84) u114 114),Z3761⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3944,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1093 70),(R u7 Z1971 7),(R Z2910 u128 128)⟩,⟨⟨(R u1 Z373 1),(R Z4034 u84 84),(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1371 u123 123),(R (R Z2301 u41 41) u61 61),Z3351⟩,⟨⟨Z607,Z4167,Z607,Z607⟩,Z1553,Z2422,Z3589⟩,⟨(R u96 Z777 96),Z1799,Z2767,Z3829⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3970 u53 53),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1139 71),Z2005,Z3098⟩,⟨⟨(R u26 Z433 26),Z4073,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u96 Z1407 96),Z2329,Z3408⟩,⟨(R u6 Z644 6),Z1575,Z2465,Z3654⟩,⟨(R (R Z896 u90 90) u114 114),Z1842,(R Z2805 u114 114),Z3877⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3988,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1193,Z2051,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u43 Z493 43),(R Z4108 u53 53),(R u43 Z493 43),(R u43 Z493 43)⟩,Z1465,Z2357,Z3446⟩,⟨Z682,(R (R u96 Z1635 96) u128 128),(R u50 Z2560 50),Z3716⟩,⟨(R Z973 u52 52),Z1889,Z2844,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3932,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1057,(R u70 Z1944 70),Z2886⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4017,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1339,Z2266,Z3319⟩,⟨⟨Z576,(R Z4155 u51 51),Z576,Z576⟩,(R u96 Z1511 96),(R u43 Z2393 43),Z3563⟩,⟨(R u71 Z730 71),(R (R Z1745 u106 106) u114 114),Z2730,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3950,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1102 70),(R u7 Z1977 7),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z399 65),(R (R Z4042 u51 51) u84 84),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1375,Z2306,Z3373⟩,⟨Z613,(R u96 Z1561 96),(R Z2431 u107 107),Z3598⟩,⟨Z787,Z1812,(R Z2777 u53 53),Z3859⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3974,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1148 71),Z2022,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z448,Z4078,Z448,Z448⟩,(R (R Z1425 u84 84) u90 90),(R u42 Z2334 42),Z3425⟩,⟨(R u6 Z651 6),Z1586,Z2472,Z3665⟩,⟨(R (R Z921 u17 17) u51 51),Z1848,(R (R Z2829 u51 51) u53 53),Z3881⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3998,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u121 Z1255 121),Z2061,(R Z3209 u125 125)⟩,⟨⟨Z512,Z4112,Z512,Z512⟩,(R Z1476 u125 125),Z2365,Z3472⟩,⟨(R u7 Z694 7),(R (R u96 Z1639 96) u128 128),Z2630,Z3724⟩,⟨(R Z977 u52 52),(R Z1900 u69 69),Z2849,(R Z3906 u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3936,Z35,Z35⟩,(R u6 Z1069 6),(R u70 Z1950 70),Z2895⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4024,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1349,(R (R Z2270 u106 106) u107 107),Z3327⟩,⟨⟨Z580,(R Z4159 u53 53),Z580,Z580⟩,(R u96 Z1523 96),(R u43 Z2399 43),Z3569⟩,⟨Z746,Z1773,(R (R Z2748 u113 113) u125 125),Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3956,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1116 7),(R u71 Z1993 71),Z3052⟩,⟨⟨(R u65 Z409 65),(R Z4046 u84 84),(R u65 Z409 65),(R u65 Z409 65)⟩,Z1383,Z2315,Z3380⟩,⟨Z625,(R u96 Z1565 96),Z2450,Z3611⟩,⟨(R u65 Z832 65),(R (R Z1825 u44 44) u52 52),Z2787,Z3863⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3978,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1155 71),Z2033,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z474,(R Z4085 u53 53),Z474,Z474⟩,(R (R Z1451 u25 25) u61 61),(R u42 Z2340 42),Z3433⟩,⟨(R u70 Z667 70),(R u96 Z1618 96),Z2483,Z3690⟩,⟨Z939,Z1852,Z2835,Z3885⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4004 u51 51),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u121 Z1261 121),(R (R Z2112 u106 106) u107 107),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z527,Z4136,Z527,Z527⟩,(R Z1480 u125 125),(R Z2380 u106 106),Z3505⟩,⟨(R u7 Z701 7),(R u65 Z1681 65),(R (R Z2644 u113 113) u123 123),Z3739⟩,⟨Z1032,(R u6 Z1912 6),Z2855,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3940,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1077 6),(R u7 Z1962 7),(R Z2906 u128 128)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4029,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1356,Z2276,Z3335⟩,⟨⟨Z599,Z4163,Z599,Z599⟩,Z1547,Z2411,Z3575⟩,⟨(R u96 Z768 96),(R Z1794 u107 107),Z2753,Z3824⟩⟩,⟨⟨⟨Z162,Z3964,Z162,Z162⟩,(R u7 Z1126 7),(R u71 Z2000 71),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z421,Z4068,Z421,Z421⟩,(R u26 Z1390 26),(R Z2325 u125 125),Z3386⟩,⟨(R u6 Z635 6),(R u96 Z1570 96),(R (R Z2460 u44 44) u64 64),Z3645⟩,⟨(R u50 Z858 50),Z1835,(R Z2800 u114 114),Z3873⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3982 u84 84),(R u70 Z275 70),(R u70 Z275 70)⟩,Z1170,Z2043,Z3201⟩,⟨⟨(R u43 Z481 43),Z4089,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1456,Z2345,Z3439⟩,⟨(R u70 Z674 70),(R u96 Z1625 96),(R Z2487 u128 128),Z3710⟩,⟨Z952,Z1881,Z2839,Z3898⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4008,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u26 Z1286 26),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3257⟩,⟨⟨(R Z550 u44 44),(R Z4141 u51 51),(R Z550 u44 44),(R Z550 u44 44)⟩,(R u26 Z1488 26),Z2384,Z3514⟩,⟨(R u71 Z714 71),(R u42 Z1704 42),Z2679,Z3757⟩,⟨Z1039,(R u6 Z1923 6),Z2859,Z3922⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
