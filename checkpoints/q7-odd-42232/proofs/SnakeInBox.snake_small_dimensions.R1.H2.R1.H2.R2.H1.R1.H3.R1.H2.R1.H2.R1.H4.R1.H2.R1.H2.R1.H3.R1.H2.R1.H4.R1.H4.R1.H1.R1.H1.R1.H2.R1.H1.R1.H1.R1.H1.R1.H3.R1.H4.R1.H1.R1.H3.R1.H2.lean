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
private def s2195386 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 131951596797976) (lf 141838207991812) (lf 141838207991812)) (lf 12684992683) (lf 62128917192783) (lf 1711436585126035516)) (node (lf 927837191354318982) (lf 105015642742935) (lf 6241869901) (lf 3244321)) (node (lf 50031738707987) (lf 12819325087) (lf 123709890896033) (lf 3375461)) (node (lf 15100813471) (lf 114912455614601) (lf 1648379043718479918) (lf 16644087928))) (node (node (node (lf 1122437) (lf 123157785346106) (lf 1122437) (lf 1122437)) (lf 7449600047) (lf 8855446076609906966672) (lf 1720444884026638398)) (node (lf 12013707411) (lf 136901614297241) (lf 139103053766861) (lf 3359031)) (node (lf 1286173) (lf 12819341473) (lf 130857454854342) (lf 3408249)) (node (lf 1368103) (lf 129206375243971) (lf 140203773452495) (lf 13422878792))) (node (node (node (lf 7379382255801213173892) (lf 15436824666) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132503030849709) (lf 136904298930377) (lf 3416479)) (node (lf 85772108734596) (lf 102816351084699) (lf 6510338079) (lf 3342663)) (node (lf 14832345237) (lf 945866985711370435) (lf 1117024664621465800) (lf 3383707)) (node (lf 15637815461) (lf 13758980293) (lf 132507057856721) (lf 17046757502))) (node (node (node (lf 918828892453732484) (lf 17047535742) (lf 918828892453732484) (lf 918828892453732484)) (lf 3825508373) (lf 122610379350171) (lf 3260687)) (node (lf 18143619768341) (lf 12685107357) (lf 1144037465621479630) (lf 3408215)) (node (lf 14966595743) (lf 127007486173379) (lf 8389500973) (lf 12214902838)) (node (lf 129205167038635) (lf 6375989319) (lf 3080313) (lf 1917073)))) (node (node (node (node (lf 1204359) (lf 102266795671606) (lf 1204359) (lf 1204359)) (lf 12684992677) (lf 62128917192777) (lf 139104664395965)) (node (lf 401425) (lf 855785096552431766) (lf 68725718605853) (lf 3227943)) (node (lf 102815008792731) (lf 17114325175) (lf 1013431976714764448) (lf 3506533)) (node (lf 15100813465) (lf 128106595131529) (lf 132507192090831) (lf 17046741118))) (node (node (node (lf 1105927) (lf 136351925076026) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 14698569875) (lf 17114710206)) (node (lf 14161207443) (lf 16711622809) (lf 1135030266232520908) (lf 3522871)) (node (lf 4093911069) (lf 12685090977) (lf 1071984270166769830) (lf 3506553)) (node (lf 15503515811) (lf 129207314800843) (lf 8855513644349823500462) (lf 15033491552))) (node (node (node (lf 630789) (lf 138553095848026) (lf 630789) (lf 630789)) (lf 1450157) (lf 136354476007624) (lf 3383707)) (node (lf 2080579607) (lf 846779546229620890) (lf 8523604059) (lf 3457353)) (node (lf 2214846487) (lf 630853) (lf 131407411765419) (lf 3506559)) (node (lf 828759099600830600) (lf 14832771277) (lf 1085498367919587504) (lf 12215001142))) (node (node (node (lf 253959) (lf 17047568510) (lf 253959) (lf 253959)) (lf 169328817504276) (lf 122610245066907) (lf 3391763)) (node (lf 10330428900450345582600) (lf 16980091053) (lf 1144036915530023070) (lf 3359067)) (node (lf 12819095703) (lf 1646665) (lf 139104127639757) (lf 13422862408)) (node (lf 129205167022243) (lf 14027448519) (lf 25233924152) (lf 16644186232)))) (node (node (node (node (lf 1597587) (lf 15436529718) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 123709085573321) (lf 139104597278908)) (node (lf 1450129) (lf 8120639543) (lf 68725987057741) (lf 3178801)) (node (lf 120409073885339) (lf 140200551866551) (lf 892997) (lf 3342703)) (node (lf 11476983971) (lf 8560226109437932765320) (lf 132507192058031) (lf 1187975))) (node (node (node (lf 581639) (lf 123158724870216) (lf 581639) (lf 581639)) (lf 12819226791) (lf 22817570836) (lf 3162371)) (node (lf 1677893651) (lf 1414163272302936090) (lf 1135030266232406172) (lf 3522875)) (node (lf 6241624093) (lf 104466222612640) (lf 16175145191) (lf 3375485)) (node (lf 127005338427555) (lf 1679437) (lf 62129856946257) (lf 1917063))) (node (node (node (lf 1417361) (lf 131956428636256) (lf 1417361) (lf 1417361)) (lf 12550856883) (lf 1794139) (lf 3195149)) (node (lf 84022336846697872777953286) (lf 4094124061) (lf 8523603999) (lf 3178833)) (node (lf 4228112411) (lf 112163408068740) (lf 130857655943338) (lf 1089543)) (node (lf 1044936280432230536) (lf 15906611405) (lf 1085497268139327664) (lf 13422960712))) (node (node (node (lf 1433745) (lf 138555109113976) (lf 1433745) (lf 1433745)) (lf 1396149973103861798) (lf 999920078253867162) (lf 3490073)) (node (lf 6789122479188201341064) (lf 69823216705591) (lf 12986944728738600452128) (lf 3342685)) (node (lf 1318945) (lf 12101424440460528091144) (lf 1135039063399416012) (lf 15033475168)) (node (lf 7315234859) (lf 14966972619) (lf 136905574121656) (lf 17046839422)))) (node (node (node (node (lf 73733) (lf 138550679928886) (lf 73733) (lf 73733)) (lf 4228243499) (lf 132506252353741) (lf 69826438225983)) (node (lf 1812127763) (lf 12416639129) (lf 105181121531399715726917660) (lf 3391797)) (node (lf 120409073868947) (lf 140200551833759) (lf 195720318058532) (lf 3457393)) (node (lf 1351717) (lf 1663051) (lf 131407411994831) (lf 12214919222))) (node (node (node (lf 1630343) (lf 136352864600136) (lf 1630343) (lf 1630343)) (lf 1450033) (lf 22952001558) (lf 3227907)) (node (lf 204821) (lf 103916399648923) (lf 69825498701915) (lf 3277119)) (node (lf 14832345243) (lf 13356277955) (lf 136905372803273) (lf 3473789)) (node (lf 11879637129) (lf 6241755205) (lf 1657386792527724592) (lf 16644104312))) (node (node (node (lf 1679493) (lf 1917158) (lf 1679493) (lf 1679493)) (lf 12550824083) (lf 1558296054712582170) (lf 3326221)) (node (lf 711652314142883974) (lf 8389107757) (lf 140202833862863) (lf 3473749)) (node (lf 6375858207) (lf 1468216364308684806) (lf 7584194605) (lf 1089553)) (node (lf 102816082665643) (lf 6376005711) (lf 16376283314) (lf 15033573472))) (node (node (lf 1695879) (lf 105015777091751) (lf 1810525) (lf 3244315)) (node (lf 7969822190145161576584) (lf 69823216672799) (lf 123710025179345) (lf 3440993)) (node (lf 10625756950164884652048) (lf 128106595147973) (lf 1135039063399170220) (lf 1917061)) (node (lf 4094009381) (lf 16040845519) (lf 2072701) (lf 119856968712216))))) (node (node (node (node (node (lf 1204357) (lf 136349643374616) (lf 1204357) (lf 1204357)) (lf 15906218155) (lf 53331750395977) (lf 1711436585126035516)) (node (lf 1187857) (lf 855785096552530086) (lf 8389369947) (lf 3277089)) (node (lf 10404224882845128286226) (lf 17114325179) (lf 123709622460577) (lf 3391845)) (node (lf 10805813401) (lf 119310502125705) (lf 1648386740299874350) (lf 16912449541))) (node (node (node (lf 1220741) (lf 15436562490) (lf 1220741) (lf 1220741)) (lf 11879702699) (lf 8855446076609906933904) (lf 1720444884026638398)) (node (lf 14161191059) (lf 1515673) (lf 139103053766813) (lf 3408183)) (node (lf 1946378261) (lf 12819308705) (lf 130857454854310) (lf 3424633)) (node (lf 161631296610310) (lf 129207314784459) (lf 140203773452463) (lf 14630469639))) (node (node (node (lf 237585) (lf 15705260122) (lf 237585) (lf 237585)) (lf 1450159) (lf 123709622395033) (lf 3449251)) (node (lf 1237015) (lf 855787295844221098) (lf 69825498701903) (lf 3375433)) (node (lf 14832607389) (lf 1613893) (lf 131407546245323) (lf 3408255)) (node (lf 15637880997) (lf 14832738507) (lf 132507057660081) (lf 10200743953))) (node (node (node (lf 253969) (lf 16108044400) (lf 253969) (lf 253969)) (lf 169328817668132) (lf 121510733439179) (lf 3293455)) (node (lf 10330428900450345598996) (lf 16980091067) (lf 1008928926708908190) (lf 3424599)) (node (lf 10671579287) (lf 927851487757353094) (lf 139104396091627) (lf 12482723845)) (node (lf 102816082649251) (lf 7449731143) (lf 25233924152) (lf 16107044881)))) (node (node (node (node (lf 1335431) (lf 109963377180726) (lf 1335431) (lf 1335431)) (lf 15906218149) (lf 101553310987325458780586000) (lf 139104127525053)) (node (lf 663569) (lf 855784546461073558) (lf 6510321741) (lf 3162411)) (node (lf 120407194837147) (lf 17114325167) (lf 1013431976714698912) (lf 3162479)) (node (lf 8264866511433774596240) (lf 128107668971721) (lf 132507192090799) (lf 139271))) (node (node (node (lf 73735) (lf 138550948364346) (lf 73735) (lf 73735)) (lf 11745452199) (lf 6241689621) (lf 17114579134)) (node (lf 12013756563) (lf 1531963) (lf 1008927827197264028) (lf 3359035)) (node (lf 6241394717) (lf 12685025441) (lf 130857387475110) (lf 3539321)) (node (lf 12282355879) (lf 129207314768067) (lf 9372026984762365821102) (lf 1884167))) (node (node (node (lf 630829) (lf 139652607492186) (lf 630829) (lf 630829)) (lf 16174686381) (lf 123159866572952) (lf 3178761)) (node (lf 3691192343) (lf 855786745484361882) (lf 6376087583) (lf 3490121)) (node (lf 4228128799) (lf 112713432342723) (lf 130857723322570) (lf 3539327)) (node (lf 1044936280432230564) (lf 15906513101) (lf 8892402629997261095088) (lf 12482723857))) (node (node (node (lf 385055) (lf 136355548954736) (lf 385055) (lf 385055)) (lf 1387141674337337364) (lf 122610245001371) (lf 3490067)) (node (lf 119307817394327) (lf 16980091037) (lf 1843297) (lf 3391835)) (node (lf 14966579351) (lf 44535120453701) (lf 139104127639725) (lf 14630469637)) (node (lf 837765199746654370) (lf 14966989007) (lf 136905641107641) (lf 16912449553)))) (node (node (node (node (lf 1597603) (lf 15704965174) (lf 1597603) (lf 1597603)) (lf 3288719399) (lf 132505178595529) (lf 139104060407996)) (node (lf 1712273) (lf 66524279136281) (lf 68725987057693) (lf 3211569)) (node (lf 102815008776339) (lf 140200551866543) (lf 892965) (lf 3375473)) (node (lf 12013854883) (lf 8560262138234951729288) (lf 140203907735759) (lf 10200743943))) (node (node (node (lf 1122439) (lf 15436677192) (lf 1122439) (lf 1122439)) (lf 16040452263) (lf 186923151294484) (lf 3187075)) (node (lf 1677893651) (lf 1414164371814563866) (lf 1826911) (lf 3178813)) (node (lf 10805813403) (lf 104466222547104) (lf 136904835915977) (lf 3391869)) (node (lf 127005875298467) (lf 5167996997) (lf 1657386792662171728) (lf 16107044871))) (node (node (node (lf 1679505) (lf 136354475212896) (lf 1679505) (lf 1679505)) (lf 12282388643) (lf 52233044189211) (lf 3244301)) (node (lf 87421443301523) (lf 8389107771) (lf 123710025195727) (lf 3375445)) (node (lf 6375596059) (lf 112163609419908) (lf 1941613) (lf 1106053)) (node (lf 1044936280432214152) (lf 8707854109071898132676) (lf 2007251) (lf 14630469649))) (node (node (node (lf 1695889) (lf 139654620758136) (lf 1695889) (lf 1695889)) (lf 1396149973103861782) (lf 999920078253801626) (lf 3522841)) (node (lf 7969714099905612644488) (lf 69823216705583) (lf 1585320401457250336) (lf 3318163)) (node (lf 53328528793625) (lf 1477220814650114056) (lf 1135039063399415980) (lf 1884165)) (node (lf 3288703013) (lf 16040714443) (lf 136905573990584) (lf 100065759117336)))) (node (node (node (node (lf 172037) (lf 139650191573046) (lf 172037) (lf 172037)) (lf 7449468971) (lf 132506252353737) (lf 210015244632158)) (node (lf 1234000593027235859) (lf 16711622839) (lf 123709890977997) (lf 3424565)) (node (lf 837756402579759250) (lf 9371806279240076607646) (lf 131407277777063) (lf 3482023)) (node (lf 368677) (lf 181424653697099) (lf 131407411994799) (lf 12482723847))) (node (node (node (lf 1122313) (lf 138551887888456) (lf 1122313) (lf 1122313)) (lf 1369121227842879504) (lf 22951804950) (lf 3260675)) (node (lf 237589) (lf 105015911276715) (lf 53332690034719) (lf 3350935)) (node (lf 12684894365) (lf 13624713411) (lf 16712081641) (lf 3506557)) (node (lf 15637815463) (lf 7315497029) (lf 132507192107217) (lf 16912449543))) (node (node (node (lf 1417373) (lf 16108011632) (lf 1417373) (lf 1417373)) (lf 837769598262853778) (lf 1558297154224209946) (lf 3162383)) (node (lf 819738705199775878) (lf 8389107741) (lf 140202833862815) (lf 3490133)) (node (lf 10805829787) (lf 113812943986883) (lf 68727060930637) (lf 1187973)) (node (lf 129204361732267) (lf 7449747535) (lf 16980582645) (lf 1884177))) (node (node (lf 1433759) (lf 105015777091735) (lf 6510321755) (lf 3277083)) (node (lf 7969822190145161560200) (lf 11732412989545260630046) (lf 123710025179297) (lf 3473761)) (node (lf 123705863954589) (lf 110514274869385) (lf 1957999) (lf 16107044869)) (node (lf 7315365933) (lf 8781650092566125297862) (lf 208915598770268) (lf 123155503644696))))) (node (node (node (node (node (lf 1335429) (lf 138548666662936) (lf 1335429) (lf 1335429)) (lf 12685025453) (lf 62127843418185) (lf 139104664527069)) (node (lf 139273) (lf 855785096552530070) (lf 6241869853) (lf 3162407)) (node (lf 10404368998033204142098) (lf 12819292335) (lf 1013431976714764496) (lf 3424613)) (node (lf 123705863938201) (lf 128107132035269) (lf 132507192090855) (lf 16912523388))) (node (node (node (lf 1351813) (lf 15704997946) (lf 1351813) (lf 1351813)) (lf 11879702695) (lf 8855446076609772716176) (lf 140203773386943)) (node (lf 10403111059) (lf 2039993) (lf 139103322218701) (lf 3424567)) (node (lf 4093878299) (lf 12819243169) (lf 1071984270166769830) (lf 3449251)) (node (lf 11745419427) (lf 120410416439491) (lf 9372026984762366017742) (lf 14630838362))) (node (node (node (lf 368657) (lf 131956025983066) (lf 368657) (lf 368657)) (lf 16174686383) (lf 136904298930329) (lf 3482023)) (node (lf 30238247673875) (lf 855787295844221082) (lf 69825498701855) (lf 3408201)) (node (lf 8117414157133615939732) (lf 5167980613) (lf 131407546245291) (lf 3441023)) (node (lf 15637881009) (lf 15906480331) (lf 132506789224625) (lf 10201735192))) (node (node (node (lf 385041) (lf 16644915320) (lf 385041) (lf 385041)) (lf 169328817668116) (lf 121510733439131) (lf 3326223)) (node (lf 10330428896601853558792) (lf 139100906021037) (lf 1144037465621479582) (lf 3490135)) (node (lf 12819095707) (lf 1035941177416278150) (lf 132507057873101) (lf 12483338298)) (node (lf 129204361715875) (lf 7449862223) (lf 25233924152) (lf 16107315312)))) (node (node (node (node (lf 1597575) (lf 119858981978166) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 114912858317001) (lf 139104597410012)) (node (lf 1187977) (lf 1515577) (lf 8389402717) (lf 3244331)) (node (lf 102814874558611) (lf 17114325151) (lf 1013431976446263456) (lf 3285391)) (node (lf 11208532131) (lf 8560262142083443769540) (lf 140203907735783) (lf 1187847))) (node (node (node (lf 188423) (lf 139650460008506) (lf 188423) (lf 188423)) (lf 12819226795) (lf 22817767492) (lf 140203706269886)) (node (lf 7748434236364146507923) (lf 1414164371881812010) (lf 1135030266232520860) (lf 3391803)) (node (lf 4093878293) (lf 855787295642878112) (lf 136905372803303) (lf 3187075)) (node (lf 15503581351) (lf 981897982156300482) (lf 9372026984762097385646) (lf 1884295))) (node (node (node (lf 9887797121271134814212) (lf 15436873824) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16174686381) (lf 136354476007576) (lf 3211529)) (node (lf 3691175955) (lf 1548349) (lf 69825364451407) (lf 3195211)) (node (lf 6375612447) (lf 918844288368394372) (lf 130857723322538) (lf 57349)) (node (lf 1044931881714614408) (lf 14832738501) (lf 1085498367919390896) (lf 12483436602))) (node (node (node (lf 9961593105864873607174) (lf 138554572243056) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1499191) (lf 120410684874907) (lf 3522835)) (node (lf 119307280507017) (lf 1135011022429847708) (lf 1585320401457348688) (lf 3440987)) (node (lf 14966841503) (lf 40136939708425) (lf 139104396091597) (lf 14630821978)) (node (lf 1053937981860438178) (lf 16040730831) (lf 136904835801273) (lf 16912621692)))) (node (node (node (node (lf 873787397950718084) (lf 131953610063926) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 132506252353743) (lf 1139544861982818492)) (node (lf 1543675923) (lf 8120639513) (lf 8389369933) (lf 3309873)) (node (lf 120407194820755) (lf 140200551866527) (lf 565285) (lf 3408241)) (node (lf 12013887651) (lf 8560262142083443769480) (lf 140203907735727) (lf 10201653272))) (node (node (node (lf 1237127) (lf 15705112648) (lf 1237127) (lf 1237127)) (lf 16040583343) (lf 186923151294484) (lf 3195139)) (node (lf 172051) (lf 105016045559963) (lf 6510338139) (lf 3277117)) (node (lf 10537361557) (lf 104465954111648) (lf 16712016103) (lf 3416479)) (node (lf 8486322024707295297670) (lf 5436448837) (lf 1657386792662171696) (lf 16107233392))) (node (node (node (lf 1286277) (lf 138553498501216) (lf 1286277) (lf 1286277)) (lf 12282388627) (lf 1558297154291458122) (lf 3260685)) (node (lf 100615582834835) (lf 68723570860077) (lf 140202833862875) (lf 3391829)) (node (lf 4228112407) (lf 1630279) (lf 8389533805) (lf 139269)) (node (lf 1400875) (lf 1695823) (lf 2007219) (lf 14630920282))) (node (node (node (lf 1302663) (lf 139654889193596) (lf 1302663) (lf 1302663)) (lf 1396146674501730326) (lf 990912328639266970) (lf 3162395)) (node (lf 7969822190145161576596) (lf 69823216705567) (lf 1585320401323032608) (lf 3375457)) (node (lf 53328528777241) (lf 1477224663142154248) (lf 1080994218401956012) (lf 1884293)) (node (lf 4094042157) (lf 14966972615) (lf 1121530463204868280) (lf 102264782405656)))) (node (node (node (node (lf 303109) (lf 109963645616186) (lf 303109) (lf 303109)) (lf 4228243495) (lf 8265082710607389065360) (lf 210015244632126)) (node (lf 10134659219) (lf 12416639129) (lf 139103322218715) (lf 3473717)) (node (lf 981871590655615122) (lf 12819341497) (lf 128108608413863) (lf 3252619)) (node (lf 11611185315) (lf 129206509478091) (lf 140203773485263) (lf 12483354682))) (node (node (node (lf 9739988966106397196292) (lf 139651399532616) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1369155862660481040) (lf 188022797156374) (lf 3326211)) (node (lf 86321931657363) (lf 105015911276699) (lf 6510338127) (lf 3547567)) (node (lf 14832378013) (lf 13624729795) (lf 16175145161) (lf 3539325)) (node (lf 12416508041) (lf 7315628109) (lf 132507192074449) (lf 16912539772))) (node (node (node (lf 1679517) (lf 16644882552) (lf 1679517) (lf 1679517)) (lf 4094107685) (lf 122610379350227) (lf 3211535)) (node (lf 819742003734659206) (lf 11658900734477227884572) (lf 140202699612367) (lf 3539285)) (node (lf 10805829783) (lf 127007083520195) (lf 68727060930605) (lf 10201636888)) (node (lf 102815948431523) (lf 5302214727) (lf 16913465589) (lf 1884305))) (node (node (lf 1695903) (lf 105015642841239) (lf 68725987057755) (lf 3178785)) (node (lf 1269787) (lf 12819325111) (lf 123710025113761) (lf 3490145)) (node (lf 10805829785) (lf 119311039013063) (lf 69826572574799) (lf 16107217008)) (node (lf 11879686315) (lf 1712209) (lf 208915598770236) (lf 15436283928))))) (node (node (node (node (node (lf 1597573) (lf 139648178307096) (lf 1597573) (lf 1597573)) (lf 15906250925) (lf 62128917192781) (lf 139104664527037)) (node (lf 270353) (lf 828762948696850582) (lf 68725718605901) (lf 3211559)) (node (lf 10404369013426501156891) (lf 12819292319) (lf 8302034753247350751392) (lf 3457381)) (node (lf 15100813469) (lf 128107668906181) (lf 140203907735787) (lf 17046683653))) (node (node (node (lf 1613957) (lf 131953878499386) (lf 1613957) (lf 1613957)) (lf 12819243183) (lf 14698569923) (lf 17114710238)) (node (lf 12013723795) (lf 16711622809) (lf 139103322218653) (lf 3506487)) (node (lf 2214830101) (lf 12685090993) (lf 127558852591782) (lf 3473785)) (node (lf 12282290339) (lf 129206509461699) (lf 9372026984762366017710) (lf 15033171975))) (node (node (node (lf 630801) (lf 136354072559706) (lf 630801) (lf 630801)) (lf 16174686383) (lf 136903761928345) (lf 3514795)) (node (lf 1677910035) (lf 855787295844155546) (lf 6376087631) (lf 3424585)) (node (lf 1302559) (lf 598085) (lf 130307900137643) (lf 3473791)) (node (lf 15637815433) (lf 14027432133) (lf 1085498367919587536) (lf 12214255633))) (node (node (node (lf 647185) (lf 16913350780) (lf 647185) (lf 647185)) (lf 169328549068820) (lf 121510733373595) (lf 3358995)) (node (lf 10330428900450345598984) (lf 139100906021021) (lf 1144037465621381278) (lf 3539287)) (node (lf 14966579355) (lf 1035941177349128326) (lf 132507057873069) (lf 13422362629)) (node (lf 129205167055019) (lf 14027448523) (lf 25233924152) (lf 16643981329)))) (node (node (node (node (lf 1335443) (lf 123157516910646) (lf 1335443) (lf 1335443)) (lf 8707709976289488486564) (lf 123709085573325) (lf 139104597409980)) (node (lf 1319057) (lf 3825655833) (lf 6510321693) (lf 3309867)) (node (lf 120407060603027) (lf 105015911309487) (lf 1013430876934635680) (lf 3309935)) (node (lf 11476967587) (lf 7969930299079227113608) (lf 132507192058063) (lf 1105937))) (node (node (node (lf 319495) (lf 119860189937736) (lf 319495) (lf 319495)) (lf 16040452267) (lf 22817767444) (lf 140203706269886)) (node (lf 1220629) (lf 1414164371881811994) (lf 1135028616763637916) (lf 3440955)) (node (lf 6241361941) (lf 104466222612656) (lf 132506789404873) (lf 3219847)) (node (lf 15503646887) (lf 1053955576194228418) (lf 1974385) (lf 1916935))) (node (node (node (lf 1286289) (lf 15705309280) (lf 1286289) (lf 1286289)) (lf 1974449) (lf 136354006106264) (lf 3178765)) (node (lf 3691241495) (lf 4094124077) (lf 8523604047) (lf 3244363)) (node (lf 2080595991) (lf 109964384813188) (lf 129758144315562) (lf 1105925)) (node (lf 1044936279761125512) (lf 15906480325) (lf 1085498367650955440) (lf 13422362641))) (node (node (node (lf 1302673) (lf 139654083887216) (lf 1302673) (lf 1302673)) (lf 34638441930775) (lf 999920078253867210) (lf 3227927)) (node (lf 119307817394313) (lf 1564735) (lf 1585320401457348640) (lf 3490139)) (node (lf 8191210140627843104918) (lf 1477224663142154308) (lf 139104396091565) (lf 15033171973)) (node (lf 1417261) (lf 13893198023) (lf 136905574121688) (lf 17046683665)))) (node (node (node (node (lf 1089541) (lf 136351656640566) (lf 1089541) (lf 1089541)) (lf 3154468903) (lf 123709085556937) (lf 2089087)) (node (lf 1812111379) (lf 1515703) (lf 8389369885) (lf 3375413)) (node (lf 120409073901723) (lf 140200551833775) (lf 7315431461) (lf 3441009)) (node (lf 801734203301724323) (lf 8560262142083443753096) (lf 140203773485287) (lf 12214255623))) (node (node (node (lf 1368199) (lf 131954818023496) (lf 1368199) (lf 1368199)) (lf 8781505959783715651750) (lf 22952001606) (lf 3219847)) (node (lf 1946361877) (lf 103916399648939) (lf 53332690034767) (lf 3162431)) (node (lf 12684861595) (lf 103366442483872) (lf 15638257865) (lf 3441021)) (node (lf 11879637157) (lf 6241787981) (lf 1657386792661942320) (lf 16643981319))) (node (node (node (lf 1417349) (lf 139653010145376) (lf 1417349) (lf 1417349)) (lf 12550824099) (lf 1558297154291458074) (lf 3293453)) (node (lf 100615985504407) (lf 68723570860061) (lf 123710025195679) (lf 3424597)) (node (lf 6375596055) (lf 5302198343) (lf 7584194637) (lf 1187845)) (node (lf 163830319906859) (lf 5436465223) (lf 1728691) (lf 15033171985))) (node (node (lf 1433735) (lf 1396149973036613654) (lf 999919527894007962) (lf 3195163)) (node (lf 7969822186296669536392) (lf 69823216672815) (lf 123710025212121) (lf 3408225)) (node (lf 10625473221738958618640) (lf 1477224663142137864) (lf 1135037413930401964) (lf 1916933)) (node (lf 7315267629) (lf 16040714439) (lf 136904768684216) (lf 109961363914776)))) (node (node (node (node (lf 565253) (lf 119859250413626) (lf 565253) (lf 565253)) (lf 7449468967) (lf 8855378520966094717072) (lf 210015244501054)) (node (lf 10403094675) (lf 16711622839) (lf 123709890977949) (lf 3506485)) (node (lf 981886983952629915) (lf 12819341489) (lf 131407143297191) (lf 3375481)) (node (lf 94569074278532) (lf 120410282221763) (lf 140203773485231) (lf 13422362631))) (node (node (node (lf 13490135177) (lf 123159932829786) (lf 13490135177) (lf 13490135177)) (lf 11879702701) (lf 188022797156374) (lf 3350935)) (node (lf 85771907383428) (lf 105015911211163) (lf 8523620447) (lf 3227975)) (node (lf 12684861589) (lf 14161633475) (lf 16712016073) (lf 3359103)) (node (lf 15637880999) (lf 14027432139) (lf 132507191877809) (lf 17046683655))) (node (node (node (lf 1679533) (lf 16913318012) (lf 1679533) (lf 1679533)) (lf 4094107669) (lf 122610379350219) (lf 3244303)) (node (lf 1253401) (lf 12685107373) (lf 140202699612319) (lf 3359063)) (node (lf 12819112095) (lf 127007486189767) (lf 8389501005) (lf 12214255621)) (node (lf 129204227498147) (lf 7449731147) (lf 2039929) (lf 1916945))) (node (node (lf 1695919) (lf 100617327796375) (lf 53332555816989) (lf 3211553)) (node (lf 50031738724379) (lf 12819325103) (lf 123709890961617) (lf 3514795)) (node (lf 123705863954585) (lf 128107132035271) (lf 69826572574767) (lf 16643981317)) (node (lf 11611234469) (lf 62127843434569) (lf 208915598639164) (lf 15704719384))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21de08d800300c1 0x3e243cc1af0a4d 0xcec2a5487b853a 0x21fe321873690fb) (w 0x197403648818bf6 0x18d4397865c9107 0xd02442c00100da 0xd1c4184887874a)) (q (w 0x222e178861c9113 0x22362b5856900c1 0x1782447c72d0da1 0x224e32488918e3e) (w 0x1a82447c88f0cb5 0x225e38f88958e82 0x134318872d0c9d 0x2ec44dc0011133))) (q (q (w 0xeac2a7489d816a 0x22863188000913f 0x134328c6370ca1 0x65a452c65d1147) (w 0xf1403048a78462 0x22a62a68551041a 0x182455c2e71119 0x109c00a48ad8942)) (q (w 0x66c44c48af8852 0x192436948998002 0x190434c82649163 0xb142ea860e9167) (w 0x1b7a2a2c5450c4a 0x10e421788b59162 0x9ca45cc0b9116f 0x191438348bb8196)))) (q (q (q (w 0x22fe08c8470917b 0x1c82460c0b90ff5 0x164c31348c38e6a 0xd541a18340918b) (w 0xa8406c48c7885a 0xb2a464c28b0506 0x8d404048cb83c6 0x233e2c28550919b)) (q (w 0x23460d485350a4d 0x202469c1e90aa1 0x233246ac5a307ee 0x18d400048cd87ee) (w 0x11142f946358c6e 0x235e16982628c6f 0x179c461c8c30d31 0x236e2c685ce91b3))) (q (q (w 0x197c46ec71d0d7d 0x1b8c392874491bf 0x238e14d85f291c3 0x239600e801b04cd) (w 0x17a2473c5d50c19 0x192435548e98e3e 0x23ae14d85f08d57 0x1c7434448ed8bb6)) (q (w 0x95412980148d13 0x1c8c392871691df 0x23ce3a0873e91e3 0x23de30e88f58e3e) (w 0x1b5234ec8bd0d39 0x1bfc34f48f98e6a 0x1b6247ec6db11f7 0x1c1e21887070e36))))) (q (q (q (q (w 0x99a47fc6470db5 0x179c39087350d32 0x240e47a85e49203 0x1792482c2e900c1) (w 0x1b5432089078e42 0x742485c4311213 0x2402486c2a5049e 0x11da480c01d0036)) (q (w 0x2364131490f8756 0x244e25c861e9223 0x10c248ac4b30c3d 0x1a5a48bc01f0036) (w 0x1cd4399491991e6 0x17fc48ec7211237 0x1634314491f8bd2 0x248e24684349243))) (q (q (w 0x14d4492c2a50be1 0x24a61288284924f 0x186a495c24f0669 0xf8c30d492d8afa) (w 0x23d430f492f886e 0xb8c16249318bca 0x24d625f89309267 0x19da499c2511265)) (q (w 0x41432e86778e5e 0xb34308493780da 0x187249dc4791273 0x19d249ec61f07ca) (w 0x12cc49846758e5a 0x24fe32187229263 0x182338c6ff0ce1 0x1cd438149418ade)))) (q (q (q (w 0x240e481861a8e07 0x1cd434c49438966 0x191c39485e48d33 0x25161ed861a8c8f) (w 0x1be2458c8b10e7d 0x8c404049478c86 0x186c47986f49293 0x224e449873e9297)) (q (w 0x187a4a6c5a10c4d 0x6bc291494f897e 0x24a617e892892a3 0x1b5a4a9c9270ee5) (w 0x21fc34d495590fe 0x25662b6894092af 0x13ca4adc1190595 0x17ea4aec4090966))) (q (q (w 0x1cd437b495f8aaa 0x13ca4b1c6d512c3 0xb4c15749658812 0x25a6177894e92cf) (w 0x18fe036863f0cc9 0x199600f801b1245 0x2512491c2430659 0x15542fe494587b2)) (q (w 0x198438686b892d7 0x13b235cc06d05f6 0x25b620486d7128e 0x10da4b7c7410dbd) (w 0x1c943714971916a 0x25d6470843692e7 0x253a4bbc4bf129e 0x189a4bcc6490e7e)))))) (q (q (q (q (q (w 0x23cc398497b8b0e 0x10da4bfc5fb12fb 0x188a4c0c6490dbe 0x1c824c1c6490e7e) (w 0xbc44a7498591f2 0x26261aa852a930f 0x14aa4c5c4b509dd 0x62407c498d8342)) (q (w 0x191439385e0931f 0x1c6c36449918d92 0x264e49f85e08d93 0x17824cac8930c3d) (w 0x266632089978e42 0x2676218899b8daa 0x24024cfc99b122d 0x93c19749018522))) (q (q (w 0x4f41e889409343 0x268e2bd861a9283 0x263a4d2c35f0a41 0xc24315498f8546) (w 0xfcc1f385ce934f 0x22b625188ac9353 0x26ae0ae81690665 0x183430782e91159)) (q (w 0x26be1758610935b 0x15bc2b688ad00c2 0x16442e749b1935a 0x26d61e683509367) (w 0xf4403084a70aed 0x26e614b8282936f 0x26ee2c881b10a45 0x742482c2eb1209)))) (q (q (q (w 0x26fe14b89bd835e 0x21924e0c2cd066d 0xd424e1c85d0b0a 0x1c3a4e2c33b0782) (w 0x1b42c086630de6 0x271e1c887d08e1f 0x17ec4ccc9990e65 0x272e18483349393)) (q (w 0x273639d88ff085d 0x22824e7c9cb0f91 0x12344e448a18c66 0x274605c842e9393) (w 0x1f224e9c4470f8a 0x1c8a4eac1d1035e 0xa542f249d79102 0x276e2f087e893b3))) (q (q (w 0x2776048808f0665 0x1324efc4b30a15 0x12cc238464f8c9e 0x278e29b852093c3) (w 0x236e049809111b5 0x18a24f2c3090f91 0xd1c3e849e78612 0x27ae05c843093d3)) (q (w 0x2440478291139d 0x27be065827493db 0x10ea4f8c0cb0875 0x229403649f386aa) (w 0x10ec1b680e4914b 0xdb614b81c881cb 0x226a46dc52d11b5 0x1d5c04180b3016e))))) (q (q (q (q (w 0x225c13949f58f1a 0xa342f448978bce 0x27e624685fa93ef 0x16ca4fdc4090b71) (w 0x21fc38249fd8812 0x27fe25f861a90ff 0x1842500c3af08ed 0x13c2554a03893a)) (q (w 0x6cc2954a0580a6 0xa3414989d4940f 0x27e24eac091011a 0x12fc3f84a098e6e) (w 0x27364e685fa9417 0x187a506c29b0f91 0x283e3e4828505de 0x46a508c3550721))) (q (q (w 0x25bc34b4a138852 0x23414f89bc942b 0x12d42764a178122 0x286e1a3842c9433) (w 0x15ec2e54a1d8fa2 0x28862bd89fe943f 0x2442c385630b99 0xc742f94a238126)) (q (w 0x10e450a8264944b 0xa4c50ac0cb0172 0x289e16683090f92 0x32c32486df0871) (w 0x28943f44a298da6 0x28c05f4a25944e 0x372513c04f0eb6 0x3cc07d827b0152)))) (q (q (q (w 0x23c046806f0f22 0x12cc51287c5144e 0x191c372427b8ba6 0x1fa4512c4390c8f) (w 0x374515c28d0542 0x3cc07d80c30152 0x2340378791144e 0x2a406c4a2d811e)) (q (w 0x992517c06f0f22 0x32c21c4a31851a 0x10bc47e8a309467 0x274247ec2cd0172) (w 0x28c636f86490da6 0x28b43e288fd0669 0x11e4048808f04f6 0x1bc03984e90966))) (q (q (w 0x14c02784ab09ee 0x2424217427b88ba 0x244047833691fb 0x9e429587dc945b) (w 0x10dc06583550f92 0x1b7c25986250872 0x28b44ee86d30c92 0x289c079427993a2)) (q (w 0x23c04682790f8a 0x27764b7871e84f3 0x2345138a2b01f5 0x2a406e8a2f011e) (w 0x13dc13d82790186 0x13c22e84e90956 0x1cc037879100a6 0x3ea054c4b308f2))))))) (q (q (q (q (q (q (w 0xa9c07d427993ee 0x1bc3c880dd013a 0x3ea13dc08f011a 0x9ec06a82a1017e) (w 0x23c046804f0eb6 0x9ec45c87c484f7 0x9ee23c84b30186 0x19243e2871f04f1)) (q (w 0x22dc36f80af0172 0x23413d87e90872 0x30c2598479011e 0x10e40658a0c84f3) (w 0x9ee36986490dbe 0x1f1222ec0b9085e 0x12cc23c845d0552 0x22de4b8842e88bb))) (q (q (w 0x1b7c39f8a33141d 0x10bc3f886d30c92 0x12c425780b909aa 0x13c2f985d50bb6) (w 0x1f14259847900a6 0x9e4047845d01f2 0x251c391445d811a 0xa3405788fc9173)) (q (w 0x23c04680f901e6 0xa3414989ce928f 0x27424b8c091011e 0x273e39086410daa) (w 0x251c3e289710bca 0x11e4039806f09ce 0x27de22e87e904f2 0x1f14506c9cf0bc1)))) (q (q (q (w 0x1fa413c8479128e 0x10b213cc4f708ba 0x176222ec437116a 0x1bfc35348b58152) (w 0x274a507c6e5128f 0x9ec4e94a279452 0x260213dc7c50896 0xaa413d498186aa)) (q (w 0x154415d81ea84f7 0xaee03880510c52 0x1f8415d85970fb9 0x1f14513844a8577) (w 0x2fc3e480dd01e2 0x9ec15d800f04a6 0x1bc3c8804f0eb6 0xaee23c808f011a))) (q (q (w 0x18cc33e817709dd 0x33c05d80010c62 0x1be421c842f012a 0x190432186df0daa) (w 0x1c7c39087230c92 0x1f243c687570106 0xa44319c5e50c63 0x12cc23c82530f92)) (q (w 0x113406f87e90fb2 0x18ca321c27913ee 0xa4413684b308f2 0x231c21b46338fd2) (w 0x192432086df0daa 0x18ca324c71f0e42 0xa344f6463381be 0x5432485e5118f))))) (q (q (q (q (w 0x1d6c31987c904aa 0x1fa425984790f22 0x22d415d844d0c86 0x1f644fb80a90966) (w 0x1cc13c84e308be 0xa7431840a980de 0x17840c781910392 0x153c06f854503d6)) (q (w 0x18243f4844d0a96 0x1443f085db0c0a 0x11e4048808d00e2 0x117c3ec89f70966) (w 0x1cc13c84e308c2 0x12ba054c0a900de 0x13c05484b109aa 0x9e427340a980a6))) (q (q (w 0x2a6039806f0152 0x10b213cc2910bc5 0x1a9215dc74911fe 0x102427646098e4a) (w 0x18ce05c82668c63 0x18c4321c8b90bc1 0x1a9646f806c8c93 0x22d632086d51435)) (q (w 0x174246fc8930c35 0x27b62b180930122 0x13b24fbc57b0c51 0x191638c86450df6) (w 0x272e048808f1395 0x17fc513c91b0ded 0xbbc19a4a2b89de 0x178a517c61f145b)))) (q (q (q (w 0x25f430d4a3593ae 0x25f42ff4a378bf6 0x1cfc3a087129473 0x275a51ec5b31477) (w 0x28fe2f189d78aaa 0x17ec2bd85530b99 0x190439985fa9483 0x290e4b786f48c83)) (q (w 0x17fa522c0c30871 0xa6c19a4a4785a6 0x2926048808f0612 0x292e1aa80c30879) (w 0xeac44f82c108ed 0x4645004a4d8bae 0x1bfc37e4a018022 0x293e4d387c88dfb))) (q (q (w 0x1984386868302ed 0x1c8c2f0466180da 0x25c64b885e894a3 0x27a24e7c9cf0f89) (w 0x10b44e789e98886 0x179439087350daa 0x273e4638a0508f2 0x29443928745145d)) (q (w 0x1fc41468091011e 0xecc1cd4a2f939e 0x1cbc366842d0767 0xf8c0aa806d0cba) (w 0x187c21b84390442 0x1d1436f84550c36 0x1c943a086d50dd6 0x1c84391871f0e6a)))))) (q (q (q (q (q (w 0x273c3f88a2f0bca 0x1f543c6808308f2 0x273e4eb85e08cbb 0x1f1232fc65f00d9) (w 0xbbc13980cb13d2 0x1b54350842d0c56 0x1c8438f87350e82 0x13243f888c70bca)) (q (w 0x22d439046a18faa 0x293a4f4c5e113af 0x197426487f10d42 0x1f5450280a908f2) (w 0x1a8644a86d28cbb 0x186a517ca0f04e5 0x165c3f04a4f92ea 0x294e31387dd14a3))) (q (q (w 0x1f744d185350a41 0x1fc4264843706aa 0x1d0436f873f14a6 0x1f441a3842d0da6) (w 0x11e432e87e90882 0x197650287d50152 0x992484c9090859 0x10b236dc6db11f6)) (q (w 0x1c6247dc5e1130a 0x15ec30e4a058e36 0x29560d4852294a7 0x172c52bc5850fc1) (w 0x296604980910aa6 0x189a52dc8f50c35 0x14342554a5d8b1a 0x23c02780530cba)))) (q (q (q (w 0x187232ec0a90126 0xd1c1b74a5f85de 0xcb2530c40906df 0x15ec2a64a638546) (w 0x299e2cb862694cb 0x23be3ad879111dd 0x46a534c9a70fe1 0x2ae037804f0156)) (q (w 0xcca535c0a90c55 0x15542d94a6d85de 0x1c943a28a5e94df 0x1af43544a5f8e46) (w 0x4a609484ee8d53 0x2442a98a570b99 0x1c943634a578126 0x1b2e4a386ca8d8f))) (q (q (w 0x1b9437f87490c35 0x1c163928704928f 0x18c2538c2510bb1 0x29ce3f287f1097e) (w 0x1b5439a86f714ce 0x12743ec8347085a 0x1f8432e80a908f2 0x29d629987d10a5a)) (q (w 0x10b4440c8810dad 0x1fb453bc555068e 0x14cc3f287d114ea 0x15e253ac4790a5a) (w 0xd8c1d5854b0b9e 0x1c9436b4a798a42 0x161453b87e48daf 0x14c23c836914f2))))) (q (q (q (q (w 0x244028879100e6 0x12743f68a750126 0xd4253cc7e10cba 0x11041ca839706ba) (w 0x1d6c0298a790fa2 0x29e653a8093011a 0x29e402780530961 0x1d0436f843a94f7)) (q (w 0xd543e286d30196 0xe5c1c8844713a6 0x29ca4e9c093011a 0x16142cb86d512c2) (w 0xd8c1a38521085a 0x23bc3e489d30fa2 0x1e44039805306a2 0x282c13d49618eb6))) (q (q (w 0xaf453585ef0be2 0x25841d584770156 0x1f8405484790bb2 0x197453c87d914ea) (w 0x153c30582c88157 0xd544e3427b83d2 0x1b8c37a84370c62 0x1d1439f87250e82)) (q (w 0x2322371c093011a 0x187c3e482ef0366 0x27b43f286e3130e 0x1bc23c87f1097e) (w 0x10a453c87d914ea 0x1f34029842706a2 0x22bc231846504f6 0x2ac2eb875b0f22)))) (q (q (q (w 0x299c3f0865d14f6 0x12c2055c7e10152 0x14c53c80ab0bb6 0x10ba055c7dd009e) (w 0x30c21d427b81c2 0x2a453387e08dc7 0x1c7434081768e7f 0x52409383590d7e)) (q (w 0x10e427684ef07ae 0x37c3c68083086e 0x1afe1aa86e28d03 0x1a0425f873f0fe1) (w 0x1b5437c86df085e 0xd1c39a87250e82 0x23ec39087230e3e 0x1f643f484790bc2))) (q (q (w 0x1f7432e80ab093a 0x12fc53487c88d03 0xd5421d84370196 0x1d043e8838f0dbe) (w 0xd0c1a387c5089a 0x178447d86810e3e 0x1f64049808d08f2 0x2ac3f4865d093a)) (q (w 0x1cb438546818152 0x1f942978a588dab 0x1f4439985fb0aaa 0x23ec39083470e6a) (w 0x2ac3f484790bc2 0x1b7e3ee86810fda 0x98a371c33b075d 0x1cb432d469d8d3a)))))))) (q (q (q (q (q (q (q (w 0x1c2e17186108cb7 0x18a239fc53b1249 0xc4c31447918616 0xdc4a448af8b2a) (w 0x25261b584ec9193 0xa124b0c3cb0839 0x10da4e3c30701ae 0x12f427989d387ae)) (q (w 0x1294253806093db 0x29a651e888a9417 0x29ae17c84d10c3d 0x1be424981290bfd) (w 0x16c2ba41298e6e 0x6cc1454a7380ba 0x29d617882ae8367 0x15ca53cc1af0505))) (q (q (w 0x22a22b8c57100be 0x15ce16582c3026e 0x22a62fe891b0e29 0x15942a54a7b8b6a) (w 0x29fe20d85ce94fb 0x17da540c5630bb9 0x45c0b74a838a7e 0x4cc0c54a858302)) (q (w 0x7a4161418b82b6 0x2a2625c88de950f 0x17f2447c88f00d9 0x13ba399c7350e66) (w 0x11f42fd4a8b88f2 0xfc22380f8951b 0x2a461aa8520951f 0x6441614a938af6)))) (q (q (q (w 0xfc07841938326 0x2a5e0c7819e952b 0x27e04f8135017d 0x14fc09ac4470bed) (w 0x2a6e171860e9533 0x9c254ec1e70585 0x1a4a54fc2150426 0x194611d804d0ca2)) (q (w 0xcca550c6350c99 0x22a42d94aa3830e 0x9d4507843c9153 0xcd2552c0cb051e) (w 0x1c6c37d4aa782c2 0xf2c2e746fb8e32 0x140c2e847198b92 0x1c6e4c987168a07))) (q (q (w 0x195a554c4c9086d 0x27ea32bc04d0de6 0x4bc1324aab8aaa 0x2abe262861e955b) (w 0x87c1384ab185f2 0xb6c2ff4ab38442 0x135431544938926 0x196e32d806c956b)) (q (w 0x18255bc1e10585 0x184255cc5650ace 0x142a4a0c60f1282 0x59c1624abb8832) (w 0x2afe0ad82c4957b 0xcc2399c7330e41 0x1c9434d4ac18266 0x2b0e2a384748d37))))) (q (q (q (q (w 0x1792562c03f01f5 0xa3c45d47338e66 0x2b261d483fa958f 0x2b2e1d485990a95) (w 0x2a6a566c3b70b65 0xfb42e84a9b8bb6 0xfac2e74acf8b92 0x60c19b4ad187f2)) (q (w 0x14140c4844e95a7 0x132430f4ad58a16 0x1c8c392874515af 0xb8c50147238bc6) (w 0x2b661d4846e8e4b 0x29e256dc03f01f1 0x9c4e24add84a2 0x1b8e1e086e2938b))) (q (q (w 0x62a04fc023013d 0x940cf418b811e 0xd4e0138352833f 0xd421a6c0270699) (w 0xdc0da4351804e 0x30601180c0836b 0x36a06ec03501b9 0xd406c40db806a)) (q (w 0x233601c88cc81b3 0x2fa020c0330081 0x24c20f40bf8046 0x10860498420883f) (w 0x109220ec0930839 0x9c1a744258126 0xd9601c8364869f 0xd9a1b1c03906c5)))) (q (q (q (w 0x24c21143678072 0x26d601389b48847 0x258250bc535142d 0x7fc54b49618126) (w 0x6600c803c952f 0xd6201ec08b0815 0xbc0d143598062 0x34601680d08347)) (q (w 0x5e211dc0890475 0x21c0bb4179810e 0x8f6044823c82ef 0x271a205c03911a9) (w 0xaa454748d58532 0x6ce12981b2938f 0x1832547c2a91531 0x10a45004a998bb6))) (q (q (w 0x250604789409403 0x231cc6390001 0x18f4000463b8c76 0x18f632a804c8003) (w 0x132329c6530099 0x198c036404d8cb2 0x1956333809a80db 0x26a32cc66b0135)) (q (w 0x19a404d46638cda 0x199e37f86e48137 0x1962334c6ff0ddd 0x1af433946598dfe) (w 0x19b635e86b08cd7 0x1ba2331c6bd0cc5 0x1d0432a46738e82 0x1ab639a86ac8cab)))))) (q (q (q (q (q (w 0x26a358c7350dd5 0x1cb4342409b8e6a 0x1a2e396868a8d0b 0x1b3235bc72d0d6d) (w 0x1c7433746bd8e5e 0x18e638e86388cdf 0x18f231dc70d0c75 0x1bcc036463d8e1a)) (q (w 0x635d800080db 0x52026c6bb0099 0x1e400a4035806a 0x1aee3a7801480f3) (w 0x52014c0290029 0xdc00a40338066 0xe601c8014806f 0x5203ac0750029))) (q (q (w 0x1e3c00a407780ee 0x1b963d280148d9b 0x52374c79d0029 0x1e5400a46eb8f5a) (w 0x1bce3d080148ddf 0x5237fc7b10029 0x1ee400a470d8f82 0x1cb63d480148e3b)) (q (w 0x52397c7bd0029 0x1ed400a47358f32 0x260048080802b 0x202005c00b0101) (w 0x1d4c040400d801a 0x21401580188103 0x10601080408033 0x1aea3a0c025152d)))) (q (q (q (w 0x1d4401446bb802e 0xce01080328053 0x202366c7590d99 0xbf449940818eb6) (w 0x1b963b686e48e9f 0x1baa374c7650dd1 0x1d7437746eb8eea 0x1bce3b486f28ddf)) (q (w 0x1c3237fc7790dfd 0x1e0438e470d8f12 0x1cb63b8872c8e3b 0x1cd2397c7850e5d) (w 0x1df400a47358ec2 0x13c437d85b8802b 0x152c10185508df7 0x1d4e1d583408407))) (q (q (w 0x1db62a582030af1 0x1df601c80370a55 0x17f23c2c05d0235 0x7f42a6478f92ae) (w 0x1fe4065880c8f2b 0xc002825a8f33 0x1e043f480608f3b 0x1e403a84e68f43)) (q (w 0x139403e84e08f4b 0x139603d84e689c3 0x218a3d4c2f10c3d 0x59c08d47ad8aaa) (w 0x1ed629785208f63 0x1ee62a8820303d5 0x152a3dec07f07e2 0x6c429547c19572))))) (q (q (q (q (w 0x8bc11981969267 0x2b7e065843c952f 0x2b8620384011149 0xe52571c1e90ae5) (w 0x212a572c3eb07ea 0x20fa573c857096a 0x2b9e57384bf0992 0x1bb2574c6bd0735)) (q (w 0x19f40bb46ed8dae 0x2bb623d842e95d7 0x122c577c3490859 0xd6400086c095e3) (w 0xf7601883dd0003 0x5dc579c63d0d05 0xd1c05a800095eb 0x6018842d085e))) (q (q (w 0x183430882eb1119 0x2be615085f095ef 0x1b9257dc3dd086d 0x1f5400680090016) (w 0x208c2cb88248fab 0x1ac457d845495fb 0x2234482860e95f7 0x22c04384f295ff)) (q (w 0x2c0e29985ee9603 0x17ca582c1011135 0xbcc4524b078542 0x28cc40a4b0985ea) (w 0x2c361fb83629617 0x2bb2587c2f104e5 0x260438f4b118172 0x258c21649818bca)))) (q (q (q (w 0x100e20184ec9627 0x229258ac24d0b99 0x1ea258bc7db0f56 0x27ea47ac5e311ea) (w 0x11ec50d49fb8aa6 0x2c6e36b842c9633 0x2c76247848b1145 0x14823a5c66d0e95)) (q (w 0x12045774b1f8b0a 0x2c8e446860e9643 0x2bdc25084a315fd 0x86e10d893695ff) (w 0xda49bc17709e1 0xcca592c00d0012 0x2ec1324b2782c2 0x2ec2174b2985a2))) (q (q (w 0x1532596c48f1657 0x111c5814b2f83be 0x2cc61a385189607 0x18c2599c69b04c5) (w 0x1c145984b358dee 0x2ce64a284ec966f 0x23f259dc93f0d5d 0x2c7431c8b3d816a)) (q (w 0x10d259fc65f1106 0x220c3278b1d0692 0x3f42384b1d8cb6 0x2d0e1a384309683) (w 0x19bc06880b506b2 0x34631f865f0d82 0x7aa337c6db085d 0x14cc42f4b458322))))))) (q (q (q (q (q (q (w 0x2d2625f8438968f 0xf8c21b4b4b8186 0x2ce0598634969b 0x226a59cc4c31671) (w 0x133c4974b4f816a 0x2d4629c85f6925f 0x2d4e22385330bed 0x9a25aac0b5085d)) (q (w 0x25e43984b578176 0x27b24bcc48d148e 0x52c2774b5982ee 0x26421c4b5b82b2) (w 0x25604a843896bb 0x25142488af509e5 0x228c44184c31672 0x21fe43f85fc96bf))) (q (q (w 0x1d7a201c4910805 0x2c38e4b619202 0x53c04c810496c7 0x196c0938aea8133) (w 0xabc229861e824f 0x1c8438f86ad11e6 0x114e1df841c829f 0x220a575c5610bf9)) (q (w 0x1f3a5b2c2f505e6 0xb44556437586ea 0x2d40a9821a96cf 0x86e13282af055a) (w 0x26225b4c16708e9 0x3fc22b49898342 0x2db612985d896d7 0x22ea44bc0c3112d)))) (q (q (q (w 0x4ac2794b6f85e2 0x2bca5b8c4090c62 0x13b40a48177080e 0x11fc5b5417789de) (w 0x10a412a85d888ff 0x2da65b4846e95e7 0xa125b5c3e90841 0xb4c4b54b73948a)) (q (w 0x2b860458ae096eb 0x2dde5238a2709d9 0x9925bcc48d148d 0x8ec2dc495792ae) (w 0xcec1e0834c96f7 0x2dfe51385fa96fb 0x12344af4b8189da 0x1b5c13d84389707))) (q (q (w 0x15742fe427b92e6 0x2d5a16ac2d5170b 0xb421d42d185a2 0x24c2864b578062) (w 0x40432c4b87811e 0xba45054101816a 0x143a32ccaf71646 0x2e1c04780930152)) (q (w 0x62414c83308153 0x2e1e2bf861c9647 0x2242db42f385e6 0x129c32c4b898116) (w 0xfbc1b1465995ee 0x33431a4b8b867a 0x2e3e05c8b42971b 0x107a5c8c479085d))))) (q (q (q (q (w 0x19b439e4b9387ce 0x1cc433984548cdb 0x2e562fc85dc8e7b 0x2e5e2be8357149d) (w 0x2e44ec88c304c9 0x2e6626488489187 0x1f3a5cdc4190a1d 0x2e76045808506ee)) (q (w 0x217a5cfc8f91685 0x16142914ba18a5a 0x2e960c480fa9747 0x2e9e005800d0069) (w 0x2ea60d7829f039d 0x876139821d04e9 0xf845d5c1591105 0x2baa5d6c0311146))) (q (q (w 0xf0c0304aeb85b2 0x174c23884770286 0x2c004872c975f 0x56c283472d8fb2) (w 0x16cc47885e29763 0xb1410082ca9767 0x22ce45986a2976b 0x12f456f4bb784e6)) (q (w 0xd9e19c8366897b 0x2e436dc6db0861 0x9d435084309773 0x17402d85769777) (w 0x1a9c3338a328aef 0x2efe0658273177b 0x1400182e304b5 0x2f0629f844a84b7)))) (q (q (q (w 0x3c4119817d0101 0x2f0e01180210512 0x840be80d701e1 0xfc423a4bc58046) (w 0x2f262cc87b8978f 0x1baa518ca311465 0x1c00280030a66 0x2f362aa80149797)) (q (w 0x2ec5e7c3491135 0x2f4e2ea85f097a3 0x18aa5bfcb7f0c61 0xc243ce4bd58606) (w 0x2f5e315879d8606 0x18a25ecc53306c5 0x2cd400a4bdb8b2e 0x1dd4216852d11f2))) (q (q (w 0x1c0028003068e 0xe4c5b58396966b 0x2dae013802100b2 0x17c25eec5630a95) (w 0x14d43ba4bdf8a66 0x2f8e49386ea97c3 0x175400380050006 0x2f9e2228ba497cb)) (q (w 0x17f25f4c62b0f11 0x1e3c1324beb8e6e 0x12cc4d387888f1f 0x2fbe12781d297db) (w 0xb1a5f8c4b30871 0x1c725f9c16d02ce 0x140018be50bc2 0x945f74bf5800e)))))) (q (q (q (q (q (w 0x125450d4bef8042 0x2fe629886ea97ef 0x14001800717de 0x2ff60c4833497f7) (w 0x1c725ffc3091241 0x140018be50bca 0x145c21a4c01800e 0x23e4288842c9807)) (q (w 0x99a602c5fb0a23 0x14542184c078856 0x1bbc604c0b904ce 0x1c00280030546) (w 0x246c6024c0b851a 0x30362898262980b 0x1c8447c86991815 0xc5f2871d0bca))) (q (q (w 0x2fec1468007000a 0x303e3ce862897f7 0x1baa608c1e70a99 0x1c00280030b0a) (w 0xbdc559861c9827 0xc5fd8bcc982b 0x18aa60bc007000a 0x120c0834bf197e2)) (q (w 0x193c30886750e5e 0x5c00184790772 0x17543ac8007000a 0x4940fc82cd16aa) (w 0x198c218826704ca 0x1e2417882f9016a 0x1a6447c872b17e2 0x9cc177896f0e42)))) (q (q (q (w 0x334600871f112a 0x19d64cc85fc8cc7 0x2f9438e82910cc5 0x198e00380050006) (w 0x2fc6372847913c1 0x25bc080842f16ba 0x1ca404dc8f90136 0x2d42f087210e3e)) (q (w 0x8c01080f70186 0x2f1443b87650bae 0x2f9438e82950eba 0x198c39a8251051a) (w 0x1640018007000a 0x2d763ad805500ae 0x30660d583050511 0x11ec3728bc708e1))) (q (q (w 0x21dc2eb8b5508f2 0x1c7414a875d178a 0x1cd4128828d17ca 0xc00380050cc6) (w 0x1d6c02a805700b2 0x2f140758c190102 0x2f9438e82950eba 0x1c00186630e6a)) (q (w 0x23e45ae828d000a 0xfcc31740eb8e42 0x204372878908ee 0x90c25984b5097e) (w 0x9fc13e81c90872 0x25bc07580f10186 0x8401285e10e3e 0x2f1443b85d70046))))) (q (q (q (q (w 0x2f9438e82950eba 0x198c39a8251051a 0x1640018007000a 0x3ae3ad805500ae) (w 0x10e213fc9e10dc9 0x30c5aa810117e2 0x23e44b7818901e2 0x1c8438f87290ee2)) (q (w 0x8c01085e101d6 0x2f1443b87650bae 0x2f9438e82950eba 0x15c02c8251051a) (w 0x198c39a875b00aa 0x3ae0018007000a 0x1c7c39480b50135 0x21dc06185e70e42))) (q (q (w 0xa640c48bc501e2 0x154011802100b2 0x1d942eb875b00ae 0x1c74331873504a2) (w 0x1c002800317ca 0xb4c399409b81d6 0xb4c308872e93c3 0x2d541328479059a)) (q (w 0x1d942ea88f90d32 0x1cd405880eb04a2 0x1404d86ef0cc6 0x1c7448380070006) (w 0x1c002800317ca 0x153437f409b81d6 0x16e42db85530af6 0x90c3b481eb0812)))) (q (q (q (w 0x73c0e485370472 0x15c0108025035e 0x17a43938a0504a2 0x1dc40758bfb002a) (w 0xa5c5f2871d0136 0x1c00286630e6a 0x1c00286eb0006 0x272438e409b8006)) (q (w 0x1c002800317ca 0xb4c2fe40eb982e 0x2fd4390891b0cc7 0xc0c55a49c9982e) (w 0x142c2218b92956b 0x16e25aec1890a12 0x2e4e285823907fa 0x32c0714bc78666))) (q (q (w 0x2e45e3817117e3 0x281402c8b5d0dde 0xb3439486710e4e 0x11c415e846f0bfa) (w 0x120c37284790bae 0x3004390891b0bf6 0xa4460b8bfb002a 0x9443b08be50e3a)) (q (w 0x1c00289c90dd2 0x2eb421d4bc78006 0x32c5198273043a 0x2e5a5d6c759002e) (w 0xbe44414b97899e 0x186c30f857f0afa 0x2ad43c48bc70966 0x120c16c88a30dca))))))))) (q (q (q (q (q (q (q (q (w 0x17ec2fe8131092a 0x305c3ac8751002e 0x1c7c47987211236 0xa445fd80151802) (w 0x9443b08be50e3a 0x1439789c90dd2 0x1dc24e4c003000e 0xc39789c901d6)) (q (w 0x1baa075c007000a 0xc26d80810b46 0x27261fc8007000a 0x2ad6075825b0665) (w 0x2ad430881711515 0x8e44e4877104b6 0x1754314857b0b6a 0x9b40758bfb002a))) (q (q (w 0x1bf43938a050966 0x140018c010e52 0x1c724e4c79d000e 0x140018be50522) (w 0x96c3074a8b800e 0xeb255ac0eb0baa 0x2ad25e3c3f108be 0x1645e34ab584da)) (q (w 0xadc0f54bc7800e 0x27242a98ab4856f 0x296c60049c99516 0x27243c484b31516) (w 0x2ad42be8884956b 0x1d4400b82f705f2 0x27243c4809b0eb2 0x140018bfb002a)))) (q (q (q (w 0x27243c4861f000e 0x2a2c600871f11e6 0x5c31a49c98966 0x186a04dc09b0ea2) (w 0x220a55ac57d0986 0x16cc1ec809b8136 0x543ac87510aa6 0x186c3938a0517f6)) (q (w 0x2a2c600871f11e6 0x183c00380050006 0x3ac136825b0baa 0x305c2be809a982f) (w 0x2fec00a87590ea2 0xbe400380050006 0x165c3ba4c1785ee 0x1c00280030dfe))) (q (q (w 0x1d643a8809a9837 0x2724177862a8137 0x10ba60bcc170f12 0x3ca60ec131025a) (w 0x8c01081890886 0x1dc425f84ee983f 0x23ec1a386f3183e 0x1e2406187290dfa)) (q (w 0x9cc065875d17ae 0x300438f8895182e 0xc5f2871d1516 0x27264e48005000e) (w 0x96c4e484790c21 0x96e2ea80eb04da 0x840b882a301e1 0x32c12d875d0046))))) (q (q (q (q (w 0x225460b82730186 0x96e5458c010e3e 0x2e42f489851721 0xc5f2871d052a) (w 0x2fa24c2c007000a 0x10e413e84f70992 0xa640c480f101f6 0x127437280230042)) (q (w 0xc003800501d6 0x26143ae871f12de 0x1412d873517ea 0x3c227bc003000e) (w 0x13dc06182990312 0x26143ae80230042 0x1c002825b0e6a 0x12cc5c944f78006))) (q (q (w 0x30c13e8439066a 0x8414c818901e2 0x28145fd80150046 0x2fd438f896f0e4e) (w 0x175427b860d0aa6 0x1412d873501d6 0x230a13ec003000e 0x9f43778985852a)) (q (w 0x175427b8611059a 0xc5f2871d01d6 0x26a13ec007000a 0xbd4557409b8afa) (w 0x2e449c826485eb 0x2f9438e80eb052a 0x1a6400380050006 0x13de2ea8bf50e42)))) (q (q (q (w 0x2fec00a82f30135 0x2fd438f88f305ea 0x9443b2827d0ee2 0x1c002825b0e6a) (w 0x9fc30d409b8006 0x2f1443b809b1512 0x15c02a8059053a 0x96c39a82510eb6)) (q (w 0x140018be50e3a 0x2fd438f88f3000e 0x1d742eb827d0ee2 0x12cc4d3427f89ee) (w 0xc003825b0e6a 0x1d6e13f8789000a 0x269c3ce83f91785 0x1d6c5228c0f0532))) (q (q (w 0x96c39a827f0f12 0x25bc0018007000a 0x13dc3ae8bf50e3e 0x303c04d878884ff) (w 0x27fc3c4409b8af6 0x1dc45fa871f11e6 0x1bfa04dc09b04fa 0x182c12181eb0a9e)) (q (w 0x15c14b8331066a 0x5c45e3879d04a2 0x26c4d384b309de 0x1412d873501d6) (w 0x9fc23c8003000e 0x1dc45fa87290dfa 0xb8c161409b84fa 0x96e166861281d7)))))) (q (q (q (q (q (w 0x9f618684db0c55 0x45c23b85490595 0x13de24689ce84ff 0x10e2301c5530c05) (w 0xa9c31b460b819e 0x1d6e60d86268c6f 0x84190831d01e1 0x1ef43bc479d8046)) (q (w 0xc0c185830d0102 0x306c3ad80050c52 0xbc44bc87708eb7 0x1d6c3c487650ec2) (w 0x1d745f387808ef3 0x84146828f0522 0x845d248778046 0x2f842fb49398046))) (q (q (w 0x2e45db4979854a 0x25e422286ef0196 0xbc400380050006 0x25e643b82d30f12) (w 0x24f40a78b670435 0x23cc523861d0f52 0x1c7c48d86990d5a 0x1d643a885e50e42)) (q (w 0x25e438e82d305e2 0x1c002800310ee 0x12542fd414f8f12 0x1d840a787788437) (w 0x24e20a7c7650eb6 0x5f406e4779854e 0xc15380fb01ee 0x2cd243bc0230042)))) (q (q (q (w 0x184423c85f1097e 0x176c5f149398bb6 0x14003814f0e5e 0x314442414f8006) (w 0x24f413981571566 0x23cc44a87a90c3a 0x1d4400b89d90e3e 0x1e2414982f10eb2)) (q (w 0x1c00280030e3a 0x25e62648bbc818b 0x3c249ac2f11269 0x1dc40c482a3112e) (w 0x314148875d126a 0x1d94178814f0e3a 0x8400380050006 0x1d843ad87890046))) (q (q (w 0x3c418080dc818b 0x8400181890662 0x53e06282e30046 0xbbc162816301b9) (w 0x26c00180c304e6 0x31417187610522 0x6d244bc71f112a 0x26840e4853105fe)) (q (w 0x14012824f17de 0x24d606282e30042 0x1da4212895d07f5 0xea429b85990a3a) (w 0x8ac0f68081036a 0xbbc16282c3023a 0x7240e981a104e2 0x1540108059004a))))) (q (q (q (q (w 0xb8c3b0809b00ae 0x24d400a8771018a 0x16600380050006 0x1024379835f0721) (w 0x152c2a985b907fa 0xc0dd81b50b32 0x9c0108007000a 0x27ec2a5451d8472)) (q (w 0x1bac29b85990ed2 0x4741d4851d039e 0xb1416181ed0102 0x16411c83250486) (w 0x225c078817102fa 0x1ca450288950dfa 0x8401287270e3e 0x26c02b80550046))) (q (q (w 0x31417187610522 0x24d400a814f0ee2 0x1c00280030546 0x1663b082910bc6) (w 0x20616e863d0d69 0x283421881310772 0x7e405c8759002e 0x23e405c88c304ce)) (q (w 0xa442f187210d32 0xbbc07e82c4829f 0x147625c861f08ae 0x16437782ab029d) (w 0x1c00280030e5e 0x172202cc761018a 0x154c37f8c1317f2 0x178c390891b0bf6)))) (q (q (q (w 0xa4400380050006 0xc51f8014829f 0x225e1488007000a 0x1d8444b824f029d) (w 0x12343b8414f80b2 0x25bc16c8bac912f 0x230c24a8497112a 0x110c2f286ef0e3e)) (q (w 0xa4400380050006 0x32c60f875c9187 0x277421d49358186 0xd5449a85e512bb) (w 0xa4401380210726 0xe4e29b86ea804f 0xc44b88c3004e 0x2e12013c007000a))) (q (q (w 0x23e45c748c385b2 0x29ac10e8882926b 0xddc07889450186 0x19343ae80190312) (w 0xd1c60588a3171e 0x5c5758495092e 0x1d643a880230042 0x246c47c80270ed2)) (q (w 0x1c9c36487210d32 0x179438f889511e6 0x1e2402c87610522 0x53c44b814f0eb6) (w 0x25c081401780b2 0x9cc0ab861e804f 0x2dc47e405985f2 0x53e29d8bee816f))))))) (q (q (q (q (q (q (w 0x1da406583471775 0x12343b885f70882 0x68400a8555139a 0xa9429a81cf17de) (w 0x1c0028003004a 0x1dd405c828f0042 0x55e3b080170f02 0x1de45a88bcb16d5)) (q (w 0x1de23a8c2a7088e 0x12343b88759888a 0x1da40a7801514ee 0x55c3ae82a70ea2) (w 0xc00380170f02 0x1234216414f800a 0x1d4625f8a3082af 0xa9c22389390ed1))) (q (q (w 0x184423c87510eba 0x1de63b882e30bb6 0x1de443b87510ddd 0x1d6c3c487610ee2) (w 0x1e042ed861108f2 0x53c39782e3002e 0x3140018005000e 0x27442648a288ea3)) (q (w 0x1d6437286ef0ef3 0x184423c87511406 0x53c39782e30bb6 0x1e2406280170f02) (w 0x1c00280030eb6 0x19c407240178ec2 0x99434b869f12de 0x17d2062c0b91772)))) (q (q (q (w 0x12cc31340e58a6a 0x133c1ab8436829f 0x79c18982ca8d2f 0x1d4634481a28d3f) (w 0x10ba3acc1ad0a51 0x120c2ff475b8906 0x21de0b889de8ec3 0x225e0a5814d0c3d)) (q (w 0x24e62ce84dd0c5d 0x11bc4e4c3f90a95 0xa1c35f852a939b 0x15ec0d780170136) (w 0xbbc18487890c3a 0x25bc479828d002e 0x5c04d877514f2 0x1baa35fc71f051a))) (q (q (w 0x1c002800314f2 0x72204dc0170136 0x9418f879d0502 0x26e04d80170042) (w 0x2ea2140c6bf0bc1 0x8401286bf8a6a 0x984218479d802e 0x143ce86ea93bb)) (q (w 0x152a3cec0070006 0x17c24efc3a90b12 0x1e743c049fb8bb6 0x12d421c42818502) (w 0x283620a85c68f03 0xe42545c4c90871 0x6bc3754aaf87fa 0x140018025039e))))) (q (q (q (q (w 0x9600b8021000e 0x1c8259ac48d14ed 0x2d9e14085e9126a 0x23e421880b90ddd) (w 0x1c7414085e90e42 0x1c00280030f3a 0x2b725b5c769068e 0x1541768b8585fa)) (q (w 0x15e2fc801700ae 0x2c8e00b82fd1645 0x1d9446b851313c1 0x1c8434c80571646) (w 0x1c38e82810bd2 0x11c202bc0050006 0x280c59185d30236 0x5c5e280550006))) (q (q (w 0x1e2454586e50136 0x12cc02b872f134e 0x1dd407880c3148a 0x8c0108b6b0312) (w 0x11e438f896f002e 0x17a439088f9085a 0xc3ce871d0502 0x1da41a38007000a)) (q (w 0x29145a48bec80ab 0x2d9c3ae80f70186 0x25bc02a87710892 0x1e7438e85e90e3e) (w 0x1c00280030ed2 0xa0400b80230042 0x8e28a82668043 0x1400183930049)))) (q (q (q (w 0x10da001c021000e 0xa5c00b4005896a 0x14c44a840038006 0x5e2dd850a800f) (w 0x3042010c16301b1 0x14ec2fb40258b36 0x15e2208b5080ab 0xc2404dc2970511)) (q (w 0xe4e14b8b848503 0x16ee21c887701c5 0x32421c814d01c5 0x10ec1f0843881c7) (w 0x106c2978390829b 0x10ee2c2852487c3 0x13b2292c3491131 0xc32c475d897e))) (q (q (w 0x15ec3be86ea8cb3 0x1da62cb852a8ecb 0x24423b8c3d91755 0x132452d47758522) (w 0x1c7c47989868f13 0xc3b2479d8bc2 0x7fe0ff81ea8ecb 0xada43bc1370235)) (q (w 0x14dc29342b78402 0x2446264861a9133 0x26024f0c647086d 0x1f724c0c4b3118e) (w 0xd0c4854a5b8a6e 0x1f1405c8a5b0722 0x231c049808d089e 0x14402787a11302)))))) (q (q (q (q (q (w 0x296c50847a180a6 0xd0c28584b3086e 0x2e44e8843108f2 0x23c04684430f8a) (w 0x25bc39088f90126 0x22aa485c0a90e3e 0xc44648ab8006 0x1860018060911b)) (q (w 0x26c2456c0031159 0xc48249b18006 0x25660018958920b 0x2ae24dbc003136d) (w 0xc2b94a118006 0x282e0018a0a8ae7 0x1df24a0c0031281 0xc01c477d8006))) (q (q (w 0xde00180368073 0xd203cc00300f1 0xc03a40358006 0x1f0600187c080eb) (w 0x1da3d2c0030f49 0xc57140778006 0x2b8e0018af69573 0x26b257bc0031649)) (q (w 0xc57f49ad8006 0x2c8e0018ba695ff 0x722001c003175d 0x98c13881990342) (w 0x23418e83090f92 0x2c9616682ef0122 0x2340e685ed0391 0x122c3ae45ed8122)))) (q (q (q (w 0x243774407880e 0x1bbe3e2800b001a 0x222c138857b1319 0x3439a498d85e2) (w 0x2d9e3e4800b0012 0x193a5b5c5a30f21 0xb4c16c82fb0d6e 0x1ade0d6852285f7)) (q (w 0xb9c4ac4b858a62 0x183a5c9c6110c1a 0x129c505895905ca 0x8844424ba59726) (w 0x187c1ef8151012e 0x2e9e358845508ae 0x1825d4c1330239 0x16aa5d5c3d10286))) (q (q (w 0x2eb611a831b00fa 0x193a334c6690e91 0x17ec2ff855b05ae 0x85610a8b8685af) (w 0x150c10588a70ae5 0x10dc1f18358914f 0x1c425c3c4bf0c36 0xf8c3874baf8c7e)) (q (w 0x12fc5a48155086e 0x7a42a74bbd8442 0x2f1629d88ea9787 0x17225e3c2eb1119) (w 0xd9c1cb4bcb849e 0x27406e4367872a 0x149a5ebc0fb01f2 0x1d5c5c64be18342))))) (q (q (q (q (w 0x23cc4964be38f1a 0xbdc2bf862097cb 0x2fa61aa8b1e97cf 0x2fb619a830305d9) (w 0x27aa5f7c11908e9 0x17ea384c70911fe 0x120c3ea48ff8906 0x1cc24687d909aa)) (q (w 0x10ba5fac07100de 0x464164499b9336 0x2fee2b1860c97f3 0x11c24e5c9cb0fe1) (w 0x127432e4c01814a 0x14ac0df85208cbb 0x3c43ee89a3037f 0x10c44f580af0f8a))) (q (q (w 0x1c8447c808f011a 0xd5421c80c311e6 0x178438f896f086e 0x1f4452d83909817) (w 0x2346058343068e 0x1c7c4b7843706aa 0x197428584b30bc2 0x1fc452dc093011e)) (q (w 0x165c0df80f09817 0x2e7c06187dd015e 0x26044b787d10872 0x1c8438f890b0f42) (w 0x2343f088c70bce 0x197428584b30152 0x302c2ef8093011e 0x1e8454c87e88f43)))) (q (q (q (w 0x23cc4d147a18cba 0x26061468bb89217 0x6643ee853503a5 0xd1c4c087090a32) (w 0x1cc2748a03059a 0x142c048808d00de 0x154c049808f0cba 0x11043e885db0f42)) (q (w 0x1c2605484450f8a 0x1f240d083551549 0x14d450b85ed0a42 0x17b63e285190332) (w 0x1c044b78a3313c9 0x1f745ed85970bda 0x154c3e283470fc2 0x110422287090fa2))) (q (q (w 0x197428584b30152 0x17b63d08093011e 0xc2417782710f91 0x165c29581a10e13) (w 0x10dc1aa87e117b6 0x179c38f889512de 0x1fa43ee88c70966 0x24c047850b0bda)) (q (w 0x31c068465d8cba 0x554441863517c6 0x186c30f857f0afa 0x23cc3c680830eae) (w 0x3464b784370872 0x1fc42f68a5b0fd1 0x7ac2a845ed8cba 0x1e861d5846e8cbb)))))))) (q (q (q (q (q (q (q (w 0xf661ec83e50b65 0x146424a81f913e9 0xd1c5a185fd0bf6 0x22fe21488be9303) (w 0x24be4b788f3125d 0x29e21f2c3e51699 0x134421c49e5852e 0x7d42dc40c98192)) (q (w 0x15fc17b861c93eb 0xb3453688ba9407 0xa3c37380c50d52 0x285c3e480cb1466) (w 0x12cc3ee8091011e 0x2ac220850b0fa2 0x2a43e28093011e 0x12cc2bf861a8157))) (q (q (w 0x1254451850b1106 0x27444618479092e 0x24c04780830eae 0x1c8448d88f90f1a) (w 0x25bc064892f11e6 0x2ac3f485e10e3e 0x3163e285ed0fda 0x1f742968b1f0fc1)) (q (w 0x24fc21b835513b6 0x3143f2874512e6 0x23c36f850b0966 0x14b43ee40c98126) (w 0x113c29787dc94b7 0x186c2bd85cf14b6 0x1b7c28584b30192 0x24404780c50fca)))) (q (q (q (w 0x2742062c0a90126 0x1f142f687ed17ea 0x32647c80c50fe2 0x324285847913a1) (w 0x23e43e28093011e 0x25c43f440c98e42 0x1fc43e280c90156 0x2fd428540ab818a)) (q (w 0x1fb4049808f08f2 0x27a43e840c58bda 0x2a422287e90886 0x152a062c0c50156) (w 0x17ec064c3990aa6 0xa842fa497188aa 0x3e404e80be94b7 0x23c046804f01f6))) (q (q (w 0x2a6624b85fe94db 0x2a962f6855f0fd9 0x2fdc3e884430151 0x1b5c05585ed0fda) (w 0x125455285fb0e6e 0x1b82552c5ed0fda 0x110c50e4b4d8c82 0x1cca50ec0ab0152)) (q (w 0xcd452b82cd051a 0x187c17787dd0666 0x2440478ad50966 0x178438f88f30126) (w 0x1fa422180c50fe2 0x1fb405580a9088a 0x230c4524a578bda 0xa643e48a6b1406))))) (q (q (q (q (w 0x2e7e3c680830eae 0x15742fe81f91661 0x29ac50188831146 0x1c0c3c680830eae) (w 0x24bc47987211236 0x220a2aec5e10e3e 0x2c24179861f09a2 0x1d5c04188a30f1a)) (q (w 0x187c0aa84389613 0xbf456e87dc97c7 0x1f244618b090f9a 0x295c3f28b9f0aba) (w 0x2a9450e8479092e 0x24bc47987211236 0x110c3e885e10e3e 0x11143f485ed0fda))) (q (q (w 0x3143f880ab0152 0x1fa42f0872111f2 0x2a605580a9088a 0x67a055c53713a9) (w 0x3160e981d1031a 0x2340e9818d03a1 0x1564327455d8122 0x1f942968a588bdb)) (q (w 0x2d3421b47cd8aaa 0x18724eac4bf091a 0x176c4934a1d9472 0x49a52cc7dd14af) (w 0x2ce45ad822104f6 0x253c4ff842f09de 0x1b5c47986fd097e 0x17ec39b87310e76)))) (q (q (q (w 0x29643f687cd091a 0x1f643c680830fba 0x2292093c9db0152 0x3445de47cd83f2) (w 0x1e34041894f0c36 0x25bc479872111f2 0x1f6425f81270e3e 0xd5456f40d18152)) (q (w 0x165c317852b0966 0x17a438f896f0fc2 0x148a093c0d10fe2 0x3443f8853314a2) (w 0x18bc09387e88c5f 0xa3c0d0827305de 0x14cc4f98526824f 0x199c39585e50fd2))) (q (q (w 0x32c09386a70d52 0x1fc2093c1a1051e 0x14aa317c0d11492 0x1cae06887f114a2) (w 0x23bc06183090515 0x25bc395835d13e6 0x18bc3f485e50e3e 0x1fa405580d10fe2)) (q (w 0x68409387c90c5e 0x49e18489b88157 0x18be0d080d10fe2 0x18bc129819f06d9) (w 0x684048808d00a2 0x34452887f086db 0x179429a87e88c5f 0xdb43e4828f127e)))))) (q (q (q (q (q (w 0x1cae0d0862f0a46 0x18bc477c5350a45 0x2ebc2c149db8342 0x18bc0a784f28b07) (w 0x102439586f90fe2 0x1f6405587d10fca 0x160a0a7c0d10152 0x5cc25e878d0106)) (q (w 0x25bc5d9821f029e 0x276c3f485e50e3e 0xd541b687c9051e 0x10240d0862f0a56) (w 0x1f4405487d90fca 0xd8a041c0d10156 0x154c2a5814f867a 0x18bc29580730106))) (q (q (w 0x8ea041c0ab0342 0x2ae0d186850d22 0x148c29880830fc1 0x173a041c1a10c5e) (w 0x163404980910a62 0x260210fc0d10fe2 0x1c8438188f91236 0x1f942aa828f0bca)) (q (w 0x29c06c436d843e 0x6bc184828113ca 0xdb43e440a780de 0x37c06887f1014e) (w 0x2c945ed40a78fda 0x231c2a986130fc2 0xa0606887f10dbe 0x16cc2bd87090c51)))) (q (q (q (w 0x1a6450288950502 0x17a439087270e3e 0x3443f880a7118e 0x87c3f284090106) (w 0x74a053c0a90fb2 0x14d4152855d033e 0x1fa4048808d00a2 0xd441cb40a7814e)) (q (w 0x14c290835d089a 0x14dc0548093011a 0x29c3e880df0bbe 0x3443f887e10b2e) (w 0x9d450789f280a7 0x285c3e4828f0196 0x14c3f485330a42 0x3443f887e10b2e))) (q (q (w 0x14e05387d10106 0x1f72041c48d0c81 0xc0c314405380a6 0x1f82053c5870127) (w 0x87e06887f11446 0x2d0c00c80b51541 0xddc029878d0eae 0x1c8439388f90d92)) (q (w 0x1f9420483470bc2 0x1fa405487d9043e 0xa0606889ca843f 0xa0406e84291801) (w 0x10e43c084b30faa 0x30c2f4871f12de 0x14c3e2808f152a 0x231c05487d90d02))))) (q (q (q (q (w 0x1fc4039807100de 0x3c05f406f81a2 0x72429b81b500e7 0x1a64133819903a6) (w 0x23402785e30e42 0x1c605780710122 0x1c2046c1a70505 0x1fc4463806f0502)) (q (w 0x14c3e282a301a2 0x1be3f4821f0fa2 0x1440278bed066d 0x1f141518091011e) (w 0x1bc06887f100a6 0x1460f4854c809f 0x13a037c33d0f71 0x2cd43e8407194b2))) (q (q (w 0x1f1405487d9088e 0x29b2047c04f00a6 0x23c02987c5054e 0x1c43f687e5009e) (w 0x14c46d87dc80a7 0x13e06887f1009e 0x14e05c828f04c9 0x1dc2038c2d30f1d)) (q (w 0x23844a7408f9146 0x11f42764091887a 0xbc413840a98972 0x87e0058af681a3) (w 0x205a140c04f1191 0x1df21b6c8190bb6 0x13c004800d0016 0x860528020887b)))) (q (q (q (w 0x168420582810a4d 0x269421e440b809e 0x12f653b880a889b 0x2c004800d0dd5) (w 0x63c0ff455d809e 0x6560ca82b683ff 0x75a15bc22b1689 0xa5c60c41f183e2)) (q (w 0x190604587708c5f 0x1ef2340c5911709 0x1dcc58b46df87f2 0x198604386608e13) (w 0x1492395c28f1429 0xb6c17d401d803a 0x5de580817685f7 0x12a6254805d0959))) (q (q (w 0x12b62d2807f0b4d 0x8cc10fc04f043d 0x169601f81d08a4b 0x23322d3c03f03a5) (w 0x24397475782d2 0x1dc6027800b001a 0x22ea3c6c5db10bd 0x11e42dd478f9166)) (q (w 0x23e43388667085e 0xa3c45d86a30d4e 0x14322ddc0cb0172 0xc343b846678312) (w 0x1ef62cf86288d4f 0x1e423e2c59d0c4d 0xc5c3de47918b3e 0x17540f38572862f))))))) (q (q (q (q (q (q (w 0xf3425847bd809e 0x271423b846f0272 0xf9c1df84208f93 0x4e41e484b08fa3) (w 0x1f563e8847708de 0xdee1bd838107a5 0x1f662468483107d 0x1f7602780091645)) (q (w 0x12c23f0c555104d 0x4e408d47e580b6 0x1fa62e9847708de 0x2d423f6c3c3075d) (w 0x1c3a3f8c441054a 0x186c22a822107be 0x22ce47986730c3e 0x148c29083f50501))) (q (q (w 0x2c4c31848c782da 0x6ac4dc48c9868e 0x61c50885cc91b7 0xa124c0c04f09fa) (w 0x26962ea816b02da 0xbc413b49cb8536 0x17542e9827e93b7 0x27ce1fe85b284ff)) (q (w 0x2e02229c3e708a5 0x173c2e483fd0aa6 0x28560b480ac941f 0x184a50bcb1b0e6d) (w 0x93420c8a0b120a 0x288e02785c90b8e 0x142a524c4790859 0x93419b4a5182da)))) (q (q (q (w 0x29b629e85d094b3 0x116422a8153004d 0x54e345864e804f 0x169222cc16508e1) (w 0x44416445a58a7a 0x5b422c468b8baa 0xd8c00880d888b3 0x11c2550c07b00fe)) (q (w 0xe8c030849f0216 0xe9c0f64aa5809e 0xcf41d643a78026 0xa9402a4add87de) (w 0x2bde11681ea80ab 0x2c004800d0dd1 0x36c0b74b09809e 0x152c11781ea81b7))) (q (q (w 0x5b455e416f8a9e 0x149c3ab8522957b 0x11ca3abc04f050e 0xad403088ad0746) (w 0x2c5e02782e705ca 0x2c6e027888d0a99 0x142428683c9083d 0x18a4292828a9647)) (q (w 0x13c0068b628517 0x2d16104819e964b 0x3400580390a51 0x2d36027821f0012) (w 0x14bc2c7835f0a51 0x784088806096c7 0x13c2ea82c3058a 0x22ae02788aa9703))))) (q (q (q (q (w 0x182446c04f1119 0x13c4664061809e 0x1060278040919b 0x26c2456c04f1159) (w 0x13c48249b1809e 0x25660278958920b 0x28424dbc04f136d 0x13c2b94a11809e)) (q (w 0x282e0278a0a8ae7 0x22006c04f0019 0x13c0054009809e 0x1f0602787c08017) (w 0x2b8a55cc04f1571 0x13c4d64ae3809e 0x2bfe0278afe935b 0x1962001c04f0005))) (q (q (w 0x13c5c94659809e 0x2e4e0278ba4970b 0x229a5cfc04f1755 0x13c5e348a7809e) (w 0x16242c58008809f 0xb9c1728060974b 0xb8416f80609757 0x178c59d82ac975f)) (q (w 0x2ef62d186289677 0x1cca0f2c1e50015 0x2c342934bc78aa6 0x176c2ec4b0d8a46) (w 0xd1c5898a1897db 0xb9455b4b1388f6 0x109c21486ea85cb 0x2fd610182b6956f)))) (q (q (q (w 0x11bc08883a300c1 0x11ec47e4c0188e2 0x303e0d782869817 0x22bc31485930fb9) (w 0x22be4ae85e08b27 0x1824aec30d0c51 0xcbc1988249027a 0x66c0404c11854a)) (q (w 0x1cac246848f0916 0x13c2040ca310c66 0x135c55244f19296 0x2a961f483629297) (w 0x5ba609c0090071 0x16343164c178756 0x166c2cc87dc8c5b 0x24006870c9833))) (q (q (w 0x307e11385cc9837 0x184a610c75713c9 0x14c46104c23920a 0xb12612c1af052e) (w 0xa5c6074c2785fa 0x30ae29285269853 0xc64616c0d70511 0x14dc1ae88788633)) (q (w 0x30be2ca862890f3 0xaba618c25300e9 0x30ce16986630cda 0x2c1261ac9c50721) (w 0x110c07d4b0581fe 0x162c3ee4c37807e 0x23641324c398b12 0x93c29881d091b3)))))) (q (q (q (q (q (w 0x90c18283349877 0x306e0058c1a987b 0xbb23d0c4270f41 0x210261fc05d00be) (w 0x372620c85f0906 0x1f02621c163014a 0x2d9a3e0c0610746 0x31161468291050e)) (q (w 0xd3c1e3837907f5 0x23ec4324c4786a2 0x21a2625c48d1893 0x313636988f30c3e) (w 0x95c2ec86130bb9 0x31462f0885c989f 0x313a629c5dd0bb1 0x12b215ac475056a))) (q (q (w 0xd3c5e18c470a6e 0x311e18189c50026 0x10b4627c48d109d 0x31361778c4d18ab) (w 0x219a62bc48d1099 0xb8c30a4c4d989a 0x12cc2698c4d18b3 0x2f0c15a85d3188e)) (q (w 0xad61818343138a 0x23ea623c4bf10a5 0x55c42b4c4d891a 0x31764a7884e98b7) (w 0x1c7c47c88f318b6 0x219c43285e10e42 0x3186299885898bf 0x4c4e2834f1786)))) (q (q (q (w 0x12fc42842b5856a 0x12fc4264c6390de 0x21d425f885498cb 0x14bc5e1885898cf) (w 0x4c15a89c5069e 0x21d46268856856b 0x26544324c6990e6 0x31b626e847298d7)) (q (w 0x174c2a5860d18bd 0x11cc23a84d307f2 0x46c63682ef0686 0x3c009835100ba) (w 0x317e15a807d138a 0x317c23a85d311c5 0xe1c08d8c6d0636 0xd444e2834f00ba))) (q (q (w 0x1fc03e8013001e 0x59423942b5856a 0x4c1a74c5f82da 0x152c499885898df) (w 0x271462f800b046a 0xad615a8c6f06f2 0x31be11a822d0a99 0x2a638cc650c3d)) (q (w 0x1eb44334c7385fe 0x31de0f1819698eb 0xce61bc8339069d 0x17321bcc4b31329) (w 0xf1c1a94c79878e 0x443c24c7b870a 0x17f263ec34f06a6 0xc8c2874c7f8f5a))))) (q (q (q (q (w 0x109c21480768647 0x8d419c852a9903 0x21a2641c8590462 0xd42635c4b318d6) (w 0x1e1600680090f0a 0x34642c0090dfd 0x1e2636cc6d190f 0x11bc644c4270852)) (q (w 0x1e146364c8b89ba 0xa1a636c9c51916 0x1e9401b83870646 0x109c214834f006a) (w 0x271423a84730bae 0x14fc635432398f6 0x1e14644846f0f4b 0x31b418d832318fa))) (q (q (w 0xc8e4e28c5f05de 0x21623c2c5d30c19 0x320c1914c6d8a6e 0x320e17f8323856a) (w 0x271462f8c8b190d 0x11bc21386fe990f 0x27141778c6b117e 0x31841a74c6b990e)) (q (w 0x322e29a8858990f 0x320c19182b518d6 0xe141e3841c8647 0x320e148881a98d7) (w 0x10f2646ca330fe9 0x320c2f14c8f8b56 0x10a45f74c9190e6 0x1c744ca870c97df)))) (q (q (q (w 0x325611a854a9927 0x341a8805f02dd 0x1b7c2374c97938a 0x317c64a8c971912) (w 0x325e19182b5138a 0x2b662148ad90011 0x326623982bf0a9d 0x326e11a887d00ed)) (q (w 0x327629c85330b59 0x12cc1a780791926 0x152c31283f9001a 0x317c5f78c991936) (w 0xc8c15a82ef138a 0x59408d42b5992e 0xc2c00641398272 0x109c23b816d09ba))) (q (w 0x11da191c0110272 0x26d40088139084e 0x1e9409cc2b5138a 0x26d44e282ef0646) (w 0xc8e15a83cd06a6 0x343d2c00b1909 0x190b 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1531274456075919364),(1,9039904515644164767898),(2,188022998655046),(3,132507124949175),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,72846599242925462586622112),(12,17716936713),(14,2545817330752501710854),(16,10403119255),(17,169329421647892),(18,1062978720179380399),(19,856739739850376759401481732117),(20,106663500726279),(25,106663500726409),(26,106663500767378),(27,106663836401810),(28,109414427410578),(30,12396644407632502292552),(32,13423018121),(38,15089778950057228369924),(39,139104127639741),(40,1071986469458370723),(41,169328817659929),(42,16712081624),(43,1121528813467541688),(44,14094708658021329199135),(48,13691617436),(54,14942214005766452543494),(55,71939757133108620098388130),(56,563009331009093652),(57,10940022933),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,6247222346704232689837237120139268),(65,229256563884129),(70,855785096552530083),(71,15786225513309700026372409321471393796),(72,4685909895567825682454),(73,17114710203),(74,188022796754963),(76,1270064574820999191),(77,104465886920854),(79,1269909),(83,140203907702971),(84,12987079853770187432016),(85,26941122248743),(89,1769928398861287428),(91,544986136205041689),(95,10470203538),(96,10470228117),(98,1044936280432279688),(100,130857655181387),(104,11437553315291949621286),(108,86871620378770),(109,549702808134476043133176184978),(110,100066162565266),(113,12618833985101403201556),(114,1121530463137759416),(117,1139515171880190122),(128,1932094271880609811),(147,140200014921894),(148,1891580569482674205),(154,1121523864054464665),(156,71335220539920996980220090),(166,22951878678),(167,113263322398919),(169,11031495253841127014404),(171,186925366124612),(183,8707921659766498492578),(187,58488323967010291819049217148701564932),(188,1297089471455674396),(197,123156108107928),(201,855787295844130979),(202,103915862737067),(207,11544076450),(209,19730382887),(217,1040435979809480854),(218,1035927981531652258),(223,130857387475129),(242,1058459173606678686),(248,163834547781675),(255,102266259726501),(257,130857655943341),(266,1720444884227596335),(269,208915598770253),(270,1396146674501804054),(271,113261375971486),(285,167129056133164),(286,167133284016172),(301,139104060407869),(316,25233924151),(317,1896067126343770137),(318,17114603679),(319,606662861238527942963800531103),(320,113262516822174),(325,77076621914775524683792534),(346,8707912662465063198911),(347,102266125508775),(349,25703448644),(360,169328750395421),(362,1711436585461309485),(363,7870515798429806254981881165643780),(370,9335110951675620638893),(377,1720444884227678255),(378,1720444883153936415),(381,2535489386385262585722263803396100),(395,140203504623791),(396,9408668240539762811033),(401,71335257482948740300398778),(412,15637995717),(422,112163609419970),(423,13423386818),(424,13691822274),(425,13691846853),(428,179225630408775),(433,113263121064130),(434,126457663258823),(435,70126184012814281074090120),(438,1103481972586381366),(439,180325276262470),(442,12101964876264102830088),(444,122604070314046),(445,71334740848004541286244489),(457,15503679671),(467,7637866384454172639403),(473,181424653688901),(492,1657386792527847503),(494,337809559236263940),(496,72846304040963891955007624),(498,22952140879),(513,12987070831177568460873),(515,1585336895406874701),(517,9408915965461665407134),(526,1008921229322191048),(527,1080978823360118984),(528,1080987069898670284),(529,1080987069898670280),(530,1080987069898653896),(541,8892389116999288537254),(542,1071983718733037726),(550,8781695141206379839646),(553,123159329726664),(556,990912328639176863),(558,51683221094468),(575,12765583799854018551837),(585,208915598680093),(596,138553499295962),(598,1144046262788374758),(606,7379517353343062868022),(624,139653010940122),(626,1144037465621381295),(632,38387453493361539474391072),(635,68727597834337),(641,72846488539943021856555169),(648,27985289308),(654,7748737179928536990979777939341403),(658,131405465313438),(674,5172640918833043056620468260135066),(686,126457663045790),(696,138554573168874),(697,8781708629464334090410),(699,138554371817629),(705,38085258846351244239437830),(713,9408924949568222904471),(722,8892235968219987624089),(723,8560194574893215678617),(733,1013424269528850457),(758,117269973957713831009583108),(769,1711498158918041660),(772,3449143),(773,188022797033503),(790,1148550411634589886),(791,12282355862),(792,12987016787982040137801),(793,169328549068825),(794,216055242866692),(795,136905574064281),(796,218254266122244),(797,220453289377796),(798,14794631044877875544068),(799,15089787958356128956422),(800,14462675240287337824262),(801,2891897),(802,1661881595122647120),(803,23019331640),(804,4464621025928227291209),(807,14315015698961427202052),(808,22971398560786951849508868),(809,14610163604140780027908),(810,1860000941231734803),(811,14942204997467551956996),(812,139104597401825),(813,14351918195407746891782),(814,71939757146614470372851874),(815,14610172612439680614406),(816,23575750731575332442406918),(817,208915598770235),(818,186925366124549),(819,1013431976446263449),(820,3137883),(821,3547417),(822,3121467),(823,50581561868308),(824,3514649),(825,3383643),(826,68727597793340),(827,3219739),(832,16175128751),(834,3186983),(836,3252519),(837,9039890987802718191773),(843,188025011822665),(844,3416373),(845,3449141),(846,196266852548644),(847,9408897926320587399322),(848,2793783),(850,12064521930267762491398),(851,9408974497960485568636),(852,3547447),(853,3383611),(854,3416379),(856,3416411),(859,130857454854319),(860,193137688850243785514731831302),(861,106663500726277),(862,3219787),(863,1121523313090527368),(867,3449161),(868,3481929),(869,2695479),(870,106663500726289),(874,3187055),(875,3449173),(877,37387422334996),(879,1058468521871622306),(881,128656686538949),(882,981891382267494490),(884,873800593164091450),(885,126456857641106),(886,2842965),(887,927837191354384408),(889,900826588974825544),(893,279807093454717276362448961568),(894,3514721),(895,128655880896658),(897,3416421),(898,3449189),(899,23958421524),(900,69516112662215539636289564),(901,139104597278907),(902,1144020968852832382),(903,33854018477700042127966214),(908,1085498367650930864),(909,3022969),(910,1116999371088609400),(913,572023679236948024),(914,1139544861244612795),(917,51681073487897),(918,8265069193209423577184),(919,1135013769598091388),(921,563016481123041336),(922,873798394140835894),(926,1715923141249425482),(927,16712106225),(928,1400997),(933,3137851),(935,139100771770522),(936,26642595879),(937,8670956118423893475523),(939,70126220793699242125705382),(940,1071984270166769839),(941,186925366075412),(942,1585336894333091920),(944,208915598630972),(946,106663500726383),(948,1148547113099509926),(950,9298240007917838893258),(952,1135020367473262716),(954,66524480462884),(956,572007736318287897),(958,1071983717927633042),(960,188022998654998),(962,139104060408019),(964,207266465562715),(966,136905641214076),(967,2287666511907643400212),(968,17114685615),(970,1071986469458288813),(972,981884784526180375),(974,572023679639576631),(976,1058467972988494019),(978,1053955575522902174),(980,1720444882952609847),(982,131957099831405),(984,1004404981955256466),(986,1085498367583789254),(988,8781708636061336715426),(990,9039976582034362949807),(992,8892402629446632571036),(994,140203504943311),(996,9298167941526634250437),(998,12961514573075396092700485439597887492),(1000,131956429430987),(1002,76171182081805395611500753),(1004,123159933067357),(1006,113261375897751),(1008,1080966173539803194),(1010,1135030266232406189),(1012,74054897792164145543757970),(1014,1053963822665654466),(1016,136905372737737),(1083,851282594758877330),(1084,127007083487415),(1085,7969817686545534206088),(1086,1071986469458452675),(1087,196271215050812),(1088,187475122028636),(1089,14462598659850004201478),(1090,23575750718057935685074948),(1091,8080619774019274047683),(1092,123158724870213),(1093,1720444884026351671),(1094,139104127639708),(1095,12433456811741953523718),(1096,3375225),(1097,3137657),(1098,3383607),(1099,210015244001311),(1100,127007083511974),(1101,22971214012267127004774404),(1102,2804103269133402030084),(1103,1062978719374139562),(1104,213856219611140),(1105,14499483139698522718212),(1106,1582216129875072045039775274549252),(1107,4807512969243795248667651682418851),(1108,4612194985665668710460),(1109,1139541013624758459),(1110,139103053766828),(1111,8120746006),(1112,3137877),(1113,8376949636931509723156708956700678),(1114,27985150025),(1115,51683221094420),(1116,3088737),(1117,1396149973103861785),(1118,3481957),(1119,999920078253678739),(1120,123155503644693),(1121,208915598811181),(1122,140203907596495),(1123,1071984270166974655),(1124,508960090515800137),(1125,7010605019008228155546),(1126,131404995747998),(1127,1085496718316355754),(1128,136904701427875),(1129,1071985917487964323),(1130,100617260621977),(1131,1387177408666730532),(1132,66524480471060),(1133,104465887019183),(1134,3252551),(1135,69827109437534),(1136,3137879),(1137,136905573990583),(1138,20669988869),(1139,139104060407987),(1140,27649843256),(1141,136905574121655),(1142,139104932921527),(1143,136905171460262),(1144,3088753),(1145,3383679),(1146,4686017981958144327735),(1147,207266465562686),(1148,3416405),(1149,8120926276),(1150,66526627954708),(1151,208915598770267),(1152,8120623109),(1153,572023680512278584),(1154,16980213949),(1155,27918278712),(1156,66526628053048),(1157,227065191194718),(1158,1121528813937016968),(1159,8670969634171383210138),(1160,210015244632155),(1161,1720444883154198590),(1162,210021687222334),(1163,2785285),(1164,3137845),(1165,3416445),(1166,3121529),(1167,563016480049299512),(1168,140203907670206),(1169,855787295642869920),(1170,16712106216),(1171,16712106215),(1172,102816686727318),(1173,132503903338656),(1174,1720444884227965007),(1175,27717001295),(1176,1004372544012664888),(1177,1071983718196175011),(1178,27984994329),(1179,7140121263267935896183537427251224),(1180,1148547112294277310),(1181,139104596238397),(1182,210015244378174),(1183,3449209),(1184,1139544862318100641),(1185,1004372544013058104),(1186,210015244394575),(1187,188574767890526),(1188,106389051217826614434390085),(1189,71032693923596414051778719),(1190,140203236507855),(1191,210015244525630),(1192,130857454854327),(1193,16712105989),(1194,3121493),(1195,209460992081940),(1196,139104396091548),(1197,8080529691030267969683),(1198,17114710175),(1199,208915598811228),(1200,1067476271016558792),(1201,2892117),(1202,12987016787982039982112),(1203,1414199006632304666),(1204,210019539738721),(1205,208915598811196),(1206,12581188418360430002249),(1207,3383639),(1208,940939010721994268070910853211),(1209,3449175),(1210,25703465030),(1211,69825498497086),(1212,1400689309207945241),(1213,140203907703006),(1214,3137917),(1215,210564866211932),(1216,72846562340430115979526305),(1217,1860056472475123774),(1218,8120664089),(1219,1720444883153936439),(1220,130857386434599),(1221,1585320401323122720),(1222,945879890288338208386951086135),(1223,1013428673683046536),(1224,2695289),(1225,3448953),(1226,69827109306430),(1227,3407993),(1228,3121273),(1229,8120926228),(1230,8120729620),(1231,991237),(1232,132503903371448),(1233,210022760964190),(1234,1103504516601798815),(1235,17114579127),(1236,1085495067438309552),(1237,103365905473687),(1238,139104597410011),(1239,139104597278877),(1240,139104597450971),(1241,8892375605649106927791),(1242,14832672962),(1243,1067481769648562348),(1244,104465887019174),(1245,1085495069048692899),(1246,8560329682882506653832),(1247,1044962119425327240),(1248,101166882226237),(1249,136355617038456),(1250,1663173),(1251,1121506818872516758),(1252,1062978719642673354),(1253,1121531012356432031),(1254,71335294317890093436231882),(1255,68727597834332),(1256,22817767449),(1257,188022797246543),(1258,572025879401340998),(1259,25300795465),(1260,25233924121),(1261,11437553315291882373142),(1262,186921540591653),(1263,1085497268340744399),(1264,66526762287160),(1265,130857387499718),(1266,127006345191602),(1267,17114710199),(1268,8120926281),(1269,22817570841),(1270,1585455091832971296),(1271,1396146674501730329),(1272,188021186420761),(1273,1657439569421647980),(1274,13577312604387119964205),(1275,17114316911),(1276,208915598770273),(1277,139104932921528),(1278,13577312605488510935113),(1279,210015244632161),(1280,70730351788226115544768659),(1281,1720444884227645487),(1282,3481969),(1283,1071983718196240547),(1284,230905831325793),(1285,139103322218668),(1286,8892402629997261234383),(1287,596759038581902315398909116508),(1288,132507057873052),(1289,8080624266071344644251),(1290,63475652987732343903125651),(1291,25569230916),(1292,1585320401323122768),(1293,22817767497),(1294,4686036005154961473596),(1295,8892393620597372223599),(1296,210022760964193),(1297,9335137999664952705249),(1298,66526762172438),(1299,3121505),(1300,187473041219609),(1301,4612122919274463854624),(1302,101166882226239),(1303,1544768760807088150),(1304,51683220971545),(1305,188022797033497),(1306,563016481123303480),(1307,4686036005156035477596),(1308,210564866080828),(1309,3137905),(1310,1724940787072729168),(1311,563016481458847800),(1312,114856845130878787506790492),(1313,2892119),(1314,22952468574),(1315,208915598639163),(1316,22818824260),(1317,188029844250718),(1318,71335294326897291684176051),(1319,69826371108934),(1320,8302025739449348128927),(1321,210022760964158),(1322,130857454854307),(1323,16980582631),(1324,1085470876638748832),(1325,9187577554574280941721),(1326,140203907670238),(1327,207270760669294),(1328,1477242806694649926),(1329,855787295105876121),(1330,129758144053359),(1331,140203505017054),(1332,38387564232380472663433271),(1333,210015244181535),(1334,1085497266528657584),(1335,1657393389933281360),(1336,134154512982199),(1337,131957302050973),(1338,11585127268431583174682),(1339,68727060791369),(1340,1040435979876753586),(1341,4612194985665668546608),(1342,1085498367852257482),(1343,8892402627797768020144),(1344,1117027413937463531),(1345,136903694819512),(1346,68010268694084402667577494),(1347,8670825501939333480611),(1348,572023680512303195),(1349,188025011920918),(1350,1711436585126076507),(1351,16711753881),(1352,130857454854215),(1353,127558851878983),(1354,7416419867933875028116),(1355,1076458179221815459),(1356,208915598376989),(1357,139104932954299),(1358,8670825501939333480623),(1359,1396146674501820463),(1360,900829338626359447),(1361,1013414382380908701),(1362,114912388505794),(1363,1004407182857732255),(1364,188025011920966),(1365,13577366650332568428592),(1366,1387159816547794973),(1367,8560194582591139020881),(1368,1720444883153903647),(1369,1396176911138742319),(1370,1720444884227989583),(1371,126458535764130),(1372,8781708629464334090403),(1373,8892344075504718553248),(1374,1004406083547447455),(1375,7010609527555859161247),(1376,855787295642722459),(1377,71637525772793750729613466),(1378,7969898764533436194964),(1379,170428463505433),(1380,71939757236704607144108230),(1381,1062978720179642575),(1382,13577312605488510902349),(1383,1085497268139319472),(1384,1085495068512084144),(1385,846777896827855001),(1386,9150598492536652300488),(1387,210015244476478),(1388,71032583247640517277892755),(1389,7969898764533436194966),(1390,119860459299015),(1391,1540282754305286169),(1392,2292152470062705267505270049783812),(1393,139104597401820),(1394,8560293671679284551816),(1395,139653010899039),(1396,216059269972043),(1397,25502392365),(1398,186923487027220),(1399,22817767501),(1400,22817808461),(1401,134155116929171),(1402,188180185373013794954013704196),(1403,860289794953273506),(1404,1121530463204597913),(1405,1032545359389986467116031819780),(1406,140203773083706),(1407,139104597401819),(1408,193520556818449),(1409,1121530463137636505),(1410,225328058917425861911772184580),(1411,1121530462130856089),(1412,927843789497942074),(1413,12618653910390977314841),(1414,1044962120566325414),(1415,11437553315291949621270),(1416,186923487027225),(1417,53332421509193),(1418,1085498367919390893),(1419,76473229060259465408258235),(1420,186923487027273),(1421,1139541563380416668),(1422,462800137484067055282883919338116237803524),(1423,1085496718383702214),(1424,22817759309),(1425,72543851211628798138712224),(1426,9150512897751291936888),(1427,1004407183126167711),(1428,169328750559261),(1429,22817767453),(1430,22817808413),(1431,1071986469458256035),(1432,195720318099492),(1433,231451224637476),(1434,68727060832329),(1435,231454446002212),(1436,14094897809208430526543),(1437,4464391322003917176874),(1438,66526627954707),(1439,20106541023113979576993762021455478788),(1440,999920078253867035),(1441,22817611796),(1442,12684927138),(1443,1135044010933035132),(1444,188025011970070),(1445,188026622828641),(1446,8781695141206715383966),(1447,22971214012268776272216068),(1448,1121528812863561912),(1449,1121523314298650777),(1450,22817767443),(1451,2801671),(1452,871613161440246243376700293144),(1453,1585320401322893343),(1454,72543851211630997027774617),(1455,285878490688016073626736040033316445072090396727754756),(1456,12214804485),(1457,1085494517682479270),(1458,118479416146543790858043398),(1459,927841590474686518),(1460,990912328639266975),(1461,17114652847),(1462,134154512949411),(1463,11437553315291949621273),(1464,12987016787982039982109),(1465,12618428731513885835358),(1466,208915598811195),(1467,4612122919274464018491),(1468,208915598680123),(1469,111232391533908836370202668),(1470,13624737989),(1471,37783101313559912447180873),(1472,74055377407511161772409019),(1473,208915598811233),(1474,1139544862318362811),(1475,14094852882615577092168),(1476,202317723713553),(1477,13624737991),(1478,1769944891669921796),(1479,22817611801),(1480,22818824212),(1481,1139544862318403771),(1482,16645005437),(1483,69826572312649),(1484,1135026961388634207),(1485,8892344074404938490016),(1486,180333329285137),(1487,130306960498860),(1488,1135044011470168188),(1489,1085496718383702182),(1490,1085498917607686291),(1491,567654461237064957555474871938106481754116),(1492,981873240057274514),(1493,139101912670395),(1494,76775645059173299799933110),(1495,13691756731),(1496,68010268698602297355395227),(1497,4464621033075992297528),(1498,855786745484386458),(1499,2287666511907643375636),(1500,37387422335001),(1501,2509009425842751848468),(1502,140203236245679),(1503,423372453591834649),(1504,1121524415354052760),(1505,1062978718233223331),(1506,136905574195383),(1507,1067421839284207672),(1508,71032915230477703850606754),(1509,132507124990184),(1510,8855310942778535420013),(1511,20855593827941525949038596),(1512,20855593796416328557445124),(1513,136904768422067),(1514,17114579131),(1515,65288783480752204265234568),(1516,9187528014427953094850),(1517,140203505017022),(1518,1139543212849717450),(1519,1121530463137636536),(1520,127558852591655),(1521,1720563082667474975),(1522,1860056472676450383),(1523,14093884491595489140783),(1524,1085496718383702087),(1525,230905831325756),(1526,139104932741298),(1527,990912328102273171),(1528,10330428913095199105044),(1529,1004406083547381919),(1530,8781708636061336690855),(1531,186925365960777),(1532,8080520683831013228691),(1533,1139544862318485724),(1534,1013414382112473241),(1535,140203907670199),(1536,71032583247640519694049452),(1537,1531283802864001044),(1538,27985420380),(1539,1387159817151774756),(1540,186937646710809),(1541,544988887333142548),(1542,169332106035256),(1543,1040432681274720406),(1544,1121517816941887676),(1545,7600954881358488158366),(1546,14094708658021329199151),(1547,71335294313373298058428578),(1548,1076489519061254295),(1549,1144027566728003710),(1550,22817513501),(1551,8892402629995650343087),(1552,8560329682882506670246),(1553,139104060408012),(1554,132506654793906),(1555,846779546565230746),(1556,127005875388566),(1557,8818588629354134683806),(1558,7010591510957521100953),(1559,140203907334319),(1560,873798945037607058),(1561,563009331210444826),(1562,8560226110537645736072),(1563,8301940157860208124052),(1564,1085498917607686295),(1565,1085494516138688648),(1566,101167352111264),(1567,138552223965370),(1568,138553901924445),(1569,12215083159),(1570,510085099804764146317266985017),(1571,1117015861414002783),(1572,136355146072132),(1573,1117021358837735492),(1574,68727597703236),(1575,128657893859421),(1576,25234964710),(1577,138555109818546),(1578,1531352531199828036),(1579,126458870603869),(1580,1139544861982818491),(1581,12544930007581606256708),(1582,1720503715549405246),(1583,990912328102305951),(1584,136904903041225),(1585,1144046261780742239),(1586,126458870620255),(1587,1144052858850607199),(1588,9372081032905024847940),(1589,1049461872507076805),(1590,15705383113),(1591,129758144225455),(1592,1720501516526149694),(1593,927846539149467806),(1594,138554573144173),(1595,6899884020519453098147),(1596,8892402629995449065648),(1597,15638077637),(1598,900828239852978331),(1599,1711499815500619836),(1600,120410684645538),(1601,1144014369366941753),(1602,128656686301342),(1603,1121524965713682626),(1604,120410684907682),(1605,16712024297),(1606,12618410699517216636983),(1607,76775645036653653402173598),(1608,1693493114512523390),(1610,1062978718233256111),(1614,76775977100566077822804142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2195386,get4 s2195386 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2195386 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x307a649c07f0635 0xf341a94c1f846a 0x326625f8a36992f 0x3264dc95f10dd) (w 0x5b44da80130dbe 0xad409c845f192a 0xfe400641398646 0x1b7e06587f48647)) (q (w 0x182649c07d1925 0xea42d64c95893e 0x31bc0f0854d0a9e 0x32864da82b4993f) (w 0x2b2626e859d1591 0x328e40c8ac71009 0x3122652c1e10a9d 0xad4624c4790686))) (q (q (w 0x11dc0b68322994f 0x153c637887d057e 0x329c191c33b084e 0xfea653c1391942) (w 0x31841a943fb89a6 0xc8c65382b5079a 0x20a209cc1391942 0x26d428242b58bc2)) (q (w 0x2408d432389aa 0x137426f8c8498c3 0xd341e6846e9943 0xbc4412434d96fa) (w 0xbc440c4b7d9026 0x2df430f4ca79056 0x32a64e2846e96fb 0x153a655c4bf1205)))) (q (q (q (w 0x7942a64cad83be 0x32c616982b0995f 0xd3a3a5c74b0559 0x312c4274cb38a7a) (w 0x11bc26a8c4b90ce 0x32a265ac343138a 0x56c08d4ca9936a 0xd3a283c4730a0e)) (q (w 0x7940b74c6d98da 0x271402f854f16d2 0x32de56589b506a2 0x209a618c2551861) (w 0x32ee4e78cb9948e 0x201265ec19d032d 0x3c0b74cbf93d6 0x17c23a87b11983))) (q (q (w 0x26d41a889c500ba 0x2042661cc6d0f92 0x331e4118cc58f52 0x332614882950fe5) (w 0x153a65bccb718d9 0x2714665c54b045e 0x32a42698cb70aba 0x2ec2654cc6d1986)) (q (w 0xd342388387070a 0x330c4da8ca909ae 0x7941fc8472869b 0x315c65d43858236) (w 0x32fc2f087211236 0x178439088f901e6 0x11cc0ad8163017e 0x14dc2d6885d09be))))) (q (q (q (q (w 0x141a079c07d0852 0x5bc1c280f309ae 0xe242a5854f1996 0x271402e805f070e) (w 0x26d41a8834f18f6 0xd0c636834d0852 0x14dc1a740f39966 0x11d4660811a869b)) (q (w 0xd444e2805d00be 0x27401a4385936a 0xe161c28c6c813b 0xd421c4cc8d1011) (w 0x1f45b486e30746 0x1df21c2c9b5070a 0x23ea283c43d1266 0xe12371c99d025e))) (q (q (w 0x3ce07989b50f0a 0xcbc19982a30315 0x1e1658087d6870b 0x3202499c0b91339) (w 0x1dc254bc5d7152e 0x2ec6592872d189a 0x3c209bc1371581 0x8640eb4ac1838e)) (q (w 0x16ca0ebc2b1055e 0x1ffa0fbc5b703ee 0x28cc3fe42199466 0xea4269846e855f) (w 0x313625f88208563 0x26a4e4c3a91391 0x83a646c035006e 0xea44e6423f847e)))) (q (q (q (w 0xcc40e28332939b 0x311e6238872838b 0x32a6415848d1041 0xa22659c0a50069) (w 0x219a65bc21f0fba 0x314439088f918aa 0x315662b885e98a3 0x32ee436848d10a1)) (q (w 0xd3a660c533069d 0x1572079c0f30a7e 0x332c2d64cc380ea 0x33365e180790a96) (w 0x2a667c5870f81 0x2bc4ce4c7798ee 0x45c26b847299a3 0x1e403a8bb099a7))) (q (q (w 0x69463b4bb180ee 0x7a41654c778016 0x31de2eb8c7699ab 0x1dc03c8075191d) (w 0x332c5648cc299af 0x271421488591786 0x6940e082369593 0xfec2ae8c7703c6)) (q (w 0x33342568c4b19a6 0x4e41a18ac90dd6 0x271463d842901e6 0x32820d2c34d0672) (w 0x333c5d884691196 0x175c1a183230c56 0x17c02e8c7b0852 0x7061a7838706a2)))))) (q (q (q (q (q (w 0x15ec2828c451285 0x1e403a8bb10e1a 0x152c38e8037006a 0x7046368bc31996) (w 0x3cc09c8343034a 0x271463d84290bae 0x3cc62c834f070e 0x70664381a58ba6)) (q (w 0x27140e08bc3156d 0x69607981a51982 0x65a0e0c25719ad 0xfe4295423783ba) (w 0xb64452432387ea 0x11a61e083508673 0xb2a0d2c1a508de 0x134c628470d822e))) (q (q (w 0x232e5f786ea8e3b 0x237a4a1c4d31895 0x335246fc5cd0af6 0x95c5434ab784ae) (w 0x2f0c2358ab6950f 0x2b2423488ca9593 0x4e40798c6d034a 0x1cac3ff40f3869a)) (q (w 0x20545188800834b 0x332c006434d9976 0x11a62138b69139a 0x21920e1c1c3065d) (w 0x83c03083c711be 0xae416088690386 0x31e403042c1848a 0x2eba465c1d9045e)))) (q (q (q (w 0x219443488df078e 0x91416088cb0586 0x109c23a81110272 0xb06079833b08d2) (w 0x321e3cbaf041d 0x2da425984d30582 0xb06079833b084e 0x237a38ec3430e39)) (q (w 0x1c740068c6b048a 0x11a4259886910ca 0x3cc19d842716d2 0x2162160c5310582) (w 0x1c76079833b08d2 0xb7c11fc1d9047d 0x340e1823e9197 0x70e124838509a6))) (q (q (w 0x29ac5ce8b570671 0x17f448b8c1d125e 0x246c36488f312de 0x1c84393871f11f2) (w 0x21944338c750bc2 0xd2c1c988691026 0x4e40e180610762 0x4444a1800d0422)) (q (w 0xae462941c38686 0xb0438e84270386 0x11a4213847516d2 0x109c65a80f30676) (w 0x70e079833b08d2 0x70e0e182e30c26 0x1ec409988770389 0x70c5b481390022))))) (q (q (q (q (w 0x3cc19d842708ea 0x3cc19d842708de 0x71612383328387 0x8461618223065d) (w 0x70a111cc7f10cd 0x3cc19d84691916 0x70e246880e81e7 0x8fe26984d70019)) (q (w 0x186a15cc9b501e5 0x7844568c690576 0xaee26f84b308f2 0x5bc10081fd0665) (w 0x8fc00681610576 0x227c4e48ccb0af6 0x117c09c834310fa 0x4e615c801301e6))) (q (q (w 0x3ca100cbaf058d 0x3209cc1391892 0xae626e84df177a 0x3cc1e6853f06a5) (w 0x176c4d641398272 0xb0612683c68577 0x2ed219cc5010665 0x312219dc5d708ca)) (q (w 0x1f2424f8061194a 0x27141a884270272 0x14321a5c0f3079a 0x31ec1a5811b02b6) (w 0x11dc0088353070e 0x4e43e4849f138a 0x3cc1e68351084e 0x3cc1e683530a7e)))) (q (q (q (w 0xd0c47d885c8237 0x46c15d80f308f2 0xf3429b83528237 0x11da079c11b01e6) (w 0x46e213800d022e 0x3209cc05f0fc9 0xbfc0e242bb874a 0x31bc2c587bc838b)) (q (w 0xe1e24d8c948697 0xb2a1e3cc6f1539 0x15ec47b445f8bae 0x10a403a471d85de) (w 0x2459247b1884e 0x142c1c585088f7b 0x175400182c48fcb 0xb7c0c982368007))) (q (q (w 0x17545da8002846f 0x50c1e184b08007 0x2ed41628477070e 0x18243bc119117e) (w 0x11c42378111073e 0x25fc30e487d884e 0x153411985ac91bf 0x2f0c0f481970752)) (q (w 0x23de12c8bf8832f 0xe9615e83a508ed 0x309a4a1c4dd1189 0x151c164497f84a2) (w 0x26b660084730bae 0xab24e4cbaf12fd 0x75453249cd85a6 0x1abc3a282ad0c3a))))))) (q (q (q (q (q (q (w 0x43e08784708d5f 0x1aba532c2911015 0x24fc16986630aa6 0xd2357c7211236) (w 0x1254327403581aa 0x30742ff40d5892e 0x134444188a3092e 0x2a6616d8a98953b)) (q (w 0xf4a564c4430ccd 0x2c962b283a30936 0x23ea5d8c1e100c1 0x2c921a4c349092a) (w 0x2ec25f7c56501e6 0x2ec616282c30222 0x2eba5fcc25910ed 0x2f0e5e18a870746))) (q (q (w 0x2c9255cc2571571 0x1c742a64b258832 0x292238ec1e9156e 0x29262f0872111f2) (w 0x22fc375819d0581 0x2c940f0889f1492 0x1baa160c833068e 0x1e8445f81110e3a)) (q (w 0x1784160838700c2 0x3cc259853d164a 0x1c7608884768583 0x96443b8a150011) (w 0xb061608c6490ef 0x17f423c82cd1359 0x246c42f85530bf6 0x284408885e10e42)))) (q (q (q (w 0xb0625982c10ace 0xcda4d6c9e91075 0x29261518a158312 0xb3452489d10ff9) (w 0x23e412584790bfe 0xdda60ec5e10e42 0x266460e4c278032 0x26b629e8479135a)) (q (w 0x83e0ce81df041d 0x2e940edc1db0a99 0x11c415881150012 0x6040054c1d8852) (w 0x277c2de858b0a16 0x12cc3d086eb165e 0x16f64d684b3183a 0x70c61881a71979))) (q (q (w 0x2c2ff8ca91116 0x277c2bd858b059a 0x92c0ef8b2f041e 0x2e940ed8ad883bf) (w 0x1bac2148471022a 0x246c09c87a103be 0x178438f88f30e42 0xb0425985bd18ce)) (q (w 0x77e523882283b7 0x113a125c58b195d 0x616282850b030a 0x305a087c429021d) (w 0x92c00545bd8026 0x2354408424b93be 0x175c22786af05e2 0x5ec085850908e2))))) (q (q (q (q (w 0x12cc41186eb0496 0x2c941c38061021e 0x3ce2de80f30966 0x246c0798c5703bd) (w 0xb040ed853d0e42 0x612079c85f0bc2 0x315c2fd410f870e 0x1784390891b10be)) (q (w 0x154c29e84b3021e 0x3cc50885670b82 0xb4c41240f390b2 0x3ce079885c821f) (w 0xdba0c2c41917dd 0x1b542c083e307b6 0x187c1108bf70c9e 0x23cc5758a990c36))) (q (q (w 0x1c7c47c891b0d92 0x217c2f087210e4e 0x16bc3ed87731066 0x3ce42e80f30a7a) (w 0x2320edcbaf1761 0x614611408d84a6 0x6162b18c65093a 0x77e58a89df0839)) (q (w 0x77a0c2c18501e5 0x127445684a10ac6 0x1c7c479861b0af6 0xefc48241df8bc2) (w 0x93c30985cd0a96 0x1c7c479861b0af6 0x158c29e81df0bc2 0x3ce42e818501e6)))) (q (q (q (w 0x21620c2c64d184d 0xbfc19940f381e6 0x3439641df975e 0x11bc50984728497) (w 0x91c2c589808583 0x193611682c486df 0xb22357c16d164d 0x264c43946d584ae)) (q (w 0xcdc0c189588e5b 0x3cc43049818c26 0xbfc1c282c481e7 0x105c282438585c6) (w 0x31544e749ad8936 0x9ca509c85b10be 0x1bc424c4ad98522 0xedc047404d809a))) (q (q (w 0x16cc30e81f5042a 0x27d2047c1310b6a 0x23e41a48a9d007a 0x23c2bf865b0da2) (w 0x1c8448d85fb0bfa 0x1c9c502871f11e6 0x1eac26887730aaa 0xda42f084cf0fb6)) (q (w 0x23e42f885b09d6 0x10e40aa80c71109 0x1ff43b987ab0fb6 0x90c11f87a0818f) (w 0x3ec07c832d013a 0xa8c0c48443007e 0x15f41778ab9018e 0xb34411857b0afe)))))) (q (q (q (q (q (w 0x186c42c861f08f2 0x25bc2fd85fd0cc6 0x1c8438f891b11e6 0x178442f885b0aaa) (w 0x3cc42e8541011e 0x2184079885d1426 0x2762bf86a4811f 0x174c0888ac30d15)) (q (w 0x82410281c8818f 0x2f5c61e87dc8393 0x263c3f284d309ae 0xfc24e81890886) (w 0x46403c42058546 0x1266180855c8693 0x186c5c381550139 0x25bc21c8ab518e2))) (q (q (w 0x1784632871f11e6 0x216c3d587db06d2 0x15040478205109a 0x6440da408f81e6) (w 0x23c42e409d8456 0x3ce0f088f6811f 0x152a102c2950fe9 0x15063e8842107da)) (q (w 0x1c8434c88f91811 0x1a2e3fe82950bc6 0x31c308408f811e 0x31e44684a31156) (w 0x72047c08f10b9 0x5dc21c401d816a 0x1a961c580fa82ef 0x1d4a047c08f10c1)))) (q (q (q (w 0xeac23446d1884e 0xc4c55c807688d3 0x1bc615183348627 0x219a3a9c1870a15) (w 0x164c14547e5989e 0x30ba145c2510622 0x28444ef45938616 0x277e1698b0891ef)) (q (w 0x31824fac3c308ed 0x2fe2099c15b0266 0xc5403a8a138852 0x2b0e4af8cb8953b) (w 0xcb2592c7e10bf5 0xc2c3534b278492 0x216c62a895e8d4f 0x240058bcc965f))) (q (q (w 0x57c0b480f8974b 0x2fbe1d4876c979b 0x15725fcc627011d 0x305e11a8c09861a) (w 0x30761c3894b08dd 0x16a603e807b0b51 0xfdc1f9834100f1 0x30c64e887f2985f)) (q (w 0x167c604cc090c55 0x21640478bf90b3a 0x2fe61f983ae811f 0x3116185830d0f79) (w 0x2ede06680b5176d 0x32b200ec0bb0039 0x118e45684630ad6 0x189c2ca89431811))))) (q (q (q (q (w 0x2c1e2228b068b2b 0xb02624c53b011d 0x17c1d1849b183a 0xd1c41e42c180ba) (w 0x312e53b883c983b 0x2012627c3d10af1 0x8c40da4c5193a2 0x10c424b8b4e8463)) (q (w 0x2cc40cd8a7717ee 0x1b5c29f8833068e 0x155433187370e0a 0x1f6c3d58773011e) (w 0x217c4118c4910b6 0x15742ce88589893 0x31862ed8afe98af 0x2bfe2ed8aff10b1))) (q (q (w 0x26c2047c08f1892 0x1b241bb4c498bb6 0x31ae04f80f098d3 0xcda636c3c90ba1) (w 0x31b263bc143027a 0x31dc2584c6d87a2 0xaa42fa4c7798da 0x283c3a18a2098f3)) (q (w 0x3154632824f180a 0x2134047885f10c2 0x31ee10480609443 0x174c3e487d5072d) (w 0x10dc59c800098ff 0x1bf4430877318ca 0x25cc39888f30e76 0x315459787370dae)))) (q (q (q (w 0x2134510800190be 0x305a2cac5951443 0x259c07e847707e6 0x18ac17786270d56) (w 0x2cbe04785f10ba6 0x17fc2fe85551975 0x16541698b2f0e62 0x28843138afd1442)) (q (w 0x140a2cac85f054a 0x2d140cf83370416 0x93c0e881d3031a 0x111422080410a07) (w 0xa942ca808f0bee 0xd541fe838c9443 0x2cbe15285f6871b 0x2ee260bc08f0882))) (q (q (w 0x17da5dcc2d3051e 0x17f2643c445054e 0xd1c16989eb12aa 0x305c3fe85551066) (w 0x16546438a2110b6 0x165642f8823011e 0x7fe66581ff0a9d 0x2b1a510c44514b5)) (q (w 0xa3c3c74a5b8d46 0x25544e8478f8172 0x2b1e62a87fd148e 0x249260bc3471039) (w 0x23e2ca85db011e 0x16562e88acf0839 0x2c2a157c2af1021 0x2aba492c80118c6)))))))) (q (q (q (q (q (q (q (w 0xa8c2d34aaf86aa 0x2c2e1068b9e8b4f 0xe9a0adc15b1751 0xfd41b143a780fe) (w 0x2ea614b8c3c973f 0xc4a58ac56f1629 0x11ec50c43138b3e 0x2e960068ba49433)) (q (w 0x8da453c1e9114d 0xbfc108423784ae 0x2f962678be48423 0x21da1c2c2430709) (w 0xa3c04048778232 0x2e9e00d8ba68103 0x154463783c515b9 0xa04295843d045a))) (q (q (w 0x135426c862902da 0x229a61ec5970c4e 0x9640e048a784ae 0xb5e16a82d68383) (w 0x5fe221817f0a11 0x17ba64ac08f10b9 0x14fc4754ca1888e 0x1cac49d8a30995b)) (q (w 0x3400586f29277 0x5844e346f38012 0x14fc57284e702d6 0x2d424e3c447007e) (w 0x2742572c2a7088e 0x2a3c41948819102 0x173c4b085c8995f 0x32d62cf885892c3)))) (q (q (q (w 0x2a9a65cc30b0c52 0x93c56884e702da 0x32e42ae4aa7854a 0x10da65cc4dd09be) (w 0x1b5c4b9815706d6 0x291c4e387371066 0x217c65c8ac716ee 0x213441184b318aa)) (q (w 0x1b2e365837686d7 0xdae64a8aff06d5 0x140e152850300a9 0x2a0a563c53b190d) (w 0xdbc19a4a83854a 0x204414d830510b2 0x2b1c12387fd0e56 0x18ba1b7c55d0966))) (q (q (w 0x23cc21c8cc70186 0x25ac39b873112e6 0x217c169836f10b6 0x12cc57f855d10c2) (w 0x208c26a84d309ae 0x21741b5cc9506d6 0x2bfe513863086df 0x23da5bbc25501b1)) (q (w 0x98a38ec3a90e3a 0xa7c14248f7803a 0x25643074c9584a2 0x2e1425084a31756) (w 0x32e609c8c4e970b 0x79c18983ab0aa1 0xeac08d43138b3e 0x111c29f8c789983))))) (q (q (q (q (w 0x137c6608a9c98f3 0x2a7608b8ab700f6 0xc4c12c81190d3d 0x123c0ba84ee8627) (w 0x137c18a862a82eb 0x1a7e1288282862b 0x15725dacbb503d9 0xc4e1898939153a)) (q (w 0x10ba49cc467058d 0x1a6404048b19162 0x2132040ca330dc2 0xc4a000cc610002) (w 0xdbc63080010606 0x9fa000c8590bbe 0x1f0461c853b154e 0x76c02e805f178a))) (q (q (w 0xbf4128829b050a 0x1c3a13fc5df06de 0x2ac44a7826f1566 0x1d0c5a48b3913fe) (w 0x301435186e10dee 0x218442f8c551022 0x9fc3d587db109a 0x216400085af1892)) (q (w 0x250c18a855c84ff 0x177c1b7827f0b26 0x255c2ff40018002 0xc4e2e985f084ff) (w 0x11c21b7c9391949 0x17fa2c9c4770fda 0x1934164470f8fca 0x9140d581d08c9b)))) (q (q (q (w 0x7b41e18200848b 0x1ec08b80750236 0xa3c31947c180fa 0x22923f6c819100a) (w 0x1dde3bb87af0fbe 0x3302047cbd5011d 0x1d23d7c07b00fa 0x1ebc08b8a13156e)) (q (w 0x1b4461783648f5f 0x1e8424d83530eda 0x30021b2c6eb0756 0x8240cb46d1870e) (w 0xd9400588a7078e 0x22fc23782b11802 0xbf414d808c832f 0x2fac34d80528563))) (q (q (w 0xb3428284450ffa 0x2f0c54383cb0aa6 0x95c000885f03b6 0xf1e45f87a10dd6) (w 0x142c0c485bb0ff9 0x15741d488d307da 0xf1c177830105fe 0x1e8437582b11022)) (q (w 0xac60008725117e 0x3cc543833b06c9 0x237c43040f3870e 0x327c5f785530af6) (w 0xc0417f855d05de 0x126c1c38baf01e6 0xac4079c85f08f2 0xac642c80010e4a)))))) (q (q (q (q (q (w 0xcd434f8225196d 0x238c17e829b09f6 0x71e0e383348677 0xa9c0c4844517ae) (w 0xa3c0114365990e 0x23e434c89eb0172 0xd943fe8a330dc2 0x12cc2ae881105fe)) (q (w 0xac426984d70676 0x8e2ef836b0002 0x78c0ec887d00ed 0x117c23841e3917e) (w 0xe1c43e42b183c6 0x117e105819e8677 0x14ec2818c870081 0x8e01180010a07))) (q (q (w 0x1eba2ddc25912b5 0xaec1fd487d89ae 0x1ff21adc41106b6 0x27aa1fdc85f1102) (w 0x110454148819452 0x8e0008023114b 0x232c375835b0ab9 0x8de3a08061046e)) (q (w 0xfec2a98c9f18e9 0x17c24d8c0086b7 0x229e2bd8a1c87f7 0x175400180210509) (w 0x11140e380fa9197 0x232c04f8c870312 0xa6c17e80010006 0xcd40c48020838f)))) (q (q (q (w 0x175411582250596 0x134c26b8cb69197 0x24a434f88cb038e 0x71e00082fd0536) (w 0xf1a0cbc0f3032d 0x216407981970602 0x17542e980011022 0x3ce01181c70bb6)) (q (w 0x17542e983fb03b5 0x65c1a58498832f 0x216438e86d10ace 0x8c2e9800101e6) (w 0x12b42b8823681e7 0x65c16181170222 0x2ebc2ea80031426 0xe1c0c4835a832f))) (q (q (w 0x1044282850d08f2 0x65c18082ff0aba 0x3cc22087f1135a 0x3ce01180010bb6) (w 0xb3416181e710b1 0x15741b287fd0e56 0x15720cbc5d51022 0x134c26b819705fe)) (q (w 0x40e380f30966 0x8e2ef836b0046 0x8c00084d5011d 0xd8c01b85268047) (w 0x148c1fb8526811f 0xfcc1f7852081e7 0xd8c468808e832f 0x1494290408f8a6a))))) (q (q (q (q (w 0x223452641c78a4e 0x17d41c181d083b7 0x22340f0836e846f 0x12845d588ad0946) (w 0x141c0c8870c8697 0x1c345a6435b8a56 0xd9629181b10322 0x92c3b88b350029)) (q (w 0x141c2cd800b0de6 0x30ac283436b86c6 0x2ae42cd800a86df 0xb0c1e98c7a878f) (w 0x78c54b811108da 0x17641ad85ab0562 0x8c0e08cd7069e 0x14d40d6852683c7))) (q (q (w 0x148411985aa87df 0x341b542338a4e 0x2c01c836e8933 0x284c3d78025001a) (w 0x1e8455c8078895b 0x11ba26ac8bf0b32 0x1fc03e84270576 0x2b2c1a58cb88577)) (q (w 0x14962ed870a8a1b 0x149c34fcc9d06d5 0xdc01c877d00ee 0x1e8460082df150e) (w 0x45c29288bf0046 0xcf41f7470b88e2 0x213c4ea88668e1b 0xd544348c750e3b)))) (q (q (q (w 0x323c3868cd711a2 0x11bc23881170e16 0x1c2e29288bf0046 0xe43be869f06dd) (w 0xdbe21380231902 0x22fc01187af078e 0x201234fc70b0a4a 0x1c3663388190e56)) (q (w 0x22fc211836303c5 0x15c438584270ba6 0x7420f1c5250d3e 0x2ebc1bd872b854a) (w 0x8bc15882c308da 0xd9428f85ab0452 0x15c40f185330466 0x175c213869f19ae))) (q (q (w 0x149445f80230e16 0xac629a819683c7 0xf4c1f683e90a41 0x11b60798193175e) (w 0x11b234fc3471069 0x14942b8834f0a6a 0x219c3f28c9888db 0x1fc663a870b909e)) (q (w 0x14cc226857b10d2 0xaec66b82b108da 0x78c03e807f09aa 0x78e01188bf0a4a) (w 0x12b401285330931 0x295c50987af1972 0x72a236c1e30046 0x126615281ad0486))))))) (q (q (q (q (q (q (w 0x13561aa871d10d1 0x295c29a8c750466 0x221a236c46d0046 0x335c3e4871d86c2) (w 0x3ca443c0231912 0x143444381a90a6a 0x295c50981e308da 0x176c5c241e38046)) (q (w 0x444640890e88db 0x1614508843d0efa 0x12b650987af095a 0x45c0e3833d0071) (w 0x149a286c46f08e2 0x25823bec0370072 0x341ae82470b22 0x143409c87c1038e))) (q (q (w 0x14b4256877d084e 0x12b62368a130046 0x17c4153832901b5 0x45c00182c511d6) (w 0x12b412b89bb0016 0x11b450980230a5a 0xc9c189846e8007 0x2ebc2e385cf07a2)) (q (w 0xd841f480790326 0x163c07981970a42 0x284c011852d0006 0x8ca001c1e308da) (w 0x128c23b81db067a 0x109c5f6850d057a 0x9645f640db8efa 0x14d406d41938852)))) (q (q (q (w 0x44444640db8326 0x118c0f486150592 0x16aa0edc257162e 0xc0414041e3846a) (w 0x17640ed81e30a46 0x176c01180db04ae 0xc0428342bd8006 0x78c15e853306c6)) (q (w 0x4c12b85d903b6 0xc011819301b6 0x233429140db8bb6 0x1df20edc1c70502) (w 0xdaa15ec4270852 0x31bc0a0887700ea 0xf0c1d58cb90962 0x36c001847708e2))) (q (q (w 0x227a189c0230a66 0xafc1b587a11972 0xc18981170232 0xafe011853301b6) (w 0x109c214807506dd 0x76c64780db057e 0xc011830105fe 0x36c1808c7281b7)) (q (w 0x27d450040db8006 0x2fb41d28078857f 0x11ba0c9cc890326 0x8c56583a91972) (w 0x11dc08c88868627 0x36c64481930626 0x36c01182b10006 0x2eac0ee82c88327))))) (q (q (q (q (w 0x119412b84a1115a 0x64c12b8bed0a4a 0xac62cc88d283bb 0x1cdc36b869f0859) (w 0x12fc42743138bf6 0x1cc44798c5c864f 0x31d443488670bf6 0xea415843298fca)) (q (w 0x64c0ee80230652 0x36e06d800305de 0x14b40c9c30103b5 0xe06d80030046) (w 0x148423b83610691 0xaf4001858f032e 0x77601180db0a5a 0xc158c1a901e5))) (q (q (w 0x8c06d852d03ba 0x46415f88be8007 0x7762ed872481b7 0xeac006859b0ed9) (w 0xafe0ed8a130efa 0xfec15f830110f9 0xc0ee8023057a 0xf1a15fc0230a6a)) (q (w 0xafc0c983298f5e 0x64e011800303ba 0xafc0ee83010651 0x141a0eec0230006) (w 0xd8c0ee800b0b36 0x3c00981930a66 0x30420c9c023057e 0x46c03d81db175e)))) (q (q (q (w 0xe4286833d0936 0x8c15e823301b6 0x8c29a81930006 0x17dc1c180408237) (w 0x8a464382a503a2 0x95c11981db06ca 0x164c08b800b0362 0x64c01185350026)) (q (w 0xd8a08dc11b0006 0xd6a0c9c5ef0882 0x3c03d83010b56 0x249a0eec2570026) (w 0x46e011811b0ba6 0xafe0f085670a99 0x1b4419d85d30325 0x14b42c28b1f057e))) (q (q (w 0xca62ea85ee8327 0x7640ed84ff0586 0x14b403d82411366 0xc044d58a8483b3) (w 0x2ebc12681d9001a 0x1df4286833b0936 0x64c29682bd01b6 0x36e01180030236)) (q (w 0x644164831d0595 0x17bc22083630a4e 0x45c2c985d30be2 0x4c12b89bb0016) (w 0x46c296819301b6 0x11ba06dc0030046 0x6f42fa411b870e 0xd4a0c8c441072a)))))) (q (q (q (q (q (w 0x1e41b08341114a 0x11bc23b849b0232 0x14d46448023032e 0xe011800301b6) (w 0x64e1a389d10fed 0x8c06d82b10005 0x148a001c0230a6a 0x148a06dc22b045e)) (q (w 0x1df20dec229044a 0x76626b823f0012 0x15442dd83ab0071 0xb2a112c59b03ce) (w 0xfe4290422b976a 0x67c24c422f87ea 0xca2120c02305be 0x90419982c309f6))) (q (q (w 0x323c06d81bd09ce 0x8c001822f03b6 0x7441bd808e8483 0x11ac5d78571054a) (w 0x6c416582c308c2 0x71c120801304ae 0x323c06d85bb037a 0x8c001822f03b6)) (q (w 0x8c52b80230a6a 0x134c11281d881b7 0x134c0ed81c7078e 0x139a0d8c0230a6a) (w 0x36c0d88535045e 0x219a06dc0230006 0x2da423c8c750626 0x1f4119835d067a)))) (q (q (q (w 0x45c11581c114ae 0x36c011807b02da 0x6c601185350006 0x95c0ee8bd906c9) (w 0x1ec03e85ab0026 0x8ac2eb81b08383 0x45c03d80230382 0x6c600180db02da)) (q (w 0x1b5c48d895f18a1 0x70630d87450e86 0x77640d8a31100d 0x2e04581834d0382) (w 0xd041e68baf1392 0x11e408b84b306ba 0x4e4627854b0af6 0x8c0b68a5716d2))) (q (q (w 0xeac00180db09ae 0x15545bf41c18362 0x215c4378875107a 0x28e430d4225949e) (w 0x4fc4e380c08457 0x1d412c80ad157a 0x2adc26b816b0382 0x36c0b681170362)) (q (w 0x325c5b440c18006 0x10ba0e0c3ab0682 0x20ec42a824192da 0x90441e42c990da) (w 0xb24115885710de 0x2bc1668b6908f2 0x16ec0568abd0a92 0x15ec0e0807504b2))))) (q (q (q (q (w 0x295c0b584b30a42 0x45c0d88ab70046 0x36c26b80c102da 0x15ec11241c18006) (w 0x11e409c8c4f0a96 0xd541b1833d16d2 0x1f425980c10382 0x6c40118a5709ae)) (q (w 0x8c29a800301b6 0x5b40d88ab70f62 0x30600180db022e 0x26cc38c84fd03bd) (w 0x76206dc591048e 0x139c11780db0016 0xc060852d045e 0x14b455340db8046))) (q (q (w 0x36c26b80230182 0x13743d240038006 0x2f545de82b917b6 0xc5400180230606) (w 0x166c2a840c18006 0x23345e98a7881b7 0x6bc14f88ef0a4e 0xcf40e341b18a6a)) (q (w 0x29dc41a41c1832e 0xd7c208819083b3 0xa7c610419181e6 0xd8c0e341df835e) (w 0x8962cd86b6838f 0x8ae117819708ed 0x90626e84df0019 0x298a15cc33d0a41)))) (q (q (q (w 0x1c7400642c982fa 0xb7e33188208597 0x217a189c1150b25 0xff450f431585a6) (w 0x5ce0b98ae0863b 0x2b6a18ac3151045 0x6ac09343298546 0xcee29b8758824f)) (q (w 0x25cc1388989086d 0x38433043418c12 0x2dac42c40e18292 0x83409d82ec8693) (w 0x4ee1978335175e 0x3821a4c7910691 0x2d5c27684ef07ae 0x4a421784370872))) (q (q (w 0x24fc47c896f0dfa 0x1234390871f0e52 0xd4e29a822481c3 0x87c01c87690dfd) (w 0x13741adc0090016 0x15741a4824109be 0x9061a484dd09be 0x18aa1a4c7d11869)) (q (w 0x182a1b0c2410616 0xd1c41c43658982 0xdbe1a3899c86d7 0x22ba1bdca550579) (w 0x5321d2c031005a 0xf1e32d88a1019a 0x18ac4a6830d1909 0xf5e42c83610482))))))))) (q (q (q (q (q (q (q (q (w 0x18e41e380cd0439 0x20521e3c6530c9e 0x6340da43fb8522 0x90431341b58b4e) (w 0x9041b08c0888c3 0x1f141eb84610b2e 0x209a120c24107ae 0xd86410882b09ee)) (q (w 0x35616a80d505ad 0x10b216ac0af1529 0xb5e47c869911ee 0xf5e09c8c4f0b79) (w 0x86a230c17d0de1 0xc44315421b8ab6 0x159c3ca85c888c7 0x52c0a4827288cb))) (q (q (w 0x11ae038882884e7 0x2aa236c663103d 0x10e2055c21303e6 0xd0c55741f39486) (w 0x1bf4216800509da 0x1c7c39488f912de 0x2c413342138e42 0x5f454a40b1852a)) (q (w 0x22bc42e40d381a6 0x1f6423d884888ef 0x11ec25a82128933 0xd7c20683908427) (w 0x6b412181d0895b 0x21543ec89ce8963 0x2862260c85310a2 0x10ba26ec7811486)))) (q (q (q (w 0x137e47c84998932 0x12aa27bc5e110e5 0x90427344fb87a2 0x6d40e844e389c6) (w 0x34a0dac2a3007e 0x67a069c2a3017a 0xa8c61d85a70352 0xcda27fc03f049e)) (q (w 0x5f427f82098412 0x93c61d85a7043e 0x13fe01f82a30962 0x1c843a186211921) (w 0x87c06980368a1b 0x34e124819e806f 0x14322a4c1d1039e 0x11cc2608ae709be))) (q (q (w 0xe441e789b50c26 0x13062bd851f0692 0x116226fc99510d1 0x219426f8ae7115a) (w 0x2842608c531636 0x18405f80110146 0x2bc0b2816d05de 0x116647c84308143)) (q (w 0xd0c57382ef0a1a 0xd241c8857b08e6 0xdc0a0835d0a42 0x2a3c0d784ff0142) (w 0x2bc0b2816d061a 0x7ac0b4817d01e2 0x12c42a4821f0602 0x169c18f803f0546))))) (q (q (q (q (w 0x8242d34037833e 0x87c0be80370492 0xfc15184b10a92 0x2f341ae8c12806f) (w 0x110c01b40a1872a 0xfc15184b10142 0x1b041ac8436806f 0x5ac27140a18c7e)) (q (w 0xd260cb83ae8413 0x111c1d7cb19106d 0x137e29a81de8983 0x14d42f8450d8baa) (w 0x212423d88548b77 0x176c32c45bd8fb2 0x2bc45a745d990d2 0x1e1c0cd8b2d0862))) (q (q (w 0x17be36b87ef0f7e 0x15645968b4f0861 0x1e1c2f78b310aae 0x1c1436b87ef0f7e) (w 0x66c44e84308bdf 0x21d45fb85550a32 0x21bc2f788570bb2 0x1c143f787bf0f0e)) (q (w 0x17661b48c1d0dae 0x17be2ec83690a05 0x123443a85db17f5 0x215c216886908f2) (w 0xda460e85d90bde 0x155c2f645d98dae 0x17662ec872c8bdb 0x17be23e8aff1519)))) (q (q (q (w 0x10c42fac3471075 0x70c40c46538eb6 0x1df40d48b0c8387 0x82234fc4270852) (w 0x303c238847507e2 0x21d425c88488d6f 0x206c120880c8d83 0x1fba368c4bf096a)) (q (w 0x17ca378c7d30482 0x2e9c30d46ff8bb6 0x1cb62fa842c8e4b 0x12ba3acc48d10e9) (w 0x78458d41438286 0x14ec486405b80b6 0x1e9618482888f2b 0x23a1adc00d06b5))) (q (q (w 0x1574004800d06d2 0x1574299877c8f5f 0x1bcc0058009001a 0x13244a3477d8f5e) (w 0x24d437047af9516 0xd6e1ad855c8f63 0xa8c0cc86330ddd 0x87c0e881cd051a)) (q (w 0x3400580090066 0x220c5c68b668ddf 0xbbc0aa8221191a 0x24bc56b861b1516) (w 0x178438f88f312de 0x2436686bb0052 0x1df43de800b001a 0x17843de47c18992)))))) (q (q (q (q (q (w 0x196464248778efa 0x186c2bd850690fb 0x24005800d0072 0x1f34598450791e6) (w 0x545d28a030bfa 0x2436686bb0052 0x10ea35dc00d0016 0x2fdc35d443b8a62)) (q (w 0x2400a89cf0262 0x2e942fe800d0016 0x277a35dc77d0f7a 0x17f435d87350726) (w 0x340058009174a 0x14c412786ee8d77 0x246c47c87030d76 0x141c26884cf0d32))) (q (q (w 0x1c7c479887d0ee2 0x1bcc2ae88770e42 0xf410a888e8a0f 0x273c2d985b5076e) (w 0x87c21d8015174a 0x281401c86cd0052 0x178438f88f30e4e 0x2c004877d0f7a)) (q (w 0xf3c1a84029801a 0x93c20d83e10ba2 0x134426780290b56 0x14dc294857b0c36) (w 0x178438f88f30dd6 0x2401c8033043e 0x1df43de800b001a 0x141c1b4861709d6)))) (q (q (q (w 0x1b944d885aa8053 0x87c3e085370a52 0x196428386170072 0x3400480290e5e) (w 0x14f453f40298016 0xa42ae4033849e 0x87c44c855c8053 0x2c00680090072)) (q (w 0xf8653586ba807b 0x31c30284e915a9 0x184c2a985b307fa 0xb8c1a388fb08f2) (w 0x222c37483e10e5e 0x246c50288f317ca 0x1c9c38f870311f2 0x2d9c00a85e10e42))) (q (q (w 0x30a4298857b0b56 0x1f7410f8527087a 0x2c00680090072 0x175430b877d0f7a) (w 0x157401e86f30052 0xa4c32389f0802b 0x541ad8c1a8053 0x106c29e8394802b)) (q (w 0xf633084ee8073 0x1d92063c88d0c29 0x87e0058009001a 0x2c00489691919) (w 0x92c1ad8c1b001a 0x32ac3de43e1802a 0x92c1ad8c1b0efa 0xf8200ac21f002a))))) (q (q (q (q (w 0xa4438f873511e6 0x2c00480150bc2 0x263be87bd001a 0x2a32005c1fd0399) (w 0x258c50d400d8aaa 0x73623d88c8802b 0x1f1210fc9111035 0x9f43c8800909b2)) (q (w 0xd6e151892a8497 0x88630d82210c3d 0xb401782750f2d 0xbe15b8550805b) (w 0xf8656b88e11515 0xe6221803f0071 0x4c02f83cf02dd 0xc8c5fa88ce887b))) (q (q (w 0x163c53380a707e2 0x149e48283308a0f 0x14a62c8858f0011 0x152c2e3833d1549) (w 0x2b944348585163e 0x2e8a2aec52d0aa6 0x16460d7858f8a62 0xca60c484430651)) (q (w 0xcca35dc94b15b9 0x1aea366cbaf0602 0x7aa15ecadd057a 0x5ec0d4807b0d9a) (w 0x242b387190a46 0x10542e48a110d02 0x5ee29885850b9e 0x16142a882bd163d)))) (q (q (q (w 0x5ec2c781a90ace 0x173c20a86810012 0x14c42c285c90e32 0x159420c85c682f7) (w 0x5ee127817a857b 0x172c2b3c3bf0a95 0x201a2b2c5850aca 0xfa420e84ff0052)) (q (w 0x21cc2e5852106aa 0x5ec2c8881b0b0a 0xa6298824f0aca 0x21d220ecc1d18b5) (w 0x1c8448d87590bf6 0x158c2a9858f90ae 0xa40bd88730bc2 0x5ee2a185208053))) (q (q (w 0x1de03c80770011 0x1c7c4798b7d10d1 0x1aee3a2898680f3 0xcc203ac07500ed) (w 0x2f2203bc18114a2 0x1d2372c0090382 0x148a374c429084e 0xcdc19881b7175a)) (q (w 0x57c64981da8dd7 0x148c07985aa8ddf 0x1bbc1978243036e 0x92452441b78dd6) (w 0x2f5a375c0610956 0xc0400446ef82d2 0x8b657b822d0de7 0x1cbe2cc859b0011))))))) (q (q (q (q (q (q (w 0x5ea39ac16b17ad 0x19720bdc3c515ba 0x1da232ec07f0b32 0x32f2017c597005e) (w 0x2082005c19d0016 0x1b520cec80f0f52 0x109c48746d583d2 0x23fc4aa875a8ecb)) (q (w 0x11e42928c408ee3 0x149601188410ef2 0x2c443188caf0ff9 0x1d143a486d70dfa) (w 0x218442d84b90c3e 0xcdc127884d1082 0x12ac1778303027a 0x2a6c1e88c11124e))) (q (q (w 0x176c23c82a505c6 0x1fea254c0c10952 0x15145f947979462 0x216c46488328a8b) (w 0xa9429f89fa8f7b 0x1f1615386fe8f83 0x153a3e6c16d0011 0x16f23eec54d07e6)) (q (w 0x5b423c8c5f002e 0x154c17788df02be 0x162c2c480090af6 0x161443085630a86) (w 0x158c2c2885f0b0e 0x246c4b5884490ef 0x187450e87430906 0x1cf639e85fa90fb)))) (q (q (q (w 0x2c41358131179d 0x267405c82950a2e 0x1c8434c80b90ab2 0x252c5b440b193b2) (w 0x16242c580088263 0x16260098b0c84d7 0x222c5c29d1859 0x1d2443c3f502d6)) (q (w 0x136c004425984b2 0x4c19f816e911f 0x22661fc84e2867f 0x136444745a98b52) (w 0x22760b684e2911f 0x183a44fc2a713f5 0x13b227dc61109f6 0x143a0b9c4ef02e6))) (q (q (w 0x22456c1890886 0x9f431484d90452 0x269a26cc309134e 0xba452c48bf911e) (w 0x226431448c99416 0x23364d388d51197 0x22e62f088b912c9 0x233e315830d0011)) (q (w 0x1cfa292c5250ff9 0x223c31548df8bb6 0x2b6056807491c3 0x152a0c9c1930859) (w 0x25ec4ae84e307e2 0xd1c41948f78b0e 0x250419b490d885a 0x24ae2528904921f))))) (q (q (q (q (w 0x24d63ff8b111085 0x24e62ce859f0011 0x137a49ac935109d 0x57c59145d78bae) (w 0x73625c81cc82bf 0x21d24a0c57f03ed 0x16ea4a1c86f1896 0x1ec0e049478552)) (q (w 0x7061f985ab17f2 0x7060e082b90691 0x251a15cca570045 0x246c11143498bb6) (w 0x21a41938b7d0e86 0x9041cf81c08447 0xe7e020872a8383 0x6a429184e50b55))) (q (q (w 0x8c29a82b10482 0x23e452808e87e7 0x14d403a82b107e6 0xac404743f38046) (w 0x23e011853500ea 0x148c2d58229073d 0x8c29a82b10352 0x174c2c944e58482)) (q (w 0xa9419682370316 0x3640d98223059a 0x1ec1f9808f09ca 0x148c2d5822903c6) (w 0x1d415881a911a2 0xae429a82410006 0x1c2c434408f8046 0x6ce63a85210af6)))) (q (q (q (w 0x78e14f850d01c9 0x31d429a84d50365 0x6ce15c82410046 0x254403e807b0b55) (w 0x8c29a82410362 0x325c63e84728363 0x1f438e87e90322 0x904001823f0b56)) (q (w 0x8c29a81c1084e 0x6f41ae839e8323 0x14d40c883ef035a 0x646011808f0366) (w 0x14d40dbcb45036d 0x46e124811a837b 0x10421381bd03a6 0xd740d6823f054a))) (q (q (w 0x64447780030a42 0x9040d980130362 0x8c29a808f0382 0x65c08a81c6811f) (w 0x4429a811b08e2 0x9241c388a50852 0x8bc5cf8232822b 0x4412088a5022a)) (q (w 0x58419841158a6a 0x46e11784e702da 0x10a4008807d0625 0x3cc0dc83908323) (w 0x1f540c8800906be 0x88c166811b0f92 0x17dc28681150896 0x90400182b9124e)))))) (q (q (q (q (q (w 0x23c21480230a6a 0x219a08ac243054a 0x1ada087c223021e 0x72c010819f0272) (w 0x43c0d782551852 0x14d412080030572 0x23c214800f0046 0x74a087c115054a)) (q (w 0x249c020850d036e 0x43c1528535114a 0x8c1208003022a 0x26f2047c08f001e) (w 0x112a069c6bf01a6 0x22087c0550a06 0x62c4d4833502ca 0x2a9c63b847108de))) (q (q (w 0x174c340810f114a 0x23c39f82a5049e 0x8c29a82b90482 0x240b2835a811f) (w 0x11c434089a90266 0x31dc553869f08de 0x9040018ae5049e 0x8c29a8c870552)) (q (w 0x218c3f281d88007 0x8c29a8c8710ce 0x45615c808f0006 0xfc22389c718fd) (w 0x90400181151606 0x14d40478c870572 0x1b4440740038046 0x14d414f80d2811f)))) (q (q (q (w 0x67c02f859481a7 0x16242a4411588be 0x4ce43f85188237 0x30120b2c16d03b5) (w 0x2114436885108fa 0x14842cb88628317 0x64621b83550a6a 0x12d42fc818b0dc2)) (q (w 0x62e4288241108a 0x62c0cfc535190d 0x1b4c4b781908317 0x1bfc42884b50982) (w 0x62c43682a7033e 0xf20c5c241108a 0x1bdc0948a6b0442 0x23e436b88f3125e))) (q (q (w 0x55c01ec4bf0da6 0x21b43d988511976 0x2d4c41b8347033e 0x21bc06f82a70692) (w 0xbea0c8c8150316 0x88420185ff16b6 0x23cc37b87370c3e 0x55c36988f90dae)) (q (w 0x2c1a0d8c4bf091a 0x21b40d888510a1a 0x2d4c41b83470692 0x1dec0c8826d0542) (w 0x62e0c5886f0fc6 0x216a0c8c2411089 0x7ec57a41b38316 0x3844798220836f))))) (q (q (q (q (w 0x2acc31040e18e3e 0x80c01741b985ee 0x12d40c88c62805f 0x81c030419189d6) (w 0xf44198832f027a 0x15a41a58468827b 0x29403a81ed02b6 0x7f40308929011a)) (q (w 0x8441978331026e 0xbf4075874f05c6 0x242cc844c814b 0x6f612b825882b7) (w 0x328a098c3870261 0x8940ad41c1994e 0x246c2fd8c50838f 0x186c3a287430dae))) (q (q (w 0x81e24689d083db 0x8465798b6d00e9 0x223a111c75910ad 0x8a631586290b3e) (w 0x18ac2ce830d0ef9 0x1de2119c7910c4e 0x25e440242378906 0x8fe42488191946)) (q (w 0x215212bc1b31001 0x182a12cc849096a 0xfc43d42a98996 0xbee18b88be8563) (w 0xc4e240834511f5 0x36206ec00f01b9 0x3c08e40d9801e 0x476008811c801f)))) (q (q (q (w 0x1d2008c011017d 0x28c03a40bf84aa 0x46608c80748147 0x1d205ec0bd00e9) (w 0x43403a41138226 0x2fe12980be80eb 0x109c165410d90f2 0xbe2cb802e84ab)) (q (w 0x1b92048c4bf0121 0x102443640138026 0x19b44e642cb90aa 0x14dc40e43498cc6) (w 0x17b41418b310eae 0x1fd40d788a1053a 0x99c3198823016a 0x17543b187cb0f36))) (q (q (w 0xd7e05a82668697 0xd2e34c87030695 0x66c327879b1141 0x2cb43b18af10696) (w 0x20a42f0872111f2 0xe7e3e5882b0bb6 0x2d41e8c5151339 0x23e4596834b073e)) (q (w 0x176c41485e10e42 0x30a4411434b9056 0x1c7c4b78b4b0baa 0xe7e2ed88290bc2) (w 0xe7c41683091199 0x20a440485d5040a 0x20241a588210bb6 0x208a102c82b1042)))))))) (q (q (q (q (q (q (q (w 0x81441385d5184a 0x177c5ca42059012 0x225c277434b840a 0x25bc5b9439f898a) (w 0x17544e886d30536 0x4a45e743ef897e 0x246c5aa815715d6 0x2d24370897311f2)) (q (w 0x1fd415082850186 0x12fc4a782ef07de 0x17543b187cb0f36 0x32a44108809105a) (w 0x8142fc834b1052 0x18a44e5889887df 0x20241f789a70612 0x27e21f7c34b1052))) (q (q (w 0xd1c40e8ae50fc2 0x246c4e881570fea 0xfbc3a287430dae 0x17e41a588291952) (w 0x208a102c821040a 0x20721a5cc870a5a 0xfbe53b882316a6 0x2024150834b104e)) (q (w 0xd2e2ed882b040a 0x2c9414d8057021d 0x1fd44e886d70e6e 0x20ac10288090696) (w 0x143401142058bb6 0x20241028483103e 0x17ea102c5db1056 0x246c24a89090776)))) (q (q (q (w 0x2da1a5c5e50e42 0x87432d40b7892e 0xa4c5f881790cfa 0x133c26884bf0166) (w 0x19c438f8895144a 0xa4c05b85e50e52 0x1fd43b187cb0f36 0x220a059c6df1052)) (q (w 0x23cc44a80b3182a 0x289438f84d1099e 0x1b7c3e5879b0bca 0x20ac41487f50526) (w 0x2de1518c368167 0x1abc19982350011 0x26dc3a9818707f2 0x17442b1856f12b2))) (q (q (w 0x93c20d853d0066 0xc2414b832e82f3 0xfce4798a6a8777 0x109e3cd87631719) (w 0x223c4a6827d1611 0x62414c83348853 0x11a622387c4889b 0x24b2240c2b9103d)) (q (w 0x249c41144c1899e 0xd1c0d08bba8997 0x32c26585eb0236 0x20744118809051e) (w 0x13563fa80b90082 0x1354136820511d5 0x20844528b2f088a 0x137a26ac8230a6a))))) (q (q (q (q (w 0x120465444df821a 0x120626a84eb08f6 0x297206cc16901b1 0x20b457e8921118e) (w 0xa9c2f88205007a 0x12043cd834702ae 0x237c41588230a5a 0x43c222882101be)) (q (w 0x18ac416410f903a 0x22ec25984bf05de 0x1cfc1028081051e 0x1fd44e886d3112a) (w 0x43c22084471042 0x15424087630f96 0xa9c24083ee8103 0x20aa040c081104e))) (q (q (w 0x197a040c081113e 0x8740a680e30ea2 0x22544b7866b04ea 0xa3c4e886d30dba) (w 0x12043e5879b0172 0x14d404087f50dbe 0x10406940819046 0x77c26f8a2104a6)) (q (w 0x132a071c5350a1a 0x1d5a040c081040a 0x17540d789e5052e 0x120a6c809021f) (w 0x165c40f852106aa 0x2dac21440058482 0x25bc0028824840b 0x20441485e10e3e)))) (q (q (q (w 0x220a002c2051042 0x28cc213867f16b2 0x1e6c1488b2d144a 0xfcc4b788f90f96) (w 0x20a425f88f317ce 0x1c7c39486fd0102 0x20441485e10e42 0xad2102c82d1042)) (q (w 0x268c3da42b58102 0x23cc4b7843706aa 0x81441382b50e3e 0x20b40a68821097e) (w 0x16145114205800a 0xfbe04088251502 0x2cc45684791809 0xfbc415841b0102))) (q (q (w 0x814002882d029a 0x10ac26487248167 0x4c428c8267103e 0x1e6c0f785590336) (w 0x1a6438185d30f96 0xfbe38f88f30e42 0x10bc2168b5517a1 0x10a628a8c06884f)) (q (w 0x27ac05780b70fe9 0xfbc2138429133a 0x2094112815b0302 0x1e6c05988270522) (w 0x20441487630f96 0x814002882d029a 0x16390869911f2 0x2ce04082911051)))))) (q (q (q (q (q (w 0x20441480050bc5 0xd6a002c14d0166 0x49c45f40b38312 0x160028822816f) (w 0x1600285371045 0xada0a6c5311795 0x8162c28ba308ca 0xa4416d8aad123d)) (q (w 0xfbe1488058844b 0x2ec15a84590e41 0xad6002881d068e 0x11662f0891d1531) (w 0x6161db86350309 0x1dd42c280071011 0x15640fd8823104e 0x1c0c0cd8519104a))) (q (q (w 0x20a41a385e10e42 0x226c002881d0102 0x24cc4ce80b5030a 0x178439386c911f6) (w 0x1440e82b5068e 0x20a43b187cb0f36 0x66c28c40058102 0x47215ac64f0bda)) (q (w 0x3a240ccb302c6 0x24a007c48102c6 0x104c2e341638b1a 0xfac52e44818a5e) (w 0x22265c58d0b8e 0x2f8a26ac305060e 0x22644d344e589a2 0x15843bb44e78c52)))) (q (q (q (w 0x16763218b388b27 0x2d6c2c989930251 0x8842ce86430806 0x224c193884f0c3e) (w 0x167e29485ca8b3b 0x14a400482470b91 0x171e186862c8b57 0x17ae2948a0d0b55)) (q (w 0x91419d83810b95 0x5a40048529044e 0x4342978a79181e 0x1eb414b81af16c6) (w 0x1e242f442278aa6 0x89e1138834848b 0x162c14b80410235 0x18741778531035e))) (q (q (w 0x21942f0871f11e6 0x14a42bd822706d2 0x89e3d6858d10d2 0xa7c19dc50d0b75) (w 0x22da113c2270703 0x89c00345bb8906 0x14c43d642278f5a 0x2b7c2b08b5e8c17)) (q (w 0xb4580859307c6 0xfcc37e81290442 0x24fc479889512de 0x24042f2871f0e52) (w 0x213c2af83271956 0x89c409829110d2 0x154c3d6860b0bd6 0x120441a43e38482))))) (q (q (q (q (w 0x132e26585aa8903 0x1ffc2d280151069 0x17941468293035a 0xff405486f9127e) (w 0x89c40982470b96 0x21a41f1884308fa 0x182c2f5884f0996 0x2a63d685290aa6)) (q (w 0x2a4004859d0901 0x210c23e84cb10d2 0x14a42f5884f07c6 0x2a630587ad0aa6) (w 0x182c3d685531795 0x120626d85c687c7 0x6042df84190d99 0x133409685928997))) (q (q (w 0x17fc1c388430eb6 0x142c2e88479049a 0x209425982f70996 0x23cc445861b0c3a) (w 0x1c8438f88f91236 0x15ec0a3855f0aa6 0x204c13c81810f5a 0x21a4054860b044e)) (q (w 0x4b63d683e30b1a 0x130c17b84930b25 0x246c479861b0c3a 0x51c2af87210e3e) (w 0x2a411388130bc2 0xf8c2c688690af6 0x2a6096884f0f5a 0x2442096c88f0c4d)))) (q (q (q (w 0x321c2de85110e86 0xf8c2c688690af6 0x21943d6852d1086 0x18ca0a3c5f90152) (w 0xa3c05c84831806 0x1a6c36b82271026 0x89c3a28910844f 0x15ec42181470ffe)) (q (w 0x1eb41f1858d10d2 0x216405488650006 0x93c20d8a6c8153 0x89e51d8910828f) (w 0x1fe213ccbbd11c1 0x8a442c42f78172 0x23e44f5422984f2 0x1ff4408834714b6))) (q (q (w 0xbbc22084451066 0xe1e11483090452 0x223c186894d0011 0xe1c114c2290616) (w 0x2444788c4870f 0x223a1f1c30b061a 0x18a4185c6270616 0x16761c38a828b27)) (q (w 0x315c0afc07d02bd 0xe1c315823507c6 0x223a1f1c59d0b26 0xf8e2c983e3196a) (w 0x9e4447815f0011 0xf8c2c685a30b42 0x57e2ce8593070e 0x9e64228b1104ad))))))) (q (q (q (q (w 0xe1e2be84cd1205 0x2459381ab0391 0x16142a641ab89aa 0xb4c02941c9840a) (w 0x816339845680a7 0x176c1f1c92710b1 0x16c413d8a088b3b 0x9ee25f875d09de)) (q (w 0x1bdc48d8c7513f1 0x167443387e504f6 0x76213dc7ff09d6 0x213c2ce8867114a) (w 0xc42141d984f6 0x167443381d90906 0x2754643884e83b3 0x15ec63a852106aa))) (q (q (w 0x167443388591916 0x25bc54541d983b2 0x764431427b8da6 0x18a4463862683b3) (w 0x322c2bd88690b3b 0x212a2d1c85903b2 0x1ec27445ab9626 0x89c2db45bf80fe)) (q (w 0x171e0c086cc844f 0x9fe04082d304fd 0x250a15cc2b90b55 0x21bc20482b90446) (w 0x10da15cc83d10ae 0x10b41a184ed071a 0x211411b8814871b 0x16f4458423784ae)))) (q (q (q (w 0x213425c88408b57 0x10cc04b86348b97 0x54444186bd0766 0x186c30f82210afa) (w 0x1cc447987370dae 0xece22b85550bf6 0x17ae2aa8c410bf5 0xe320ecc1d90fe1)) (q (w 0x22ac308460b888e 0x23c42dc46118c1a 0x163c27b462d8bc2 0x13de43788750aaa) (w 0x30822c7cb2d179d 0x14dc335c1af021a 0x100425b84ec8cdb 0x19f60128008896f))) (q (q (w 0x201c05c828f04fd 0x90446f88750182 0x2d542c788fa8cff 0x163e2f0872111f2) (w 0x1a7e3c587550c71 0x1a3408281f11961 0x10c356869f0cf2 0x246c331806500c6)) (w 0x2d428982688d1b 0x246c33186990d1a 0x246c52382d30906 0xd1b)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136904634532059),(1,16712024283),(2,16443195450),(3,132507124949175),(4,13825851550),(5,8560090986053801107592),(6,1711436585461620827),(7,119857237680279),(8,13087506581),(9,71032952232048394035904670),(10,23690182729),(11,72846599242925462586622112),(12,17716936713),(14,310768716663095302),(16,10403119255),(17,16711991515),(18,1062978720179380399),(19,856739739850376759401481732117),(20,9372063014658963726462),(22,170436516577287),(23,9408897950511454011578),(25,132507124900041),(26,873798943896707223),(27,574474001369272579088182427801),(28,1085491218744918169),(30,844313494799525030129968545798),(32,13423018121),(38,2515256503451195987853398637674500),(39,139104127639741),(40,1071986469458370723),(41,1387177408666722329),(42,16712081624),(43,1121528813467541688),(44,14094708658021329199135),(45,1139541563380555949),(48,13691617436),(54,14942214005766452543494),(55,71939757133108620098388130),(56,563009331009093652),(57,10940022933),(58,873801142919995547),(59,8302025739449146998943),(60,13909989074537698213982),(64,16711630906),(65,229256563884129),(70,104465954168995),(71,123157516902454),(72,572010483688128534),(73,17114710203),(74,188022796754963),(76,1270064574820999191),(77,104465886920854),(78,126456052408487),(79,1269909),(80,846779399505977411779248128006),(81,116011497177237),(82,1139513522411462834),(83,140203907702971),(84,15704498285),(85,3288653861),(86,63475763668198435427893396),(88,299615645683275196378770358276),(89,132506252198041),(91,140202833535154),(94,873787398689071253),(95,13020618931),(96,16711901371),(98,1044936280432279688),(99,9335151508813493272732),(100,130857655181387),(104,11437553315291949621286),(105,1121523313090510984),(106,117279824591127128993562628),(108,105014300442775),(109,1058472919582498986),(110,100066498166935),(112,1697926886896443486),(113,136904701649079),(114,1121530463137759416),(117,1139515171880190122),(121,127558852665510),(128,1932094271880609811),(134,127007083389107),(135,134705745551543),(137,873801142920011931),(138,72846340929947888514277538),(140,986394983572717723),(141,8560329691678666702984),(142,981891931754954907),(147,140200014921903),(148,1891580569482674205),(150,140203706294446),(152,8670983144970265133215),(153,563009331613106212),(154,1121523864054464665),(155,104465953955995),(156,138553499295917),(157,9298226478424239046832),(158,1067474620473901240),(161,1135028616763637949),(163,132506990682313),(166,132507124990183),(167,113263322398919),(169,11031495253841127014404),(171,186925366124612),(173,8671014676764122529950),(175,17114800353),(177,140203907670203),(178,1044962122109927615),(183,8707921659766498492578),(185,479136349937748310581725045918251253547012),(186,1585320401456832537),(187,58492968678424516077076338711212523524),(188,1139543211977023676),(189,8744815164409612288203),(191,8302034753246343717017),(194,6652860630119570538260172875284484),(197,1121528264113987696),(200,131948912320607),(201,186930399739996),(202,103915862737067),(203,127558852665547),(206,115460680752311702836215902),(207,136904701649049),(209,19730382887),(210,1053925881997131831),(213,62266468936226377915678856),(216,314474552489346697445557534724),(217,136905305038960),(218,70126183945245990998884505),(219,2210970832121339823367378396381188),(220,115463853326531619587547183),(222,13020651699),(223,130857387475129),(224,93701049016916507104370812),(225,1135030263614251062),(226,1085470876840091808),(227,1058473471284682910),(228,8892393622248250728634),(230,572019281593327689),(235,11585897383967863439386),(236,9298280541413929910399),(237,1044962120968954014),(238,9371765728147973849180),(239,1121523866067722418),(241,136904701575351),(242,1058459173606678686),(246,76167935017937678774288476),(248,163834547781675),(249,23690199062),(251,1657386792661942317),(255,1062978718233215141),(256,918838790138970266),(257,130857655943341),(258,1860038329325281306),(259,186925366124569),(260,123160269275287),(263,8707921652069246017699),(264,1098998719696093367),(265,13909889977200598065243),(266,1720444884227596335),(268,1540359725622476855),(269,208915598811213),(270,1396146674501804054),(271,14094456486682390388790),(272,210015244501039),(273,1144052858850623581),(274,1387177412827471901),(275,4685981961959366066224),(276,17114652897),(277,8560329702125772333210),(278,927846538142900386),(279,127558852796623),(280,1035932929870848162),(281,140204444573918),(283,75264487690050829558980720),(285,167129056133164),(286,167133284016172),(287,76170370235876478959976510),(288,2089179),(290,572023680512254008),(293,17114685665),(298,8523382158137434161310),(299,136905304703000),(300,1135030266030424159),(301,139104060407869),(309,132507192090782),(313,1396146674501689375),(316,12544907498385736335457),(317,187475256107030),(318,17114603679),(319,9187316286963698827284),(320,113262516822174),(325,9408924958364316131486),(340,188022595706911),(343,1540357528612962398),(344,7969898763983680381078),(346,960749069052707266933582594052),(347,102266125508775),(348,9372067517708096831614),(349,999920078253842627),(350,8892402629447505420493),(351,1085498367852109997),(352,71032693937112161206247610),(356,855787295105867929),(357,9298240000213807407177),(360,169328750395421),(362,7416419867933875027989),(363,126033911165981419397840902),(367,14020534404598761095264),(370,9335110951675620638893),(377,1720444884227678255),(378,1720444883153936415),(379,119856968712213),(381,140203504967863),(389,140203706294463),(393,66526561017929),(394,138553901662269),(395,140203504623791),(396,9408668240539762811033),(398,8892393620595224207441),(401,127008559980710),(403,128657893875807),(404,123708548259990),(412,8302030243598664433840),(413,136904701313207),(415,8707921664714904912044),(416,127248224205002001514692663),(420,563009331210444842),(421,68727597539384),(422,76171182081783400881848414),(423,13423386818),(424,13691822274),(425,136904970133679),(428,179225630408775),(429,132503903142041),(431,169328549068819),(432,9298240000217968484410),(433,113263121064130),(434,188022998360095),(435,70126184012814281074090120),(437,136352864600133),(438,1103481972586381366),(439,8120770580),(442,12101964876264102830088),(444,122604070314046),(445,1071984270166941907),(448,16711999671),(450,1139533863577862319),(451,4686017992405652463672),(452,12618410716013783662650),(454,7140255034239514118719171476570204),(457,15503679671),(463,14094897809208430526495),(466,991239),(467,932356736383549611),(471,12544866943991743783003),(473,470971899848592922291281475280329781592068),(477,140200350507184),(483,465557787074282279294251868604045226721284),(488,8120475668),(491,623994324019987178770394538170),(492,1657386792527847503),(494,337809559236263940),(496,69825095778326),(497,16712106218),(498,22952140879),(503,14094708658025691275295),(505,227057674412063),(509,1080963974248136761),(513,12987070831177568460873),(515,1585336895406874701),(517,9408915965461665407134),(526,12544930007586572320893),(527,1080978823360118984),(528,1080987069898670284),(529,1080987069898670280),(530,1080987069898653896),(531,12544200325478542786564),(532,169331032367160),(541,1085496718316322982),(542,8670893063630996660410),(550,1013414382045364377),(553,123159329726664),(556,8389599261),(558,51683221094468),(559,15906152610),(560,104465417101465),(561,140202632241335),(562,1085498367852478637),(564,139104932667545),(565,74960263567918360152178708),(566,14020507383000996872282),(571,136354877456406),(575,12765583799854018551837),(576,1148550411634614431),(585,208915598680093),(588,12544921000388525301780),(596,136904231854267),(598,70126220865768382243831944),(600,1044962119492427912),(603,12987016787981905911887),(606,7379517353343062868022),(608,210015244656719),(613,8892407127548030836895),(618,13825990839),(620,140202833535153),(622,53332421509142),(623,136904701452471),(624,139653010940122),(625,123160269275294),(626,210029673177119),(627,1148541063033970846),(632,38387453493361539474391072),(635,9372081032906099392638),(637,9335151502766045102236),(639,8892375605648972914841),(641,136905372737736),(643,1148550411903099087),(646,136905641222327),(648,27985289308),(654,7748737179928536990979777939341403),(658,9187514479436190703671),(659,1139522868662960288),(660,132507192058014),(672,8855500134100294574284),(674,5172640918833043056620468260036762),(676,1044936279761109128),(686,76775977109572174008533101),(690,8892389116999288594608),(691,1071986469458550989),(696,138554573168874),(697,8781708629464334090410),(699,138554371817629),(705,38085258846351244239437830),(708,1044962120566096035),(709,855784545655709849),(711,36573585126048188235563012),(712,132506923622583),(713,17114710241),(714,72846488539942471228522672),(718,140203706351847),(719,72846488539946319787458718),(721,136905305702511),(722,8892235968219987624089),(723,1044945626281050265),(724,8855513644349823647967),(725,1725017210782171156),(733,563001636575297556),(734,138553499271261),(735,139652943790255),(739,1013422078895194271),(741,1035951074228297823),(747,136904701534391),(748,231464244330569),(757,14020660529583824543857),(758,14315182367881767813124),(759,37783101313559912447172681),(762,138551887888453),(769,1711498158918041660),(772,3449143),(773,58492969240495238185576656055288184924),(776,1139544861915709627),(790,544997684567212080),(791,12282355862),(792,12987016787982040137801),(793,169328549068825),(794,216055242866692),(795,136905574064281),(796,218254266122244),(797,220453289377796),(798,14794631044877875544068),(799,15089787958356128956422),(800,14462675240287337824262),(801,2891897),(802,1661881595122647120),(803,23019331640),(804,4464621025928227291209),(806,846779546229661850),(807,14315015698961427202052),(808,22971398560786951849508868),(809,1531362425193586708),(810,1860000941231734803),(811,14942204997467551956996),(812,139104597401825),(813,14351918195407746891782),(814,71032915230477703850590370),(815,14610172612439680614406),(816,23575750731575332442406918),(817,208915598770235),(818,186925366124549),(819,1013431976446263449),(820,3137883),(821,1044962120633352375),(822,127007083397303),(823,50581561868308),(824,3514649),(825,3383643),(826,68727597793340),(827,3219739),(830,8707921675710759395486),(831,75264524588026083863658551),(832,16175128751),(834,3186983),(836,3252519),(837,15436284025),(838,229256563482641),(843,188025011822665),(844,3416373),(845,3449141),(846,196266852548644),(848,2793783),(850,576943232097481940411245297800),(851,1148556457270567036),(852,3547447),(853,3383611),(854,3416379),(856,3416411),(860,193137688850243785514731831302),(861,1891581668994015287),(862,3219787),(864,9372081016405639307359),(867,3449161),(868,3481929),(869,1400663469476839432),(870,918837140133249183),(874,1058449279075770522),(875,3449173),(877,37387422334996),(881,8120729629),(884,14698569890),(885,8154442777461192360089),(886,2842965),(887,534847829968392439528009425032),(888,8456454161),(889,113262516986030),(893,279807093454717276362448961568),(894,3514721),(895,139104932790456),(897,3416421),(898,3449189),(899,23958421524),(900,69516112662215539636289564),(902,76776087713448484498538556),(903,14020660531783250452540),(908,1085498367650930864),(909,3022969),(913,572023679236948024),(914,8458710629299623772347555316367366),(918,1531362425193857116),(919,131407411994782),(921,563016481123041336),(922,552186546304760354808939077768),(926,4612172458870365184074),(927,16712106225),(928,1400997),(933,1724912746170376234),(935,139100771770522),(936,26642595879),(937,1013431976714698909),(941,186925366075412),(942,1585336894333091920),(944,208915598630972),(946,1058467972921188506),(948,1148547113099509926),(950,9298240007917838893258),(952,68726725238804),(955,70725038481830168810995740),(956,572007736318287897),(960,188022998654998),(962,193529079644177),(966,136905641214076),(967,34088887443481),(968,17114685615),(970,136905372254344),(971,8264825944948106559543),(972,981884784526180375),(974,572023679639576631),(976,1058467972988494019),(978,1148519072331514006),(980,1720444882952609847),(983,69826371084310),(984,23018938393),(986,1085498367583789254),(988,8781708636061336715426),(990,8855473093252553097308),(992,16980582601),(998,122609372487854),(1000,131956429430987),(1004,123159933067357),(1006,129758144356522),(1008,1080966173539803194),(1014,11364329356576940851236),(1083,1085498917742534847),(1086,72543592529319767382147132),(1088,51681610358809),(1089,14462598659850004201478),(1090,23575750718057935685074948),(1091,122608902586519),(1092,123158724870213),(1093,1720444884026351671),(1094,139104127639708),(1095,140202833862830),(1096,3375225),(1097,3137657),(1098,3383607),(1100,131406673731742),(1102,123160269275327),(1104,213856219611140),(1105,14499483139698522718212),(1106,16711950537),(1107,8818115693111492984892),(1108,4612194985665668710460),(1109,1139541013624758459),(1110,1013430876397707417),(1111,8120746006),(1113,8376949636931509723156708956700678),(1114,27985150025),(1115,51683221094420),(1116,4464621025928227135520),(1118,3481957),(1119,140202833535150),(1120,123155503644693),(1121,208915598811181),(1124,9335137992517120098464),(1125,1148541065248620702),(1127,140202632396974),(1129,1071985917487964323),(1130,100617260621977),(1131,1387177408666730532),(1132,66524480471060),(1133,104465887019183),(1134,3252551),(1135,16980582641),(1137,136905573990583),(1138,20669988869),(1139,139104060407987),(1140,27649843256),(1141,136905574121655),(1142,139104932921527),(1145,3383679),(1146,4686017981958144327735),(1147,1148550411970240736),(1148,3416405),(1149,8120926276),(1150,66526627954708),(1151,208915598770267),(1154,16980213949),(1155,27918278712),(1156,66526628053048),(1157,227065191194718),(1158,186932413399132),(1159,9335151512109880639664),(1161,1720444883154198590),(1162,210021687222334),(1163,2785285),(1164,3137845),(1165,3416445),(1168,140203907670206),(1169,855787295642869920),(1170,103372529604027306975887472),(1171,16712106215),(1172,102816686727318),(1173,139103322218685),(1175,27717001295),(1176,1004372544012664888),(1177,8120729625),(1178,1531352531200589976),(1179,7140121263267935896183537427251224),(1180,140203773485214),(1181,1139544852452007961),(1182,210015244378174),(1183,3449209),(1184,13577375657530682105901),(1186,210015244394575),(1187,136905574113433),(1188,106389051217826614434390085),(1190,140203236507855),(1191,210015244525630),(1192,130857454854327),(1193,16712105989),(1196,139104396091548),(1198,17114710175),(1199,208915598811228),(1200,72846562326918766200946864),(1202,12987016787982039982112),(1203,1414199006632304666),(1204,210019539738721),(1205,208915598811196),(1207,3383639),(1208,940939010721994268070910853211),(1209,3449175),(1210,25703465030),(1211,69825498497086),(1214,3137917),(1215,103366643867802),(1216,76473450412164107768037529),(1217,1860056472475123774),(1218,8120664089),(1219,1720444883153936439),(1221,1585320401323122720),(1222,945879890288338208386951086135),(1223,1013428673683046536),(1224,2695289),(1225,3448953),(1226,69827109306430),(1227,3407993),(1228,3121273),(1229,8120926228),(1230,8120729620),(1231,991237),(1232,132503903371448),(1234,1103504516601798815),(1235,17114579127),(1239,139104597278877),(1244,104465887019174),(1247,1044962119425327240),(1248,101166882226237),(1249,136355617038456),(1250,1663173),(1254,1414199006632304682),(1256,22817767449),(1257,188022797246543),(1258,572025879401340998),(1259,25300795465),(1260,25233924121),(1261,11437553315291882373142),(1262,186921540591653),(1264,66526762287160),(1265,130857387499718),(1266,127006345191602),(1267,17114710199),(1268,8120926281),(1269,22817570841),(1270,1585455091832971296),(1271,1396146674501730329),(1273,1657439569421647980),(1275,17114316911),(1276,208915598770273),(1277,139104932921528),(1278,13577312605488510935113),(1281,1720444884227645487),(1282,3481969),(1283,1071983718196240547),(1285,139103322218668),(1287,596759038581902315398909116508),(1288,132507057873052),(1290,1013413282600845465),(1291,25569230916),(1292,193520556793936),(1293,22817767497),(1294,4686036005154961473596),(1297,9335137999664952705249),(1298,66526762172438),(1299,3121505),(1301,4612122919274463854624),(1302,101166882226239),(1303,1544768760807088150),(1304,51683220971545),(1305,188022797033497),(1306,563016481123303480),(1307,4686036005156035477596),(1310,1724940787072729168),(1311,563016481458847800),(1312,114856845130878787506790492),(1314,22952468574),(1315,208915598639163),(1316,123707676033177),(1317,188029844250718),(1321,210022760964158),(1323,16980582631),(1326,140203907670238),(1327,207270760669294),(1328,1477242806694649926),(1330,900819989152989241),(1331,140203505017054),(1332,38387564232380472663433271),(1333,210015244181535),(1335,1657393389933281360),(1336,134154512982199),(1337,131957302050973),(1338,11585127268431583174682),(1339,68727060791369),(1341,4612194985665668546608),(1342,1085498367852257482),(1343,8892402627797768020144),(1347,1058450378654703779),(1348,572023680512303195),(1349,188025011920918),(1351,16711753881),(1352,130857454854215),(1353,127558851878983),(1354,7416419867933875028116),(1356,25502392349),(1359,1396146674501820463),(1360,900829338626359447),(1361,1013414382380908701),(1364,188025011920966),(1365,13577366650332568428592),(1368,1720444883153903647),(1369,1396176911138742319),(1370,1720444884227989583),(1373,8892344075504718553248),(1375,7010609527555859161247),(1376,70426718191596379785314452),(1377,1711499812279394396),(1378,7969898764533436194964),(1379,136905372737689),(1380,1013431975909335193),(1381,1062978720179642575),(1382,13577312605488510902349),(1383,1085497268139319472),(1384,1085495068512084144),(1385,846777896827855001),(1387,210015244476478),(1388,1396182409099534358),(1390,119860459299015),(1392,2292152470062705267505270049783812),(1393,139104597401820),(1394,136905372541081),(1395,139653010899039),(1396,216059269972043),(1397,25502392365),(1398,186923487027220),(1399,22817767501),(1400,22817808461),(1402,188180185373013794954013704196),(1404,1121530463204597913),(1405,1032545359389986467116031819780),(1408,193520556818449),(1409,1121530463137636505),(1410,225328058917425861911772184580),(1411,1121530462734835865),(1413,15906611389),(1415,11437553315291949621270),(1416,186923487027225),(1417,53332421509193),(1418,1139543212849496237),(1421,1139541563380416668),(1422,462800137484067055282883919338116237803524),(1423,1085496718383702214),(1424,22817759309),(1427,855787295642853536),(1428,169328750559261),(1429,22817767453),(1430,22817808413),(1431,16712007896),(1432,195720318099492),(1433,231451224637476),(1435,231454446002212),(1437,4464391322003917176874),(1438,66526627954707),(1439,20106541023113979576993762021455478788),(1440,999920078253867035),(1441,22817611796),(1442,12684927138),(1443,1135044010933035132),(1444,188025011970070),(1448,1121528812863561912),(1449,1121523314298650777),(1450,22817767443),(1451,2801671),(1454,72543851211630997027774617),(1456,12214804485),(1458,118479416146543790858043398),(1460,990912328639266975),(1461,17114652847),(1462,134154512949411),(1463,11437553315291949621273),(1464,12987016787982039982109),(1466,208915598811195),(1467,824257148703932567),(1468,208915598680123),(1469,111232391533908836370202668),(1470,14094366416893698367582),(1473,208915598811233),(1475,14094852882615577092168),(1476,202317723713553),(1477,13624737991),(1479,22817611801),(1480,22818824212),(1481,1139544862318403771),(1483,69826572312649),(1484,1135026961388634207),(1485,8892344074404938490016),(1486,180333329285137),(1488,1135044011470168188),(1492,12282355872),(1493,139101912670395),(1495,13691756731),(1496,71032472495102539003814066),(1497,4464621033075992297528),(1499,279256166004350995),(1500,562987340776529945),(1503,423372453591834649),(1504,1121524415354052760),(1507,1067421839284207672),(1509,132507124990184),(1510,7969853728537095381128),(1511,20855593827941525949038596),(1514,17114579131),(1515,65288783480752204265234568),(1517,140203505017022),(1518,1139543212849717450),(1519,1121530463137636536),(1520,127558852591655),(1522,227057674887247),(1523,14093884491595489140783),(1524,1085496718383702087),(1527,76171182144862937220243660),(1534,1013414382112473241),(1535,140203907670199),(1538,27985420380),(1541,544988887333142548),(1542,169332106035256),(1546,14094708658021329199151),(1547,109963645591610),(1548,1076489519061254295),(1550,139651399532613),(1551,1085497266528575663),(1553,139104060408012),(1555,12102253106640456286232),(1556,127005875388566),(1560,1531323939065397302),(1561,563009331210444826),(1566,140203505017057),(1567,138552223965370),(1569,12215083159),(1570,1148554258247311480),(1571,1144050659827318879),(1574,1008908579635978298),(1575,1135039063399309484),(1576,1531362421972631644),(1580,1139544861982818491),(1585,1144046261780742239),(1586,126458870620255),(1587,1144052858850607199),(1588,1914073826997075976),(1589,6789122480287914311816),(1590,1085495068377850032),(1591,129758144225455),(1592,1720501516526149694),(1596,136905573867673),(1598,900828239852978331),(1601,1144014369366941753),(1603,136904768757913),(1608,1693493114512523390),(1609,1144028117624897718),(1610,1121500773370749078),(1613,14020669542274463408220),(1616,1121530463204745369),(1618,1062978718233223341),(1619,9297996782744386895935),(1622,136905573867703),(1628,1135039063399334109),(1629,1135039062526001245),(1631,1531362421972631620),(1634,14094348400292474372155),(1636,100065759666233),(1637,129758144315567),(1640,10000212036)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2195386 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9f413587910259 0x1a7e48d8b74825b 0x2c140eb82d102a5 0x1ab434c82d30a26) (w 0x54e2af85610d1a 0x246c16987611081 0x17e42de8a4685a3 0x2034146833a8abf)) (q (w 0x1fe417b805304ca 0x2dd4422433b85a6 0x246c19d8c870a5a 0x54c300433b8d32) (w 0xb4c3bd87b30906 0x15c28141539236 0xb4419d8b7502a6 0x246c2af82a51236))) (q (q (w 0x77c281881480af 0x11042f885d500a6 0x1a6415285350bee 0x14c281880080a7) (w 0x14d464385f70882 0x8c48d82a516ea 0x154c0e4405380ae 0x17e415586630e1e)) (q (w 0x246c29a805305a6 0x291a02bc0570046 0x2dd402b85f91976 0x412029c91b00a6) (w 0x8bc0b2405780d6 0x1edc3bf888482a7 0x246c289866282cb 0x259c02b81f08393)))) (q (q (q (w 0x2d40828151139a 0x246c54c86630d5a 0x19ec34781d70906 0x1ab4575863d0cae) (w 0x198c1de801b0d1a 0x246c16985ff025e 0x15e34c82d304d2 0x5a082c24f0899)) (q (w 0x2b3c2e78ad11616 0x62450a8017882a 0x15e0e4805683af 0x1e540e9818d0229) (w 0x456152824f0a76 0x20f408a8a7710dd 0x726020822310ea 0x7242ed892710c1))) (q (q (w 0x180407789c08393 0x218439b855d022a 0x21d4111841d0dae 0xa9415c88df049e) (w 0x19fc57340ef8392 0x249c286881b03ba 0x1b5c39b88611936 0x111c4038857040e)) (q (w 0x3bc3e0822310ea 0x21d202ac05501df 0x1cdc00682a50dfe 0x20f401185d91096) (w 0x3bc42b853f0a6a 0x2cba02ac05510de 0x321c02ac05501de 0x27ba077c8610a6a))))) (q (q (q (q (w 0x14640cc81cf0342 0x1b4c36c8895117a 0x307414780b90862 0x2184071881b0a6a) (w 0x3bc403804100aa 0x21ba077c8750aaa 0x1544fd80ef0a06 0x229415288610a6a)) (q (w 0x924030405580aa 0x45602b899681df 0x72626b84d30011 0x8ea0eecaa91091) (w 0x80c32e41df842a 0x14ac60c828683e3 0x1c9c1a38c688447 0xd1c4c88b9c845f))) (q (q (w 0x4dc00742b98f9e 0x241e78aca801f 0x2ec408c811704aa 0x95616181e7150e) (w 0x21404380cb01cd 0xb4632184f28587 0x13540eb85310e11 0x10c022824f0166)) (q (w 0x19c0328063008e 0x1bc05f433b851a 0x14ac1c989e5011a 0x14dc1ba406f835e) (w 0x6bc295895106aa 0x15ec042808b0fb6 0x1c9c50286c91712 0xcec05fc7e30bc2)))) (q (q (q (w 0xdd638d85b68677 0xcee19d82950f85 0xdd6044808b06e9 0xcee19d82910f8d) (w 0xb46043808b05a1 0x12cc4d384bf0fdd 0xa443e382d185a2 0x226219dc33b0fae)) (q (w 0xc244d3862908c2 0xf3e19d85e4877b 0x2c0425a84bf0de1 0x1f5c1e787290dfa) (w 0x107602b8906879f 0x2de16880b70fad 0x4143e180b901d1 0xcec05f8085010e))) (q (q (w 0x281a05fc7290ce2 0x142c01a83ed07d2 0x1f4c24e84d30576 0x39c3e181891516) (w 0x1fac3ed8c290186 0xbf426a87cb00ae 0x1ca44b78671017e 0x21404387210e3e)) (q (w 0x1fbc16887d70676 0xd619d85e7016e 0xb443eb86590eed 0x179c39080570fd6) (w 0xd42ea82510f96 0x18c0238043008a 0xd619d806700ca 0xd43e3833b0585)))))) (q (q (q (q (q (w 0x1d603a8060810b 0x241205bc2a30b49 0x51c0bc80bf8ada 0x2de12780b681cf) (w 0x19c405b80850f85 0x21619d85e30e52 0x3a63ed85370a45 0x1f8c074857b06e9)) (q (w 0x22042c2b9010a 0x2b4428240e9882a 0xbbc1384147882a 0x1f1c19d862902f3) (w 0xae604281a1006a 0xd43e3833b02f1 0x9c20bcc0850342 0xd43e380850342))) (q (q (w 0x116c3e942bb8676 0x95616280fd04aa 0x9542ea86590f09 0xe640bc82bb0c32) (w 0x1f2c171857b0a96 0x2140d087ef01a2 0xae419d80350f8e 0x15543ef87eb0fb6)) (q (w 0xdd42dc857b0aa6 0x1c8435880890116 0x1c7c44a8727140a 0xcec2f187290dfa) (w 0x173c36680e88113 0xafc03083cf030e 0x15942c28085035a 0x2482074c531049e)))) (q (q (q (w 0x34413887ef05de 0x1f1c19d80e90f96 0x225404281a1006a 0x1f8c19d85e30e3e) (w 0x19c02187090112 0x114023806300ca 0x19403380430eee 0xd6022804700c6)) (q (w 0x1142ce85970eed 0x19403180470086 0xd43f3853500ce 0xa943f340858fde) (w 0x1f9c29a89fb006a 0x2a445544089806a 0x13c437c857b12e6 0x1f0c64387d71432))) (q (q (w 0x22c24184c90ef2 0xd43f38535010e 0x21e04487eb010a 0x261c3e18c870fad) (w 0xb4c17887430f1e 0x1f4c06087cb00a6 0xd43f38535010e 0x21604487eb010a)) (q (w 0x1f9c04283810f8d 0x10c0238709006a 0x18c032804500ce 0x10e24a8aee806b) (w 0x16f412c85f508b9 0x18c4006882e808b 0x25cc444891b0df2 0x11e21b845d0dc2))))) (q (q (q (q (w 0x18e3a0845f0a99 0x14d4032c5970b39 0x216047843680cf 0x203405c84c90b75) (w 0x6a45a240878fe6 0x1532044c1d103a6 0x7ac28f855102f6 0x16f40c9408b8a92)) (q (w 0x5e625e881881d3 0x329c3f689190c39 0x17fc16c817682f7 0x7c44480bb0327) (w 0x10bc39680df0366 0x246c37e80e9085a 0x1d0c3a486d712e6 0x2b9c2de861b0e8a))) (q (q (w 0x222c047861a835b 0x21b42f68a6883a3 0x2cb416580cd1142 0x2154633883b0872) (w 0x14c3c187bb1032 0x1d143a186d712e6 0x6b4060808103a2 0x62a0d6c0350bb6)) (q (w 0x16f402280e9008e 0x14c65340458182 0x187c47c80450102 0x15ec290835512ea) (w 0x1542868535035a 0x10da022c5db00ce 0xd5402280478dc2 0x14340d6857b0a42)))) (q (q (q (w 0x11629a806700aa 0x3f43b2822b06c5 0x155406080811866 0x319c30c8ae718c6) (w 0x15ec29080450966 0x19c02a8535035a 0x11628685db0ba6 0x14845f7814f0ed9)) (q (w 0xcdc5a281d281d3 0x240c081310492 0x6a416080e90b32 0xb4c50e40e98236) (w 0x50c19882ef047e 0x4c620f850b08f2 0xbbc11f82d310f9 0x4c60988c3f0662))) (q (q (w 0x22c1b1833d0405 0x604098857b0a42 0x10408d81a90012 0x16640cb81f08117) (w 0xd4c04080e90116 0x14342ed85d300aa 0x10408d81a900ce 0xa9429a8045190e)) (q (w 0x1a844f5408b8966 0x20bc147834704ea 0x13243cc880d0ff2 0x143402a808b0182) (w 0x10408d81a100ce 0xa9429a8045190e 0x20bc3d884388117 0x1fda08dc7990ff2))))))) (q (q (q (q (q (q (w 0x120c0bc877914ee 0x201208dc2370236 0x46c40c85f51102 0x14342ed80550182) (w 0x14d40228c8700ce 0x329c11f41318116 0x724074411b8236 0xd4c04581310236)) (q (w 0x14342ed85d300aa 0x114643804100ce 0x173a022c535054a 0x93c281896107d2) (w 0x14d40228585163e 0x93c1be85ce808b 0x14d42c28b51163e 0xbda045c045054a))) (q (q (w 0x19cc24c80e988aa 0x1cdc39887970dae 0xb3438685ff010e 0x44c57385bd058a) (w 0xe6411682b70182 0x175402a854b0a9a 0xd4c0ad807d0a1a 0xd5445285db00ce)) (q (w 0x148c0d4804506ba 0x27543cb411b8a6a 0xb14166870d010e 0xadc57385bd0226) (w 0xf142a88b69045a 0x46c2a98c4f0af2 0x6a403181d30492 0x17542e980550a46)))) (q (q (q (w 0x56c03e850d054a 0x19c045853506a6 0xd741aa88a50bb6 0x16f40f64063808a) (w 0x150c6278b6915ce 0x3a2043c57b0aa6 0x186c3a185ab0d62 0x1d0a074cae70b7a)) (q (w 0x2040bd81d100ae 0x153c1cc80e90182 0x2c0cc818f010e 0x15ec28f8549039e) (w 0x174c02a838300c6 0xd4c0ad850d0baa 0x176c45280670116 0xa942fb8045151e))) (q (q (w 0x14c0e0400b8a6a 0x7443a287430c12 0x3462840638102 0x1b5c48d82f71182) (w 0x186c3a287430b56 0x30457385bd069a 0x2c290857b00c6 0x143402a8535151e)) (q (w 0x11445280670116 0x3014628400b8bb6 0x33413d40458b7a 0x14f45e5406396aa) (w 0x158c2c2814c810f 0x3a646f885d0117 0x44c08483a100c1 0x221208dc1e903c2))))) (q (q (q (q (w 0x334479892f0442 0x4c601a896f0872 0x1b0c0a1c96f16ad 0xac018834706e6) (w 0x56e2d8875c8057 0x17fc27783b5036d 0x55c4ea82070eba 0x1d3401887bb091a)) (q (w 0x12fc37a873100d2 0xd43698b2d0f7e 0x23b4146802c80d3 0x1b9c354806913f6) (w 0x1e7c2998031086e 0x1efc25f87ab0056 0xa9c5a9402d8f4e 0x1e8c58887930063))) (q (q (w 0x1e7c3d3802d0482 0x229436987ab0056 0xae0a1802b0f3e 0xae01583a50f6d) (w 0xb6545826f15ad 0x17ec39886730765 0xac24185550e7a 0x49404c4069806a)) (q (w 0x71a0a1c2ad0566 0x36414141798a6e 0xfe427440d9850e 0x62e01a864e82f7) (w 0x18f20c7c0351145 0xd403641ad806a 0xd431f406d8056 0xac32d41b78056)))) (q (q (q (w 0xd432f41c1806a 0xd444141c78056 0xac45041c98056 0x7c6015863883db) (w 0x18ea103c02b0c69 0xac570422b8056 0x8de0158660845b 0x8fe015803516c9)) (q (w 0x95601a802b1639 0x9d60158035167d 0x22ca13dc02b0c81 0x132141c02b006a) (w 0xac00e404d806a 0xd4328401d806a 0x35601a80d4850f 0xace01a802b05ad))) (q (q (w 0xae60158035078d 0xaee0158035179d 0x28601580350141 0xafe01a802b0b05) (w 0xb0601580350e49 0x17b20b9c02b02e5 0xd405842c3806a 0xd40d840b18056)) (q (w 0xf6015803c8363 0xb4601580350d71 0xb5e01a802b084d 0x61215ac0350569) (w 0xd457a41858056 0xac01a858e8677 0xd601a8164867b 0x62a015c02b0261)))))) (q (q (q (q (q (w 0x7b40c541318382 0xd36115867a82cb 0xe321b1c0cd03d9 0x90442343738dfa) (w 0xdd64298c47096a 0x204a1bec0a90bf5 0x248a1c0c8650522 0xe0e03f829709aa)) (q (w 0x15341d2c5a310c9 0x8542da43b38af6 0xf160d48588876b 0x27f21e3c6bd0391) (w 0xe6a1e7c4090c8a 0x94c06c43c7878e 0x5760ae828481b3 0x94e1f883f5005d))) (q (q (w 0x299c5ed8303188a 0x13ea213c85d07db 0x109c432444194e6 0xa2c0b58c94884f) (w 0xa2e188862907f2 0x2104493800b1085 0x188454984368623 0x34a230c8f312de)) (q (w 0xdca069c5d716da 0x1b821b9c6d712e6 0x24a40618b49180a 0x72224cc0810536) (w 0x3c4bf44bd8afa 0x3e14d892905fa 0x105420c85c70011 0x161442044f18b9a)))) (q (q (q (w 0xfc401744fb9086 0x1106220860e805f 0xac214ec29d1589 0xa5c33542b181ae) (w 0x15412083108a0b 0x2142289c4bf096a 0x144c427451f8aaa 0x4e415b83b28a27)) (q (w 0x2d044b341399972 0xece30b8ae70966 0x59605a80bb02c9 0x1e8229dc19110a1) (w 0x1c1c59843d787ae 0x15ec1bd4549868e 0x1d0c178888b0766 0x154060808100ae))) (q (q (w 0x8cc57380010a6a 0x175c108437b8966 0x4e429142118016 0x23c445837b0af6) (w 0x14d439886ab0422 0x177c2fc83d716ea 0x15c3a1853b0002 0x15457380c10102)) (q (w 0x1cfa09cc4b30466 0x409c837b8016 0x144c259823315ce 0x24c01786a68003) (w 0xd54119859717b6 0x1b643648a6110ce 0x9042de885f0e5a 0x21b441d815f10aa))))) (q (q (q (q (w 0x1672049cba1005f 0x24c017885f0b1a 0xa12049cb47005f 0xc401741398412) (w 0x168409c862a8767 0xa6c4f383090baa 0x2014518881911d6 0x9042de82590766)) (q (w 0xba09cc09302be 0x4e43c680931942 0x28c44758818805f 0xbc40282590b7a) (w 0x1e34049815f0482 0x1b04318402f8272 0x276a049c8550b7a 0x1d141aa860917c2))) (q (q (w 0x20465389870122 0x206429a802f10ea 0x4e615285f28123 0x4e442f800b10cd) (w 0x16f400a80928273 0x24e1bd8866802b 0x7b45788b710569 0x33438086d30dea)) (q (w 0x304653809108c2 0x21b41658b131092 0x21d43c185350126 0x215440c85f51076) (w 0x4e4222802f18ce 0x23e465f409390be 0xbc43a8a8b0dc2 0x4e640288190196)))) (q (q (q (w 0x2124001800b124d 0x217c04985f50272 0x5600a886c8127 0x4c0b581530135) (w 0x1644071835307ae 0xc10881af0a6a 0x24c009c0c10046 0x54071885e8273)) (q (w 0x20ec01781390126 0x542c8885e802b 0x7b200ac8670126 0x15ec2904093812a) (w 0x44e08982c481c7 0x4e63a283730e91 0x10ba0a9c4df0029 0x25cc47c87450582))) (q (q (w 0x4e430d42118dc2 0xd5440280e3088e 0x206410881dd1466 0x21542de885f02a6) (w 0xc445cc853f114a 0xbe0178875002a 0x242071c00b1605 0x219c07188050196)) (q (w 0x5442a80131032 0xbe01780c10046 0x5601788a50029 0xf8a007c2cd001d) (w 0xbe00a85db0cb2 0x2462418a771061 0x352071c44b03c5 0x25cc48d84310126)))))))) (q (q (q (q (q (q (q (w 0x24e3a287430dae 0x404980130339 0x154444876f0bf2 0x214406080810482) (w 0x24c04883108127 0x2fa422e409190a2 0x213c000884d0a5a 0x24e3ec80911112)) (q (w 0x14c1aa8001008d 0x3042968081163e 0x213c04880930046 0xa141838528808f) (w 0x23ac14d85d50f6a 0x2b943fd8a33101e 0x24606183550a72 0x14c3708439086e))) (q (q (w 0x402380c10102 0x2aa40488a8a8127 0x1b4c5ff896f00aa 0x23043cb875b101e) (w 0xc44000804715ca 0x11e42680930fb2 0x6743a1891b05bd 0x21442aa80010026)) (q (w 0x17e412080550182 0x19c4274091808e 0x24c03480548127 0x11c428876f0002) (w 0x11e42680910622 0x43d4860b1861 0x1bdc370853f091a 0x1cdc36b80530e86)))) (q (q (q (w 0x204023805516f2 0x1d0c36b80448123 0x283c2bd861b0e8a 0x17e4246824f15ca) (w 0x30418884b90a7e 0x11602380550122 0x84460286f70719 0x1de401e87fd088e)) (q (w 0x12e429f848d1022 0x15404880c10622 0x17e40ec4091808e 0x24c00585f08127) (w 0x15429f82a5008a 0x1b5c49a40458122 0x19dc0e440918e6e 0xdf41bd8ac28127))) (q (q (w 0x11c24687431236 0x8a06ac0c10046 0x43d4413986f6 0x29dc40a415380aa) (w 0x123409c81531016 0x20406a8045008e 0xeba06ac0030182 0x1d0c36b891b001a)) (q (w 0x1d9c03441398e8a 0x1b5c37e83af0c62 0x12e424687370e76 0x2ac4141406980aa) (w 0xebc40a86d302a7 0x123409c8069001a 0xdf2034c0550972 0x286c405413986f6))))) (q (q (q (q (w 0x1cc436b88f302a6 0x1a42d781390e6e 0xc4425c8045091a 0x1a6023805501aa) (w 0x4e6023848d1219 0x11542fd80c906f9 0x1b4c36b86730e6e 0x123430d857b0272)) (q (w 0x32602380550972 0x3243a286d71219 0xc440348047091a 0x40a022c04501aa) (w 0x1ef2034c0970246 0x3cc26a4097891a 0x22064c535035e 0x38c06b80ed0962))) (q (q (w 0x26e4144810d01e6 0x3940d785350192 0x9e2064c045053e 0x1d0c36b891b0bd6) (w 0xbbc63880d58e8a 0x32401180470bf2 0x17e406a40d780aa 0x31e401040d58046)) (q (w 0x94414d8929058a 0x17fc5bc82cd0102 0x139405040e3891a 0x1cc44b980e5925e) (w 0x35411080e30e6e 0x35c02a809706d2 0x11402380010192 0x3044af8278812f)))) (q (q (q (w 0x1b5c48d80530102 0x32624687450e86 0x2e0c13c86ed0a39 0xb3404080c10622) (w 0x175424685ff16f2 0xb4206ac0550192 0x186c11081510afa 0x9e425c84570c3e)) (q (w 0x123415580c10622 0x1b5c02a80c904da 0x35439886730e6e 0x35e0238045012e) (w 0x11fc2be82371455 0x4c2e583110c36 0x32417982f50a1a 0x1cc433980550bf2))) (q (q (w 0x95c06b808105a6 0x35439b86d713a2 0x11c2468097008a 0xc4425c8282812f) (w 0x1cc402a82f50026 0x17e40298b790e86 0x16bc0228047091a 0x1542468499012e)) (q (w 0x118a022c045008e 0x269446540538516 0xa6c47180978c56 0x35602280c98612) (w 0x6cc0298a470101 0x286c36b8737001a 0x9041888047091a 0x3542238833008a)))))) (q (q (q (q (q (w 0xa6c04b8cac80a7 0x14c22580d78612 0x112a029c04501aa 0xa6c064809717be) (w 0x32602280530612 0xc6206ac9a70089 0x226404b8af90a36 0x35431482a10c4a)) (q (w 0xc2402280530192 0xf3c41a4053808a 0xc3420540c98152 0x35602285350b3a) (w 0x6cc5ed89f70191 0x11c24680011242 0xc601880d5008a 0x904023809113f1))) (q (q (w 0x11403380a90062 0xaba033c7fd0063 0x11c58886d312de 0x402282410622) (w 0x14e03380530062 0x19e39b81290325 0x180a048cae51065 0x29c1cc854b062a)) (q (w 0x1cdc42c84550b0e 0x286c36986d70ce6 0x11c048848d0bf2 0x402282410622) (w 0xc602981b30062 0x18c421b8b5507b9 0x19cc37e866508aa 0x1cc439d86d712e6)))) (q (q (q (w 0xc4246800d0e6e 0x90418880470002 0x5c407a4001808a 0x9e1cd8026801b) (w 0xc600f801b0865 0xa022c8a50001 0x9fa001c0230016 0x2e414784830a4a)) (q (w 0x8c3fe88110622 0x40af8055124e 0x2c1c023c0010c6e 0x3c04040538002) (w 0x1b5c39b8a470ec2 0x1ff424180b90ca6 0x17e400980d30622 0x1140298041008e))) (q (q (w 0x4e05a81ec801f 0x2e43ff800b0ff9 0x140c42d4047801e 0x2c2aa80450002) (w 0x11c3b8800f0152 0x2e00780030622 0x16e2023c001033e 0x594349840503be)) (q (w 0x2cc405a819b040e 0x11c41983470866 0x1b5c50288f30062 0x1cdc39c87310e0a) (w 0x6cc241855511fe 0x1540018ac70622 0x2c007804502be 0x294c2e640018002))))) (q (q (q (q (w 0x2e0cb814e8007 0x2922007caeb0315 0x2c545054031849e 0x1c7c479839e808b) (w 0x2b4a023c7290dfa 0x1b434a40538546 0x207c1498b6e8123 0x1a7c39040a78ff2)) (q (w 0x34e2b188428193 0x25c206ac4290861 0x2042071c91b0d62 0x177c000836d128e) (w 0x1bfc5e089fa81db 0x40178819054a 0x401740ed81da 0x40e0f3800881e7))) (q (q (w 0x4c2094c0010029 0x274c5d941398696 0x1c9c50283e507b2 0x266a0a7c71f12de) (w 0x211c39b85ff04be 0xc4442389930622 0x207a0a8c5f90b7a 0x211c08282fd022a)) (q (w 0xb3419841058622 0x207c17e896b0312 0x414422891b00ae 0xa4440682950ff2) (w 0x265c1468311108e 0x4160a88311108e 0xbbc421806f1081 0x212c30d861f0af6)))) (q (q (q (w 0x17f2037c4b3111e 0x5f4158415184ba 0xc44053884682a7 0x64e47480a7912a) (w 0x65e18885e3108d 0x230c54c80590271 0x1c8438f891b112a 0x211c3b58a030bca)) (q (w 0x245428541398622 0x1c7c47982491416 0x67618888470bc6 0x6760ce85931095) (w 0x89460a83b70261 0x212c51f88c307de 0xbf418183db101a 0x225423685b50b72))) (q (q (w 0x246c34c8a0511e6 0x178c39087270e3e 0x21140ce88490aaa 0xc44423876b049e) (w 0x4c6192823905de 0x184c2a681fd1415 0x154c2aa88431092 0x178c3938a050b72)) (q (w 0x8e41888847108a 0xff418f824f033b 0x6fc19b41318262 0x80c03081871082) (w 0xfa420789051086 0xdfc295419f87ce 0x225413881a10a46 0xc4442385e30e3e))))))) (q (q (q (q (q (q (w 0x6fe17f86f28367 0x16bc20f81b31081 0x11e44eb85e68367 0x106c41780d30c26) (w 0x184a0ecc311108e 0x21120eec4a50796 0x6ce0ee81b303b2 0x2b6409180930131)) (q (w 0x29d402c82f3127a 0x1c7c35688f3112a 0x211446c85e30e42 0x6cc16689050832) (w 0x135440681bf103e 0xbbc1888847033e 0x24e185884b0262 0xc8425289310a15))) (q (q (w 0x210a04cc2ef120a 0x12943098123911a 0x61c446419f80ba 0x20320d9c6130a16) (w 0x2b74295898d035e 0x282c02d8203103e 0x187c42184b30366 0x21040cf88f3112a)) (q (w 0x264188884711d2 0x212c1778311108e 0x1e62049c0930616 0x20342858ad90312) (w 0x11b430f82fd0966 0x1c7c48d88f3112a 0x28d42f184790e42 0x4c417785cd0aa6)))) (q (q (q (w 0xc2c42580931092 0x203204cc311108e 0x207c49e82fd0272 0xbbc38f80c911e6) (w 0x26442281971092 0x26618580931096 0x210c1f3840f0ed9 0x65c064881f037e)) (q (w 0x26404988490b5e 0x6fc20e881e8263 0x2640988845082a 0xc4442380931092) (w 0x173405f80308127 0x1ba04cc24f082a 0x211c0c4850b1126 0xba4375406f8622))) (q (q (w 0x2fe2538a0b094a 0xcdc2a982390c59 0xff420789051846 0x26442280bf00de) (w 0x1fe418284d50312 0xa4414a8849101a 0x211c049828d020a 0x152c421406f8622)) (q (w 0x3ba049c3cb077e 0x2414293832f030e 0xa5c077c0930133 0xa8c077413180de) (w 0x24c48240ef80de 0x211c4068291033a 0x16bc1fe81310622 0x184c2b588428127))))) (q (q (q (q (w 0xccc0c3850100c2 0xb8c0c9413983ba 0x212c07780930272 0xc44423829100de) (w 0x24e2c98131101a 0xcca077c105032d 0xff42d7806f033a 0x246c2fe82cd020a)) (q (w 0x4c604988490e42 0xf9c1d6811d058d 0x476030820303c2 0x47420783cb0cf9) (w 0xb3409881870302 0x246c03785550bfa 0x2124064881f0e42 0x3bc42188410126))) (q (q (w 0x159a049c0931092 0x9ec5d9411d8796 0x187456683b5031e 0x211c082876b0c36) (w 0xe4c40641318622 0x1dac0c581c107de 0x2dea09cc311108e 0x20341f7806d0d2a)) (q (w 0x210409c83b70726 0x17ec098857d0afe 0x4e648d8311108e 0x241ce83a700e9) (w 0x1d60f381e10236 0x225440f85550271 0x1c7c0648a0511e6 0x32607787210e4e)))) (q (q (q (w 0x25aa08dc24b1085 0x230c064413985b6 0x3bc390891b0272 0x1e62064c11b1096) (w 0xa3451282970546 0x6cc44684b3026e 0x16c1628a0b0c26 0x1754049806f05c6)) (q (w 0x211c06488490cb2 0x29c38f40938622 0xa5c15185e3101a 0x29e1888847051a) (w 0x203414882f11675 0x75415b82cd1372 0x12942b48b1b0c26 0x29c04c805d00be))) (q (q (w 0x164c4258093103e 0xc4442386590baa 0x210c064884900de 0x184c3a989588127) (w 0x171419c40c9808a 0x4de20c8a231846 0x4dc4ac85c31545 0xcac2e640c98192)) (q (w 0x129420c856d0a16 0x1732064c0c9120a 0x241420c856d049e 0x184a09cc093108a) (w 0x24c422804501a6 0x170c19940458272 0x4e4022813709fa 0x1bc04988450192)))))) (q (q (q (q (q (w 0x1a6460685fc808b 0x211c2f187211236 0x11442481050622 0x93c19940c9859a) (w 0x21140648a11030e 0x13c2037c06f0126 0x1bc2a681e7049e 0x3bc3908057103e)) (q (w 0x1144248093108a 0x1be27d80459086 0x22049cabb1845 0x32611a816d07f2) (w 0x230c2fe82db0261 0x1c7c48d8a0511e6 0x28d42f187210e4e 0x15ec0828311108e))) (q (q (w 0x34e0378845008a 0x142a077c4a70245 0x1c9c50280ef13e6 0x1bc42280450af6) (w 0x3be2a980d31092 0x212407781870245 0x211c2f0855301a6 0x6bc2c540ef8622)) (q (w 0x2426a85ad020b 0x2fc611850b081e 0xa5440687f91752 0x11418888470522) (w 0x48e077861700de 0x16dc30e82391459 0x1c7c50288f3014e 0xb8c1fe85e50e4e)))) (q (q (q (w 0x1142bd86130a16 0x1bc4228311108e 0x2762053c12301de 0x9243fc833314be) (w 0x29c50580bf05d2 0xc4442380450af6 0x11e417b88fc814f 0x29c0c487f9052a)) (q (w 0x261205fc311108e 0x1fe405f8613059a 0xc4442380a70312 0x155406940a781de) (w 0x1bc42280a71092 0x29c114884a814f 0x4143fc40a79082 0x211c1488295101a))) (q (q (w 0x1d1449f85e30622 0x16fc0bd85ad0c36 0x29c1fc84b30af6 0x211c08d884b008a) (w 0x29c064806f0622 0x56421c4045808a 0x614026406f82aa 0x24cc4ce88fb016a)) (q (w 0x5ac27340a7868e 0x2fe0d783090f4a 0xc24064cbdb1085 0x22640b3854481a7) (w 0xb8c1818bd50c52 0x2dac4a688ce81df 0x1142598ae7020b 0x1dac015411b9082))))) (q (q (q (q (w 0x179438f83f30236 0x212c18888470522 0x13ca091c841020a 0x2032098c22d0676) (w 0x292c04d41238246 0x6bc2bd82ef0a56 0x11441f861b129e 0x2244479896f1082)) (q (w 0x212c0918311108e 0x46e08d8841020a 0x138c1fa87691085 0x225413881a1061a) (w 0x211c14885e50e3e 0x1384069880d0622 0x13840648841008a 0x34e42080450236))) (q (q (w 0x138406982ef0191 0x11608d8841008a 0x326127853115a1 0x20a2069c05510e5) (w 0x12a4308411b8102 0x3ce07981290bb6 0x30407982e30881 0x5446f85db005e)) (q (w 0xa9437f40c18002 0x48e120804481e7 0x2b8c23c87790ff9 0x4a42ed846910b2) (w 0x3b402a8023008a 0x4e652b8128826f 0x23b40944137826e 0x144a09bc1370a7e)))) (q (q (q (w 0x24ec3fe415982be 0x54032817b8bb6 0xb340d240658002 0x176c46f80650882) (w 0x57c1208001002a 0x4d6153813480cb 0x566259823302b1 0x5ea032c13500ca)) (q (w 0x14cc094846902b2 0x35a032c13700ca 0x4dc03280ed02be 0x19409c883280cb) (w 0x1bdc318885a80cb 0x5446f8a1b11f2 0x12e4032847b0002 0x24da02ac04500aa))) (q (q (w 0x19cc37b868308fe 0x33436988f90456 0x20421c83651436 0x194022847b0182) (w 0x11ec45a86e08103 0x6ec1de40c180ca 0x20406180ed0f4a 0x1144a980c10872)) (q (w 0x37c15289fb0bb6 0xbc03283690896 0x12cc000801501e6 0x102402a88590466) (w 0x5446f885b00ca 0x4017884d0002 0x1c42000c1390046 0x6f40894015836e))))))))) (q (q (q (q (q (q (q (q (w 0xbe00088648047 0x2974283895d09c5 0x217a02ac12d0b0e 0x1142f0872101c6) (w 0x904022847d0482 0x217c25a80550b0e 0x213402a8241008a 0x23da032c12d00aa)) (q (w 0x2172040c563025a 0x4040806500aa 0x2e005852080ab 0x200a032c00110b9) (w 0x422740818002 0x35e00088388183 0x1772071c00110e1 0x443540ed8002))) (q (q (w 0x44e000881681e7 0x214a094c0010efd 0x422441358002 0x4e600089c2826f) (w 0xdaa0acc0011921 0x423b415f8002 0x64e000846a82f7 0xd2014c0010051)) (q (w 0x427b40358002 0x67600083ec832f 0xdd20cfc001084d 0x41c041a58002) (w 0x6ce23980448003 0x1a0dbc46f0089 0x320c06940078a52 0x77653280d683b3)))) (q (q (q (w 0x4a2014c0550051 0x2d8409441e3933e 0x1d60f4807483fb 0x4f20f4c3c10879) (w 0x14dc282413d9616 0x8ae18288da844b 0xaea116c5e101c5 0x14dc27f401f803e)) (q (w 0x29612880a48467 0x46a00dc01b02c9 0xa5c0d5416586c2 0xde29b80368357) (w 0x19ba11ac2911829 0xee40c242418566 0x95e3748044830b 0x11212cc3a30089))) (q (q (w 0xea402242798756 0xa2624d804484ff 0x112145c49d0089 0x134c0224293893e) (w 0xa7e26b80448537 0x112150c4a10089 0x4440224117822e 0x42e08580448223)) (q (w 0x112152c4670089 0x46402242a78946 0xac623880448233 0x47a022c4750089) (w 0x1144255411f88a2 0xaee22884ae8567 0x382160c45109d1 0x77c11e40e1897e))))) (q (q (q (q (w 0x846264821083bf 0x3d2024c0490309 0x6161518337027e 0x8f61468bfd1991) (w 0x27a2163c0b31991 0xfc10942cb88f6 0x47e0b3811e8427 0x2412169c47b08a9)) (q (w 0xb7e307860d0542 0xb1217bc9830da5 0xa8403042ff822e 0x81610286d28607) (w 0xc0a182cbab0c29 0x95c0db4303854e 0xa3e14780808617 0x132c28081c50011))) (q (q (w 0x93451185d1159e 0x71617186131416 0x93620a829b0a15 0xd9a04dc1af0135) (w 0x182186c39507ee 0xac2144c2890526 0xa2c18541198232 0x3fc102842c8527)) (q (w 0x11e402240ff890a 0x1be450c84ed04ae 0xa44047843912e6 0x37427580c31886) (w 0x1bf450c81b2840b 0x178407b8729013e 0xfc12180c50716 0x24271805f0792)))) (q (q (q (w 0x332414684210846 0xff427587d1040a 0x5c463581b281ef 0x12fc3ae84f308f2) (w 0xa3450c812303b2 0x332401f86430617 0xff427587d1040a 0x22e2188c0f707d6)) (q (w 0x76404f84bf001a 0x1bf450c81230366 0x10942f083c90e52 0xfac188813703ba) (w 0x3324146820501ee 0x13ac3e883fd07f6 0x6cc36b8aec801b 0xc2c057809f0df2))) (q (q (w 0x6ca04fc28d01e2 0x27c0618c4309ba 0x2864022409f9992 0x4405189930df2) (w 0x5ac0b380f100e6 0x1741e4803f013e 0x1f40be84210846 0xa341fe87d1001a)) (q (w 0x8da006ccc909d6 0x10e40a4833b1282 0x78c502896f17ca 0x2dc445c87270e3e) (w 0x101c25f85e10812 0x27e08880448023 0x44a051c1791021 0x241402940f191f6)))))) (q (q (q (q (q (w 0x772029c56d12b2 0x30c4a48171152a 0x10e421b84ef015e 0x23e44b786fd085e) (w 0x1784390871f0e52 0x44c664828d01e2 0x624377898e81e3 0x3de221828d007e)) (q (w 0x2b2209bca0b0a1d 0x110c4c781890e6a 0x526664828d007e 0x92409f8baf05d9) (w 0x105c04c823d0662 0x110c0a480fb01ee 0xfc089828d0312 0x23c23d80f081ef))) (q (q (w 0x332409180f7101e 0x5f429440f18226 0x268419b80870462 0x93c29e81d3031a) (w 0x6d207dc0b7007e 0x93c03f84130b3e 0x117c07d41498a7a 0x93c0e9818d168a)) (q (w 0xa3429e80b7007e 0x2a5205bc1131992 0xe44061834319a2 0xfc146800d1692) (w 0x178438f896f0a6e 0x3dc05b880f03b2 0x3607881131992 0x25bc00683550109)))) (q (q (q (w 0x332407b85e10e3e 0x2006c8110226 0x3324006817d0146 0x155433a400d8226) (w 0x1422042c1131032 0x8fa051c0f90e6a 0x26545cb80b5040e 0x12cc44781d906de)) (q (w 0x340ee81130ebe 0x89c2bd854a816f 0xa4c2f084c900f2 0xff41df83cb03b2) (w 0x24ac05b850b020a 0x2141718809120a 0x1e6166811307f6 0x28142db857b1635))) (q (q (w 0x178420487271026 0x7740f58079101e 0x21417182eb001a 0x1e6166811307f6) (w 0x2d459881ed0585 0x1c0c34c82690176 0x44c3af85e10e42 0x664042c00d03ba)) (q (w 0xfec03c81a9039e 0x8e412782490656 0x44c14684b10112 0x9841b74079859a) (w 0xfec1668085810a 0x2de00681dd0226 0x2c2c40c88a70b91 0x3c616684791192))))) (q (q (q (q (w 0x20641bb80570d89 0xff420c8905068e 0x5b40ec80f10a16 0x6fc00488090902) (w 0xb1c127801705de 0x774089828d016e 0x5e03c803b001a 0x8f403d807f03b5)) (q (w 0x5e08980170486 0xfec2f08409045d 0x340ee81130076 0x163430e81d880ff) (w 0x2de12787190af6 0x24142a985fd1031 0x246c47980b70b2a 0x44c2f087210e3e))) (q (q (w 0xbbc12782cd001a 0x5c407807f06b6 0x5e03c81131992 0x53438c89590275) (w 0xcac407807f0a52 0x6240be81830642 0x33241468079002e 0x77200bc8110226)) (q (w 0xb34089800d010a 0xbd4179823680f3 0x1f34049407f956a 0x24ac20c8c93183e) (w 0x241417582e312b2 0x20542988810810b 0xcb200bc01700f2 0x178438f88f312d2)))) (q (q (q (w 0x5c1278a15101e 0x1e60898cc9051a 0x2de40c8a410c39 0xbbc05b89590005) (w 0x33240c18479049e 0x13d41fe89a10226 0x246c23c807902e2 0x1bf438f88f30e42)) (q (w 0x285440785e10e52 0x33241468017049e 0x9640db40038226 0x1d7c0e182d680f3) (w 0x246c40c8aeb11f2 0x260450a85e10e42 0x93c14680170006 0x2001c1131992))) (q (q (w 0xe001881b00aa 0x203a05bc2291021 0x77409180b70596 0x77a05bc113001a) (w 0x16dc0fb82150122 0x3c626284c30c32 0x15642ab857f0261 0xcb411c862d0b6e)) (q (w 0x25940b8812b0296 0x281420480f10c92 0x1bf438f88f30e4e 0x44a07bc5e10e52) (w 0x2dc0ec808f132a 0x23c17780f6811f 0xa543af828d101e 0x76400b800d03ba))))))) (q (q (q (q (q (q (w 0x44c00183fb016e 0x63c16d8674811f 0x15540ef85b9080a 0x24f40e086910392) (w 0x2baa07bc61d0afe 0x3da07cc1131332 0x206407c875f0e36 0x2dc0ec800d03ba)) (q (w 0x1344089800307f6 0x44c44980b703b2 0x44c05b81d9132a 0xff41bc850a801b) (w 0x282c30985530c5a 0x3452482390492 0xfec05b81d9002e 0x332404781890006))) (q (q (w 0xbbc19840038226 0x5c04781890006 0xe0898cc9051a 0x3613f829b036d) (w 0x46a00bc27f0a95 0xbbc178832d175e 0x9241068a48811f 0x3de1e5841e816f)) (q (w 0x95c05e82790089 0x2f608886d5028a 0x2dc2ba83cb026d 0x2c2c5938c4e81f3) (w 0x2f5c5e6816b0a12 0xfc0c484430652 0x4c6148800281f7 0x9bc46e8359087d)))) (q (q (q (w 0x2ac44a78be7038e 0x20c37087430982 0x3cc07183690aa6 0x2d22041c135034a) (w 0x1b843a1894f04de 0x60c15380bc8277 0x10042bf81c8828b 0x3342dc85b5040e)) (q (w 0x3145a483650472 0x1d1c29b8973140a 0x4a44c380650e8a 0x3cc05e811b026a) (w 0x2bea05ec183007e 0x11ec09d80630422 0x4d41b481290972 0x18c15380bc80c7))) (q (q (w 0xa34446804f0ad6 0x4c40ec80830aa6 0x15c2031c0010006 0x28a041c18901f2) (w 0x2f60c486590c0a 0x18c221808301f6 0x192031c03f051a 0x18e0988063033a)) (q (w 0x10e421780c305a9 0x18c00040f988f6 0x3ee098819e80c7 0x3cc09a81a50bdd) (w 0xf1a09dc0e301ae 0x23cc3b68a6b0762 0x15ec2bf857d0732 0x17ec51b873d0e62))))) (q (q (q (q (w 0x52e26480e301e6 0xb6479896f0059 0x15f40e482f907c1 0xd8c0c787af0afe) (w 0xb43988aeb0316 0x4a40a584870912 0x2cc2016c0e301e6 0x1c0439885fd04ba)) (q (w 0x1c5420285b88317 0xb6c38181df031e 0x57c099851905b2 0x38c06b81290aa6) (w 0x13040e086910392 0x186421c418d81e6 0x29ec10380cd04ee 0x9740cd81a303be))) (q (q (w 0x7243488689031a 0x130450181c1038e 0x23cc44a896f14d6 0x4a42a980e30316) (w 0x63a0c5c0d701e6 0x2d409085490336 0x10140178207111a 0x35c07981290aa6)) (q (w 0x13ca0c6c13100c6 0x66609a81a503e6 0x57c17786cb04ed 0x48411b81990132) (w 0x68c4468569019a 0x35c094802f040e 0x640e386890392 0x63406f81c10c96)))) (q (q (q (w 0x18c0c5828d0392 0x4c407d81d90006 0x2924027802e8033 0x27f42da81350472) (w 0x15fc5018747140a 0x28f426040998aa6 0x81a090c3ff0afa 0x7d41348095812a)) (q (w 0x1a442dc823b0156 0x68c3438685031a 0x18244b98a0504ee 0x33c3a287470d36) (w 0x6417c84d114d6 0x4a42a980990242 0x18c0c580d701e6 0x4c407d81d90006))) (q (q (w 0x33c06680348033 0x12cc5ae81b6806b 0x1a5c01a84391516 0x2664ee8b3080c7) (w 0x36a055c70311f2 0x146206dc00903ca 0x1c14090c91b02a2 0x4820a8c7450e86)) (q (w 0x332414741218e06 0x82c0e9418b8006 0x63601f853d018a 0x57a029c24f00a5) (w 0x62c00c824f031a 0x3745a24199851a 0x17040c282810396 0x143c030816d082a)))))) (q (q (q (q (q (w 0x2cc0c48b9b0a12 0x93c50a8b0b016e 0x173c298806481bb 0x2a441b8418589f2) (w 0x1704062803b00ca 0x1b140c2850b07fa 0xb8443b811b00ae 0x62407180d70aee)) (q (w 0x285405b80dd1616 0x93c0c680530166 0x62c14680190332 0x2dc508802e816f) (w 0x27e205bc18b0032 0x38c2a9848d142e 0x6640c5801900a6 0xc14880b7026a))) (q (q (w 0x186c18e84ec8033 0x24bc53581c880a7 0xa2c30940b791e6 0x61612c806081bb) (w 0x292430982491415 0x8cc03e81488333 0x6160c2854a8293 0x8da00bc599002d)) (q (w 0x23cc5f283f31406 0x1ac11d8aaa833b 0x100c0c7833b0d26 0x1cc437a87131186) (w 0x124a035c4bf033a 0x1bea0cecb71144e 0x63c0ef855b0922 0x280c03681c90d2a)))) (q (q (q (w 0x23cc5f283f31186 0x13cc37b86f51236 0x12fc0ce840900d6 0x3cc06b812901be) (w 0x186c2be823680d7 0x186a036ca031562 0x6765018ab1097a 0x8a0d4c57f0979)) (q (w 0x9640df8009175e 0x1442a5827f04f2 0x1ac09a4023804a 0x4c407180030316) (w 0x57c099405183b2 0x38c2aa82d90336 0x77c17c809080d7 0x1cc44798a030c3a))) (q (q (w 0x1872048c5fd14f6 0x4ce501861b04f6 0x63c099815f02a1 0x1014035809105b6) (w 0x155406b812907fe 0x2cdc38b406b81c6 0x1ac45485b304ba 0x35c07980030aaa)) (q (w 0x1ae0ec813101c6 0xd22005c00b0a95 0x153408d808f03aa 0x14ac01182590376) (w 0x152c1468b8b005a 0x2c07180f30aaa 0x1ac2bd83a500ca 0x62c0ec80510312))))) (q (q (q (q (w 0x2e09880030032 0x15540918c3d0275 0x2c01780e301e6 0x2e09880650262) (w 0x1ad2016c13100c9 0x123c24582dd035a 0x6fc17f800880a3 0x8c01285d50b32)) (q (w 0xd3a012c2e318b2 0x59c63e406b83d2 0x96402281b707a6 0x184c16f89050ba6) (w 0x401280170846 0x13ac016800b0032 0xd141ef8ae88123 0x10b422a861b033a))) (q (q (w 0x1bd436b86b111e6 0x11ec31886f90dee 0x6943d441338972 0x13ac2bd805b0236) (w 0x4cc15082a700c2 0x4ee001813101ae 0x32940df82a50401 0x14443a1415183c2)) (q (w 0x2c6c2bd888b14d2 0x4c406b84090006 0x10d412f82ac835b 0x1d143a186d70d5a) (w 0x46c09d888a836b 0xa9c030801702a2 0xc06b81330542 0x6d209dc1310032)))) (q (q (q (w 0x6b40ea813b02be 0x5c0a8811b05e2 0xa8403084790032 0x4c406b8133054e) (w 0x4cc04880010006 0xb400580d70006 0x3ec0ec813101e6 0x6dc0b380da8123)) (q (w 0x5c12c816f008a 0xb7c2e9802f008b 0xba4482892b0262 0x62c00c819905c6) (w 0x1cc0b580f481b7 0x4665816f0012 0x142409b83bf081e 0xb8c17482eb051a))) (q (q (w 0x6240cc892b120a 0xf1207ac18b0032 0x10c209bc0731582 0x2c6c057857b05ee) (w 0xcd409b81eb015a 0xb0403d816d02d6 0x47c1e983f10742 0xba417588e709f2)) (q (w 0x664495890505c6 0x1ee32c85d30312 0x15ec0ea874b0c45 0x142c1df811d0a9e) (w 0xa34000815f00f6 0x241400182f1059a 0x3d426481891256 0x664171811b01b6)))))))) (q (q (q (q (q (q (w 0x764098818b0032 0x1ec035800080f7 0x4d40cc890505c6 0x2c07d802d0122) (w 0x1ae09880190316 0x24ac45684171209 0xadc0e7407b8332 0x4048c1ff0a9e)) (q (w 0xb8c01f828d0a6e 0x1ac03d87d10c26 0x73a056c18b0032 0x5bc04e80730d4a) (w 0x17401f81ff0a9e 0x430982e300be 0x1f4402f828d015a 0x1ac0c5801900f6))) (q (q (w 0x24665800080e7 0x1f44206807302fa 0x62c00c806b00f6 0x4169825880e7) (w 0xd5421b86e10d62 0xb429b8391034a 0x4d401f83d30732 0x640c5806b00f6)) (q (w 0xba039c0730262 0xfc14685370122 0x194098818b0032 0x1ac09880730782) (w 0x6430982e300be 0x46c178897680e7 0xcc408282e303b2 0x2bc54a81690412)))) (q (q (q (w 0xd5400488b702fa 0x12c41c884ad034a 0xf241e6802d0a6e 0xc146807308f2) (w 0x1ac03d8135007e 0xb6098818b0032 0x2a5406182110f01 0x4d415981830282)) (q (w 0xdc164407388f2 0x12c400b85410012 0x54201bc03f0a6e 0xdc03240918fba) (w 0x4c41468001041e 0x62c00c806b00f6 0xa9c0308249120a 0x1ec1468073005a))) (q (q (w 0x4c40c5801900d6 0x4c40cf81d9005a 0x6401689050c26 0x17fc4be806c8003) (w 0x10bc596825f1456 0x37c001848d007a 0x407180f30316 0x8a016c131026a)) (q (w 0x1943d4811b0296 0x28dc398857b11e6 0x38c00180190bf6 0x3cc2aa81310002) (w 0x8e098800101c6 0x5ac011847902fd 0x624221832917ae 0x1ac01f828d005a))))) (q (q (q (q (w 0x49408340238316 0x145432a89db04d2 0x1cc421982070346 0x1cdc304869b0dae) (w 0x71c34486770bf6 0x30c50180af0392 0x110c19488f3158a 0x132426784d10312)) (q (w 0x15542fd81a50e62 0x4a40c58003051a 0x407180f300d6 0x1422001c0230262) (w 0x1ac0d281890886 0x8c25981310316 0x4c4017800308f2 0x136c20b86668007))) (q (q (w 0x28c5eb81410576 0xfc0c48443158a 0x1bdc03340238246 0x1b4c47c86d712de) (w 0x5c437080f8805b 0x97c2ff8a2b1236 0x37c0d2802d0eb6 0x38c24180f30252)) (q (w 0x34c01181350246 0x62c03581310006 0x2ca000c001051a 0xf40ab4003810a) (w 0x4e40a680648047 0x600081310032 0x11200cc27f036d 0x174063888d05c6)))) (q (q (q (w 0x69c06c402d80be 0xd5c2638436806f 0x1c7c4b78387107a 0x95c08c403d8bd2) (w 0x17605a8206808b 0xa4a00ac0150b01 0x44436a405f91a6 0x2eac030804500cf)) (q (w 0xa2c02f825904f2 0x79c1878572808b 0x11414f829b0012 0x61202fc05b04a2) (w 0x33c512406b911a 0x174c182406d89a2 0x6cc15882590a86 0x166c2cc8009022e))) (q (q (w 0x1cc02d804480e7 0x2541b740458516 0x256405875f010b 0xb1407e839b08b5) (w 0x1a41b7409d9156 0x2742a5839908b6 0x17c05082510626 0x21440e405f85de)) (q (w 0x1af404a805f0ec6 0x15f430c81a90cee 0x25bc39086b10af6 0x2202fc5e10e3e) (w 0x16640398095853e 0x25bc04240738b36 0x154413c81bc810b 0xb9c08881e70c9a)))))) (q (q (w 0xa6c02d806b0012 0xa2c0228073053e 0x16e14d8008808b 0xac2035c4c911e9) (w 0x1ce1458117053e 0x444326805b0561 0x1cc14589590c0e 0x2caa02dcb930ba6)) (w 0x2d40244073890a 0x1e61508078813b 0x1ac4217806908ad 0x6991f2)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491001),(1,628950013407407862304281460889),(2,16443195450),(3,132506654793886),(4,13825851550),(5,1135039060915961913),(6,8670983145520021233754),(7,14316384837781590081540),(8,106390158144079773429211160),(9,26105520132),(10,504464186395705374),(11,1062978720179544154),(12,8670969634721139122266),(13,5100634133),(14,4630814741),(15,37936104177682),(16,10403119255),(17,38388006895682649638494232),(18,76473266012301006999085146),(19,57495804711092807362793913435581284373),(20,132506923622526),(21,15237582613717503426564),(22,626471413024409078596399374426),(23,1917048),(24,132506252181657),(25,132507124900041),(26,540474839929307159),(27,101167352012952),(28,1085491218744918169),(30,76774168788156119840841784),(32,13423018121),(33,22818037837),(34,9335110974218159218778),(35,1697926885017354271),(36,12101482989454908129298),(38,307038147393944822736010575876),(39,139104127639741),(40,37480279495272108411682820),(41,63477776803668652438138525744672522332),(42,17114734827),(43,27985420347),(44,14094708658021329199135),(45,76473450488745642599792730),(46,26373955588),(47,23112615284143093247219772187602074220014978056222),(48,13691617436),(49,3813754137409980689687572319094617509611364398),(50,1884280),(51,8670816494188712140890),(52,126040921081871612265316382),(53,4686017980308876886071),(54,572023676888080415),(55,22951747615),(56,563009331009093652),(57,22817759261),(58,1058457525413044379),(59,8302025739449146998943),(60,9335110969269350408282),(61,1139540463197954201),(63,945824577578204336759249272856),(64,10201530392),(65,8855504637150233297049),(66,15238780586064408551428),(67,132507124990153),(68,8560329685631352832136),(69,139104396075239),(70,104465954168995),(71,505135153110111984814062559287),(72,584378731088981566935954440282),(73,76473450484242045321576608),(74,1013432525530710106),(75,9408942982658631598263),(76,13135613063733034123321),(77,127006345191574),(78,12101482989454908129301),(79,8117513259417175564378),(80,12617996327668091830302),(82,139100771778743),(83,6652937395701038896931659764170756),(84,15704498285),(85,1878060423140900921),(88,4464621032525229400068),(89,132506252198041),(91,1860202158906335278),(94,5132036484335187797580276869308552),(95,9408879932266063003831),(96,14564262040),(98,1044936280432279688),(99,9335151508813493272732),(100,132506655121615),(104,11437553315291949621286),(105,17046683768),(106,1531393204338229268),(107,13422755912),(110,1139540463197847642),(112,207266465685601),(113,16912449656),(114,124835685727983674243743790),(115,139104395993289),(116,139104396075128),(117,1139515171880190122),(118,2064629),(119,1148557008972808379),(120,945897415875417030719812796479),(121,16107110512),(123,1080994216724250824),(127,423388397315776541),(128,1932094271880609811),(129,1058459174680486046),(130,17114652894),(133,87421711769690),(134,127007083389107),(135,134705745551543),(136,102814874558554),(137,12214796342),(138,8389599291),(139,102815008776282),(141,12483231802),(144,1878069771338547257),(145,2089050),(147,140200014921903),(148,983045),(150,140203907703009),(153,4685981954812540428343),(154,15033368672),(158,130306960507064),(161,94911081208764017685118999),(162,76473228907119483609620570),(163,72846340934462485942624432),(164,8892393620047146696857),(166,132507124990183),(167,13909390029261569122360),(168,584378731088990583481997566042),(169,972888032712843417),(172,206725233164414),(173,106390158108049877704122460),(174,7010591510958326423711),(175,13422755909),(177,140203907670203),(178,1135039062526607418),(185,58488323967010291819058233144317779972),(186,1585320401456832537),(187,58492968678424516077076338711212523524),(188,129208120058014),(189,15435612182),(198,8892398107152958750873),(199,1769956437951479812),(200,131948912320607),(201,6862751811351320395796),(202,103915862737067),(203,1144052859925168254),(204,1139540463197847705),(206,118488824206725254811992119),(209,19730382887),(210,15033368671),(212,1765480880501809182),(213,7600882812218638581896),(216,38388006895672204278022148),(219,999920077649821786),(220,115463853326531619587547183),(222,13020651699),(223,13825990843),(224,213860246470686),(226,9335137998565172584635),(227,217708537167902),(228,215509513912350),(230,572019281593327689),(232,14094321378694710280251),(235,72846340934455336969306265),(246,26105495556),(248,26642366468),(254,1490949),(257,130857655943341),(259,26373931012),(260,123160269275287),(265,13909889977201738915931),(268,1540359725622476855),(269,208915598811213),(270,1396146674501804054),(271,14094456486682390388790),(272,210015244501039),(273,581901641235950890175106957470),(274,15503794359),(276,17114652897),(277,12282380463),(278,25234997372),(282,14094708658025691275311),(287,1765480878152605755),(288,229254348898360),(290,572023680512254008),(293,17114685665),(294,8892344074404334141530),(297,9408897950512863371450),(298,6896259449184940089030324210794500),(299,14161297498),(300,129206375243866),(301,139104060407869),(309,132507192090782),(313,1396146674501689375),(314,299610808836131983652617961476),(316,129206240960602),(318,17114603679),(319,129206509461594),(321,124826276852660026001285150),(323,2804125800877313458180),(324,123709890592858),(325,139103322218586),(334,7969898763983680381076),(335,123710024704090),(336,139103053652058),(339,139103053258842),(340,188022595706911),(343,1540357528612962398),(344,999920077649428570),(346,117278939093348055045603332),(348,6937351630244885076496777960718340),(350,8892402629447505420493),(351,567514581178892318),(353,1747458785141817348),(360,2877975834164675854366),(367,139104597409882),(370,9335110951675620638893),(377,1720444884227678255),(378,1720444883153936415),(381,140203504967863),(385,139103053381722),(390,72241878047170969931948168),(395,140203504623791),(401,127008559980710),(403,128657893875807),(404,123708548259990),(413,22971214034791723016847364),(414,544988887400153092),(415,8707921664714904912044),(416,127248224205002001514692663),(421,68727597539384),(422,18991955972),(423,13423386818),(424,13691822274),(428,179225630408775),(431,169328549068819),(434,188022998360095),(439,8120770580),(446,208922913775708),(449,103366375366816),(450,1139533863577862319),(451,4686017992405652463672),(452,12618410716013783662650),(457,15503679671),(477,140200350507184),(488,8120475668),(492,1657386792527847503),(494,337809559236263940),(503,14094708658025691275295),(505,227057674412063),(529,1080987069898670280),(532,169331032367160),(541,1085496718316322982),(550,1013414382045364377),(553,123159329726664),(556,8389599261),(558,51683221094468),(562,1085498367852478637),(600,1044962119492427912),(603,12987016787981905911887),(608,210015244656719),(618,13825990839),(620,140202833535153),(626,210029673177119),(655,1080987064260730976),(709,855784545655709849),(712,132506923622583),(723,1044945626281050265),(724,8855513644349823647967),(762,138551887888453),(772,3449143),(791,12282355862),(793,169328549068825),(803,23019331640),(804,4464621025928227291209),(812,139104597401825),(820,3137883),(822,127007083397303),(823,50581561868308),(827,3219739),(832,16175128751),(836,3252519),(837,15436284025),(843,188025011822665),(844,3416373),(845,3449141),(846,196266852548644),(854,3416379),(856,3416411),(861,1891581668994015287),(867,3449161),(868,3481929),(875,3449173),(877,37387422334996),(881,8120729629),(894,3514721),(897,3416421),(898,3449189),(913,572023679236948024),(919,131407411994782),(921,563016481123041336),(935,139100771770522),(936,26642595879),(937,1013431976714698909),(941,186925366075412),(952,68726725238804),(960,188022998654998),(974,572023679639576631),(980,1720444882952609847),(988,8781708636061336715426),(1008,1080966173539803194),(1091,122608902586519),(1092,123158724870213),(1093,1720444884026351671),(1094,139104127639708),(1098,3383607),(1102,123160269275327),(1111,8120746006),(1116,4464621025928227135520),(1119,140202833535150),(1120,123155503644693),(1130,100617260621977),(1131,1387177408666730532),(1134,3252551),(1138,20669988869),(1145,3383679),(1146,4686017981958144327735),(1148,3416405),(1149,8120926276),(1150,66526627954708),(1151,208915598770267),(1154,16980213949),(1155,27918278712),(1156,66526628053048),(1157,227065191194718),(1159,9335151512109880639664),(1161,1720444883154198590),(1163,2785285),(1165,3416445),(1168,140203907670206),(1170,103372529604027306975887472),(1175,27717001295),(1177,8120729625),(1180,140203773485214),(1186,210015244394575),(1191,210015244525630),(1196,139104396091548),(1198,17114710175),(1200,72846562326918766200946864),(1207,3383639),(1209,3449175),(1218,8120664089),(1219,1720444883153936439),(1221,1585320401323122720),(1222,945879890288338208386951086135),(1226,69827109306430),(1227,3407993),(1230,8120729620),(1235,17114579127),(1239,139104597278877),(1244,104465887019174),(1247,1044962119425327240),(1250,1663173),(1256,22817767449),(1260,25233924121),(1264,66526762287160),(1265,130857387499718),(1266,127006345191602),(1268,8120926281),(1269,22817570841),(1270,1585455091832971296),(1281,1720444884227645487),(1282,3481969),(1285,139103322218668),(1288,132507057873052),(1292,193520556793936),(1303,1544768760807088150),(1304,51683220971545),(1305,188022797033497),(1311,563016481458847800),(1314,22952468574),(1316,123707676033177),(1335,1657393389933281360),(1336,134154512982199),(1342,1085498367852257482),(1343,8892402627797768020144),(1347,1058450378654703779),(1348,572023680512303195),(1349,188025011920918),(1354,7416419867933875028116),(1356,25502392349),(1359,1396146674501820463),(1360,900829338626359447),(1364,188025011920966),(1368,1720444883153903647),(1369,1396176911138742319),(1370,1720444884227989583),(1375,7010609527555859161247),(1393,139104597401820),(1397,25502392365),(1400,22817808461),(1405,1032545359389986467116031819780),(1415,11437553315291949621270),(1416,186923487027225),(1424,22817759309),(1428,169328750559261),(1430,22817808413),(1433,231451224637476),(1438,66526627954707),(1441,22817611796),(1442,12684927138),(1444,188025011970070),(1450,22817767443),(1461,17114652847),(1463,11437553315291949621273),(1466,208915598811195),(1467,824257148703932567),(1470,14094366416893698367582),(1475,14094852882615577092168),(1477,13624737991),(1479,22817611801),(1480,22818824212),(1481,1139544862318403771),(1483,69826572312649),(1499,279256166004350995),(1500,562987340776529945),(1503,423372453591834649),(1507,1067421839284207672),(1518,1139543212849717450),(1538,27985420380),(1541,544988887333142548),(1547,109963645591610),(1550,139651399532613),(1553,139104060408012),(1555,12102253106640456286232),(1556,127005875388566),(1566,140203505017057),(1574,1008908579635978298),(1586,126458870620255),(1587,1144052858850607199),(1590,1085495068377850032),(1591,129758144225455),(1592,1720501516526149694),(1609,1144028117624897718),(1634,14094348400292474372155)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2195386 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x12e438f80470505 0x1a2056c47b0147 0x33e47c8b55069a 0x36600d83d104cd) (w 0x13ba06dcab3057d 0x7c207ac4bb04e6 0x280c07cc1c7016a 0x20d4036869706de)) (q (w 0x1c7c4b788f31026 0x443181fd0bce 0xb3c13140fb90d2 0x13441380fd8336) (w 0x1dec27585f9008a 0x81c0dc81c8809b 0x12402684c90552 0x10c44f5812f016a))) (q (q (w 0x20dc1a38697085a 0x1a6447c877b102a 0x23cc39386c90e42 0x179c38f896f112a) (w 0x2e2c0db404d8002 0x41e47a898d0966 0x7f402ec05d06dd 0x13945cb81c90233)) (q (w 0x1417981071016 0x25bc44a88f3008a 0x174c00085e70e3e 0x1324015411d8cb2) (w 0x4960668a8a823f 0x724098c96f040e 0x22544798a0300b2 0x17a09bc5e70e3e)))) (q (q (q (w 0x87c39184e50afe 0x179c38f896f11e6 0xf40fe82ab026e 0x4640d4403d8002) (w 0x1ac405821f09ca 0x179c38f88f312de 0x47401e80050002 0xf607d8659009a)) (q (w 0x124026c1ed0569 0x27ac097805f816a 0x307441e842d0862 0x1b2401e878710de) (w 0x1c84393870311f2 0x200201ec0010bce 0x2c3c5b780c30652 0x1ae2f3871f112a))) (q (q (w 0xac4611810b1119 0x209a07dc29f00f2 0x146208cc04500d6 0x2bec2a9819b0852) (w 0xaa409286130572 0x25bc17180731642 0x1c0c47c8699112a 0x1ac390871f000a)) (q (w 0x19643bd83690bce 0x2232035c4c910c6 0xc0430982c50212 0x1ac08c410985c6) (w 0x4437881510c6 0x334457406b807a 0x71c46e81f106b2 0x130408cc06d1406))))) (q (q (q (q (w 0x7f42f2871f11e6 0xda443488130002 0x81a08ec06b007a 0x222c58781a9019a) (w 0x1c7c479889500b2 0xf441af41258bca 0x13940e48207016a 0x14179892f025f)) (q (w 0x1a640fe8659008a 0x1c7c4b788f30e42 0x47a09bc0010bca 0x47e2f2871f00da) (w 0x2aa42bd835513c5 0x7f409b811f043e 0x179438f896f11e6 0x474035803d0002))) (q (q (w 0x19642e980fa823f 0x9a09bc17901f7 0x33c33c86cf098e 0x1464167842b03e2) (w 0x1564131826706be 0x1a6438182b90336 0x1cc59088950d62 0x25bc154872111f2)) (q (w 0x4dc09cc5e70e3e 0x47408f87871036 0xf6000803d00d6 0x242405d80b5003d) (w 0x11e450581ef11fa 0x17a00fc001007a 0x27a41b789eb0dc6 0xf61128835068e)))) (q (q (q (w 0x88c26a88870031 0x6bc61489e50456 0x3ec2e985d5052e 0x245c01e40198cb2) (w 0x1b2439088f90e06 0x7c43185e10e4e 0x661458018807b 0x30a202fc01f007a)) (q (w 0x30a2035c6590baa 0x1c7c4b78a8b0186 0x136080804c823b 0x406285847908b9) (w 0x19642ea811d0bc1 0xf600f805f007a 0x20b460e80c30099 0xa5c1c9866d1852))) (q (q (w 0x82026c7030f0e 0x1d3c052806b0532 0x2ca4590804c8043 0x1ca447c86990032) (w 0x19642ea85e70e42 0x80c5054019905a 0xfd41f48b8b0a16 0x13540c4872f0446)) (q (w 0x19b44f28807060e 0x641468295035e 0x21a432c85d50042 0x6600f803d10de) (w 0x17405b401f90b2 0x24bc4088a030232 0x1dcc38f802191e6 0xf642d80010bce)))))) (q (q (q (q (q (w 0x32026c2970149 0x3632c85d30516 0x25bc34c84c1025d 0x23cc17987210ee6) (w 0x28202ec5e10e3e 0x3405a84c906de 0x23540e48009040e 0x8ac3fe892f09ca)) (q (w 0x1dcc4b7805d052a 0x178438f88f305e6 0x1754026800510b6 0x7c00c803d0cb2) (w 0xd7a00cc01910c2 0x70410382b50a2a 0x7e416e401f8392 0x17e405a835f04ca))) (q (q (w 0x4e00982b4807b 0x342026c34706de 0x424081405d8346 0x4e009843080bf) (w 0xb940758a0b00bd 0x17e32c85d5037e 0xfc03d80bd0105 0xc9c5be406b8546)) (q (w 0x2c44444893280f7 0x1fec0e687f68107 0x1c8447c80831002 0x23045a140838bc2) (w 0x178439088f91062 0x6f40df80ea814b 0x27c13c827f0a8e 0x2de1718615018e)))) (q (q (q (w 0x223403081e10121 0x95a048c2a70542 0xb8c05b80c700ce 0x27c13f800880cf) (w 0x174c44683850212 0x19e04880670baa 0xb8c04fc0910c26 0x1fcc5c7880a816f)) (q (w 0x203c0928820817b 0x1ea41c440c790a2 0x71a081c96f11e6 0xbcc06880590ea2) (w 0x2f40818c4d07b2 0x40e000889511e6 0x9641e9833f069d 0x185448282e9005a))) (q (q (w 0x1fcc05889d0805b 0xb42e98005020e 0x40c2a980170846 0x1c9c502872111f2) (w 0x7f4000889511e6 0x25bc4928083016e 0xb600c85e10e3e 0x744662861918e1)) (q (w 0x23cc0168ae3000a 0x178438f8083016e 0x31341c440058032 0x7440ad80c6805b) (w 0x40c0028479005a 0x7f404180b7124a 0x281439088f90002 0x1c7c4b788f30e4e))))) (q (q (q (q (w 0x642f087290dfa 0x12fc5198010800b 0x25bc49288351026 0x213c39486fd0e3e) (w 0x1600c80050bc2 0x2304041c3d10c65 0x6a2058c0010ff6 0x28c034861b0cee)) (q (w 0x2c423d84b9008e 0x1c7c47987210d32 0xb8c04f80010bca 0x2e1a023c0190556) (w 0x179438f896f11e6 0x2ad40e388dd0002 0x249401682f305ea 0x141b48047018e))) (q (q (w 0x1c7c4b788f303fa 0x1600c80010bca 0x5d40fc805102e5 0x1ffc0dc89850c66) (w 0x7f400085f91026 0xaac42784bf10c6 0x225447987210d32 0x179439486fd0e3e)) (q (w 0x1ec00280190002 0x179438f88f3000a 0x1a2002c0190002 0x11ec558819d0cee) (w 0x2c84039801e805b 0x1a6447c8703099a 0x23cc1f78a030e42 0x7e2f1871f112a)))) (q (q (q (w 0x11e3b781310e3d 0x24403380250041 0xfbc26081c9008e 0x23cc501876f112a) (w 0x8600c85e30e3e 0x23cc39084b90059 0x2dc15580210e3e 0x1e02010c0190bc6)) (q (w 0x884168804782aa 0x8440784b91226 0x1c7c479896f070e 0x6405b82ab0bc6) (w 0xf410340218002 0xf634c88f9165a 0x182028c2e30289 0x9400b82a102a2))) (q (q (w 0x1acc01e4025911a 0x280c55881c10392 0x239438f88f3156a 0x213c2f187210d32) (w 0x440980190556 0x8d400a40218042 0x23cc44a83f3125e 0x205412285e50e3e)) (q (w 0x9442d40158002 0x84002801500a2 0xf2002c02110c6 0x71c359868900ba) (w 0x280c02c81c10392 0x1c7c44a88f3156a 0x178c390869911ca 0x1c8434c88e5018e))))))) (q (q (q (q (q (q (w 0x6400280010bc6 0x2ad407e8274802b 0x5440482f305ea 0x23cc34c88e5018e) (w 0x42f187210e3e 0x209a00ac019000a 0x5440a88510f3a 0x2132002c019000a)) (q (w 0x1ee200ac0a50cda 0x14ac04d8b8b1542 0x186c30f857b05de 0xdc3368393035e) (w 0x2672010c4bf052e 0x1ff405c89d10852 0x1c8447c80210d32 0x962f0871f11e6))) (q (q (w 0x2e44c282cf04a9 0x9400a40379652 0x9600c8005052e 0x8401282950ff9) (w 0x1c7c14b801511e6 0x5600c80050bc2 0x1842a583f900f1 0x44412b8009111a)) (q (w 0xdc3ff4021822e 0x1c8434c88f911ca 0x23cc17a8ab505e6 0x1ffa012c5e10e3e) (w 0xe4c4128025052a 0x54002884f10b2 0x1d401040158032 0x2a1c17280eb03ce)))) (q (q (q (w 0xb8c17e874f04a2 0x1b8c04e80128043 0x20c4444836f13d2 0x1c0c3b780df0cda) (w 0x1c9c364872111f2 0x6414c884d0bc2 0x11a012c015000a 0x265438f82d112de)) (q (w 0x12e42f0857f0afa 0x9b415580211512 0x4403780a08043 0x37c62689950442) (w 0x2ad439486fd12de 0x842f0871f11e6 0x640028015004a 0xbbc522809a8043))) (q (q (w 0x4405040378c3e 0xbcc17a8ab5097e 0x1ca4479896f0dfa 0x8406f85e10e3e) (w 0x2092008c015004a 0x4442c40218726 0x8600880050042 0x22e4324812b00fd)) (q (w 0x43441a840901e2 0x1c9c50282ef13ca 0x253c2f0871f11e6 0x37c2f0871f11e6) (w 0x54002802110b2 0x20da008c0250022 0x1c8447c866d171e 0xa5c008880113b2))))) (q (q (q (q (w 0x56008885b000a 0x1c7c4978085047d 0x209c41b85e1132a 0xa643bd83930cda) (w 0x64428819110b6 0x160088005002a 0x20a008cc1d1265 0x1c8434c80010172)) (q (w 0x56002880702b2 0x206c00087870271 0x132010c00510de 0x145c4ce402595e2) (w 0x7bc143403d84ce 0x11e11c8a9f018a 0x28140a780db0b69 0x14638f88950e4e))) (q (q (w 0x70454a80c30439 0x244f680af02fa 0xb0c00b833b007a 0x11c02885530ab2) (w 0x2bc443085370962 0x9441e803f06ca 0xa8c05b882d1652 0x206c00088570f0e)) (q (w 0x1c8434c88f90e06 0x1bf438f896f112a 0x37c43781590e52 0x6400280150042) (w 0x218200ac00510d2 0xa5c00880178cda 0x460028807002a 0x9200bc0171079)))) (q (q (q (w 0x23e43818787165a 0xa6400b85e10e42 0x6442b80150022 0x4e2002c00510de) (w 0x22008c80f0ede 0x165c077895d04a6 0x560828b6b0452 0x1ca437e84091431)) (q (w 0x5e00088350bca 0x1c7c4b782130431 0x14dc00885e51026 0x12cc0088015002e) (w 0x140918229020a 0xb3c41140118002 0x2cb407a898b0676 0x904408847b1622))) (q (q (w 0x3bc47c847b1642 0x1dcc42c80010246 0x1c7c44a87290dfa 0x213400085e30e42) (w 0x92c42c4017800a 0x460088005002e 0x14008801510c5 0x269a008c01110b6)) (q (w 0x241200bc297017e 0xcc40ca854f0786 0x8240b0813d050a 0xfe418b893915c6) (w 0xc2404b89a70c52 0x18a400b85a9052e 0x2dda00bc9a70612 0x9f4093862f089a)))))) (q (q (q (q (q (w 0xc2400b88bf09b2 0x4a002c0050022 0x1c0c47c8af1165a 0x24c08589588023) (w 0x660c0828b0562 0xb8c010c1bf0665 0x256418189ae804b 0x96a01ec2df0ade)) (q (w 0x1ff405c82651722 0x11e34c88f90002 0x1460c083070669 0x9ac00484150b99) (w 0x93c14b822b00a2 0x19e32c85d50ac6 0x1a660e8933100d 0x46a037ca891099))) (q (q (w 0x25bc5b78a8b008a 0x57c4f586d3112a 0xbc065822901a6 0x3ea022c0050102) (w 0x2efc47c84c91722 0x46c5b782f10d46 0x2e40bc807d00be 0x44c000822901a6)) (q (w 0x4022802f0102 0x1a72022c0050226 0x7b400d82b50336 0x24145db86db0762) (w 0x1dc18d4075859a 0x90c64980f70c0a 0x1d452483310332 0x3cc08d82f101fe)))) (q (q (q (w 0xa8c0c481130252 0x1d600280d30992 0x15fc0318035145d 0x18141a087450c46) (w 0xf542cc82ef0ad2 0xb8c02f83310332 0x44c00080f300ea 0x19642e982a30312)) (q (w 0x8a406984c901ae 0x13c6374035800a 0x241218337066a 0xd4145800d01f6) (w 0xa8c0c4800502be 0xd6002802f008a 0x11401a844300d5 0x25bc545800c806b))) (q (q (w 0x30a436984d50186 0x57c2ea89eb1372 0x6bc11480d30cb2 0x1401a802f0102) (w 0xfa42648100808b 0x88c006832306aa 0x17544dc88d509aa 0x8a4069865902be)) (q (w 0xbc0c481af052e 0x8940028035008a 0x1aec08d400d806a 0x4cc5a480b712e6) (w 0xd6002813501e6 0x35c08980810196 0x3400a800501a6 0x1b1c3258c26808b))))) (q (q (q (q (w 0x46c4c3874503da 0xd409980cd016e 0x35c204812902be 0x37c002813501e6) (w 0x3400a80d3008a 0x1401780050226 0x46c01680b6806b 0x1b844b98745130e)) (q (w 0x140d2813501e6 0x1154334819c805b 0x3cc23d83dd040e 0x50a022c0050252) (w 0x34433c805d042e 0x182435681f10d0e 0xbc43a28743040e 0x11405b811b130e))) (q (q (w 0x2d2421b80cd0002 0x69409a8129005a 0x34c01a83690226 0xbc0068015000a) (w 0x1d0c01b4015800a 0x3cc0af80110dc2 0x34c0d281350252 0xa5c3368005002e)) (q (w 0x14032800d002a 0x361788bbe800b 0xe0c480030061 0x4600280e9005d) (w 0x14033859100dd 0x114c5ee40158022 0x158c12785cd010e 0x17540ae401780ce)))) (q (q (q (w 0x5418382df066a 0x158c00b857b04d6 0x560028297049e 0x24142b68c6d0c19) (w 0x93c298810f121e 0x5442c8017852e 0x2b405b4015800a 0x319447a85e51046)) (q (w 0x1404585af109a 0x1c840018046805b 0x4408802d0bce 0x185c00285630116) (w 0x1482016c0150022 0x17941aa871f1216 0x442784bf13c2 0x5401688590a62))) (q (q (w 0x2201ac0050022 0xb8c01281bf157e 0x2414f8018804b 0x21642988681028e) (w 0xa2c01e85d30182 0xd400180e7049e 0xb40028617002a 0x204c00687fe8033)) (q (w 0x540018001104a 0xb400280350c2e 0x372006c0190992 0x2e4c2ea82e300b6) (w 0x432382ae8033 0x18140a3402d8992 0x14c434081c5004a 0xb45c985d5049e)))))))) (q (q (q (q (q (q (w 0xc00680c10032 0x4400a803501ce 0x2182006c0050c2e 0x21a4008c0550052) (w 0x227200ac005001a 0x216408289210192 0x140068011002a 0x5c03388588023)) (q (w 0x1a200ac0050022 0x39c074812d0006 0x21a411488588007 0x14008800d0006) (w 0x14c44df4003802a 0x1440034005849e 0x219a006c24f052e 0x2e406a40118006))) (q (q (w 0x1794390869911f2 0x1c8448d837d0ffe 0x5600880010bca 0xc1b780331075) (w 0x5e00188050172 0x61c3a9824d0129 0x119412380610512 0x14bc20d8a7f057a)) (q (w 0xfbc15c40198b0a 0x154c2fd80bd092a 0x16143ad8019029a 0x225447988f903fa) (w 0x2bac54c871f12de 0x42f287211236 0xd2c03682b88033 0x2e400c40258fe6)))) (q (q (q (w 0x25bc54c8aeb004a 0x1c8438f891b112a 0x400b81fd0bca 0xa400680150b0a) (w 0x8200ac00d002a 0x2ee408d401785c2 0x57c20a8187002e 0x53401985cf1422)) (q (w 0xbc2c2824f0a62 0x5407180810226 0x200ac003001a 0xb34018400d801a) (w 0x4400a80a90e66 0x29f41a84017801a 0xe41cb835d138a 0x14bc221841b007e))) (q (q (w 0x5c00cc585002a 0x98c0fd85188043 0x2d4024801b0336 0x23e434c86c90862) (w 0x242439087270e06 0x8441d85f50bca 0xc006801501be 0x5341668bc68043)) (q (w 0x5c2c280150062 0x2092006c021001a 0xba00bc90700ae 0x6600c8021801a) (w 0xdc40d083550875 0x15c35186c504e2 0x2241fe811b0076 0x75c04785cf037e))))) (q (q (q (q (w 0xa8c0598031057a 0x16140718189049e 0x408980030a62 0x6406b815f0b22) (w 0x3406980150042 0x6602a802e802b 0x217a006c00d002a 0x3434540158006)) (q (w 0xfc18680328043 0x34221841b0a7a 0x7b400740218042 0x1c8424a80b51236) (w 0x178422c89e906de 0x3e00a87731066 0x19ba010c00d0042 0x9616d84970176))) (q (q (w 0xa612782a30319 0x36010800d00c9 0xc41583931031 0xb602180d88043) (w 0x23cc633822101c9 0x21d42f2871f12de 0xc600683690006 0xc4016caeb0059)) (q (w 0x1c8447c891b0d32 0x5c00840318bca 0x5e018805502c6 0x246c34c802d0029) (w 0xc62f2872111f2 0x1d0c0294017802e 0x31940148c050dee 0x1234127853d0ffa)))) (q (q (q (w 0x414a8225109a 0x544308017001a 0xce00b8001044a 0x2345a285a70ffd) (w 0xcc02a83090776 0xa3414a853d049e 0x4200bc0170002 0x319c01540118b22)) (q (w 0x21d44798ab10f06 0x2064015c00310aa 0x342f2871f0022 0x246c01640118006) (w 0x179439088f90d32 0x460188011005b 0x25842e783eb0c4d 0x2164298858d049e))) (q (q (w 0x3400b801100aa 0x1c183858a8023 0x3c0028041035e 0x160088001002e) (w 0x1e11280290291 0x4d424681a51461 0x204008c00301c6 0x1941128113000e)) (q (w 0x6c2003c005001a 0x35c071812904da 0x5e00180d3026a 0x4d424680110045) (w 0x5c089800301c6 0x14069800702be 0x160028019001a 0x95a003c2250001)))))) (q (q (q (q (q (w 0x3617e8a71150e 0x21d440c892f0231 0x245c38f88f310da 0xb4001872111f2) (w 0x142f28369044a 0x70421482b48023 0x8d41f788f5019e 0x21d440c801f070e)) (q (w 0x23cc34c870310da 0x1cc590871f112a 0x179439088f9122e 0x1c00840178006) (w 0x139417980f8800f 0x21d40108431125e 0x23e401685f510da 0x239438f896f11e6))) (q (q (w 0x142f187210d32 0x7e13680198006 0x1b8c053804b0099 0x20ec2fa886d002e) (w 0x239439386c9005a 0x178c39087030d32 0x13ac00f8003000a 0x156400d4017800e)) (q (w 0x21b4055836f0aae 0x1784390883b0bea 0x305c090401f8006 0x1c8400f80570fc2) (w 0x5c00583930bc2 0x1e0018007000a 0x6ac030813f0705 0xe3c20884170012)))) (q (q (q (w 0x5ec4ce83550686 0xfc14e80c3015e 0x110c0c481530652 0x1c00082950ffa) (w 0x3a004c0070062 0x8a4003c009000e 0x120c51f885a8013 0x2400380150246)) (q (w 0xbec42c400b800a 0x1c004800b0002 0x440158018800f 0xc003822d0e3e) (w 0x19e436780268013 0x7413181f1059e 0x12dc59e88fb067a 0x11ec60580731642))) (q (q (w 0x2e358869911f2 0x1e0c00581230011 0x1bf4390885510da 0x14003822d0e52) (w 0x89400f40098006 0x2600280090002 0x4540b2400b805a 0x2400580010726)) (q (w 0x260018005000e 0x1782005c00310be 0xc426819701c2 0x17ec19e851e801f) (w 0x265c48d877315d6 0x2c00781230906 0x1e0028009000e 0x4a004c00d005d))))) (q (q (q (q (w 0x1c0c34c88f90852 0x86c2aa85fb1532 0x1407981291236 0x2e001800701c6) (w 0x7459982d90035 0x1cdc36b8043085a 0x3624188ff0ee2 0x17f408d82cd0011)) (q (w 0xc071855516ea 0x1c400e80128013 0x1b5c382855511ae 0x3e24b84950d36) (w 0x235c007801d0859 0x1a6c1c9811b0326 0x4a400487370dae 0xc0718555001a))) (q (q (w 0x6a44a28a6e801b 0x86c0c7400f8392 0x66c599401195d6 0x10c0c7401385b2) (w 0x4439b86d70026 0x1645018025001e 0x38c094800d0226 0x1c543a1800301a6)) (q (w 0x14079800b0d46 0x2e00180ed000e 0x1c0058c3d005d 0x155447f8008801b) (w 0x262004c00301c6 0x1b5c11280d702be 0x3b400487370e0a 0x38c00280f30aaa)))) (q (q (w 0x600180070002 0x6940bb4009801a 0x1cdc4b981290026 0x12342fd873b0dfa) (w 0x38c0128555026a 0x2c0918b110006 0x12342fd87370dae 0x38c00280f30aaa)) (w 0xc0038009026a 0x380650002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z845 := (m.sepC 17 (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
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
  have u20 := (R u84 Z951 84)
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
  have good : Claims4 f s2195386 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4028,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u70 Z1091 70),Z2019,(R (R Z3183 u58 58) u61 61)⟩,⟨(R u71 (R Z314 u69 69) 71),Z1365,(R u42 Z2334 42),Z3471⟩,⟨Z599,(R u96 Z1563 96),Z2476,Z3775⟩,⟨(R u96 Z775 96),Z1832,(R (R Z2829 u51 51) u53 53),Z3934⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4082,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1130 7),Z2061,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u65 Z402 65),Z1411,Z2363,Z3572⟩,⟨Z633,(R u96 Z1616 96),(R (R Z2641 u113 113) u123 123),Z3859⟩,⟨Z898,Z1884,Z2849,Z3956⟩⟩,⟨⟨⟨Z189,(R Z4134 u51 51),Z189,Z189⟩,Z1193,Z2266,Z3331⟩,⟨(R (R Z473 u90 90) u106 106),Z1471,(R u43 Z2389 43),Z3651⟩,⟨(R u70 Z677 70),(R Z1687 u113 113),(R Z2694 u114 114),Z3881⟩,⟨(R u84 Z990 84),(R u70 Z1938 70),Z2897,Z3978⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4157 u51 51),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u26 Z1283 26),Z2306,Z3386⟩,⟨Z528,(R u96 Z1510 96),(R Z2429 u107 107),Z3718⟩,⟨(R u71 Z721 71),Z1784,(R u50 Z2771 50),Z3910⟩,⟨Z1039,(R u7 Z1976 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z4006 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1100 70),Z2028,Z3203⟩,⟨(R u7 (R u6 Z318 6) 7),(R Z1373 u123 123),Z2339,Z3501⟩,⟨Z609,(R u96 Z1567 96),(R Z2484 u128 128),Z3782⟩,⟨(R u96 Z784 96),Z1841,Z2835,Z3938⟩⟩,⟨⟨⟨Z88,Z4087,Z88,Z88⟩,(R u71 Z1146 71),(R u121 Z2109 121),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u65 Z409 65),(R u84 Z1421 84),(R Z2376 u106 106),Z3579⟩,⟨(R u6 Z647 6),(R u96 Z1625 96),(R Z2645 u123 123),Z3863⟩,⟨(R u84 Z928 84),Z1892,Z2855,Z3964⟩⟩,⟨⟨⟨(R u6 Z260 6),Z4138,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u96 (R u84 Z1200 84) 96),(R (R Z2270 u106 106) u107 107),Z3341⟩,⟨(R u43 Z481 43),(R Z1479 u125 125),(R u43 Z2394 43),Z3656⟩,⟨(R u7 Z691 7),(R u50 (R u42 Z1710 42) 50),Z2742,Z3885⟩,⟨(R u84 Z998 84),(R u70 Z1946 70),(R Z2907 u128 128),Z3986⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z4161 u53 53),(R u7 Z292 7),(R u7 Z292 7)⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),Z2315,Z3403⟩,⟨(R Z553 u44 44),(R u96 Z1522 96),(R Z2434 u107 107),Z3733⟩,⟨(R u71 Z729 71),Z1799,Z2787,Z3916⟩,⟨Z1048,(R u71 Z1991 71),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4071 u51 51),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1110,Z2042,(R (R Z3207 u125 125) u128 128)⟩,⟨(R u71 (R u70 Z344 70) 71),(R u26 Z1379 26),Z2343,Z3545⟩,⟨Z616,Z1573,(R u50 (R u49 Z2547 49) 50),Z3825⟩,⟨(R u65 Z830 65),Z1848,Z2839,Z3942⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4105,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1153 71),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3317⟩,⟨(R u26 Z424 26),(R (R Z1453 u25 25) u61 61),(R Z2381 u106 106),Z3596⟩,⟨(R u6 Z653 6),(R (R u96 Z1636 96) u128 128),(R u84 Z2680 84),Z3873⟩,⟨Z937,Z1905,Z2862,(R Z3970 u53 53)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4143,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 Z1255 121),Z2276,Z3373⟩,⟨Z495,(R u26 Z1487 26),(R u43 Z2401 43),Z3689⟩,⟨(R u7 Z700 7),(R (R Z1744 u106 106) u114 114),(R (R Z2752 u113 113) u125 125),Z3897⟩,⟨(R u84 Z1002 84),(R u70 Z1951 70),(R Z2911 u128 128),Z3992⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4165,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1344 u25 25) u59 59),(R Z2325 u125 125),Z3437⟩,⟨Z574,Z1547,(R Z2459 u64 64),Z3749⟩,⟨Z739,(R Z1821 u44 44),(R Z2800 u114 114),Z3924⟩,⟨(R u6 Z1067 6),(R u71 Z1999 71),(R (R Z3100 u123 123) u128 128),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4075,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1124 7),Z2051,Z3231⟩,⟨(R u1 Z379 1),(R u96 Z1407 96),Z2353,Z3564⟩,⟨Z625,Z1579,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3829⟩,⟨Z845,Z1852,Z2844,Z3950⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4110,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1163,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3321⟩,⟨(R u42 (R u26 Z437 26) 42),Z1460,Z2385,Z3610⟩,⟨(R u70 Z668 70),(R u65 Z1670 65),Z2690,Z3877⟩,⟨(R u84 Z983 84),(R u6 Z1923 6),(R (R Z2885 u52 52) u64 64),Z3974⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z4153 u51 51) u53 53),(R u70 Z276 70),(R u70 Z276 70)⟩,(R u121 Z1261 121),(R (R Z2301 u41 41) u61 61),Z3380⟩,⟨(R Z522 u107 107),(R u26 Z1499 26),Z2416,Z3712⟩,⟨(R u7 Z706 7),(R (R Z1769 u33 33) u51 51),(R u50 Z2766 50),Z3901⟩,⟨Z1032,(R u7 Z1967 7),(R (R (R u121 (R Z2945 u113 113) 121) u123 123) u125 125),Z4000⟩⟩,⟨⟨(R u71 Z310 71),Z1353,Z2329,Z3445⟩,⟨Z578,Z1553,Z2466,Z3760⟩,⟨(R Z763 u32 32),Z1828,(R Z2805 u114 114),(R Z3930 u53 53)⟩,⟨(R u6 Z1074 6),(R u71 Z2004 71),Z3158,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4029,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1093 70),Z2022,(R (R Z3184 u58 58) u64 64)⟩,⟨Z315,(R Z1370 u123 123),(R u42 Z2335 42),Z3472⟩,⟨(R Z601 u5 5),(R u96 Z1564 96),Z2479,Z3776⟩,⟨(R u96 Z777 96),Z1834,(R (R Z2832 u51 51) u53 53),Z3935⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4084 u51 51),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1139 71),Z2062,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u65 Z403 65),(R u96 (R u84 Z1418 84) 96),Z2365,Z3574⟩,⟨(R u6 Z638 6),(R u96 Z1619 96),(R (R Z2642 u113 113) u123 123),Z3860⟩,⟨(R (R (R Z921 u17 17) u20 20) u51 51),Z1886,Z2850,Z3961⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4135 u53 53),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u96 (R u84 Z1194 84) 96),Z2267,Z3333⟩,⟨Z474,(R Z1476 u125 125),Z2390,Z3652⟩,⟨(R u70 Z679 70),Z1693,Z2729,Z3882⟩,⟨(R u84 Z992 84),(R u70 Z1940 70),Z2901,Z3979⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4158 u53 53),(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R u26 (R Z1291 u25 25) 26) u58 58),Z2307,Z3388⟩,⟨(R Z550 u44 44),(R u96 Z1511 96),(R Z2430 u107 107),Z3719⟩,⟨(R u71 Z723 71),(R Z1794 u107 107),Z2781,Z3911⟩,⟨Z1041,(R u7 Z1977 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4065,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1102 70),Z2033,Z3204⟩,⟨(R u7 (R u6 Z319 6) 7),(R Z1374 u123 123),(R u42 Z2340 42),Z3517⟩,⟨Z610,(R u96 Z1569 96),(R Z2485 u128 128),Z3818⟩,⟨Z787,Z1842,Z2836,Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4088,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1148 71),(R u42 Z2135 42),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u65 Z411 65),Z1428,(R Z2377 u106 106),Z3589⟩,⟨(R u6 Z648 6),(R u96 Z1627 96),(R (R Z2646 u113 113) u123 123),Z3864⟩,⟨(R u84 Z929 84),Z1895,Z2856,(R Z3967 u51 51)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4139,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u84 Z1202 84),(R (R Z2271 u106 106) u107 107),Z3351⟩,⟨(R u43 Z484 43),(R Z1480 u125 125),(R u43 Z2395 43),Z3658⟩,⟨(R u7 Z694 7),Z1720,(R (R Z2747 u113 113) u125 125),Z3886⟩,⟨(R u84 Z999 84),(R u70 Z1947 70),Z2908,Z3987⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4162,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R u26 Z1295 26) u58 58),Z2317,Z3408⟩,⟨Z560,(R u96 Z1523 96),Z2435,Z3735⟩,⟨(R u71 Z730 71),Z1800,Z2788,Z3921⟩,⟨(R Z1051 u69 69),(R u71 Z1993 71),Z3094,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4072 u53 53),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1116 7),Z2043,(R (R Z3208 u125 125) u128 128)⟩,⟨(R u71 (R u70 Z345 70) 71),Z1385,Z2345,Z3546⟩,⟨Z618,Z1575,(R u50 (R u49 Z2548 49) 50),Z3826⟩,⟨(R u65 Z832 65),Z1849,Z2840,Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4107 u51 51),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1155 71),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3318⟩,⟨(R u42 Z425 42),(R (R Z1454 u25 25) u61 61),Z2382,Z3598⟩,⟨(R u70 Z661 70),(R (R u96 Z1637 96) u128 128),Z2681,Z3874⟩,⟨Z939,(R u6 Z1912 6),(R (R Z2880 u52 52) u64 64),Z3971⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4144,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 Z1257 121),Z2280,Z3375⟩,⟨Z501,(R u26 Z1488 26),Z2410,Z3707⟩,⟨(R u7 Z701 7),(R (R Z1745 u106 106) u114 114),Z2753,Z3898⟩,⟨(R u84 Z1003 84),Z1952,(R u121 Z2933 121),Z3997⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4166,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1345 u25 25) u59 59),(R Z2326 u125 125),Z3439⟩,⟨Z575,Z1549,(R (R Z2460 u44 44) u64 64),Z3756⟩,⟨Z746,(R (R Z1823 u44 44) u52 52),(R Z2801 u114 114),(R Z3927 u51 51)⟩,⟨(R u6 Z1069 6),(R u71 Z2000 71),(R (R Z3101 u123 123) u128 128),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4076,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1126 7),Z2054,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R (R Z391 u25 25) u41 41),(R u96 Z1408 96),Z2357,Z3566⟩,⟨(R Z627 u69 69),Z1586,Z2627,Z3830⟩,⟨(R u50 (R u26 Z863 26) 50),(R (R (R Z1875 u5 5) u33 33) u53 53),Z2845,Z3951⟩⟩,⟨⟨⟨Z141,Z4111,Z141,Z141⟩,(R (R Z1184 u20 20) u32 32),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3323⟩,⟨(R u42 (R u26 Z440 26) 42),Z1465,Z2386,Z3613⟩,⟨(R u70 Z673 70),(R u65 Z1673 65),(R u84 Z2691 84),Z3878⟩,⟨(R u84 Z984 84),(R u6 Z1924 6),Z2888,Z3975⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4154 u51 51),(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1263 u90 90),(R (R Z2302 u41 41) u61 61),Z3382⟩,⟨(R Z524 u107 107),(R u26 Z1500 26),Z2418,Z3713⟩,⟨(R u71 Z714 71),Z1773,Z2767,Z3902⟩,⟨Z1034,(R u7 Z1968 7),(R u121 Z2973 121),(R Z4003 u51 51)⟩⟩,⟨⟨(R u71 Z311 71),Z1354,(R u42 Z2330 42),Z3446⟩,⟨Z579,(R Z1555 u32 32),Z2468,Z3761⟩,⟨Z769,Z1829,Z2806,Z3931⟩,⟨(R u6 Z1077 6),Z2005,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4030,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1097 70),Z2023,Z3201⟩,⟨(R u7 (R u6 Z316 6) 7),(R Z1371 u123 123),(R u42 Z2336 42),Z3498⟩,⟨(R Z602 u5 5),(R u96 Z1565 96),(R Z2482 u128 128),Z3778⟩,⟨Z778,Z1837,Z2833,Z3936⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4085 u53 53),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1142 71),Z2063,Z3257⟩,⟨(R u65 Z405 65),(R u96 (R u84 Z1419 84) 96),Z2369,Z3575⟩,⟨(R u6 Z641 6),(R u96 Z1621 96),(R Z2643 u113 113),Z3861⟩,⟨(R u84 Z925 84),Z1889,Z2853,Z3962⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4136,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u84 Z1196 84),Z2268,Z3335⟩,⟨Z477,(R Z1477 u125 125),Z2392,Z3653⟩,⟨Z682,(R u42 Z1704 42),Z2730,Z3883⟩,⟨(R u84 Z995 84),(R u70 Z1941 70),Z2904,Z3980⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4159 u53 53),(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R u26 (R Z1292 u25 25) 26) u58 58),Z2309,Z3390⟩,⟨(R Z551 u44 44),Z1516,(R Z2431 u107 107),Z3722⟩,⟨(R u71 Z726 71),(R Z1797 u107 107),Z2782,Z3912⟩,⟨Z1043,(R u7 Z1978 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4068,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1103 70),Z2038,(R (R Z3205 u125 125) u128 128)⟩,⟨(R u71 (R u70 Z342 70) 71),Z1375,(R u42 Z2341 42),Z3521⟩,⟨Z612,(R u96 Z1570 96),(R Z2486 u128 128),Z3823⟩,⟨(R u65 Z821 65),Z1846,Z2837,Z3940⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4089,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1150 71),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),(R (R Z3261 u125 125) u128 128)⟩,⟨Z417,(R (R Z1450 u25 25) u61 61),(R Z2378 u106 106),Z3591⟩,⟨(R u6 Z650 6),(R u96 Z1634 96),Z2678,Z3866⟩,⟨(R u84 Z931 84),(R Z1900 u69 69),Z2857,(R Z3968 u51 51)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4141 u51 51),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u96 Z1204 96),(R (R Z2272 u106 106) u107 107),Z3352⟩,⟨(R u43 Z490 43),Z1481,Z2396,Z3663⟩,⟨(R u7 Z695 7),(R Z1742 u114 114),(R (R Z2748 u113 113) u125 125),Z3895⟩,⟨(R u84 Z1000 84),(R u70 Z1949 70),(R Z2909 u128 128),Z3988⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4163,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1322,Z2320,Z3410⟩,⟨Z562,(R Z1532 u90 90),(R (R Z2456 u44 44) u64 64),Z3737⟩,⟨(R u71 Z732 71),Z1803,Z2793,Z3922⟩,⟨(R Z1053 u69 69),(R u71 Z1994 71),Z3098,Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4073,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1118 7),Z2045,(R Z3209 u125 125)⟩,⟨(R u1 Z370 1),(R u26 Z1391 26),(R u42 Z2346 42),Z3550⟩,⟨Z619,Z1576,(R u50 (R u49 Z2551 49) 50),Z3827⟩,⟨(R u65 Z835 65),Z1850,Z2841,Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4108 u53 53),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1156 71),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3319⟩,⟨(R u42 (R u26 Z431 26) 42),Z1457,(R u43 Z2383 43),Z3602⟩,⟨(R u70 Z664 70),(R (R u96 Z1638 96) u128 128),(R u84 Z2682 84),Z3875⟩,⟨Z950,(R u6 Z1918 6),(R (R Z2881 u52 52) u64 64),Z3972⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4145,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u121 Z1258 121),(R (R Z2297 u41 41) u61 61),Z3376⟩,⟨Z503,Z1490,Z2411,Z3708⟩,⟨(R u7 Z703 7),Z1746,(R u50 Z2764 50),Z3899⟩,⟨Z1004,Z1958,(R u121 Z2934 121),Z3998⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4167,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1346 u25 25) u59 59),(R Z2327 u125 125),Z3441⟩,⟨Z576,Z1550,(R (R Z2461 u44 44) u64 64),Z3758⟩,⟨Z752,(R (R Z1824 u44 44) u52 52),(R Z2802 u114 114),(R Z3928 u51 51)⟩,⟨(R u6 Z1071 6),(R u71 Z2002 71),(R Z3102 u123 123),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4078,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1127 7),Z2059,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z396 65),(R u84 Z1409 84),Z2358,Z3568⟩,⟨(R Z628 u69 69),(R u96 Z1614 96),Z2630,Z3854⟩,⟨(R u84 Z872 84),Z1881,Z2846,Z3952⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4112,(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R Z1189 u20 20) u32 32),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3327⟩,⟨Z448,Z1466,(R u43 Z2387 43),Z3620⟩,⟨(R u70 Z674 70),(R u65 Z1679 65),(R u84 Z2692 84),Z3879⟩,⟨(R u84 Z985 84),(R u6 Z1925 6),Z2891,Z3976⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4155 u51 51),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u26 Z1280 26),Z2303,Z3384⟩,⟨(R Z526 u107 107),(R Z1505 u32 32),Z2422,Z3715⟩,⟨(R u71 Z717 71),Z1775,Z2768,Z3904⟩,⟨Z1035,(R u7 Z1971 7),(R (R (R Z2998 u90 90) u106 106) u114 114),(R Z4004 u51 51)⟩⟩,⟨⟨(R u71 Z312 71),Z1360,Z2332,Z3469⟩,⟨Z580,(R u96 Z1561 96),Z2470,Z3762⟩,⟨(R u96 Z771 96),Z1830,Z2814,Z3932⟩,⟨(R u70 Z1086 70),Z2011,(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4026 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4031,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1099 70),Z2025,Z3202⟩,⟨(R u7 (R u6 Z317 6) 7),(R Z1372 u123 123),Z2337,Z3500⟩,⟨(R Z604 u5 5),(R u96 Z1566 96),Z2483,Z3780⟩,⟨(R u96 Z781 96),Z1839,Z2834,Z3937⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4086,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1144 71),(R u121 Z2107 121),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u65 Z408 65),(R u96 Z1420 96),Z2371,Z3578⟩,⟨(R u6 Z644 6),(R u96 Z1624 96),(R (R Z2644 u113 113) u123 123),Z3862⟩,⟨(R u84 Z926 84),Z1890,Z2854,Z3963⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4137,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u96 Z1198 96),Z2269,Z3337⟩,⟨(R u43 Z478 43),(R Z1478 u125 125),(R u43 Z2393 43),Z3654⟩,⟨Z686,(R u50 (R u42 Z1707 42) 50),Z2736,Z3884⟩,⟨(R u84 Z996 84),(R u70 Z1944 70),(R Z2906 u128 128),Z3985⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4160 u53 53),(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R u26 (R Z1293 u25 25) 26) u58 58),Z2311,Z3401⟩,⟨(R Z552 u44 44),Z1517,(R Z2433 u107 107),Z3724⟩,⟨(R u71 Z727 71),(R Z1798 u107 107),Z2783,Z3915⟩,⟨Z1045,(R u71 Z1988 71),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4069,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1105,Z2039,(R (R Z3206 u125 125) u128 128)⟩,⟨(R u71 (R u70 Z343 70) 71),(R u26 Z1378 26),(R u42 Z2342 42),Z3524⟩,⟨Z613,Z1571,(R Z2487 u128 128),Z3824⟩,⟨(R u65 Z824 65),Z1847,Z2838,Z3941⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4104,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1152 71),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),(R (R Z3263 u123 123) u125 125)⟩,⟨Z421,(R (R Z1451 u25 25) u61 61),(R Z2380 u106 106),Z3593⟩,⟨(R u6 Z651 6),(R (R u96 Z1635 96) u128 128),Z2679,Z3868⟩,⟨(R u84 Z933 84),(R Z1901 u69 69),Z2859,(R Z3969 u53 53)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4142 u53 53),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u96 (R u84 Z1207 84) 96),(R (R Z2273 u106 106) u107 107),Z3372⟩,⟨(R u43 Z493 43),(R u26 Z1486 26),(R u43 Z2399 43),Z3665⟩,⟨(R u7 Z697 7),(R (R Z1743 u106 106) u114 114),(R (R Z2751 u113 113) u125 125),Z3896⟩,⟨(R u84 Z1001 84),(R u70 Z1950 70),(R Z2910 u128 128),Z3991⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4164,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1328,(R Z2323 u125 125),Z3425⟩,⟨Z571,Z1534,(R (R Z2458 u44 44) u64 64),Z3739⟩,⟨Z735,(R (R Z1820 u44 44) u52 52),Z2794,Z3923⟩,⟨Z1057,(R u71 Z1997 71),(R (R Z3099 u123 123) u128 128),Z4013⟩⟩⟩,⟨⟨⟨⟨Z35,Z4074,Z35,Z35⟩,(R u7 Z1122 7),Z2048,Z3211⟩,⟨(R u1 Z373 1),(R u96 (R u84 Z1406 84) 96),(R u42 Z2348 42),Z3563⟩,⟨Z622,Z1578,(R u50 Z2560 50),Z3828⟩,⟨(R Z840 u113 113),Z1851,Z2843,Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4109,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1158,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3320⟩,⟨(R u42 Z434 42),Z1459,Z2384,Z3606⟩,⟨(R u70 Z667 70),(R (R u96 Z1639 96) u128 128),(R u84 Z2683 84),Z3876⟩,⟨(R u84 Z978 84),(R u6 Z1920 6),(R (R Z2884 u52 52) u64 64),Z3973⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4146,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u121 Z1260 121),(R (R Z2299 u41 41) u61 61),Z3378⟩,⟨Z506,Z1491,Z2412,Z3710⟩,⟨(R u7 Z704 7),(R u43 Z1751 43),(R u50 Z2765 50),Z3900⟩,⟨(R (R (R Z1027 u5 5) u17 17) u53 53),(R u7 Z1965 7),(R u121 Z2944 121),Z3999⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1348 u25 25) u59 59),(R Z2328 u125 125),Z3443⟩,⟨Z577,Z1552,Z2462,Z3759⟩,⟨(R Z760 u32 32),(R (R Z1825 u44 44) u52 52),(R Z2804 u114 114),(R Z3929 u53 53)⟩,⟨(R u6 Z1073 6),(R u71 Z2003 71),(R (R Z3103 u123 123) u128 128),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4081,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1129 7),Z2060,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z399 65),(R u84 Z1410 84),Z2359,Z3569⟩,⟨(R Z630 u69 69),(R u96 Z1615 96),Z2639,Z3858⟩,⟨(R (R Z896 u90 90) u114 114),Z1883,Z2847,Z3955⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4132,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u96 Z1191 96),(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3328⟩,⟨(R (R Z472 u90 90) u106 106),Z1468,(R u43 Z2388 43),Z3645⟩,⟨(R u70 Z676 70),(R u65 Z1684 65),(R u84 Z2693 84),Z3880⟩,⟨(R u84 Z986 84),(R u70 Z1935 70),Z2895,Z3977⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4156 u51 51),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u26 Z1281 26),Z2304,Z3385⟩,⟨Z527,(R u96 Z1509 96),Z2424,Z3716⟩,⟨(R u71 Z720 71),Z1778,(R u50 Z2770 50),Z3909⟩,⟨Z1037,(R u7 Z1974 7),Z3052,(R Z4005 u53 53)⟩⟩,⟨⟨(R u71 Z313 71),Z1362,Z2333,Z3470⟩,⟨Z590,(R u96 Z1562 96),Z2472,Z3763⟩,⟨Z772,Z1831,Z2815,Z3933⟩,⟨(R u70 Z1089 70),Z2017,(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4027 u53 53)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
