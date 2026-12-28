import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2108267 : Store4 := (node (node (node (node (node (lf 1161964988953313284) (lf 105015777091751) (lf 140202699579551) (lf 3490145)) (node (lf 84022336846697872777953286) (lf 140200551866527) (lf 7315742765) (lf 17046683655)) (node (lf 10671579287) (lf 120410416455883) (lf 141303956054201) (lf 128655343566906)) (node (lf 129204361732267) (lf 120960776315076) (lf 3277077) (lf 129204361732267))) (node (node (lf 9887797121271134814212) (lf 136351858475160) (lf 1892455) (lf 3342701)) (node (lf 119307280507029) (lf 5704851525) (lf 69826438291535) (lf 15435874321)) (node (lf 1466535) (lf 14832738507) (lf 25636626542) (lf 16107864148)) (node (lf 11879686315) (lf 119311441764553) (lf 3457321) (lf 11879686315))) (node (node (lf 1695919) (lf 855787295844221082) (lf 132506789404873) (lf 3383707)) (node (lf 10404224882845128286226) (lf 117661570236615) (lf 140203773485231) (lf 119856968712216)) (node (lf 11745435815) (lf 13893198023) (lf 17249067249) (lf 136354877866086)) (node (lf 7449600047) (lf 6107521051) (lf 3473719) (lf 7449600047))) (node (node (lf 1677893651) (lf 4228341807) (lf 61030211084331) (lf 1966085)) (node (lf 12684861595) (lf 128106595147913) (lf 9445818464107210014896) (lf 139649252048936)) (node (lf 1333091880732491784) (lf 745557) (lf 3178761) (lf 1333091880732491784)) (node (lf 1080961229026328720) (lf 6241820701) (lf 3178833) (lf 1080961229026328720)))) (node (node (node (lf 565253) (lf 105015642742935) (lf 23623073872) (lf 3424613)) (node (lf 118209782161559) (lf 1144019321196232862) (lf 132507057873069) (lf 11275477032)) (node (lf 14966579351) (lf 128656686547147) (lf 140754200232120) (lf 116561655005256)) (node (lf 12550791339) (lf 120960574849172) (lf 3375385) (lf 12550791339))) (node (node (lf 1417373) (lf 1414164371881812010) (lf 1612349146650951718) (lf 3252619)) (node (lf 119307280490633) (lf 13691846853) (lf 140203907735787) (lf 1966097)) (node (lf 1017911383730471076) (lf 15906513101) (lf 210015244632126) (lf 126458199326806)) (node (lf 12685025453) (lf 119311441666201) (lf 3178801) (lf 12685025453))) (node (node (lf 270353) (lf 499771) (lf 128108608430249) (lf 3506559)) (node (lf 120409073901723) (lf 44535120453701) (lf 9372026984762366017710) (lf 136349643374616)) (node (lf 127005338443943) (lf 16040714439) (lf 3162371) (lf 139653681234026)) (node (lf 12819226795) (lf 121510733373595) (lf 3522875) (lf 12819226795))) (node (node (lf 5704491029) (lf 4228309023) (lf 1630363545428901930) (lf 10200743943)) (node (lf 14832345237) (lf 128106595131529) (lf 9445818463007429755056) (lf 117659958689846)) (node (lf 6789194545579406164104) (lf 712771) (lf 3244301) (lf 6789194545579406164104)) (node (lf 1532083) (lf 121510733455517) (lf 3424597) (lf 1532083)))) (node (node (node (lf 581639) (lf 855785096552431766) (lf 15772475619) (lf 3408231)) (node (lf 117659959279767) (lf 175926021685296) (lf 16175177901) (lf 13422362641)) (node (lf 270367) (lf 6241787981) (lf 17248919741) (lf 128656283091016)) (node (lf 1053944579064430763) (lf 122610110881991) (lf 3162395) (lf 1053944579064430763))) (node (node (lf 647199) (lf 1414164371814563866) (lf 131407277777095) (lf 3449251)) (node (lf 7969822186296669536392) (lf 56629748359235) (lf 132507192058063) (lf 17046683665)) (node (lf 368677) (lf 8707854109071898132676) (lf 141304358756543) (lf 139652339056726)) (node (lf 8707709976289488486564) (lf 136903762026649) (lf 3391797) (lf 8707709976289488486564))) (node (node (lf 1319057) (lf 4094124061) (lf 136904835670185) (lf 11274616837)) (node (lf 1286173) (lf 1477220814650114056) (lf 132507192107241) (lf 109962437656616)) (node (lf 15503646887) (lf 5436465225) (lf 3227907) (lf 15503646887)) (node (lf 16040583343) (lf 999920078253801626) (lf 3440961) (lf 16040583343))) (node (node (lf 14228357269) (lf 34638576148527) (lf 131407411962027) (lf 13422362631)) (node (lf 2214846491) (lf 8560226109437932765320) (lf 3080313) (lf 16107618358)) (node (lf 8560118009301034123400) (lf 1744981) (lf 3162383) (lf 8560118009301034123400)) (node (lf 169328817504276) (lf 14832803997) (lf 3359067) (lf 169328817504276)))) (node (node (node (lf 110512261243017) (lf 136901614297241) (lf 23891640388) (lf 3457387)) (node (lf 1261021641035644936) (lf 1613893) (lf 61030076833871) (lf 14362001425)) (node (lf 88521290514576) (lf 7315628109) (lf 17181802684) (lf 117661971955796)) (node (lf 7315267629) (lf 122060287959238) (lf 3211559) (lf 7315267629))) (node (node (lf 1433745) (lf 103916399648923) (lf 1044962122311188646) (lf 3187075)) (node (lf 32437673631771) (lf 56630687948871) (lf 140203773485287) (lf 102264782405656)) (node (lf 56628003282983) (lf 12322920481182758551622) (lf 140754602934462) (lf 136354072559706)) (node (lf 4228259887) (lf 1117012018828214424) (lf 3522869) (lf 4228259887))) (node (node (lf 1812111379) (lf 12685107357) (lf 1117020816129196200) (lf 14362001413)) (node (lf 4093878293) (lf 110514274869385) (lf 132507057856721) (lf 126455112319016)) (node (lf 26940786663433) (lf 941365585509941392) (lf 3482023) (lf 26940786663433)) (node (lf 11215841098488869093392) (lf 6241869909) (lf 3178821) (lf 11215841098488869093392))) (node (node (lf 47830836387863) (lf 105015911309487) (lf 1062978719843958954) (lf 15435874311)) (node (lf 4228112407) (lf 1663051) (lf 3080313) (lf 116560715481146)) (node (lf 58827831894059) (lf 1531274456545656852) (lf 3293455) (lf 58827831894059)) (node (lf 170428463505430) (lf 122610245099679) (lf 3318163) (lf 170428463505430))))) (node (node (node (node (lf 73733) (lf 105015777091735) (lf 1004422578034032798) (lf 3514795)) (node (lf 84023517438318590189256710) (lf 140200551833775) (lf 1639370194860736556) (lf 10200743953)) (node (lf 12819095707) (lf 129207314784459) (lf 136904835801273) (lf 16107651130)) (node (lf 12550774955) (lf 990910679573102740) (lf 3211543) (lf 12550774955))) (node (node (lf 1286289) (lf 136351858360472) (lf 61029808136231) (lf 3244399)) (node (lf 101715094462601) (lf 5704884293) (lf 69826438291503) (lf 15436226662)) (node (lf 1859751) (lf 15906480331) (lf 210015244632126) (lf 136353669906516)) (node (lf 12684992683) (lf 136903762043093) (lf 3522857) (lf 12684992683))) (node (node (lf 113261375897744) (lf 846779546229620890) (lf 132506789404841) (lf 3408255)) (node (lf 10404368998033204142098) (lf 126457663258823) (lf 140203773452495) (lf 126454038577176)) (node (lf 12282306727) (lf 14966972619) (lf 141304358969585) (lf 139653412798566)) (node (lf 12819243183) (lf 1558296054712582170) (lf 3506487) (lf 12819243183))) (node (node (lf 5704425491) (lf 4228341791) (lf 1630363545496281162) (lf 16643981317)) (node (lf 14832345243) (lf 119311039013061) (lf 8892402629997261095088) (lf 102266795671606)) (node (lf 128105521160359) (lf 696387) (lf 3211529) (lf 128105521160359)) (node (lf 1080961228892078224) (lf 12839352759550854397980) (lf 3211601) (lf 1080961228892078224)))) (node (node (node (lf 73735) (lf 855785096552530086) (lf 23623073824) (lf 3457381)) (node (lf 118209782210711) (lf 1144019320927797406) (lf 15906726093) (lf 12214255633)) (node (lf 14966841503) (lf 1679437) (lf 136904768684216) (lf 117661166649416)) (node (lf 15772016811) (lf 1761367) (lf 3408153) (lf 15772016811))) (node (node (lf 1679517) (lf 1414164371881811994) (lf 196819494158374) (lf 3375481)) (node (lf 119309428007061) (lf 14228717765) (lf 132507192090831) (lf 1966225)) (node (lf 1351717) (lf 14832738501) (lf 210015244632126) (lf 128657222615126)) (node (lf 15906250925) (lf 136903762043033) (lf 3244337) (lf 15906250925))) (node (node (lf 401425) (lf 4094124077) (lf 136905372803273) (lf 3539327)) (node (lf 102265185861787) (lf 40136939708425) (lf 8855513644349823500462) (lf 139648178307096)) (node (lf 127005875314855) (lf 16040845519) (lf 3187075) (lf 16644964472)) (node (lf 16040452267) (lf 122610245001371) (lf 3350935) (lf 16040452267))) (node (node (lf 83418980732527781374738436) (lf 8523341879) (lf 131407546245347) (lf 11274616839)) (node (lf 14832607389) (lf 128107668971721) (lf 1859763) (lf 119858981978166)) (node (lf 8560118009301034123428) (lf 712723) (lf 3260685) (lf 8560118009301034123428)) (node (lf 20670021668) (lf 14832853197) (lf 3473749) (lf 20670021668)))) (node (node (node (lf 40134926082057) (lf 855784546461073558) (lf 1892579) (lf 3424615)) (node (lf 1253401) (lf 175926021685280) (lf 1080994218401956012) (lf 13422960712)) (node (lf 2214830105) (lf 7315529805) (lf 17248788669) (lf 16107765832)) (node (lf 1417261) (lf 122610110881943) (lf 3195163) (lf 1417261))) (node (node (lf 647215) (lf 105016045559979) (lf 131407143526599) (lf 3473785)) (node (lf 7969822190145161576584) (lf 56630151028807) (lf 132507192058031) (lf 17046839422)) (node (lf 11611218085) (lf 1695823) (lf 140203773386943) (lf 126458467762266)) (node (lf 1433647) (lf 136903761928345) (lf 3424565) (lf 1433647))) (node (node (lf 1450129) (lf 499757) (lf 1117024664621465800) (lf 12214255621)) (node (lf 2214830107) (lf 1477224663142154248) (lf 132507192107185) (lf 116559507521576)) (node (lf 127005875364007) (lf 5436448841) (lf 3260675) (lf 127005875364007)) (node (lf 8781505959783715651750) (lf 120960977551514) (lf 3506497) (lf 8781505959783715651750))) (node (node (lf 116558702772373) (lf 34638576148511) (lf 1071986469458690250) (lf 14227767303)) (node (lf 2214846487) (lf 8560262138234951729288) (lf 3080313) (lf 136351656640566)) (node (lf 8560118009301034107016) (lf 6241820693) (lf 3211535) (lf 8560118009301034107016)) (node (lf 169328817504276) (lf 995415378645057692) (lf 3391835) (lf 169328817504276)))) (node (node (node (lf 92369178460297) (lf 136901614182553) (lf 23891640356) (lf 3178861)) (node (lf 1261025489527685128) (lf 4899512387) (lf 61030076833839) (lf 14362484822)) (node (lf 1466533) (lf 100344827939109294114947140) (lf 17181671612) (lf 119860995244116)) (node (lf 4094009381) (lf 122060287959190) (lf 3227943) (lf 4094009381))) (node (node (lf 1695889) (lf 103916399583387) (lf 1071984270166769830) (lf 3219847)) (node (lf 50031738724379) (lf 118211393167559) (lf 131407411994831) (lf 109961363914776)) (node (lf 56628540153895) (lf 14027448523) (lf 1153061708313116862) (lf 139652607492186)) (node (lf 7449485359) (lf 1794139) (lf 3359031) (lf 7449485359))) (node (node (lf 172051) (lf 103916332482716) (lf 1117024664621220008) (lf 14630469637)) (node (lf 6241361941) (lf 119311039013063) (lf 141303419314385) (lf 128654135607336)) (node (lf 26940786647049) (lf 1080978823360118928) (lf 3514795) (lf 26940786647049)) (node (lf 132503030849705) (lf 6241869901) (lf 3457353) (lf 132503030849705))) (node (node (lf 47832447000599) (lf 105015911309471) (lf 1071985919098699946) (lf 15704342535)) (node (lf 10805829787) (lf 58829979623499) (lf 3080313) (lf 117660227125306)) (node (lf 1342104577880981547) (lf 121510599237781) (lf 3178773) (lf 1342104577880981547)) (node (lf 170427993604118) (lf 140202699612367) (lf 3375457) (lf 170427993604118))))) (node (node (node (node (lf 172037) (lf 101717107859607) (lf 1144036915530023070) (lf 3375461)) (node (lf 84023517546408279781031942) (lf 140200551833759) (lf 16175177963) (lf 10201735192)) (node (lf 14966579355) (lf 129207314800843) (lf 140754200363224) (lf 136351925076026)) (node (lf 15772000427) (lf 120960776315028) (lf 3227927) (lf 15772000427))) (node (node (lf 1417361) (lf 1531963) (lf 196819964190790) (lf 3285391)) (node (lf 119307280507017) (lf 97926090784102505085681668) (lf 13503584176538181550126) (lf 15704342545)) (node (lf 1466539) (lf 14027432133) (lf 25636626494) (lf 139652204838996)) (node (lf 15906218155) (lf 119311441764505) (lf 3260715) (lf 15906218155))) (node (node (lf 1187857) (lf 855786745484361882) (lf 136904835915977) (lf 3441023)) (node (lf 120407194837147) (lf 126458200178887) (lf 140203773452463) (lf 128653061865496)) (node (lf 15503532199) (lf 16040714443) (lf 17249018097) (lf 16108044394)) (node (lf 16040468655) (lf 122610379350219) (lf 3359035) (lf 16040468655))) (node (node (lf 1946361877) (lf 8523341883) (lf 1630363545496281130) (lf 17046683653)) (node (lf 12684894365) (lf 128107668906181) (lf 9445818464107209818288) (lf 109963377180726)) (node (lf 101716705222793) (lf 696339) (lf 3178765) (lf 101716705222793)) (node (lf 12550856883) (lf 121510733455565) (lf 3342673) (lf 12550856883)))) (node (node (node (lf 188423) (lf 855785096552530070) (lf 193520221159456) (lf 3539301)) (node (lf 100066162573463) (lf 4228358193) (lf 15906726061) (lf 12215001142)) (node (lf 1318945) (lf 5167996997) (lf 1153058409375531192) (lf 119860189937736)) (node (lf 129205167055019) (lf 5839052823) (lf 3424537) (lf 129205167055019))) (node (node (lf 1679533) (lf 11584834534455803985946) (lf 1612349146650951718) (lf 3408249)) (node (lf 6789122479188201341064) (lf 14228750533) (lf 132507192090799) (lf 16643981329)) (node (lf 3020234789) (lf 15906480325) (lf 141304358887647) (lf 16107880534)) (node (lf 12684992677) (lf 136903762026697) (lf 3260721) (lf 12684992677))) (node (node (lf 663569) (lf 4094124061) (lf 136905372803241) (lf 1187845)) (node (lf 119857371906203) (lf 44535120437257) (lf 9372026984762097385646) (lf 100066832859176)) (node (lf 12282355879) (lf 8781650092566125297862) (lf 3195139) (lf 17047617662)) (node (lf 12819226791) (lf 122060556427466) (lf 3375425) (lf 12819226791))) (node (node (lf 117108525703317) (lf 8523341871) (lf 131407546245323) (lf 12214255623)) (node (lf 8117414157133615939732) (lf 119311039013001) (lf 1851570) (lf 126456051843126)) (node (lf 8560081976655523119240) (lf 745539) (lf 3293453) (lf 8560081976655523119240)) (node (lf 20670021652) (lf 14832853149) (lf 3539285) (lf 20670021652)))) (node (node (node (lf 79790579942186610048679940) (lf 101717107875993) (lf 1925347) (lf 3457383)) (node (lf 18143619768341) (lf 175926021586976) (lf 1957999) (lf 14227767313)) (node (lf 270365) (lf 6241755205) (lf 15906611389) (lf 136352864600136)) (node (lf 3288703019) (lf 119311441649815) (lf 3244315) (lf 3288703019))) (node (node (lf 9961593105864873607174) (lf 105016045559963) (lf 1071984270166999238) (lf 3506553)) (node (lf 7969822190145161560200) (lf 56630687899719) (lf 140203907735759) (lf 92369177608216)) (node (lf 11544101029) (lf 5436465223) (lf 140754603065566) (lf 128657491050586)) (node (lf 3288719403) (lf 977398781112287384) (lf 3473717) (lf 3288719403))) (node (node (lf 1712273) (lf 499741) (lf 1117024664621465768) (lf 12482723845)) (node (lf 1946378261) (lf 1477224663142137864) (lf 141303419363561) (lf 117659019165736)) (node (lf 1384489) (lf 12396576851988690042896) (lf 3416479) (lf 1384489)) (node (lf 1450033) (lf 122060489179290) (lf 3522881) (lf 1450033))) (node (node (lf 1237015) (lf 69823216705591) (lf 1071986469458690218) (lf 14362001415)) (node (lf 4228128799) (lf 8560262142083443769480) (lf 3080313) (lf 139650191573046)) (node (lf 1400875) (lf 5704818709) (lf 3244303) (lf 1400875)) (node (lf 1499191) (lf 122610245099727) (lf 3178845) (lf 1499191)))) (node (node (node (lf 109961364504713) (lf 101717040758936) (lf 23891312676) (lf 3195245)) (node (lf 1261025489527668744) (lf 5704818755) (lf 69826438324303) (lf 14630469649)) (node (lf 1859749) (lf 14027432139) (lf 15839494332) (lf 126458065109076)) (node (lf 7315234853) (lf 118761685827734) (lf 3309863) (lf 7315234853))) (node (node (lf 1433759) (lf 105015911211163) (lf 1071983720075411622) (lf 3416479)) (node (lf 50031738740763) (lf 127008023060679) (lf 131407411994799) (lf 116558433779736)) (node (lf 56628540203047) (lf 14966989007) (lf 140203706269886) (lf 128658296356966)) (node (lf 4228243495) (lf 6241869899) (lf 3408183) (lf 4228243495))) (node (node (lf 188435) (lf 1564735) (lf 1925227) (lf 15435874309)) (node (lf 6241624093) (lf 128107668906183) (lf 141303419314353) (lf 16107503656)) (node (lf 1333091880732508196) (lf 1080978823225868432) (lf 3547567) (lf 1333091880732508196)) (node (lf 132503030833321) (lf 6241869853) (lf 3457357) (lf 132503030833321))) (node (node (lf 47832446984211) (lf 140200551866551) (lf 1941613) (lf 1966087)) (node (lf 12819112095) (lf 58829979639883) (lf 141303956185305) (lf 119859250413626)) (node (lf 1342130966160048171) (lf 119311307415701) (lf 3195157) (lf 1342130966160048171)) (node (lf 1396149973036613654) (lf 140202699612319) (lf 3408225) (lf 1396149973036613654))))) (node (node (node (node (lf 303109) (lf 105015642841239) (lf 1144036915261587614) (lf 3391845)) (node (lf 118208171548823) (lf 860289795624386718) (lf 132507057873101) (lf 11274616849)) (node (lf 12819095703) (lf 119860593524939) (lf 140754200363192) (lf 139650460008506)) (node (lf 129205167038635) (lf 118761551593620) (lf 3277079) (lf 129205167038635))) (node (node (lf 1679505) (lf 11584834534455803985946) (lf 196819964190758) (lf 3482023)) (node (lf 119309428007063) (lf 117111747322053) (lf 132507192090855) (lf 15704662122)) (node (lf 1859755) (lf 14832771277) (lf 210015244632126) (lf 119861129461846)) (node (lf 11879686309) (lf 136903762043081) (lf 3309867) (lf 11879686309))) (node (node (lf 139273) (lf 1548349) (lf 136904835915945) (lf 3473791)) (node (lf 120409073885339) (lf 1646665) (lf 9372026984762366017742) (lf 16107372568)) (node (lf 100617059377319) (lf 14966972615) (lf 141304291852528) (lf 136355146301546)) (node (lf 11745452199) (lf 122610379350171) (lf 3391803) (lf 11745452199))) (node (node (lf 5704458261) (lf 4228309039) (lf 1630362445917274154) (lf 1187847)) (node (lf 12684861589) (lf 119310502109321) (lf 9445818464106941382832) (lf 116560447045686)) (node (lf 128104984289417) (lf 745559) (lf 3195149) (lf 128104984289417)) (node (lf 1499315) (lf 14832853205) (lf 3391829) (lf 1499315)))) (node (node (node (lf 319495) (lf 828762948696850582) (lf 23622975520) (lf 3359079)) (node (lf 117658348617879) (lf 4228358177) (lf 16175177933) (lf 12483436602)) (node (lf 2214846489) (lf 5436448837) (lf 17248919773) (lf 126457259802696)) (node (lf 15772115115) (lf 188022327394326) (lf 3490073) (lf 15772115115))) (node (node (lf 112161730035856) (lf 1414163272302936090) (lf 128108608643271) (lf 3424633)) (node (lf 7969714099905612644488) (lf 1630279) (lf 140203907735783) (lf 16644186232)) (node (lf 335909) (lf 15906611405) (lf 141304358887615) (lf 136353804124246)) (node (lf 15906349229) (lf 119311307448473) (lf 3375413) (lf 15906349229))) (node (node (lf 1187977) (lf 4094124077) (lf 132506789159081) (lf 10200743941)) (node (lf 119859250954395) (lf 1477224663142154308) (lf 9372022478413690945710) (lf 102265856147496)) (node (lf 15503581351) (lf 5436465229) (lf 3219847) (lf 139654620758136)) (node (lf 16040452263) (lf 122060556427418) (lf 3408193) (lf 16040452263))) (node (node (lf 10470228117) (lf 8523341855) (lf 131407411962059) (lf 12482723847)) (node (lf 1302559) (lf 7969930299079227113608) (lf 2039929) (lf 128655075131446)) (node (lf 8560118005452542083208) (lf 745491) (lf 3326221) (lf 8560118005452542083208)) (node (lf 20669825044) (lf 14832804045) (lf 3359063) (lf 20669825044)))) (node (node (node (lf 79791760605864921497911300) (lf 136901614297257) (lf 7315431461) (lf 3391851)) (node (lf 1261025489527685140) (lf 175925887369248) (lf 69826438324327) (lf 14228267092)) (node (lf 270361) (lf 7315497029) (lf 17181802716) (lf 139651399532616)) (node (lf 3288703013) (lf 122609976533143) (lf 3277083) (lf 3288703013))) (node (node (lf 1302673) (lf 103916399648939) (lf 1071984270166999206) (lf 3539321)) (node (lf 1269787) (lf 56630687883331) (lf 140203907735727) (lf 100065759117336)) (node (lf 1368103) (lf 7449747535) (lf 140754603065534) (lf 16107913306)) (node (lf 3288719399) (lf 1117012018962432152) (lf 3506485) (lf 3288719399))) (node (node (lf 1543675923) (lf 12685107373) (lf 1080992019110232232) (lf 14227767301)) (node (lf 2214830101) (lf 128106595147973) (lf 141303419347177) (lf 119858042454056)) (node (lf 26940786663461) (lf 132505178579145) (lf 3449251) (lf 26940786663461)) (node (lf 3288703017) (lf 1810525) (lf 3547567) (lf 3288703017))) (node (node (lf 30238650343447) (lf 69823216705567) (lf 1071986469458493610) (lf 14630469639)) (node (lf 2080595991) (lf 8560262142083443753096) (lf 3080313) (lf 109963645616186)) (node (lf 58827831877675) (lf 51132995510293) (lf 3260687) (lf 58827831877675)) (node (lf 170428463505446) (lf 140202699612375) (lf 3277149) (lf 170428463505446)))) (node (node (node (lf 109962438246537) (lf 136351858475176) (lf 195720318058532) (lf 3309933)) (node (lf 101715094462613) (lf 5167980613) (lf 69826438324271) (lf 14630920282)) (node (lf 1400999) (lf 13758980293) (lf 2089087) (lf 128657088397396)) (node (lf 7315365933) (lf 122060220711062) (lf 3408169) (lf 7315365933))) (node (node (lf 1695903) (lf 855787295844221098) (lf 136905372803303) (lf 3359103)) (node (lf 50031738707987) (lf 127008023109831) (lf 140203773485263) (lf 117657945423896)) (node (lf 10846928735012546469894) (lf 16040730831) (lf 17249067257) (lf 16108011622)) (node (lf 7449468967) (lf 6241869851) (lf 3424567) (lf 7449468967))) (node (node (lf 1220629) (lf 4228341815) (lf 61030211084363) (lf 15704342533)) (node (lf 10537361557) (lf 119310502125705) (lf 9445818464107210014928) (lf 136350717116456)) (node (lf 1333088032240467976) (lf 712789) (lf 3383707) (lf 1333088032240467976)) (node (lf 797232803100295312) (lf 6241820749) (lf 3408207) (lf 797232803100295312))) (node (node (lf 47832447049751) (lf 140200551866543) (lf 7315742797) (lf 16643981319)) (node (lf 14966595743) (lf 58829979607107) (lf 141303956185273) (lf 126456320278586)) (node (lf 102816082665643) (lf 121510330671253) (lf 3227925) (lf 102816082665643)) (node (lf 105015777091763) (lf 140202699579599) (lf 3440993) (lf 105015777091763))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd23a8c0890739 0x18ec2b947538ae6 0x1d5600080350a9a 0xaf41cc4757827a) (w 0xc141fd83cc8eb3 0x1234245802e8eb7 0x1d7631584f08917 0x1d862f7875f8abe)) (q (w 0x18ac3b1c6410b75 0x1d9e27b81f70ecb 0x842a486390ac9 0x1a43b5c0010ed3) (w 0x1dbe2a480008edb 0x159e010854f0acd 0xc8c01745738ae6 0x1dc623a847b035e))) (q (q (w 0xba3b9c2590915 0x4c43b4477587d6 0x104427647698002 0xff41fd80428eef) (w 0x1dee09d81f68ef3 0x182a3bec07b03f1 0x17c0f7477f8ab2 0xa04200853c8f03)) (q (w 0x1e1631386148f07 0x1e1e03f807d0ead 0x181c3c4c63d0c59 0x1e362a085348f17) (w 0x9fc021478f896a 0xc8c28b47918502 0xc8c0d2802e8f27 0x1e5e0e880428f2b)))) (q (q (q (w 0x1e660a284470871 0x1e5a3cdc18f08f5 0x2540fc47978692 0x17342df81ed0526) (w 0x19142af85570b5e 0xe8c1cd40958c7e 0x1e4e19087928f3b 0x183a3cfc2a10839)) (q (w 0x18942d247a18c82 0x16c23d1c5970b4b 0x1e9627b87898f12 0xe723d3c4af09cd) (w 0x18c432247a98742 0x1eb615e87a88f57 0x1ebe003800503dd 0x166a3d8c55f0b89))) (q (q (w 0xfdc1cf459b8c52 0x1ed63c584f68f67 0x1ede21287a10c55 0x18ac3dcc6410c7d) (w 0x1ef627d85230f77 0x10743dfc77f0b69 0x1f0e31e85e68f83 0x18b431e85b103dd)) (q (w 0x92411447c589ee 0x17162d7855f0b8a 0x13d23e3c7bb09e9 0x16e23e4c5550c5a) (w 0x1e940f545b98aba 0x1f361fc839e8f97 0x14223e7c7630b5d 0xe8c28547d18746))))) (q (q (q (q (w 0x1f563dc85ae8fa7 0x14823ebc4af0a6d 0xf523ecc55f0c7e 0x16823edc3f5060a) (w 0x18fc29245a18ab2 0x1eec29247dd8abe 0x16ba3f0c4f50fbf 0x10fc33047e38fba)) (q (w 0x1eba3f2c13b0cba 0x1f9e2c585550b62 0x14922c9c63b0b25 0x9ac0fb47e984d6) (w 0xc3f3809c8fd7 0x13ca3f3c117000a 0x1fb62e885570c5e 0x18ba2c8c6390b21))) (q (q (w 0x19042e647ef8aae 0xa9c1c045cd8b76 0x1fce22585048fe3 0x163a3d5c7ab0a45) (w 0x124401747f58c06 0x1fe631e86068fef 0x16c23fdc7c70a41 0x18d427a47fd8c7a)) (q (w 0x14823ffc58f0ab6 0x200e2078801866e 0x1412402c7fd0b9d 0x155c2ff4807887e) (w 0x202e0e680429013 0x1484406c7b90bf5 0x204615e8434901f 0xffc409c4c30a69)))) (q (q (q (w 0x205e0a58436902b 0x1fda40cc35f0cad 0x1c20e47f7891e 0x1284290481b8012) (w 0x168e2ae85a2903b 0x1d742af860f0855 0x20860a88212903f 0x1f12411c5450cc1)) (q (w 0x10923e2c007000a 0x15643234825856a 0x1812413c60b0a46 0x1f940af48298f42) (w 0x17be32085ee8fcb 0x198a415c6410c09 0x9943ee48239046 0x1c00187e4905b))) (q (q (w 0x15542cf85050fcb 0x194c32881ef0b62 0x1c00282190436 0x14243f3864f0756) (w 0x20be3f3864f0756 0x141440cc3b11031 0x16c42aa859f0fca 0x86c329865103de)) (q (w 0x1f9600380050432 0x19643f288190a11 0x208c3f3864f105e 0xeac28547e58cc6) (w 0x208e1af86589033 0x102a417c26b0a45 0x9d4292483187ae 0x20d63e287e49067)))))) (q (q (q (q (q (w 0x83a2edc6270bb5 0xe941ce48378286 0xd1419d84e69073 0x1dd61f687749077) (w 0xf541e683ed0195 0x20fe009809c907b 0xab2420c4b309cd 0x1e4c18348438656)) (q (w 0x211e0a78436908b 0xfc43fb48498966 0xab2425c51b0a32 0x994293484d863e) (w 0x213e03381ec8a4f 0x1dba428c4e90d55 0x97411f476f8a96 0x21563da841890a7))) (q (q (w 0x1e7a42bc2a10831 0x15940104859825e 0xfdc1b0869e90b7 0x217e15a869b10bb) (w 0x15402985410f4d 0x19c08b80968f4f 0x218e2a086aa90c3 0x7aa432c4950a6e)) (q (w 0xe9c16248678492 0x157c31584f70d5e 0x4dc15784290c1e 0x139c0b682f1092a) (w 0x14c027803b089e 0x7ea434c42100aa 0x185403d85590b82 0x4dc10b84290d1a)))) (q (q (q (w 0x5b40b982b5092a 0x113434d868509ce 0x14c02783a30762 0x45c207442980aa) (w 0xb2434d83a50d0a 0x21b6212886b856a 0x8ac000805903d9 0x153c347854d0492)) (q (w 0x14dc2cc825d04fa 0x199c32681f5027e 0x153e0aa85c70b62 0x7e41d287870d35) (w 0x199c32680450442 0x1aca437c25d0d1a 0x153c437849710ca 0x1acc24c849b092a))) (q (q (w 0x924149454f892e 0x1a3c437c11710cb 0x9740fb868d04fa 0x1a6c1d286850a6e) (w 0x1acc2a7842b056a 0xa6c4368495092e 0x18ac2af860f0b76 0x18bc2ab85ff0ba2)) (q (w 0x1a5c21486af09ee 0xa6443486930542 0x10aa2a7c6a70256 0x153c0b4813710d6) (w 0x157c2ab860f0bfe 0x13c27b862b0c5e 0x1a5c21486af00a6 0xa6443486930542))))) (q (q (q (q (w 0x1d7c30744298256 0x10623afc4270a9f 0xee2214c6070852 0x1a5c42f839f014e) (w 0x1a4c15a869b055e 0x21a603281ec90bf 0x15242a585650042 0x1934022836f0002)) (q (w 0xe9434f86850cce 0xac434d885f07ce 0x157c3078425056a 0x1a4c2d884f70c56) (w 0x1d7a2a4c2470d5e 0x145c2a48169026e 0x113422786af0a32 0x13942748495099e))) (q (q (w 0x10a423e848108fe 0x14c027803b0072 0x108409586a700aa 0x125c2a086b28853) (w 0x18ac2af860f084e 0x4dc27e86af09e2 0x14c027816902e6 0x444134829482d3)) (q (w 0x217e24b85208a93 0x18fc2a0886b8d66 0x1abc278862b0abe 0x1a9c21481690a02) (w 0xf9c20141698256 0x5a60b486aa8853 0x21b60cd8197052d 0x18fc3d387e90d65)))) (q (q (q (w 0x1a3427d862b0abe 0x13c221816d0296 0x4ac0b486a300a6 0x21ce0cb829090e3) (w 0x20c428e419b8336 0x15ce2b9803490eb 0x44c04b4877822a 0x45c14b487980ca)) (q (w 0x166431d854c90f7 0x21c4355487d8002 0x21fe22186aa90e3 0x9ac0fb87ab0b7d) (w 0x1e9c27386b3092a 0x1a5a440c05500a6 0xe9c1d186930542 0x1a3444086aa9107))) (q (q (w 0x5cc09b814b0a02 0x21c4357844702da 0x14c02781690d46 0x151428b41698256) (w 0x14c23e885090e3 0x19042c4485180aa 0x4bc34445898b76 0x10620b4c1691103)) (q (w 0x1daa442c47f0546 0xf84443c36306ca 0x222e09d842a9113 0x1ec446c25f03f1) (w 0x22461b4876e911f 0x10aa449c497084d 0x1f240b44895856a 0x5cc22686aa8f93))))))) (q (q (q (q (q (q (w 0x14e244bc053009e 0x1acc1d1869710ba 0x1ec12e826b0d36 0x1a1409b81fb03ee) (w 0x85c10d816d0d1a 0x14c027812f0d12 0x16f428185010256 0x1f2435781690aaa)) (q (w 0x140444b88808a03 0x140609587c90d5e 0x1f26123805f03e5 0x1f2242ec4970849) (w 0x106c30585590b6a 0x133c27345598a02 0x157c302841a912f 0x15742ea48998c7e))) (q (q (w 0x175632582930abb 0x21c4039c37b00e5 0x8c2ac847d0d56 0x1ed420d45598126) (w 0x226e3d281f290e3 0x1abc123805f0a02 0x150428b45598ab2 0x227e08b8292913b)) (q (w 0x150428c48a184ca 0x229623e85189147 0x99429248a78ab2 0x22ae18483d49153) (w 0x18bc2ab85ff10e9 0x1514357811709ea 0x156423e86ab114e 0x21d4280841a90eb)))) (q (q (q (w 0x1cc28e48758f6a 0x21d435785450926 0x24c01380250046 0x226429048758ab2) (w 0x209e413841a9133 0x21d401180730a35 0x10e2039c0930ab2 0x54421e455982a2)) (q (w 0x43e087840e90eb 0x7cc453c2470a39 0x16c4303841b08fa 0x1abc278862d0aaa) (w 0xdee02f83b106f6 0xdec456c35f0d2d 0x22be28080730d0a 0x1e7a458c6410b5d))) (q (q (w 0xea434988b38f6a 0xdec34b88af0d36 0x1abc28080730d0a 0x22d61af869a915f) (w 0xdec34b88af0756 0x1ce28080730d0a 0x83a1bdc54510a1 0x9742924851842e)) (q (w 0x22de1548388915f 0x1a5c039802707ce 0x22e61b3869f06be 0x125445dc54509cd) (w 0x112c35548bd8a42 0x1aac22588b8917f 0x23061b3869e9173 0x22f2461c24703d5))))) (q (q (q (q (w 0x106c302855f0c7e 0x15402986ab06f6 0x22f635988b90a02 0xbc2462c37b0d55) (w 0x1a4c1d688c7855a 0x125421282af056a 0x150c3d384e70d46 0x154029804f004e)) (q (w 0x18142af860f117a 0x140445c88c50836 0x22f624284e49173 0x232602a80530952) (w 0x1a6a465c5ef0c55 0x45c20548cd915a 0x234609781ee919f 0x18ba469c12f0839))) (q (q (w 0x45c27a840b1012 0x235624080209013 0xec01382c5118d 0x1a22463c055009e) (w 0x92411548d78276 0x157c31f87e891b3 0x11ca3aec75d11b7 0x121426748dd8822)) (q (w 0x23863df879e91bf 0x239609788e383d6 0x1914473c6310c25 0x16fe31885be91d3) (w 0x4ec21348eb8c8a 0x23be03381ee91db 0x1062478c8cf0d09 0x191429048f388fa)))) (q (q (q (w 0x23de309855711eb 0x14140b48883083d 0x13920b4c45d06f6 0x133c150837b91e6) (w 0x5a4225843f0d26 0x154029803b0072 0x13c4357854508ba 0x157c2aa86050c56)) (q (w 0x139a0b4c63f0c86 0x1540298545087e 0x139c28784e2899f 0x8247cc05500a6) (w 0x215c1bc819d01ae 0x1a4c44282a10f3e 0x152c2b288f90882 0x102c07a80350ae2))) (q (q (w 0x155c2f386070bfe 0x13c4316862f0aaa 0x125c35184cf0d5e 0x149424a81c1093a) (w 0x193402281690a42 0x1a9c35983d70cce 0x15143fd86ae82d3 0x14c47c849509d2)) (q (w 0x11ca2f3c48500aa 0x135447dc477024e 0x1a2247ec5e7090a 0x112c226869310b2) (w 0x181431584f10d5e 0x13b4238824491ff 0x9ac347868d03ca 0x18fc294825d04ca)))))) (q (q (q (q (q (w 0x12542f388ff0abe 0x14c02a848509ca 0xf1c355816911fa 0x8c35983f3078a) (w 0x5a64668697004e 0x23340b483f707e5 0x16ea0b4c0270046 0xb0c1ce44719056)) (q (w 0x20ae01d82030bcf 0x106a47ec03b0585 0x157c30288ff825e 0xe7403a81fd0b76) (w 0x20ac346813b11fa 0x139429b847d04ba 0x112c284805500a6 0x10fc351844d0d12))) (q (q (w 0xa641c341fd8a0a 0x181420e87c91203 0x49c12249038b5e 0x79427680cd120b) (w 0x183c213813b0d1a 0x240e09789030abe 0xe8c28284d103f9 0x22020fec54102d2)) (q (w 0x13b4217882b089e 0x20ae10181ff073a 0x27c1ce844311f9 0x87c22788090d0a) (w 0x106414c83871056 0x18b42aa86070836 0x11f426884f30a6e 0x264342482b8d5e)))) (q (q (q (w 0x1d404f805f0596 0xbd41ce83870d26 0x109420c82af0532 0x156c30786070b1e) (w 0x18b431a855f0aaa 0x125435184f30c56 0x13c41588f90f4e 0x11f40b483d700aa)) (q (w 0x2660fe86af0a82 0x102a2adc50110e1 0x17fc0fc81ed051e 0x15542ab85bb0b62) (w 0x18ac316862f0abe 0x22402f868d09ea 0x1a1405980b500ea 0x14402780991012))) (q (q (w 0x7f4357855b07ae 0x2662a088c908fa 0xd4c2b288d50831 0x15c4349854b0592) (w 0x4f43448035089e 0xe74044868d0276 0xabc19a81150222 0x109c21284090816)) (q (w 0x155c30786070bfe 0x18b4317855f0aaa 0x193402284f10c56 0xe9440486850cce) (w 0x96a0fec8090d0a 0xe8c22686891206 0x9401181fd0d5e 0x20e20fec6a7006e))))) (q (q (q (q (w 0x7f4351454b8112 0x139424a8533095e 0x232404c88a309d2 0xf5c02a80530a82) (w 0x14da04cc3f702d2 0x7dc213825d092a 0x24020fec5bb0c1e 0x91c452455580be)) (q (w 0x156e20a879a8aaf 0x7aa04cc0990d55 0xf9c202455f825e 0x15960b4803b006e) (w 0x224303c2190165 0x1592307c051009e 0x133423940998132 0xec01b84288acb))) (q (q (w 0x7b204cc09902d2 0x1d40fc416980be 0x1e6e17786928853 0x1fea300c6030c01) (w 0x2034205482b892e 0x22061eb8808901b 0x185421248a58d0a 0x1a6a47ec62711ab)) (q (w 0x1abc1d1890186ce 0xe9448048a5914a 0x8c01383f3114a 0x1edc27848a58d3e) (w 0x15d62ba80348f6f 0x90246bc8d7084d 0x1a3434781e5019a 0xdc011826b04ca)))) (q (q (q (w 0x1514355490384ba 0x1a8c24b86a6920f 0x125427284cf090a 0x23c2484c05500a6) (w 0x113446b48f18432 0x23e446f84e891af 0x15402980390076 0x1a34478850891bf)) (q (w 0x184c2fd88df11ae 0x191431f86310c82 0x242440386a30a42 0x241c45283d70d56) (w 0x22c40fe463f8a3e 0x4bc346813b03d6 0x1464123825b04fa 0x113426886a30d12))) (q (q (w 0x141429a86ab095e 0x241c31f86b30a72 0x229404c80250046 0x16ec214839a8c7f) (w 0x13cc31586411202 0x1a7c04c853904ba 0x1acc31f86af114a 0x22c631f86af0eba)) (q (w 0x9f4268825b0a31 0x9401185390a6a 0x22c6458868d0132 0x125c27284850d4d) (w 0x191429088d7892a 0x1acc279862f0c62 0x1abc02a80531162 0x14c46b462f8c7e)))))))) (q (q (q (q (q (q (q (w 0x18bc35148b180aa 0x1acc48187e08c5f 0x18fc35785130a82 0x1eee3dd852091af) (w 0x1eda317c8d70c5d 0x229404c8399055e 0x125431f86af0d46 0xbd2317c62f11f2)) (q (w 0x154027803b058a 0x1a7c3178900858b 0x150425785348c5f 0x16c4468868891af) (w 0x18b447c863d0886 0x17c3fd84f1092a 0xe6415e82a9070e 0x235c35988c10d36))) (q (q (w 0x229404c80270c5e 0xfcc355863f0d5e 0x25a2d8c023004e 0xa841bc462f80ce) (w 0x229611081708c7f 0x230601b80230195 0x1a3246fc26b0d19 0x20f2478c07503f2)) (q (w 0xe7c478827d0612 0x18542dd8425055e 0x18cc31586270c82 0x1a8c12e849509e2) (w 0x232446b85390a6a 0xdc01d80270a82 0x16ee35585b10132 0x18d4301858f0c5d)))) (q (q (q (w 0x22434284f5022e 0xf9c34b869b00ea 0x125446a458f8b62 0xb7431988f90c4e) (w 0xf9c27783b909ea 0x1aac35182af0b62 0x180c1d482c28c07 0x10cc47c46038076)) (q (w 0x79c276842f885e 0x163c1cf839b0c06 0x10ce34d86ab0132 0x1214253812508e9) (w 0x7a446083d50612 0xec013842f09da 0x1492092c5b10132 0x237c3f0442f8c8a))) (q (q (w 0x16ec35984330b1f 0xe843ac44338d36 0xec45f82c28b77 0x49609286aa8c07) (w 0x1abc1cc85050c06 0x180e04c869b0866 0x180a30ac8fd0c8d 0x180e21986af120e)) (q (w 0xb0a2c6c6310b19 0x180c1d3803b024a 0x49634d84330d5e 0x189c2f5806706f1) (w 0x220c280841d0c16 0x10541d586850d2e 0x16c430183e707ae 0x17ae34d84330d5e))))) (q (q (q (q (w 0xe7c01b81e70119 0x17ac2768099024a 0x10cc35786030756 0x18c430440998d36) (w 0x10ce0f284ec824b 0x1e6a2f4c6310bd1 0x15402782af056a 0x1a5c1af80988bd7)) (q (w 0x14d22d8c5b107ce 0x97429e46038a7e 0x15dc31285868c13 0x2317c0350102) (w 0x1fda2a6c63b0a9a 0x20a420c479b81ce 0xeb43864829884a 0xad441448bf8e72))) (q (q (w 0x3841e988bf0e66 0xa643fb8309070a 0x123c23e83670712 0x1efc0f548298f36) (w 0x23061d682a8917f 0x22722b8c6390ae1 0x12bc25484b51052 0xc241e84639892a)) (q (w 0x1c6a46ac7791053 0x1fdc07088d506ce 0x12d431c889d091e 0xe7a31cc4a9096e) (w 0x41c1d388df8586 0x100426885390a0a 0x1c643918043113a 0x23c625784b7096a)))) (q (q (q (w 0xb0c29c8107073d 0x23f61d088f98802 0x10a460c8c10e5d 0xe141c488c111fa) (w 0x123c25784b7096a 0x1504478889d0f36 0x22fc47f46398c72 0xd8438648c1825e)) (q (w 0x1fdc07088d511e3 0x123c25b84b50952 0x4dc0fe48d5913a 0x7410b816d0d6e) (w 0x7ac033812b0d6a 0x190431385b503da 0x239420c86050c16 0x11f412388d50542))) (q (q (w 0x2274268850709a6 0x100429c41fd8a82 0x134a305c28509a7 0x1a22269c0430f22) (w 0x150c273844d1182 0x7b23c8c05500a6 0x107c033860d0b72 0x220c28086970d0a)) (q (w 0x134428283a30756 0x227423e88c90f22 0xe2c04c851b048e 0xc9c28b40998a86) (w 0xe1226cc4d906b2 0xd8436947918746 0x235646088838dae 0x11f428a879b0f22)))))) (q (q (q (q (q (w 0x91c14381c309ca 0x239614180428a2b 0x112c22684d90a2a 0x14d41ff840107ee) (w 0x13662a180990a6e 0xd6228ac8e50439 0x70c27084e7091e 0xe9c28a8217050e)) (q (w 0x136428385050756 0x14d429b83ff0802 0x96a26cc0990a86 0xd8439945158352) (w 0x13bc31c84af03fa 0x18e607080ca83fb 0xfdc29c83cf0206 0x134428283ab03fa))) (q (q (w 0x150c04c84d9113a 0x7f4075825a83fb 0x41c3ce83f291fb 0xb402184010a72) (w 0x136425a84b711fa 0x7f407585430132 0x240608188aa91fb 0xfdc1f585390086)) (q (w 0x2642a181fd11fa 0x136425b84b50952 0x13661d387f283fb 0x1fce37c83610df9) (w 0x212c46ac8d50492 0x1134268853507ee 0x228c23e80990a0a 0x23f62a184d903fa)))) (q (q (q (w 0x240e20083ff0085 0x7f4451847d11a9 0x23f41d1854309b2 0x76c25b84e691ab) (w 0x237e08388de91fb 0x1e3a47cc8f90085 0x23f447c490b87fe 0x228c226832f06b2)) (q (w 0x2640fe88d50a36 0x7f6485854309b2 0x235625b827f0a6d 0x150c04c81fd09a6) (w 0x202c21d41fd9216 0x10fc29b84010722 0x150c25788d7100e 0x7f4269c90b0132))) (q (q (w 0x12dc46f804283fb 0x7f41fb85390a6a 0x242c2a184d90132 0x874283409989a6) (w 0xb26164840883fb 0xd62269c25f03ed 0x150c28248df8652 0xac016825a91f3)) (q (w 0xfc41f7802e91fb 0x243613d87969217 0x1562309c7ab0c25 0x232c1c745598826) (w 0x1e723d5c2b509e2 0xba465c1070216 0xf340d780e10f26 0xf9c28d890f879e))))) (q (q (q (q (w 0xac01484929223 0x245613a822a9227 0x1dc248bc14b0415 0x2466122823f01c2) (w 0x14f248dc1750489 0x63c11f491d87ee 0x248625c853c923f 0x248e00c83b30165)) (q (w 0x1432492c0df00e1 0x5a2286c4510766 0x63411f4927848e 0x6e40db81f69253) (w 0x4dc03a81fa9257 0x842fc856c925b 0x15c62b880348adb 0xba497c187047d))) (q (q (w 0x185a243c4870912 0x18c42d944898c7a 0x185e31386188b67 0xc1420884bb08e5) (w 0x138419f84e88c33 0x24c615f843c8c63 0x462499c31f0611 0x14c0f0411980a2)) (q (w 0x78e02981e283c3 0xd6a0efc05303bd 0x1541ac435b80aa 0xd7602a835c86b3) (w 0x183a464c5411191 0x15446f460f8756 0x5e001801691bf 0x521aac04d06a9)))) (q (q (q (w 0x104c3cc40038006 0xa9600482a4802b 0x20209fc00f027d 0x340424081801a) (w 0x1ae002806a810b 0x20a0ecc04b03b1 0x104c4244083801a 0x212610d89228f33)) (q (w 0x1432410c1e71041 0x3c3ab450d8436 0x1e1e00687868eaf 0x22a8c5510001) (w 0x15ac01040018aa6 0x15a62b480208aa7 0xd2010c56f0041 0x15e401a456b8aee))) (q (q (w 0xc6e2ee831a806b 0xc6a19cc5df0671 0x175c2e4431b8c4e 0x15de32085f08adf) (w 0x17ca2bcc63d0b8d 0x18ec2be45c78c7a 0x172631d861c8afb 0x16122bfc6290afd)) (q (w 0x18a42a845858c52 0x16b631285ac8aa3 0x154a000c6250001 0x18942b545538c4a) (w 0xd62fc80348ad7 0x5a010c5cb0041 0x2c00140178016 0x5e02380168007))))))) (q (q (q (q (q (q (w 0x11ea001c0470005 0xe022e5c473034a 0x175e18183c50552 0x32a2eec38d03f5) (w 0x3a41c045df8056 0x13c00f40e9870e 0x133401e8406803f 0x1fa437145f18696)) (q (w 0x17e608280ca8be7 0x11d22f9c8a90be5 0x10f230ec18f090e 0xb942714625829e) (w 0x21ec35a42e385c6 0x18a60c789188c4f 0x18ee19e834705e9 0x157a0c0c18108ed))) (q (q (w 0x20b4315463d8492 0xf7c2b9464189ea 0x1d4a401c40b1006 0x1f8c31e45938b26) (w 0x2466382882d84ca 0x248e39d882d0dad 0x22a249ac5b90c79 0x20b436949378c86)) (q (w 0x24ee10c85069273 0x1ce249ec3610e4d 0xd7c49e493f89e6 0x25061b38718927b) (w 0x10a49ec93d0e36 0xecc284469f8d3e 0x12420749438432 0x11142824945809a)))) (q (q (q (w 0x252612f86f4928f 0x1dbc2bd806b03d9 0x253605f876a9297 0xec44a7c2190a11) (w 0x248e1b3892292a3 0x248c398882d0da9 0x254e32086de9247 0x1e9431e4955905a)) (q (w 0x25543a787a58dc2 0x2566275820c92af 0x106c3a9847f0acd 0x257613a81f892b7) (w 0x227c4afc55d0c95 0x3ac1f949618a4a 0xdb405e875492c7 0x4b40f540bd86de))) (q (q (w 0x2596044820c825b 0xf6c4b3c3530811 0xe024b5c85b12d3 0x15c42ec496d874a) (w 0x25be12481ec8bb3 0xe6a4b8c1390ea9 0x25d61d289738112 0x1ff420e855503dd)) (q (w 0x126405e45558ff2 0x109424d845f0786 0x7bc2d785770592 0xe1c1c0805f07ae) (w 0x17f420d841d0532 0xb2609785550c22 0x199416489350c19 0x1d32164c6b10d02))))) (q (q (q (q (w 0xb2424dc743087e 0x1d32164c3a30a0a 0x141416487170896 0x1dbc30d42c98746) (w 0x3ac12d81930906 0x212c1b7836d0a2e 0x115c20e847d062e 0x141409784211182)) (q (w 0x201c26c87430746 0x9242da877f0e9a 0x1d3c1d182c90c7a 0x1a0433282250f4a) (w 0x248c39d86e10d66 0x15de09785548593 0x1e9635086790ae5 0xb2249ac3a30a09))) (q (q (w 0x9dc2924977905a 0x127431585750f72 0x9de3fd84f1093e 0x25e61b6836f0aa1) (w 0x19ac328868704ee 0x6dc124862684ef 0x2574366813f0432 0x15341ce859900ea)) (q (w 0x15744498425055e 0x191432585bf11ce 0x125c290836f06da 0x16661d1866b0ca2) (w 0x166436c88070db9 0x9dc36f83a30a12 0xb2449189770dae 0x5f42d2858084ef)))) (q (q (q (w 0x1b340cb892b00d6 0x86414881eb03da 0x65e35a82490a12 0xe940cb84f50dbd) (w 0x227c05d80bf0d6a 0x15e42ae822b0452 0x192c2d985bf0fde 0x92429286450c86)) (q (w 0xdc449186d704ca 0x18820cbc2770592 0x65a13bc4830042 0x259a0cbc2c9105a) (w 0xd943b742c987be 0x16cc31e459986c6 0x1f3c31e45a58c8a 0x7bc1ba841c8c43))) (q (q (w 0xf841ef85668c4f 0x65c41688829247 0x259e1b0873a92bb 0x65c4ae89778e4a) (w 0x15be2b7864a832f 0xeb44aec32d0551 0x25ee1f383850712 0xbc3c985f907a5)) (q (w 0x6bc488897b01ce 0x1e4e1f3851b0a2e 0x6bc112802304b5 0x24461f3851b0a2e) (w 0x1e4a4bdc3431265 0x1462488c2251222 0x243c28b497d8916 0x244449c490f8a36)))))) (q (q (q (q (q (w 0x1acc3c987249223 0x24460cb82251222 0x91c32285b30abd 0x1f2a4bfc3e70a36) (w 0x25fc4544981825e 0x127c4ad495392a6 0x24e64a9893892b7 0xf9c28d82471301)) (q (w 0x24e437087250e9e 0x164a488c1971222 0xa4402c80c3036a 0x924115822903da) (w 0x15e432285b304ca 0x164e325855d0c86 0x94449cc06903d9 0xf8408a840a92a7))) (q (q (w 0x165c2d681d892ff 0x7b401980590186 0x9242c982910456 0x1574321857904ca) (w 0x19142d989530c96 0x92408882928067 0x164c09880328b27 0x19ac34383bb03d6)) (q (w 0x19142d9824904ca 0x994292864b0aba 0x10540c284748067 0x201640281ec8b2f) (w 0xbda4a9c067113e 0x19c31f4983874e 0x30c3d1817c930b 0x1e8e1d3894682fb)))) (q (q (q (w 0x1a6a019c82d0065 0x183e34686850c1e 0x189a400c8010811 0x18b43fe87f9025e) (w 0x15424c3c4f5128f 0x26262ba836306ca 0x6ee0dd81bf02b9 0x262e1d482bd0739)) (q (w 0xd8c2a8498d8112 0xeac4a7498f8b2a 0x1c5c26c874c929f 0x7b42db87f5107e) (w 0x253c3658067022e 0x20fe124825f0dea 0x1c5c097824911c5 0x238e10c85090766))) (q (q (w 0x20fc4c8c35f0e61 0x20fe37089870e9e 0x1d8c0fb813b0935 0x141437a863d0b5e) (w 0x30a24dc3ab129e 0x1f4069898f931e 0x7e411585930526 0x1ff43b187b10b9e)) (q (w 0x1bd431e82490b5e 0xeec24d873111c6 0x261c3a786810cca 0x254a069c83f0dc2) (w 0x238e365849b8492 0x65c019883f01a6 0x190c29240339222 0xd8c1b2854c81a7))))) (q (q (q (q (w 0x20fe2208810832f 0x25ca168c2a105a1 0x1a40f849118756 0x1af4488871883e3) (w 0x79c10649938dce 0xd4420749958112 0x266624b8740932f 0x2061c7805d0101)) (q (w 0x1d9a4cdc4f50cfd 0x17c46847678276 0x18b43fe88d0933b 0x99424d48d189ea) (w 0x21a61288868933f 0x82a4d0c0df00dd 0x4bc0af49a3829a 0x2696005800f02bf))) (q (q (w 0x102a4d3c1530879 0xf4a188c40f0622 0x26841e949a9820a 0x26b620a84ec9357) (w 0x99443749af83ce 0x192c4d9c55d1363 0x15fe2bf806a936b 0xf3a4d4c9a90799)) (q (w 0x26e63c889b79342 0x22a24ddc2d70551 0xe9c3ac49bd936a 0x2241d586068eb3) (w 0x25542a286dc8c0f 0x20724aac82d0066 0x185625082b30c2a 0x1bc436389110e59)))) (q (q (q (w 0x27061f38384937f 0x1e024e1c3a50709 0xe841c047818256 0x45406d840a938b) (w 0x27262a2874c938f 0xce4aa803312ae 0xf3c4abc9a10711 0x273618f82a89397)) (q (w 0x45c14a49cf8702 0x268e0f389a293a3 0x17920f8c25103e1 0x239c41249d38042) (w 0x275e0d7825a93ab 0x1e2627a878903d9 0xb5434849d980ce 0xe024edc04d008e))) (q (q (w 0xd1c16149dd8532 0x10da4f0c39d13bf 0xa9c4e249e3894e 0x18603081ec93cb) (w 0x14f24f3c1010119 0x8fa4f4c3ff0986 0x68c12249eb84fa 0xcb401749ed8482)) (q (w 0x146c28b825704b2 0x145a4f7c79307ce 0x964485802f065a 0xae43aa49f184ae) (w 0x4c420d49f3856e 0x27de07f811893eb 0x1daa4fcc34307a5 0x142a4fdc2a3053a))))))))) (q (q (q (q (q (q (q (q (w 0x1e44b849fd88a2 0x12e429b49ff8856 0x280e10d85089403 0x18042074a058756) (w 0x4bc47081ee940f 0x1fb63f6829291c3 0x1f1c2f94a09822e 0x283609788709417)) (q (w 0x283e098825303d5 0x454508c2550525 0x28561d4839a9427 0xe222c9c2630b25) (w 0x12742b84a1787ce 0x238603388e09433 0x219250dc4470a15 0x95449c486584be))) (q (q (w 0x28762b385829273 0x1fb250fc5bf085d 0x7aa510c255022a 0x4b2439c25310e6) (w 0x19143f4412d84a6 0x125421d4a238b7e 0x289e2a28806944b 0x6f60de81b70521)) (q (w 0x14f2514c0890445 0x135429c4a2b84fa 0x3d42924a2d8a7a 0x12fc1fd853c945f) (w 0xf341a584729463 0xc1425584729467 0x28de2a08538946b 0x148a2b9c26f0ae5)))) (q (q (q (w 0x9244604a39892e 0x94c09881f29477 0x28fe2a08536947b 0x109a520c07b012d) (w 0xe220ddc1390376 0x1da2493c51d124e 0x10f214ec2a3053a 0x10f23b4c4110972)) (q (w 0xebc0574a43892a 0xe241d7806e948b 0x39c0374a478702 0x5a525c3891493) (w 0x45c04e81970ac6 0x41c047401780ce 0xf3a047c20b041e 0x424046456393f2))) (q (q (w 0x29362dd87ad13f3 0x293e2218149086d 0x1fda528c1250839 0x294e28d851704b2) (w 0xba52ac413107d 0xe0252bc32f01d6 0x1e842124a598746 0xda41b589fe94b7)) (q (w 0x17bc52d838f0942 0x63c23c47a18f42 0x113410b850693ff 0x297e22786aa94bb) (w 0x298640f82b50d26 0x167601a859d027d 0x298e1ec83cd0d3d 0xec1b389b70d3d))))) (q (q (q (q (w 0xe140498039006e 0xdc01d8407115a 0x15d24dbc51f0716 0x1284292855101f2) (w 0x296c1b58369037e 0x114326838f0856 0x29962f787b90cce 0x1a4c162844f0a8d)) (q (w 0x4bc3448a65056a 0x1074210851f0716 0xdec35549dd93ba 0x1fec2f584950532) (w 0x1fe402a8053071e 0x13c431585ef0c5a 0x29843c3868c86f7 0x10740978689042a))) (q (q (w 0x17ac3498299058a 0x299415b82b50572 0x27741bd80750166 0x13bc4db8685115a) (w 0x14402780450c9a 0x18b43fc838b0842 0x13c431586330f0a 0x138c35542b78b62)) (q (w 0x148424a841908fa 0x18b431587f90f72 0x13c17b829909ea 0x1aaa1bdc05500a6) (w 0xadc351837b0882 0x17ae14c88d286f7 0x16c431687f90702 0x21fc34449b789e2)))) (q (q (q (w 0x1a8c1af8697136e 0x26dc344487f856e 0x4dc2ee868d0296 0x18ac3dd8763144a) (w 0x1d841c782af09e2 0x177643f82b70d46 0x22b23b0c47d09c5 0x1d8442b45dd8bba)) (q (w 0x148434b84950d56 0x1ee42d882a90702 0x13d4316862b0ff2 0x1a4c02a8053004e) (w 0x19343aa476186f6 0x1a223ddc667008a 0xa642218383133a 0x1eec19b82cf0d56))) (q (q (w 0x14840e080f90ffa 0x176c1af86970a4a 0xdec31686930c66 0x13c431587b90b62) (w 0xdac15b86a30ec2 0xade2ee838d06d2 0x17c0b6892d015d 0x13c3e581ed0256)) (q (w 0x18b43fe805300a2 0x146279862b0ec6 0x22d21bdc05f0139 0xaa41c086970132) (w 0x16c401386ab0896 0x1f6430243838a0a 0x145c484847d0832 0xa841c186b30b62)))))) (q (q (q (q (q (w 0x1a4c15483810d2e 0x14142d880270896 0x175429443838d56 0x175647f8688871b) (w 0xe0a2eec1171019 0xeb445b4383920e 0x1eee23783cc8ec3 0x231435984951131)) (q (w 0x10fc28087a7099e 0x1e9e35583830822 0xec2a28099112d 0x1aac02a80530072) (w 0x151427447d98f4e 0x1aac02a805308d6 0x11ac24284e288d7 0x1aac02a80530fb2))) (q (q (w 0x134428b446b916a 0x11ac1c184fd0b62 0x15402988bd0d56 0x1aac235838309fa) (w 0x1aac04c886a88d7 0x1ee435387a70d46 0x22e43cf869b0c0a 0x1aac1c1846b0a02)) (q (w 0xe9c22588c688d7 0xe0c34b846b0d26 0x1ca235c7a70d56 0x11ac3b087a7882a) (w 0xe0e1c185b1004e 0x13c431687f911a5 0x1d864e9835488d7 0x16c41c487a70701)))) (q (q (q (w 0x1f6646486aa8f4f 0x1aac34f87bb09c5 0x11f43ec840706ce 0x13c431687f90832) (w 0x14c01c80370076 0xb9414c85b100aa 0x1e9c15483a10d36 0x1eee1c186af004e)) (q (w 0x1e2e278878b0839 0xe0c35787bb0a02 0x21523ddc7a70532 0x1aac44e87d988fa) (w 0x1abc2d882b70d66 0x1eec3d382990706 0x1ed42f587a6856f 0x1abc355844f0d12))) (q (q (w 0x9c3d382a90706 0x12542a084e68bd7 0x14c42e84250d66 0x1a8c157854f00aa) (w 0x15402782f5057a 0x9c3d382a90f76 0x17ac35583830d5e 0xade35382b70d36)) (q (w 0x58e10981630419 0x140215bc415056d 0x1fe42a7c41b082a 0xa422f5c4f10c5a) (w 0xadc46647a78332 0xc2453188088f6b 0xdc01d8027082a 0x1abc15b86970072))))) (q (q (q (q (w 0x1eee34285b10706 0x1a3409d8a5f0d11 0x108416182f712e6 0x9c156804f0076) (w 0x13c431987850856 0xe6415782b700aa 0x1eec1c186af0f6a 0xfdc1b0869e8f77)) (q (w 0x105435384970d66 0x1ed401c80370076 0x10943dd82b70d2e 0x15402782ef055e) (w 0x18cc3c28027055a 0xe0c35782b709e2 0x1a5c4ec8684804f 0x91c1c186af056e))) (q (q (w 0x9ac44e86b2806f 0x1a240fc805108a6 0xdc044868d025e 0x11f403a851d048e) (w 0xb0c3cf8857073a 0x1fe43b180270d26 0xec278862d0c56 0x108415b86970b62)) (q (w 0x9e3da83830d5e 0x14040ce845d04ed 0x19343cf88570592 0x180431687f9008a) (w 0x1a5c01384f10c6a 0xde1c186af056e 0x9b413781991005 0x14741238293052e)))) (q (q (q (w 0x199c022864d08fa 0x1a1408b86370aba 0x25fc01b86930752 0x18ac3dc86350c02) (w 0x16c415b869709e2 0xe0c35780270f6a 0x13c431687f90a9e 0xde1c186af004e)) (q (w 0xe0c35785eb004d 0x11f444e86aa804f 0x16c401b86b3004e 0x9c20986a2804f) (w 0xde135877c804f 0xe613684a30a45 0x1a3201dc0270865 0x23bc3424045905e))) (q (q (w 0x5b40b8812b0436 0x14c02781f7026e 0x5c2028c5bf0b66 0x1df409b86850436) (w 0xade029804f03ee 0x1a6c0b687810f21 0x14415b81370d2e 0x16c4029804f03ee)) (q (w 0x9ac32285bf0b66 0x146355844d0d1a 0x148a15bc4850a2d 0x146346826b00a2) (w 0x11635787c70089 0x1fa4346405180a2 0x1abc22688ba8707 0x1aac02884950b1e))))))) (q (q (q (q (q (q (w 0x1aaa028c05500a6 0x1abc24a854f899e 0xe0c32287ef09e6 0x1aac2a288b08b1f) (w 0x17ac2c786a28bd7 0x19143f784f30d5e 0x11f441343838706 0x289c25384e90a02)) (q (w 0x14c267843f0a8a 0x9ac029c6ab00aa 0x109a267c3830d1a 0x163e135813b0c26) (w 0x163c35184cf0089 0x1a3402886890706 0x13cc02986ae808b 0x14629186450fde))) (q (q (w 0x157401d89b10d1d 0xe2c30785230c96 0x1ef4357804503ea 0xa64469868880a7) (w 0xeb416282ef08a2 0x154027835f0d2e 0x109415786930d36 0x191409288e7104a)) (q (w 0x1abc029869b0a52 0x14602886a30f7a 0x112013c02709d9 0xee132868f0076) (w 0x9bc292404580a2 0x14e0c7847480a3 0x18ac3dc803b0a49 0xa5a01dc6af09e2)))) (q (q (q (w 0x1120ccc199033e 0x1a8a162c03b0bd6 0x125401d82c50a9e 0x1fe420c403b808a) (w 0x1ce0398388808b 0x4fa162c53f0a09 0x281c31a438390fa 0x1cc1c044cf89f6)) (q (w 0xa5c0dc81d880e7 0x1cc34b454f8526 0x11f420c88570532 0x18b43fc85b10a2e) (w 0xec35988c909e2 0xbdc22785d480e7 0x106420d82990a02 0x1cc349851708fa))) (q (q (w 0x13c278862d0ff2 0x1acc46485b100aa 0x13e35786ab0076 0xe1202ac1430415) (w 0x218c0274073875e 0x96a027c03b0d66 0x146c012802303d2 0x16c401d86b30a7e)) (q (w 0x582011c027009e 0x44443b40258026 0xee2e48752804f 0x202a027c7fd03d5) (w 0x8c02142f78046 0x16c61a082c28a03 0x27fa2e4c1e513d5 0x104c31245d5882a))))) (q (q (q (q (w 0x183e2598a4e8bd7 0x25c2309c65d0f49 0x147c4aa4625801e 0x199e00889f28c9b) (w 0x132214ec0070539 0xba263c4c70082 0x27d2264c02301be 0x2dc12246858902)) (q (w 0x8c20080428d13 0x73e0e785008087 0xab2346c1070f2d 0xbce17982f5064a) (w 0x14da17ac1d10995 0x12fc29a468f8982 0xa0c347469387fe 0x1a5e0a3820a8d1f))) (q (q (w 0xc7619d831d06b5 0xa1a34dc3630ed9 0x4bc367469f820e 0xc8619083088d47) (w 0x6a353c17508c9 0x6c20b2c02302ca 0x12d429a46ab82ea 0x1ace08183ce8d5f)) (q (w 0x1aca3b6c2bb0731 0x40406546b38216 0x1e96262853c8f03 0x160a183c341060d) (w 0xf941e945838afa 0x57414681ea8f6b 0x1d8c2d185b903ee 0x4bc20e86050c1a)))) (q (q (q (w 0xd44169415d8276 0x38c3c0428d8566 0xf543d983cd0b47 0x1a3421b47bb868a) (w 0x1a36011820f0872 0xe641cf83a90119 0x8c24584748f7b 0x205408588e48fdf)) (q (w 0x200e01185370a6a 0x1d8620489c70ec1 0x240a405c26b0e99 0x8c3bc480d8046) (w 0x209e10a89648ef3 0x2e62b480b90ae9 0xba417c3a5070d 0xf9601183e907ca))) (q (q (w 0x7aa431c48508ed 0x21ae098841b033e 0x122a3b9c0230ee5 0x8c3b8448b8046) (w 0xbe011802e8ee3 0x723cbc0230f2d 0x8c00d401d8046 0x1e5601187948037)) (q (w 0x1fda3bac0230ee9 0x8c42547f78046 0x1e6e011879a9097 0x2432243c023090d) (w 0x8c48548778046 0x18a6011862890fb 0x1e4a30ec0230c39 0x8c48747938046)))))) (q (q (q (q (q (w 0x225e011897c90ff 0x27ba44cc02313e1 0x8c52948ad8046 0x8e0118a569163) (w 0x22d612b8183047d 0x22de066802f0206 0x22c20cfc19f0f4d 0x95c43e47a78a82)) (q (w 0x15043d3884b1173 0x96412b802e9177 0x23162628536917b 0x1fa20c5c18b0a01) (w 0x224a463c8a112be 0x23e2449c49711ee 0x24ba464c3ad0896 0xe8c1cc48cd84ae))) (q (q (w 0x86410b801a91cb 0x31c181802e91ef 0x83a481c3cf079a 0x127c50c49078296) (w 0x48408d816c9213 0x242e407840c8237 0x243626184c50a01 0x5c40b781a703c1)) (q (w 0x1404261893082df 0x8fa0a8c1510826 0x6ac0ef41a78d4e 0x14020d5c4e709be) (w 0x1402258c4b10966 0x1402259c4bd0976 0xd2c08584bb83a2 0x1a9e0e184e4897b)))) (q (q (q (w 0xe02486c08b1219 0x842050c3890142 0x3a4037490f828e 0xe843b6492d870e) (w 0x24be25b8a3e8edb 0x542498c0c90a01 0x20824aac283050a 0x255429e890d921a)) (q (w 0x1004262815092ab 0xa0c280415192aa 0x5460a8880292bf 0x54c10983970bd5) (w 0x14b4021880383ce 0x25541ff81510a62 0x2556209843c82a3 0x25322ddc80d0b75))) (q (q (w 0x21c280494d8176 0x25c61cc839b057e 0xe244bec05f0f11 0x158c49983d2936f) (w 0xd9434d837893a7 0x1f0c4eec8850d37 0x1d4a4f5c2a10ff2 0x242138c27104e6)) (q (w 0x96401740918202 0x1b243be872e84e7 0x16f431684f10de6 0x27c611a851c93df) (w 0x145a4f9c8bd0a39 0x104c27649f58a8e 0x281e4f8856293ff 0x286636e8a0d0e95))))) (q (q (q (q (w 0x289642689f107a5 0x289e39f82b50e25 0x293e39f88930e89 0x11ac3704a538e9a) (w 0x26643a3446b8e9e 0xa241fd83d09333 0xab4426802b0196 0x295e5038041007e)) (q (w 0x297e37d835f0df1 0x1c84530c35f0e59 0x1c0c24d86c694c7 0x1bfc43786c294cb) (w 0x29a609084ec94cf 0xaa4535c2e50709 0xc0406580df14db 0xfc1fd83cd0ac6))) (q (q (w 0x1c5a52bca57140e 0x22563988743112a 0xa22537c0df0195 0x281c52b803f0082) (w 0x257e142895e8513 0x281e085810307a1 0x295e01580cb07a5 0x29c6156884d140e)) (q (w 0x29ce0e881c908e9 0x29c253ac35f0e5d 0xa042804a25944a 0x4a253bc27f14e3) (w 0xac5364a798312 0x28944e980cb14de 0x10545394a25807a 0xb02512ca2514db)))) (q (q (q (w 0x28942804a7b8722 0x27fa512c2890d66 0x27c44e94a7d83d2 0x1acc2808a6d144a) (w 0xcc37c42898512 0x177e2ef82ac93e3 0xb94512c8fd0551 0x1041434a6d9382)) (q (w 0x1f9e3f3864e94ff 0x28e415a88e910b9 0x1d1c38a872f0e82 0x8ac3824a818e9e) (w 0xe641d589e69507 0x23a451c4a85873e 0x2a260e888fa950f 0xf3c4e68a6f14d5))) (q (q (w 0x8f41e94a6b879a 0x210c1444a8b88ee 0x2be057821c951b 0xa2614483e71519) (w 0x1a9a546c78107a9 0x28e438e46a783a2 0x1c1a547c71f0e4a 0x8f41ea4a918066)) (q (w 0x2a4e1fb8398847b 0xaa254ac1e909d9 0x61c23c4a97889e 0x7240e181b09533) (w 0xcac1f382ac9537 0x1cfc24b8744953b 0x29ac01f8932953f 0x9943804aa1879a)))))))) (q (q (q (q (q (q (q (w 0xaa419583cc9547 0x268c2804aa5939a 0x21324d1c3f507f2 0x1472553c3cd1542) (w 0x2aae1548aa991fa 0x4145374aad953a 0x2ac64e989c1155f 0xf4c559c02b0bf1)) (q (w 0xb9455882ad109a 0x2ab654e8aa7155a 0x132255acaa30a49 0x237255bc3cf0b2e) (w 0x23764e68459094e 0x2ae61e68aaf07a5 0x31455dc597005d 0x10540c28478957b))) (q (q (w 0x10540c58474957f 0x23ee42688fa9583 0x96a561c26b0dc5 0x23ec4e080e70b2e) (w 0x2a7415b851d09aa 0x237655688dd05ca 0x994454856f0459 0x23745548a96845b)) (q (w 0xd14499456f953a 0x23ee5588aa091bb 0x2a8629e88dd0799 0x52626281490879) (w 0x213423c89a90315 0x62e20886191086 0x12cc23a811f0879 0x12ce208839907f2)))) (q (q (q (w 0x1da423a81c70a01 0x186450083fd0a5a 0x1ed2556c9210822 0x27341548aa51566) (w 0x13323dac4490316 0xe145358ab7007a 0x4a2558c3cd060a 0x20cc3814ab38266)) (q (w 0x72c23c4ac58de2 0x13142f5447988e6 0x177c536851c958f 0xfec49983d31572) (w 0x27d22efca9d154e 0x177e2ef8a9d0ade 0x295e156884d14ad 0xb5c2598aad080d))) (q (q (w 0x1ed422d8a6b05ca 0x15bc14486190316 0x295a0c5c5df153a 0x14b456044b3953a) (w 0x29bc2a385630c33 0x12cc4e0851714d6 0x15bc0c5845305ca 0x199a0c5c5df153a)) (q (w 0x1094446813d00fa 0x16bc3c28763084e 0x1cbc37981ed0b6a 0x198c35687050e82) (w 0x125405982150f12 0x115407d81011342 0x2ab454983cf156e 0x3bc2b7828907fa))))) (q (q (q (q (w 0x147412382e91376 0x17c01f89330606 0x21344e682e51382 0x151c54e818b1352) (w 0x1f654e856f0a2e 0x1b9a077c5eb0a01 0x97c378418b84be 0x87e10f80ac85d3)) (q (w 0xf3c1e983fb1265 0x158e1828a328967 0xe7a2b7c9910e49 0x99437f45df8202) (w 0x1c141328a808bd7 0x25264a487068f6b 0xf3a326c64d0e05 0x125c2f549918f02))) (q (q (w 0x1bda519c5251546 0x79c2764a5784ca 0x2a8e09d84d294db 0x1f0609787c10c79) (w 0x1b72556c25f0dd9 0x210c28b47c18f82 0x2ade03e853f0f26 0x11e623c85630ac9)) (q (w 0x24cc2b1c03f14dd 0x1cb22b2cab913a6 0x2ae41c24ac9944e 0x268c2f885969597) (w 0x1bfc0ae86e28b2f 0xbc2cb80330d9e 0x114422280e71562 0xab415489c111f6)))) (q (q (q (w 0x13f427f854511fa 0x2adc54e85170a3a 0x1f6144829900fa 0x165e379826b1501) (w 0x1bca2f8ca790a01 0x63c12248fb84d6 0x29e613586ec9347 0x1c8a558c80b0de1)) (q (w 0x294447a4ab794ea 0x1d043a3812f092e 0x57437a48f58dbe 0x53c2804acd8dc2) (w 0x17c60f484130be2 0x1472567ca7d00f9 0x1f44818ad184ae 0x1404064824495a7))) (q (q (w 0x2b5e13586ee95ab 0xf3c18f80c7005d 0xa9c531431f879a 0x62411f8257005e) (w 0x2a4c55083fb0a02 0xa2422982e505ae 0x31c06481e9159e 0x2a8256cc07d0966)) (q (w 0x24bc2804aa18512 0x3241448aa107f6 0x12ce56c807d0966 0x148245ac8b5063d) (w 0x12cc4fa4aa1953e 0x7a414488b495b3 0x125c36d48b580fa 0x1fec20e812f0db2)))))) (q (q (q (q (q (w 0x23d427a862d0ff2 0x2b3c259829908d6 0x6f402e838288d7 0xccc3d583690f0e) (w 0x1ac42038731112a 0x1c5c3a186810cca 0x18dc2ae86330f0a 0x5040e9438389e6)) (q (w 0xe0e1c1874e8283 0x16a43c3c1150a9d 0x19e413785710c26 0x120c137803a912b) (w 0x70444a84970cf6 0x1e2c20c819d0a42 0x1ee43ee855d13b6 0x18ac31b87f90bb6))) (q (q (w 0xee278862d0c66 0x9bc135859d1125 0x1d1c3a08a8104da 0xe0c01d867f0d5a) (w 0x504280833307ea 0x91c11d84d509ba 0xaac185851d1132 0x11ac0aa844f152e)) (q (w 0x22d44bd83d31352 0x12cc03e82890532 0x2b4c01dcad9159e 0xe0e0f489a28557) (w 0xe0a235c1e9123d 0xaac1c1c5d50796 0xee01d807d0512 0x2b4c03e82890705)))) (q (q (q (w 0x239c564885c8557 0x1d3454f85210c8a 0x298c15387450e7e 0xa421c1c257005e) (w 0x1484325855d1562 0x74c0ea874d153e 0x82c1c183f50a02 0x13b44ff8123098e)) (q (w 0x145c29f84ff0a8a 0x26a406382390476 0x1f4144897b07a6 0x147412382ab0076) (w 0xec12b831e8077 0x1bba01dc07d0a3a 0xd2c272407d8fd2 0xd7c3954289867a))) (q (q (w 0x149218fc71f0557 0x52422d433d9562 0xe0e09786d28293 0x1f1c22dca330a41) (w 0x148424b807c8967 0x16761af871e89bb 0x1dd201dca9d0075 0x57437946ef830e)) (q (w 0x2a423eec7410dbe 0x4ec52948958c9a 0x22d636e873f0de2 0x23d6369813b0dcd) (w 0x252210fc01f043d 0x234c36f491f84ca 0x1d0442e874691a7 0x26a62d8839e9347))))) (q (q (q (q (w 0x291a494ca731251 0x74c49849db87ca 0x1402519c1e9048a 0x1aba529c27b04f2) (w 0xf941e74a8187f6 0x23ee47d874e952f 0x255a54eca9f0a45 0xe6a4abca9707ca)) (q (w 0x191a16ec39f05ba 0xebc4d04acf8c2e 0x9540f94ad38712 0x9bc4ad81f380d2) (w 0x1a843fd849d0a4a 0x1ff43fc865d0cf2 0x13cc31587b90c5a 0xe243e4851c92b7))) (q (q (w 0x4bc4ad47c987ce 0x1ff43e4871d0db2 0x1204279803b0c5a 0x1b64506812f08fa) (w 0x28bc508495b9056 0x186c30f85710ada 0x120a0cfc19f0906 0x28462b8861b10d6)) (q (w 0x1284508826f033d 0x18ac3dc87fd0ff6 0x16840dd86370aba 0x283418b86330f0a) (w 0x13cc31687f9083a 0x1cf436d819f825e 0x256c352867b0cbe 0xa64479803a8377)))) (q (q (q (w 0xd54517840e862f 0x842b385e50ea6 0x1b6e18183308cf7 0x10aa479c7751205) (w 0xba4adc011001e 0xc6420c4a11830e 0x79446688f295b3 0x99413586f90dce)) (q (w 0x24c41214adb84ba 0x10540f48a351252 0x1214479818704ae 0x8fc0638a109253) (w 0x233413949318482 0xd5c19842739262 0x67e22e819e919b 0xd5415183130831))) (q (q (w 0x102451785710bc2 0xfac1984a118816 0xd5e242830306ae 0x206c4ad8945033d) (w 0x18d43fc87850c02 0x67e279862d0c66 0x1b3c01782590a39 0xf8433d80330326)) (q (w 0x128c50883d707be 0x19ac3288521103a 0x1fe43dc86010d0e 0x13c4316862b0c6a) (w 0xd5c163819f0da6 0x6ec22c84850076 0x9cc0f28a78833f 0x149412e80330dfe))))))) (q (q (q (q (q (q (w 0xd5c278862b0f72 0x11640cf84850076 0x12c14a419f8376 0xebc524404b8092) (w 0xec28e83810712 0x6ec0cf83e7090a 0xf94481419f88b2 0xd54088840c8377)) (q (w 0xd5408743df8ea6 0xae4212410f8ea6 0x1794087440d8942 0x18a2010c0210ace) (w 0x11da087c41503d2 0x140418284ab047a 0x1d8211ec27b04f2 0x18040f7812d06ee))) (q (q (w 0x12842de85c30ffa 0x4ec2c781f70546 0x198c37988fb0fba 0x4bc39187410d5a) (w 0x8f4139427b8dbe 0xd5c163827b03ca 0x8f60cf84590076 0x12ac43186ef1515)) (q (w 0x42c13c8501060a 0x8f413d81e504e6 0x67c01d8357058e 0x67c36f891908b2) (w 0xbc12b8704847b 0x14741c480e7105a 0x11641ab823d07ce 0x8f601d819f0dbe)))) (q (q (q (w 0x159c19a85e307bd 0x7ba13dc97f0812 0x4bc342827b06ee 0x19fc33182c711a6) (w 0x1c8c44286df0d5a 0x16cc47386011346 0x4e43228649024a 0x1b7c22c88930a42)) (q (w 0x1d0411e8747092e 0x1f543e44139833e 0x1b7c09c812f0a42 0x8f43a384970076) (w 0x149a09cc19f0e82 0x1d043a384970b4a 0x67c45887050dbe 0x12443ba848509ae))) (q (q (w 0x6140d841398272 0x1f0c34d41858266 0x22a437c419f8542 0x9ee2f58524847b) (w 0xa8e278862b0f72 0x1c120a3c1470a01 0xad416943359152 0x11e02680470d32)) (q (w 0x61202ac1e700a9 0x1214479825703ba 0xf3c05b88d885a7 0x2af412b8a6e86af) (w 0xe2418184d50992 0xf3c1e6851d0a2e 0xdde242803b07ce 0x15ca1efc2490521))))) (q (q (q (q (w 0x251437c82c912fe 0x128c52b88a90993 0x64c2908525103a 0x67426445738eea) (w 0x22a437b88571166 0x256c31687f91036 0x18d430086330f0a 0x149429084a3103a)) (q (w 0x128e278862b0f72 0x149412e810f15b6 0x18ac3dc8521092a 0x1326227837709e2) (w 0x18ac3dc892904f5 0x9ee09c84c909e2 0x61c54c84eb0485 0x256c2b944c984ae))) (q (q (w 0x132429285eb1036 0x1fe43c287b90c02 0x18b4319862b0c6a 0xf9c1e283c709e2) (w 0x14722b9c4850eea 0x8de2758475046e 0xc0c19884db0a2d 0x97411b82730663)) (q (w 0xec2908525092a 0x13c431587b9090a 0x8f2139c573046f 0x13c431587b90946) (w 0x26b211ec44f04e6 0xbc0d1847509d6 0x136c26a80e70db6 0x8f428e85170712)))) (q (q (q (w 0x113c2b984850076 0x8f411b82a2847b 0x132211bc44f0ae6 0x8f63ba83c5078e) (w 0x8de09c823704f5 0xb2420580d704ed 0x17a4022860106f2 0x22a432286430c92)) (q (w 0x11741eb87750326 0x9ce15086ad0cc6 0xf3c05b826511b1 0x9cc19a86430af2) (w 0xddc39182d30e0a 0x4e422782370e2a 0x121411e89f284f7 0x121401d823d0662))) (q (q (w 0xf9c1398722847b 0xa8e11e833484e7 0x166430d82c90905 0x10640ce867f0cc6) (w 0xb4e09282a10f3e 0x180416989270e45 0xa8c32286490b66 0x9ec11e870504e6)) (q (w 0x121401d82370e2a 0x8de09c844f08ba 0x67c30f83e10ad9 0x215c0ce82c90906) (w 0xf841378612847b 0x120424f849d033e 0x221442b85210a4a 0x67e444819e84e7)))))) (q (q (q (q (w 0x9ee387885f0e21 0x1a9438f823d1165 0x1fe442f881b12b6 0x180431987850c5a) (w 0x18ac3dc827b0c6a 0x1cf4139871c847b 0x8f435086790cba 0x18ac3fc87b904f6)) (q (w 0x26da11ec4f10c5a 0xec139c51d048e 0x8f41f388b109ae 0x8dc09c84b3089e) (w 0x1064240819e847b 0x19143218125110a 0x198c39182a110be 0x113c38a86ad0cfe))) (q (q (w 0x8f43a387410272 0x243c2cb427b846e 0xe9405080ab0a02 0x22f411a89a10602) (w 0x14741c083cd0192 0xa8e1f383cf0712 0xa8c3da8781073d 0x16c426b838901be)) (q (w 0xf3c1e6887f139a 0x8dc11e8139089e 0x1ba151c27b07ce 0xe041c48259074a) (w 0x22c426b803b0a3a 0x26c436442d387ce 0x212a198c381074a 0xec4e984d70c72)))) (q (q (w 0xfe416987050662 0x239c2ae88250e5e 0xa8c42f86450c96 0x1d1c24b827b07ce) (w 0x8dc11e87410e2a 0x189a09cc139089e 0x60211bc7f90ffa 0x1b9a0c0c487095a)) (w 0x274c1c4423d86be 0x145c3fb879b01c2 0xf9c425827b856e 0x547)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(1,145138219417609),(10,136904701427881),(11,84627943643797737934209028),(13,11275534473),(14,13423018121),(15,13423149193),(16,479130534139281666633646671523600431890436),(17,130306960498860),(18,10920801280799883427865),(19,193141617416390632146481496068),(23,13691617436),(25,17047027771),(26,14942214005766452543494),(27,1396185709312139289),(28,210015244574767),(29,129758010237125),(33,1148540514956066990),(34,27985281092),(35,1477298332434505745),(37,21475344401),(39,27984887844),(40,25636626463),(41,1071986469458690235),(42,104465954169001),(48,169328817414163),(53,10182981046451145187346),(57,990909029500002452),(62,1720503712730833002),(64,103373414358607431060406296),(65,10256777031044749778962),(66,10256777044239291965458),(71,7896035226496384942232),(72,117659959255191),(74,1724912746170343449),(76,140204444623063),(80,990909029164458135),(87,534846016505812990894424621192),(92,65798368007487139863547262943834980356),(94,225328663380344676425614278660),(105,27918327870),(116,118761551593629),(119,1071983718733234334),(135,130857655845051),(140,10805821596),(141,1044933531653185672),(146,3449189),(150,20669898793),(156,76775940216085131269202047),(159,1324087980348211239),(160,8781505959783715651753),(163,927842139895029918),(164,5172628539734807906794770336891055),(168,140203236450487),(174,56629412683817),(175,162730472685576),(177,8597038522895112151190),(178,101716705083529),(180,20670750780),(183,72544109294885952004866184),(190,2150158261098418866105890958958610),(192,8892389100502855819420),(194,8707921652069246017705),(197,954863182198333499),(203,216059739160580),(204,175929175679008),(205,175926021562405),(207,1032467685241907846302811602948),(211,896326019355865056621791903851),(213,77380144857964063808143528),(221,8670969634171584471212),(222,175925887361063),(231,131405465313438),(236,1369121227842879528),(239,97318457409704),(240,131953275027628),(241,131953275011240),(248,1387155418434011165),(249,169330495225885),(254,9445854489602069692568),(271,614078712491900883347575062676),(278,571990141984653338),(283,27985092644),(286,116560447070262),(312,118477608298068373619736582),(313,1062970472634286201),(315,32947139636540034250833924),(317,9445818454210464358589),(324,9445818463006825767088),(326,1477237307928551432),(334,25692219484141622464217094),(337,140753663385813),(338,11953868503918762827842),(341,128657222615125),(347,140753663516892),(354,140204444549336),(356,193519751372873),(360,1477227411921223688),(366,1049460773398061206),(369,72846562344929316084162736),(372,131953609662523),(377,8560262144282467025032),(378,8855513644349823500479),(379,113262516822174),(387,119860459299015),(392,23622950944),(395,195728707903685),(397,128452353245149422426865732),(398,16107839691),(399,128657223483498),(400,128657693196491),(412,15348186509271125016646),(414,1720514711739875455),(426,1513254010252525640),(427,11585555198367851069499),(428,114912791199944),(429,131955422773452),(430,131955422757064),(445,1261089811427696648),(449,116559507521573),(454,572017629976821792),(495,175926021677104),(498,121510733455532),(518,1612358492499927119),(532,170434436251703),(535,28186763326),(537,15168135351),(557,1720503715952541823),(565,129205368488123),(568,2924855),(572,5152326321881675633144492078096586),(580,3416427),(581,15906726044),(589,46733405413401),(600,132507192058014),(601,1053968769125179513),(605,131405465510046),(606,16040845503),(611,1144046262788374758),(615,8120827936),(617,170428262178854),(620,1153058409979502793),(622,1720503712730832999),(640,13825851550),(646,1153058407294771353),(650,103916332523676),(659,210015244632123),(676,175925551824927),(677,968391031162069145),(678,1769950938648330244),(679,11807285334449135616032),(680,1787965337157812228),(681,14794631044877875544068),(682,229262671650852),(683,17180762173),(684,127558852591799),(685,130857655943355),(686,3547457),(687,20670021673),(689,113811936993429),(690,8634067138823836876949),(691,14499483139698522718212),(692,14610163604140780027908),(693,14794640053176776130566),(694,14942204997467551956996),(695,139652339761278),(696,14351918195407746891782),(698,14610172612439680614406),(699,229262671650857),(700,3416379),(702,3219733),(703,14647093112288856678418),(705,2285845),(706,3252503),(708,2547993),(710,3449113),(711,572017632728244265),(712,3186971),(713,21475319839),(716,213860715905028),(717,3252519),(718,128657088397399),(720,3481897),(721,121508518387863),(726,3285297),(728,126457461932231),(729,3449141),(732,3547445),(733,9408879927317589729454),(735,3449143),(738,169878707724330),(739,3416411),(740,1148521271623344298),(741,1071985919098699949),(742,2629943),(746,129758144315579),(747,71032620136623418419798216),(748,11990734953972924284934),(749,3481929),(750,25703448601),(751,999917328065093787),(755,8486475169637231820950),(756,3449173),(757,1035930177400258623),(759,3383639),(760,1040444776170946718),(761,210019204644991),(764,122608030023835),(768,3514721),(769,140204444598494),(771,9187446923243293974664),(772,140203706269759),(773,1153061706769293471),(775,1085494518957334697),(778,69825901224009),(779,3481963),(780,77682892812696235988861086),(782,8892402629447102455964),(784,20871340073),(786,2089281327771039405301756061679620),(791,1582161660512826952449269436645382),(792,9445818463007429746864),(796,103916332368027),(797,8560293671679284551816),(798,20670013481),(799,1531274456545697812),(800,8523817019),(806,131953878958207),(819,255041944849009795357267329028),(834,23891632173),(836,855786745484361755),(838,574474002033287802400930152614),(839,1153061708111470767),(841,1153061708111732943),(843,7010591510958326538409),(845,6896247071901274332291685681250308),(847,860289795624386711),(849,102265856147493),(851,9445818463005819003055),(853,8707709976289488437291),(855,1153061708514443471),(857,120960977461407),(936,972895730301067417),(937,14462598659850004201478),(938,193138595101778536932424335364),(939,2089281327771555914135819929124868),(940,1121523315708190921),(941,1148547112361484495),(942,8523817015),(943,66527836299302),(945,3383607),(946,3088695),(947,544992183921860649),(948,1148547113099509926),(949,188186834870841032338734891012),(950,999917329072120009),(951,1751936540138848260),(952,8781708649255677542556),(953,130307900022971),(954,14832853164),(955,15772475570),(956,140202699612334),(957,1396172513494884393),(958,1396163717401862169),(959,3481957),(960,102265051635863),(961,1148548761293119647),(962,3481959),(963,11807285334449135616029),(964,8120664084),(965,8120729636),(966,140203907727582),(967,140203907596495),(968,1121517267924459668),(969,1153058408503091386),(970,130305752391836),(971,131404995747998),(972,132506722295983),(973,132507057496213),(974,1121518367436087446),(975,195718774595620),(976,68623971403457890512896667250684116996),(977,1153058409308414153),(978,1148544913472209071),(979,140203907580091),(980,968391031363518614),(981,544992185599729686),(982,1040449725718405270),(983,2523141),(984,3383611),(985,1148538315932745878),(987,66527836299334),(988,3383679),(989,631421661544606689548570247354),(990,8191322753161133211806),(991,2924853),(992,131952670179387),(993,3416405),(994,991237),(995,3137657),(997,8120664100),(998,986406529182982294),(999,2548021),(1000,1153058408234655928),(1001,1121523864994226360),(1003,1153061708514517182),(1004,15905792068),(1005,1058466323385409690),(1007,25301082174),(1008,8523817022),(1009,20737679422),(1010,983045),(1011,1245189),(1012,25636626487),(1013,170432825581606),(1014,66524614721568),(1015,1071985919098437788),(1016,990910679573176521),(1017,119860996030522),(1018,3514649),(1019,16175177884),(1020,3416421),(1021,8523817070),(1022,3416373),(1023,2302073),(1024,1720568580225597519),(1025,71939609667253416863654063),(1026,21542436884),(1027,1153058409979633880),(1028,8120926233),(1029,139654083371063),(1030,140202699579566),(1031,23690469486),(1032,8781695141208057897161),(1033,1153061707843354831),(1034,1153061707843297487),(1035,8781695141208057634985),(1036,1121523864993988761),(1037,2916357),(1038,210015244574799),(1039,66527366266918),(1040,127006345191574),(1041,14361993221),(1042,1612349146651091017),(1043,7932955736241568293017),(1044,70730351792736862132076698),(1045,69827109412967),(1046,8523309097),(1047,968391031027605652),(1048,23624130592),(1049,210015244214327),(1050,5),(1051,828762948696875158),(1052,968391031161823382),(1053,9445818460806728736944),(1054,999919527357005982),(1055,8892402627248079429833),(1056,77380144830941916288123055),(1057,14832795845),(1058,140752119775435),(1059,1071984270166999215),(1060,9187383865151929393302),(1061,140753663336636),(1062,14228742341),(1063,169330495422489),(1064,9187302805307043135638),(1065,846779546229620799),(1066,8121057348),(1067,195720318197833),(1068,195718774595625),(1069,14315015698961427202052),(1070,1612358492768493638),(1071,210015244607591),(1072,153937332346902),(1073,1085498367852232874),(1074,175925820317728),(1075,20670013476),(1076,169328750338073),(1077,23893278765),(1078,175924880646176),(1079,175926021677081),(1080,8121057316),(1081,175942530482221),(1082,1071983720075411639),(1083,1076469725167837367),(1084,153933574250518),(1085,175925887369241),(1086,14832804012),(1087,140752388325595),(1088,14832050201),(1089,119860995883048),(1090,195720251088973),(1091,25692477770083851655233540),(1093,1612345296145539113),(1094,170428262178838),(1095,1396163717200535577),(1096,1751948085010939908),(1097,69826169856038),(1098,139654084378792),(1099,140753260478620),(1100,1153038615817199803),(1101,66524480307220),(1102,140203907711196),(1103,175926021685273),(1104,1441221703773937689),(1105,140203907711164),(1106,614088383898493834126666432648),(1107,15839494205),(1108,25636626491),(1109,8634076146023695745178),(1110,1153058408503091397),(1111,25637150847),(1112,140753663393979),(1113,66526158331940),(1114,9372026982013318119592),(1115,8043699253277631938715),(1116,121510330605755),(1117,140203907522747),(1118,13691756731),(1119,23958356004),(1120,7248248873),(1121,20671078436),(1122,1153061707843092655),(1123,571990141984759833),(1124,1148554810352115913),(1125,1121514519010992287),(1126,72846488485888830205403332),(1127,23623073817),(1128,8120508436),(1130,1153061708514156719),(1131,140203907670238),(1132,172627486793754),(1133,27717001271),(1134,131407344656581),(1135,130306155331784),(1136,46734143463449),(1137,9371630605862749847611),(1138,1121518367436087494),(1139,3449191),(1140,3137895),(1141,3137847),(1142,1612349146650828841),(1143,169330495225881),(1144,119860189896776),(1145,1058467972921122988),(1146,7822239234750920949799),(1147,136901614297225),(1148,1148554810352271576),(1149,1144050657008746559),(1150,13758865594),(1151,23891640361),(1152,70730351788226115544801439),(1154,1022421581568557210),(1155,8523224525002509721750),(1156,117572721930475793989894150),(1157,572017631990251552),(1158,9408915964910835843255),(1160,1121518367435841689),(1161,131957302050973),(1162,11585127268431583174682),(1163,8523251547150365376681),(1165,855786745484230699),(1166,1148548761561784510),(1167,1144016572147818555),(1168,1148547113099706558),(1169,14499559723433250127876),(1170,14228349077),(1173,170427993694255),(1174,118761551593624),(1175,140203907334319),(1176,71032472495102539003814066),(1177,128656686538949),(1178,1153058409375523029),(1179,27918327867),(1180,20670226461),(1181,1153058409375260825),(1182,14631485652),(1183,206724830806106),(1184,117661971996756),(1185,1153058407294886041),(1186,2883601),(1187,25300738089),(1188,1144016572148334655),(1189,6247190151800804193506147891724292),(1190,1845887460767726323996291728719876),(1191,1153058408234410137),(1192,1153058408100192409),(1193,46733405421593),(1194,130857387475110),(1195,8191340774156578160792),(1196,1022421581367271574),(1197,24025817095),(1198,15906439365),(1199,140201558532279),(1200,69823149604889),(1201,995415378645057725),(1202,7932955736791659724953),(1203,139652607492181),(1204,193520154026057),(1205,960747859315217389068165971972),(1206,990910129817288857),(1207,20670013460),(1208,8523395679932774727833),(1209,999917878961954969),(1210,999917329071923353),(1211,139652608196734),(1212,218259165069316),(1213,128657827389637),(1214,10000212028),(1215,23623016477),(1216,8120664105),(1217,75264192528649149941842056),(1218,1531274456545697817),(1219,8120868905),(1220,25692551566068445259808772),(1221,1040449724912705686),(1222,1040449724912951449),(1223,222854897851966020408559321092),(1224,8191345281054069194903),(1225,75263823580189798806503448),(1226,968378385838825625),(1227,193519348686880),(1228,9150639029325103300719),(1229,25234964487),(1230,20670750761),(1231,69824693100569),(1232,10403119253),(1234,19864559623),(1235,8781690634857772146863),(1236,8486502191234794717334),(1237,990912328101986453),(1238,1925298),(1239,1925303),(1240,175930383753241),(1241,238052790722585),(1242,210565000028185),(1243,990909029164195900),(1244,75263823616291722141278360),(1245,128106796474565),(1246,8523309081),(1247,9187559534669488111640),(1248,120411020501140),(1249,990910129816936596),(1250,990910129817329860),(1251,23622557717),(1252,141304291860606),(1253,8191345281055881461912),(1254,13624737989),(1255,990910679573160136),(1256,175926021586969),(1257,1053963273782206618),(1258,1896075923175432265),(1259,130304812990620),(1260,66526158225433),(1261,8080633281519486861468),(1262,59157542096640974749338833042957975556),(1263,126458804109511),(1264,8486506695384983208086),(1265,8892389116999288766630),(1266,990910129817362633),(1267,100065961246871),(1268,1148544913002586302),(1269,8458029751699583764580796968517636),(1270,855786745484386458),(1271,15348808079693894058046),(1272,1144030866068275284),(1273,129757137699003),(1274,1144050660902011100),(1275,14966595740),(1276,122607761555607),(1277,210470662272342588258800156676),(1278,1121515067961442473),(1279,1892530),(1280,1153061708111863998),(1281,1153058408301404313),(1282,1153058408234295449),(1283,990912328102305951),(1284,66524614721561),(1285,102266796236921),(1286,8121057321),(1287,2523181),(1289,21475344413),(1290,999917328266371222),(1291,120410819035284),(1292,136355549347948),(1293,1121523315305283753),(1294,10293625490892744949764),(1295,20871897150),(1296,8120680477),(1297,20871897143),(1298,109964384772282),(1299,1080990367828598855),(1300,9150553436196930125975),(1301,1148548761762881719),(1302,1148550411768807614),(1303,210015244001311),(1304,1148547112294277310),(1305,589325654989379256912983703718),(1307,140203907596478),(1308,1720444883825385534),(1309,7248240681),(1310,20669898772),(1311,140203907727550),(1312,10330568524683647590420),(1313,1040455772025438319),(1314,64382716206256697879199880),(1315,990909029500354716),(1316,12684820629),(1317,990909029164753048),(1318,8523364153085176234136),(1319,1080992568865447974),(1320,28253388836),(1321,113262516986039),(1322,1085498367583903945),(1323,900822188578897983),(1324,1121517267924459716),(1325,227056533954630),(1326,1153058409979240617),(1327,117661972774970),(1328,16107880533),(1329,16107880660),(1330,1080966175351545918),(1331,11806952137353191014462),(1332,1851559),(1333,576947161807529617883995259038),(1334,1851575),(1335,102265185853589),(1336,1148531167496462510),(1337,1062978719843868847),(1338,136353804124245),(1339,140201558532283),(1340,1035927978377003071),(1341,1004422027741298887),(1342,1892539),(1343,932350138709885086),(1344,1153061708514418895),(1345,94909827262544455701856282),(1346,9187478466035421986971),(1347,1616862092395864126),(1348,1062978718233256111),(1350,8191340768108592988311),(1351,115461787773155301506318398),(1352,139650460352638),(1353,1148538315999994054),(1354,1851579),(1355,999919528095088794),(1357,8707723493685574607012),(1358,14094393464882962882622),(1359,1080992568865448047),(1360,1720507014756221055),(1361,1396172513293557801),(1362,122060489162949),(1363,70730757630114233625125050),(1364,129757137707194),(1365,1062970471761879226),(1366,1035927976698961979),(1367,122608030015637),(1368,139654084345919),(1369,8338730057169554972838),(1370,1720503712999268458),(1371,136353804877944),(1372,990912328102264981),(1373,1071986469458509980),(1374,71939794188739549450199195),(1375,129758144315565),(1376,1071986469458526366),(1377,837769594772381754),(1378,1720507011534602367),(1379,140203236311215),(1380,1080990368769048647),(1381,8117553799512148492474),(1382,9371765736944066945092),(1383,3137899),(1384,129757137559725),(1385,8117544790662820954267),(1386,66196289538246061134823594),(1387,1053942376886517823),(1388,195719311499332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108267,get4 s2108267 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108267 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf42169c17f047d 0x72412043318196 0xdde11b8610866b 0x90a243c8bf0839) (w 0x135c28e44a383d2 0x251c37044c98a36 0x16e02d806a89b7 0x1d3c27984db0e49)) (q (w 0x176415244db8272 0x10742138369066e 0x3e40dc815b02b2 0xc44207809d012e) (w 0x1b2c08b8a0910f6 0x17c1238731075e 0xe2426489c50702 0xc5c26d837107ce))) (q (q (w 0x1e143fa86010aba 0x18cc31a86370ff2 0x1a0435884f30c5a 0x116416386e10e86) (w 0x221a0acc1390e9e 0x215c4bf82c9033a 0x18b431a87f90c02 0x1ac439288b309e2)) (q (w 0x1c5c3a786810cca 0x56609c8159089e 0x26da0adc3e704f5 0x91c0ad84d70076) (w 0x1d3c0ac83e70992 0x4c40cf41398272 0x4a20acc7f90f3e 0x172c0dd415b831e)))) (q (q (q (w 0x6e654f87fa833f 0x225a13dc5470a35 0xa9609c854707da 0x95c18bc6410e05) (w 0xa9609c8775054a 0x9ee152813904f5 0x151c28b8773062d 0x1d2c13d82a50272)) (q (w 0x6e609c81b90272 0x1d2a13dc3af0701 0x14620dcc1390372 0xf3a152c3eb117a) (w 0x26844e943178c72 0x136e4d083848993 0x13261c284c90701 0xa7620d829d0831))) (q (q (w 0xfb42b9c7730a35 0x4e43a645978916 0x1b403941398372 0x16961fb85348373) (w 0x170e3d5835f0e39 0x22722e5ca890a01 0x14dc1fe85cb078a 0x12a42a08a810a6a)) (q (w 0x150409c45cb8272 0x178e25485348bb3 0xfac0ee835909c9 0x29bc1c445e58eea) (w 0x172e24285ca8c27 0x290230dc2dd1351 0x186c1ea4627822e 0x186e1fb81070206))))) (q (q (q (q (w 0x12dc314c2830a6d 0x12dc30d85008ca3 0xfdc2d28a81145a 0x14d4268889c8cc7) (w 0x19ee06588aa89a3 0x28b41f683eb1202 0x17642e584d11502 0x12dc28046878272)) (q (w 0x1dd424885e48d4b 0x19d416481588bcb 0x251431687190cb2 0x56627886350c02) (w 0xa7c342836b0ed5 0x11f43fb841901a2 0x170c0068835113a 0x18b43fc815906d2))) (q (q (w 0x13c431a8601128a 0x1c241af870a82b3 0xc7c35285e502b2 0x198c34383fb07fa) (w 0x176415185cb08b2 0x18f436941598272 0x1c644c386d4863f 0x170c1af831e8b87)) (q (w 0x18b43fe82a314be 0x113c34383f709e2 0x56609c85d902b2 0x14d218fc7570855) (w 0x28b41408a810d4a 0x170e09c85d902b2 0xfec0ac88d50a01 0x4e42ec85c307fa)))) (q (q (q (w 0x1a84023869082b3 0x170e25b8536808f 0xada2e5c5410bc5 0x17660e48863078a) (w 0x1cbc151835f0e45 0x56409c85410cc6 0x67e182819e82b3 0xf3a2f1c27f125d)) (q (w 0x40c53745e58c26 0x1792309c3cf0712 0x1e04455468794d6 0x132c29e469185ba) (w 0xf3c08082dc8d43 0x3f408380b28db7 0x1e5c3dd85008ddf 0x1e223abc1d10c36))) (q (q (w 0x1d5c29c47618492 0x1ed615d8a928eaf 0x132a3ddc3490f75 0x2af23e4c03f007a) (w 0xf3406283030916 0x1f561f383cf0d0e 0x81e16e82071359 0x18c560847d0539)) (q (w 0x1a2c49c82490f12 0x1040fc86e70cda 0x186c03a869f04ba 0x1aaa345c2dd123a) (w 0xf7c095822903aa 0x297c355c8670492 0x1ff43ba850f0a26 0x14023eec25d0af2)))))) (q (q (q (q (q (w 0xa1410387dd0eb6 0x1f5429a853d0506 0x13c431b855d0c5a 0x81e09c815908a6) (w 0x1d412e81f90dc5 0x1a2e16e891d0d16 0x14f4289825d0d55 0xd7c37447dd8a6a)) (q (w 0x1fee52f818b04be 0xd5c3ba848d0fb9 0x81c3458a5f0ff6 0x15e43fe87f90faa) (w 0x157431587630c5a 0x56422984f10c6e 0xc5456c42078272 0x11bc546816286af))) (q (q (w 0x14bc1f68a6d09d6 0x5c35b41638272 0x1ebc44686e70cda 0xb7403a8501010e) (w 0x18b43fe82c702aa 0x18d43fa862b0ec6 0x1fec355452f89e6 0x1574381852f0d17)) (q (w 0x18b431b87fd0af2 0x114c289816309e6 0x81c26084bf02b2 0x1dd424683e70272) (w 0x14be4af853882c7 0xa4c0da80f102f9 0x16406a80f18522 0x1fec11582290f12)))) (q (q (q (w 0x15e42ae852f14be 0x13c4123862d0c6e 0xeec0b18757112e 0x4e410384bf08ba) (w 0x1dd40c983ed07ce 0x356569838080b3 0x297c0b1c7fb0455 0x13cc316857901aa)) (q (w 0x91c31c86db03ce 0x11b4276803b0a3a 0xf3c1e680b708de 0x81c0ac845300b2) (w 0xf7a02cc15908aa 0x75427886370aba 0x13b4093811d0362 0x14d4289877503ce))) (q (q (w 0x1c0c09c853d04ba 0x1ff4345417d82b2 0x1c0c31b855d0af2 0x144c0dac4f30c5a) (w 0x5f4143853b123a 0xf9c0ac8139007e 0xa1429e417d8eea 0xeee30d891c840f)) (q (w 0x6d428989010a75 0xfac1f6867b0eea 0x19ec10383bb07ce 0x56402c813902fa) (w 0x14f20bec3ed07d6 0x1a4453141b58506 0x164229817d0082 0xfb41f583e702b2))))) (q (q (q (q (w 0x115601f8a7e82fb 0x4e40be850f0a69 0x11be489851c82fb 0x81e10386390196) (w 0xeec3c0831708dd 0x58a18bc3cf05ba 0x1c0c279862d0af2 0x58c124870282c7)) (q (w 0x2dc06a8207062e 0x4e40be8aa7079e 0x58e0ac805908a6 0x1b8c37d86270d71) (w 0x1e04015830882fb 0x2184363420785ba 0x18d43fa82dd8e42 0x22403a831789e2))) (q (q (w 0x298c3dd86908777 0x4e41f383eb07da 0x56402c816308a6 0x81c3438a628273) (w 0x4e41e783cd068a 0x1640b187c908a6 0xf9c2f2405982b2 0x1bc455186dc8273)) (q (w 0x81e1a2830882c7 0x14be37c88610d71 0x189e369835f0da9 0x16602c81590e95) (w 0x168e1e685a307a9 0x140233dc7bb05e9 0x19ec29c468b8f1e 0xf9c43f467b8a6a)))) (q (q (q (w 0x1c7c24b87248d23 0x1c4424b87168db7 0x1cc424b872a8eaf 0xe642d885a2892f) (w 0x12fc28047d58736 0x1c9415087168fbb 0x186c34984ba8ff7 0x13f429c867b0a6a)) (q (w 0x1f7225dc0590faa 0x14e429a868f050a 0xac1f589908c37 0x281c19847dd8612) (w 0x21ee0198a5e8663 0x1b3c37b88e10d71 0x2444444c0330df2 0x112c44a48ab80b2))) (q (q (w 0x16443d88ab117f 0x18fc4d985ec9157 0x13f4033887f07ae 0x29841c587d5137e) (w 0x1d34389805903ea 0x114422687210e06 0x149a2f6c0591156 0x18fe37c8993136a)) (q (w 0x1bdc52b849b0d75 0x21ec2268a629157 0x238436548d380b2 0x2222480c7170dc2) (w 0x16446987d50756 0x2992444c059117e 0xeac45fc7211562 0x2224228844d0faa))))))) (q (q (q (q (q (q (w 0x17b62f6805911a6 0x14e428b89130661 0x2b41da43318a7e 0x140c05740ad8a12) (w 0x1a7c07e8071015a 0x13441f6895f050e 0x112c04c878f003e 0x180c29f853903a2)) (q (w 0x1c82038c0590bda 0x2be12e80ad94ca 0x14e403884571286 0x3f62f680590a7e) (w 0x1c0c39f862102c5 0x1c407e81638dba 0x113425d8a6280e3 0x1642f6807108a2))) (q (q (w 0x1c6424d86be80e3 0x122c2b240fd8df6 0xf3c1c080df0076 0x1e4c1f384fd070a) (w 0x142a02cc05900e2 0x1402038c3ab0436 0x26a41ea44bb850a 0xe9c2808103020e)) (q (w 0x140e22a853c89a3 0x17b639289bd0d79 0x2242310c21b0a0d 0x12dc268479386d6) (w 0x222629a85391502 0x14e434984c109a1 0xc22268c5350cf6 0x172c43f83d507d6)))) (q (q (q (w 0x126c35b467b9502 0x40c33d48918dce 0x180c29c81d1050e 0x14e4540895f0a7e) (w 0x17343be41d18a7e 0x1b9c38c86bd10de 0x2b410d81628b9b 0x744283853904ba)) (q (w 0xcc233dc0590a7e 0xbc430183451086 0x134417a83b5067e 0x23dc49d850503a2) (w 0xa143cb80590a0e 0x14fc29c86030cf6 0x74629f867b0c36 0x7b41af80670d7d))) (q (q (w 0x15bc29186450b66 0x14642708247092a 0xfb43ba87f703ba 0xcec0b282f08663) (w 0x20a41da883b0682 0x141c28282ad07a2 0x146c3fb848f01c2 0x17b2178c5450a2e)) (q (w 0xbc401983318662 0x16452f891f0a8a 0x18c41ac42f183a2 0x7743fb833f89d2) (w 0x8741f583ed0eea 0xbc426c850710fe 0xca178c54500b2 0x6a419f44d18a1a))))) (q (q (q (q (w 0xfb43ba87f70a32 0xcec0d5461b87d6 0x20a410d82070082 0x123c070850707a2) (w 0x151428b851b0fee 0x13642688a5e8357 0x16417881ab0c36 0x21ea0d5c54503a2)) (q (w 0x15140d582f194ba 0x186c43f41ab83a2 0x151402c81ab09b2 0x5b420a8a688357) (w 0x141c282821d05da 0x186c0d484e9035a 0xadc24285190eea 0xecc28242ed8a8a))) (q (q (w 0x151415b861b05da 0x186c26c82f105db 0x1642a281ab056e 0x238436e41ab83a2) (w 0x22fa178c6c70e26 0x298a19dc1d10356 0xcec44a821b1032 0xcee0d581d100b2)) (q (w 0x3f21e8c2650159 0x17b43a6826506be 0x27ac35d40fd94be 0x1a0c32786690d8a) (w 0x191432185b3109e 0x2a7c31f82490a4e 0xe2c1d3874d0e06 0x16410b850b01fa)))) (q (q (q (w 0x1dd40c983d70356 0x22540e8833b03ea 0x298a268c1ab03a2 0xcec0d584d11222) (w 0x134619184928677 0x134428e80e104b5 0x7440d580fc89a3 0xfc1d382c281fb)) (q (w 0x1e04065839b073e 0xf3c1e684d10052 0x3f619d81ab01fa 0x298a19dc8a10d7d) (w 0xd7c39445278356 0x86c44a45ed8e3a 0x16407e85271032 0x1d3207ec1ab03a2))) (q (q (w 0x1c0a0e8c1d10356 0x143c0c243d187a2 0x5941e787750a26 0x23dc051821d13ce) (w 0x168c18e884d1306 0xe9c1cd850b0a0a 0xeac1e881d08147 0x3f429380a30faa)) (q (w 0x28da051c0590356 0x3f635e8a0904ba 0x15ec2d4878700d5 0x9244c0886b0f26) (w 0x1ff431b855d0ff2 0x5961b584f50c5a 0x19cc32b80fd0126 0x18b43fe824903da)))))) (q (q (q (q (q (w 0x2a3a07ec71909ea 0x1ee407e872504ca 0x28c39184f50c56 0x6160518a7481fb) (w 0xdcc1ba886b13b9 0xd7c34c86750e56 0x1ff43d787c30ff2 0x1ff40f684f50c5a)) (q (w 0x61412484f50c5a 0x12dc25d40fd81fa 0x15043c78535146e 0x3f607e8a5e830b) (w 0x18ac3dc88a90add 0x3f42e58ab709ea 0x1d2a07eca5f0146 0x1fb207ec0fd0146))) (q (q (w 0x8a0d5c2630222 0xd1c53d4023835e 0x7461f38380835f 0x1872131c225123d) (w 0x104c43a431d882a 0x606014818086e7 0x15920dcc3e90371 0x1314401437586fe)) (q (w 0x3561f380d486ff 0xcf2067c8b7019d 0x251401045278a3e 0x29cc19183068043) (w 0x10f428081c908f6 0x205429a840105ee 0x12e42d284111402 0xa0e141837e8803)))) (q (q (q (w 0x1732194c32906b5 0x1804418435b8316 0x18f423e85b70a2e 0xd6c52e86d31182) (w 0x151412486bd022e 0x112c1d988f886b7 0x1514226862086ff 0xdac24c8624887b)) (q (w 0x218c38f449986d2 0xf143ba81a30932 0x228c352842b0b26 0x1e1452d85cf0a2e) (w 0x16d42d787fd08fa 0x10f4369863d1476 0xd6c1bf8709056a 0x151432b87190d2a))) (q (q (w 0x209224cc3fd07f6 0x297438482ed0db6 0x1514019844d0a1a 0xbb447488a885db) (w 0x1c6424c835b0e4a 0x213c31e86b485db 0x28ec313435b8492 0x254a24cc51708fa)) (q (w 0x140435f892f04ba 0xff41fd824906be 0x6a435284e48a1b 0x1dd41ac87f71146) (w 0x150c24c83eb07da 0xdfc21e83fb07fa 0xdfe07e82ed0a1a 0x192c2ae835f0675))))) (q (q (q (q (w 0x15bc28d85f3048e 0x2974131844d0662 0xcc21e80330a8a 0x297c07e82ed06fe) (w 0x3fc42440fd94c6 0x114431d84070212 0x2a8a176c3b30032 0x170a198c63d0f9e)) (q (w 0x3f42f6433b8a86 0x139c46f84e081fb 0x126642786ca86ff 0x2ada273c5d9125d) (w 0x162452040fd81fa 0x43a286c117111e 0x1494290825d092a 0x22f43fb8518821f))) (q (q (w 0x151445883eb07da 0x15ee27780fd0acb 0x298a152c2a50a2d 0x794428457b8af6) (w 0xa840978a508b13 0x44e089840a8b4b 0x170e37388f50fd5 0x17361fe82810a71)) (q (w 0x179a2e7c1e50415 0xeac488808907ea 0x17b60f489ac8bb3 0xa9230ec2f7041d) (w 0x114428245978b2e 0x294a318c3a70c43 0x244410c896507ea 0x22441b463b83ca)))) (q (q (q (w 0x5c60e281708c7f 0x193e1cc85b10799 0xf5233dc1ad0269 0x217c56b468393ce) (w 0x1a9654e8a79153a 0x8fa35dc8610d6d 0x21c28980410516 0xe641cd864f0586)) (q (w 0x1bc412e81f88d8b 0x16fc1e582450db7 0x1bc21e5c6a50c8a 0x1b6c0a0477d83f2) (w 0x31c08c80b502ce 0x27b205ac3d3124a 0xf1c289850f1536 0x1d41e580b50eea))) (q (q (w 0xb0c322839d0b7e 0xfd41fc86a50a02 0x131c08e81270d8a 0x90a05ac4eb0e9a) (w 0x1dd41e3851302fe 0x280c05a8a948283 0x86c40c84510bb2 0x22d205ac5ed0af6)) (q (w 0x17b42bd80b50c76 0x1cfc543885c816b 0xabc02a825d0e8a 0x9e434b41678732) (w 0xfe4280417f83ca 0x59c3a643c787ea 0x17b410b817f078e 0x80c11f41678af6)))))))) (q (q (q (q (q (q (q (w 0x193c282850b0a26 0x80e1cd81e508ae 0x28cc11f81a903c5 0x49c10182bb14a6) (w 0x10cc0f283990246 0x11f428881a68407 0x78c09381d2834f 0x12240d3851d04ae)) (q (w 0x8143a285210c86 0x1414285839d0282 0x10cc0f284570586 0x15ec1e3827907ea) (w 0x4dc5274141953e 0x84a0d3c2790b9e 0xcb415641d38246 0x13fc152832905de))) (q (q (w 0x6c0a081a705e6 0x1d342bd83c707ea 0xf1c13c81d3072e 0x79421981670406) (w 0x2d42f684c70af6 0xf3c01f83208037 0xe6c4f3808d07aa 0x59e212873e8283)) (q (w 0x197433c80170d85 0x239c54f8166834f 0xabc3a686a50c8a 0x5041fc808d073a) (w 0x17b42bd80b50036 0xd341f5835c8037 0xf2443f40b5879a 0x49c0b7824309fa)))) (q (q (q (w 0x2d418088bd0286 0x741cf808b0a02 0x10cc0f283ab074e 0x162205ac21702fe) (w 0x2d20a0c3950286 0x85c0bf8141078e 0x10640ce876a816b 0x1c4c150879f0562)) (q (w 0xd94442881b12fe 0x256c3a28721128a 0x21620a0ca9f084a 0x4c04d858b0ff2) (w 0x1c4c36386dd022e 0x1d1412e8a388287 0x1e1409186470426 0x1d41cf82af084a))) (q (q (w 0x79454f873f0286 0x84a0a1c57b0866 0x224c09b817f94a6 0x50c1fa83930e8a) (w 0x131c0f280b50e42 0xe9c3a6873f0756 0x2d62f6857b0036 0x49447386010281)) (q (w 0x1cfc35286450c92 0x1d3405a857b074e 0xf3a00dc5ed0036 0x179a05ac3d50642) (w 0xf443a641418112 0x28c1fa81410287 0x83a0a0c57b0036 0xe4c0a381d383ce))))) (q (q (q (q (w 0xfe41fa82170282 0x5062bd801b0146 0xf440a3c9010e49 0x78c10c881883c7) (w 0x6c2bd814108ae 0x78e10b89fc8283 0x22410c814d03a5 0x6c05183c707a2)) (q (w 0xe9c0f18a910af6 0x5062bd801b0282 0x7dc2c981bd0ea5 0x192c0cb85bf0aba) (w 0x1c4c45486150c8a 0x1aa433e86610de2 0x1cfc38182e90492 0x6c0a0874d0e42))) (q (q (w 0x25244718724829b 0x114403841978e0e 0x15ec0a688bf03a7 0x1b8a0a0c1410036) (w 0x22520a6c6cf0b1e 0x1a0a00dc1410036 0x5061cc839b0b62 0x80e09b812b02d9)) (q (w 0x81626e8a790a49 0xf52107c54514b9 0x159400d4279950a 0x137c0e281de854b) (w 0xcd412141c589d2 0xbbe2758212855b 0x1dd41e281810a01 0xfd400d8545056e)))) (q (q (q (w 0x15ec15280a307f2 0x1bdc2d286ce8303 0x116c01986450df2 0x83c26c894f028e) (w 0xa9400d857b0a8a 0xc241e942f38302 0x145c47e87f701c2 0x53437f43218a36)) (q (w 0x139424a8a910066 0x1fdc22685190352 0xfb43ba861b06b2 0x60426c832107d6) (w 0xfd400d82f30a8a 0x6e2bd82a50146 0x3c646c80f10451 0x9e20a6c3a713f9))) (q (q (w 0x9f417a8797068a 0x180c2cb85390b9a 0xfdc05183f70a7e 0x1412051c57b0036) (w 0x28c2a186631112 0x28e2bd801b07ee 0x14120c0c23d0dd1 0x6a411f423d88ae)) (q (w 0x1c3a0efc1df0342 0xd2421c42798eae 0xd0421a42a5886e 0x73c21a42f3868a) (w 0x29f405142f58872 0x53c08f8ad48643 0x1fa4373411f886e 0x118c5678522829f)))))) (q (q (q (q (q (w 0xbdc3cb84368653 0x60c121433585ea 0xd1c1a584348307 0x19142df81f8868b) (w 0xd7613f87a4869b 0x140453b84c5023d 0x2b1a08fc41303d2 0xbd21cac5010582)) (q (w 0xeb431043c58582 0x146c4568a4a878f 0x22b40e843c987ce 0xf261e483b10797) (w 0x14cc1e8c1030169 0xec45014287850e 0x14040e78170898f 0x2a5c1f284da82e3))) (q (q (w 0x136629f83c887cb 0x14da26dc1e713fd 0x130c28144dd8a7e 0xf461e8853c89bf) (w 0xf161fd83fd0789 0xfec1cac3fd0729 0x13f63ee85a289cb 0xbca27fc6a3083d)) (q (w 0xa8a179c3cd0826 0xb418445038a82 0x14f2299c4d1007e 0x1e243a545658c26) (w 0x235c29981388af7 0x29f41e689cd079e 0xfc1e844e589ca 0x13961f384e487a3)))) (q (q (q (w 0x1364160814905e9 0xff427284110ef2 0x135c23a414987f6 0x1da417b81c71402) (w 0xf1425c84110582 0xfec1fe87790292 0x184a0a4c4e50822 0x71e552892107ce)) (q (w 0x5262728a7d0292 0x1a1a160c3f70ac9 0x29f416084310bbe 0xfdc1e683cf139a) (w 0xbca160c3e70292 0xd743c1850107ce 0x32408f42f387ee 0xbcc26183e7079e))) (q (q (w 0x47e0a482c107ee 0xf4409ccaa50271 0xb0608f814907ee 0xe94103802d12ad) (w 0x27342f281010736 0x5241fb83cd079e 0x47e1f382c1023e 0xd740cf87830a01)) (q (w 0x71c25c841107ee 0x47e08f814907ee 0x146a0a4c3fb14ed 0x49c11f419f9132) (w 0x1ff40f68247038f 0x1d2c27584f10c5a 0x13640a4838900be 0x4c42a94207952a))))) (q (q (q (q (w 0xedc049806b0b02 0x17c1b580d7070a 0x1f143e582970f12 0x176c2ae872d008e) (w 0x13c40ea86330c6e 0x2264296874b1466 0xc2c1fb83fb06e2 0x8fc12381230552)) (q (w 0x13ac3bc82070312 0x136408f8149152a 0x9244db40d787ce 0x81e3a587030293) (w 0x17e214bc0d709b2 0x275a160c63908de 0xbce28b851b1226 0xa5c160c2c113a5))) (q (q (w 0x35e1f380d707fa 0x14040c48a77047d 0x140c06b418983d2 0x1254564842481af) (w 0x18cc3c2873f0a7a 0x1bc1d2827f09e2 0x285c0e885e501be 0x24cc01e83cf023e)) (q (w 0x37e02080d7079a 0x179425b827f0a79 0xf340208933007a 0x147206fc0df01ae) (w 0x140211dc23b0f2a 0xa5e11f88bd0602 0x2ac054816f1431 0x74422989a10246)))) (q (q (q (w 0x14744ae847d142e 0x8ec14b823509da 0x47c06380c903d2 0x136406f83cf079a) (w 0x273410340df81ae 0x136406b83cd01be 0x1d2a06fc3e70a06 0x35c26c86910a82)) (q (w 0xcdc18f40d781be 0xb3c52d805d00fe 0x176c15a87ab06d2 0x13c431586330f0a) (w 0x1ff43d786f10e5a 0x18cc2ed80470c5a 0x8c427f407f89e2 0x11cc23d847d02ea))) (q (q (w 0x18bc275821501f2 0x4dc0df82130422 0x341b583370856 0x1eac1678a5b00ea) (w 0xa641e980b7056a 0x24c1f38ab9142e 0x176c31685790ff2 0x13c431586330f0a)) (q (w 0x11c03f872d03ea 0x1cfc27886330bb6 0xf9c55c8a170532 0xf9c56583b70e26) (w 0x1b42458aba808f 0x11c18189cd142e 0xfdc298852d0bda 0x1fe06b84d9023e))))))) (q (q (q (q (q (q (w 0x11c03f83b70bad 0x14c41fb811f09b2 0x11e06b85ed0a5a 0x39c1e989cd142d) (w 0x145c28d848b01c2 0x1d2c06b83e7008e 0x2b42023c50309b2 0x6ec03fc3e7091a)) (q (w 0x26da06fc0d7008e 0x122c28e8247139a 0xf3c1e68139018a 0x37c02380d707ce) (w 0x11c2e584d90e96 0x3541e9404781ae 0x62206ac2a70646 0xfec02380d5117a))) (q (q (w 0xa9c4ed40d587fa 0x147445e825704b2 0x291a06ac0d5008e 0x37e01580d7854e) (w 0xe2452380e708dd 0xff416080f9808e 0xc3c20440d581aa 0x104c423411f862a)) (q (w 0x3561f380d48273 0x37c45e87d90a39 0xf3c0638a470532 0x6261f380d5008e) (w 0x6260c484d90e95 0x272a0ddc27f05a5 0xd0405a420784f6 0x3e61f380f88423)))) (q (q (q (w 0x134401f80290195 0xf9c1e783cd1266 0x35607c818901aa 0x18d43fa814902f9) (w 0x143436440f989e2 0x52638286f30e5e 0x17b402f89af01f2 0xf9c0e88a17075e)) (q (w 0xfdc06a804709b2 0x3e4103804681f3 0xb5c09c40f987ce 0xfec25c80ef0ef2) (w 0x186428b413987fa 0xff41fd81b90916 0x5f61f3804701aa 0x26bc0a4c8550291))) (q (q (w 0xb9423e89c100be 0x17b402382990076 0xfdc07c817d01aa 0x1f64560418989b2) (w 0x11602289ee840f 0x1bcc560825f08fa 0x81e14c82070e0a 0x292428e847d0291)) (q (w 0x5c40b1414980be 0x5241c282e7040e 0x5f40c489af0442 0xfec14c83e70bda) (w 0x35407c813907fa 0x4e626c83f7008e 0x1acc19a89bb01dd 0x248420884b90eb6))))) (q (q (q (q (w 0x11c15380d507ce 0xbc03f80ca81df 0x26bc304804480ff 0x147423e846d0742) (w 0xa40dc80e107ca 0xa6406a84d900fe 0xf3c07c8047054e 0x11609c83e7079a)) (q (w 0xf9c039805f0af5 0x8840b5816280e7 0x6b4276812100e6 0x26bc28e82470352) (w 0x164017848b082a 0xf3c02280c9018a 0x3bc15380d507ce 0x136402380f90272))) (q (q (w 0x11e0f38212808b 0x562022c5030089 0x8441ea40738882 0x31600c8a4480ff) (w 0x32e1fd83f70729 0x298a06ac8570e25 0x298a077c04507ee 0x1a8c45940f9808a)) (q (w 0x1cc3cc41218dee 0x3ba039c0ef0196 0x70c49740cb8bc6 0x12dc1fd854106fe) (w 0x4e6077807302b2 0x5942d481170a9d 0x1fe431e86850f26 0x1ff40f686370aba)))) (q (q (q (w 0x1be412484f50c5a 0x52632b86730e3e 0x11406580fd06be 0x80a0b2c07307ee) (w 0x6443381f703b6 0x1afc3fe87630c4e 0x2764316862b0ece 0x1ba412484f504be)) (q (w 0x1ca425b85410c52 0x59402287190df6 0x56409c80cb01fa 0x3bc1fb804500e6) (w 0xdfc16d88408033 0x7340e188070876 0x28c19d8543087e 0x11407784b70032))) (q (q (w 0x114390401987f6 0x13042a084e680e7 0x18ba00cc01901de 0x643bc40cb801a) (w 0xa440ca82268033 0x150429d40ef8496 0x6413f8721096e 0x172c0a44139808a)) (q (w 0x1c8c3908019008a 0x1e3209cc139008a 0xd7c09c4149896e 0xd740a4873e8273) (w 0x52439641598032 0x1b720b2c0190272 0x29405388ed02e2 0x1ef404686f108a6)))))) (q (q (q (q (q (w 0x109415787b30732 0x10400c835d007a 0x59413f891d092a 0x52427a86330f0a) (w 0xb720acc1590032 0x1fd4396816b8112 0x84c03a84f50c6a 0x56451581e5039e)) (q (w 0xf402080450292 0x56613f80190272 0x221a09cc1390e59 0x2214115819b049a) (w 0x18dc3fc85790aba 0x1c4c45984f50c5a 0x19f433087030e8a 0x2dc15e87210d52))) (q (q (w 0x97427e80b50f66 0x10400c80450f4a 0x27420b8c13902b2 0xea407786c703b2) (w 0x16a405a82c3016e 0x1d42cc87b30736 0x15e43b1855d03f2 0x1d9c316862b0c6e)) (q (w 0x1c0c37882e909e2 0x1c8433e86610e7e 0x4e40b881b3008a 0x3be00c804102b2) (w 0xabc3d9807502d5 0x6d424a8045084a 0x1fd431987850e7e 0x5c407784f10c6a)))) (q (q (q (w 0x1c0a077c0190272 0x2dc316857911b2 0x1fbc1f683cf09e2 0x1e94208825d0392) (w 0x52407784c102b2 0xb7c45241398032 0x1ecc1cd82c30752 0x1b4c3b181f900ea)) (q (w 0x1b9c27c87670c56 0x16602280590e3a 0xe6c16183a914c9 0x1d8c0fc80750f66) (w 0x16437884f10c56 0x247412e81cd0386 0x13040da813902ca 0x10400c814901de))) (q (q (w 0x5243a5405982b2 0x1b2202cc0590032 0x131430140ef8936 0x6402280590146) (w 0x6446b80f880b3 0x4e61af867481f3 0x52651b878f14ed 0x4f40ec87930b51)) (q (w 0x7dc551887307be 0x15740a486f904be 0x18ac31b87fd0ec6 0x1c8437384f50c5a) (w 0x11432b86730e3a 0x173434541498032 0xd7c0a441598a82 0x2214443414981f2))))) (q (q (q (q (w 0x56437d825f10e6 0x1fe43fe855d1272 0x1cb427a862d0c6e 0x1a6433a87190dd2) (w 0x6402281490cb2 0x1142ce414980b2 0x1d2a0a4c1490e56 0x52407e815982b2)) (q (w 0x3e402c8019008a 0x5264af86a081fb 0x1640a484bb146d 0x1e3c53141498032) (w 0x3f402280190292 0x30c11740f981f2 0x216c2ca8177049e 0x156a061c76f0aa2))) (q (q (w 0x1ca07ec4bf060a 0xd7c00c80f90b96 0x52602c850080e7 0x6407c85cb0e59) (w 0x21bc35e407380e6 0x5962e5874a81f3 0x21c03a8045062d 0x3241ea82110f9a)) (q (w 0x1640398a370a02 0x11aa0b5ca770032 0x5c6479825714ee 0x15e438182e911b1) (w 0x2d405b84f50c5a 0x243400c8a3702d6 0x1cc48e8a370996 0x1eca05ac01900b2)))) (q (q (q (w 0x5ae083810300fe 0x1cc02c8501016a 0x1aac38140b58032 0x18dc3fe85790aba) (w 0x144c28784f50c5a 0x100412e86b30eea 0x5c42e585011242 0x6402c8073016a)) (q (w 0x626212871c82fb 0x1bfa0cac17d0585 0x2ab4533419b8f6e 0x66e0cd87b7036b) (w 0x66a0dcc0871429 0x6e427986370aba 0x5c428082af032a 0x1cc48e849500b2))) (q (q (w 0x6560be80b50032 0x1aea07cc18b01f1 0x157429780f9111a 0x18d431b87630fea) (w 0x1d404384f30c56 0x5c428081950f9a 0x64022807300b2 0xb0c3d940f9816a)) (q (w 0x5f428080f90116 0x69a0c5c05900e6 0x88c09b8155085a 0x6e40f3820d0426) (w 0x1fd40c4818b058e 0x13c431986350f0a 0x3e404587b3055e 0x5f402c8501008a))))))))) (q (q (q (q (q (q (q (q (w 0x1cc48e84950032 0x1142e580ae81f3 0x5f43d982c30372 0x3e408380b502e2) (w 0x1cc00c80590a02 0x2bc53e84de815f 0x8244aa40b58032 0xafc26187b3016a)) (q (w 0x2d6057807313d2 0x294053816f0db9 0x1ecc1cc88ed026e 0x12541a4873f084e) (w 0x1e142298059123a 0x1e3c05a84f10c66 0x29605780730032 0x1c4c0c982a113b9))) (q (q (w 0x256c1eb87750cc2 0x1d1439f83cd0096 0x97400c878f0682 0x12c21487b28097) (w 0x157439080a504ba 0x1fe43e187850ec6 0x18b4319862b0c6e 0x2d402286f109e2)) (q (w 0x6405780730f1e 0x12c1d487b48097 0x502025c0af00e6 0x1ef2052c0450772) (w 0x6402580a50576 0x2d4057803f00e6 0xd241dd87b28097 0x1cc3c780451456)))) (q (q (q (w 0x29600c804b015e 0xd043d980890159 0x1eec48e825d107a 0x1e3c01f804b014a) (w 0x11405780730032 0x15e411887028097 0x11dc0ba84f10c5a 0x3f405b850f04ba)) (q (w 0x1a4c3ed875b1462 0x1e3c02584bf060a 0x12e05780730032 0x2963dd84551239) (w 0x562053c3411079 0x2be02580590032 0x14040b58a370e95 0x12c00c807300b2))) (q (q (w 0x29e01f80a6816b 0x29c3d9808901dd 0x1eec48e825d014a 0x1c8c0398019016a) (w 0x12c0578705008a 0x12e025801902ca 0x6429f88130291 0x1ce022804b0146)) (q (w 0x204c1908059050d 0x11405186030972 0x14fc29c8073050a 0x14e200cc0190096) (w 0x213c35c404584fa 0x1663ae86f08097 0x1ce07a80f303f1 0x1c92052c321032d))))) (q (q (q (q (w 0x86c05240a786c2 0x1cb2052c21712ee 0x2d639b80af86ce 0x101a077c32f07e5) (w 0x424079c4030032 0x3e6170801e81eb 0x1d5207ec3dd0225 0x1e72083c2b10566)) (q (w 0x151449a411393c2 0xfbc1544141889a 0xb0c4724149870a 0x566046803f0212) (w 0x131c22382170226 0xe8c1e389350a12 0x44e1d1811282cb 0x5ae4e083e71355))) (q (q (w 0xae037802b0551 0x24b41d184510292 0x7e437641498746 0x16fc473842514f2) (w 0x1d40b7c5210c8a 0x2a7c16183470f3a 0xabc29f874d157e 0x26ec52c850f0b62)) (q (w 0x7a40c14171805a 0x1914473816682fb 0x10141a18abe82cf 0x7420c1c0290916) (w 0xa424581830076 0x16fc558877c8307 0x6263a686a50c8a 0xe6403a80870306)))) (q (q (q (w 0x14fc1d18171073a 0x6242f68aa882e3 0x1b403a802f065a 0x21f452c87910226) (w 0x44a0b8c53f02e2 0x5240b881838112 0x5940a08451088e 0x5660ac81128293)) (q (w 0x2afc3a68a9f02dd 0xe8c03783850a1e 0xabc01780750a7e 0xa9c4fc88e5060e) (w 0x1054489416f82b2 0x46c1f8851d09da 0x2924046803d03c2 0x5bc01483f10f22))) (q (q (w 0x5044fc88e505b2 0x142c10b815902ca 0xa60a480710746 0xa41f389f91371) (w 0x524285821700e2 0xab414540298746 0x2360f488bd1262 0x46e32285b312dd)) (q (w 0x5be3a68703158a 0x17c4d0897b011a 0xe8c4e0816b07f2 0x2360ac82a70a7e) (w 0xe1420a850f08e5 0x22f40f4824082d7 0x5ac02f816f02e3 0x232c15383070746)))))) (q (q (q (q (q (w 0x101401e84cd020a 0xaec29f879d011a 0x6d20b5c1590f52 0x239c2ae8703084a) (w 0x17cc54f86450c96 0x4140b581710e9a 0xaec04684051196 0xa43d4879d055e)) (q (w 0x59429f8141054e 0xe8c285821702b2 0x2192014c14900e2 0x24b2046c249100a) (w 0xe8c0a480710052 0x296401587908053 0x142c10b8029149a 0xae0a480710746))) (q (q (w 0xfbc1d182a91259 0x85c0148a4d0056 0xe8c0a4850b00e2 0x1fa4135834c8053) (w 0x39407d81188057 0xd1c465861c81cb 0x2654044854b03ce 0x1baa07dc21912ea)) (q (w 0x98c561414184d6 0x6449e41599292 0x1ba20b5c56f02cb 0x231c37c416f8fd2) (w 0x5c637386bd0e4a 0x1fa432285bf006d 0x6260bc8228806f 0x8a40ba84130251)))) (q (q (q (w 0x97443382490256 0x8040ff85790ffa 0x20fc04384b08317 0x244c07741959316) (w 0x22ac19088f081df 0xbd20cbc71706e2 0x14720cdc3970212 0x6840b641a78916)) (q (w 0x68608b86c682db 0xe0a0dac63d0dad 0x6e612481eb06b6 0x70e29081c10a49) (w 0x3400781fb0cd9 0x7363dc88328393 0x110c0e7c41113c5 0x5140e741db8296))) (q (q (w 0xaf41dc41cf8886 0xbd20f0c39f0736 0x66c1cc41fb868a 0x5b4559419b873a) (w 0x63c25141338266 0x1b84551870682db 0x10a0c7c7430dea 0x10e40a8539118a)) (q (w 0x1cda0ffc81514ee 0x80e390820186c2 0xc8410042078642 0x8261b086ea8403) (w 0xd944398a1d0105 0x102c08b811103f2 0x1f9c4bf82c9128a 0x16cc2df86010aba))))) (q (q (q (q (w 0x1fa432286490c96 0x8240cb896704d6 0x2814318838b041e 0x17743f441978132) (w 0x65c37386bd0e4a 0x65e1078a050132 0xf5c1038209927a 0x1514390420f8642)) (q (w 0x43c5504211841e 0x83c2a282008443 0x5340b5420f8422 0x2961b880a506e2) (w 0x11441d689c90a09 0x11e2052c0a50e4a 0xfbc458414d939a 0x1dea108c8bd0a8a))) (q (q (w 0x1402111c8ff08e2 0x1a32113c4ab095a 0x52c22189170826 0x25341898462845f) (w 0x2f41b683c10672 0x1fe03f873a817b 0x8a40bb8179017a 0x16bc30b87b10456)) (q (w 0x1ac434086650b6a 0x24b205ec2af0e92 0x4cc00e82df05b2 0x4ac39281290322) (w 0x62c05e88670932 0x12f408187070492 0x183c19a849510ee 0x104c21c8437054a)))) (q (q (q (w 0x76c0a5844304ba 0x760f3822f042a 0x424398836700fd 0x10dc258808b0202) (w 0x104c0f382130872 0x110c0ed814b003a 0x1fe2238070803b 0x1462045c34b01e5)) (q (w 0x140205ec51712c6 0x426349868f0c16 0xaf43ac834b0335 0x96a094c3a7088a) (w 0xfbc19381c5041e 0xb62a280eb005a 0x6c00a85590439 0xeb416d80bd0032))) (q (q (w 0x6a4274833f0766 0x141c282802d005e 0x151428b851901d6 0x6e2af86cc802b) (w 0x1be2016c2751471 0x6e43f9413386c2 0x4bc20d860d0b72 0x1ad44cf86d282ef)) (q (w 0x51c0bb818b8d9e 0x646093843282ef 0x5de0bb81e50486 0x24ec0bb83a71279) (w 0x38c3ba802308fa 0x1414248887d0fee 0x24f2071c0150a8a 0x1dd407181fd0756))))))) (q (q (q (q (q (q (w 0x1514282849110fa 0x21f40b240e3802a 0x38c00a84910132 0x14dc085853481c7) (w 0x147c04c816a82cb 0x151410480e282ef 0x124443e877507ae 0x12c37c40e3802a)) (q (w 0x66e4ae83888097 0x146c3cd81771192 0x5de2a280e3002a 0xc220dcc8910dc5) (w 0xf4c0e2c3cf0686 0x7f60ac8a1e83b7 0x263a104c52512ed 0x24540b883d901ee))) (q (q (w 0x190c2d985790096 0x5644bb81b90c8a 0x1f94104805d001a 0x13bc0cb81fd03f2) (w 0x6e449e824701a2 0x123c07081db12ee 0x10f40bb8159090a 0x543fb851b14ba)) (q (w 0x12e2a280e31162 0x1e6c02583c70335 0x151400a80e30a36 0x146c12388c08097) (w 0x3461b386d480bb 0x11f4151805d0dae 0x38c00a85050746 0x1bf202ec04b0a8a)))) (q (q (q (w 0x99409940f784ca 0x4cc0ed80f68267 0x384458848f090a 0x543fb80e30a36) (w 0x24f207bc05d0a8a 0x1fdc070848f03b6 0x146c00a848500ba 0x1c22099c54501c6)) (q (w 0xd6c35c41719156 0x18342dc855d113e 0x1be20bbc2a10832 0x5c40c581771476) (w 0x11f407b81330756 0x38c28d82471162 0x1514282804b002a 0x2640a3401580ba))) (q (q (w 0xeac0b540f7876a 0x1414025801501ee 0x1c7200ac05d0a8a 0x4ce39980f786c2) (w 0x541d3805d02d5 0x21ea0a3c5450a0a 0x541d381470a3e 0x22c4025850500ba)) (q (w 0x15a200ac54501c6 0x20b437a404b92f2 0x844425405d8d9a 0xa8c05140e38a8a) (w 0x51e00a843f0a8a 0x6d437e4171927a 0x5de30887fd06ce 0xad444583670dad))))) (q (q (q (q (w 0x51c0b880e302ee 0x1baa0bbc015089a 0x5de0a3817706ce 0x51c0bb83670e65) (w 0x1ca20bbc015087e 0x1bec37486d50662 0x5421f844d02ee 0x1c320b8c17101c6)) (q (w 0x112c0b8870b06ce 0x14620b8c147002a 0x16f423e87fd1186 0x4ec13587eb0446) (w 0x1b943878717025e 0xb2c20e41778da2 0x4ec445812f02be 0x1e142d085bd0ff2))) (q (q (w 0x1fa4370418b8b82 0x26400a844d0316 0x23fa0cbc5bf0c8a 0x65c366801b0aae) (w 0x112c0b8809902ee 0x151400a844d087e 0x6e2de87fd0ff2 0x1b3c1b080e30da5)) (q (w 0x5422686d70066 0x264135877b028e 0x38c3fd8acc82ef 0x2642258177031e) (w 0x54226843f02e2 0x38c1b085c282ef 0x5422681470dd6 0x63c02e86e2831f)))) (q (q (q (w 0x5422681770dea 0x6e0b880990036 0x51c39980e301ed 0x1bfa02ec015087e) (w 0x1b643a1805d105a 0x10fc0b880990036 0x189200dc015089a 0x26c0af828d00f2)) (q (w 0x16dc2d085db0fea 0x18f400981170b6a 0x1b0434e86fd0e66 0xdac38686d70cb6) (w 0x12a02ec36706d2 0x27414f81d700ca 0x16843fa841d004a 0x45c2da85b70efe))) (q (q (w 0x1afc009812f0c7a 0x19d438586d50df6 0x17432c87270d32 0x54225843f089a) (w 0x6c4a880e3028e 0x289442540258a8a 0x112c4a8892d01c6 0x941d18545002a)) (q (w 0xd84360401b8036 0xd8438440258d7a 0x19413b404b8e1a 0x274096885f053e) (w 0x16cc3dc88ff083a 0x17fc2fd81250b1a 0x27c445883d70816 0x195c0978013022e)))))) (q (q (q (q (q (w 0x12c04c89770d2a 0x9421f81330896 0x220c2a2893d129e 0x5422681470036) (w 0x1e7c3df88ee80bb 0x1134441812f00ba 0x9400a844b0096 0x6c2a2893d129e)) (q (w 0x288c2e14025828e 0x26422689770dce 0x51c00d8133127a 0x1760128015087e) (w 0x1bac09d818b0fd5 0x4cc012805d06c2 0x2644bb88830096 0x10fc226801b127a))) (q (q (w 0x560a380150896 0x6e28c88fd0179 0x292012c53f03fd 0x6a025c6310a7e) (w 0x1aba00dc2f301de 0x14fc200405d87fe 0x91412c80cc80f3 0x1f2426581cb0b92)) (q (w 0x9f402285370696 0xf24190409983ca 0x2f61f384c8814b 0x1b7417c82ed0799) (w 0x147423e88ff08c6 0x209438980df117a 0x190c09288e70912 0x2a8439f8a9f0c8a)))) (q (q (q (w 0x1d341f3872d14fa 0x1bc206fc0150032 0x29f407d873f02ba 0x1b741d883810532) (w 0x541f380df0052 0x289c0b38aa081bf 0xeb43968a7d153e 0x1d3406f80bd0746)) (q (w 0x1d1205ec0150032 0x2aaa05ec0bd002a 0xdd44e083ad12ba 0x71206fc3e7017a) (w 0xf9c55c89a111fa 0x7441d880bd142e 0x26840e240e381be 0x147419181d10762))) (q (q (w 0x37c50b8ab901c6 0x225205ec3e7017a 0x298a06fc0190642 0x37a071c015017a) (w 0x2f405180e300fe 0x1d3401586f081bf 0x37e00a80de81c7 0x5405e83210285)) (q (w 0x204205ec0df0032 0x86c50d40df8252 0x12c421d40ef8762 0x3ee08a840e81ef) (w 0x50a094c0370e59 0xcd2096c7210402 0x1d407141338216 0x1fc53e864c81c7))))) (q (q (q (q (w 0x104c06f41478e9a 0xeac16240df888a 0x253446c415f828e 0xa7c14d84810f62) (w 0x18f42438a3b0b5e 0x1d1412e8249025e 0x9420080430e06 0x1aa433e86610a7e)) (q (w 0x51c00c87370e26 0x57c22386dd01be 0x10e1b38736804b 0x9406fc72d0032) (w 0x57e0128a60828f 0x7ac0b3c8db0b5d 0x1b40d34171825e 0xec405e83e71382))) (q (q (w 0x5c4123804302ef 0x3bc36e874d0e5a 0x9601281470e42 0x2c4377806d0231) (w 0x10ca058c20d0166 0x9437880b38826 0x57c39080ef0c9a 0x16ba012c1470e9a)) (q (w 0x22f40f68703039a 0x5dc02f82a7048e 0xd9c39b89c103a2 0x1bc41d9853f0e9a) (w 0x146c1f8889681df 0x1dcc43e85168233 0x10a08cc11904ae 0x3be1d980ef0796)))) (q (q (q (w 0x10a0a3c1e51359 0x1d343268147017a 0x3bc4a881e30a7e 0x3be1c58a630766) (w 0x27c21582af1071 0x1c842aa882f0c22 0x29414c873706c2 0x58c09d812f02ba)) (q (w 0x1cfc4a185090de2 0x74c36e83b3004a 0x206204fc0ef0e5a 0x7943a880b101f2) (w 0x1dea052c0890432 0x1bc4558833d11d6 0x34a058c74d0e7e 0x1c8412e812f046e))) (q (q (w 0x8640f280a5041a 0x1b741d980b10112 0x94077872d03a6 0x193404f853f0e9a) (w 0x74c04f853f0e9a 0xea04fc0ef0e5a 0xd9c39b81770a22 0xec410c850b12a2)) (q (w 0x9404f81830e5a 0xec40e880428077 0x52400f40438076 0x142c04f89f70c0e) (w 0x1cb407489730432 0x7e01d83b10086 0xec401481d10169 0xec44ce83868077)))))))) (q (q (q (q (q (q (w 0x8f2021c03b0dba 0x4ec0fb880b0a7e 0x29637886dd0e7e 0x2942de87fd0085) (w 0x7c1d8809f004a 0x14fc058403b8076 0x1b41f483848087 0x147c0718112814b)) (q (w 0x7c04f8025015e 0x27c01284568163 0x34c29f8a0281a7 0x2c61d880b10e9a) (w 0x1c449a80430db9 0x7c01283670e5a 0x10540a6401f8162 0x9405e83e70916))) (q (q (w 0x29400c803b013e 0x7e1d8801f0e6e 0x80a01dc3610e41 0x7e012801f0146) (w 0x22a438140258d8e 0x1c60f3863e8087 0x1d3204cc0190131 0xe8c079409f802a)) (q (w 0x15d41388188814b 0x1c0a058c5510a9a 0x18c0f740d3802a 0x3a6517840a81c7) (w 0x3be1cb8a430a41 0xa07cc6a30839 0xc4c1bc82d500ce 0x16642b0885b0632)))) (q (q (q (w 0x1e2c42b812f0262 0xc4c01340038542 0x332013c4090816 0x104c0fd41018202) (w 0x21e1ce8399010e 0x269a089c03301a5 0x10ea09dc15305de 0x16f20a4c4430296)) (q (w 0x6fc212414d8aee 0xcac154415d8856 0x5c6538853882bf 0x20320bbc2a9070d) (w 0x60e29a853704fe 0x6261ed834f0811 0x62e02889090a41 0x63e29f80bd0035))) (q (q (w 0x20340cbc0bd0169 0x1254301853f0c52 0x294284419b8e9a 0x7c178821d0e42) (w 0x1114223819b02ca 0x180c0cb853f07fe 0x63a052c4950e9a 0x60c05284570052)) (q (w 0x29624a874d0a7e 0x11441d3821d0a11 0x1d3429f819b014a 0x25aa052c197003e) (w 0x5840eb818b01fa 0x15542cf85fd0c86 0x1cb400983a3025e 0x198435480250dba))))) (q (q (q (q (w 0x111438984470cfa 0xd843908367153e 0x1d1405280bd0e6e 0x26f405987028027) (w 0x872052c025153e 0x29400f87d30052 0x2f439b803b0026 0x9405286f10252)) (q (w 0x60c49a80ac814b 0x137412e853f003e 0x1d3424a8019016a 0xe1a009c013014a) (w 0x2961d1879102be 0x1372056c3470c05 0x33205ac6030266 0xf9c28e40cd8206))) (q (q (w 0x4a62b985168207 0x133a099c1690709 0x26a024c049009a 0x54354404d8ffe) (w 0x25c2024c0490d5a 0x2b405a409b901a 0x111c20884b9086a 0x1cdc00a8738815b)) (q (w 0x34008838e816b 0x3c008881e82bf 0x5433e400f8cfe 0x1c2007c00f02c3) (w 0x45c0264071842a 0x2032006c00b001a 0xea4043404d8ca2 0x722043c449057a)))) (q (q (q (w 0xb420b2c4f70eca 0x2692005c00b0022 0x19fc27986330b42 0x5844cd401182c2) (w 0x21c00586708307 0x19e431985db0272 0x443358673001e 0x34334400b8306)) (q (w 0x58433f800b0273 0x18ac2f7815e8017 0x19fc044867509e2 0x58433f813902c2) (w 0x584006867e82bf 0x794454866e801b 0x343348215120e 0x57c279862b0f72))) (q (q (w 0x58433f800f0cf2 0x34008866a801b 0x25d4141809a801b 0x3c33c800b074a) (w 0x1a040b0867f0272 0xd9c33b400b801a 0x19d400686810032 0x58433f81650016)) (q (w 0x3620981948017 0x1912007c0150de1 0x12442d401193aa 0x57e02485668273) (w 0x15b20b0c0490ad1 0x1242a941658092 0x2c02480348307 0x2c024856a806b)))))) (q (q (q (q (q (w 0x1240058570831f 0x2c0248574832b 0x2c0248752832f 0x69e005876e8337) (w 0x15320dcc00b0aa1 0x2c00041bf8016 0x2c02489888003 0x7260248922838b)) (q (w 0x199a0e5c00b0b31 0x2c3d041cd8092 0x2c4bc41d18092 0x12400580b883af) (w 0x2c02489088173 0x2c024894c83b7 0x124005869a83c7 0x86005802083f7))) (q (q (w 0xa7200bc00b002d 0x9da0fec0490016 0x2c4a541ff8092 0x80e00587928403) (w 0x30a065c0490195 0x27ea061c0490016 0x41a104c00b0092 0x2c2083c00b0092)) (q (w 0x62a058c00b0092 0x9a0c5c00b0092 0xa013c00b0092 0x4e2001c00b0092) (w 0x69c09c400b832a 0x75c1ee81608093 0x1b4076420d8786 0x1b8445486ce81db)))) (q (q (q (w 0x123c15388cc841f 0xffc3b6421187de 0x23e0f3808e8433 0x4fa01fc03f0585) (w 0x3ca09fc1970b36 0x2d201ec041007a 0x2d649f804189de 0x5f210dc585032d)) (q (w 0x21f41f388bd019e 0xfc43fb40cf87de 0x18c034804882fb 0x203421888e480c7) (w 0x1dea034c4c5126a 0x70c0cd414d829a 0x1fa4372422380a2 0x8de1b080408463))) (q (q (w 0x5c211dc4a10445 0x17646a805d101a 0x7e2066c0cd0485 0x127439e417180ae) (w 0x1ee4074423d903a 0x3a631a86010c56 0x92e3a080150e7d 0x227c0b080570afd)) (q (w 0x18ac3b1887303f2 0x1ff40f686370aba 0x1cc149424f8c5a 0x1574315876304d2) (w 0x99c0fb40738c6e 0xd84391413d827a 0x11dc119851884c7 0x12d4242878f0686))))) (q (q (q (w 0x8ce140827f0a02 0x1d02138c8b90f4d 0x110417586df029a 0x1a9c2708359089e) (w 0x536379825d096e 0xe7c1cd83a1007d 0x6439c83670e5e 0x140434f810b11ae)) (q (w 0xfe0be8455029a 0x257c085c2890f1d 0x5f413888fd007e 0x28da01fc87d0352) (w 0x12dc1b3872f101a 0xfc00c8739147e 0x10ac0ae813e807f 0x56e0f4815a829b))) (q (q (w 0x12542578a5b0e65 0xccc0bc80ca82bb 0x9744af889f0452 0xdac1c7815d0a6e) (w 0x17bc2bc87270a82 0x18dc2ae85930c56 0x32e0fa862d0492 0x80c20c811f0271)) (q (w 0xa440ea810b08fa 0x1ff4300855d10e6 0x18b431a86370ff2 0x196c12484f51442) (w 0x194440687270dfa 0x97402087390a82 0x8fc18512be 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220456510701572),(1,881516078767467093850547519492),(5,23576857594774246886965252),(6,1085494518219350169),(7,16711598134),(8,1724939137335353417),(9,136905305702511),(10,2040049),(11,10330559526830778556420),(12,2089179),(13,9445813958307351265466),(14,9372031483960523825278),(15,16712073369),(16,7139601322103763619566659205013508),(17,15906611389),(18,16712073240),(19,106389493930669485815332868),(20,136903627808937),(21,8523276310),(22,14093884488297558270007),(23,13691617436),(25,17047027771),(26,222656339492894),(27,69824827285529),(28,210015244574767),(29,16107864155),(30,14967029935),(31,633902378285785682938703618168),(32,16711893082),(33,210022828556415),(34,1153061707239088311),(35,104465886920854),(36,2804202360970393305092),(37,1121514518205505662),(38,9445881516150388089015),(39,27984887844),(40,25636626463),(41,1071986469458690235),(42,104465954169001),(44,131953610186873),(45,1243039678521868309),(46,1153061708514386107),(48,169328817414163),(49,3136288802389140611076),(52,77380661416341573411201237),(53,10182981046451145187346),(56,118209782292633),(57,207261968818207),(60,1148554809949610199),(62,1720503712730833002),(63,1121523315238051993),(64,103373414358607431060406296),(65,10256777031044749778962),(66,10256777044239291965458),(67,1040449724912836761),(69,131406606549150),(70,32439284269076),(71,963871487609323672),(72,117659959255191),(74,1724912746170343449),(76,77380661375806427918459063),(77,9408879927867479539865),(79,17047691390),(80,990909029164458135),(81,136904634491092),(82,1121514519011066004),(83,139652204839003),(86,1148554809949610153),(87,16107880539),(88,52174369245524134358627785199281389572),(89,15503679671),(90,25234718810),(92,980472087971674499862600310788),(94,16712024283),(97,52174369275237717837386863510282190852),(98,64382716246792943017574548),(101,62645041912566084975302985165597884475),(102,65893504672012993299824796),(103,995412628188053660),(104,117659019206696),(105,16711630906),(106,1603413422161887317),(107,990909029768831132),(111,17114726614),(113,169330495225875),(114,12684894363),(116,207266465415199),(118,66498779238544706291056793),(119,945856013819046017100032434303),(120,53175488770482672987773862839335485458),(121,122609909481630),(122,122609909481623),(123,8892375605648435757214),(124,1603383733200126010),(125,23622975517),(126,193520153632793),(128,119857237680279),(129,129757070663868),(131,31132533399492327167377412),(132,1153061708111732919),(133,9445881516151260438704),(135,210022493020287),(137,139654688358568),(140,140753260683451),(141,25703178260),(143,77077913312965872502366298),(144,7379535391381609160762),(146,3449189),(148,140753260740795),(150,1144051210657628312),(153,1387229646006427708),(156,1747438439814627332),(157,71939609554649681814216854),(158,170431214968879),(159,2877935295170020171806),(160,981884782848458815),(161,1144046260976042136),(163,15772115127),(164,8892402627246200119465),(166,108202661236107752769912862),(167,1720491618102927444),(168,140203236450487),(172,139650460467263),(173,1058470169796722852),(175,1769956437951479812),(176,1783467236833591300),(177,1080990366889853096),(178,1823999633479925764),(179,20737679415),(180,20670750780),(181,14363033726),(182,129205234262170),(183,1720492717614555222),(184,1396149973036474387),(187,972894631192232084),(191,7600900832115914227862),(192,117661972742198),(193,1805985234970443780),(194,140203907596471),(196,193520154042445),(197,213880648228971),(199,220457316237342),(200,12550856875),(202,213860246470686),(203,217708537167902),(204,175929175679008),(205,215509513912350),(207,1153042465181704379),(208,16107372577),(211,213859440934916),(213,66524480495647),(215,122610110759111),(218,1387228543272566843),(220,218257487446020),(221,9408686257138100986029),(222,175925887361063),(223,216058464190468),(225,25636626479),(226,382848852367228932),(227,1022421581635739826),(228,1769965786551910404),(229,26106044420),(230,31133049908326391034822660),(231,132506923622569),(232,1022576859644918002380381036548),(233,1121514518205505689),(235,26642964484),(236,1369121227842879528),(237,1751970081485447198),(239,7010605019008362463400),(240,74961924211786391649190038),(241,27505866598602031528894468),(248,1387155418434011165),(249,169330495225885),(253,102762089251000796739633156),(254,1603340846676279314),(255,4021867631413578399748),(256,762596454077246605652605943812),(257,26106060804),(258,1720503715952509055),(259,136905305522363),(260,3136257265096047345668),(262,104575441046401095313866756),(263,1720514708115882024),(264,1085484621943619785),(268,1148536116775346377),(269,153387106943006),(271,614078712491900883347575062676),(272,1720507014487433343),(273,215529915670606),(275,132507192090782),(278,571990141984653338),(279,8892371076209278599337),(280,1720485021033160776),(281,9445881516151193198779),(283,16711893077),(285,1765621069173874791),(286,14094366441079263060047),(293,15436021862),(295,933432179867572989856397361156),(305,136353669906523),(313,1062970472634286201),(316,9371999958214516793416),(341,128657222615125),(347,140753663516892),(356,193519751372873),(369,72846562344929316084162736),(377,1153053461707456698),(392,23622950944),(397,128452353245149422426865732),(398,1085498367852109980),(400,136903896236219),(404,4685968450062046019646),(426,1513254010252525640),(427,23891517517),(441,130857387475127),(443,24092778532),(445,1261089811427696648),(454,572017629976821792),(518,1612358492499927119),(535,28186763326),(537,15168135351),(557,1720503715952541823),(580,3416427),(587,9371999949412451016790),(588,11364338347281776025660),(589,46733405413401),(593,103366643761306),(600,132507192058014),(601,1053968769125179513),(617,170428262178854),(621,1892535),(622,140204444598462),(640,13825851550),(650,103916332523676),(659,210022828523647),(663,10331131546663133855766),(676,175925551824927),(677,968391031162069145),(679,11807285334449135616032),(682,229262671650852),(686,3547457),(689,113811936993429),(699,229262671650857),(700,3416379),(702,3219733),(705,2285845),(706,3252503),(710,3449113),(712,3186971),(713,21475319839),(726,3285297),(729,3449141),(733,9408879927317589729454),(735,3449143),(738,169878707724330),(739,3416411),(746,129758144315579),(749,3481929),(756,3449173),(757,1035930177400258623),(758,1925307),(759,3383639),(760,1040444776170946718),(761,210019204644991),(768,3514721),(778,69825901224009),(798,20670013481),(800,8523817019),(808,1153061708514123951),(829,12684951717),(834,23891632173),(836,855786745484361755),(848,631421964218832994419017760942),(849,102265856147493),(936,972895730301067417),(942,8523817015),(943,66527836299302),(944,8120655892),(945,3383607),(952,8781708649255677542556),(955,15772475570),(962,3481959),(964,8120664084),(965,8120729636),(973,132507057496213),(977,1153058409308414153),(982,1040449725718405270),(983,2523141),(988,3383679),(992,131952670179387),(993,3416405),(995,3137657),(997,8120664100),(1000,1153058408234655928),(1003,1153061708514517182),(1004,15905792068),(1007,25301082174),(1008,8523817022),(1009,20737679422),(1010,983045),(1011,1245189),(1012,25636626487),(1016,990910679573176521),(1018,3514649),(1019,16175177884),(1020,3416421),(1022,3416373),(1024,1720568580225597519),(1028,8120926233),(1030,140202699579566),(1031,23690469486),(1035,8781695141208057634985),(1037,2916357),(1038,210015244574799),(1040,127006345191574),(1041,14361993221),(1042,1612349146651091017),(1043,7932955736241568293017),(1045,69827109412967),(1046,8523309097),(1050,5),(1058,140752119775435),(1061,140753663336636),(1065,846779546229620799),(1066,8121057348),(1067,195720318197833),(1071,210015244607591),(1072,153937332346902),(1073,1085498367852232874),(1075,20670013476),(1076,169328750338073),(1077,23893278765),(1078,175924880646176),(1079,175926021677081),(1080,8121057316),(1081,175942530482221),(1084,153933574250518),(1086,14832804012),(1088,14832050201),(1090,195720251088973),(1094,170428262178838),(1099,140753260478620),(1101,66524480307220),(1102,140203907711196),(1103,175926021685273),(1105,140203907711164),(1107,15839494205),(1108,25636626491),(1111,25637150847),(1114,9372026982013318119592),(1116,121510330605755),(1117,140203907522747),(1118,13691756731),(1127,23623073817),(1128,8120508436),(1132,172627486793754),(1134,131407344656581),(1139,3449191),(1149,1144050657008746559),(1150,13758865594),(1151,23891640361),(1154,1022421581568557210),(1155,8523224525002509721750),(1157,572017631990251552),(1161,131957302050973),(1165,855786745484230699),(1173,170427993694255),(1177,128656686538949),(1179,27918327867),(1180,20670226461),(1184,117661971996756),(1192,1153058408100192409),(1196,1022421581367271574),(1198,15906439365),(1200,69823149604889),(1204,193520154026057),(1206,990910129817288857),(1209,999917878961954969),(1210,999917329071923353),(1213,128657827389637),(1214,10000212028),(1215,23623016477),(1218,1531274456545697817),(1222,1040449724912951449),(1227,193519348686880),(1228,9150639029325103300719),(1232,10403119253),(1239,1925303),(1240,175930383753241),(1243,990909029164195900),(1246,8523309081),(1249,990910129816936596),(1250,990910129817329860),(1251,23622557717),(1254,13624737989),(1255,990910679573160136),(1263,126458804109511),(1266,990910129817362633),(1273,129757137699003),(1274,1144050660902011100),(1275,14966595740),(1285,102266796236921),(1286,8121057321),(1287,2523181),(1289,21475344413),(1292,136355549347948),(1296,8120680477),(1300,9150553436196930125975),(1310,20669898772),(1322,1085498367583903945),(1323,900822188578897983),(1328,16107880533),(1334,1851575),(1338,136353804124245),(1339,140201558532283),(1340,1035927978377003071),(1342,1892539),(1345,94909827262544455701856282),(1352,139650460352638),(1354,1851579),(1360,1720507014756221055),(1367,122608030015637),(1368,139654084345919),(1370,1720503712999268458)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108267 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x21b418882610041 0x6d2010c11710de 0x271c01086c1018a 0x219c0f6870d00be) (w 0x18042ae82b50572 0x18dc065871b0ffa 0x13d41af862d0c6a 0x1cd407a80ff0492)) (q (w 0x1ccc25484b50116 0x1c9c08f87d70a6e 0x196c3288185101a 0x1bf42a080410e72) (w 0x76410185a88043 0x21cc1488157037a 0x1d8c2ae886709a6 0x18b431586370ffa))) (q (q (w 0x97c32d872709ea 0x10439c82490dd6 0x7642d68586818b 0x55c0de80570106) (w 0x2234439829110de 0x84375825f09a6 0x7b445485930e76 0x1ee43b1855d10ce)) (q (w 0x18b431586370ffa 0xe2c27986fd0492 0x1cea065c0410e72 0x18ac3dc88a90042) (w 0x1ce406580c509ea 0x1c6a010c6fd0082 0x89401040c586be 0x9a40cd40218e6e)))) (q (q (q (w 0x3fe3ef80b48197 0x14da067c3f1019d 0x47e25485410466 0x3120abc97f03f9) (w 0x150402e87271176 0x1cec01086fd0e6e 0x18207fc0ff018b 0x21840e4808504a6)) (q (w 0x21e4030808482bb 0x3ec1f1417984aa 0x5020bec3550812 0x8437e80ff0166) (w 0x217c39a40ff818a 0x31405a862b0f72 0x28a20dac0ff0e66 0x4fc109820b02aa))) (q (q (w 0x9740a0826b03ca 0x207402880210dfa 0x31407f87330072 0x2d431587b90082) (w 0x7440404141826e 0x108c0a0813f0e4e 0x196c29287e90a42 0x20740cb85850bde)) (q (w 0x18ac3dc80510072 0x3fc39980c5016a 0x3161b581cc816b 0x1214029c41500a5) (w 0x2d43af84950e6e 0x1bf407f8733036a 0x8602087390042 0x102407d83570271))))) (q (q (q (q (w 0x36c12a81ec8083 0x2d6188840b0272 0x9bc13689970069 0x120c50981150c3e) (w 0x7740d8403583fe 0x3ee12b818701b7 0x148424a8413086d 0x1ee40a58443003a)) (q (w 0x8ec2f5401d8c56 0x1aa07fc5250a42 0x153c0f68117022a 0x160407f87070492) (w 0xdbc2d581bf0002 0x1ff41b081d706da 0x157431587b90c5a 0x6240f140018c6e))) (q (q (w 0x164c05f836d0162 0x1bd412488d90e92 0x5642928707039e 0x4bc1078001003a) (w 0x18b42bc80070262 0x18d4300862b0f72 0x627a86370aba 0x11fc17d84a508c5)) (q (w 0x122431181610312 0x1e31a86010c5a 0x7617f82fb0091 0x1c1205fc09f0e9d) (w 0x14fc04c40ff81a6 0x7940674099802a 0x336066823e827f 0x3340ba84650e89)))) (q (q (q (w 0x2f40f2851d08fa 0xa4a009c0150026 0x82066c11104de 0x8dc390414186c2) (w 0x54390414b802a 0x14fc09480988363 0x6d6190814a8133 0x1dda022c53f0089)) (q (w 0x48c27641bd83ca 0x244c00941c983ca 0x79406780150a3a 0x227c0124013836a) (w 0x91c0c8824504ba 0x192c244855d0026 0x27c0f28aa10c86 0x19ec0ad4191802a))) (q (q (w 0x7240c8841502da 0x8d408082128323 0x56a080c1e504b2 0x4c2468415026a) (w 0x6d40f280cf0a3a 0x642009c6430912 0x5411080130202 0x23a009c1c9013e)) (q (w 0x4c0148217003e 0x29f40e481b5002a 0x23e2c881388027 0x1a426180f51041) (w 0x14fc26e80450132 0x4e009827d036a 0x2f4009813f0369 0x160c0414013935e)))))) (q (q (q (q (q (w 0x1a601481b4808b 0x14fc3e8801f0439 0x22d403482070026 0x17b40348a7d0026) (w 0x2f401080af002a 0x44c009c0150bda 0x8341ed83c2803f 0x20e00c802080d3)) (q (w 0x26600c83670041 0x2fa04fc26512c1 0x924396809f0132 0x4c06984ef004a) (w 0x34a04fc0150133 0xa6400a80130f82 0xbcc1f8806f070e 0x4c29f89510212))) (q (q (w 0x27c01483a3002a 0x6c404f8029003e 0x136c0518140813f 0x4b204fc09f06e2) (w 0x34c01981d3002a 0x34c01980290026 0x147c02540298026 0x540b1404b8052)) (q (w 0x14fc3d1809f0026 0x232014c04b0052 0x94052811700be 0x3c00a801301a6) (w 0x6a007c029013e 0x3c00a80130a7e 0x96056801b8032 0x9403f80150285)))) (q (q (q (w 0x6a009c013001e 0x1cfc009801f00f2 0x28c0a54013802a 0x26400780130842) (w 0x33c4e1400f802a 0x2fa009c1e90d96 0x11fc233401589e6 0xdbc0eb801d02c2)) (q (w 0x3ec06d874902ea 0x40c28e802110fa 0x1b84095824704aa 0x23440f781ed0fee) (w 0x283c009805f00da 0x5431687fd0912 0x1d3436580bf0cca 0x794091817e8027))) (q (q (w 0x10ca00fc3470037 0x2114431401b8036 0x96c0d481a30216 0x47c254801901d6) (w 0x228c2a082b7090a 0x3041e14019890a 0x7641ed830d0a92 0x75c2ca85ab02c2)) (q (w 0x2834098813d06de 0x157431587630b8e 0x1fe420c841b0c6e 0x2572012c4f30c5a) (w 0xa61c283890742 0x802025c08f0181 0x16ac2a78115022e 0xdbc1b0807983ae))))) (q (q (q (q (w 0x1440e1819480ff 0x23e20882c2811b 0x1b2204cc00f08b1 0x3c391409f801e) (w 0x296007872e8147 0x1c52056c00f076d 0x3c3a540af801e 0x30600786f2817b)) (q (w 0x151a069c00f0e8d 0x3c36f40eb801e 0x3ee00789f481eb 0x23ea080c00f1505) (w 0x3c10f4103801e 0x42e0078a748213 0x782089c00f1431 0x3c131411f801e))) (q (q (w 0xfe007803e8247 0x8ba007c00f1331 0x4b6221881709d6 0x8209ac1e7120d) (w 0x22409a413d879a 0x33e0f480ce826b 0x4d209fc3ef13c9 0x241044135842a)) (q (w 0x1600280628013 0x82031c3030041 0xfe4010414187ea 0x52e1f580208287) (w 0x820adc3e70041 0x31c01040c98192 0x58e1f68020818f 0x820bfc3cf0041)))) (q (q (q (w 0x1340c2402187a6 0xd84041404d8a82 0x212c01f889c830b 0x11f42a081850146) (w 0xdb40f14191817a 0x99449b857911b2 0x3fc240847f0fca 0x2ec11541a9817e)) (q (w 0x8940d440bb8af2 0x5820d4c19101a6 0x1f94509816183ae 0x6d6325855d0363) (w 0x75a0e4c0bf0a4a 0x72413781970fca 0x127c24e848108fe 0x7260698191017e))) (q (q (w 0x66c13781110719 0xf7428e815f048e 0x9a0e6c7e507ae 0x1f9423e81cd101e) (w 0x2fc069848108fe 0x3340cd41cd8322 0xf7428e815f048e 0x2a066c7e507ae)) (q (w 0x732088c1150222 0x22f4251415f8392 0x2dc0ba80a5027e 0x2bc1e1846906ce) (w 0x190c1a885c70912 0x34c17e85211216 0xdbc08a804a839b 0x3fc3f283c3039a))))))) (q (q (q (q (q (q (w 0x190c2e382fd0062 0x5ea018c0d30a42 0xc41ee81650b4e 0x1484321848908d2) (w 0x11fc3f2815f05fa 0x64405f80d30902 0xc60e480a30352 0x2fc13681b50a51)) (q (w 0x120423f81c90062 0x2fa018c0d30322 0x41c212404b92c2 0x2bc059824b001e) (w 0x246a083c7e5027e 0xbe41c484691342 0x2bc2448211054e 0x3c42f88250c86))) (q (q (w 0x29405980d30496 0x16cc4738061020e 0x1860f2809302b6 0x217c083c0b30495) (w 0x184322415f81a6 0x9bc136810302be 0x12e05f804b04ba 0x40c2ae81110525)) (q (w 0x217c2a5864b0c2a 0x6cc53e824b0586 0x4f40a081430a02 0x4fc1c080af139a) (w 0x56c05f87e5074a 0x5961d787f080c3 0x92c007801110bd 0x1f8c0f6401181a6)))) (q (q (q (w 0x104c219810302f7 0x3da0d4c0bf00be 0x2440848443028a 0x6bc06484b106e6) (w 0x273409e802113ee 0x440d48389070a 0x1840528165015e 0x22f412c804b013e)) (q (w 0x147412380bf01a6 0x38428a40f782b6 0x273446e817f05c6 0x15e408041b592f6) (w 0x3fc13285250c86 0x6d40ad8021016e 0x14741238389070a 0x5fa0dac0bf02b6))) (q (q (w 0x7264bd89330ac6 0x73609e8aaf0041 0x3fc132824702f5 0x14740da805f017e) (w 0xc407b817b82b6 0x2f4240847f08fa 0xc605180d30322 0x126c0858071013d)) (q (w 0xc405f803304ca 0x9440f641b58322 0x1f940e580050272 0xd8c2d9848108fe) (w 0x6d4060802d0c8a 0x64401880bf0496 0x18044bf400581a6 0x14ac0e586490272))))) (q (q (q (q (w 0x934116402d8fca 0x72c0dc81390172 0x11843f2836506c6 0x9d4016849d093e) (w 0x2fc240847f0182 0x7c420b81fa805b 0x4e42f485b307c2 0x1f9429581cb0c8a)) (q (w 0x27c09a80f48173 0x2e20dac49b0c7a 0x118405f848108fe 0x6d205cc0bf04ca) (w 0x2e408582650b8a 0x1402016c02d017e 0x1205cc1430282 0x34c0c88031005a))) (q (q (w 0xb60e58138800b 0x1f942d9810b9272 0x42a0dac48108fe 0x6d4217410b8ffa) (w 0xc40c880bf01a6 0x6e60598102836b 0x1407f8191036a 0x4bc1bb8426839f)) (q (w 0x209c10980f5026e 0x86c04241378112 0x162c3218097103a 0x27c08b810b00ce) (w 0x9b413781e5026e 0x6d412e810304d6 0x3c1b2835f014a 0x11fc3f281cf0496)))) (q (q (q (w 0x34c0c880bf0902 0x1600280ff0062 0xc62a589df12e9 0x82033c3670149) (w 0x31c0764085818e 0x3b6063831c812f 0x42e1f181830bed 0x21f41c280e70a39)) (q (w 0x4de249802f805e 0x180433080fd02c1 0x1d14240847f0c6a 0x1b1c42a808309f6) (w 0x145c45c85188307 0x1574509824e8323 0x99c06541b58c6e 0x1ae0b8806a8197))) (q (q (w 0xd6388865f0069 0x218a0b8c0eb0a35 0x16ec35041cf844e 0x8640dd8a77101a) (w 0x6dc0eb80068377 0x1ee4021874c836f 0x102a021c4fb0c56 0xe020e8c9690222)) (q (w 0x14720e4c1cd0392 0x5fa0b8c1710fee 0xe120e9c02112f6 0x74c1c441c98392) (w 0x7664d081d283ab 0x1ba0eec9cf0279 0x2734010406f84b2 0x38607380e10712)))))) (q (q (q (q (q (w 0x145a073c7610df5 0x2b4075838112ba 0x5dc4d084a283c3 0x3ac45e8191034a) (w 0x7841f7887d015a 0x39e1b380e683c7 0x78c0bb805f017a 0x2b40f0815b07de)) (q (w 0x149c4ac843282ef 0x2843a6852504ba 0xe240bb83810156 0x18ac3dc80eb033e) (w 0x79442940a189ea 0x1ee402c8525034a 0x284315887d0046 0x1d340c880bd09ea))) (q (q (w 0x10c05e402381d6 0x1b405640238046 0x31c0e983890702 0x1660a2843a8087) (w 0x2860b8824712f9 0x110c02c41458086 0x1ee40488109040a 0x15610a805480b3)) (q (w 0x1540ef809909c5 0xf4045805906e6 0x8d411c80c9035e 0x74c192813d01ca) (w 0xe141c480ad139a 0x1fdc0b888bd028a 0x13d431580230086 0x4e41ee8026807b)))) (q (q (q (w 0x8c44b4849d10aa 0x1ff403e8a3d0316 0x14840e086010c5a 0x1f9c31587b90a4a) (w 0x902013c4f50c6a 0xa6401381e500de 0x97405689a10702 0x18ac3dc803d0a4a)) (q (w 0x282013c05f09ea 0x5ba013c02700da 0x13d431587b906ce 0xd9c42f872880ab) (w 0x107420c819d006a 0x147445e830b0166 0xe2414c805512ba 0x18b43fc803d004e))) (q (q (w 0x18d4300862b0f72 0x9e27a86370aba 0xda44e3836b0091 0x91c45e830b03da) (w 0x18043fe804302e2 0x1a1439886650c6a 0x1d2427a862d0ff2 0x9c3988367004e)) (q (w 0x22c1b98058804f 0x39406481af0c0a 0x27340e9841f027a 0x6a41c283890532) (w 0x12c07b809f0262 0x5c445388bd0616 0x8c00280430fee 0x2fc05280af0022))))) (q (q (q (q (w 0x9c0528367004e 0x3b406482268023 0x860318021004f 0x13d431587b9021d) (w 0x10e2538052807b 0x8401e83670e61 0x7b40b380c08093 0x8402480668097)) (q (w 0x44242851d117a 0x9ca008c0cf0046 0x7241be806d0fee 0xcc07c404982b6) (w 0x116c2f983470292 0x4f408280f30116 0xe2414c89cd03a6 0x18ac3fc87b90092))) (q (q (w 0x2b401184f50c5a 0x126008815b0392 0x40403680b703a9 0x190c0bd85790fee) (w 0x3fc12482651152 0x8c0e480ad0092 0x3fa024c15b0022 0x5cc01986a31136)) (q (w 0x2ac20a877109aa 0xe0402f80ad0152 0x68c0d682a90712 0x23f4070825b0a2a) (w 0xadc242851d048e 0x14e0ad80110046 0x106423f89c70185 0xda4300829906d6)))) (q (q (q (w 0x26dc3c487f90af2 0x9240d5862d0c6a 0x1c1c3a4873109ea 0x14c02480bf0cca) (w 0x39a024c01102b6 0x44024806700be 0x34410a812c80a7 0x2b414c841d025e)) (q (w 0x8c02983850712 0x148424a85f30966 0x18ac3dc862d0ff2 0x44024806709ea) (w 0x14c1eb81d080a7 0x70c24e8a570d0a 0x1ebc2908525156a 0x1fe43fe87b90c02))) (q (q (w 0x13d4316862b0c6a 0x14e024801100ce 0x200407481930015 0x36428e83d710fa) (w 0x40f581ef048e 0x149452b81c112d2 0x1ee430087af0a42 0x18b431586350ffa)) (q (w 0x1214024801109ea 0x124033802300a6 0x18b4000804e8017 0x2fc38384f50492) (w 0x8c00880490016 0x26844e683888017 0x7740bf813d074a 0xd4c0bc83e28023)))))))) (q (q (q (q (q (q (q (w 0x17d402085851012 0x1fa404681970d6e 0x1fe41b8868500a2 0x1f9c300862d0ffa) (w 0x148424e86350fea 0x8c427a862b0f72 0x13d431587b900fa 0x74c1c083930036)) (q (w 0x6cc0a0838b1342 0x8e0ad80110172 0x12653e80310409 0x13d431587b90046) (w 0x17c410240238016 0x8e4276801b023a 0x27340e9808502e2 0x8c1c283890726))) (q (q (w 0x50c27a862b0f72 0x2c0ad80110282 0x102c188810a8037 0x121403189f28047) (w 0x4640c680eb039e 0x6e4007404f82b6 0x1062029c5210a4a 0x4c420f4059859a)) (q (w 0x271c1c480230532 0x103c02c809d00be 0x182037c371022e 0x91c45e81310616) (w 0x1b414c8171083e 0x1860ad89c312da 0x1804030806f013d 0x191432481250b1a)))) (q (q (q (w 0x2bc00280d300a6 0x2e4027801b0fca 0x2c0ad80110286 0x271c06e87888037) (w 0x1fe430086850046 0x202408b862d0c6a 0x2fc332801309ea 0x2e4027801b0e92)) (q (w 0xdc40ad80110286 0x3f409c401b8016 0x1a143f4818b0d6e 0x1fe403e823112d2) (w 0x18ac3dc86010c5a 0x13e27a86350fce 0x1860f289a11209 0x117c093868900d1))) (q (q (w 0x1e2c20c8131006a 0x171c3fc83890532 0x157431a86010c5a 0x1484292825d0c6e) (w 0xd627a862b0f72 0x21f420581930221 0x25a4030803507ae 0x1804059823d04f2)) (q (w 0x79431a87e70386 0x149412e804f0866 0x13d431587b90a42 0x1f1c00580490036) (w 0xa544958194806b 0x18042ae8997016a 0x192c12985b30b7e 0x1dc04a86450c92))))) (q (q (q (q (w 0x30408187e90056 0x332024c1170fca 0x229c098889f04da 0xe2414c895d083e) (w 0xf5c02c809d00be 0x25a4205840f132e 0x4942c686010aba 0x57c32286490c96)) (q (w 0x2bc04f81170092 0x13e00d8035000a 0xbec1a983db0635 0x157443981b1053e) (w 0x1914323864b0b66 0x16606081030fd2 0x25d43a88089003d 0x13c1d280590866))) (q (q (w 0xd4057800501a6 0x21c200fc01b0016 0x23409c81310332 0xd607e8117132e) (w 0x12201ec03d003d 0x126057809f028e 0x19142d988730361 0x3043f4864b0aba)) (q (w 0x3d409580da809f 0xbc0c385770aaa 0x190c027830b117a 0x121406081030fd2) (w 0x1241d2811901d6 0x2c00d801f007a 0xbc0de8030805f 0x2c00f803d0092)))) (q (q (q (w 0x284c0db81f6803f 0x18dc2ae8763052a 0x18ac31687f90d0a 0x3f44b48160805f) (w 0x18b43fc86650d0a 0x1c5c27a86350c02 0x2fc00580130036 0x104454a401b803e)) (q (w 0x6c2f68748807b 0x5643f0401b803e 0x5a44e1401f8036 0x254322809f0b66) (w 0x3fc06082491152 0x56c00d8159003e 0x125409d401f8016 0x116c292852104ba))) (q (q (w 0xe4427a862b0f72 0x2e40ad81c90726 0x25b44e681cc8093 0x122027c15b1386) (w 0x56c008801f135e 0x8a008c00b0036 0x180443481eb0262 0x26c42e885d30b66)) (q (w 0x1f9407f81170492 0xdc40278011013e 0x102a008c01b0016 0x127409c811107ba) (w 0x70c290818b0d0a 0x18dc2ae8034803f 0x195431a860112d2 0x13d431587b91152)))))) (q (q (q (q (q (w 0xd1c0478a6c806b 0x1ae41d2875112e6 0x195400f8701006a 0x1ee430088a912d2) (w 0x18b431586350ff2 0x6c0088a0b09ea 0x190437b40358016 0x11201ac01b006a)) (q (w 0x157402b806b0b26 0x192c01585bf0176 0x12c4de86450c86 0x99412485f30182) (w 0x18540a6404581fe 0x1574157824b0b26 0xe943a8813511ce 0xcc04f86450c96))) (q (q (w 0x7d441689bd1152 0x12e09a809e8093 0xe2c022804901fd 0x4401a80af06e2) (w 0x8a008c01b0016 0x13c365811700ca 0x283c000866506e2 0x1e243fe860110ce)) (q (w 0x92400a862d0c6a 0x4405f87070e9a 0x22f2005c00b0036 0x3ac242851d0042) (w 0x1ada008c15b0232 0x43408b8171012e 0x5f41858311117a 0x1fa404685e10bea)))) (q (q (q (w 0x1f424e815b06e2 0x1ee400582c70a42 0x13d431a86010c56 0x5c406382408037) (w 0x96406b402182b6 0x860ad8021117a 0xe1445e806d02e1 0x8a01ac3af02ca)) (q (w 0x22bc010404984a6 0x18ac3dc801b03ca 0x6e005801109ea 0x13e4e281d90709) (w 0xd9c24b80b30e51 0x1ee42908055021e 0x6e00d84f50c56 0x1561028a550a4d))) (q (q (w 0x1540f281c70865 0x1254087813f117a 0x6c292852104ba 0x12200dc7c70016) (w 0x8412e889f1426 0xdc08b80c103ca 0xdc40ad8035013e 0x192430080a50fca)) (q (w 0x14c1b3864b0aba 0xde00d80a50016 0x29401b83670021 0xd402740118036) (w 0x30201bc3a102b6 0x13e3f4885f020e 0x1eb4007801d0651 0xac439807506de))))) (q (q (q (q (w 0x1f9408180c11426 0xe1200ec0d3000a 0x1c412189a1019e 0x23fc23280f502ea) (w 0x7942198413001e 0x16cc244855d003a 0x1914321864b024a 0x140698037009e)) (q (w 0x4fc45e83a10036 0x3e2f6800b0022 0x1ec50788790045 0x12444f4011822e) (w 0x794010825d1442 0x1b2c08b80110dea 0x19941b8815b006a 0x1cc41b38731017e))) (q (q (w 0x1fd431687fd0016 0x18dc2ae86350c02 0x1f62008c00f002a 0x22f44e2851d0532) (w 0x2fc008800b027e 0x440098881001e 0x5f2007c00f017e 0x17842fa81170622)) (q (w 0x46454808d0d72 0x2ad41d78521093a 0x56c16383710392 0x6e0f387768027) (w 0x24c2c280c50101 0x1bec2068011032e 0xb1c1b888a904de 0x6c2f585250386)))) (q (q (q (w 0x1e1429285f303ea 0x18d430080130c66 0x1ee43d7800b0bde 0x18b43fe800f0c56) (w 0xd9c37d401189ea 0x18ac3dc80111152 0xdca008c00f09ea 0x26bc22d4013857a)) (q (w 0x14842f984950026 0x1f1c005800f0022 0x9240ad81328023 0x16cc03383af01fe) (w 0x22a44b08645013e 0x3fc12482650016 0x149200ec011001e 0x56c1c2805f0236))) (q (q (w 0x4400780ff04ca 0x86005801d0742 0x3d404f80710089 0x16cc2ae863d1362) (w 0x8429286450c96 0x3fc132801d0716 0x4600783710022 0x1b2c08b88690045)) (q (w 0xdc40ad8385075e 0x18043a680010cca 0x2fc50788670c6a 0x18b43fe81ed00be) (w 0x443838249002a 0x37a000c00b001e 0x2f2005c0011176 0x6fa007c0011176))))))) (q (q (q (q (q (q (w 0x265c01780cb06de 0x1bc43a281a106da 0x13cc41a86350c02 0x1c4c28f80830842) (w 0x1fc12a80068023 0x1d141b6857703ae 0x1ff450786370aba 0xe9421084f30c5a)) (q (w 0x441d2809b0366 0x22ec00580830a3e 0x54401e8001106a 0xe22003c0010016) (w 0x103c1eb82cd06f6 0x1fd40c182991012 0x68427986350c02 0x17b400088bb0d8e))) (q (q (w 0x4600088bb0e26 0x69c012847f0271 0xdb41b7807f04aa 0x1cfc3a285770d0a) (w 0x18b43fe87f90de2 0x206c27986370aba 0xc4279862d0ff2 0x20c00883a50bda)) (q (w 0x2c00088bb044a 0x7a40dd4007800e 0x22f41d088bb026e 0x2c00385ed027e) (w 0x2c2003c00f0002 0x6240f681f900ae 0x15e41b687630c02 0x18d403981b50ffa)))) (q (q (q (w 0x92427a862d0c56 0x1f2c097807e8017 0x1c0c2a0884b048e 0x1ff4507808306da) (w 0x1e2007c6370aba 0x157400782490c7a 0xdb41b783710c6e 0x1ebc3fe8a0f0106)) (q (w 0x4279862d0ffa 0xa40334007800e 0x212c01f889d0f36 0x405e80830a82) (w 0x97c0054001800e 0x21cc49c8138800f 0x1984558852303b6 0x7cc004400b8e9a))) (q (q (w 0x120409780e3083a 0x1ff43fc87450dba 0x3e34281388013 0x1b1a008c0010e41) (w 0x29840084015802e 0x215c04380148023 0x1fe40aa866101aa 0x13d431a87f50c5a)) (q (w 0x11f400ac1130e42 0x7607d80110002 0x4d43638985002d 0x11fc0aa80510016) (w 0x1f0c33087450012 0x18ac3dc862d0ffa 0x18dc2ae86350fea 0x5400e83d709ea))))) (q (q (q (q (w 0x443a680010e42 0x18ac3dc8aa08013 0x2f4278874d0012 0x52c45e88968013) (w 0x22a4381812902c6 0x18ac3dc80eb06c2 0x4390800909e6 0x3a004c0bd0e9a)) (q (w 0x1d4297400b910a 0x2634090400f823e 0x3e059800f026a 0x445480b30df1) (w 0x43ae86e70f8e 0x1ee43f481808023 0x5600084f10c56 0x18b43fe815d119d))) (q (q (w 0x5e31a86010fea 0x1adc00680030dc9 0x63c0cd8587002e 0x70c0288653093a) (w 0xe2c00487e90a42 0x18b43e187f9002a 0x18ac3dc86330bb6 0x1f431a860112fe)) (q (w 0xe278862b0f72 0x14400ac1db0015 0x18ac3dc87f90a42 0x208c31a860112fe) (w 0x11a00bc2ab0c5a 0x2e40a9841301de 0x4292825d001e 0x1ee43fa88a9002e)))) (q (q (q (w 0x44001862b0c6a 0x20ac38e400389e2 0x197400a400f8e3e 0x1fe442f852100a2) (w 0x25fc31587b90c5a 0x712008c6350c02 0x197c0288015903a 0x3c008873d0072)) (q (w 0x18ac3dc80030002 0x25a400f400389e2 0x1b9c4a080130e12 0x1fe400086570e3a) (w 0x125431a86010c5a 0x1ee4290885f0fd2 0x1c7a007c3610c56 0xc000800f06c2))) (q (q (w 0x72c005400389e2 0x1c943a486651272 0x18b43fe87f90002 0x3fa001c4f10006) (w 0x72c05a400b8166 0x3e2d987e5022e 0x3405782c90059 0x24e4439800f013e)) (q (w 0x192c2d986010aba 0x40c29286450c92 0xd7c05280bf0fca 0x126c025400d8146) (w 0x2c05f82650066 0x28c1af80a5001a 0x2e00180090002 0x1924092860102ad)))))) (q (q (q (q (w 0x28c1b2885f0c8a 0x92c0698001000a 0xe00180bf0016 0x10a002c0010245) (w 0x2e0018009090a 0x1ee400581590a49 0x53a005c4f50c56 0x3627a862b0f72)) (q (w 0x149453c826d0029 0x1ee441a8051001a 0x2c00084f50c56 0x18ac3dc80148017) (w 0xc4c020400d89ea 0xd940fe81cb03fe 0x199422e893910d6 0x180431687fd0ff2))) (q (q (w 0x2c39284f90c6a 0x5b2005c0030002 0x18c2ea400f917a 0x3e2428027001e) (w 0x1be400d800d0dfd 0x994136826f0caa 0x2c00780010fc2 0x5aa006c0090006)) (q (w 0x2a44124849900e2 0x1c1c278862d0ffa 0x3c000800d0e4a 0x2e00480030016) (w 0x24e4439836501e1 0x192c2d985790aba 0x117429286450c86 0x3fc12480bf04ca)))) (q (q (q (w 0x400580a3001e 0x1a2001c0030012 0x1ff41df83bd141e 0xd8432b862d0b8e) (w 0x16c0f6400989ea 0x88c08a828f0afa 0x2440088090816 0x180431687fd06c2)) (q (w 0x18ac3dc85250c6a 0x29c000800309ea 0xc09180030002 0x150402e40038002) (w 0x147c000816a8013 0x24390400b8006 0x1c7c37380070df2 0xc04180010cae))) (q (q (w 0xc041800b06c2 0x6401d8082800f 0x1e0018001000e 0x147c0b5804d0e41) (w 0x600080070006 0x1400081850005 0x30106 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h32 h41 h44 h47 h48 h50 h52 h56 h58 h59 h61 h64 h81 h90 h97 h114 h122 h123 h125 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u96 := (R u32 Z1587 32)
  have u105 := (R u41 Z2064 41)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108267 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z1353,Z2427,Z3762⟩,⟨Z495,Z1576,(R u50 Z2760 50),Z3977⟩,⟨(R u71 Z723 71),Z1880,Z3097,Z4085⟩,⟨Z1034,(R (R Z2164 u105 105) u122 122),Z3417,Z1034⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z1424 u90 90) u96 96),Z2594,Z3817⟩,⟨Z557,(R u50 Z1707 50),Z2823,Z4003⟩,⟨(R u81 (R u65 Z832 65) 81),(R u70 Z1940 70),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),(R Z4119 u56 56)⟩,⟨(R u70 Z1086 70),Z2251,Z3512,(R u70 Z1086 70)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1477 u125 125),Z2679,Z3881⟩,⟨(R Z601 u5 5),(R (R Z1794 u67 67) u97 97),Z2847,Z4023⟩,⟨(R u81 Z925 81),(R u71 Z1997 71),(R u126 Z3292 126),Z4155⟩,⟨(R u7 Z1130 7),(R u41 Z2294 41),Z3577,(R u7 Z1130 7)⟩⟩,⟨⟨(R u26 Z424 26),(R u32 Z1536 32),Z2704,(R Z3931 u56 56)⟩,⟨(R u70 Z667 70),Z1835,Z2907,Z4047⟩,⟨(R (R Z977 u28 28) u52 52),(R u57 (R u41 Z2070 41) 57),Z3351,(R (R Z977 u28 28) u52 52)⟩,⟨(R Z1213 u96 96),(R u48 Z2342 48),Z3689,(R Z1213 u96 96)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1365,(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3778⟩,⟨Z510,(R Z1584 u96 96),Z2783,Z3982⟩,⟨(R u71 Z730 71),(R (R Z1901 u69 69) u97 97),(R (R Z3101 u122 122) u123 123),Z4102⟩,⟨(R u81 Z1041 81),(R (R Z2168 u105 105) u122 122),Z3432,(R u81 Z1041 81)⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1450 u25 25) u61 61),(R (R Z2617 u49 49) u52 52),Z3854⟩,⟨Z568,(R (R (R Z1742 u66 66) u97 97) u114 114),Z2834,(R Z4007 u56 56)⟩,⟨(R u81 Z840 81),(R u70 Z1947 70),(R (R (R Z3236 u47 47) u59 59) u64 64),Z4126⟩,⟨(R u70 Z1097 70),Z2258,Z3545,(R u70 Z1097 70)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u32 (R u26 Z1482 26) 32),Z2683,Z3885⟩,⟨Z622,Z1800,Z2854,Z4029⟩,⟨Z931,(R u71 Z2003 71),Z3317,Z4161⟩,⟨(R u71 Z1150 71),Z2311,Z3596,(R u71 Z1150 71)⟩⟩,⟨⟨(R u26 Z440 26),(R u32 Z1540 32),(R (R Z2726 u49 49) u61 61),Z3943⟩,⟨(R u70 Z677 70),Z1841,Z2911,Z4067⟩,⟨Z998,(R u57 (R u41 Z2078 41) 57),Z3375,Z998⟩,⟨(R u121 (R u81 Z1260 81) 121),Z2362,Z3710,(R u121 (R u81 Z1260 81) 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1373 u123 123),(R u121 Z2525 121),Z3786⟩,⟨(R (R Z526 u67 67) u73 73),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u126 Z2794 126),Z3991⟩,⟨(R u48 (R u32 Z749 32) 48),(R u6 Z1920 6),(R u126 Z3199 126),Z4108⟩,⟨(R Z1054 u69 69),Z2201,Z3441,(R Z1054 u69 69)⟩⟩,⟨⟨(R u7 Z296 7),(R (R Z1454 u25 25) u61 61),Z2626,Z3861⟩,⟨Z577,Z1749,Z2838,Z4013⟩,⟨(R u50 (R u26 Z863 26) 50),Z1952,Z3247,Z4131⟩,⟨Z1105,Z2265,Z3564,Z1105⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u26 Z1487 26),Z2693,Z3905⟩,⟨Z633,(R (R Z1823 u44 44) u52 52),Z2886,Z4036⟩,⟨(R u81 Z939 81),(R u48 Z2016 48),Z3321,(R u81 Z939 81)⟩,⟨(R u71 Z1156 71),(R Z2326 u125 125),Z3616,(R u71 Z1156 71)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z1545,Z2739,Z3955⟩,⟨(R u7 Z688 7),Z1848,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z4073 u56 56)⟩,⟨Z1002,Z2117,Z3382,Z1002⟩,⟨(R (R u26 (R Z1294 u25 25) 26) u58 58),(R u126 Z2374 126),Z3733,(R (R u26 (R Z1294 u25 25) 26) u58 58)⟩⟩⟩,⟨⟨⟨Z187,Z1411,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3806⟩,⟨(R (R Z551 u28 28) u44 44),Z1693,Z2818,Z3995⟩,⟨(R (R Z789 u96 96) u112 112),(R u6 Z1925 6),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z4113⟩,⟨(R u6 Z1073 6),(R (R Z2217 u105 105) u123 123),Z3500,(R u6 Z1073 6)⟩⟩,⟨⟨(R u71 Z302 71),Z1460,(R Z2644 u123 123),Z3866⟩,⟨Z583,Z1763,Z2843,Z4018⟩,⟨Z905,(R Z1979 u47 47),(R (R Z3260 u123 123) u125 125),Z4137⟩,⟨(R u7 Z1118 7),(R Z2275 u112 112),Z3570,(R u7 Z1118 7)⟩⟩,⟨⟨(R u1 Z373 1),(R u126 Z1517 126),(R Z2697 u114 114),Z3919⟩,⟨(R u6 Z650 6),Z1829,Z2897,Z4042⟩,⟨Z957,(R Z2059 u112 112),Z3335,Z957⟩,⟨(R Z1186 u56 56),(R u48 Z2330 48),Z3632,(R Z1186 u56 56)⟩⟩,⟨⟨Z481,Z1571,(R Z2751 u125 125),Z3967⟩,⟨(R u7 Z703 7),Z1852,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4079⟩,⟨Z1019,(R (R Z2143 u44 44) u58 58),Z3388,Z1019⟩,⟨(R (R (R Z1345 u25 25) u28 28) u59 59),Z2421,Z3756,(R (R (R Z1345 u25 25) u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1354,(R Z2430 u112 112),Z3763⟩,⟨Z496,Z1578,(R (R Z2777 u56 56) u62 62),Z3979⟩,⟨(R u71 Z726 71),Z1886,Z3098,(R Z4086 u56 56)⟩,⟨(R u81 Z1035 81),(R Z2165 u105 105),Z3424,(R u81 Z1035 81)⟩⟩,⟨⟨(R u70 Z271 70),(R (R Z1427 u90 90) u96 96),Z2613,Z3821⟩,⟨Z561,(R u50 Z1710 50),Z2824,Z4004⟩,⟨(R u81 (R u65 Z834 65) 81),(R u70 Z1941 70),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4120⟩,⟨(R u70 Z1091 70),Z2252,Z3515,(R u70 Z1091 70)⟩⟩,⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),(R Z1479 u125 125),Z2680,Z3882⟩,⟨(R Z602 u5 5),(R (R Z1795 u67 67) u97 97),Z2849,Z4026⟩,⟨(R u81 Z926 81),(R u71 Z1999 71),Z3295,Z4157⟩,⟨(R u71 Z1144 71),(R (R Z2300 u47 47) u61 61),Z3578,(R u71 Z1144 71)⟩⟩,⟨⟨(R u26 Z431 26),(R u32 Z1537 32),(R (R Z2721 u49 49) u61 61),Z3933⟩,⟨(R u70 Z668 70),Z1836,Z2908,Z4063⟩,⟨Z986,(R u57 (R u41 Z2072 41) 57),Z3352,Z986⟩,⟨(R Z1215 u96 96),(R Z2354 u62 62),Z3690,(R Z1215 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1370 u123 123),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3780⟩,⟨Z519,(R Z1585 u96 96),(R u126 Z2787 126),Z3985⟩,⟨(R u71 Z732 71),Z1905,(R (R Z3102 u122 122) u123 123),Z4103⟩,⟨(R u81 Z1043 81),Z2170,Z3433,(R u81 Z1043 81)⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1451 u25 25) u61 61),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3858⟩,⟨Z569,(R (R (R Z1743 u66 66) u97 97) u114 114),Z2835,(R Z4008 u56 56)⟩,⟨Z845,(R u70 Z1949 70),(R (R (R Z3237 u47 47) u59 59) u61 61),Z4127⟩,⟨(R u70 Z1099 70),Z2259,Z3547,(R u70 Z1099 70)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u32 Z1483 32),Z2690,Z3886⟩,⟨(R (R Z627 u69 69) u73 73),Z1803,Z2855,Z4031⟩,⟨Z933,(R u71 Z2004 71),Z3318,(R Z4162 u56 56)⟩,⟨(R u71 Z1152 71),Z2317,Z3613,(R u71 Z1152 71)⟩⟩,⟨⟨Z443,(R u32 Z1541 32),Z2727,Z3945⟩,⟨(R u70 Z679 70),Z1842,(R u121 Z2943 121),Z4068⟩,⟨Z999,(R u57 (R u41 Z2080 41) 57),Z3376,Z999⟩,⟨(R (R (R u26 (R Z1291 u25 25) 26) u28 28) u58 58),(R u126 Z2363 126),Z3712,(R (R (R u26 (R Z1291 u25 25) 26) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨Z161,(R Z1374 u123 123),(R u121 (R u81 Z2529 81) 121),Z3787⟩,⟨Z527,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2802 u114 114),Z3992⟩,⟨(R u48 Z752 48),(R u6 Z1921 6),(R u126 Z3200 126),(R Z4109 u56 56)⟩,⟨Z1057,Z2203,Z3443,Z1057⟩⟩,⟨⟨(R u7 Z297 7),Z1456,Z2632,Z3862⟩,⟨Z578,Z1752,Z2839,Z4014⟩,⟨(R u81 Z872 81),Z1958,Z3257,Z4134⟩,⟨Z1110,Z2269,Z3566,Z1110⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u32 (R u26 Z1492 26) 32),(R Z2694 u114 114),Z3909⟩,⟨(R u6 Z635 6),(R (R Z1824 u44 44) u52 52),Z2889,Z4037⟩,⟨Z942,(R u48 Z2022 48),Z3323,Z942⟩,⟨Z1158,(R (R Z2327 u105 105) u125 125),Z3618,Z1158⟩⟩,⟨⟨(R (R Z473 u66 66) u90 90),Z1546,(R Z2747 u125 125),Z3957⟩,⟨(R u7 Z691 7),Z1849,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4074⟩,⟨Z1003,(R u41 Z2124 41),Z3384,Z1003⟩,⟨(R (R (R u26 Z1295 26) u28 28) u58 58),(R Z2377 u112 112),Z3735,(R (R (R u26 Z1295 26) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z1421,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3810⟩,⟨(R (R Z552 u28 28) u44 44),(R u50 Z1696 50),Z2819,Z3996⟩,⟨(R u81 (R u65 Z826 65) 81),Z1926,(R u126 (R (R Z3207 u122 122) u125 125) 126),Z4114⟩,⟨(R u6 Z1074 6),(R (R Z2219 u105 105) u123 123),Z3501,(R u6 Z1074 6)⟩⟩,⟨⟨(R u71 Z303 71),Z1462,(R Z2645 u123 123),Z3868⟩,⟨Z590,Z1777,Z2844,Z4020⟩,⟨Z907,(R u71 Z1988 71),(R Z3261 u125 125),Z4139⟩,⟨(R u7 Z1120 7),Z2276,Z3572,(R u7 Z1120 7)⟩⟩,⟨⟨(R u41 (R u1 Z377 1) 41),(R (R Z1528 u90 90) u96 96),(R Z2699 u114 114),Z3921⟩,⟨(R u6 Z651 6),Z1830,Z2902,Z4043⟩,⟨Z963,(R Z2061 u112 112),Z3337,Z963⟩,⟨Z1196,(R u48 Z2331 48),Z3656,Z1196⟩⟩,⟨⟨Z484,Z1572,(R Z2752 u125 125),Z3969⟩,⟨(R u71 Z714 71),Z1860,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4080⟩,⟨(R (R Z1025 u5 5) u17 17),Z2156,Z3412,(R (R Z1025 u5 5) u17 17)⟩,⟨(R (R (R Z1346 u25 25) u28 28) u59 59),Z2422,Z3758,(R (R (R Z1346 u25 25) u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1356,(R Z2432 u112 112),Z3775⟩,⟨Z500,Z1579,(R u126 Z2781 126),Z3980⟩,⟨(R u71 Z727 71),Z1892,(R (R Z3099 u122 122) u123 123),Z4087⟩,⟨(R u81 Z1037 81),(R (R Z2166 u105 105) u122 122),Z3425,(R u81 Z1037 81)⟩⟩,⟨⟨(R u70 Z272 70),Z1428,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3823⟩,⟨Z562,Z1715,(R Z2831 u56 56),Z4005⟩,⟨(R u81 (R u65 Z835 65) 81),(R u70 Z1944 70),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z4122⟩,⟨(R u70 Z1093 70),Z2253,Z3522,(R u70 Z1093 70)⟩⟩,⟨⟨Z315,(R Z1480 u125 125),Z2681,Z3883⟩,⟨Z610,(R (R Z1798 u67 67) u97 97),Z2850,Z4027⟩,⟨(R u81 Z928 81),(R u71 Z2000 71),(R u126 Z3301 126),(R Z4158 u56 56)⟩,⟨(R u71 Z1146 71),Z2304,Z3589,(R u71 Z1146 71)⟩⟩,⟨⟨(R u26 Z433 26),(R u32 Z1538 32),(R (R Z2722 u49 49) u61 61),Z3937⟩,⟨(R u70 Z673 70),Z1839,Z2909,Z4065⟩,⟨Z994,(R u57 (R u41 Z2074 41) 57),Z3372,Z994⟩,⟨(R u121 Z1255 121),Z2360,Z3696,(R u121 Z1255 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1371 u123 123),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3783⟩,⟨(R (R Z521 u67 67) u73 73),(R u32 Z1589 32),(R u126 Z2788 126),Z3986⟩,⟨Z739,(R u6 Z1912 6),(R Z3103 u123 123),Z4104⟩,⟨Z1045,(R u41 Z2185 41),Z3434,Z1045⟩⟩,⟨⟨(R u70 Z279 70),(R Z1452 u61 61),(R (R Z2619 u52 52) u59 59),Z3859⟩,⟨Z574,(R (R (R Z1744 u66 66) u97 97) u114 114),Z2836,Z4009⟩,⟨(R u26 Z856 26),(R u70 Z1950 70),Z3245,(R Z4128 u56 56)⟩,⟨(R u70 Z1100 70),Z2263,Z3548,(R u70 Z1100 70)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u32 Z1484 32),Z2691,Z3900⟩,⟨(R (R Z628 u69 69) u73 73),Z1812,Z2857,Z4033⟩,⟨(R u81 Z935 81),Z2005,Z3319,(R Z4164 u56 56)⟩,⟨(R u71 Z1153 71),(R (R Z2323 u105 105) u125 125),Z3614,(R u71 Z1153 71)⟩⟩,⟨⟨Z460,(R u32 Z1543 32),Z2729,Z3949⟩,⟨Z682,Z1843,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4071⟩,⟨Z1000,(R u57 (R u41 Z2081 41) 57),Z3378,Z1000⟩,⟨(R (R (R u26 (R Z1292 u25 25) 26) u28 28) u58 58),(R u126 Z2365 126),Z3715,(R (R (R u26 (R Z1292 u25 25) 26) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨Z162,Z1409,(R u121 (R u81 Z2532 81) 121),Z3789⟩,⟨Z528,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2806,Z3993⟩,⟨(R u48 (R u32 Z755 32) 48),(R u6 Z1923 6),(R u126 Z3204 126),Z4110⟩,⟨(R u6 Z1060 6),Z2205,Z3445,(R u6 Z1060 6)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1457,(R Z2641 u123 123),Z3863⟩,⟨Z579,Z1754,Z2840,Z4015⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R u7 Z1965 7),(R (R Z3258 u123 123) u125 125),Z4135⟩,⟨(R u7 Z1113 7),(R Z2271 u112 112),Z3568,(R u7 Z1113 7)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u32 (R u26 Z1493 26) 32),(R Z2695 u114 114),Z3911⟩,⟨(R u6 Z638 6),(R (R Z1825 u44 44) u52 52),Z2890,Z4038⟩,⟨Z951,(R Z2034 u56 56),Z3331,Z951⟩,⟨Z1163,(R (R Z2328 u105 105) u125 125),Z3619,Z1163⟩⟩,⟨⟨Z474,Z1547,(R Z2748 u125 125),Z3959⟩,⟨(R u7 Z694 7),Z1850,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4076⟩,⟨Z1004,(R u41 Z2126 41),Z3385,Z1004⟩,⟨Z1322,Z2419,Z3742,Z1322⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z1422 u90 90) u96 96),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3811⟩,⟨(R (R Z553 u28 28) u44 44),(R u50 Z1701 50),Z2820,Z3997⟩,⟨(R u81 (R u65 Z828 65) 81),(R u70 Z1935 70),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4117⟩,⟨(R u6 Z1076 6),(R (R Z2220 u105 105) u123 123),Z3505,(R u6 Z1076 6)⟩⟩,⟨⟨(R u71 Z311 71),Z1468,(R Z2646 u123 123),Z3875⟩,⟨Z596,Z1780,Z2845,Z4021⟩,⟨Z916,(R u71 Z1993 71),(R (R Z3263 u123 123) u125 125),Z4153⟩,⟨(R u7 Z1127 7),(R u41 Z2281 41),Z3574,(R u7 Z1127 7)⟩⟩,⟨⟨(R u41 (R u1 Z383 1) 41),Z1534,Z2700,Z3927⟩,⟨(R u6 Z653 6),Z1833,Z2903,(R Z4044 u56 56)⟩,⟨(R (R Z973 u28 28) u52 52),(R Z2063 u112 112),Z3339,(R (R Z973 u28 28) u52 52)⟩,⟨Z1202,(R u48 Z2333 48),Z3675,Z1202⟩⟩,⟨⟨Z490,Z1573,Z2753,(R Z3971 u56 56)⟩,⟨(R u71 Z720 71),Z1866,Z3095,Z4081⟩,⟨(R (R Z1027 u5 5) u17 17),Z2158,Z3413,(R (R Z1027 u5 5) u17 17)⟩,⟨(R (R Z1347 u28 28) u59 59),Z2424,Z3759,(R (R Z1347 u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1360,(R Z2433 u112 112),Z3776⟩,⟨Z507,(R Z1581 u96 96),Z2782,Z3981⟩,⟨(R u71 Z729 71),(R (R Z1900 u69 69) u97 97),(R (R Z3100 u122 122) u123 123),Z4089⟩,⟨Z1039,(R (R Z2167 u105 105) u122 122),Z3427,Z1039⟩⟩,⟨⟨(R u70 Z273 70),(R Z1449 u25 25),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3830⟩,⟨Z563,Z1730,Z2833,Z4006⟩,⟨(R u81 (R u65 Z837 65) 81),(R u70 Z1946 70),(R (R (R Z3235 u47 47) u61 61) u64 64),Z4123⟩,⟨(R u70 Z1095 70),Z2257,Z3524,(R u70 Z1095 70)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1481,Z2682,Z3884⟩,⟨Z616,Z1799,Z2853,(R Z4028 u56 56)⟩,⟨Z929,(R u71 Z2002 71),(R (R Z3315 u96 96) u112 112),Z4159⟩,⟨(R u71 Z1148 71),Z2306,Z3591,(R u71 Z1148 71)⟩⟩,⟨⟨(R u26 Z437 26),(R u32 Z1539 32),(R (R Z2725 u49 49) u61 61),Z3940⟩,⟨(R u70 Z676 70),Z1840,Z2910,Z4066⟩,⟨Z996,(R u57 (R u41 Z2076 41) 57),Z3373,Z996⟩,⟨(R u121 (R u81 Z1257 81) 121),(R u126 Z2361 126),Z3708,(R u121 (R u81 Z1257 81) 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1372 u123 123),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3784⟩,⟨(R (R Z522 u67 67) u73 73),(R u32 Z1590 32),(R u126 Z2793 126),Z3988⟩,⟨(R u48 Z746 48),(R u6 Z1918 6),(R u126 Z3198 126),Z4107⟩,⟨(R u81 Z1048 81),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3437,(R u81 Z1048 81)⟩⟩,⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),(R (R Z1453 u25 25) u61 61),Z2623,Z3860⟩,⟨Z575,Z1746,Z2837,Z4010⟩,⟨(R u50 (R u26 Z860 26) 50),(R u70 Z1951 70),Z3246,Z4129⟩,⟨(R u70 Z1103 70),Z2264,Z3563,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u26 Z1486 26),Z2692,Z3903⟩,⟨(R (R Z631 u69 69) u73 73),(R (R Z1820 u44 44) u52 52),Z2858,Z4034⟩,⟨(R u81 Z937 81),(R u48 Z2013 48),Z3320,Z4166⟩,⟨(R u71 Z1155 71),(R (R Z2325 u105 105) u125 125),Z3615,(R u71 Z1155 71)⟩⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),(R u32 Z1544 32),Z2738,Z3951⟩,⟨Z686,Z1847,Z3052,Z4072⟩,⟨Z1001,(R u57 (R u41 Z2083 41) 57),Z3380,Z1001⟩,⟨(R (R (R u26 (R Z1293 u25 25) 26) u28 28) u58 58),(R u126 Z2372 126),Z3716,(R (R (R u26 (R Z1293 u25 25) 26) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨Z164,Z1410,(R u50 Z2560 50),Z3803⟩,⟨(R (R Z550 u28 28) u44 44),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2817,Z3994⟩,⟨(R u48 (R u32 Z758 32) 48),(R u6 Z1924 6),(R u126 (R (R Z3205 u122 122) u125 125) 126),Z4112⟩,⟨(R u6 Z1069 6),Z2214,Z3446,(R u6 Z1069 6)⟩⟩,⟨⟨(R u71 Z301 71),Z1459,(R Z2642 u123 123),Z3864⟩,⟨Z580,Z1760,Z2841,Z4017⟩,⟨Z898,(R u7 Z1968 7),(R (R Z3259 u123 123) u125 125),(R Z4136 u56 56)⟩,⟨(R u7 Z1116 7),(R Z2274 u112 112),Z3569,(R u7 Z1116 7)⟩⟩,⟨⟨(R u1 Z370 1),(R u126 Z1516 126),(R Z2696 u114 114),Z3917⟩,⟨(R u6 Z644 6),Z1828,Z2896,Z4039⟩,⟨Z952,Z2049,Z3333,Z952⟩,⟨(R u32 Z1174 32),Z2329,Z3620,(R u32 Z1174 32)⟩⟩,⟨⟨Z480,Z1550,(R Z2750 u125 125),Z3961⟩,⟨(R u7 Z697 7),Z1851,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4078⟩,⟨Z1013,Z2135,Z3386,Z1013⟩,⟨(R (R (R Z1344 u25 25) u28 28) u59 59),Z2420,Z3746,(R (R (R Z1344 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1423 u90 90) u96 96),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3816⟩,⟨Z556,(R u50 Z1705 50),Z2821,Z3998⟩,⟨(R u81 (R u65 Z830 65) 81),(R u70 Z1938 70),Z3211,Z4118⟩,⟨(R u6 Z1077 6),(R (R Z2222 u105 105) u123 123),Z3509,(R u6 Z1077 6)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1476 u125 125),Z2678,Z3880⟩,⟨Z599,Z1789,Z2846,Z4022⟩,⟨(R Z919 u17 17),(R u71 Z1994 71),(R u126 Z3291 126),(R Z4154 u56 56)⟩,⟨(R u7 Z1129 7),(R u41 Z2283 41),Z3575,(R u7 Z1129 7)⟩⟩,⟨⟨Z421,(R u32 Z1535 32),Z2703,Z3929⟩,⟨(R u70 Z664 70),Z1834,Z2906,Z4045⟩,⟨(R (R Z975 u28 28) u52 52),(R u57 (R u41 Z2067 41) 57),Z3341,(R (R Z975 u28 28) u52 52)⟩,⟨(R Z1210 u96 96),(R u48 Z2340 48),Z3682,(R Z1210 u96 96)⟩⟩,⟨⟨Z493,Z1575,(R u50 Z2759 50),Z3973⟩,⟨(R u71 Z721 71),Z1869,Z3096,Z4084⟩,⟨Z1032,Z2161,Z3415,Z1032⟩,⟨Z1349,Z2425,Z3760,Z1349⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
