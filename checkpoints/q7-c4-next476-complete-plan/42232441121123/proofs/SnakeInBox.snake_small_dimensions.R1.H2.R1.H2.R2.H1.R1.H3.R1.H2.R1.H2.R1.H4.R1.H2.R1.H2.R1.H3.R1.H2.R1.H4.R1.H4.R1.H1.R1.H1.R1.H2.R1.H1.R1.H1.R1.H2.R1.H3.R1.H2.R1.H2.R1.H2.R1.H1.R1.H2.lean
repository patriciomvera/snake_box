import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2108301 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 128657222615126) (lf 155653) (lf 155653)) (lf 10994736874783114616866) (lf 5436448841) (lf 3227925)) (node (lf 663569) (lf 3691405331) (lf 6241869853) (lf 3342663)) (node (lf 7969822190145161576596) (lf 4094124061) (lf 13355938164705535475754) (lf 3408255)) (node (lf 88521290514576) (lf 1646665) (lf 136904835801273) (lf 12214255633))) (node (node (lf 1122437) (lf 4094009381) (lf 118761551593620) (lf 3359007)) (node (lf 12013756563) (lf 30239992635415) (lf 140202699579551) (lf 3391835)) (node (lf 837756402579759250) (lf 8523341855) (lf 7315742797) (lf 11275378728)) (node (lf 1351717) (lf 8560262142083443753096) (lf 210015244632126) (lf 17046683665))) (node (node (lf 110512261243017) (lf 7449485359) (lf 122060220711062) (lf 3260715)) (node (lf 47830836387863) (lf 855785096552431766) (lf 1859747) (lf 3424613)) (node (lf 14832345243) (lf 4228259873) (lf 17114718443) (lf 16644087928)) (node (lf 100617059377319) (lf 6241755205) (lf 3195139) (lf 117659019165736))) (node (node (lf 385055) (lf 8781505959783715651750) (lf 51133398278171) (lf 3391803)) (node (lf 1253401) (lf 105016045559987) (lf 16040878279) (lf 3424627)) (node (lf 10805829787) (lf 5167980613) (lf 202317387923504) (lf 1736711)) (node (lf 101716168335497) (lf 7449731143) (lf 3227913) (lf 119859250413626)))) (node (node (node (node (lf 9518817198302440767492) (lf 136354072559706) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167038635) (lf 114912791167120) (lf 3227927)) (node (lf 1712273) (lf 12282388627) (lf 121510733455517) (lf 3195211)) (node (lf 1269787) (lf 12685107373) (lf 131407546245291) (lf 3539327)) (node (lf 2885984291) (lf 1477220814650114056) (lf 136904768684216) (lf 13422362641))) (node (node (lf 1105927) (lf 11611234469) (lf 47834326425623) (lf 3162407)) (node (lf 1946361877) (lf 1396149973036711958) (lf 23623073872) (lf 3277149)) (node (lf 2214830107) (lf 105015911309487) (lf 15906726093) (lf 12483338298)) (node (lf 368677) (lf 58829979607107) (lf 210015244632126) (lf 102264782405656))) (node (node (lf 237573) (lf 7449468967) (lf 136903762043081) (lf 3375413)) (node (lf 84023517438318590189256710) (lf 136901614297241) (lf 7315431461) (lf 3391851)) (node (lf 12684861589) (lf 1441185969645944864) (lf 140203773485231) (lf 1105937)) (node (lf 11745419427) (lf 14027432139) (lf 3260675) (lf 139649252048936))) (node (node (lf 1695889) (lf 401449) (lf 1558295504352788506) (lf 3375425)) (node (lf 1261025489527685128) (lf 103916399648923) (lf 130857454813350) (lf 3375481)) (node (lf 10671579287) (lf 116561655931012) (lf 203416228479026) (lf 14630469639)) (node (lf 6789194545579406164104) (lf 14966989007) (lf 3244301) (lf 14228717640)))) (node (node (node (node (lf 1335431) (lf 139654620758136) (lf 1335431) (lf 1335431)) (lf 129205167022243) (lf 6107586627) (lf 3473689)) (node (lf 3422724115) (lf 4094058533) (lf 14832803997) (lf 3342675)) (node (lf 50031738707987) (lf 4228341815) (lf 1071986469458690218) (lf 1106053)) (node (lf 11476967587) (lf 128106595147973) (lf 17248788669) (lf 14362001425))) (node (node (lf 581639) (lf 12685025453) (lf 188022327394326) (lf 3375401)) (node (lf 117108525670547) (lf 101717107957911) (lf 23622975520) (lf 3408225)) (node (lf 4093911069) (lf 140200551866527) (lf 8523735147) (lf 1736837)) (node (lf 1368103) (lf 129207314800843) (lf 140754603065566) (lf 119856968712216))) (node (node (lf 1679505) (lf 12819243183) (lf 119311307448473) (lf 3506485)) (node (lf 118208171548823) (lf 136351858475160) (lf 1603340847549022244) (lf 3375473)) (node (lf 1302559) (lf 5033730115) (lf 7449976913) (lf 11274616839)) (node (lf 1384489) (lf 14027432133) (lf 3416479) (lf 117659958689846))) (node (node (lf 1433759) (lf 97318323159184) (lf 122610245001371) (lf 3506497)) (node (lf 119307817394327) (lf 855787295844221098) (lf 16712016073) (lf 3473785)) (node (lf 14966579351) (lf 47834058006599) (lf 3080313) (lf 16643981319)) (node (lf 8560118009301034123400) (lf 14966972615) (lf 3162383) (lf 136352864600136)))) (node (node (node (lf 73733) (lf 1417261) (lf 121510599237781) (lf 3195163)) (node (lf 10403094675) (lf 169328817618964) (lf 122610245099679) (lf 3473751)) (node (lf 120409073885339) (lf 4228309039) (lf 1941613) (lf 1187973)) (node (lf 15235080355) (lf 7969930299079227113608) (lf 17181671612) (lf 15704342545))) (node (node (lf 1630343) (lf 1433647) (lf 122609976533143) (lf 3506473)) (node (lf 1237015) (lf 105015642742935) (lf 811075) (lf 3514795)) (node (lf 6241624093) (lf 1144019321196232862) (lf 8523735087) (lf 14630821978)) (node (lf 10846892702916925472774) (lf 5436448843) (lf 17249067257) (lf 100066832859176))) (node (node (lf 1417373) (lf 16040452267) (lf 977398781112287384) (lf 3473719)) (node (lf 118209782210711) (lf 11584834534455804051498) (lf 15638225063) (lf 3482023)) (node (lf 2080595991) (lf 6644392003) (lf 202317522370640) (lf 12482723847)) (node (lf 1333088032240467976) (lf 8707854109071898132676) (lf 3547567) (lf 139650191573046))) (node (node (lf 1187857) (lf 417827) (lf 120960977551514) (lf 3227973)) (node (lf 119307280490633) (lf 855786745484361882) (lf 136355079848104) (lf 3219847)) (node (lf 270367) (lf 13893181639) (lf 3080313) (lf 10200743953)) (node (lf 58827831877675) (lf 5436465229) (lf 3293455) (lf 15705210986))))) (node (node (node (node (node (lf 286725) (lf 136353804124246) (lf 286725) (lf 286725)) (lf 102816082665643) (lf 663629) (lf 3277077)) (node (lf 1187977) (lf 3959840803) (lf 1567303803656044572) (lf 3424585)) (node (lf 7969822186296669536392) (lf 4094124061) (lf 13355938164705535279146) (lf 3441023)) (node (lf 88521290481808) (lf 40136939708425) (lf 140754200363224) (lf 12215001142))) (node (node (lf 1220741) (lf 7315234853) (lf 120960574849172) (lf 3408159)) (node (lf 801725406134829203) (lf 34638307581975) (lf 1004422578034032798) (lf 3440987)) (node (lf 981871590655615122) (lf 69823216705591) (lf 7315742765) (lf 12214255621)) (node (lf 303139) (lf 1663051) (lf 25636626494) (lf 17046839422))) (node (node (lf 6198790635083801870468) (lf 3154468903) (lf 119311441764553) (lf 3309867)) (node (lf 47832447000599) (lf 855784546461073558) (lf 15772442787) (lf 3457381)) (node (lf 10805813397) (lf 4094042145) (lf 16040943823) (lf 17046683653)) (node (lf 11745435815) (lf 7315497029) (lf 3219847) (lf 119858042454056))) (node (node (lf 9961593105864873607174) (lf 1450033) (lf 1558296054712647754) (lf 3440955)) (node (lf 18143619768341) (lf 105016045559979) (lf 15235342503) (lf 3473779)) (node (lf 10805829783) (lf 11953832472922519257092) (lf 811091) (lf 1736839)) (node (lf 128105521160359) (lf 12322920481182758551622) (lf 3260681) (lf 128655343566906)))) (node (node (node (node (lf 1204357) (lf 139652607492186) (lf 1204357) (lf 1204357)) (lf 102816082649251) (lf 6107619411) (lf 3375385)) (node (lf 1204243) (lf 12550824099) (lf 14832853197) (lf 3391821)) (node (lf 17044376608787) (lf 12685107357) (lf 130307900334251) (lf 57349)) (node (lf 2886000675) (lf 1477224663142154248) (lf 1153058409375531192) (lf 13422960712))) (node (node (lf 73735) (lf 12684992683) (lf 188022327492678) (lf 3211559)) (node (lf 10182728842672787832836) (lf 1396146124410372118) (lf 193520221159456) (lf 3342685)) (node (lf 1946378261) (lf 105015911309471) (lf 15906726061) (lf 13422362629)) (node (lf 92370051022980) (lf 12175328513094859710530) (lf 141304358887647) (lf 109961363914776))) (node (node (lf 9887797121271134814212) (lf 7449600047) (lf 119311441666201) (lf 3391797)) (node (lf 84023517546408279781031942) (lf 136901614182553) (lf 195720318304324) (lf 3457387)) (node (lf 14832345237) (lf 175926021586976) (lf 17114718415) (lf 1187975)) (node (lf 12282290339) (lf 13758980293) (lf 3293443) (lf 102266795671606))) (node (node (lf 1302663) (lf 97318524526761) (lf 122610379350219) (lf 3408193)) (node (lf 1261025489527668744) (lf 105015911276715) (lf 127558517047462) (lf 3408249)) (node (lf 12819095707) (lf 116561924366468) (lf 1859763) (lf 14630838362)) (node (lf 8560118009301034123428) (lf 13893198023) (lf 3260685) (lf 117661166649416)))) (node (node (node (lf 1335443) (lf 837765199746654370) (lf 6107586579) (lf 3490073)) (node (lf 5570207763) (lf 3422855189) (lf 995415378645057692) (lf 3359063)) (node (lf 10404224882845128286226) (lf 4228341807) (lf 1071986469458493610) (lf 139269)) (node (lf 12013838499) (lf 128107668906183) (lf 15906611389) (lf 14362484822))) (node (node (lf 1122439) (lf 12684992677) (lf 122610110881991) (lf 3408169)) (node (lf 117108525703317) (lf 105015777091751) (lf 193520221159456) (lf 3440993)) (node (lf 6241394717) (lf 140200551833775) (lf 7449960527) (lf 14362001413)) (node (lf 30239321546787) (lf 119860593524939) (lf 140754603065534) (lf 128653061865496))) (node (node (lf 1286277) (lf 16040468655) (lf 136903762026649) (lf 3359031)) (node (lf 118209782161559) (lf 136351858360472) (lf 195720318058532) (lf 3408241)) (node (lf 2214846491) (lf 5570601027) (lf 7449976881) (lf 11275395112)) (node (lf 26940786663461) (lf 14832738501) (lf 3449251) (lf 119858981978166))) (node (node (lf 1695903) (lf 1466419) (lf 122060556427466) (lf 3522881)) (node (lf 101715094462601) (lf 855787295844221082) (lf 16712016041) (lf 3506553)) (node (lf 14966841503) (lf 47834057990211) (lf 3080313) (lf 16644104312)) (node (lf 8560118009301034107016) (lf 16040714439) (lf 3211535) (lf 139651399532616)))) (node (node (node (lf 172037) (lf 3288703019) (lf 121510330671253) (lf 3244315)) (node (lf 12013707411) (lf 169328146415636) (lf 140202699612367) (lf 3490135)) (node (lf 102815008776339) (lf 4228309023) (lf 893035) (lf 10200743941)) (node (lf 12013887651) (lf 8560226109437932765320) (lf 15839494332) (lf 15704662122))) (node (node (lf 1122313) (lf 3288719403) (lf 122060287959238) (lf 3522857)) (node (lf 30238247673875) (lf 855785096552530086) (lf 811043) (lf 3539297)) (node (lf 85837127663781805736280084) (lf 1144019320927797406) (lf 69826438324303) (lf 15704342533)) (node (lf 10846928735012546469894) (lf 5167996997) (lf 17249059064) (lf 102265856147496))) (node (node (lf 1679517) (lf 12819226791) (lf 1117012018962432152) (lf 3506487)) (node (lf 6715326495144419672198) (lf 11584834534455804051482) (lf 16040927431) (lf 3506545)) (node (lf 4228112411) (lf 1613893) (lf 202317522370608) (lf 12483354682)) (node (lf 1333091880732508168) (lf 1695823) (lf 3383707) (lf 109963645616186))) (node (node (lf 139273) (lf 417811) (lf 122060489179290) (lf 3342661)) (node (lf 119309428007061) (lf 1548349) (lf 1925227) (lf 3416479)) (node (lf 2214830105) (lf 14430052551) (lf 141303956185305) (lf 10201735192)) (node (lf 58827831894059) (lf 5436465225) (lf 3326223) (lf 16644735096))))) (node (node (node (node (node (lf 286739) (lf 139652339056726) (lf 286739) (lf 286739)) (lf 129204361732267) (lf 663625) (lf 3326229)) (node (lf 1319057) (lf 12550856883) (lf 121510733455565) (lf 3457353)) (node (lf 7969822190145161576584) (lf 499757) (lf 13355929156955920744490) (lf 3473791)) (node (lf 1335331) (lf 44535120437257) (lf 140754200363192) (lf 12482723857))) (node (node (lf 1351813) (lf 90673421238059478307651620) (lf 990910679573102740) (lf 3359011)) (node (lf 1220629) (lf 11437260579116744491030) (lf 1144036915530023070) (lf 3490139)) (node (lf 981886983818403986) (lf 69823216672799) (lf 893005) (lf 12214902838)) (node (lf 3020234789) (lf 58829979623499) (lf 210015244632126) (lf 92369177608216))) (node (node (lf 7379382255801213173892) (lf 4228243499) (lf 136903762043093) (lf 3457325)) (node (lf 47832446984211) (lf 101717107875993) (lf 7315677221) (lf 3506533)) (node (lf 12684894365) (lf 175926021685296) (lf 16040943791) (lf 17046741118)) (node (lf 12282306727) (lf 7315628109) (lf 3227907) (lf 128654135607336))) (node (node (lf 1302673) (lf 401455) (lf 1558296054712647706) (lf 3309887)) (node (lf 1261025489527685140) (lf 105016045559963) (lf 16040648871) (lf 3506547)) (node (lf 12819112095) (lf 117111747322053) (lf 811059) (lf 14362001415)) (node (lf 128105521225897) (lf 14027448523) (lf 3178765) (lf 136351925076026)))) (node (node (node (node (lf 1335429) (lf 136355146301546) (lf 1335429) (lf 1335429)) (lf 129204361715875) (lf 5839151171) (lf 3408153)) (node (lf 1543675923) (lf 12550824083) (lf 14832853149) (lf 3457357)) (node (lf 50031738724379) (lf 103916332482716) (lf 129207851638955) (lf 1105925)) (node (lf 6644097059) (lf 1477224663142137864) (lf 17248919773) (lf 1736721))) (node (node (lf 188423) (lf 15906218155) (lf 188022327492630) (lf 3227943)) (node (lf 86321931657363) (lf 105015777091763) (lf 23623073824) (lf 3318163)) (node (lf 6241361947) (lf 140200551866551) (lf 130307833036972) (lf 13422862408)) (node (lf 94569074278532) (lf 120410416455883) (lf 141304358756543) (lf 14228324376))) (node (node (lf 1286289) (lf 91277957943850287122169894) (lf 136903762043033) (lf 3424565)) (node (lf 100615582834835) (lf 101717040758936) (lf 195720318304292) (lf 3285391)) (node (lf 14832607389) (lf 175925887369248) (lf 17114718383) (lf 10200743943)) (node (lf 12282355879) (lf 14832738507) (lf 3326211) (lf 109963377180726))) (node (node (lf 1433735) (lf 97318457409680) (lf 122610379350171) (lf 3440961)) (node (lf 101715094462613) (lf 105015911276699) (lf 130857454583974) (lf 3424633)) (node (lf 14966579355) (lf 1630279) (lf 1851570) (lf 15704342535)) (node (lf 8560081976655523119240) (lf 14966972619) (lf 3293453) (lf 119860189937736)))) (node (node (node (lf 89070240841860) (lf 1053937981860438178) (lf 12470404365078690807826) (lf 3522841)) (node (lf 1812127763) (lf 4093943829) (lf 122610245099727) (lf 3408215)) (node (lf 10404368998033204142098) (lf 4228341791) (lf 1062978719843958954) (lf 1187845)) (node (lf 11476983971) (lf 128107668906181) (lf 17181802716) (lf 14630469649))) (node (node (lf 1237127) (lf 15906349229) (lf 122610110881943) (lf 3424553)) (node (lf 702645114753925252) (lf 105015642841255) (lf 1859683) (lf 3473761)) (node (lf 4093878293) (lf 140200551833759) (lf 7449960495) (lf 14362386518)) (node (lf 30239724216359) (lf 128656686547147) (lf 140754602934462) (lf 136349643374616))) (node (node (lf 1417349) (lf 11745452199) (lf 136903761928345) (lf 3408183)) (node (lf 118208171532435) (lf 1531963) (lf 16040927459) (lf 3441009)) (node (lf 2214846487) (lf 6644342851) (lf 7449747505) (lf 12214255623)) (node (lf 10920688686960707141640) (lf 15906480325) (lf 3482023) (lf 128655075131446))) (node (node (lf 1695919) (lf 450611) (lf 122060556427418) (lf 3547567)) (node (lf 119307280507017) (lf 855787295844155546) (lf 15638012073) (lf 3539321)) (node (lf 1318945) (lf 12027628456416746422278) (lf 3080313) (lf 17046683655)) (node (lf 1400875) (lf 16040845519) (lf 3244303) (lf 14363033686)))) (node (node (node (lf 303109) (lf 3020251173) (lf 120960776315076) (lf 3277083)) (node (lf 10403111059) (lf 169328817504276) (lf 140202699612319) (lf 3539287)) (node (lf 120409073901723) (lf 8523341879) (lf 7315742797) (lf 10201636888)) (node (lf 15235113123) (lf 8560262138234951729288) (lf 2089087) (lf 16643981329))) (node (node (lf 40134926082057) (lf 3288719399) (lf 122060287959190) (lf 3162411)) (node (lf 47830433718291) (lf 855785096552530070) (lf 7181459523) (lf 3375461)) (node (lf 10537361557) (lf 4228358193) (lf 69826438324271) (lf 15704563818)) (node (lf 10846928735012479320070) (lf 5436448837) (lf 3162371) (lf 109962437656616))) (node (node (lf 1679533) (lf 16040452263) (lf 1794139) (lf 3522871)) (node (lf 7895918115861830975622) (lf 11584825526706189451290) (lf 16040927399) (lf 3359091)) (node (lf 4228112407) (lf 4899512387) (lf 1657385143260282928) (lf 13422362631)) (node (lf 1333091880732491784) (lf 5302214727) (lf 3178761) (lf 14228602938))) (node (node (lf 270353) (lf 3959873587) (lf 1810525) (lf 3162439)) (node (lf 6789122479188201341064) (lf 499771) (lf 61030211084363) (lf 3359103)) (node (lf 270365) (lf 14430101703) (lf 141303956185273) (lf 11274616849)) (node (lf 58827831861283) (lf 663631) (lf 3178773) (lf 17047388286))))) (node (node (node (node (node (lf 548883) (lf 128657491050586) (lf 548883) (lf 548883)) (lf 102815948431523) (lf 114912791199888) (lf 3211543)) (node (lf 1450129) (lf 12282388643) (lf 14832853205) (lf 3490121)) (node (lf 7969822190145161560200) (lf 499741) (lf 13355938164155175485482) (lf 3506559)) (node (lf 2617548835) (lf 1477224663142154308) (lf 140754200232120) (lf 12483436602))) (node (node (lf 1613957) (lf 11879686315) (lf 1761367) (lf 3457315)) (node (lf 1677893651) (lf 1396149973036711974) (lf 1144036915261587614) (lf 3178845)) (node (lf 1286173) (lf 96114251522628260181950494) (lf 892973) (lf 12482723845)) (node (lf 335909) (lf 58829979639883) (lf 210015244632126) (lf 100065759117336))) (node (node (lf 7379454313395251101828) (lf 4228243495) (lf 119311441764505) (lf 3440943)) (node (lf 47832447049751) (lf 136901614297257) (lf 6644342821) (lf 3539301)) (node (lf 14832378013) (lf 175926021685280) (lf 140203773485263) (lf 1187847)) (node (lf 100617059360931) (lf 100344827939109294114947140) (lf 3252619) (lf 136350717116456))) (node (node (lf 1433745) (lf 401453) (lf 1558296054712582170) (lf 3350935)) (node (lf 1261021641035644936) (lf 103916399648939) (lf 130857454813382) (lf 3252619)) (node (lf 14966595743) (lf 112163609419908) (lf 679987) (lf 14362402902)) (node (lf 128104984289417) (lf 14027448519) (lf 3195149) (lf 139650460008506)))) (node (node (node (node (lf 1204359) (lf 139653681234026) (lf 1204359) (lf 1204359)) (lf 129205167055019) (lf 5839151123) (lf 3424537)) (node (lf 1812111379) (lf 837769598262853778) (lf 14832804045) (lf 3440975)) (node (lf 50031738740763) (lf 1564735) (lf 1071986469458690250) (lf 1089543)) (node (lf 87650737709102135901454371) (lf 119310502125765) (lf 17248919741) (lf 1736849))) (node (node (lf 319495) (lf 11879686309) (lf 1540278906820018198) (lf 3309863)) (node (lf 117108257235091) (lf 101717107957927) (lf 193520221159456) (lf 3375457)) (node (lf 2214830101) (lf 140200551866543) (lf 1957999) (lf 1736709)) (node (lf 94569275629700) (lf 129207314784459) (lf 140203773386943) (lf 117657945423896))) (node (node (lf 1417361) (lf 11879702699) (lf 136903762026697) (lf 3473717)) (node (lf 118207768879251) (lf 136351858475176) (lf 195719646969892) (lf 3342703)) (node (lf 8117414157133615939732) (lf 4765294659) (lf 1144045712696787118) (lf 10201653272)) (node (lf 6715398561535624495238) (lf 15906480331) (lf 3350935) (lf 14228570166))) (node (node (lf 1695879) (lf 97318457376912) (lf 121510733373595) (lf 3473729)) (node (lf 119307280507029) (lf 105015911211163) (lf 130857051930790) (lf 3449251)) (node (lf 12819095703) (lf 47833655337027) (lf 2039929) (lf 15704580202)) (node (lf 8560118005452542083208) (lf 16040714443) (lf 3326221) (lf 128656283091016)))) (node (node (node (lf 1089541) (lf 1053944578930204834) (lf 121510599237829) (lf 3162395)) (node (lf 10134659219) (lf 169328817618980) (lf 140202699612375) (lf 3424599)) (node (lf 120407060603027) (lf 8523341883) (lf 1071985919098699946) (lf 1089553)) (node (lf 12013854883) (lf 119310502109321) (lf 17181802684) (lf 14630920282))) (node (node (lf 1368199) (lf 8707709976289488486564) (lf 119311441649815) (lf 3457321)) (node (lf 954848893111279748) (lf 105015642841239) (lf 876643) (lf 3490145)) (node (lf 6241361941) (lf 860289795624386718) (lf 8523735119) (lf 14630469637)) (node (lf 30239724199971) (lf 1679437) (lf 140203706269886) (lf 139648178307096))) (node (node (lf 1679493) (lf 12819226795) (lf 1117012018962530504) (lf 3424567)) (node (lf 118209782145171) (lf 34638710399003) (lf 15638225095) (lf 3457393)) (node (lf 4228128799) (lf 5033746499) (lf 7315529777) (lf 12214919222)) (node (lf 1333091880732508196) (lf 15906611405) (lf 3514795) (lf 136351656640566))) (node (node (lf 927837191354318982) (lf 483379) (lf 999920078253801626) (lf 3178821)) (node (lf 119309428007063) (lf 846779546229620890) (lf 136904835670185) (lf 3187075)) (node (lf 2214846489) (lf 118211393167559) (lf 3080313) (lf 17046757502)) (node (lf 32438613270563) (lf 1712209) (lf 3260687) (lf 14631469146)))) (node (node (node (lf 565253) (lf 3288703013) (lf 120960776315028) (lf 3490077)) (node (lf 12013723795) (lf 1499191) (lf 140202699579599) (lf 3359067)) (node (lf 120409073868947) (lf 8523341871) (lf 7315742765) (lf 11274616837)) (node (lf 8338730055520019054755) (lf 8560262142083443769480) (lf 25636626542) (lf 16644186232))) (node (node (lf 79790579942186610048679940) (lf 4228259887) (lf 118761685827734) (lf 3244331)) (node (lf 30238650343447) (lf 828762948696850582) (lf 1925347) (lf 3391845)) (node (lf 12684861595) (lf 4228358177) (lf 13503584176538449985582) (lf 16643981317)) (node (lf 11342766243) (lf 6241787981) (lf 3187075) (lf 14228455464))) (node (node (lf 918828892453732484) (lf 16040583343) (lf 51133398278219) (lf 3359035)) (node (lf 7896026205551422750854) (lf 11584834533905444192282) (lf 15637995687) (lf 3391859)) (node (lf 10551816850933027127318) (lf 5167947843) (lf 202317522141232) (lf 13422878792)) (node (lf 101716168335525) (lf 7449731147) (lf 3211529) (lf 117660227125306))) (node (node (lf 401425) (lf 3691405347) (lf 6241869901) (lf 3227975)) (node (lf 7969714099905612644488) (lf 4094124077) (lf 13355938164705535475786) (lf 3383707)) (node (lf 270361) (lf 963883583378350214) (lf 141303956054201) (lf 11275477032)) (node (lf 10994520702001000833058) (lf 5436448841) (lf 3195157) (lf 119861129461846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13aa409c4e30585 0x34c21f4815838a 0x20661628104902f 0x15cc36e86ff0dd1) (w 0x17cc031481b8ad2 0x170437c85f2903b 0x10ea40fc00900c6 0xc8c2d0482186f6)) (q (w 0x20562b588149047 0xec4412c49b08e5 0x14ac294805e904f 0x20ae37485709053) (w 0x1ba4416c6ff0ca5 0x16f437b85e4905f 0x22418c0090096 0x170c2f348338b7a))) (q (q (w 0x17ce2f985e78096 0x17a41ac5b90b69 0x144428b8235079e 0xa2c1468014906f) (w 0x20ee18588289073 0x15b241ec48b00bd 0x142c2b6483f897e 0x210606182a88a17)) (q (w 0x11d2421c5d50d85 0x29414d4845823e 0xcc425085b6908f 0x212e37d86ea9093) (w 0xcbc03b484d8d7e 0x80c17a484f8662 0x214e174847490a3 0x18c242ac3cf0b29)))) (q (q (q (w 0x12dc28348578dfe 0x216e260801490b3 0x13aa42ec25f00ed 0x140242fc1bf09e6) (w 0x145a430c4b70a36 0xfcc03b48638422 0xfcc42e48658a9a 0x219e11d81fe90bb)) (q (w 0xa641a380e30551 0x174c32486690cae 0x9d437e87030bb6 0x21ae222843c90d3) (w 0x170c2e084b90011 0x21561e6885490db 0x190630e86cd0c81 0x21be1bd8449087d))) (q (q (w 0x192a438c5790e7d 0x21ce2bb884b9096 0x19fa43ac443087d 0x1bbc381467f8dce) (w 0x1a1a43cc69710ef 0xdec43a46878bae 0x7400d829a90f7 0x197a43fc27710fb)) (q (w 0x1b9c316465f8bb6 0x18c0de85f51103 0x1c4c001870b037b 0xa2414380148e27) (w 0x221624b84409107 0x221e37686ef0da9 0x1bf2426c84d0aed 0x222e37488898dfe))))) (q (q (q (q (w 0xa6a446c8430c9d 0x15dc37586fb0c96 0x22462d18742911f 0x15d2449c88b0ae9) (w 0xa5a44ac5d10dd6 0x18c40ec489790e6 0x1bf244cc6530bb6 0x11142c4485790ae)) (q (w 0x22762ea86369137 0x1c7a44fc2850579 0x168a0eac2c703aa 0x167a450c5db0dfa) (w 0xf842cf48a38a6e 0x222c2d148a58856 0x1922453c5751117 0x16e443848a99142))) (q (q (w 0x22ae2d1874310e3 0x128424f854d00ed 0x1c5438685b30b6a 0x22be13481dc915b) (w 0x21f2458c01d0032 0x22ce30685d10c96 0x224245ac6f90c31 0x176c37e88ab115a)) (q (w 0x184c2eb86f30c16 0xc742d148ab8546 0x21c64388743116f 0xc7445cc275054d) (w 0x22ac43888ad0e86 0x182c2ed86fd0ca6 0x21c630985d70de6 0x21aa150c2a11165)))) (q (q (q (w 0x1c9c397884f093e 0xa9c38a870d04fa 0x15d439f8891061e 0x1bcc438830f0542) (w 0x176c2eb86530dfa 0x64075860b0c26 0x1c8c0bf80b90036 0x174c37685728543)) (q (w 0x185a438c66d109f 0x174c37646178dee 0x194c37f86689157 0x22ce1b2841c915b) (w 0x1682150c2a10e65 0x1ae4309487790ee 0x15d407586f31177 0x22fe37d86be917b))) (q (q (w 0x192a460c8930b3d 0x1bcc2ba48c38df6 0x19aa462c6130bae 0x192c43f48c79186) (w 0x64075860d0ba2 0x174c35948c98036 0x233612d80769197 0x1864089817f1191)) (q (w 0xa7c06586070b86 0x564000870b0542 0x230c30640018092 0x64075829d0093) (w 0x1aba150c01d0036 0x18662cf860d9112 0x1c2e00d80191179 0x1c2a45ec37b09cd)))))) (q (q (q (q (q (w 0x152c2d8470b82fe 0x160a467c49f1193 0xcb417948d189e2 0xbf439348d3850a) (w 0x235608482fb11a6 0x182a46bc1c509d1 0x6400d80eb1142 0x236446a874291b3)) (q (w 0x406187230542 0xa1417948d582fe 0xbec16b872711b3 0x235418781090542) (w 0x5fc00080c30e46 0xb5e12d83388003 0x18d246ac8890d79 0x176431d46358dde))) (q (q (w 0x236e08f82f88c77 0xe3246ec17f01d5 0x16e43a148df880a 0x238e20284b091c3) (w 0x15b2472c2750535 0x21bc39548e789c6 0x7c00c86850712 0x2372395c43f06da)) (q (w 0x6439585d50c22 0xbec179472b8036 0x1ccc05c872a91bb 0x1cac222872e8e57) (w 0x1c4c0ea472b8e66 0xc7c19e83fd057a 0x1d0c2d184b1061e 0xbf439385b9050a)))) (q (q (q (w 0x1bf4391801d0542 0x174c359860b0bb6 0x18442ea86370c1e 0x75600c801b01d6) (w 0x752308c56b0a21 0x228431841d582fe 0x1cdc20584648c63 0x166423e872f090e)) (q (w 0x176c34f82a105f6 0x6c00c80eb0c16 0x405c81d502fe 0x639580c30182) (w 0x17ea0eac5550961 0xd2a150c0630b9e 0x6446f45cf8546 0x1c2c39f45fb803e))) (q (q (w 0x9d444740018002 0x412385c01d0036 0x1bfc349471382ea 0x223e37786968e57) (w 0x238246fc8790855 0x19242ed86fd116e 0x1c8c470c2750536 0x1c6c00e801b0592)) (q (w 0x223414e48e98002 0x7400d88e091d7 0x1c7c31881d891c3 0xafc18781b109e6) (w 0x2e400e8019057a 0x23b618b88a08c63 0xa1414d87270c92 0x16e43a1863104e6))))) (q (q (q (q (w 0x23a400e801b0b12 0x1cba318c8e10e46 0x1c6c31888e188a6 0x22c2318c73f0002) (w 0xa6c32585d10c66 0xb2c391871f04ea 0x22c600e801b0592 0x1c6c45888e10b0d)) (q (w 0x18c639f86310002 0x22c62ed86fd0b51 0x168a470c47d0959 0xcb444848e98646) (w 0x1c8c1618891861e 0x9cc13a87270362 0x18dc14d887f03b2 0x17442ea86fd0c96))) (q (q (w 0x1ba437586f10bb6 0x7400d80190ae6 0xb1438f86310172 0x1c2c39180010e36) (w 0x224415e41d98c62 0xa6c43f82730e4e 0x176c2e886fd0c96 0x6c2ba86e90dd6)) (q (w 0x1c2c39180b9003a 0x1a120ecc1d90c62 0x111c21f46378db2 0x22461bc84e68d0b) (w 0x1ff241ec48d1079 0xdaa477c805088a 0x72427448f187a6 0x23d60e281f091e7)))) (q (q (q (w 0xdaa47bc09f01b5 0x223426648f98796 0xea41d28830911b 0x1194231810d0222) (w 0x20ca47dc1f903fa 0xc3c17848338b7e 0x23fe2f2804a91fb 0x240613b82fd052d)) (q (w 0x12c2481c17f01d1 0xbf41a3490582fe 0x1e1c484c17f120f 0x2a414c490b865a) (w 0x5e418d834a921b 0x244613a82a8921f 0x128a489c31b018e 0x30c1554915890e))) (q (q (w 0x88410f834c922f 0x246613a82aa8443 0x166a48dc21f0689 0x247617d833f11c2) (w 0x5f42f9c5f300c5 0x15841a68533077a 0x11443c7491f8ab6 0x7542ac84050f16)) (q (w 0xc6448e891f0682 0x1e413a82a70352 0x1acc33687470e2a 0x31c37685d30daa) (w 0x194c48c80c30ef6 0x13242b886e90bb6 0xc6c0af491d8f26 0x18c0be80c50216))))))) (q (q (q (q (q (q (w 0x17042fa804b0012 0x16fc2e185c70bca 0x6e4314862b0c5a 0x156410f82410a66) (w 0xd841ae84050ac2 0x61c0f684f50f16 0x1e43c9891d0362 0x1d1c38a80870106)) (q (w 0x188426481d10342 0x174c36a86e90bb6 0x392085c5710dda 0x12c2e1c0a902f6) (w 0x6e431485bf0bca 0x111c10f82410ef6 0x10143c785610ab2 0x7b427a878b06c2))) (q (q (w 0x20c03c81b1030e 0x6843a38715010e 0xd32120c4c903a2 0x90448c45c782fe) (w 0x1b5437485db0ca6 0x175c30986ed0ba6 0x752120c5710de6 0x16fc2f2804b02f6)) (q (w 0x1dec05f80630be2 0x156422385330a6a 0x1e41b084050f1e 0x1acc26487470e2a) (w 0x15c437685d30daa 0xdec1cd41d5843e 0x87e044808309ea 0x15822e0c6f90b81)))) (q (q (q (w 0x87c3c5840503aa 0x174c36a810b0482 0x13241ad85710dda 0x75620289048217) (w 0xc3c161421f8ef6 0x174c359821e8483 0xb143c585790dda 0x7140f681e909ea)) (q (w 0x13c296810b0f06 0x1e6c043808300a2 0x146c265410b8342 0x1e6c35f821f896e) (w 0x21dc32b410b8216 0x179618e85d7854e 0x1e3a309c6bf0995 0xd8447f4621888a))) (q (q (w 0x182c3c585bf0b86 0x242ed844f0b7a 0xd4c20786530f1e 0x1e4c06185690556) (w 0x9d428d86130c42 0x1e0c3bd81a30352 0x7cc0d881c50596 0x42c3cf84f303da)) (q (w 0x1c54043808300f2 0x6843cd84b70e8e 0x1bfc305410b8dbe 0x69c3bf45bd8ca6) (w 0x108a085c10b0b7f 0xaa2309c47d06b6 0x20ca316c0c30622 0xdbc1c44877881a))))) (q (q (q (q (w 0xd84265438986ba 0x247e0e98344923b 0x42a490c47d0845 0x10142b04895912a) (w 0x249620285589247 0x21c04184f303e5 0x24a613e82a8924f 0x1e4a495c5310b3d)) (q (w 0x9d415580c30c42 0x7b43c1877b0362 0x69c3bf82c70596 0x16040d080870106) (w 0x1e7c08585d10caa 0x5fc3bd410b912a 0x42c49385be8c43 0x42e0d088950f3e))) (q (q (w 0x193c17d80a50539 0x12dc26686c30baa 0x1332361c10b0f36 0x176433949278d7a) (w 0x24b620c80b68bb3 0x1b0e3cd851b0d85 0xd1a497c84d0999 0x24ce18b893182fe)) (q (w 0x11ea49ac3170b45 0x12dc2664937876a 0x14b4496859a9273 0x144027804d0e32) (w 0x13ba361c6c301c2 0xbec2cd492d8396 0x133428c829d1277 0x1bac2e8864b0d7e)))) (q (q (q (w 0x114c20c879f0ae2 0x133249ec0a5096e 0x1bac2e886bf0a36 0x1e3a49fc4b70ae2) (w 0x1e6c361877b127a 0xb1c15f410b8216 0x24f618785a28d87 0x12a24a0c4870845)) (q (w 0xb1c47a494388fa 0x12a24a2c0870106 0x9a42ad4947880a 0x252e23583b29293) (w 0x253603480510a26 0x66c4a7c19d0ad9 0x16544a682e30426 0x13c2d985b10b2e))) (q (q (w 0x30c21642e380ce 0x254639586e8929b 0xa6a4a9c17f0959 0x1abc2564955834e) (w 0x5fc21686930bb6 0x25663bd89578186 0x22ba0edc26903b5 0x1bb24adc03d034e)) (q (w 0x15d425688cb9196 0x1c6442d495d82fe 0x1bec36f485b8e96 0x1b742b4495f8d2a) (w 0x1ae432d46dd8bb6 0xbf416d49618d36 0x2596069810492c7 0x259e2ed86fd116d)))))) (q (q (q (q (q (w 0x1bbc32b482b9056 0x22dc15387030caf 0x11242c44969863a 0x13c4224839e92d7) (w 0x25b6044808306f6 0x25be4a388cb0ae1 0x1e7a4b8c9670dd1 0xa1c10949739056)) (q (w 0x1e1c46c878292eb 0x25de1ad842091b3 0x146c29782e30f35 0x16e42b0855f0a32) (w 0x175435a84a885c7 0x9a417185d58dae 0x25da171c78b080a 0x25b41714977814a))) (q (q (w 0x25e6084846485c7 0x1dfa4bdc275052d 0x160c171897d89e6 0x218a171c5b9088a) (w 0xc443c348638986 0x15b413988390552 0x5410f879b0986 0xe6405c80cf06b6)) (q (w 0x1d2c38c837b10ea 0x194c3c180890106 0x174435f86e90bb6 0x1acc4a3878b0dd6) (w 0x1e7c2b986ed0ba6 0x174623e878f05c6 0x17442edc95d0ef5 0x11f43c782e30f3e)))) (q (q (q (w 0x1acc4a3878b0886 0x1e7c2b986ed0ba6 0x174623e878f05c6 0x35c158885b0ad9) (w 0x1e2c2e8837b10ea 0x11f4171879f12de 0x106c1cc42b18f1e 0x41408384390ba3)) (q (w 0x110c04480850106 0x1e2c15885db0f1e 0x11f4171879f12de 0x69c14b42b18f1e) (w 0x19424384a485c7 0x1e6a2e9c78f00d2 0x174a2edc92b107e 0x1bfc36842b18562))) (q (q (w 0x194e2ac85d38dfa 0x1d2c076809701b5 0x19448a46bf80ca 0xac6158878f00d2) (w 0x3fa48ac72b0d5d 0x114c4ac45d18ba2 0x25fe052829892b3 0x24da4c0c4870f1d)) (q (w 0x1ae435b4983823e 0x25724c3c4b3130b 0x254a4c4c77b08fa 0x1bb637686ef0d66) (w 0x10144a9c17f0965 0x19c448387869317 0x1adc3c186b9065a 0x1e4c0bf84ab12b2))))) (q (q (q (q (w 0x1e2c202830f088a 0x12ae2dc85b5089e 0x15b428b883912e9 0xe8c297879b097e) (w 0x118c2cf892b0f06 0x1a5c3508707129a 0x1adc37786fb0d72 0x101425486b30d62)) (q (w 0x19c02787190e96 0x102c25587a30816 0x113c222878b0f26 0x11f43bd89890f3e) (w 0x25bc3cf44ab8562 0x12ac22884530f16 0x134028847d0926 0x17d403144ab8f2e))) (q (q (w 0x146c44a89388beb 0x258415448398f36 0x2256061894d063a 0x24e246fc8df0b3d) (w 0x1b6436b49598a36 0x2626382855f12eb 0x24aa4c6c36d0855 0x10f24c7c5310ca6)) (q (w 0xa141798123013a 0xc7418b87830f0e 0x26461878065009a 0xc3c18e831711b1) (w 0x9a428d892291b3 0x143c3bf879b1327 0x135c279878b0766 0x1b6436b896d09b6)))) (q (q (q (w 0x1a402885a30e0a 0x26464c8843b0b12 0x11942d1810911b1 0x1bec35c86a10e0e) (w 0x1ade20586b10d6e 0x1e0c3c382850bb5 0x176e2d188b7062e 0xd2c2be81070c41)) (q (w 0x106c27b877f04d2 0x2140418399073e 0x251c3c5898d0112 0x19a4232810911b2) (w 0x1bec37f86970d42 0x1c0c38086fd0dde 0x11f420586b70bb6 0x16e43d185910956))) (q (q (w 0x3b405a46218f2e 0x25b41b38421012e 0x18843c9886b1322 0x16442c685b90f46) (w 0xac4026871900a2 0x228436846218956 0x1e2c3bf82691246 0x1a5e2c184f109e6)) (q (w 0x1e1c142850b05e1 0xc3c18e83170f06 0x165c28c852d0d2e 0x12b2285c04f00a2) (w 0xd3433986750d76 0x1dec3bf817f04d2 0x19ce2c382c9058e 0x9a43bd82cb0efd)))))))) (q (q (q (q (q (q (q (w 0x1a5e1a3834502fe 0x1bf437f86690b0e 0x19cc3c1831d116e 0x12ac23e850b05f6) (w 0x25d4337450b8c42 0xbec34b85590cdf 0x14b4202851b0b2e 0x13c42a0878b0f36)) (q (w 0x14bc187804f00a2 0x16c42da85870b06 0xac4310850b0f46 0x16fc14d450b8956) (w 0xa1c0c986bf03d2 0x15b43258273032e 0x1bac42d80150df6 0x10842bc80a5012e))) (q (q (w 0x14421e882106ce 0x21c04187190e96 0xac4255850b0f3e 0xdb405c85d08b7f) (w 0x1bfc349842b085a 0x1bb43c586e90ef6 0x1e4c205896f0ae2 0x11f4285879f0b7e)) (q (w 0x1e5c04480850106 0x13402884930956 0x27417944ab9302 0x16fe2a085b08a17) (w 0x174638c874b1105 0xbe2310c0a10241 0x19d432e464b8a1a 0x19ce38185a28cbb)))) (q (q (q (w 0x1a0a349c4431041 0x143423d46838dde 0x183e377860e8a1b 0x1a6c35c87070b3d) (w 0x1ade37786c08d2f 0x15b235fc2690b8d 0x9a42b046c1850a 0x16c237ec5190ddb)) (q (w 0xcb4161485b8b72 0x236613b82969107 0x108a4b6c30f0b6d 0x10aa4c0c023004e) (w 0x1fb24afc56912be 0x17c24c8c809089e 0x4fc23c45f18dee 0x265e0b78440932b))) (q (q (w 0x107a4ccc77300ed 0x9d43e5499b888a 0x12414c499d84ee 0x8c01384208093) (w 0x268619785b2933f 0x15a2466c0371199 0xc4415346df8dbe 0xce24d2c27d1347)) (q (w 0x17418649a782e6 0x123c02f49a980b6 0x194c41149ab8922 0x5bc0b9886a8ca7) (w 0x4fc42a805e9047 0x26b623a8473046a 0x14b24d7c4870b32 0xb0a4d8c05b00b2))))) (q (q (q (q (w 0x71415d49b38396 0x134c25c8362936b 0x1bdc33e49b7899a 0x26e628c85608cfb) (w 0x177603185f10bb9 0xbe4178813f106d 0x26ee20587f6906f 0x142a4dec4970b6d)) (q (w 0x844178450b851a 0x27062a085b6937f 0x4124e1c0c30f59 0xbc24e2c04108aa) (w 0x6b24e3c197032a 0x11542c541918322 0x146c3fc458b89ee 0x272e2b3894c9393))) (q (q (w 0xa9a4e6c2fb05e1 0x19e211fc23f047a 0x184417846798dce 0x17062e080088c23) (w 0x273e0d880b90555 0x30c15589610861 0x1b6435a49d184ea 0x102c21546d78dae)) (q (w 0x12c35685ec93a7 0x275625f84ee8bdb 0x9261258249054d 0x18a4ebc22d0429) (w 0x5b417945f18be2 0x1b2637d86c893b3 0x19324edc28d05e5 0x1b64365464d8dde)))) (q (q (q (w 0x12fc2a1850e8d97 0x174c2d049dd8762 0x277e14289b48ba7 0x23e2113c22704d9) (w 0xf2c1da48f9804e 0x6ae01281aa93c3 0xd9a0d6c0250359 0x9c1b54367804e)) (q (w 0x606042818086d7 0x9b20d7c025035d 0x8c05b426d810e 0x37e01a80de816f) (w 0x3720e7c037039d 0xd406d40dd806a 0x217601c885c81b7 0x11210dc21b10cd))) (q (q (w 0xcc02140458066 0x60e04281828087 0x9ba138c08704e1 0x8c05a426f810e) (w 0x101e0448406816b 0xda2023c033008d 0xe41bf4369804e 0x1026044840886ff)) (q (w 0x23c2433c03511ed 0x13cc4a248f1804e 0x89e043822691ef 0xfa0c8c2290321) (w 0x130442f403f8032 0xd8e00f83628453 0x6ea1bac03106e9 0xbc0dc41bb805e)))))) (q (q (q (q (q (w 0x32e01680ca8373 0x322055c01b0155 0xe443240c9805a 0x219616589c490bf) (w 0x162a4a2c2871365 0x1714004458b8596 0x17262e480088b8b 0x222e5c5cb0011)) (q (w 0x17ac02540098b9a 0x17a62f4804a8b9b 0x18a025c5ef0095 0x17e403145eb8bee) (w 0x4ee30f813a80c7 0x63a0afc62302bd 0x189c0c745ef8c4a 0x8963228224831f))) (q (q (w 0xf1a126c6470499 0x1a341e345f78d16 0xf8e34783e2878f 0x15a220ac6910829) (w 0x1b842b445f98dc6 0x15a637285688c3f 0x8920c7c6d9031d 0x1b641e342258db2)) (q (w 0x188e35c869a878f 0x4ea312c6b90d49 0x19d430a413b8d72 0x189e37f869e8c2b) (w 0x19822f7c6ff0bdd 0x1bec35046458df6 0x17de37d85f68c8f 0x187a330c6fb0dbd)))) (q (q (q (w 0x1bdc314461f8dde 0x18f637b863c8c53 0x1a222ffc6f90bfd 0x1b9c2f046758df2) (w 0x180637386008bc3 0x1712304c6e70c11 0x1b342f145c58dce 0x172636685c88bc7)) (q (w 0x17aa2e6c6cd0b99 0x1ab42e545eb8d9a 0x18e35680628b97 0x22302c6670c09) (w 0x199c02540098cce 0xd601a80148097 0x52037c06f0029 0xa400a46678e1a))) (q (q (w 0xce01980148053 0x5201bc0370029 0x1ac00a40398072 0x1b6036801480d7) (w 0x52344c7490029 0x1dac00a468b8e96 0x1a3e3ad80148d1b 0x52348c7530029)) (q (w 0x1d7c00a469b8e9e 0x1a863b780148d3f 0x52352c7770029 0x1d5c00a46ad8ee6) (w 0x1b363b180148d73 0x1da00ac7670029 0x4403b400f801e 0x1de38880768023))))) (q (q (q (q (w 0xfe03d802b007d 0x10a022c0210089 0x8402340438042 0x89e1278226808f) (w 0x199a0c8c0250321 0x1c3c014424f802e 0xce01080328053 0x1a2a333c7170d11)) (q (w 0x1c6403b46898e32 0x1a2e39c868c80ef 0x1a42346c7290d1d 0x1c7434d468f8e42) (w 0x1a6e396869e8d23 0x1a9234fc73d0d41 0x1d0435646a18e8a 0x1ab639286b88d4b))) (q (q (w 0x5235cc7310d99 0x8b428b40158e6a 0xc441a246cd8a1e 0xb8e13b82e28db3) (w 0x113c36fc4f10b11 0x1224366805e8dc3 0xdc277446b88d6 0x16c09046e38072)) (q (w 0xd401b82c08dcb 0x35c15e46e7851e 0xac4242846a8ddf 0x10840a5841c8563) (w 0x1ec406187d288d7 0x2c006828e8def 0x11e04180468df3 0x129a37dc17101bd)))) (q (q (q (w 0x129a37fc06f00d6 0x12dc265470d80e2 0x1f2a38cc69f0e23 0x5b40904739916e) (w 0x1d2649a87388e83 0x10fa204c3e90811 0x84a3a5c039006a 0xfb43a7c5170d9a)) (q (w 0x724277475380ea 0x1d6e0b681228eaf 0x17ca3afc0c30861 0x20da3b1c40307fa) (w 0xfc41cf47678422 0x814289476b87d2 0x1dce13e82a68edf 0x1ba2171c2fd05c5))) (q (q (w 0x10b23bbc57511da 0x19d41d548378816 0x22d440e43ab903a 0xc5c45482e28ceb) (w 0xdd400486809153 0x1c021eec03107ba 0x12ec1ee46818cc2 0x2540948112916b)) (q (w 0x19d408948ed82aa 0x26ce2b988088ceb 0x1a2a4e2c2770cc1 0x1e5e3cb800f0022) (w 0x278e16484550b0d 0x2796040807d0961 0x1f624f3c44f11a1 0x10141c549e98622))))))) (q (q (q (q (q (q (w 0x27b630085e893d7 0x19ac4f7c2690689 0x27c617182fd1186 0x20c24f9c0ab0531) (w 0xb242c348318222 0x172430149f588a6 0x12dc33049f78156 0x22a43bb87c693f3)) (q (w 0x27f643982e293f7 0x27fe4fd88110f92 0x179a500c56b0579 0x1486266881d0a42) (w 0xdfa501c2691245 0x17f40554a0587e6 0xc8e19182a8940f 0x45405586010c35))) (q (q (w 0xd1c094808f02a6 0x282614c82db1262 0x24c4505c5d90e11 0x5342494a0d8b46) (w 0x186630c8946941f 0x198c35188fb05b1 0x284e20287ee9423 0xa5a50ac67d0ced)) (q (w 0x34c15e41a5834a 0x11fc1ff84a8942f 0x286e223841c9433 0xa6250ec5f10ced) (w 0x10443304a1f85fa 0x34c21e4a21897a 0xa6a512c4471447 0x22fc46184cf12ee)))) (q (q (q (w 0x1edc16487d892ef 0x160a513c5c70db2 0x10144c74a29888a 0x104c2e2498f8a36) (w 0x28b64a387e89457 0xd9a517c31113e1 0x108c2278a3187aa 0x1d02519c487083e)) (q (w 0x17c42a84790132 0x26044d78a330292 0x121c2cc8595046a 0x26be1f689e090ab) (w 0x1652519c8290b2d 0x28224d6c599135a 0x193413b831705fa 0x176438086450e06))) (q (q (w 0x69c2694a098e12 0x69c43988d8946b 0x28e62ff80aa946f 0x148625b853d0a41) (w 0x28ee29284030ab1 0xda51ec03d0719 0x5e41a34a3f801e 0x231c14c4a4185fa)) (q (w 0x2342522c9311487 0x12dc4004a4788aa 0x45432082009493 0x234622488d08c83) (w 0x1982525c4bf0a21 0x12dc406435586aa 0x1ec03f81dc949b 0x72c1be8a3e949f))))) (q (q (q (q (w 0x112c1bd843e94a3 0x110424a8a3e94a7 0x1afa52aca510396 0x249a52bc8c30cd6) (w 0x65410949278dba 0x21b625d886c94b3 0x39a52dc3e10855 0x297600d80190002)) (q (w 0x10b252fc3fb0961 0x298e0468a61881e 0x1c8a4f6c9ed0155 0x44352470b8e16) (w 0x299e04780aa94cb 0x1aa2534c0110d1d 0xdc41c54a6b8b9a 0xa243734a6d87f6))) (q (q (w 0x29be06982bd050e 0x1aca191c27d0645 0x230c4aa4a718c1e 0x24324aac5750dd6) (w 0x1482181c2770606 0x27ac3ae4521834e 0x19aa486c0310056 0xf841c349eb8c8a)) (q (w 0x4f404c80b494e7 0xac01781da94eb 0x29e60e684ee94ef 0xefe25883bf0959) (w 0x11e253dc16d08f1 0x14ec2904a7d94ea 0x29fe08684648a43 0xa1c540c4c30ad9)))) (q (q (q (w 0x100428e85589507 0x251c09984b0950b 0xfc42524a87880a 0x2a2e18b89089513) (w 0x29fa546c7090bb2 0xa242b64a7f8902 0x2a4620184a8951f 0x11ca300c6010155)) (q (w 0xe441b34a7b94f6 0x2a561f384069527 0x802546ca8d1269 0x17f431e88331442) (w 0x11f44a34a978156 0x12d44c684ea9533 0xbf44f7498d8c3e 0x12c405c87129537))) (q (q (w 0x2082389c40b085a 0xbec16d48218892 0x1b7e22a86de953b 0x2a7e069844d0209) (w 0x2822550c8a10cd1 0xb2436f4a0988ba 0x62c10e8a968dbf 0x25a446c82990486)) (q (w 0xb6c088810d05b2 0x9dc17e83170c8a 0x10fc4118a88843b 0x1f045128a6f01a6) (w 0x11c3de84050e26 0x8743dc82c90dbe 0x1e942298a090f86 0x223c4c285d91516)))))) (q (q (q (q (q (w 0x1c0438387090c9a 0x1c7c16a85a30e06 0x27ec18b87510e42 0x87645487bf1152) (w 0x10c434c86371219 0x1c4e04087628d33 0x1ef2411c40d0855 0xf2c23c49fb880a)) (q (w 0x107a537c05f1413 0x111c20f4a97890e 0x2a9604680c89547 0x12b2553c4430839) (w 0x208a554c17d026e 0x12f42e24aab86de 0x100c1e18558897b 0x5e418985f28787))) (q (q (w 0x1aea556c3fd0806 0x121c20e4aaf8bb2 0x133c405835b1563 0x1ff42b1840b08a6) (w 0x17842f44ab3885a 0x201405c8ab2956b 0x5d41878a9f0582 0xec0d887d90f6e)) (q (w 0x171c1a68a27068a 0x19ac0ee81d70db2 0x230c421889d0e56 0x69c171864f0c92) (w 0x27fc3e4826905fa 0x29d421149ff843a 0xd9a54fc475144f 0x2ade20e8ab38796)))) (q (q (q (w 0x10ba55cc17f0695 0x293a55dc031005a 0x25d42ac4a4f834e 0x2afe42185f8957b) (w 0x235610f88d51255 0xdfa4acc1a712b1 0x2562560c50f07d6 0xc32561c64f1086)) (q (w 0x9941a24ac5846a 0x44408680aa958f 0x14dc1b888de9593 0x15d4425829891bf) (w 0x1ec1c687889097 0xd6c20e407b8102 0x8c01384248f13 0x2b2e0088034884b))) (q (q (w 0x1d3a566c365154d 0x9ec14c474f8ad6 0xb1c0f74acf814e 0xdbc2174ad1838a) (w 0x91c155442f881a 0x130434f4ad38552 0x2b5e0b480da95ab 0x2b6624f854b0b6d)) (q (w 0x2b6e25d82790cc1 0x2b7625d82790c3d 0xa5a56fcabf0995 0x2b8e2668ae18aca) (w 0x17c2572c6b70c9a 0x2b9e1548ad30636 0x2afe25b8abf12b1 0x2524574c8bf0da5))))) (q (q (q (q (w 0x26c145803895d7 0x221c2b94aed8ada 0xbe2578c55915df 0x1952579c2f30456) (w 0xf5402f4af58cc2 0x16642ca83090616 0x165257bc855090e 0x26ac02f8af987aa)) (q (w 0x24e257dc3090616 0x60407e49398352 0x2bfe0b3818095fb 0x267a580c1650b69) (w 0x26043984b03888a 0x2c1e1f68478960b 0x1a3a584c1750959 0x13dc2c44b0b84d2))) (q (q (w 0x165c2a3852c961b 0x15c19882e100ee 0x16d442d825f00aa 0xcd437c4b0f8b72) (w 0x97c587854b00ee 0x2c3e2dc885b0b6a 0x13bc588c4f106fd 0x15ac03b825b09d2)) (q (w 0xcdc15a84ee9627 0x15ac589807507e2 0xad658785af02e6 0x15ac157858109d5) (w 0x161426e82c0855f 0x113c1bf86f9055e 0x12740b88493133e 0x16cc1fa854d00ee)))) (q (q (q (w 0x16e40298057056a 0x16ca03bcb05161e 0x1a7c18782af8a82 0x22fc32e89590552) (w 0x30c4a686950d3a 0x114c34586910816 0x16e4006800b090e 0x9cc279868f0e62)) (q (w 0x2c1403b82850e4a 0x16e42c385850e6a 0x13aa15ac00b001a 0x16cc1fa84dd86fe) (w 0xaac15481b1061e 0x30c4a6869d0cba 0x1a2c2c086910816 0x121c4cf844f08a6))) (q (q (w 0x2c3c2dc82730ad6 0x1c94582800b001a 0xad439a8077050a 0x225439240778e62) (w 0xe7454a83a0856b 0xe86013802100ae 0x1a3a15ac2730569 0x3400584f3157e)) (q (w 0x2b44454868e8df3 0x1ca43a7873d0df2 0xfac1f982b5050a 0x84012837f00ea) (w 0x1dc3a2869104e6 0x2c14243868b0816 0xad639a800b001a 0x15ac273852f0c31))))))))) (q (q (q (q (q (q (q (q (w 0x30412583aa8c33 0x168c2cf892b06c2 0x28f41c4842d08c6 0x1a0c44786471112) (w 0xf435986b10d5e 0x1a3c202894711be 0x34005861909e6 0xad420587170e1e)) (q (w 0x114c345872d0d22 0x2c1423e8487089e 0x1d1439a800b001a 0x60203bc73100ee) (w 0x58e083810302c6 0x8c03b84210e61 0x19b41a24077804e 0xad60d3826915ca))) (q (q (w 0x1cc21c4c2690db1 0x1de03b83ab9606 0x227430cc26903ad 0x1be616585868db3) (w 0x20ca3a7c9850961 0xd1a46fc4b90976 0x224c3a4487190e2 0x2e40ba80fc952b)) (q (w 0x1dc45386a495cb 0x229e18b800d0016 0x14c011802102c5 0x2bfc5808180961f) (w 0x2c4e0d3892e9603 0x1dc58ac5710d49 0xa9a58bc00d0016 0x5fc3484b19863a)))) (q (q (q (w 0x1a2c4a086b89637 0x8c006800b0816 0x260435c4b1d804e 0x2c861078510963f) (w 0x1ab418b82850d19 0x6a418282969647 0x2c9e2978af0964b 0x10b438e84470029)) (q (w 0x104c006800b12ba 0x108c23e84870d16 0x1cac0138023133e 0x1dc3528b170dd2) (w 0x2ca6398800d0016 0x9c01189430845 0x1cc458b86f3130a 0x2cae223899e9287))) (q (q (w 0x2ec00a871d0d72 0x340058b29018a 0x2ca620284b28177 0x114423e89470e59) (w 0x1c7435c899f0846 0x9c01182fd159e 0x2ec35682850e52 0x1bcc4c286eb1186)) (q (w 0x2c03b86a50af2 0x11f458f40bb801a 0x2cb6006800b163f 0x2cbe13282490ab5) (w 0x1c4c0bc8b2d0959 0x1bcc4c2870f002e 0x2cb42544b31962e 0x1bcc4c28b311667))))) (q (q (q (q (w 0x25d4374882d165e 0x2cc61398b170de2 0x5fc40e8a390531 0xc141a2834d0636) (w 0x2cc4133856107fa 0x230c05d87170e1e 0x2cbc37a85d90dd6 0x1bc44ba86e9105a)) (q (w 0x12b205dc273162e 0x261405d817d163e 0x340058b170de6 0x252e1f6894a8177) (w 0x165c2cd85ab0a1e 0xa3a51cc56b00ae 0x15ac2d5851105ce 0x28e414f800d0016))) (q (q (w 0x252e02b894a851f 0x152458fc2e70425 0x16544a5850f0a2a 0x146c34f8a39051e) (w 0x15ac02a80bb0a32 0x171205dc00d0016 0x25c458b428f8346 0x1a7a05dc0bb0e8a)) (q (w 0x3400584b70a82 0x1cb44c586909297 0x2c7400a8443088e 0x108c23e894b0dba) (w 0x9cc0138023133e 0x2c5c37989850dd2 0xc3c2db800d0016 0x1cc418e87450176)))) (q (q (q (w 0x99c18283449297 0x252c58b86f50bb2 0x1c8427a81ec92e3 0x9411c81b504da) (w 0x1c860d880550042 0x2c760be8307068d 0x252c58b86f50bb2 0x1c74225843c9663)) (q (w 0x1c4c06380bf002a 0x101434d87211662 0x2ec38780171286 0x252c15480b9054e) (w 0x2c58b86e9105a 0x2ee4b88273001a 0x92613282490abd 0x4c61a581310689))) (q (q (w 0x2bf22d3c5370b4d 0x8c0108335056e 0x3405d86ad00a6 0xc5452042b78016) (w 0x1ab415682b68e43 0xab6005800d0176 0x1cf40d485350e25 0x12a42568a3902f2)) (q (w 0x16dc2d9858d1552 0x5c4ae871d055a 0x11f437989850e1e 0x14c186852f160a) (w 0xa14394890100aa 0x1bac46180bb0d5a 0x2c03b86a5162e 0x229c3a24077801a)))))) (q (q (q (q (q (w 0x9cc17e829900ee 0x2ec35682850e52 0x1bac461800d0016 0x5f45564077962e) (w 0x5c1a6855f068a 0x1bc44ba87170e1e 0x1dc58b86f50bb2 0x1ab4142872905fa)) (q (w 0xab6006800b0176 0x1bcc4c285571665 0x1ca448081a9055a 0x2c5c37588c3050a) (w 0x3400580bb0d5a 0x5f40bc8762856f 0x155e38b870f002e 0xc0c4cf84510e39))) (q (q (w 0xd1c18a87130d72 0x1564202869b0aae 0x6a41568265056e 0x1bc44ba870f002e) (w 0xbf403b86f50bb2 0x1ab414287291202 0x2c5c37588c30176 0x15b203bc00d0016)) (q (w 0x31c21640bb896a 0xab625b881a818f 0xade01380231281 0xc9619280bf0551) (w 0x13ba2abc53b0be1 0x23842ca48a7839e 0xbe403882150a12 0x1a341fa875b0946)))) (q (q (q (w 0xc3c18885b50b66 0x16e432e86b30552 0x10b43a2869d111e 0xadc345840b112a) (w 0x2c21380c30d72 0x1dc02a8053001a 0x14260bf872504ea 0x2c28483ab0029)) (q (w 0x2cb44ae43ab801a 0x2c00683ab0d4a 0x142627985888757 0xc443adc2f30d19) (w 0x37c0b482a902de 0x1dc006800b0172 0x2256392842704ea 0xbda483c311120d))) (q (q (w 0x5bc2da4943842a 0x252e07f80df0df6 0x25c6107832f05f1 0xfa4cfc25f0675) (w 0x2cac3984a39956a 0xbe2520c3ab0e3a 0xbec3ad420f841e 0x340058347120e)) (q (w 0x3fa3adc72500ee 0x1ba40ba882d112a 0x8c010857510e2 0x290439a83ab0e3a) (w 0xc3417e87250622 0x2ab602a805305aa 0x2c2dc8b011295 0x1c7402980230042))))) (q (q (q (q (w 0x1a924a5ca410756 0x2c006894b155a 0x2ab601f8a6c9297 0x17f430185f10bc6) (w 0x74c2f1c23f0156 0x1dcc1548345011a 0x20b42ec88d90532 0x5f40bc88c30c6e)) (q (w 0x1bac37886e90dea 0x1a94396857510e2 0x1ae44a5845308a2 0x34005831105fa) (w 0x1c7413a87170e1e 0x1c9452087350756 0xa642f1834483a7 0x230c1d587170e1e))) (q (q (w 0x176437886370dd6 0xaa406289130dea 0x9d42ba86e9105a 0x178e52087350e4a) (w 0xdbc40e81b70b89 0x10ac2f385e906e2 0xadc345840b1432 0x5c00585e3060a)) (q (w 0x1cac38b870f001a 0xa9c48986f3130a 0x1ba441682a9018a 0x1cd439282750aea) (w 0x5f4438436f9482 0x5843ad45e3860e 0x180e0ba818102ca 0xdbc0e882cf01fa)))) (q (q (q (w 0x8415480b90bc6 0x1c7413a80530046 0x1764374882d0756 0x2c35285750dea) (w 0xa621b7c725001a 0x2ac0c0816111ba 0x8405c80c501fa 0x9d403b80530046)) (q (w 0x74c34683ab0e3a 0x1bac461800b001a 0x1c9452087350aea 0x74e15b868a82c3) (w 0x10bc0d98a610b81 0x9d438780170556 0x15d4374872b105a 0x1c9452087350d4a))) (q (q (w 0xa620d9c00b001a 0x6cc0b083071552 0x1bac46182750bfe 0x1a942ba86f3130a) (w 0x341b7830f0e4a 0x5860e882cf0016 0xdc452f8ae50861 0x7441678161103a)) (q (w 0x1c5c38780230042 0x261439583ab0e3a 0x1ba441689130de6 0x290439a86a50aea) (w 0x2c006836f0632 0x4dc59441618e4a 0x12c20d9c3070532 0xa6418285e707fe))))))) (q (q (q (q (q (q (w 0x1c5c00b81b30156 0xcfc4f9442f8bfe 0x10be2ff842f02fa 0x10bc2ef8aad1039) (w 0x1bac46187170e1e 0x1bcc4c286f10c6e 0x314216442f8aea 0x584217840f0bbf)) (q (w 0x1144396836f0632 0x1cac1d5871d04ea 0x15d4374882d1226 0x1cd4006800b0d4a) (w 0xa5a0b0c7251482 0x6921b7c3051236 0x58439841a5860a 0x2e430180fe82c3))) (q (q (w 0x14c01180210552 0x1c941d5871d04ea 0x22542c885b4885f 0x1764217830f0df6) (w 0x15d4374882d0dea 0x10943528a410e6a 0x584005800d0d72 0x180c58480fe8c07)) (q (w 0x58435c842508fa 0x1a942ba86f3130a 0xeac38e80230042 0x2c020b0c00b001a) (w 0x20d2301c0530b72 0x290406f86fb02de 0x1cc237dc1610016 0x1bec07f875b88a6)))) (q (q (q (w 0x8c1d5871d0042 0x157a0b0c1610c06 0x1a92301c269080a 0x1c0c45b46fb9056) (w 0x1d6c38e482b8cae 0x3400586fb0756 0xeae0b087450e4a 0x1c940b088b70e89)) (q (w 0x1d1441587248df7 0x1764217475b82c2 0xeac3ad86fb0e12 0x1c940b08745063a) (w 0x91c11e834482c3 0xbf448f8900847b 0xb4a1d5c32d0e52 0x1dc15d82c301a6))) (q (q (w 0xc3c1d5442f82c2 0x15bc0b081b1085e 0x230c006800b0d1e 0xeae37a85d90dd6) (w 0x9b2217c32d0b6d 0x13cc568425184a2 0x58401080250df7 0x8422981628e4b)) (q (w 0xaf2394c0530046 0x14c078818102ca 0x74a078c16100ee 0x3c407e80b9106e) (w 0x1cd42ba86e90e56 0x8c0108b0f088e 0x2602078c00d0016 0x15e4379898511c2))))) (q (q (q (q (w 0x34078869102fe 0xc3c15e40f18016 0x3407886a483a7 0x256c34740f18016) (w 0x3400586350e4a 0x1d6c35988e28eb7 0x16e42c3844f0e5a 0x3c4394869102fe)) (q (w 0x74a3adc00b001a 0x222421685a30172 0x1dc35986af111e 0x1a6a0e9c40b02c2) (w 0x11f42028425089e 0x1a2c0e984ad0962 0x2c0c39a817f056e 0x1d6c3a287290d22))) (q (q (w 0x3c6006800b01e2 0x1cc20e9c1790be5 0x36416140f181e2 0x1cc635f868e8e53) (w 0x8e01380231241 0x9e18281a90539 0x3400587250e61 0xe1401184b28e63)) (q (w 0x2e427a80e90e5a 0xc3c13182c303da 0x940bf8931069a 0x3435c80770042) (w 0x714359866d0016 0x22fc45d821f02c2 0xb4c2bc86eb0de6 0x38407887310d4a)))) (q (q (q (w 0x1cf4336800b001a 0xb0c0b481228043 0x165c2dd832d11a6 0x15c16981c50a5a) (w 0x3c403b805500a6 0x38435c82b702c2 0x1662011c00b001a 0x12b423e84250afe)) (q (w 0xbf4346802302fe 0x1ae4078802105f6 0x86359800b001a 0x20fa011c16901b9) (w 0x86010802580ee 0x1a6c22784f10741 0x1ae4392868f12b6 0x22ac58a800b001a))) (q (q (w 0x2c00680210c6a 0xdb405c84308043 0x150427782c30e6a 0x1a7c0d883ab097e) (w 0x1dc134895903ae 0x1cac378889d117e 0x2404346832d0dd2 0x1a942bc86eb1186)) (q (w 0xb1434781a70592 0x58407880210e3a 0x2c82029c00b001a 0x148202ac4bf0a8a) (w 0x5742348463025a 0x20dc2d1840b09fa 0x2cac34587351182 0x2c4c29186b9056e)))))) (q (q (q (q (q (w 0x1d14012873d096e 0x191c444872b00a6 0x15e437586e9117e 0xb2416286a50d1e) (w 0x2c07880210e3a 0x1c5c387800d002e 0x30c072400b82c2 0x68c13c829a801b)) (q (w 0x1ab4441868c802f 0xd4139827504ee 0x10b2010c00b006e 0x14bc37140258182) (w 0x12fc2a084ee80a7 0x1de13a889680af 0xe62029c00b00a5 0x52c249841b0832))) (q (q (w 0x52e29784ee81e3 0x4820b0c31d1645 0x11d442982b7827e 0xe86222874a8733) (w 0x1ac03785bb094e 0x9cc4bf43ab8016 0x11441b3441985f6 0xd3413181ec884b)) (q (w 0x116c169817f072a 0x26a437384250d22 0x1bd42ec80370066 0x230c17d82970342) (w 0x9cc35285710dd6 0xc2c53744258016 0x1094005830905d2 0x230c20c8423083e)))) (q (q (q (w 0x16b435285710dd6 0x1a241d585b9110a 0xe642ca80350072 0xe66005806b0b36) (w 0x2c7a1d5c8730831 0xf2c1d944198456 0x145410f869e884b 0x15c437588bf084a)) (q (w 0x1a941d5842306b6 0x10641cc856b00de 0xe66005806d0b36 0x15ec2be81050d21) (w 0x12c4275817502fe 0xd401c8033080a 0xeae005856b006e 0xc24432821d0d19))) (q (q (w 0xd9402f8181016a 0x113c20f841d0292 0x1a8403580350d12 0xeac34d44258016) (w 0x16943838985084a 0x16e4350805302c2 0x15ac2ca859b0732 0x14bc585855e8733)) (q (w 0x25d427584ef09e6 0xe420289470d6a 0xe6423e856b006e 0x16e435043ab8016) (w 0x2ae417d81610b2e 0x12b435d85d9069a 0x9a407f869102fe 0x113c1cf84f70d1e))))) (q (q (q (q (w 0xcc1d5869b01e2 0x121c23e80350072 0x123c0c0806f080e 0x2c1cc849100d6) (w 0xe8600583a08757 0x2c6c212c45101fd 0x12b434d817501e2 0xd401c8033128e)) (q (w 0x123c203848708fa 0x15c4379898500de 0x2c1d586a50732 0x52e0a5855881e3) (w 0xe425486b512ea 0x2c202856b006e 0xe66078847d0a32 0x16341cc89e70d35))) (q (q (w 0x206c35243ab81e2 0x21d400a840b0756 0x1a7c25b83990d36 0x121c2488a330d16) (w 0xe4344858d0b26 0x2c0788273006a 0x108c22880b48733 0x26c41b283ab883a)) (q (w 0x13aa27ec2350a5a 0x15ac01b8039072a 0x13d434745218016 0x29414d81a70b27) (w 0x230c29084230736 0x1bc2b884070dd6 0xe41cc82730066 0x169600580f10a52)))) (q (q (q (w 0x28d434784f509d5 0xd6c2ba86eb117e 0x15ac01b85a5083a 0xe41cc80f10a32) (w 0xab434f45a58016 0x1a7a2d2c2730b4a 0x116a373c27313f2 0xe4220856f0166)) (q (w 0x108c20e800b006a 0x1b9c414852906ce 0x1a242d285710dd6 0x14a6005839901e2) (w 0x108c20f852106cd 0xf3c1da8829027a 0x102c345847508e6 0x3c403786890a52))) (q (q (w 0xe422080150732 0x101a290c00b006a 0x164a294c00b00de 0x58455c4593946a) (w 0x13dc350868f04d2 0x1bc42b886a50b72 0x164c36388430bb2 0x1a442cc8529073e)) (q (w 0xe401980b30292 0xd9c1ad841f0a32 0x3c41cc841d07aa 0x41405a41618016) (w 0xd4019857d0302 0x87a2c9c00b00d6 0x164c35285a5909a 0x1a7c2cc8529073e)))))))) (q (q (q (q (q (q (q (w 0xd9c0b0882909fa 0x107c20e835b07aa 0x3c401c80330d12 0x1b8a0b0c00b0732) (w 0x15ac21386ff0b56 0x148600586a50a42 0x21d434d84050295 0x1bc44ba8521002a)) (q (w 0xdc01a80390ae2 0x1a9407885190ad6 0x2c9c277414b8016 0x15ac01b8039080a) (w 0x1486005869b0d4a 0x108c294c1490169 0x3c428c85208b27 0x52441484fc8a43))) (q (q (w 0x166429083950846 0xe6407886890296 0x16620a5c00b02c2 0x114c2bd8a310b26) (w 0xe64078814b089e 0xe42b584eb02c2 0x20ea078c00b006e 0x2c414414b8016)) (q (w 0x17e005805e82c3 0x26aa1ccc00b1079 0x2c3a544fd8016 0x164e00586e28a43) (w 0xda01cc00b0071 0x2c03740378016 0xd6005803480df 0xac2035c00b00d5)))) (q (q (q (w 0x2c37f42b18016 0x1b6005806c8d13 0x2952345c00b0ecd 0x2c51f46e38016) (w 0x1bfe0058a508dcf 0x2bb2387c00b1359 0x2c51947178016 0x1c960058aca8e3b)) (q (w 0x2bda396c00b15f5 0x294211400b8016 0x1cd61a788228e63 0x7a239ec2670be5) (w 0x21c04181ed0b02 0x4400786908e8b 0x2c1c23a46918ef6 0x1d6e2628ae08e97))) (q (q (w 0x7e00f801d09a5 0x1a4c43d817101b5 0x4400786ac8ecf 0x70c27448238f06) (w 0x56c09686749053 0x28aa096c46908c6 0x53402f46758822 0x111420e482b87ae)) (q (w 0x15cc443855a906b 0xa34356483b84d2 0xf841ba483d8516 0x1b3a426c59f0856) (w 0x84428a42a18542 0x21964f582d88d9f 0x1612438c51b09fd 0x22341714873858e))))) (q (q (q (q (w 0x159414d488d834e 0x25c06f4895899e 0x228a44bc107020a 0x19444b48a39112) (w 0x3fa469c0850106 0x68405281ed139e 0x21404180770532 0x1bac4618275010e)) (q (w 0x23762b986e9105a 0x168a470c9c7039d 0x166a48dc40b0d02 0x12ac17d80510a5a) (w 0x11e248fc04f097e 0x69c4754921823e 0x247c0f6877f12b2 0x1e6c1cf81ad09c6))) (q (q (w 0xd9c25f84c109e2 0x1e3c20e841f014a 0x21c041804f00a2 0x42a271c4ab0112) (w 0x23ae271810b897e 0x113c48fc3670845 0x12ac02888eb0f1e 0x2bc22d44e389c6)) (q (w 0x252e08f82f691d7 0x12ac211810b0839 0x138c2d2879e8217 0x12fc3cd810b06b6) (w 0x166c17d83448217 0x1e3a271c5190aa6 0xdb44e8410b8216 0x1d1427387830362)))) (q (q (q (w 0x1d1608584f311ee 0x21024adc2690699 0xf44574981863a 0x1cac44488a4915f) (w 0x1cf6132873c914b 0x168c0aec15d0859 0x26b628580dc9357 0x1b024e7c2750531)) (q (w 0x25843af49d18216 0x26c2b649619082 0x25843c9899b016a 0x9d41b682cb0ef6) (w 0x113c27b839f0b12 0x42c0448083009a 0x2262558783063a 0x12ac02883671069))) (q (q (w 0x27ce35784b092c3 0x228618e817f1142 0x1dec22982cb11a5 0x1e2c20289611142) (w 0x25cc3c787830112 0x22dc3c140898f06 0x174e2e989489143 0xc1438948d38a62)) (q (w 0xd14376817912e7 0x14e427181310696 0xc743a3871504d2 0x176438289750956) (w 0x2243bf88a10e12 0x14642e948a18f06 0xc741a282fb0b36 0x9a445084ab0f06)))))) (q (q (q (q (q (w 0x19a2044c0890efe 0x1e0c18e80891162 0x149c47f40899142 0xa144ff87868ba7) (w 0x22c6085856c9143 0x29ca4fcc3210b45 0x27443c343fb87f6 0x1ba444485da93a3)) (q (w 0x22c22edc79f0ae2 0x2242ed88f71142 0x132449140898b3a 0x1a0c4ba81dd147a) (w 0x12c435986b50c6a 0xf40bf8269080a 0x22862bf82bc8bb7 0x2102515c5db0efd))) (q (q (w 0x2264155484184ea 0x30c43d87929133 0x1d7c3c94a338172 0x1504277836d06f6) (w 0x28fe2dc85828ebf 0x1e8c520c44f09e2 0x1e242d24a518112 0x22fc255879b1072)) (q (w 0x1cac3af85790dd6 0x29443cf85790dd2 0x1d7e08580890f46 0x1e3a3c4c6610d29) (w 0x15b23afc1b10ebe 0x242a52ac10b0ba2 0x29543c1490b861e 0x27423afc75f14c3)))) (q (q (q (w 0x6a426749d19212 0x12c41df83850bd2 0x220443680790e2a 0x274412381bb0c56) (w 0x39407485c3014e 0x176448582c30172 0x1bd445f88bb130a 0x5fc2bc86eb0de6)) (q (w 0xa7c0d887470e2a 0x2243d1875f0f16 0xb8c3c341bb8ba2 0x9a41a54247850a) (w 0x2e412382c3061e 0x230c45d85d901d2 0x15e437586f30dea 0x6ec01e81b102fe))) (q (q (w 0x28aa0ddc75f0f16 0x1e2c0dd879f11ee 0x1cc407341bb8ebe 0x1e7c41a87930186) (w 0x28f42ba878f06b6 0x101430786831156 0x258426e40e7807a 0x1dfc3c7879f09e6)) (q (w 0x1b5445580e70aea 0x1e6c202851b0ab2 0x42c034852f0a82 0x1d7c3c581b10956) (w 0x2243d181bb0f06 0xf44be879e81cf 0x1a0c455838b0aea 0x39c277836d09d2))))) (q (q (q (q (w 0x1e2c20281b10216 0xa8429f40e78ebe 0x39c35989048377 0x39e3af878b080a) (w 0x91e3a380790375 0x61e25d81870999 0xa862bc874f0de5 0x1e4a26ec40502fe)) (q (w 0x139c21981df0e8a 0x14b42a085b109d2 0x16e42c185850b2a 0x1e8c085804f00a2) (w 0x1dfc27984ab0112 0x77e26e879f0bb6 0x1e2a29fc44f147d 0x24622e8c1df14a2))) (q (q (w 0x15e4374882d1466 0x77c3c580e70f06 0x39e52a85d10f3e 0x77e363863b0c31) (w 0x15b2073c0e70f1d 0xc4449445d1832e 0x1d16228841e8e63 0x107c2a0871709dd)) (q (w 0x14429684ab0216 0x166c02780890f46 0xa2c07847178956 0xd6c1fd82468ebf) (w 0x244c20285590846 0x114407d87930f16 0x12ac073877b088e 0x1bc431b89750112)))) (q (q (q (w 0x91e27d86e9105a 0xc1c19e87130ac1 0x22e446e831b060a 0x91c38b81b103c6) (w 0x166c28c852d165e 0x1d1c027871500a2 0x25d425580e70ef6 0x15c4374882d0de2)) (q (w 0xa7c16782750f3e 0xdc42ee803e83c7 0x91c2648387071a 0x1e2c48984050492) (w 0x20e422384510f26 0xbec03b897f083e 0x1dec3a3807903c6 0x230c45f84ab01ce))) (q (q (w 0x1bc431b89750dd6 0x1e7c2b886e9105a 0xa7c16781d104ea 0x2a5c3c741e38f1e) (w 0x3dc3c988370f2e 0xb0c05c80ed01a6 0x69c13481d70362 0xb14142832d0efe)) (q (w 0x19403481e30f06 0x2274073877b00ce 0x15c4374872b0de2 0x19e3cf80890f46) (w 0x1dec16282e30efd 0x1d8c37e406981ce 0xbfc180890f0b36 0xe2413481b505f6))))))) (q (q (q (q (q (q (w 0x25d43a380790e2a 0x1e0c37a85d90de2 0x17f431481b881db 0x23407380ab01ef) (w 0x68c14c823d02fa 0x3b448082fd120e 0x9f418882a70552 0x19c3c380690f06)) (q (w 0x20b437588c30956 0x15c437a85d90dd2 0x68448040678f3e 0x9f415381b103d2) (w 0x230c04380830622 0x15c4374882d0dd6 0x3f2034c79f00ce 0x3b615480b9108e))) (q (q (w 0x230c073877b010a 0x15c4374882d0dd6 0x19c0f481a10f3e 0x27320f1c083010e) (w 0x6b40c880770516 0x68413a81e3061e 0x21c041804f03d2 0x1a43c380670f3e)) (q (w 0x1d8c4dc859a80d3 0xa6417d8307067a 0x2e407e80a5004e 0x1e438a82750556) (w 0x1dec3a380850106 0x1bac46184ab01ce 0x1ba441686f112ea 0x6c43cf80670ae2)))) (q (q (q (w 0x22e418d831900d2 0x1ba441680690362 0x3b2013c79f0ae2 0x2140418275034e) (w 0x1bac46180e70ef6 0x19c2b886e9105a 0x1a6013877f0f3e 0x13bc285843701bd)) (q (w 0x29407e81070a82 0xa6c3cd81b105f6 0x69c4ac81d700ee 0x214041806504ea) (w 0x22fc073877b0216 0x1bc444e86eb1186 0x1e7c14f80670ae2 0xc3c013877f04d2))) (q (q (w 0x1e8c03483110f0e 0x14b2013ca610112 0x14418682e1055e 0x16642ca804f009a) (w 0x12ac04487a30b72 0x73a013c8b1004e 0x25c435404d832e 0x4c05a404f9336)) (q (w 0xa1419682ba80a3 0x19e30684a880cb 0x2332034c0110dcd 0x7143e34079804e) (w 0x3c00885928107 0x5a44d64085804e 0x8a043c2f30586 0x22440424023813a))))) (q (q (q (q (w 0x37e25f8ad48113 0x1062073c09d15ad 0x95452c40ed8336 0x64626186ce8217) (w 0x1d4a0cbc4c10ead 0xd6445a41e387ea 0x9261ab83dc848f 0x87214dc4b710e1)) (q (w 0xa24377421d8b3a 0xcf6291893885c3 0x974034c02700d1 0xf760b7885c84bb) (w 0xe741cf83d106d5 0x50c020810287f7 0xaea0c1c1810306 0xf2420344198382))) (q (q (w 0x3c39243c987ca 0xf742d843e5804e 0x48221bc0270b6a 0x69c3dd44ab813a) (w 0xf361e683b48993 0x16a2291c08b1065 0x1c4a2d4c6610e02 0x7d411b45dd82f2)) (q (w 0x10041b083868c1b 0x18a60b584748803 0x18a21bbc3770875 0x5a4255462982e6) (w 0x1b3e2a685b68957 0xeca373c0d70585 0x95c10946ef87d6 0x17fc30346fd8986)))) (q (q (q (w 0x143c37e85128bff 0x44007868c8dfb 0x9641094715804e 0x11e2109c5150a1e) (w 0x5cc4ec4717890a 0x36e04b80da8e4b 0x13a20a0c1410955 0x9c15f84eb07ba)) (q (w 0x1d1e0138a6887bb 0x1d4e01381610a21 0x9c24d849d1331 0x1d8e0138a648eaf) (w 0x17a3bdc4470841 0x12260138489090a 0x13b23bfc2c512c9 0x1a400780110072))) (q (q (w 0xde42764783804e 0x52e013814a86f3 0x17a0b0c02702c1 0x9c42e405f804e) (w 0x11601380448f0f 0x217a021c0270085 0x9c1cc478b804e 0x13f601384fc8733)) (q (w 0x42007c027001d 0x9c3454011804e 0x1b8e01386e28d17 0x215237fc0270dfd) (w 0x9c387478f804e 0x1c76013871c8e1f 0x2a396c0270e59 0x9c415400b804e)))))) (q (q (q (w 0x1e4e0578744804f 0x5ac184820705e1 0x24aa091c12300be 0x1e6e2ba86e91112) (w 0x17ca3cfc30909f9 0xc2402f47a3874a 0x15342d9482b8616 0x83610680109073)) (q (w 0x211e2748a0509d5 0x2ae242aca0b116d 0x146c400485d84d2 0x113c163858890bf) (w 0x111421d487189ee 0xb2416380429103 0xd1446382969123 0x4641d7805e9163))) (q (w 0x17a45ac47508e6 0x266c41a814907aa 0x23360e282be918f 0xf9229ec53d0aad) (w 0xaea2abc54b0a9a 0xdfa46ec1cd0666 0x3e787ce 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1677910021),(4,15089733908562725355524),(5,1153058408503091397),(6,10330568524683647590420),(7,113261375897747),(8,113261375938718),(10,117658617004118),(11,20669816852),(15,23891640325),(16,140198605373491),(17,117658147291287),(18,1540278906819698713),(19,130306960498860),(20,10872832007),(25,10872832137),(26,10872873106),(27,11208507538),(28,13355991186),(31,145138219417609),(33,11275534473),(34,13423018121),(35,13423149193),(36,154485410643988),(37,15089778950057228369924),(38,819753550150434983),(39,9187478468785342161043),(40,89620667891861),(41,124255686770799),(42,129758144192687),(43,140203504746662),(47,13691617436),(49,14942214005766452543494),(50,1148520721666203814),(51,25703448656),(52,113261375971486),(53,10872938642),(54,11745378450),(55,13892862098),(59,66524480462884),(60,113262516822174),(61,180333329285137),(65,1116993324109987880),(66,1071980969953968286),(67,529895767727392498004994080920),(68,8781695138457600770206),(85,1243008891927830546),(90,85772108734610),(91,116558702772373),(93,1458275),(99,1540278906819895327),(100,10256777031044749778962),(101,10256777044239291965458),(109,819742003801809045),(110,963857191877664914),(111,15234908266),(115,100065961246871),(118,103915862737067),(120,117110002172050),(123,1247522388233740322),(133,102266125508775),(145,539803519245110159865640345746),(150,470965917450381615364382445435432260993030),(152,175926021586973),(157,129660688624812113319378964),(160,121508518387863),(165,130307900022971),(174,1540278906819960863),(175,15347970310097510547478),(176,15906726044),(177,7969822187946138304648),(192,10805821596),(193,65289410679062857648423062),(195,195720317820963),(199,128451984121095870547787811),(200,1062978718233223331),(203,130855172694179),(210,169328146489385),(213,11275640994),(214,11544076450),(215,11544101029),(217,12987894976712284569629),(220,1324083581899038754),(221,311994441502471184922318077958),(222,193134968324360234238579179526),(231,819750800968704162),(233,1582216129875072058550574156660740),(234,23622918169),(236,188421),(237,162730472685576),(239,196265577332772),(241,8670987650768714547362),(262,1058459173606678686),(263,8670825501388973662362),(265,71335294344902343740719266),(269,1342104578082299938),(270,11275329595),(271,23891632196),(272,175924880646176),(274,128452353101016640017219620),(275,1450155),(276,136902486597795),(286,175925887361063),(287,1396146124410462255),(288,824256599484973119),(291,3652793136153727483908),(292,2767335909264548052996),(294,126941269622481847776002086),(295,10872832005),(296,12819243180),(302,131405465313438),(310,11879694508),(311,11879694504),(312,11879678120),(327,14647012052442963558404),(333,199018987479114),(336,8120827936),(342,66527634800690),(343,140754603040958),(344,71939757254721205549359317),(346,59377789141033),(347,851282594758877330),(363,1144019321196175518),(368,968378385838825619),(369,20670013481),(385,169328750338073),(401,1396185707433091094),(402,11437553313092523515929),(414,23891632173),(426,1878046129221296178),(433,1459208065542299714),(435,13691846853),(436,14228717765),(437,14228750533),(439,1441321209710395437),(442,1468216364308684866),(443,999917878962151625),(444,1071984268556181670),(447,117661570236615),(452,1441184870067265577),(460,14832853164),(464,1121514519010754706),(469,8117526769666905833618),(479,23622950944),(481,202317522116677),(483,128452353245149422426865732),(484,1712331),(486,128657693196491),(494,70126036326258505030189222),(497,15495760461860801429574),(498,113261375897751),(499,117661771563207),(509,8560262144282467025032),(512,180325074935878),(515,14027440332),(516,14966989000),(522,15052948535398028034066),(524,7010591510958326538409),(530,64382716206256697879199880),(535,1148548761762881719),(539,1153061707239186583),(565,118761551593629),(580,121510733455532),(597,102265051635863),(606,119989835645858775448993796),(612,102265856147493),(622,8120770585),(625,1441272834487590974),(638,14832804012),(644,136903694680233),(645,855787295843999891),(646,8670992153819391287450),(656,118761685532818),(657,14352228954777420087300),(660,103914050592914),(670,117572721930475793989894150),(671,1148554809748136137),(683,140203772854423),(692,235302065684530),(709,1153058407294771353),(713,130857051635858),(722,8121049156),(723,210015244378174),(724,4685968444562810060850),(734,2547993),(735,140754603040990),(736,14499438098204019703812),(737,153933574250518),(738,14647012050793696116740),(739,175925887369241),(740,14794586003383372529668),(741,14942159955973048942596),(742,14794631044877875544068),(743,11806163931544514986007),(744,15167971491),(745,14315164335341316472836),(746,24763924560),(747,4685968424769788723238),(748,3547457),(749,4899282969),(750,24482445145827549491806212),(751,1540278906819895315),(752,3252489),(753,8120680477),(754,572017629506977830),(755,14499483139698522718212),(756,14610163604140780027908),(757,14794640053176776130566),(758,14942204997467551956996),(759,124825206662251983023669283),(760,14351918195407746891782),(761,1582216129875072045039775274549252),(762,14610172612439680614406),(763,126034501605920164077453380),(764,233103042428978),(765,22012305413),(767,2285845),(768,1787944446839660562),(769,202317522083881),(770,3350805),(772,3252503),(774,8707709976289488437291),(775,3449113),(776,71939794188723605458084010),(777,117107921231941),(778,3547417),(779,3186971),(780,162730472685604),(783,231453774987314),(784,837767947586076827),(785,3514711),(786,3514715),(787,3383643),(788,120960977461407),(790,11437373171306787651609),(792,8053252101),(794,3449129),(795,3481929),(797,3547433),(798,3186987),(800,17614096474918247351157474233877225490),(802,3416379),(803,3416411),(805,71032767638504118662086810),(806,3449141),(809,4685968450060233957431),(811,3449143),(814,3547447),(815,3383611),(816,229254751731762),(819,10872832017),(823,3023169),(825,28186763326),(826,14647124667723489001476),(828,3252549),(830,3187015),(831,3252551),(832,210563054059570),(833,3449161),(834,968391031161823382),(835,3514697),(836,1144036915261227154),(837,71939757254703061325463715),(838,102265454215226),(839,92369849565224),(840,927837191354384408),(841,122060220833993),(843,23019380846),(844,900767758927708167),(845,109962035609672),(847,128653733281898),(848,139648849559678),(850,136350314676344),(854,100066430959670),(859,3449189),(860,14228406418),(863,175925887311897),(864,15168135351),(865,9187302805307043135638),(868,3416427),(869,3481963),(870,1071985919098699949),(871,140202632265903),(875,3023201),(876,233648972677156),(878,227055728476210),(879,136902688039065),(880,136903493492920),(881,66196621548107042951250070),(882,923340188796805266),(883,7932955736241568268435),(886,202317387923497),(887,119860459299015),(891,8043600154838470156311),(892,1153058408301404313),(893,1121496923871936648),(894,71939794188730202729169068),(895,7932996268637946175646),(901,12214804485),(902,1144036915261587631),(903,140752388325595),(904,195720318378052),(905,24482445145825900224364548),(906,927843789497942074),(907,986405430141468826),(908,13135135711864246075460),(910,140753260478620),(912,21475319839),(914,1004406083547447455),(916,7932955736241568268447),(917,3383639),(918,1153038615817199803),(920,170428262178838),(922,188022327386179),(924,1720477324451766330),(926,193141617527008043445176549380),(928,1004404981955256466),(930,990909029500002452),(931,7600842277073078861864),(932,210019204644991),(933,120960977592474),(935,28790358048),(937,1071985919098437788),(939,9408956492909703970936),(941,169332106354748),(943,117110539182226),(945,9150512897751291936888),(947,7933059328928870760594),(949,8560293671679284551816),(951,8781713157803979694253),(953,1396149973305188390),(955,8523817019),(957,968391031027605652),(959,65289927183393321821347976),(961,1071984268488851614),(963,131404995747998),(964,188572821504050),(965,140203773190302),(967,1153058408503091386),(969,990909029500002451),(971,981897980142665818),(973,8523817067),(975,121510330605755),(977,145655974592827369775372087065332959723524),(1033,8375718130255870181526),(1034,1044943977483493545),(1035,972895730301067417),(1036,65288746528717261354745992),(1037,66527030820914),(1038,14462598659850004201478),(1039,1582191371073917402547305542893572),(1040,136904097587401),(1041,927841590474686518),(1042,1148538865957069002),(1043,1148547112361484495),(1044,1071984269831037097),(1045,13691756731),(1046,3383607),(1047,3088695),(1048,123875410563966681466545386598760192196612),(1049,14351864145614343290884),(1050,1121517267924459716),(1051,188022595969046),(1052,140754602672303),(1053,66527836340265),(1054,102816552476726),(1055,1925298),(1056,1396163717401862169),(1057,3481957),(1058,999920078253678739),(1059,1044959372726829222),(1060,1148548761293119647),(1061,66524480421908),(1062,945889565199456721862931316802),(1063,3448953),(1064,7010609527555657932954),(1065,8191345281054270775475),(1066,21542985783),(1067,3137833),(1068,1630363545428901930),(1069,140204444598494),(1070,175926021529625),(1071,128657222639702),(1072,199018987479082),(1073,1071985917487964323),(1074,11843088951487737774122),(1075,819753549076562071),(1076,1724912746170343449),(1077,1121518367436087446),(1078,1769969080590188548),(1079,136903627710614),(1080,1121513418693992617),(1081,1153058409375260841),(1082,968391031363518614),(1083,117571246064808974679588868),(1084,3137879),(1085,118211795820694),(1086,20669939717),(1087,20670013445),(1088,1121518367436087494),(1089,9408681751339450286230),(1090,1148538315932745878),(1091,3088753),(1092,3383679),(1093,25301082174),(1094,59380205051945),(1095,3449175),(1096,136901614297225),(1097,3137657),(1098,1603450796698271764),(1099,534854781291855223646099546248),(1100,16624574878776999966588936),(1101,1121523864994226360),(1102,3481897),(1103,855786745887121558),(1104,77682671366174216857993366),(1105,27717001295),(1106,1860056470931521615),(1107,71939425087204546068152482),(1108,8523309097),(1109,3449209),(1110,2629943),(1111,1333105624627839001),(1112,279256165601640484),(1113,990910679573176521),(1114,8670969634721742938284),(1115,25636626487),(1116,170428463505446),(1117,3514649),(1118,1071984269831364809),(1119,3416421),(1120,8523817070),(1121,3416373),(1122,2302073),(1123,75264377018611734270156972),(1124,140754602934479),(1125,3088737),(1126,828762948696875158),(1127,140754602877135),(1128,140754200223945),(1129,572016533485109289),(1130,8523702340),(1131,1071984269831102633),(1132,169328817692708),(1133,8080529691030267969683),(1134,1148519072331612335),(1135,1751954682080706564),(1136,57430913249739798144680103),(1137,23622918176),(1138,169328481959956),(1139,13356122279),(1140,210015244214327),(1141,74961407666922430445822099),(1142,1270046982970499095),(1143,1144051209113419862),(1144,14832795845),(1145,1071984269831037091),(1146,8560118013149794607240),(1148,14228742341),(1149,57491281263333675548262985215131041796),(1150,846779546229620799),(1151,14315015698961427202052),(1152,20670013476),(1153,153933305790472),(1154,23622975513),(1155,175925820317728),(1156,175926021677081),(1158,22013345799),(1159,175925551824927),(1160,170428463505430),(1161,170430141227039),(1162,2892119),(1163,11437373169107428753433),(1164,170427993604118),(1165,4685914397519326462002),(1166,1603340847549096009),(1167,990909029701714068),(1168,990912328102273171),(1169,202317387866160),(1170,202317522370633),(1171,486442641329111076),(1173,25636626539),(1174,1071980969417171107),(1175,66527702040612),(1176,175926021685273),(1177,1441221703773937689),(1178,25636626491),(1179,8634076146023695745178),(1181,15839494205),(1182,25637150847),(1183,8121049124),(1184,120410819035284),(1185,579412764798963876194101248154),(1186,104465886896278),(1187,23623073865),(1188,202317522370601),(1189,8080520683831013228691),(1190,1540278906819895321),(1191,11946778787),(1192,3088727),(1193,193520221159449),(1194,66523809259540),(1195,414378999977271321),(1196,23891632169),(1197,175925887311904),(1198,8120926233),(1199,441400597741617202),(1201,1414164371814629402),(1203,27717001271),(1204,69822679760934),(1205,1121523864994128056),(1206,140203706269759),(1207,8120926281),(1208,9408897926320587399322),(1209,24482998557155310765654020),(1210,3481969),(1211,15385557452097843511332),(1212,1558330689396105298),(1213,169328817659940),(1216,11437553330685045260313),(1217,70730351788226115544768659),(1218,3514721),(1219,235851418828832),(1220,210563859349552),(1221,193520221102105),(1222,127252061132312516825333810),(1223,8523702345),(1224,8043757814362546061384),(1225,202317320757289),(1226,990912328102289565),(1227,999917328065355935),(1229,1121517267924459668),(1230,12483739699),(1231,1144045709810909342),(1232,1153061708312830127),(1233,1396148323769270310),(1234,170428262178854),(1235,1144036913717919918),(1236,13758865594),(1237,14094852773211485650975),(1239,128657827389637),(1240,15906717853),(1241,206724830806106),(1242,855785096552530089),(1243,107606351922292306368299012),(1245,119860995219539),(1246,1148548761561784510),(1247,8670825501939333480611),(1248,140203504943294),(1249,954846689725177879),(1250,229254751731771),(1251,855787295844130979),(1252,15705210989),(1253,1540278905007923225),(1255,169328817659924),(1257,188022595969094),(1258,130857655910566),(1259,1067481766225600674),(1261,855787295844024467),(1262,129758144454863),(1263,855786745887121577),(1264,128656686538949),(1265,1153058407294886041),(1266,2883601),(1267,140754200207561),(1268,1144014369366466619),(1269,2629947),(1270,188180185188519328770460614660),(1271,175926021685289),(1272,4161232937),(1273,27649507360),(1274,1153058408100192409),(1275,163418362088262686699541282820),(1276,25636626463),(1277,109962437730344),(1278,8120655913),(1279,17047027771),(1280,1022421581367271574),(1281,202317387866153),(1283,1747412050193326098),(1284,990912328303681690),(1285,3137857),(1286,69823149604889),(1287,995415378645057725),(1288,4683302147832440875226235008871917653831237636),(1289,128656283091025),(1290,2679109),(1291,7932955736791659724953),(1292,193520154026057),(1293,990910129817288857),(1294,11990734953972924284934),(1295,169328750510100),(1296,1878059874593038386),(1297,999917878961954969),(1298,999917329071923353),(1299,990909029164474520),(1300,1153058409375523029),(1302,193528275206236),(1303,3959873577),(1304,15906439365),(1306,195720318058537),(1307,66524480495657),(1308,188180185631259202587132502020),(1309,24696963149),(1310,12101424440460393652249),(1311,140204444549336),(1312,140204444393673),(1313,176475643199508),(1314,279256165601452052),(1315,140754200109209),(1316,128657222557782),(1317,130857723322538),(1318,136355146301539),(1319,19864559633),(1321,118210990121110),(1323,169878573359129),(1325,1540292101295194191),(1326,18790686725),(1327,193519348686880),(1329,188022326992915),(1331,1243008892129181717),(1333,12876169661212082176004),(1334,1477228511835529224),(1336,2892057),(1338,10403119253),(1339,19864559623),(1340,1071980969417171119),(1341,120960977551519),(1342,990912328101986453),(1343,1558295504352665629),(1344,15772041379),(1345,15772082339),(1346,1657385143193149513),(1347,23622918173),(1348,1144036915529965726),(1349,175930383753241),(1350,8523309081),(1351,15168102547),(1352,23623073869),(1353,128106796474565),(1354,102266796236921),(1355,120411020501140),(1356,23624130633),(1357,175926021677097),(1358,11585406492707991732250),(1359,8191345281055881461912),(1360,21542985790),(1361,990910129816936596),(1362,10256777031044749778965),(1363,990910129817329860),(1364,23622557717),(1365,188022327418947),(1367,2892097),(1368,120411020501188),(1369,13624737989),(1371,990910679573160136),(1373,188022327492615),(1374,233653603762256),(1375,58829375422505),(1376,71939794188743398412320967),(1377,20737515561),(1378,130304812990620),(1379,175926021685295),(1380,10183012588691168362517),(1382,990910129817362633),(1383,169328817414163),(1385,1396146124410445846),(1388,140202162643134),(1389,27985068067),(1390,28253503523),(1391,486442641329258546),(1393,1603450799382822948),(1395,963211045192985788600021024774),(1396,3023205),(1397,196270208417833),(1399,3022969),(1400,66527836340304),(1401,855786745484386458),(1402,170980635459634),(1404,140752253984965),(1407,14966595740),(1414,1121515067961442473),(1416,1121524414682874055),(1420,1396185707164614694),(1422,21475344413),(1426,20669939757),(1431,13578199813512034140207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108301,get4 s2108301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x108a47bc4f509d9 0x130401a490b9462 0x7bc117826c9253 0x1bfc220493983e2) (w 0x135c22046ff839a 0x524b0c783010a 0x110200ac00f0022 0x36625080d909ca)) (q (w 0x13962a2854307c9 0x1a824b2c0d70881 0x35c494497d801e 0xcd4394497f90f6) (w 0xb0c37380348e53 0x259424f800e9333 0xde62a58378935b 0x25964b284a11359))) (q (q (w 0x10724d6c4f506f1 0xb02077c42301de 0x11ac05a42c18382 0x110c1bb446b8842) (w 0x3c0e686e686ef 0x10e40cb49b98512 0x27360e682c31332 0x15ac143803909dd)) (q (w 0x127c4dc81cd139a 0x8ac10a49b98942 0x5b414282f90e4a 0x256428d8aea939b) (w 0xa2414380f093a3 0x2cc2c7814e93b3 0x28ae06682d2940b 0x28ce27789291109)))) (q (q (q (w 0x21ec250849f07c9 0xdec47b4a518d26 0x20c6086883091ef 0x248a52ac4f909d9) (w 0x17741a54a5995de 0x5f40bf8a388bbb 0xdf406883e49473 0x212a530c43b087a)) (q (w 0x11e2532c423014a 0x25f2534c74b13c2 0xa3417c497d8022 0x14c29880de94df) (w 0x29ce172859a80a7 0x20ac2cd4aad88ee 0x2ae610f8800956b 0x2b2e3fe88d50ff1))) (q (q (w 0x15b2568c5bb0b29 0x29cc3a54ad58982 0x23e4539847895af 0x2b9624d847695c3) (w 0x23e402d81210672 0x1d4039801306d6 0x17442774aeb95ae 0x2bb61ca841e8ba3)) (q (w 0x48409e8aef86ce 0x126c239874b075a 0x2bac56b80730026 0x4f609e8120875b) (w 0xeb403980750671 0x5ac23b43ad95ae 0x16b42ca4ad782e6 0x11e223bc47715d7))))) (q (q (q (q (w 0x2b5c02d80130242 0x144257bc36b11f2 0x2b2a57dc25f04ae 0x5cc008832f0322) (w 0xeb41ad88f9155a 0xcc40084aad95ee 0x82c0cf4acb865e 0x4f402d8aee833f)) (q (w 0x2ab40098a690242 0x130c57d4aad80e2 0xdfa556caad15df 0x2ab40084af78866) (w 0x2b52556c3ad0c52 0x29cc5344afd8516 0x445778aad1603 0xda21d6c3ad0c52))) (q (q (w 0x26409e4aad8722 0x12ac09f859a8133 0x1d455684a7087e 0x11cc5758369072a) (w 0x4f603888f908f2 0x1b9600786e506d5 0x23e456b882508ee 0x23e456b813d0672)) (q (w 0x11de27988a6827b 0x47c344c5210d11 0x2b8409e48a788f2 0x1f8c2d287e4827b) (w 0x37604e80dc955b 0xd9a570c39106fd 0x2bbe54b83951352 0x18a42cd8a690132)))) (q (q (q (w 0x1bc4f0413d827a 0x4f6580813c9607 0x1c9a580c075066d 0x9dc4b1487f90fe) (w 0x297652e871a92c7 0x2c163f2827705b5 0x39a583c54f0109 0x39e220843b089a)) (q (w 0x2c0e4228b0308e5 0x1dbe12f876f0df9 0x2c2647c86e508f1 0xfd41b5805d0df9) (w 0x2b5c3b78b0908e6 0x2bac25346fd91f2 0x26404b847510ea 0x1b41ca8391083e))) (q (q (w 0x18a403a876f1566 0xeb61d6813d0dfa 0x11d4559809915d9 0x16b419c476f88e6) (w 0x18a41d685950ede 0x17a09ec13d0dfa 0xc2418582e51412 0x23c409ec13d0b36)) (q (w 0xeb625a84ee8673 0x4f609e84870671 0x1f9a19cc25f0b61 0xa2c29046fd93fe) (w 0x2b5e2b68a09851a 0x250a575c2090a29 0xdaa4a1c329050a 0x15b2576c3d3090e)))))) (q (q (q (q (q (w 0x85c1308b0989b2 0x1dbc03989e09617 0x3c0904b0f88e6 0x2c4e18b87e28243) (w 0x2acc1b383d308e5 0x11cc58788f8962b 0x2c6e4d4859a962f 0x2a5c58fc16d0131)) (q (w 0x2c7c23c4b2194d2 0x28ac01a4b2388e6 0x1482515c2c30576 0x1f2a290c43f012e) (w 0xfbc4f04b27863a 0x2c3e5908b0e9653 0x2cae2db8b2908e5 0x2cb62a681c309dd))) (q (q (w 0xaec16182c501b9 0x83410940dd8382 0x23e402e851514f6 0x12fc4ee88f106d6) (w 0x13bc102810a8383 0x12641f284e50a22 0x12fc4ee843b10f6 0x144412a80848217)) (q (w 0xabc24e85ab00ae 0x8164e084bf13ba 0x16c2a2816d0241 0xd9c58a850f0e2e) (w 0x277425f81c11566 0x65c585420d89ea 0x13d42a6862104e2 0xda4372805b00ba)))) (q (q (q (w 0x166a109cae106d6 0x11e4591821315de 0x4f424d849713c2 0x2b42109caed162e) (w 0x129a109c21315da 0xe541c8810b040a 0x70410684f90ede 0x84c576813d13ba)) (q (w 0x70604b80348217 0xebc549813d0409 0x42c53d807313c2 0x2bb42ca85bb15da) (w 0x2140cb85928217 0x84e18887ce841b 0xb7416d82450401 0x1eb435f87be8403))) (q (q (w 0x11416881e8848b 0x11e424d89e084e3 0x24d44be42dd88ea 0x2cc20f44e58e2a) (w 0x1b960b484408d7f 0xd2478c9e90fcd 0x8743f148f9813a 0x12ae255847493d3)) (q (w 0x15b2568c3170fb5 0x29ec31049d993b2 0x1cc04c462188f2 0x2c8c53489e115df) (w 0x2c5e591841e9617 0x2742386c0750e19 0x27fc4f487bb0a62 0x26a427883669663))))) (q (q (q (q (w 0x42e0858aed0b36 0x1f5a0cfc19f0021 0x84417c4b33863a 0x256e4ad87c4966b) (w 0x2c1a25ec4bd0be9 0x2c1e036806f00d6 0x274259bc275157d 0x1a3c59cc69f0a5e)) (q (w 0x1a942d2869e9677 0x9d44ac87b8967b 0x2d061458b06967f 0x235634f88d50d41) (w 0x1304008854d0419 0x125c24d8ae1167a 0x2352570c35b1656 0xfd427748d586b6))) (q (q (w 0x2bf446a4b3d87e2 0x29a408e811f15c2 0x1da46ac10b027a 0x20343e287d5034e) (w 0xe444de837e80ef 0x277409e82050a82 0x1a8402988c0840b 0xa342b646a18d4a)) (q (w 0x166a350c6a115c3 0x2d0e08588b50612 0x81425f86a10215 0x47417c420591aa) (w 0xa2c10880110d43 0x23544ee8055040a 0x1f52102c10b027a 0x46402f48d5863a)))) (q (q (q (w 0x2d1623984750796 0x26fa59ac28b1669 0x11c432549bf8516 0x11c459a464b8ad6) (w 0x16ac2ca41918322 0x15ec1e588a6968f 0xc242ca805f0b72 0x42c09e81910616)) (q (w 0x4f65a1859b040a 0x1a220c8c51b0fa9 0x16542dc857b15aa 0x26bc490847905d2) (w 0x166c09e82050216 0x4f41848b44827b 0x1f52085c10b0b36 0x73c59e413d916e))) (q (q (w 0xba6495813c840b 0x13e21e5c0c31231 0x69c3df4689965a 0x95412c84ee914f) (w 0x1f3c48b87ac9687 0x1c4451a87c4922f 0x2d161fa854e946b 0x2142085caed0215)) (q (w 0x8ac13048518612 0x2d2e59886fc9693 0x2d363df89d10ff1 0x1fa25a7c0110d71) (w 0xc5c4784b51880a 0x2d56579848896a7 0x20f25abc329001d 0x3c3b1483d850a))))))) (q (q (q (q (q (q (w 0x2d6624483aa8ec7 0x424a5c28d1295 0x11d25adc32b0652 0x2ccc4084b5d8912) (w 0x2af62028abc9667 0x2d765ae8489144d 0x1c125afc0cd0069 0x284c2ac4b618d96)) (q (w 0x108c2288a7496c7 0x2d9e1cc88b496cb 0x1d1a5b4c3c50995 0x122445a4747801e) (w 0xcac19487628913 0x130c145868a916b 0x2dae03783b48d17 0xd125b6c2770fbd))) (q (q (w 0x19541534b6f85fa 0x80c1784b718cc2 0x2dce13b86dc8407 0xbda5bac25705e5) (w 0x28741b14b778516 0x12263668488943b 0x165a366c4510839 0x16625bcc48b1056)) (q (w 0x5842468b7b8296 0x2dfe067803496fb 0xcc4565800f0d71 0x2e0e24b85b09703) (w 0x143608f850d1295 0x1b25c2c0990845 0x325c3c32f0d16 0x1ecc3ea8b8982fe)))) (q (q (q (w 0x24de09089369717 0x2d525c5cb8b1001 0xec42444b5588da 0x2e165c284748913) (w 0x11d4211816b0131 0x1dbe3b78b848133 0x5960b2816f0209 0x18325c6c2fd1095)) (q (w 0x2dbc0d082d904c6 0x1f7413b890105fa 0x2da61e08b688c1b 0x19025a7c00f169d) (w 0xd141a3823b02a6 0x2d965b2841c8c83 0x2c025c7c3330b6d 0x26c42cd4b0180e6))) (q (q (w 0x2e4e2438b849723 0xed25cac17f0f65 0x50423d4b9787de 0x121c387414188e6) (w 0x234e28d88d28e1f 0x12aa5ccc51b1291 0x12ae1da805b0916 0x20025cdc5d90489)) (q (w 0x16225cec7c113a2 0x2e862268b9f8596 0x16da316c27d0c59 0x2a845454ba39602) (w 0x1ff454687ac974b 0x1bb41338a38974f 0x103e20788769753 0x210243bc9c30fe9))))) (q (q (q (q (w 0x1fd43d68909115a 0xf3c29649c38f9e 0x166c09f830c9757 0x18b43e7413f9756) (w 0x1eaa5d6c7f50f5a 0xcd449b4baf9516 0x9e11a8026926f 0x2d4a57bc3f115ed)) (q (w 0x13044964b5385aa 0x231e11a88c6925b 0x1b8a5c3c549170d 0xb543a446e3839a) (w 0x67e145819e9763 0x2732585c41b1615 0xf944b049cd80e2 0x174626085d092c3))) (q (q (w 0x28e24dcc54d1371 0x2c845584a398032 0x37603880dc9643 0x2d925a0c56b1681) (w 0x48c0924b65890e 0x49600f89b68247 0x2ea24dbcb0f0839 0x5f40d94b0f8032)) (q (w 0x2bec1e786ee8367 0x13bc04282570a2e 0x233c2d884a100f2 0x15045c184bf055e) (w 0x1b9e14486e68ddf 0x2732463c027118d 0xccc4dc49cd82e6 0x28e603e8a389373)))) (q (q (q (w 0x2d0257dc4871641 0x4c0914b21851a 0x2cc62ce8b308247 0x21ca5a0c7130961) (w 0x68c4fb487389ee 0x1a6a4fbc97b0532 0xb0234dc00f0022 0xcbc5c042c1858a)) (q (w 0xbbe17785129703 0x115622a84f7173d 0x2e1c146811f12e1 0x25c65bc85948a27) (w 0x1df25bcc2650ab5 0x5e42584a4f949e 0x5ee0bd84ac9707 0x2e1e24e83310b69))) (q (q (w 0x2e7e202873d0abd 0x2ea618c82650695 0x12ca10acaf30429 0x20f44414bb3955e) (w 0x220e03483e51046 0x1efa237c46f05e9 0x2ed63fe87f911a6 0x256a140c2810b89)) (q (w 0x11bc575495b972a 0x2bae03c82be88df 0x164441583af1241 0x2df65be8970976f) (w 0x11245dcc4f70b05 0x2ef612981f09777 0x20aa0d7c233035d 0x1ee25dfc59b07b2)))))) (q (q (q (q (q (w 0x10625e0c7d513a2 0x1f1220cc2850652 0x2f0e3f787b30bb6 0x2f165ca8a130961) (w 0xf3623d83cd08e9 0x1eea5e3c0691271 0xaa25e4c7db0c06 0xf442034bcb863a)) (q (w 0x2a021cec39f073a 0x33c21f439f8516 0x2a065ba82f687a3 0x34c1648aeb142d) (w 0x2bae2248b0c942f 0xd601c80350881 0x236a21bc5b9086d 0x9d434048db851a))) (q (q (w 0xdfc01b84ea8d03 0x13a41f984ea961b 0x20ac36088e087e7 0xfac27348e18916) (w 0x8a45864b7587de 0x139a5e6c4f306fe 0x2c325e7c4eb04ba 0x13cc2b6828b051a)) (q (w 0x2f4626086b8961b 0x2f4e4c1848b1089 0x2c345eac4bf17a2 0x277e16389de961b) (w 0x2d9c429852b0b35 0x2c842b648538ada 0x8242374bd790a6 0x20ac1cc848d02c2)))) (q (q (q (w 0x15b4590846f8916 0xe6a5ebcbd71643 0x2c0c01c80330792 0xe6a1e4c84508e6) (w 0x101c4c180390066 0x12fc1e4848b15da 0x13cc5868bd70982 0x1fe429887fc8793)) (q (w 0xf261e48407969a 0x1a843c1485390a6 0x65627481c9032a 0xf22350c5310ff1) (w 0xf265ea885308de 0x21142a1868b00dd 0xc7413a85d690a7 0x27443e44aed9782))) (q (q (w 0x2bb62988aec961b 0x214c0378229080d 0x1f12114c3c9108a 0x146457688d5056a) (w 0x271c0e582fb0ffa 0x271e1f981b1037e 0x2efc4e384f3080d 0xda411483e707d6)) (q (w 0xf24429884500de 0x2dd423942299642 0xda61e4822909e2 0x9cc3fe85e50f9d) (w 0x6c447089df0ada 0x13c4044852f07e6 0xf2403a80730452 0x2bcc1cc422986d2))))) (q (q (q (q (w 0x1304037811f108a 0x8a61e482290ad6 0x1b04145803901cd 0x130401a40e78ada) (w 0x211423a80e706d3 0x12fc4c1836881cf 0x2c821e4c48b1642 0xdf4220850b06d2)) (q (w 0x39c245882b0792 0x4401a40e78452 0xf2649587ee8453 0x4741f3c039179d) (w 0xe4275440788ea 0x1ac4cf448b806e 0x123458382eb0ea6 0x15b436082ed08ea))) (q (q (w 0x2d842d042eb95c2 0x146c25b82ed89fe 0x14c4176448d8a62 0x97c2a742ed896e) (w 0x13ae2798bb484bf 0xbae0738afd05d5 0x1e1c274450b97aa 0x1f222f2cbcf00f2)) (q (w 0x81c17b485393de 0x13b40e28bb4840f 0xcec27588e1861e 0x1d403980e7061e) (w 0x11ec1f583ef097e 0xbac260806f023e 0x245c3fa40e78a16 0x1f6442087b685d7)))) (q (q (q (w 0x1b04026450b900a 0xfd427384f30ada 0x39c03a8b3d07e2 0x95412c84e8809b) (w 0x85610a82f8922f 0x28224c1cae1160d 0x260c5be84a70af6 0x15b457080e707ce)) (q (w 0x2bf4570804d00d6 0xfc41fa84e6809b 0x1ac146821487cf 0x236c036498380e2) (w 0x236a12ccb4504b2 0x1e0c276806d04aa 0x97c276425984b2 0xcea12cc25900f2))) (q (q (w 0x1bc08f821511c2 0x39c12c807507ea 0x13425f84c10ad6 0xa6459f87f884b3) (w 0x1f2212fc6b70c9a 0xba440787f31326 0xb2c12f86d50e06 0x2940a480b7142e)) (q (w 0x2a04051858905f6 0x47c1bd84390866 0xfc401c8783094e 0x15ac073825909c2) (w 0x2de02684bf0982 0x141a12cc33b0429 0x2f0c18e85a116c2 0x33c3fe86a11782)))))))) (q (q (q (q (q (q (q (w 0x2eac4b8857b087e 0x12d41cc89210746 0x2bcc26b84f3097e 0x236c0fa811f0ad6) (w 0x97e278804d17a2 0x10ce38186571221 0x12fc12f830f1769 0x964386804d09e6)) (q (w 0x12fc260856b01ce 0x2dc0268bd1023e 0x85418784ea84b3 0x47c26080e70e1a) (w 0x1342b584bf17a2 0x2d5c373425f816e 0x2f4412c825f092a 0x13407380b709b2))) (q (q (w 0x16240798042816f 0xdec22483fb087e 0x4740b9898281e7 0x13426084bf016e) (w 0x152c42d404d81ce 0xcbc36740b7809a 0x39c05b8b4e81cf 0xcbc41c40b7809a)) (q (w 0x2dc24d85b9169e 0x15340ca40b7809a 0x130414580111596 0xcbc2dc8838832b) (w 0x1fa42ed87ac84b3 0x15340cb425f8f7e 0x2e1a0cbc01106fe 0x2de02680b70b72)))) (q (q (q (w 0x122c27684bf0a9d 0xfee01c803700da 0x71416383dd1369 0x122e1bf8bce87bb) (w 0x2322270c5451051 0xb7421144eb8936 0x15162278bb885bb 0x42a373c00b1561)) (q (w 0x5ac1e648299462 0x25c619b85af11c3 0x1e3a4c9c4530df1 0x181435549c796fa) (w 0x2f1c12e8bbc8c0b 0x27be0d1840e84bb 0x6040a18147083d 0x51e00780328287))) (q (q (w 0x852504c5b913e9 0x130415e88dd0046 0x2b8619686c1050a 0x2a3c04b84d9057d) (w 0x1624210846b0512 0x2c1e2bd878e95db 0x2b52590c1c51271 0x16e42c24ad5850e)) (q (w 0x20e2583cb07167b 0x176c34d4b458666 0x2d145abc6910e8e 0x127424d84f30af6) (w 0x2b845838aec8af7 0x16b45004aed9412 0x15ec1bf8585179e 0x11cc53d88250046))))) (q (q (q (q (w 0x2c2c54b841714d2 0x28245708aed1566 0x2e1c5a288828af7 0xa7c558857f09d6) (w 0x17402c893695c3 0x2d142758b5d0b6a 0x24dc24e8b56926f 0x2ac42bf84eb168a)) (q (w 0x24de16382c915c2 0x1274490806d1105 0xd9c58a84850936 0x2b865598ad5053e) (w 0x2c5c090857f1689 0xd9c02d84850e2e 0x2b8458a849b093a 0x12162bd89371566))) (q (q (w 0x12fc2a08a8f0b25 0x2ac2242cad5090a 0x13cc59e457b88a6 0x2f4c59c8746926f) (w 0x2e1c2da85b11596 0x24dc2dc80e709d6 0x24de57b84ec89d7 0x16142d58bc70386)) (q (w 0x2d5a570c4f30a12 0x964576c49d0936 0x2bde2dc85b284b3 0x126c24e8ae104b1) (w 0x9662bd84eb008a 0x1c4a275c5b90f1d 0x964275457b82fa 0x2c1e2a58ba284b3)))) (q (q (q (w 0x25262ac894913f5 0x2bb2470c8e10b6d 0x2acc20b892100da 0x16e42c349fb95fa) (w 0x209457089fa95db 0x114c0228afd1606 0x2acc576841714f6 0x1e0a12cc4eb04b2)) (q (w 0x289c10a44eb9342 0x1e2c5e7856b16aa 0x1604275854d0b5e 0x126c57e84530afe) (w 0x2cec2d94581893a 0x9642c08ab09343 0x9642bf870e8b03 0x24da2c0c5811562))) (q (q (w 0x16cc24e833704b6 0x15fc3c743378b62 0x1606558858104b2 0x160412c857f0015) (w 0x16ac01b84ec8e1f 0x15f400540378b06 0x121c49080368017 0x2bf4559849b06fe)) (q (w 0x9642c0800b0e1e 0xcda01bc581162a 0x16c2bf81210a9a 0x121c1b38a69162e) (w 0x2acc242849b093a 0x9642c0800b006e 0x122a005c581162a 0x164a01bc49b093a)))))) (q (q (q (q (q (w 0x150425f839f051a 0x26c0364121907e 0xac40cb80850846 0x150425f849b093a) (w 0x11da12cc00b107e 0x15c27385d104b6 0x12fc4e08b0706fe 0x28c428842b18a82)) (q (w 0x964042837f1686 0x484158849b093a 0x121400584bf0a82 0x50625581408017) (w 0x125c43584371101 0x2b0c171400b8016 0x2e520800a84b3 0xac62d5806d0f05))) (q (q (w 0x13ac2d7825d1341 0x108c05780f90562 0x121c24d849d032a 0x116c07d800b08b6) (w 0x9760058ab11282 0x6543c18bc71675 0x2dd4260806e8563 0x3ec07c82b1066f)) (q (w 0x11cc422845b023a 0x121c55884751282 0x3e612e80e70016 0x9762398845066d) (w 0x24840368b470f05 0x26bc0ca8a31090e 0x2c5407c849b093a 0x23ac20e40f981f2)))) (q (q (q (w 0x121c036811f05ba 0x2c24e849b032e 0x8fc29981d28563 0x2a1c25880210352) (w 0x26145b485610ab2 0x1bcc45f8975105a 0x15c437586f10dd2 0x24fc4b784b70a36)) (q (w 0x199c1278029080a 0x220c007869b0d3e 0x126c0cb82b10eae 0x3e4414800b093a) (w 0xac6243847483a7 0x2dac2db83cf14e5 0x1d7c2b684c109aa 0xb762398475108a))) (q (q (w 0x3e624381d301f2 0x74e24d849d0109 0x108a07cc12101f1 0x20a44db806d11d6) (w 0x12740cb80f90016 0x146c57841218936 0x2c3ab852f066f 0xbec1e7859a886f)) (q (w 0x2c8c0108a65076a 0x1d5c00788290846 0x12740cb80f90242 0x486243800b0936) (w 0xe243de4037806e 0x2c3c2b044778f9a 0x7dc111818e890b 0x1214419804b0506))))) (q (q (q (q (w 0x12c424186a70d56 0xe342fd8aab150e 0x243423b8947080a 0x2ae431b807b12ea) (w 0x22fc39589850bb2 0x1bc437486f30dea 0x12e55685790dd6 0x146c376866f0711)) (q (w 0x20343e387d7080a 0xbec556804b0fe2 0xd9c51883b70b36 0x70c0e6894106b6) (w 0x13b404580af0362 0x65c22e854d00da 0xdfc25a8121093a 0x2bec22d849b006e))) (q (q (w 0x10da01bc00b01f2 0x1e0c007869f080a 0xdc24e849b0d36 0x48424d849d032e) (w 0x70c1bf84ec806f 0x121c01b404b8a9a 0x1cc02e83b4806f 0x2642db407b827e)) (q (w 0x11d403d8b928243 0x1aa03dc4731566 0x3e403d413f8982 0x1cc4704037806e) (w 0xde243803680f7 0x2c1bf8689179d 0xdc25f854103a6 0x2620c7c49b093a)))) (q (q (q (w 0x26658a89c1090e 0xde01b80f9031e 0x48207cc49705b9 0x1b943b74121892e) (w 0x2acc07c812109b6 0xdc24b847308ea 0x121c12e40f9890e 0x125c07388490f06)) (q (w 0x101c08e81948243 0x2f4c1b4848708ea 0x3e424b81210a96 0x2c545c940f9806e) (w 0x3e401b849700f6 0x2e5c02e8b5c80f7 0x2e140b4843d088e 0x125c23984751566))) (q (q (w 0x121c03d80f9006e 0x1224424896080f7 0x150425f849701ce 0x1ec01b84970132) (w 0x1ee3968598806f 0x26615b8b910e81 0x16542cc89b11589 0x82c56582f081f3)) (q (w 0x11e2090c28b0022 0x63e24d8119076a 0x24c20fbc1790e79 0xb6a105cb0513d6) (w 0x2d9423c42238ace 0x1b212ec365079e 0xed441589210242 0x127424d803704ba))))))) (q (q (q (q (q (q (w 0xade27a81ea8507 0x2e2c15b8b3f0531 0x1bcc45f88c31176 0xb0c16885730dd6) (w 0x7040d6822704aa 0xa343c988db014a 0xd945ac89410026 0xbec41583090616)) (q (w 0x125c01b800b0b36 0x1b2141c283065e 0xb762b682b78982 0xdc1d5805b031d) (w 0xd6c24e849b001e 0x15c437588bf0e32 0x3c008869f0a36 0x63e24e849b0506))) (q (q (w 0x108c1d581491721 0x2645344283806e 0x2660c7849d0506 0xed4141c3cf1635) (w 0xda624d84231646 0x7cc0d883cb0f49 0x8ac2d68a3704c2 0x165417d82310466)) (q (w 0x8c628c81910b36 0x2ae411880bb0995 0x1ba455688bf105a 0x8c62b982d10dd6) (w 0xccc15e80dd05a5 0x125c011800b0462 0x45c1ca839700be 0x2c2c534841f0142)))) (q (q (q (w 0x1e4c1b4835b06ca 0x2660c780370132 0x8340e4839309d1 0xf041de84a881bb) (w 0x1b426084e88393 0x2dca118c4f50386 0x10aa119c4b713de 0x7f4299840f06ea)) (q (w 0x2c8c1d1850509fe 0xd8c33b867d0846 0x132c1ad87350392 0x22fc364872b130a) (w 0x15c437586e90de6 0x93c014851b096e 0x4400a87150d3e 0xe040c78099001e))) (q (q (w 0x127424d8497006e 0x26615b88f28053 0x14b2014c4870051 0x16542cc825d046a) (w 0xdc01485ab090e 0x9d4024800c8053 0x25c12a82c30fae 0xbec29488db051a)) (q (w 0x1ed45d5817f0b36 0x1144052847910a2 0xdc558894116ca 0x1d5c19784971006) (w 0xd32006c0290016 0x19ac27f84b10aaa 0x194446186cb130a 0xbf40bf82990c9e))))) (q (q (q (q (w 0x29459187b50746 0xdc57d894108a2 0x2c40687e504ee 0x203428d84b7001a) (w 0x36243800b0052 0x2484352882b0241 0x1f5a024c49d0936 0xbf410581cd0622)) (q (w 0xe3c1ca87b509da 0x42401b8afb0e8a 0x15343f28b0b14d2 0x26bc024800b0eae) (w 0xa4006803706ca 0x2bca006c4870016 0x1742014c331023a 0x2c0c4f08b2907d6))) (q (q (w 0x121c23a8b6508e6 0x80a024c00d006e 0x1b3454f4121865e 0x80e01b800d031f) (w 0x80a127c3eb0799 0x9dc54e4203890e 0x191451a85190b36 0x15d455686eb117e)) (q (w 0x2cac583830f038a 0x4241ad800b09da 0x2a5c1ca838f08ea 0x2ca401b80491616) (w 0x34243847313c2 0x25b4105425d8406 0x42459487b505fa 0x121c23a84730e8a)))) (q (q (q (w 0x80c585800d006e 0x2c024825d0fca 0x3c406e80848017 0x20fc25f85410136) (w 0x2c01b8ab11282 0xda006c49d0936 0x36243800d031e 0x74c2c983910131)) (q (w 0x126c25f8541041a 0xdc005800d093a 0x1794549820c8093 0x12fc2a088270c52) (w 0xd9400584871382 0x1260068049006e 0x2a5c1c7839509cd 0xdc25f883f0136))) (q (q (w 0x12740078549001a 0x36005849b0092 0x1e42f28a9309dd 0x11d4050883e806f) (w 0x34024800b090e 0x71c14382c28017 0xcc42db400d8666 0x266127847a8093)) (q (w 0x109206ec1c506f1 0x12fc2f240f18082 0x63e03880751382 0x163c036811f13b5) (w 0x212a0e3c32f0b66 0x154428341d384ea 0x12a450982038a0a 0x1bcc4c286eb0d92)))))) (q (q (q (q (q (w 0x74c3e7420b8ae2 0x2ac302848283a7 0x38410581d3026e 0x24120e9c08b04e2) (w 0xb14105c7ad16a2 0x1bcc4c281d30832 0x29540d687fb0ae2 0x2a0417d856d096a)) (q (w 0xa340fa822704aa 0x11c41bf806d14de 0x1741db83d90746 0x11740e3810b156a) (w 0x102400584970936 0x126c24b8197065e 0x20b4175410b893a 0x1ed20e3c5710dd2))) (q (q (w 0x71c3f887c70bb6 0x12740cb806c838f 0x13b20e9c49b092e 0x74c46d837f04aa) (w 0x42c197849b092e 0xe6423688508217 0x1534197810b03a7 0x15ac1bf84ee8217)) (q (w 0x20b45d687dc841b 0x225c3fd85710dd2 0x115c0f281e711ba 0x8b410b41e589f2) (w 0x26c457f81e504c2 0x79627c81c30a9a 0x45c186826b1691 0x166c4d483b508f2)))) (q (q (q (w 0x7940e1856d056e 0x2c27c81c3041a 0x12740cb854d0216 0x71a08bc49b092e) (w 0x5145c84197933a 0x225c0cb41458302 0x6c40e682cf028a 0x11c22b837f09da)) (q (w 0x12742a6810b0016 0x51624b849b0096 0x51408b85ad01f1 0x2614516410b8216) (w 0x11f43fd85710de6 0x1b2085c00b0216 0x80a08bc28d0516 0x236c49081f50746))) (q (q (w 0x1b2419782dd0176 0x2a0417d8076828b 0x4c08f84d91456 0x12a416e856d028a) (w 0x261437581d309ea 0xcbc08b85710de6 0x80c25440778216 0x261437586c90ff2)) (q (w 0x245c1d184b50de6 0x1b446d892103ea 0x127424d8077032a 0x2c2b8832f03a6) (w 0x8c4291867680ef 0x68c39a87bf06c6 0x16944ac8b69127e 0x1d843fa87f9096e))))) (q (q (q (q (w 0x22fc2a683810e5e 0x15c4374872b0dd6 0x125c0858077022f 0x1de00587fb0016) (w 0x1c84256857b0951 0x1fe43ee8117067a 0x22fc11c872f0ec2 0x176437989850dd6)) (q (w 0x2c24b85710dea 0x2c3fd80770216 0x42e13b8a1e80ef 0x29aa08bc00b0ff5) (w 0x2a1c491848304ce 0x61c004414592de 0x9f418880c5054e 0x248c0fb84b0832b))) (q (q (w 0x12a0cbc40506e2 0xe0444687bf09e6 0x270c22a87be8097 0x71e17e8213056a) (w 0x1fa40e385b91689 0x1f7425b851b0096 0x2dc24d84970ff2 0x248a025c00b00ee)) (q (w 0x27f43df407795d2 0xd8a0e3c7fb0fba 0x6540e4867b028a 0x25d437588bf0996) (w 0x1bcc4c2882d0de2 0x10ac20685630862 0x71a0a2c6e90e56 0x15c0cac37f09ea)))) (q (q (q (w 0x1f3c10987730362 0x2c3ee84970936 0x82a0e9c6e9105a 0x74c0e384f50582) (w 0x12c37989850a26 0x125c3fa84310172 0x71e374872b0016 0x73428c81450f9d)) (q (w 0x71c48b84e90a22 0x1cbc25f854908ba 0x125c3fa87610f1a 0x2c02585130fba) (w 0x1f3c1098772838f 0x152402b8a790362 0x74c2f241e5897e 0x7941b681c70666))) (q (q (w 0x126c2b886e9105a 0x144c3ee84bf093a 0x18620e3c00b0096 0x1c4a0e9c7bb0992) (w 0x1fea0f2c90f05fe 0x15a0e3c00b038e 0x125c12d85e51622 0x79e25f849d0936)) (q (w 0x7de25f84f309c1 0x71c0f385b9055d 0x2c5a7404b8096 0xe6a0e3c49d0936) (w 0x12c0e341e789ea 0x146c52587f88097 0xeb433041c78a32 0x71c0a2836d0852))))))))) (q (q (q (q (q (q (q (q (w 0x1bac374882d0552 0x1d843c6872f0ae6 0x1fec3ee87cf04fa 0x1534073800b08ba) (w 0xccc12b825b061e 0x179a0a2c04b0d9e 0x2a145cf41c785fe 0x82e02580e68407)) (q (w 0x1bac106c64512c5 0xf3408487dd0af2 0x12c00586cf061e 0x1bb210bc20b00ea) (w 0x17641c4826903ca 0x1bc437a87c112ea 0x1f441bf857109ea 0x1d439987650fbe))) (q (q (w 0x2c3c48341e58472 0x2d4449184010716 0x1f743c687cf0fd2 0x1764378863712ea) (w 0x7941bd85710dea 0x14441b681270a32 0x96c12b84ef0ea6 0x2c36784bf031e)) (q (w 0x15245c7820b028a 0x49e08b804b042e 0x12c093854d10b5 0x1fe45a88336824f) (w 0x14bc00581458ff6 0x79a0c7c04b0b6e 0x2bc41ad874707ee 0x1a7c28d85a51076)))) (q (q (q (w 0x1d8c3c58011028e 0xf320a3c54b0a5e 0x49c0a381e5823a 0x12c2db854b17a6) (w 0x244c39e4147831e 0x1ba452c8361105a 0xf6c28d85a50bc6 0x1fe43e787e90ae2)) (q (w 0x1e343b087f5169e 0xc3c09387fb0e5e 0x63e00581470662 0x79e26081bf07e5) (w 0x26b2105ca390719 0x20b445388b90362 0x1f3c49f85730dd2 0xc3c3fd8b4f0ff2))) (q (q (w 0xcc40c7800b024e 0x5fc3d54147828e 0xa41cc8474831f 0xa142a58883023a) (w 0x49c0a3829f085e 0x281c42540298096 0x24fc17e8233018a 0x1f3c31685e30552)) (q (w 0x1fd43ee87f90426 0x21f4374882d0ec2 0x26742ba86eb1186 0x85e2998336828f) (w 0x89e3f183110fa9 0x1fec014800b028d 0x177c41941478016 0x212c2fe8a668463))))) (q (q (q (q (w 0xbf4484823312c6 0x1fe449f82770bc6 0x1ba439787610fea 0x1bd42ec86eb0c8a) (w 0xc3c3ee82338aea 0xa4025854b0b6e 0x101450e424f8016 0xcdc51d835107fa)) (q (w 0x8cc2d283130536 0x1b243c687610ff2 0x15d437889750dd6 0xcd42db852f0fba) (w 0x49c1278b4f02a2 0x2c0a380290096 0x7ec4328a9a8053 0x51e17e82770626))) (q (q (w 0x1772014c029022d 0x8c447f41518262 0x11ec2c682ee8463 0x16c45a783b1104a) (w 0x49c00580490b6e 0x143423740498096 0x2df40358845176e 0x2e045a7811d166a)) (q (w 0x12c00580490a8e 0x13a2024c029024e 0x268c0d884ef032a 0x9f42ba86e9105a) (w 0x12fc00587cf0fba 0xa42a080290092 0x12fc19a8084832b 0x49c0ca89c10a82)))) (q (q (q (w 0x1eb2042c0290096 0x9dc16f41959212 0x15c437586450fba 0x16340fa8ae50212) (w 0xc3c25f89dd0a2e 0x1241d885b70b62 0xa404285470096 0x2212014c1170016)) (q (w 0x1fe2024c3e50f16 0x15cc37586c910b2 0x7d41d1800b0a5e 0x11d423d859105ea) (w 0x26f4024811d0b6a 0x12602581270052 0x124042cacb0069 0x126014804b17a6))) (q (q (w 0x252c04289bf0069 0xd65b382090612 0x512042c00f0451 0x2c0a0888506f6) (w 0x26f4025852f0092 0x26444240498052 0x214024816f02d6 0x1260258029024e)) (q (w 0x230c32285d90c19 0x16342ba86eb0dea 0xc3c31483990b22 0x21400589c10dde) (w 0x49c0148049006a 0x84c0ca40358096 0x1f3a024c5d90fba 0x15cc374882d1222)))))) (q (q (q (q (q (w 0x2e456c830f0016 0xa401a837d110a 0x259415c8a32810b 0xdf42a58885010a) (w 0xd4014812715b2 0xd628d87c48053 0x1ca2014c029022d 0x49c5a7408581b2)) (q (w 0xa402585b91192 0x49c4b840998016 0x216c2a088c9016e 0x16d404c83350016) (w 0x2e02580290b72 0xa600780110d3d 0x7fa025c32d0b69 0xec1c640998c86))) (q (q (w 0x55c0aa82a8822f 0x506298829a824f 0x1f820a2c40b1299 0x19b449841578016) (w 0x5be28587b70cae 0x18c20683730855 0x6e4315862f0b82 0xbf4188816e832b)) (q (w 0x84e3ec87e7084e 0x8a60728a710961 0x129a119c3d70925 0x5c4127c4a30016) (w 0x95e5ba83b484ab 0x97625f84f307b9 0x2e22130c4f30b09 0x2912135c8410b7a)))) (q (q (q (w 0x12040bd42b984ea 0x21c44bd87d882f7 0xb0618282210ffa 0x1eda16ec28d0ebd) (w 0xbf4484885308aa 0xbae29285d285bf 0x1dac1fa81e111ed 0x25c06a8a97094a)) (q (w 0x25e3b3887b0d26 0x107c06ac48f06cd 0x13cc51442ef81b6 0x2a5c2438a7c85eb) (w 0x10140bf822885ff 0x2422114c7f30f6e 0x251c3ed43379416 0x81e145820686d3))) (q (q (w 0x23c439888ad05bd 0x1f2a16fc7d90fce 0x2f2c1bfc7a71516 0xb74179438b933a) (w 0x4c0d642dd9056 0xd9c02d805d016a 0x10ec0b882ee8027 0x17641c542ef887e)) (q (w 0xba438187090cae 0x2c641bf42298452 0x1c0c38486570bb2 0x7b21c5c99d05d2) (w 0x1294038826d11ce 0x17405a804f0136 0xbbc1be836700b6 0x266c55982ff0026))))) (q (q (q (q (w 0xb1c04b8045106a 0xbd42dc84450b12 0x241a009c4f31742 0x1f9c0bf84051766) (w 0x13e3f987b70fb2 0x17633488890e91 0xd9c210809b08d5 0xae205ac4450ada)) (q (w 0x1ea20f6c36905fa 0x19344c281ed143e 0xdfc15187030e0e 0x1741c582e90452) (w 0x1294392899d009e 0x704290886b06fa 0x13041b38421014a 0x164405a856b097e))) (q (q (w 0x4c23e848f090e 0x16245d082c7012e 0x111417a85b909e6 0x22dc18e84328027) (w 0x17618e87d2809f 0x2c9a04bc6f70ffd 0x1fd205ac8f116a6 0x5ac4cf41c19376)) (q (w 0x23520f6c2f705e2 0x2c0e04229896e 0x22dc3e8426d8ffa 0x223c4e589808547) (w 0xae645b87030cae 0x1bc3c142ef8fbe 0x4fe260813f056e 0x1e820e3c301038d)))) (q (q (q (w 0x8ca15bc7950016 0x5c45e742339362 0xc3c42e42f58872 0xda605c804e8603) (w 0xdfe02c82090ea5 0x1ae21c7c40b157d 0xe46008800f0742 0x167c38289750c05)) (q (w 0x14e008800f00a6 0x15c3cb838f0051 0x3c01c80690016 0x9d41c880150022) (w 0x220c12c868c871f 0x1a402b838f0052 0xe3e008800f0072 0x14e1c7805312f9))) (q (q (w 0x223c41181450d21 0x2f1c36a82c70596 0x14bc28d87970ab2 0xfec27680df0016) (w 0x14c34784f3179a 0x5401c803300d2 0x3c20283810722 0x113c35c40538022)) (q (w 0x4400780530d36 0x14c34d84f1073a 0x4400780390066 0x14e34b88368067) (w 0xc54060820d02bd 0x1d8a06fc10f02ee 0xa20afc0330ae2 0xe40348057096e))))))) (q (q (q (q (q (q (w 0x166a014c011001e 0x904356420d82c2 0x139445b85a3107a 0x4400783e500d2) (w 0x57c37488890b3a 0x84014866080d3 0x4400785710dd6 0x1e5c20580330ec6)) (q (w 0x86034897d0016 0x21d434881d50d35 0x1bcc4c286b90d0a 0x3c01c83e50aea) (w 0x5401987630022 0x146c3f7400f8042 0x1a4c3b5839c8023 0x56222837b09e2))) (q (q (w 0x16d2010c40b12ad 0xa658085b307ea 0xa5a019c2e30f85 0x3a034c2fd114e) (w 0x13cc10e415f866a 0x167c12585a28483 0xbc48c8754871f 0x127c0074391805a)) (q (w 0x59c0c143938942 0x10451180d30efe 0xcd406e800e8307 0x4d44f640dd8666) (w 0x68c0028017052e 0x168c43c8836800b 0x266c5598a7c826b 0x22443b54335906a)))) (q (q (q (w 0x1b400743958b12 0x265a035c06b00de 0xfcc2a7406d82e6 0x1b403c406f89d2) (w 0x1572036c03909de 0xf9c5e740798dae 0x816102800e872f 0x1eca1ccc8c10f6d)) (q (w 0x10ea1d0c7b70a62 0x2dda17ac43f05ea 0x211403542118422 0x2c6058806a8757) (w 0xef605f83070e79 0x1f3c3fa81c112ad 0x162c4398bbb0f5a 0x128400741c188fa))) (q (q (w 0x2e041e0c5b51072 0x222445b87fd119e 0x1f3c22c8a2d0d5e 0x9842c182c70596) (w 0x2dc23e81c109e6 0xf0646783c08383 0xf2e198832f001d 0xcea1e0c8cf0782)) (q (w 0x5ae17b82f102d6 0x142219dc28504b9 0x2d021e6c2cb089a 0x1acc56989130582) (w 0x1204461865d0bb2 0x255c34a869d111e 0x1d0c405840b028a 0x201406182750eea))))) (q (q (q (q (w 0xc3c16e42c182fe 0xd940528a7504d6 0xb7c1608ab1152e 0x201416587b70186) (w 0x21c43ec844f0026 0x1ff422785890ffa 0xca4107426b89ee 0xb0634088b6841f)) (q (w 0xb7613e8af50ee5 0xb7e2e0835f0bcd 0x3a194c4c1108d 0x5ba1ebc3f102e2) (w 0xa34035416f884e 0xf761fa824e87b3 0xf962ca8a0f0b2d 0x238a033c0671269))) (q (q (w 0xbd21fbc5711196 0x13c41bd882107ea 0x9dc3f342f58892 0x16cc0b985b087eb) (w 0x28e051806a87f7 0x22da200c3170fc1 0x1f7c3d787d1066e 0x102c4054337816a)) (q (w 0x102c3e94407900a 0x20c44b144098fa2 0x165c4d483e4881f 0x78c1f8892c87cb) (w 0x16fc0b9824f0052 0x78e25f82af0a82 0xf0220cc3a70f45 0x16e413543c18b72)))) (q (q (q (w 0x8cc1f244259776 0x1524007442981f2 0x8cc07c44338a8e 0x242454d87a48467) (w 0x9d418e88b0886f 0x115e2dc86ee887b 0x9a428d807712b1 0x1f0c52387ed00ef)) (q (w 0x14bc18085b288d7 0x16e423587b113a2 0x1f0c4ac86c70bb2 0x12c448a894c8603) (w 0x11b6165826088d7 0x1c3425386290429 0x47c14688450e96 0x111457e806b0016))) (q (q (w 0xb2c284428d890e 0x47c57e806a88df 0x121c146841d14d2 0x28c458d8366851b) (w 0xa345858a97089e 0x1d2c1da4471890e 0x2c8c53a89a908ef 0x114c1468941090e)) (q (w 0x11da23dc4711562 0xf3c558845314ea 0x2504591847b0b36 0xa36243828d08e2) (w 0x4fe5cb813f04ad 0xa34005804d1695 0xf3c09f825789e6 0x95c4d4813e879f)))))) (q (q (q (q (q (w 0x2c02683cf0b36 0x1c34239413f851a 0x18842b642578016 0xf3e146800b009a) (w 0xf3a238c4c100d5 0x166a1e7c471027e 0x4fc1e789b1132a 0x1f3c3508652827f)) (q (w 0x3e21e7c7fd16a2 0x11de146800b009a 0x13cc27681b10715 0x2d43fa8b4b02de) (w 0x5be146800b009a 0x146410982ed0ff1 0x5bc3fa82fb0b36 0x13cc27681c5016a))) (q (q (w 0x11d404e84411696 0x2e5c1da83ed07d6 0x13409f83a30506 0x1c220b7c00b051a) (w 0x1343fe82e90092 0xe52024c28d0016 0x95c12789a71142 0x84e00584f110de)) (q (w 0x2d2c12bc2c70a11 0x1b0c5a5428388b2 0x12410982830dc6 0x29ec23980a1013a) (w 0x2c026816f08f2 0x12623b813f051a 0x2d2a04ec62905ad 0xa34005804d08aa)))) (q (q (q (w 0x1f744e483ce8143 0x284146800b009a 0x2a3c035413f8092 0x84e09f816f95aa) (w 0x33415e809d057d 0xb24005856b08e2 0xa34005804d0426 0x19a024c13f0092)) (q (w 0x19c3ee409d880a 0x2c02687fd16a2 0x124050847d051a 0x19e55789528093) (w 0x124005828d174d 0x2c146804d0fba 0x23d411781ac8093 0x2b54022804d8df6))) (q (q (w 0x28627982c715d6 0x11ba066c2f51179 0xb1c026413f88a6 0x5f4258404d89e6) (w 0x84e0b985e4835b 0xe601c84391289 0x1e1c143828900d9 0xdf45118173142e)) (q (w 0xe2036c44d102e 0x15ac50b403985c2 0xdf401c817300da 0xb242268a23102e) (w 0x11c426b83d08073 0x33e067892880db 0x3362788a53019a 0x218a141c44d147d))))) (q (q (q (q (w 0xcbc102824f07da 0xabc2df81e307f6 0x249a102c4bf0a82 0x12dc146c275034e) (w 0x259c32442bf8816 0x2a5c059820c85af 0xb862298049090e 0x40c0b280b30301)) (q (w 0x1c72081c2bd020a 0x16520b2c5990922 0x594184814b09fa 0xbd622985888297) (w 0x22600785430111 0x222145c28b07b1 0x2a0c035408989c2 0x10440c438b951e))) (q (q (w 0x1e9454d87a8872b 0x22e045806a876b 0x1aa144c28900d5 0x26c035409f813e) (w 0x47e08f806a8137 0x1aa057c0af00d5 0x35c03540ad815a 0x1ae08d806a81af)) (q (w 0x83a08dc2870511 0x1ac4c1420f850a 0x8a614f8228850f 0xc02144c59d066d) (w 0x14cc25e43018016 0xcde28185050a6a 0x5442f882eb0dd9 0x546134890f0262)))) (q (q (q (w 0x133426581a305bd 0x18bc0dc43cf90da 0xb1422581828373 0xc140d48ae28307) (w 0x55c3f343d18a4e 0x71408d82c282af 0x4c17787a887b3 0x11be4c587da87db)) (q (w 0xbaa12ec11b04b9 0x2e7c2b085390be2 0x27ca238c4050e7a 0x4fc3d4817f1146) (w 0x228c3684477880a 0x11dc29b83811792 0x22541c1843088ef 0x132405280b903ba))) (q (q (w 0x12c40ba8107020a 0x1ce416480390fbe 0x4fc22987bb008e 0x1ea2082c3810fba) (w 0x2e0c39e8105120a 0x19344478889130a 0x1b4436d86b70c6a 0x1c9c3c287590daa)) (q (w 0x4163ee8477080a 0x3ac45782950b8d 0x5fc30a863b0bb2 0x11c2083c03d04d2) (w 0x1eec08386bb1706 0x101439387850eb2 0x24ac0fb87e2820f 0x1abc16388891642)))))))) (q (q (q (q (q (q (q (w 0x1f7c15c84b10f96 0x5fc08384f30026 0x10141c087a9008a 0x41e08287dd08ee) (w 0xc840bc82fb0691 0x1aec2ec84710b36 0x11f439387850eb2 0x1bb428c826908ee)) (q (w 0x4fc08284050f76 0x11c2083c7dd020e 0x2e0c39387850eb2 0x101423b8105020e) (w 0x21bc3ef41058fba 0x195c5e589130172 0x25a2083c90f0cda 0xc142f3881d036a))) (q (q (w 0x1e143ac8855068a 0x4fc3dd82690e4e 0x26242d341dd8fba 0x77414ac3fd0a6e) (w 0x1f2c05a8269020e 0x4fc16487bb133a 0x41e3ee86e10b3a 0x2cc40eec4bf13b1)) (q (w 0x543ef82b90f96 0xd263d481d10086 0x21c400982ef0f95 0x41c3d483490f76) (w 0x4163ee81050fb6 0x166446381e301f1 0x1f742dc847d0b2a 0x2d45218346820f)))) (q (q (q (w 0x12fc2b682730236 0x4e409b87e10092 0xfb2099c4810266 0x1eea09cc7e7027e) (w 0x1f2c05a8139056a 0x11f42cd811b05f6 0x12425f856d078a 0x4cc082847f0fc2)) (q (w 0xad63ee81070fce 0x1eec3ef83490669 0x1ea423e81390572 0x1e3c15a858f05c2) (w 0x41423f87e10fba 0xad608387e70266 0x12fc15a89d90f95 0x41423f87e10092))) (q (q (w 0x1f7408387e70266 0xae40108156820b 0x3a42e781da8043 0x1aec30786350bb2) (w 0x1f6c01e898b0d66 0x9a401087df002a 0x1ea40bf87bb020a 0x17640da8150820f)) (q (w 0x1c14384896912ea 0x132421e8305116e 0x267439387850eb2 0xc7409f87bb04d2) (w 0x1f6c23b81338f96 0x1f8c377820482af 0x55c3f385b900ee 0x55e3ed813f0f76))))) (q (q (q (q (w 0x2d413482950265 0x4fc3dd85b90fce 0x13ba099c15713ce 0x6c429785191582) (w 0x25d40e98bc91246 0x12fc35986b50c6a 0x1f9c2028b310952 0x1eec08282690b72)) (q (w 0x27d401c86e10fb6 0x4ce09f81330592 0x279c2dc83490fcd 0x4cc3d488af0fb6) (w 0x113c23741578c76 0x6d609987a9020a 0x1b1c4ac81dd0fc5 0x13243dd81570f76))) (q (q (w 0x74e25f838a82af 0x10c0ab81070f95 0x2a0c3f141078266 0x1f2c444892b009a) (w 0x6d43f381390d5e 0x41c13085090b72 0x1f2c43882c7008a 0x41400987df0042)) (q (w 0x1f7408381330f52 0x41637781e28043 0x23fc17581a909a5 0x3440678396820f) (w 0x82067c43f0876 0x24b406b40d193fe 0x4e60d388988267 0x920abc3d306cd)))) (q (q (q (w 0x12fc36040258816 0x77627988d6836b 0x1f520cfc1af033d 0x1adc30f8b3f04ea) (w 0x9861b38420835f 0x101423540db81b6 0xcbc1c9429582fe 0x9c215ac5b10b66)) (q (w 0x98c1da81eb09ea 0x26945b780e30362 0xb441888731120e 0xa6437a85d90ade) (w 0x20b416a899d05fa 0x230c48081a10dd2 0x8845a040e38dd6 0x24c4390817f0626))) (q (q (w 0xe4407187a70152 0x176443e89010532 0x1bd4461882d130a 0x267437586e90de6) (w 0x2a62b982fd05aa 0x13bc161854b02bd 0x7ae27a88d681c7 0x8864fc853d0b3d)) (q (w 0x1fca138c4f511e9 0x18a432542e19316 0x83c23c874b001e 0x1b0454183ab023e) (w 0xbbe03b87c8841f 0x203c27887f309e6 0x16e40248428865f 0x262c5578436866b)))))) (q (q (q (q (q (w 0xd265e182590f4a 0xd241c1c2590f79 0xc3c07c847d1786 0x16e457b832d0042) (w 0xe2e17e88b08693 0x13cc29784f10691 0x1fe403b87be8693 0xe0c3f7439789e6)) (q (w 0x27d427983970707 0xcb4010834913c6 0x14bc19785b915ee 0x200403b87c08693) (w 0x102c14643978fd6 0xa3a1d5c4b70a36 0x10b426685f5018a 0x188c35e835d018e))) (q (q (w 0x9d42b486dd15be 0xeac38f877d0ea2 0x102c29a851b096e 0x1acc54c8594818f) (w 0x16e414681af0a32 0x19620d7c349065e 0xeb40d882a70db2 0x1f140d38275035e)) (q (w 0x102c1f8830f018e 0x13c412783db072e 0x16e41fd885b09e6 0x31e197852f15ee) (w 0x114c0a180af01fd 0x1f5403b87b8835f 0x31e1a484f3018e 0x1240638301100d)))) (q (q (q (w 0x1f32063c32f09e6 0x1ef43f58011057e 0x31c008c7ed0fde 0x13c427983490092) (w 0x280c3a8840e818f 0x28d4527835d06c2 0x25d444e865f003e 0x287c32786491086)) (q (w 0x2a6c1a287c30aa6 0xc3c02482fd1486 0x864010852f15ee 0x16e407c833509fa) (w 0x10840d780a5030a 0x1b427780370872 0x11142478587059a 0xfec4ce80f9066a))) (q (q (w 0x13c427980470692 0x96c2dc82b5093e 0x2bdc42d80c70726 0x841c1852f065e) (w 0x13cc27880c7056a 0xde297832f0b72 0x14c440340c78d42 0x6be26b8ad6830b)) (q (w 0x1b6229806d15ad 0x25d42ec830502a1 0x23543828709087a 0x1cec3b6813d0faa) (w 0x5460d382690f32 0xaec05c830f0269 0xb241428b090206 0x27a4036880102a2))))) (q (q (q (q (w 0x13c40238bc308a6 0x1f140638049030a 0xdc29b853909e6 0x1f1201bc0370a62) (w 0xbd409f82c902a2 0x1a8429b85390a62 0x4c3e2406d806e 0xae42ec880110ba)) (q (w 0x4f43ea88d50e12 0x40e2988bc2818f 0x2b740eb80250379 0x69c2058635111e) (w 0x5ec4fc8972804b 0x1acc38185c70962 0x5440080250cda 0x1f1402182690206))) (q (q (w 0x1cec3b685370a72 0xa7c5ca81850f32 0x167403683a1018e 0x9629880490d42) (w 0x77402284c10099 0xe84063802510e2 0x167429786a100da 0x10c00a40258a62)) (q (w 0x226c00982cc8087 0x16e44688bc480db 0x19c44c28025101e 0xc3c4848020818f) (w 0x1ecc57b83c1018e 0xa0c012880f0a5e 0x31e0128037101e 0x113451f82ef0fe5)))) (q (q (q (w 0xdc01280cd0596 0x4c3fe4103818e 0x5463f980770f92 0x10e212804301e5) (w 0x40c0218151018d 0xcd2021c037004a 0x10c51f83c1088a 0x55c2104043806e)) (q (w 0x54440740c79336 0xdc2c48449004a 0x10c2c285b90086 0xfc442d4043806e) (w 0x54601287fc8207 0x15ac15d822f04a1 0x7740e282c711ea 0x101c23541578df6))) (q (q (w 0x1f640248185900a 0x1143db817f02ae 0x101401b852f027e 0x54401287f30086) (w 0x1f2403b880e82a3 0x54601287f302a2 0x184a0dec2c905e9 0x3ac51e898b014a)) (q (w 0x101445d8687130a 0x13b201ec03d02fe 0x161400782b307e2 0x2bdc2dc833302e6) (w 0x3d436141d790b6 0x7140ab84590ad6 0x75a07ac25703ba 0x7760a880370a5e))))))) (q (q (q (q (w 0x11f4323897905ed 0x165c2cc86b113ae 0x24c420282fb0962 0x197442087cd02fe) (w 0x7543e642838bb2 0xa0c35d869d028a 0x1e9c13a8b708507 0x264414a87d2851b)) (q (w 0xef2141c28d0506 0xa942b0893106c2 0x195c4ba85d90e22 0x1acc35a86bb0d6e) (w 0x101413a817f0962 0x1fac3d787d10a36 0x20043c887330eca 0x1ec2141c4590506))) (q (q (w 0x1eba146c99103aa 0x102c147c7eb03aa 0xa9c32d8985051a 0x116414185670812) (w 0x13040d881cf08da 0xa427684b50ad6 0x1d41ed83f107ce 0x16e41878173049e)) (q (w 0x15bc42d8a3f15ee 0x10c0a881dd0016 0x2bda0a8c52f006e 0x1f220eec85b0426) (w 0x203c3ec826b166e 0xdaa109c151004a 0xa41cd81c115f2 0xfa426081cf03c2)))) (q (q (w 0x1d41f883e706f2 0x113c0b98585049e 0x216c51f8af70b72 0xdc02181510426) (w 0x14fc13641c18a5e 0x9401b81c1080e 0x21a0e0c1510086 0x21740d882fb061e)) (q (w 0x176414286190b8e 0x96436380210c76 0x203c0218959034e 0x1f2436f87b704d2) (w 0x704012815104d6 0x1240e081d70092 0x12c0370a5e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1677910021),(2,762594035635239512289803632644),(4,15089733908562725355524),(5,2089179),(6,1148518522038804630),(7,13825851550),(8,70730204191752227720069192),(9,136903627808937),(10,1121514519011074184),(11,20669816852),(15,23891640325),(16,16711630906),(17,117658147291287),(18,16712024175),(19,15906611389),(20,1153061706232447158),(25,1387228543272566843),(26,128654135631912),(28,136903627563161),(30,1932161343029583897),(31,145138219417609),(34,13423018121),(35,13423149193),(36,16712024283),(37,1153061707239088311),(38,1121496923871920264),(39,8523276310),(40,89620667891861),(41,572017631923200022),(42,129758144192687),(43,140203504746662),(46,981884782848458815),(47,13691617436),(49,14942214005766452543494),(50,1148520721666203814),(51,176477790928921),(52,1387225244737429554),(53,102815210135707),(54,9187523502032702324888),(55,9371999959315773767846),(59,7181246505),(60,1589831148849725488),(61,1153042465181704379),(65,1116993324109987880),(66,9408915956112595239071),(68,8671014674015343419550),(69,1327123),(75,8043744286523381202967),(76,14905230445627425775650),(77,12013813909),(78,69825162977339),(79,12013813911),(80,1121514516997546136),(81,801729804449792148),(84,100065759666235),(85,1243008891927830546),(86,89070979195029),(87,117108861247637),(88,117108861280405),(90,139650460467263),(91,136903896236219),(93,1458275),(99,9187451444438664544404),(100,10256777031044749778962),(101,10256777044239291965458),(102,136903627710617),(103,1044953875235782809),(104,139654688358568),(106,121510330695877),(107,118209782235287),(108,9408915956112595148959),(109,534854479798351159825108500631),(110,9408884423219159163049),(111,409875398806200345),(113,631417731650087076535928668310),(115,140202632241327),(118,103915862737067),(119,990909029164458135),(120,64382716246792943017574548),(121,9187523502032635371688),(122,616566079210639584418803933353),(123,1247522388233740322),(124,140753193631930),(129,1148554810150740167),(130,140754603040954),(131,117278938926710468101931012),(133,20670013460),(139,1477255999693332548),(141,1499315),(143,120409073926299),(144,9408686257138100986029),(145,8043699248328822980763),(146,13135541006139197554724),(147,1396146124410331167),(150,470965917450381615364382445435432260993030),(152,175926021586973),(153,1071974922103218327),(154,572007186294095894),(156,2029367050631957889032),(157,129660688624812113319378964),(158,1720503712730833002),(159,136903493230745),(160,199020128329802),(161,118761551306910),(162,1540281106178695193),(163,58827831894057),(165,140753260683451),(171,9187550532974302011528),(174,1540278906819960863),(175,1148531167496429742),(176,15906726044),(177,7969822187946138304648),(178,140753260683452),(181,76773726363573865208463530),(183,1851575),(189,193520153632793),(192,10805821596),(193,968384433085554841),(194,628939434309916138023669727257),(195,195720317820963),(199,109961363914785),(200,128655075156022),(202,465520734235387867737415216749537153564676),(203,500954132330151616249995368688034422767620),(207,559611164410413563019548450974),(210,169328146489385),(213,11275640994),(214,23622975517),(215,1049457474863161531),(217,1585436398524448797),(218,15772115127),(220,1819479540909793314),(221,311994441502471184922318077958),(222,1121523864859762841),(227,14499483149046451929092),(228,23622950981),(231,819750800968704162),(233,1925303),(234,23622918169),(236,188421),(237,162730472685576),(238,9408961004756541391054),(239,196265577332772),(241,1153061708111724730),(242,8634076146023695605919),(243,127557241741475),(245,1071980969618497705),(246,76775607935975732257636522),(251,136904969674921),(256,6369414459848786694579663816376346),(257,61146719136105276991235381212508897284),(258,9445881512851248955560),(259,846779545894019226),(261,812112847091835652280317968417),(262,129207381754012),(263,1058466873409495223),(264,1058449279075770522),(266,70729171052474814881349786),(267,66527634784335),(269,1342104578082299938),(270,11275329595),(271,23891632196),(272,14353287334229855830022),(273,11584929111147557642266),(274,128452353101016640017219620),(275,1053944579600760895),(276,1053912138437353527),(280,3813545860838553627137867842359012137675833348),(281,9445800447508469153978),(286,175925887361063),(287,1396146124410462255),(288,136904835063867),(290,1441268440266637372),(291,3652793136153727483908),(292,2767335909264548052996),(294,126941269622481847776002086),(295,122609909481630),(296,12819243180),(298,122609909481623),(299,136903694672041),(302,136904969740457),(303,116561655693464),(304,972894631192232084),(309,1144051208040030334),(310,117661972283475),(311,11879694504),(312,7416419880579802407048),(320,119988322814695694584037380),(323,1053946778960019615),(324,7896044233144138719318),(325,1532083),(327,1585384730001604694),(333,199018987479114),(336,8120827936),(337,1720492717614555222),(342,66527634800690),(343,140754603040958),(344,122060489269402),(347,8456454161),(348,69824827285529),(352,69825565704247),(363,20737679415),(366,3615931167705336832038),(367,7971157823259966379557825250639876),(368,12987651852156495691801),(369,20670013481),(372,210022425870463),(373,1747456580682645508),(374,572016533485207614),(383,986407079945781400),(385,169328750338073),(401,1396185707433091094),(402,11437553313092523515929),(404,1044952774717259939),(407,1144051210255147134),(411,492746814049863046870769224268059196309508),(412,1153061707239121071),(413,1121525512382374057),(414,23891632173),(426,1878046129221296178),(433,1459208065542299714),(435,13691846853),(436,10134478903),(439,1441321209710395437),(442,1468216364308684866),(443,999917329072120009),(447,1071985919098577069),(452,1441184870067265577),(453,279255615845826596),(455,25636626479),(456,20805238791),(457,140202699579566),(458,65289410674559257953902742),(459,1053959973972017238),(460,1143997876356890648),(462,8560262140983932141704),(463,15772115107),(479,23622950944),(480,140204444410043),(481,202317522116677),(483,128452353245149422426865732),(484,1720503713938792520),(485,140201558532283),(486,136903627448473),(487,7971868420185698236551158334275588),(488,23893278765),(491,122608902586519),(492,104465886945430),(494,131406606549150),(497,15495760461860801429574),(498,1153051261610393786),(505,127558517121190),(506,139650460008499),(507,8120770592),(509,140754603065503),(512,981886981871714367),(515,1144034166481862739),(516,981902378725433398),(522,15052948535398028034066),(524,17780270328602092265278209970992627716),(532,1153050162098766010),(535,1148548761762881719),(537,140203773485214),(554,136902687924377),(555,140204444573911),(565,3210102807979062722585),(566,140754199847065),(568,61147063865267412328170725057044201476),(582,69826169618494),(622,8120770585),(625,1441272834487590974),(638,14832804012),(644,136903694680233),(656,972895730300895381),(674,1153058408100339881),(683,140203772854423),(722,8121049156),(724,4685968444562810060850),(736,14499438098204019703812),(737,153933574250518),(738,14647012050793696116740),(740,14794586003383372529668),(741,14942159955973048942596),(742,14794631044877875544068),(744,15973531811),(746,24763924560),(747,4685968424769788723238),(748,3547457),(749,4899282969),(752,3252489),(755,14499483139698522718212),(756,14610163604140780027908),(757,14794640053176776130566),(758,14942204997467551956996),(759,124825206662251983023669283),(760,14351918195407746891782),(761,1582216129875072045039775274549252),(762,14610172612439680614406),(763,126034501605920164077453380),(764,233103042428978),(767,2285845),(768,1787944446839660562),(772,3252503),(775,3449113),(776,71939794188723605458084010),(779,3186971),(780,162730472685604),(783,231453774987314),(785,3514711),(786,3514715),(787,3383643),(792,8053252101),(795,3481929),(798,3186987),(800,435579043755315770397467999636953747382290),(802,3416379),(803,3416411),(806,3449141),(811,3449143),(815,3383611),(816,229254751731762),(825,28186763326),(826,14647124667723489001476),(828,3252549),(831,3252551),(833,3449161),(837,1071985916682657955),(844,900767758927708167),(859,3449189),(863,990910679572783257),(864,15168135351),(868,3416427),(869,3481963),(871,140202632265903),(875,3023201),(878,227055728476210),(879,136902688039065),(880,136903493492920),(883,1153058408503115989),(886,202317387923497),(887,140754603040983),(892,1153058408301404313),(894,139650460352638),(895,8191322743263447990422),(901,12214804485),(904,195720318378052),(905,24482445145825900224364548),(907,986405430141468826),(912,21475319839),(916,9408807852129016660127),(917,3383639),(926,193141617527008043445176549380),(930,990909029500002452),(932,210019204644991),(935,28790358048),(937,1071985919098437788),(941,169332106354748),(953,1396149973305188390),(955,8523817019),(957,968391031027605652),(964,188572821504050),(973,8523817067),(975,121510330605755),(1033,8375718130255870181526),(1034,1044943977483493545),(1035,972895730301067417),(1037,66527030820914),(1038,14462598659850004201478),(1039,1582191371073917402547305542893572),(1045,13691756731),(1046,3383607),(1047,3088695),(1048,15121510078609214046209153087049875460),(1049,14351864145614343290884),(1051,188022595969046),(1055,1925298),(1056,1396163717401862169),(1057,3481957),(1060,1148548761293119647),(1061,66524480421908),(1062,945889565199456721862931316802),(1063,3448953),(1067,3137833),(1070,175926021529625),(1071,128657222639702),(1072,199018987479082),(1075,819753549076562071),(1076,1724912746170343449),(1077,1121518367436087446),(1078,1769969080590188548),(1080,1121513418693992617),(1083,963886878690828311),(1085,118211795820694),(1086,20669939717),(1087,20671053829),(1088,1121518367436087494),(1091,3088753),(1092,3383679),(1093,25301082174),(1095,3449175),(1096,136901614297225),(1097,3137657),(1102,3481897),(1103,855786745887121558),(1106,1860056470931521615),(1107,14228455461),(1108,8523309097),(1109,3449209),(1112,279256165601640484),(1113,990910679573176521),(1114,9150512907099087233144),(1115,25636626487),(1116,170428463505446),(1117,3514649),(1119,3416421),(1121,3416373),(1122,2302073),(1123,1121526613773295805),(1126,828762948696875158),(1128,140754200223945),(1129,69826169520169),(1132,169328817692708),(1135,1751954682080706564),(1137,23622918176),(1138,169328481959956),(1140,210015244214327),(1142,1270046982970499095),(1143,1144051209113419862),(1146,8560118013149794607240),(1148,10872905879),(1149,57491281263333675548262985215131041796),(1150,846779546229620799),(1151,14315015698961427202052),(1152,20670013476),(1153,153933305790472),(1155,175925820317728),(1156,175926021677081),(1157,1067474072261689492),(1160,170428463505430),(1161,170430141227039),(1163,127558516859051),(1164,170427993604118),(1165,4685914397519326462002),(1166,1603340847549096009),(1167,990909029701714068),(1169,202317387866160),(1170,202317522370633),(1173,25636626539),(1174,130855172759715),(1175,66527702040612),(1176,175926021685273),(1177,1441221703773937689),(1178,25636626491),(1180,8560118008201522495624),(1181,15839494205),(1182,25637150847),(1183,8121049124),(1184,120410819035284),(1185,579413671530262612657850040474),(1186,104465886896278),(1187,23623073865),(1188,1657434625310310508),(1190,1540278906819895321),(1191,11946778787),(1192,3088727),(1193,193520221159449),(1194,66523809259540),(1196,23891632169),(1197,11806970141856095879228),(1198,8120926233),(1199,441400597741617202),(1201,172627486793754),(1204,69822679760934),(1205,1121523864994128056),(1207,8120926281),(1210,3481969),(1211,15385557452097843511332),(1213,169328817659940),(1215,1022435327208923319),(1216,11437553330685045260313),(1218,3514721),(1219,235851418828832),(1221,193520221102105),(1222,127252061132312516825333810),(1223,8523702345),(1225,1153058408100077721),(1228,7932955736241568268450),(1230,12483739699),(1234,170428262178854),(1236,13758865594),(1237,14094852773211485650975),(1238,1148531717923217574),(1239,128657827389637),(1241,206724830806106),(1242,855785096552530089),(1244,1148540514955878575),(1248,140203504943294),(1250,229254751731771),(1251,1153058409576882389),(1252,15705210989),(1254,8634080632029593223327),(1255,169328817659924),(1256,7382851625),(1257,188022595969094),(1258,130857655910566),(1263,1121500773370749097),(1264,128656686538949),(1266,2883601),(1267,140754200207561),(1272,4161232937),(1274,1153058408100192409),(1275,51176616625322531406110407834294337540),(1276,25636626463),(1279,17047027771),(1280,1022421581367271574),(1282,636372817165024375201051394201),(1284,1148554808472821913),(1286,69823149604889),(1288,4683302147832440875226235008871917653831237636),(1290,2679109),(1292,193520154026057),(1293,990910129817288857),(1296,1878059874593038386),(1298,999917329071923353),(1300,1153058409375523029),(1303,3959873577),(1304,15906439365),(1309,24696963149),(1311,140204444549336),(1312,140204444393673),(1315,140754200109209),(1316,128657222557782),(1318,136355146301539),(1319,19865600017),(1320,1148536116775297198),(1323,169878573359129),(1324,66527701835824),(1325,1540292101295194191),(1326,18791727109),(1327,193519348686880),(1328,999917878961881241),(1329,188022326992915),(1330,8117526766913092812850),(1334,1477228511835529224),(1338,10403119253),(1339,19864559623),(1341,120960977551519),(1343,1558295504352665629),(1347,23622918173),(1348,1144036915529965726),(1349,175930383753241),(1350,8523309081),(1352,23623073869),(1353,128106796474565),(1354,102266796236921),(1360,21542985790),(1361,990910129816936596),(1362,10256777031044749778965),(1363,990910129817329860),(1364,23622557717),(1365,188022327418947),(1368,120411020501188),(1369,13624737989),(1371,990910679573160136),(1372,1603410124566347844),(1373,188022327492615),(1374,233653603762249),(1375,58829375422505),(1379,175926021685295),(1380,10183012588691168362517),(1382,990910129817362633),(1383,169328817414163),(1384,900822188578897983),(1385,1396146124410445846),(1386,1499299),(1387,124259311214779),(1388,140202162643134),(1389,27985068067),(1390,28253503523),(1395,963211045192985788600021024774),(1399,113811936993429),(1401,855786745484386458),(1403,140204444598462),(1406,1532067),(1410,94909827262544455701856282),(1414,1144006672785457259),(1417,1053944575909773375),(1420,1396185707164614694),(1422,21475344413),(1423,122608030015637),(1424,8560118013149660389512),(1426,20669939757),(1430,1148542163082404009),(1431,13578199813512034140207),(1433,1144050657008746559),(1434,1058450378587398298),(1446,128657088905326),(1448,14228717649),(1450,67405768890801585246396594),(1453,927846539149631651),(1455,100616186830999),(1457,13577857590521580322922),(1460,195719647174733),(1462,117660227125299),(1465,227055728476219),(1468,202317522370607),(1469,1153051812507123899),(1471,118208372875415),(1473,23622975519),(1476,1261055728110739476),(1478,66524413313044),(1482,128653061865505),(1484,202317522362409),(1485,1950175198159503420),(1486,1053959971824058454),(1487,61146719064304150249773517953772339204),(1490,69823149596697),(1492,175925551816736),(1493,130307833028780),(1495,11806817010670994260027),(1496,210018935758907),(1505,1053952275243008106),(1506,1585395725117882474)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108301 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4038824f01cd 0x10e16686e0806f 0x374163811b1369 0x23d41298b20810f) (w 0x1f6416380dd82ae 0x1edc202817f08d6 0x4fc3f98045100a 0x546586826b0026)) (q (w 0x54420380131619 0xcbc024880f004a 0x30405e881e82a3 0x5460a887fc8183) (w 0x7b40b5825b09d1 0xfbc1d9415785e2 0x107a0b5c5110a2a 0x5c406d41c1815e))) (q (q (w 0x36e2228881087e 0x840ebc28b0ad9 0x544109c4bf13fe 0x966261816a84a7) (w 0x1f8212dc0af0841 0x28a141c7c31152 0x2dec2ca428d8292 0x141429a81fe852b)) (q (w 0x17141a8829b03ff 0x12dc2f685e90c86 0x114447187f2854b 0x2504558871714ea) (w 0xa94240817d1016 0x26143fe8a6504f6 0x68c37586f30d92 0x24bc2b985a50352)))) (q (q (q (w 0x12dc5d583b707aa 0x146411a82fb1056 0xa542ca8599101e 0x1e843a1877508fa) (w 0x18a11ac2d51022 0x199419b850107be 0x56c17c832703ea 0x4ec18782650212)) (q (w 0xb540be8347069a 0x1412031c4b70a36 0xeec29a85cb0132 0x18c15283c306be) (w 0x9d413d82930522 0x12dc28d82d504e6 0x7fa031c1a30352 0xd8a04cc3c30776))) (q (q (w 0x19ec04c82a50366 0x6a42e580090c86 0x230c28d892f0346 0x1bc44ba86eb0d92) (w 0x1b741a986f3130a 0x169425b85730dd2 0xbec24385988133 0x104c14c880b0ffa)) (q (w 0x1dd436e80990126 0x12dc16a87a10e86 0x15cc37588c30dd2 0x1b244ba85d900c6) (w 0x1bac37886f30dea 0x1dd42b985a5125e 0x12dc28d87a10e86 0x18e2dd82351022))))) (q (q (q (q (w 0x18c407814b0ff9 0x7ec12640638b76 0x99411e83130a6a 0x26637a85d91156) (w 0x111c17085330731 0x17042038443103a 0x2504390847d0842 0x1764532809306a6)) (q (w 0xd6c33080a5130a 0x1bac37986f50132 0x68c2d284b71096 0x1e843a187750ae6) (w 0xfd43fe87e705fa 0x4ee40780631022 0x249413283e10375 0xe1c2ca851914b2))) (q (q (w 0x56e202835b082e 0x56c211847d12dd 0x25d43d0877504c2 0x176439086f10c6e) (w 0xbf414c80a50dea 0x4ec0b289a909f6 0x15cc37588c31202 0x20441fa87fd0fce)) (q (w 0x56e3f985bb00c6 0x131c231847f020d 0x298c36e824711be 0x41e395840b13a6) (w 0x1edc12c8b7f01e1 0x12b44ae822b02ea 0x107c23e84fd004e 0x2aa408388050886)))) (q (q (q (w 0x2943d087430eea 0xbf414c880b0702 0x1bcc4c288c31202 0x1ba437588bf0c8e) (w 0x2a2078c8110ae6 0x3c4243874503a6 0x2940b289a902b6 0x230c48082990276)) (q (w 0xbf43fe85730dd6 0x16ec40886fd07ea 0x85a031c0630fce 0x28541b140a987fa) (w 0xff425440f186ea 0x4ee14582f6820f 0xd52011c2c50045 0x7f4282415b86a6))) (q (q (w 0x1dc439f881e8367 0x1984208811483ff 0x17a4262861d0b8a 0x238a11ac01d0b9a) (w 0x30c48c865b130a 0x2c8449c87d90362 0x5fc279804511de 0x113c3f984530f6e)) (q (w 0x94c0a881f70ffa 0x1f644e3818483ef 0x10140fb857f058e 0x1fcc222825302a2) (w 0x114c3db817f089e 0x2acc17f41518ffa 0x1fcc20281851562 0x4c3ec817f04d6)))))) (q (q (q (q (q (w 0x1ff409f82570f6e 0x27920a8c25302a2 0x7445278639130a 0x64e0c981aa830b) (w 0x6ae03e80810541 0xb0a0fbc8c501d1 0x11aa011c2bb0046 0x1e0451487910816)) (q (w 0x16143bc82c70f1a 0x1e8415b85b908da 0x1e74279807d0102 0x2060c2877d0356) (w 0x26043c880130f19 0x9d41a5866d0cae 0xb1c3bc8781063a 0x1e7403f807d0596))) (q (q (w 0x2040c2877d0356 0xae406e878080fb 0x1b843bc8791008a 0x1e74279813f0026) (w 0x2040c2877d0356 0x17ca03ec07d0f1a 0x6603e80190056 0x77203fc39314c1)) (q (w 0x12fc2a084e70206 0xa0206ec4f30103 0x254455d410384fe 0xc421841858aee) (w 0x4c3b041ab805a 0x7da126c75103bb 0x7de015802d02fe 0x932129c4450ec1)))) (q (q (q (w 0x215c0ed424d8bb6 0xf343aa8751116e 0xac126874d0072 0x9362dc8775005e) (w 0x95c448801501e5 0x13c44b5804f0eaa 0xb4129824d0eba 0x1d4200ac5b90eea)) (q (w 0x1d5413a86f90272 0xac0168039089a 0x18e2079c015005e 0xbc01581db007a) (w 0x1d4400a88d10eba 0x1d84079874d03ba 0xb40188698802b 0xc600a87650702))) (q (q (w 0xb40de89030e99 0xc43ae84f10056 0x6aa015c7610c16 0x9d4155865b0c46) (w 0xbc016802b0eaa 0x1d92015c0150eca 0xac39580150356 0xdec22580ce802b)) (q (w 0x20bc1c8402b89ea 0x227453b402d8aee 0x543b885730de2 0xc60fb874c805f) (w 0x15c4374872b0355 0x543b880d30eca 0xf600a87710062 0x33e00a81f70ee1))))) (q (q (q (q (w 0x233414289350eb1 0x2224067874d058a 0x1dc401e85730dd2 0xbc3a8403d802a) (w 0x26e403f402f807a 0xc43b08447144a 0xbc3ba80150ee2 0x540c287708063)) (q (w 0x1dd400587690816 0xb40188765005e 0x22200ac0150ee2 0x15b2016c4f5097e) (w 0x1f447d402f90ce 0x1f447f4031802a 0x22603e85e6807b 0x1732067c07d0bd1))) (q (q (w 0x1f42f540f380fa 0x542f84139802a 0x1f42fa418580fa 0x1f440e41ab802a) (w 0x5441941bd802a 0x77600a85c483b7 0x7de03e80151421 0x1722126c0150b81)) (q (w 0x540044253802a 0x96600a85ca8013 0x21b2135c0150e25 0x545734281802a) (w 0x5433a429180fa 0x5403e812c8527 0xa8600a88de825b 0xaae00a807d1061)))) (q (q (q (w 0xace00a807d0e79 0x2e7a15ac01513ed 0x80a15bc01500fa 0x65a101c01500fa) (w 0x8c20cbc07d002a 0x652118c01500fa 0x6ea0cac01500fa 0x120ddc07d002a)) (q (w 0x5416f400580fa 0x1f417542bb80fa 0x71e03e81c6857f 0xb7e03e8015079d) (w 0xb8600a807d08e1 0xbae03e80150831 0x88600a807d0441 0x30600a807d0181))) (q (q (w 0xa9603e80150549 0x8d20ffc07d03fd 0x40a03ec01500fa 0x61401e4015802a) (w 0x8d60ed803c8207 0x6aa177c4fd0b35 0x120406742f583ba 0xbfe23484670526)) (q (w 0xebc59a828d00bd 0xa3608e82f315e6 0xa1a180c5311019 0x5cc08e82f9129e) (w 0x796145807303ca 0x5c45aa828d14f5 0xac40f2828b02e6 0x784167411d823a))))))) (q (q (q (q (q (q (w 0x85207fc10101fe 0x5ce142800f0656 0xaca0f0c0250601 0x238c49181e582f2) (w 0x57a146c6d50d66 0x6fc194415f8666 0x71e0e381bc837f 0x16d203cc0790961)) (q (w 0xac6127800f0672 0x1e9c3dc85db0f99 0x1344388044859f 0x10142ea89248603) (w 0x166c11b84fc864f 0xca64e38048846f 0xbaa195c49f06ed 0x5e4101432f862a))) (q (q (w 0x1b5c492420382fa 0x249436b81d48667 0xf4c54980da866b 0xcde33f81aa81b7) (w 0x7ee0fd81f905d5 0xce603a8071049d 0x26a4186822b02d5 0x5362ca8597029a)) (q (w 0x13f42a280b11215 0xca0b5c1610a56 0xce17e87c314ae 0x24d4403833b0041) (w 0x12b435788891256 0xc3615c817f0fa6 0xc3419dc13f0f61 0x4c2dc87ff02a2)))) (q (q (q (w 0x146c0c3430d8fee 0xc3c1578195100e 0x244c5698919014e 0x195c4478b891082) (w 0x54435986b70c1e 0x25c15c898b04ea 0x16143ff82c70fa6 0x1ec40e887371452)) (q (w 0xc342a287ed1326 0x542053c4f30fee 0x2b5418041d18b72 0x1f4c15c81d0855f) (w 0x38415780130ffe 0x2b4c52f801883a3 0x2da42e180e91226 0x183c32b8985067a))) (q (q (w 0x249436a86db0d6e 0x9d40bf80250a36 0x54406e8807096e 0x1f4c3ff80970572) (w 0x29c27982af1452 0x7442a287ed01c2 0x2b5402640198676 0x6600c87f6809b)) (q (w 0xbec22986bf0419 0x1fdc42e83450f62 0x544469880704d2 0xc7455080190f86) (w 0xdfc010409782a2 0x22242d0852f11d2 0x8da053c31d0cd2 0x1540f6826f0326))))) (q (q (q (q (w 0xbec141837f0412 0x13f429580a7068a 0x12fc13487f7012e 0x1f0c18e88d3100e) (w 0x15600c8151053e 0x8400c89f10f85 0x274204bc1510802 0x3a640380a7804a)) (q (w 0x25c0da80190f86 0x1f4a02ac0550fa6 0x22c43d8831113ea 0xbec0d3803304ee) (w 0x1fdc0a581650042 0x1f0c13480550b72 0x643e180e90032 0x7c2019c9b30033))) (q (q (w 0x19ea02ac1ef045e 0x47401640978012 0x47618b891a81d3 0x121c4158123040d) (w 0x124412d848f09fa 0x64e12c81b88247 0x6e603883310429 0x28a41c984db1101)) (q (w 0xd8c26741d18a9a 0x1ae03582f283db 0xea41d281f90469 0x7c608280f883df) (w 0x44a103c8b70f99 0x282095c08f0256 0x4cc22040a18072 0x8be0af813386fa)))) (q (q (q (w 0x3c06c811b0e51 0x16da06cc54b0a9a 0xe4a06cc0d9045e 0x25d44a4422f9372) (w 0x9be04682a8846f 0xa0e201847f12a5 0x180214fc2750559 0x244449880cf011a)) (q (w 0x1764374882d06de 0x1bac46182990dea 0x49c1a342a984ea 0x1764374882d0636) (w 0x1cbc14941278dea 0x7de30f81f68603 0x84c3ea81e113a1 0x1f642b782cb0f72))) (q (q (w 0x96a109c453147e 0x26741c5425b86ce 0x78a186c7cb016a 0x5940a6830d118e) (w 0x1dc3ea814b097e 0x1ee43738269034e 0x78e3e784531326 0x78e0f18a470f99)) (q (w 0x75a053c0a70fa9 0x69c1868331897e 0x78c05382690b72 0x84c2c440a78f72) (w 0x29a109c7cf08a6 0x15f43e784530a12 0x1f3a053c1e30426 0xcc401041e38026)))))) (q (q (q (q (q (w 0x1f644958bb10faa 0x12c435788890b72 0x29c3d3840502fe 0x940c889248427) (w 0x5fc25886b512ea 0xc3605387a7080a 0x12fc0a5816b0299 0x6fc1098329061a)) (q (w 0x1f3c27981e30702 0x1f2c05a8ba4829b 0x3a402440b58fb2 0x274c124829a81d3) (w 0x2f44478add0d92 0xba402987030e02 0x102439187d5004a 0x1f4405a80e90fa6))) (q (q (w 0x1f6405387a703c6 0x1f343e785450b72 0x16e405a8331029a 0x5343e687cf0a8a) (w 0xb3a05ac0a70f4e 0x1f3c05a80a70086 0x29e13584b08087 0x2d6021884f0fad)) (q (w 0x14642cd80ed0a21 0x2a1c0cb883f08fa 0x150425f8b2d128e 0x1f4439189d306da) (w 0x2d43598a190daa 0x2d63e6800b0fa6 0x3c205ec5350379 0x87c074c34f0392)))) (q (q (q (w 0x1bac37988bf130a 0xe043ea80a90ae2 0x2c3e9872b13a6 0x3b63e880430fae) (w 0x107c1b280b100bd 0xfe410b40b1883a 0x45430e80f30272 0x54c047823b0c82)) (q (w 0x1cdc16c89630312 0xd141b789010c8a 0x1bac4618299025e 0x1bd42ec834704ee) (w 0xbf400c88090066 0x1cdc55480a6811f 0x804049807c81e3 0x131431e86610a36))) (q (q (w 0x9ac2b082bf0a4a 0x6a4078812f0682 0x25d432287370346 0x240437989850de2) (w 0xcc37588c30532 0xc4c18a827705fa 0x9fc153407d811e 0xc6c0de408f830e)) (q (w 0x3c60d1892e8127 0x186208ac07d0fc1 0x2fc072412f834e 0x25d45cc40e582ee) (w 0x7143e185790de2 0xcb44e088070a5e 0x4e600c8809085e 0x5a40dc84c10d81))))) (q (q (q (q (w 0x152c00781390586 0xa14196842f1382 0x452073c11501ce 0x22740974115865a) (w 0x6440485750de2 0x4be0e287c30362 0x15c49688f90429 0xb0c0b883d70aae)) (q (w 0x4bc03e87e1050a 0x39c1178339022a 0x456445803281cf 0x29643798343130d) (w 0x13f2097c4050ae2 0x166c09cc6110412 0x52c2c68138829b 0x144417382ee8273))) (q (q (w 0x12fc2a0883f06fe 0x54e28c851b100e 0x1ec40bf80e5014d 0xbec183820d0166) (w 0x13f42118a65014a 0x1cdc25f854106fe 0x261445d807d0fc2 0x2cbc46183d10de6)) (q (w 0x1f4c13a86e9105a 0xd6c378897501ce 0x15cc37588bf0996 0x1f82053c0191012) (w 0x6aa059c07d03ae 0x77420a89130152 0x2cc260808b0012 0x132c0ad80a7100e)))) (q (q (q (w 0x1fdc2b18153165e 0x25d437588bf0e6e 0x15cc374882d0de2 0x1f8407387d304ea) (w 0x2600c880900fa 0x1f84053c4b503ad 0x54c07840b380fa 0x1ba405986dd0012)) (q (w 0x1f4c13a85730fee 0x202403e87e101ce 0xd8a004c80b0032 0x24413740198392) (w 0x2ce08a80088123 0xa1c06b86ff0585 0xa14360883f0982 0x170c56780ca81cb))) (q (q (w 0x24ac40340cb860e 0x2cc02e8285107e 0x1ba4444807d0fc2 0xf2004c0090066) (w 0xce25481ad16d2 0x4dc02ec3070531 0x1f61df84ad007a 0x2c2059c53516f1)) (q (w 0xe9411a40b189fa 0x54440840e78752 0x45601087e481e3 0x16a410d80150c7d) (w 0x133422f83a90312 0x156c25b82ed10c2 0x279c18e801f16c6 0x1c1435b86c912ea)))))))) (q (q (q (q (q (q (q (w 0x3c42cf87030e02 0x1c1200ac0250ade 0x941578137846e 0x56e09b859e82a7) (w 0x10c4fa89e7055e 0x16540128519002a 0x3c423e82d5052a 0x167c07840158ade)) (q (w 0x54a0b4c0250ade 0x940b48137027e 0x5ae09f82ae82a7 0xa720b8c6d5032d) (w 0xd1a00dc01b003a 0x1fd200ec1790642 0xc3c05c8151026a 0x7144ef88cd00ca))) (q (q (w 0x2dc00482850142 0x945a64065858e 0x196142883f00ca 0x5ca025c5b90095) (w 0x5a209ac07300e2 0xf20b4c025026e 0x4a447683b90c2e 0x14c52e84ad0952)) (q (w 0x11944c287030c1e 0x167c383862508c6 0x27443d941298816 0x273454441778f4a) (w 0x111406b886b087e 0x61e0328afd036a 0x54400482d50251 0x2e7427e821908fa)))) (q (q (q (w 0x1940da8025030e 0x2bc22981008253 0x60409482c916be 0x191c2328109026a) (w 0x2e74205859f0e02 0x9457e800902a2 0x124423e8187036a 0x114c0e0410180ca)) (q (w 0x166c17282bc8253 0x113c03d8a310afe 0xa1420f84230146 0xbec50640a380ca) (w 0xc3c0a985190b36 0x6d40a88285057a 0x14640b4413580ca 0x113c09a857f0b2a))) (q (q (w 0x4a402980b902ee 0x940a88187173a 0x5ac0808009036a 0x54a09acafd00ca) (w 0xc244ad80b10a36 0x167c38485d905f6 0x6d401281510252 0x5ac0808afd026a)) (q (w 0x8b44a1413580ca 0x4d42cd82f705e6 0x14c05c80a314ea 0x5ac5ce81010252) (w 0x2bf40da8025030e 0x24032828502a2 0x9544a289cc80a7 0x52c0e8854b07ba))))) (q (q (q (q (w 0x1942dc8af70096 0x124025c053065a 0x14c243820e80a7 0x10b2025c0650096) (w 0x44a029c40b0f12 0x77430d812b00ba 0x118c04a815906b2 0x634326864708ca)) (q (w 0x25a438187010c62 0x9d445b804f0582 0x1962ff80c880bb 0x11b443b84b700a5) (w 0x9d419887f90012 0xf043fa85b9016e 0x945a6804b0086 0xc0406740958662))) (q (q (w 0x218416083a50316 0x2c744e484b705da 0x193436485d906de 0x25a438187010e12) (w 0x2540a8831d116e 0x1cbc3fc802504ea 0x24198804b0086 0x2af42fc4095816e)) (q (w 0x1ecc3d584b70a36 0x29c02940a3804a 0x2420580a30186 0x10c13a83310092) (w 0x28e04a813f0096 0x1fac147851b0665 0x4fc4f380a31002 0xcc401280950026)))) (q (q (q (w 0xc9412182ea8147 0x50418e836f163a 0x21f440087af10c2 0x12dc3d940b784ea) (w 0x2dc20581450c3e 0x1b24447864d0012 0x2c6438485d90e02 0x167c381865704ea)) (q (w 0x54419880250092 0x2de02580430b72 0x25409f80130146 0x12b4202818e8147) (w 0x33416640c98952 0x28c0ad41018dc2 0x4040a88331004a 0xf0404a80a30096))) (q (q (w 0x4a40cf81568203 0x1bc03889170516 0x13c42eb81b107e6 0x28c04a804b0086) (w 0x4dc0a88331004a 0x9d430f84b50452 0x545ce80b70816 0x28c04a804308fa)) (q (w 0x5442cf87030012 0x12c1988049004a 0x249400840158202 0x102c00a805c80df) (w 0xb542b78151173a 0x94051804b0086 0xcc402480090202 0x1c613a82b4802b)))))) (q (q (q (q (q (w 0x10b42cc80c505f6 0x120400f81451556 0x1adc326888f08fa 0x1bc20586d5064e) (w 0x16e44f38b9d0022 0x4040248009002a 0xcc40258043004a 0xd200ac0a3012a)) (q (w 0xbec18e834504d2 0x28c2cf87090bb2 0x10c2dc8151004a 0x20ac24785950096) (w 0xcc400a8519012a 0x1b40d78520806b 0x12c20d828b0246 0xd400a85190b36))) (q (q (w 0x1be04a8afd088a 0x108403680cd06cd 0x11c0b1406d888a 0x1b4278857d01b6) (w 0x12c222806f0842 0x123c24885970146 0x5401a85190b36 0x102c02e4047812a)) (q (w 0x16e40a88047173a 0x165c012800908fa 0xb542b780490b36 0x28c198804b0086) (w 0x5601a80150a32 0x54068403587ca 0x24cc1fe81c6808f 0xc9425883bf1752)))) (q (q (q (w 0x1c2432b89850bb2 0x5fc45b87030e0e 0x14040fd84fe8097 0x252428d8bc280bb) (w 0x1b436b80c880db 0xbfc23f846680db 0x2560be81e480df 0x1b2051c00b0011)) (q (w 0x16e40f8847d004a 0x16e4082406d802a 0x2904504801500da 0xaac037406d808e) (w 0x1b60b5806c816f 0x1a2064c3171419 0x21c5cd40698c9a 0x32425680f10d76))) (q (q (w 0x15bc3d682fd02fe 0x1b7c27880150042 0x69413540cd80da 0x19b403c81470c9a) (w 0x943fc851904d2 0x2042ca87bf048a 0x32407885b9010e 0x1eb417e817f01be)) (q (w 0x11f43fa84810e5e 0x1b42b786df019a 0x13c400a802104ee 0x12412e804680f3) (w 0x12603c80090016 0xec51d8a6d05c1 0x26140268a871706 0x1c1c297868312ea))))) (q (q (q (q (w 0x24d407a87030e0a 0x840a8821d0482 0x1fa43978b51002a 0xee03687f50092) (w 0x1efc03b81050ff1 0x5401d85b908da 0xee03680490fd2 0xec22c825704bd)) (q (w 0x36201dc06d0092 0x1a43364049845e 0xbf401c80a1048a 0x54010806d04ee) (w 0xda421f40398076 0x10c0a8844906f6 0x16e4468403b8072 0x28bc010403b8076))) (q (q (w 0x13601c8043002a 0x1a6222803b018d 0x943e2851b1291 0x23a407885b90dde) (w 0x193c32489751112 0x10c00a80210ade 0x1a2012c03b0072 0x4c0128299014a)) (q (w 0x267401082fd009a 0x10a2009c0150072 0x2c00980150b72 0x1eb201dc0dd004b) (w 0x5441e6872f0096 0x10c4ce80130076 0x4e00a80210072 0x4c02384570049)))) (q (q (q (w 0xd410282328027 0x4c01c80150b72 0x42012c0470016 0x279c07c847d128e) (w 0x19c44c285b9040a 0x2c0098039004a 0x12dc0fb4011802a 0x81407c87c508fa)) (q (w 0x544ce80210b72 0x1f0420580390e3e 0xe2400580090026 0x10c18882fd0022) (w 0x11c00a80210072 0x103425c89c48023 0x1c242ec8b1d056a 0x6c06488e90e02))) (q (q (w 0x195c4ce82990122 0x8417e864d0622 0x9601c8043002a 0x3f43f582bb022d) (w 0x9ac0ba84550c0e 0x2c74483823d154a 0x21a416585d90e42 0x4447482890e12)) (q (w 0x244052801b0d06 0x68c0d483110532 0x2e417e864d11b2 0x195c58c80210646) (w 0xe40218015133a 0xc443398013004a 0xe402180150042 0x16e44c987f48037))))))) (q (q (q (q (q (q (w 0x1ebc012c0130022 0xdcc1f140358026 0x9ac23f80b70566 0x1c6c01882eb03fa) (w 0x14bc06e846d172a 0xd4158840b07f6 0x99c13285b90052 0x1c8458e8907068a)) (q (w 0x19b435182d91212 0xc44008899d0cc6 0x2c004804305fa 0xe42b7801b01e2) (w 0xa600980150042 0x444ce84f31319 0x2c004840b111e 0x6c42b7801b01e2))) (q (q (w 0xc4401486570ee6 0x5401080390086 0x16e42a2828e8017 0x1fd44988671130a) (w 0x10c18880110f5e 0x15bc00d80f105fa 0x4c00a80210072 0x3c400580250016)) (q (w 0x18c005c56f0036 0x6645ad82c28023 0xa2c0354013850a 0x12e425d8230802b) (w 0x27e41c781848037 0x9600587b48043 0x200a014c00b0ff5 0x2c22d40318016)))) (q (q (q (w 0xe600587f0806b 0xb4201dc00b0fad 0x2c40640438016 0x12e00585ba808f) (w 0x1f1a026c00b0e7d 0x2c16940638016 0x1ae005808280d3 0x2cca036c00b1609)) (q (w 0x2c45a40798016 0x20e0058a4c8103 0x3fa043c00b03fd 0x7344cc400b8016) (w 0x26d2050c56b0982 0x46c138805504a2 0x46c4664055838a 0x31e2398008816f))) (q (q (w 0x15602084f500a9 0x2b3205bc0d3016d 0x1c2c02640c9891e 0x2de16280b6819b) (w 0xb7a000c0010181 0xc002401f803e 0x161d780088007 0x22060c4950011)) (q (w 0x126400440d18762 0x36e243800881b3 0x2206ec1190011 0x11d400440df823e) (w 0x2623c800881eb 0x129207ec45d0765 0x9e400140ff88ba 0x6e2b1801a8007))))) (q (q (q (q (w 0x454041840b05b9 0x252080c0310076 0x25620284b11432 0x248a08bc4810565) (w 0x47e0c28119857e 0x20ac058852b0299 0x324221839f0796 0x5e408f41238656)) (q (w 0x10144718095035a 0x4660988118823f 0xadc0dd824b09c5 0x16744e98371032e) (w 0x1ba439586f112ea 0x28c50c86f50bb2 0x25bc23e8405035a 0x1bcc4c288e302f2))) (q (q (w 0x9940dd41298af2 0x1bc44ba8a59124a 0x22405e41318af2 0x147c28e817d0406) (w 0x45e23f8116817b 0x6b414685331249 0x2140074135880a 0x8bc56c85b70d9e)) (q (w 0x4de28d8046810b 0x57c2a5822f0265 0x29fc08682228267 0x6f209fc6470c8a) (w 0x204c360410f821e 0x506142881701a6 0x22417d801d0379 0x13423e84810b36)))) (q (q (q (w 0x5f40bc8102803b 0x2c7414980ce8207 0xec02682c10006 0x30406f8172828b) (w 0x1b0407284c10142 0x85419c80f481bf 0x5362608ad6828f 0x111c5518151815e)) (q (w 0x1144459415381b6 0x5664e7803a82af 0x26bc4f08aef01e9 0x31c58f800882b7) (w 0x364060800e82bf 0x2160998084801f 0x26ac4268a5b066d 0x306205859f071e))) (q (q (w 0x3662b888871249 0x37410880ad029d 0x143c002805e815b 0x120c07986a8800b) (w 0x13fc0f7850081bb 0x3ce27d8137009a 0x13f420f81490b35 0x165a02fc52d00be)) (q (w 0xaa20a7c5950f3e 0x58e37a85d9163a 0x2aa049c3190125 0x12c2cc40ab8122) (w 0x4860908a5082d3 0x15e4374888905d1 0x168c4958b1282d7 0x10720bbc89302e7)))))) (q (q (q (q (q (w 0x3d20adc15f02b6 0x107a0bcc009135e 0x24d43db415b82b6 0x4a43ed41818f52) (w 0x29d40bc41878e4e 0x84402c80b082f3 0x1440584059841a 0x29d402c81490612)) (q (w 0x2adc0634059883e 0x2db45c687de8163 0x15616280548313 0x2aac1c780170001) (w 0x168c41b88a515a2 0x1bac461840b0302 0x15d4374872b1112 0x20c13b811c8003))) (q (q (w 0x5e0788031022a 0x12c20e8a310b29 0x29d409d40f1806a 0xe44c78046823b) (w 0x8b408e82608277 0xd4025882b029e 0x476078848f09fa 0x452000c0010311)) (q (w 0x404ec039013a 0x123c08e8261014a 0xd4078847d01b6 0x227c17440018022) (w 0x3bc00885a3061e 0x52c000841d01f6 0x2224025807b0846 0x23f2000c5750dd2)))) (q (q (q (w 0x5ac2d1822d050a 0x1ba427e80271112 0x52c09d85750002 0x60258011029e) (w 0x26a40b08149123d 0x12c07c81650b2a 0x5dc09d40278002 0x14bc25f8752806b)) (q (w 0x8ac04e88930b3e 0x13f4248803502ca 0x12c000802708fa 0xb5c01d40018022) (w 0x2acc211402782b2 0x3d4063844714ea 0x28436040358162 0xffc0658482813b))) (q (q (w 0x1a9c019860912ba 0x22dc01081ab0f4e 0x230c45f833d13f2 0x22ec52e89850dd6) (w 0x167c29d84b70de6 0x81c2ba86e91112 0x15d43748889027a 0x3c11c842701be)) (q (w 0x1ba444485a3061e 0xce06d80350aea 0x4019844702a1 0x108c025807a8067) (w 0x372019c0db0066 0x52a03dc4ad077e 0x27403c404b8096 0x1c4204ec5a3061e))))) (q (q (q (q (w 0x6a426840a1870a 0x2aa4211807b06b6 0x12c405080eb014a 0x26140a9802502fe) (w 0x1c0c38386b70c1e 0x4dc0238083013a 0x12c019804d0072 0x406d8035001e)) (q (w 0xea4126400f8022 0x1e9c0bd803c8067 0x286419e88b70442 0x1bac45f813d040e) (w 0x29743748889130a 0xd62ba86f31176 0x13f425682190205 0x39401a409d88fa))) (q (q (w 0x1ba444485a3061e 0x2c6000800f0aea 0x273410a807501fd 0x1d614282f9033a) (w 0xaf416181c500d1 0x168c187841f086a 0xa142ba86e91112 0xe3c4c28a19013a)) (q (w 0x22ec52e86e91112 0xf6c1e485750de6 0x1d453a816d01fe 0xc3c01a86c10162) (w 0x15d437488890b46 0xba201ac00f0002 0x111c2d1830f0282 0xd64498001006a)))) (q (q (q (w 0x7203ac1e10b3d 0x24ec0d48931063e 0x108c1ad8a3109a2 0x11f405080eb014a) (w 0x286425684b114be 0x1adc30789850bb2 0x1d438187070e12 0x4dc01c802502fe)) (q (w 0x3c01a8083008e 0xffc23f83c6803b 0xdbc0a28361074a 0x1c14384864d0bb2) (w 0x1e445b82750e06 0x20414340798076 0x34c1f880ff0026 0x1e43608a25102e))) (q (q (w 0x20c00e80e1088e 0xd401c8137008e 0x1ba007c00f0002 0x68c149401387be) (w 0x12c007401d8356 0x2acc0af400f8022 0xd606d8aa31436 0xd449a84dd0f51)) (q (w 0x3c2ba86e91112 0x2ebc3ed40798002 0x15d437a85d900f2 0x1e6000800f006a) (w 0xc0c46c81a900f5 0x19b4338864d130a 0x4540bf82fd1516 0xd403c8025009a))))))))) (q (q (q (q (q (q (q (w 0x12b201ac00f0002 0xf408180798902 0x167c110833d0a76 0x74c3f14081871e) (w 0x24d450c87270102 0x1bcc45f8889130a 0x2a542ba86eb0dd2 0x1f6a040c00f006a)) (q (w 0x20600780810eee 0x234055872100c9 0x13c32b813f0bb2 0x2a3438187010e12) (w 0xbf43a4803b004e 0x92013c115062e 0x45454689ff016e 0xd40408427004e))) (q (q (w 0x6008800f0002 0x51a007c0db02d1 0x55c2118a7500a2 0x3c415830b06ca) (w 0x5a2007c04b01b6 0x1ea01ac1571056 0x24f40074051860a 0x1ba4444816b050a)) (q (w 0x196000804b0aea 0x110c5538179083d 0x36c025803500ca 0xea409640658002) (w 0x4f420580c1000e 0xa8c20588a50096 0x191c16a80010702 0x167c125872b0dd6)))) (q (q (q (w 0x15d437488890b46 0x1c1ab812c80f7 0x22940d5867f109a 0x191c20589d302ba) (w 0x1e125872b1112 0x191c56d80330259 0x1f419f82968067 0x159c1498b250346)) (q (w 0x1b04260808b0066 0x88429d81bd0356 0x1c399880113f2 0x222437588c305aa) (w 0x15d437989850dd2 0x167c03d804b0496 0x15d437488890b46 0x1e03280010702))) (q (q (w 0xbc40ce80d710f5 0x20ac17482850d82 0xd402c40338192 0xc3c29780330272) (w 0x20ac22185a30b3e 0x224c00080070192 0x24c458e8050800f 0xec142800f061e)) (q (w 0xd401282b902fe 0x2614018804d01b6 0x3e38485d90e0e 0x1344e982490919) (w 0x2b744478381008e 0x1c0c018800f0816 0x102c30f827b00ea 0x1d43818031001e))))) (q (q (q (q (w 0x4b429d84fe8067 0xea41d38086806b 0xcc18f8321006a 0x102c56e861f04f6) (w 0x1c0432386c9001e 0x11c04180750e06 0xc416a8001026e 0x1b02007c04b000e)) (q (w 0x2e443d403392fe 0x1c019803b009e 0x1e0088001001e 0x22240b981d30e91) (w 0x3e2ba80070dd2 0x2940b3839502b1 0x107c068824f04aa 0x36c0ad800901ea))) (q (q (w 0x26228811505fa 0x12e403881d30075 0x5c48d813f0222 0x191403681090012) (w 0x1c0c38080250c9a 0xc44ff8935141a 0xc5c13b804d0002 0x3c003811505fa)) (q (w 0x1c0c326810a8013 0x36c20f80a50b46 0x3c0038115062e 0x5e00080090886) (w 0x18c0128183004d 0x19342ec82e31516 0x5c2d187030e12 0x45418b8009084e)))) (q (q (q (w 0x440038001001e 0x65c0aa80bc8003 0x2864471812906e2 0xa7c3f740078146) (w 0x102c06680070f9a 0x26051883713a6 0x6c40e788b90169 0xdb40048057073e)) (q (w 0x2962007c0a313a6 0xbec1a1859b0a32 0x25bc471816308fa 0x3c3f587d11432) (w 0x1bc44ba80a3163a 0x2614374872b105a 0x15cc37a85d90de6 0x5f403c400f819a))) (q (q (w 0x5c1988008802f 0x1cac37889750146 0x15cc37989850dd2 0xa4c09584688013) (w 0x212c2af83df0c2e 0xd0408f803d019e 0xc640018481067e 0xf4407082750636)) (q (w 0x28644b7840511c6 0x243f5828f0fa2 0xb5405180cd001e 0x25d432388c3117e) (w 0x1bac37989850de2 0x2600080370ae6 0x11a40ec80070491 0x274c41b801715b6)))))) (q (q (q (q (q (w 0xb0c0e283970816 0x22c10a88f90212 0x6d4360832d0982 0x28c01b8009050a) (w 0x261437889750c8e 0x1bac374872b0de6 0x1a004c0010ae6 0x20dc4e986f112ea)) (q (w 0x261400b86e90e56 0x1e05185730de6 0x257a007c5251239 0x4dc041861f02e2) (w 0x28641988a87009a 0x9e13a80a30816 0x21c049823f0231 0x3141b8828103b6))) (q (q (w 0x244c41b842b1556 0x187c56e89750bb2 0x1ad435d8657111e 0xec13a80270d66) (w 0x28c018840b009a 0x23e403582c2804f 0x11c2608077042a 0xa140da86c1065a)) (q (w 0x2401c8037004e 0x68c17a40098002 0x24fc5108b2f0826 0x2924400885f1036) (w 0x20b437889750dd6 0x9d439985750dd2 0x1ba413a80ec804f 0x29c40d40338aea)))) (q (q (q (w 0xce051840b0066 0x22c084824908d1 0xa141968945042a 0xe0456d80330146) (w 0x102c21586eb0c8e 0x1cac41b81d90172 0xcc405185750dd2 0xce0008009006e)) (q (w 0xd620981a3012d 0x198449f8a210032 0x22fc52488011572 0x1e4152404b8e66) (w 0x12c0d1810304f6 0x24fc05481c90166 0x1b244008ab910be 0x230c45f83d10e66))) (q (q (w 0x41c20181028097 0x12a027c4ad0952 0x25d44c280330662 0x15d437586f10de6) (w 0xe0400082d50146 0x77c4ac40338012 0xb0c03181b1034e 0xcb410a88f907b2)) (q (w 0x9d42b6803b0982 0x2a025c04704e6 0x79c4d680af0286 0x104228839d00e6) (w 0xdb4031802509ea 0x257c55f80b90186 0xc4205803b00a6 0x18cc30c400b8146))))) (q (q (q (q (w 0x1a40d3845112ee 0x28041ec81b100d6 0x130410a88f90586 0x2c14286c1065a) (w 0xcc402380830096 0xcc0008009006e 0x262c24082a48013 0x1e9c00783d10b4a)) (q (w 0x9ec3e687d50322 0x22fc2b2827504f2 0x261437586c91186 0x4d2005c5730de6) (w 0x22ac0078bc50a36 0x1bc44ba86eb117e 0x3342b986f3130a 0x3c25b8bc4801f))) (q (q (w 0x3e2b986f3130a 0x2884141803506c5 0x1eac2d2893f055a 0x28c005800f0fde) (w 0x1bcc4c286eb05aa 0x4d2005c0cd0ae6 0x1f343ea81911432 0xd6c4aa820a801f)) (q (w 0x11f45518a1b014a 0x10144b788e31432 0x1bcc4c286f10c6e 0x1bac4618275164a) (w 0xd6c50d40338ae6 0x1fbc02785a508fa 0x3c13a8b250066 0x2c223807f0472)))) (q (q (q (w 0x230c45580090146 0x261437889750dd6 0x406685730de6 0xa14042400b8662) (w 0x4004800b001f 0x704247825a8017 0x17c14581208067 0xd6064882b0886)) (q (w 0x48c1cf80150865 0xcac41583cb006a 0x2400580158192 0xbc220400b8002) (w 0x70c26f84d90726 0x248c13181e903e6 0x68425886b512ea 0xbe0bf8405099a))) (q (q (w 0x2124017874f0d89 0x10c0bf83350a5e 0x18c2028045004a 0x3e007803900ee) (w 0x3c223814d0065 0x11c04181370012 0x12c2005c00b0002 0xcc4005400f8206)) (q (w 0x260008009002a 0x2e2d280a901d1 0x72c07140158fde 0x2a43908026805f) (w 0x17643ef88010fa2 0x1c2013c5750dea 0x25340628a7f05fa 0x12e441b87e30faa))))))) (q (q (q (q (q (q (w 0x9c205881b055a 0x21fc374872b0c8e 0x26742ba86eb1186 0x9e00080090146) (w 0x1f1405d84f51029 0x1f8c13b82e31036 0x261400380150016 0x1bac461887f0de6)) (q (w 0x28c4e9836d0816 0x42ba86e90e56 0x72003c0270012 0xbf433080990152) (w 0x292440089010e42 0x1bd42ec87df16da 0x15d437588c310fe 0x2400080a3000e))) (q (q (w 0x2e4006802e800f 0x28c4e9883706da 0x1c2005c11b0982 0x2c7449889630222) (w 0x1f8c3ea822705fa 0x191433082ad0972 0x230c43f86f50bb2 0x1c2006c5750dd6)) (q (w 0x5617e8b1d1262 0x76c33b811f0031 0x169428d81a30166 0x1044209893f0152) (w 0x1f5411380148033 0x1bc44ba80190fc6 0x1bd42ec86f3130a 0x104c37588c310fe)))) (q (q (q (w 0x15d44ce800d0822 0x400380490146 0x8f40c940078012 0x91c0898468801b) (w 0x274c00b89130702 0x28c3ef87cb030e 0x1cac416864709f6 0x187437989850dd2)) (q (w 0x12e40668adb04a6 0x562ba86eb0cc2 0xa6415582831591 0x5400ec2fd0402) (w 0xa8412c85fd0c86 0x191406684fb0146 0x230c59286f3130a 0x1bac33084b915b6))) (q (q (w 0xfac07e40158aea 0x17443a9851700b6 0x12fc2a080a30336 0x22c00a4027907e) (w 0x24000899d004e 0x11fc0974015800e 0xbe183803d057e 0x4c4095801301b1)) (q (w 0xbc09382990eb6 0x21fc32387cb0fb6 0x7437588c3164a 0x94c2fe86430c3a) (w 0x198425c82a104b2 0x1bcc4c2864515b6 0x1bac4618b2510fe 0x35455140138ae6))))) (q (q (q (q (w 0x7543d4401d8ef6 0x2674009402f8fb6 0x9c045809f10f6 0x28c2ce80150ada) (w 0x2400084bf09f6 0x68c0064013800e 0xbf448082e3134a 0x3643f87df0fa2)) (q (w 0x804230895d1591 0xa4c0ed863f0bfa 0xbf4480884b0346 0x3443d801d005e) (w 0x26142ec887f164a 0x1bd44618645105a 0x15cc37586e90de6 0x102c209899d09f6))) (q (q (w 0x27c04d80a30822 0x4009883f004e 0x1c0e980070012 0x3623f8a90800f) (w 0x1c420180671211 0xbf420884610556 0x198408681110622 0xc4403688c3009a)) (q (w 0xbf405182770076 0x40038009022a 0xe8c2fb40138c8a 0xaac28b847f0806) (w 0x12e43ad84c70a82 0x7d400984b50106 0xec188806d05b2 0x6a432280a3009a)))) (q (q (q (w 0xbf446182970346 0x1c004811504ee 0x43c23440138002 0x3cc073801f0a66) (w 0x560238137009a 0x4444b1832f00dd 0x11c53f804d002a 0x18429a805c802b)) (q (w 0x13409b8047002a 0x28c018840b14fe 0x1240e98083002b 0xa5c0d481a30026) (w 0x230c32286470d92 0x45417e8277117e 0x4e00080070012 0xc408080910329))) (q (q (w 0x45401d8311009a 0x76015801c805f 0xa5c05281a3005e 0x45417e82770532) (w 0x7c0de402b80c6 0x17403685330222 0x192442186cb0cbe 0x4dc023802b0c9e)) (q (w 0xec18882fd009a 0x7e1328267022a 0x102c16e80f70155 0x68c00e803b0062) (w 0x9dc14c8297014a 0x281200ec02500c6 0x7d428887530b1a 0x197c03682d90212)))))) (q (q (q (q (q (w 0x150425f801d0c92 0x94132801f020a 0x24c41a28b1d02ea 0xec1888389120e) (w 0x195417e82770146 0x4c33587210d2a 0x1c0008009022a 0xe42998094803b)) (q (w 0x9413580550ab2 0x1344988345163a 0x12ba00fc047026e 0x15641a08533022e) (w 0x154012402b8ac2 0x101413580390606 0xac00f4025809a 0x940238137009a))) (q (q (w 0x6a417180630e42 0x7e13b82fd052e 0x7a012c313158d 0xbf401280a303a6) (w 0xbac0d9401f822a 0x102c53f804d002a 0x11c09b80a30062 0x99c0fc8224802b)) (q (w 0x4dc02380150352 0x74c365884305fa 0x193c324865f0c4e 0x740248025003e) (w 0x1c8436986b105fa 0x2408a80130cd6 0x22a00ac0070002 0xe244d28193004e)))) (q (q (q (w 0xbf4012804d0076 0x12ec25c816f022a 0x19ac00a84b50106 0x2400380130caa) (w 0x58400240018002 0x1e3cd87f8800b 0x263df88a70c31 0x1a009c37b13a9)) (q (w 0xa2003c0110002 0x1e00380158002 0x143d6830b0159 0x47c23e817502fe) (w 0x14dc397894707ee 0x16297837f0a72 0x100c09280210ced 0x1544007401d8dda))) (q (q (w 0x229c1e8801d0a4a 0x143f481eb0f7e 0x26143ee88b70f9e 0x24d445f88c312ea) (w 0x15c437586f10de6 0x14dc297872f097e 0x6c400440058a72 0x440028006801f)) (q (w 0x1e0078012800b 0x442cf80010009 0x64a002c0151126 0x941c482db0222) (w 0xbf418889a504fa 0x6a4182897a801f 0x1fe414f87ce8023 0x25d44c280188027))))) (q (q (q (q (w 0x4c2ba86f10de6 0x28c000872f0ff2 0x3400d4013800a 0x131c1c6400d802e) (w 0x9d44aa88e5007e 0xc3c345808a8033 0xa842f080190122 0x2c9401e80cf03aa)) (q (w 0xb4003401984ea 0x18dc50c8018800f 0x261437588c30de2 0x15d4374882d0de6) (w 0x12ca00cc7e916a2 0x2d4400c817d0902 0x1bc444e8849000e 0x2c9400687f50a82))) (q (q (w 0x261437588c304ea 0x15d4374872b0de6 0x3c3ee40078146 0x198456d84b9000e) (w 0x20b437586450146 0x15d437a85d90dd2 0x1e06687cf04ea 0x7d40c281b70bdd)) (q (w 0x3628c8511020e 0x68c33c81d503d9 0x2da403780cf0006 0x10442b1846108be) (w 0x34047400f8022 0x24c00181a3017e 0xf404481db0522 0x41c5488011105a)))) (q (q (q (w 0x104c2b38563001e 0x1c3e780170822 0x3340518541097e 0x191c46188bf0dd2) (w 0x15d437989850dd6 0xe00280010026 0xdc011800b0429 0x21419681c50fea)) (q (w 0x24fc13987dd114e 0x1fe425b82ad16e6 0x71400440078e56 0x8bc4e040098362) (w 0xdb44e987f50266 0x28c003800900ae 0x1ba439586f1113a 0x1e00080050aea))) (w 0x1c2ce804904d9 0x5400080050006 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h32 h42 h44 h47 h48 h50 h52 h56 h58 h59 h61 h64 h90 h97 h105 h114 h115 h122 h123 h125 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u51 := (R u115 Z2594 115)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108301 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4127,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1027 u5 5),(R u56 Z2023 56),Z3415⟩,⟨(R u7 (R u6 Z319 6) 7),(R u57 Z1232 57),(R u48 Z2333 48),Z3651⟩,⟨Z576,(R u32 Z1484 32),(R Z2722 u61 61),Z3882⟩,⟨(R (R Z789 u96 96) u112 112),Z1799,Z3098,Z3985⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u6 Z1074 6),(R (R Z2167 u105 105) u122 122),Z3460⟩,⟨(R u65 Z411 65),Z1336,Z2427,Z3735⟩,⟨(R Z627 u69 69),(R u32 Z1544 32),(R u50 Z2759 50),Z3906⟩,⟨Z845,Z1851,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4013⟩⟩,⟨⟨Z187,(R u7 Z1120 7),(R (R Z2222 u105 105) u123 123),Z3522⟩,⟨Z481,(R Z1373 u123 123),(R u121 (R u115 Z2529 115) 121),Z3778⟩,⟨(R u70 Z668 70),(R u32 Z1595 32),(R u115 Z2843 115),Z3934⟩,⟨Z929,(R u6 Z1923 6),Z3319,Z4038⟩⟩,⟨⟨(R u7 Z295 7),Z1158,Z2283,Z3591⟩,⟨Z527,Z1455,(R u115 Z2632 115),Z3837⟩,⟨(R u71 Z714 71),(R u50 Z1705 50),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z3957 u42 42)⟩,⟨Z985,(R u7 Z1977 7),Z3353,Z4081⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4137,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1039,(R (R Z2062 u112 112) u120 120),Z3425⟩,⟨(R u71 (R u70 Z345 70) 71),(R u121 Z1258 121),Z2362,Z3663⟩,⟨Z580,(R u126 Z1516 126),Z2730,Z3886⟩,⟨(R u1 Z798 1),(R (R Z1823 u44 44) u52 52),(R (R Z3102 u122 122) u123 123),Z3991⟩⟩,⟨⟨Z88,(R u70 Z1089 70),Z2185,Z3498⟩,⟨(R u26 Z433 26),(R (R Z1345 u28 28) u59 59),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3746⟩,⟨(R u6 Z635 6),Z1571,(R u126 Z2787 126),Z3912⟩,⟨(R u50 (R u26 Z863 26) 50),Z1869,(R (R (R Z3237 u47 47) u59 59) u61 61),Z4018⟩⟩,⟨⟨(R u6 Z258 6),(R u7 Z1129 7),Z2257,Z3563⟩,⟨Z496,Z1411,(R u50 Z2560 50),Z3803⟩,⟨(R u70 Z676 70),(R (R u32 Z1611 32) u64 64),Z2847,Z3941⟩,⟨(R u115 Z937 115),(R u70 Z1935 70),Z3323,Z4047⟩⟩,⟨⟨(R u71 Z303 71),(R u56 (R u32 Z1181 32) 56),(R (R Z2302 u47 47) u61 61),Z3614⟩,⟨(R (R Z552 u28 28) u44 44),Z1460,(R (R u115 Z2642 115) u123 123),Z3858⟩,⟨(R u71 Z723 71),(R (R Z1743 u97 97) u114 114),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3961⟩,⟨Z998,(R u71 Z1993 71),Z3375,(R Z4102 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4166,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1048,(R u57 Z2081 57),Z3436⟩,⟨(R u1 Z376 1),(R u26 Z1274 26),(R u126 Z2374 126),Z3706⟩,⟨Z599,(R u32 Z1535 32),(R Z2748 u125 125),Z3898⟩,⟨(R u65 Z824 65),Z1828,(R u126 Z3200 126),Z3995⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u70 Z1097 70),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3508⟩,⟨Z454,Z1351,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3759⟩,⟨(R u6 Z647 6),Z1576,(R u56 Z2808 56),(R Z3918 u42 42)⟩,⟨Z898,Z1892,(R (R Z3258 u123 123) u125 125),Z4023⟩⟩,⟨⟨(R u70 Z273 70),(R u71 Z1144 71),Z2264,Z3569⟩,⟨Z507,(R (R Z1424 u90 90) u96 96),(R (R u50 Z2566 50) u58 58),Z3826⟩,⟨Z686,(R u1 Z1647 1),(R u56 Z2862 56),Z3945⟩,⟨Z951,(R u70 Z1944 70),Z3331,Z4067⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1215 u96 96) u120 120),Z2317,Z3618⟩,⟨Z560,(R Z1476 u125 125),(R u115 Z2681 115),Z3862⟩,⟨(R u71 Z730 71),Z1751,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3973⟩,⟨Z1002,(R u71 Z2002 71),Z3382,Z4110⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1057,Z2156,Z3443⟩,⟨(R u65 Z399 65),(R (R (R u26 Z1292 26) u28 28) u58 58),Z2421,Z3721⟩,⟨Z616,(R u32 Z1539 32),Z2753,Z3902⟩,⟨(R u65 Z834 65),Z1847,(R u126 (R (R Z3207 u122 122) u125 125) 126),Z4005⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1110,Z2214,Z3514⟩,⟨Z474,Z1365,(R u57 (R u50 Z2496 50) 57),Z3763⟩,⟨(R u6 Z653 6),(R Z1584 u96 96),(R u56 Z2815 56),Z3922⟩,⟨(R Z921 u51 51),(R u6 Z1909 6),(R u126 Z3291 126),Z4033⟩⟩,⟨⟨(R u70 Z277 70),(R u71 Z1152 71),(R Z2271 u112 112),Z3577⟩,⟨Z519,(R Z1450 u61 61),(R u115 Z2624 115),Z3830⟩,⟨(R u7 Z697 7),(R u1 Z1659 1),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3951⟩,⟨(R (R Z975 u28 28) u52 52),Z1952,Z3339,Z4076⟩⟩,⟨⟨Z315,(R u57 (R u26 Z1225 26) 57),(R (R Z2327 u105 105) u125 125),Z3635⟩,⟨Z568,(R Z1480 u125 125),(R (R Z2699 u114 114) u120 120),Z3868⟩,⟨(R u48 (R u32 Z749 32) 48),(R u115 Z1778 115),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3979⟩,⟨Z1013,(R u56 Z2014 56),Z3388,(R Z4118 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4129,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1032,(R u56 (R u48 Z2025 48) 56),Z3417⟩,⟨(R u71 (R u70 Z342 70) 71),(R u57 Z1234 57),(R (R Z2354 u42 42) u62 62),Z3654⟩,⟨Z577,(R u26 Z1487 26),(R Z2724 u61 61),Z3883⟩,⟨(R (R Z790 u96 96) u112 112),Z1803,(R (R Z3099 u122 122) u123 123),Z3986⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u6 Z1076 6),(R (R Z2168 u105 105) u122 122),Z3462⟩,⟨(R Z417 u105 105),Z1339,(R Z2430 u112 112),Z3737⟩,⟨(R Z628 u69 69),Z1547,(R u50 Z2760 50),Z3909⟩,⟨(R u50 (R u26 Z854 26) 50),Z1852,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z4014⟩⟩,⟨⟨Z188,(R u7 Z1122 7),Z2251,Z3524⟩,⟨Z484,(R Z1374 u123 123),(R u121 Z2532 121),Z3780⟩,⟨(R u70 Z670 70),(R u32 Z1601 32),(R u115 Z2844 115),Z3937⟩,⟨(R u115 Z931 115),(R u6 Z1924 6),Z3320,Z4039⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1163,(R (R Z2297 u47 47) u61 61),Z3593⟩,⟨Z528,Z1456,(R u115 Z2636 115),Z3839⟩,⟨(R u71 Z717 71),(R Z1715 u42 42),(R u57 Z2926 57),(R Z3958 u42 42)⟩,⟨Z986,(R Z1979 u47 47),Z3355,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4139,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1041,(R u57 Z2076 57),Z3432⟩,⟨Z368,(R u121 Z1260 121),(R u126 Z2363 126),Z3672⟩,⟨Z581,(R u126 Z1517 126),Z2733,Z3895⟩,⟨(R u1 Z804 1),(R (R Z1824 u44 44) u52 52),(R Z3103 u123 123),Z3992⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u70 Z1091 70),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3500⟩,⟨(R Z443 u42 42),(R (R Z1346 u28 28) u59 59),(R u48 (R (R Z2457 u44 44) u47 47) 48),Z3749⟩,⟨(R u6 Z638 6),Z1572,(R u126 Z2788 126),Z3915⟩,⟨(R (R Z895 u90 90) u114 114),(R Z1875 u5 5),Z3245,Z4020⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u7 Z1130 7),Z2258,Z3564⟩,⟨Z500,Z1421,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3806⟩,⟨(R u70 Z677 70),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u115 Z2849 115),Z3942⟩,⟨(R u115 Z939 115),(R u70 Z1938 70),Z3325,Z4063⟩⟩,⟨⟨(R u71 Z308 71),Z1190,Z2304,Z3615⟩,⟨(R (R Z553 u28 28) u44 44),Z1465,(R (R u115 Z2644 115) u123 123),Z3859⟩,⟨(R u71 Z726 71),(R (R Z1744 u97 97) u114 114),(R u121 Z2943 121),Z3962⟩,⟨Z999,(R u71 Z1997 71),Z3376,Z4103⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1051 u69 69),(R u57 Z2083 57),Z3437⟩,⟨(R u1 Z377 1),(R u26 Z1277 26),(R Z2377 u112 112),Z3716⟩,⟨(R Z601 u5 5),(R u32 Z1536 32),(R Z2750 u125 125),Z3899⟩,⟨(R u65 Z826 65),Z1833,(R u126 Z3204 126),Z3996⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u70 Z1100 70),Z2201,Z3509⟩,⟨Z460,Z1353,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3760⟩,⟨(R u6 Z648 6),Z1578,(R u56 Z2809 56),Z3919⟩,⟨Z900,(R (R Z1900 u69 69) u97 97),(R (R Z3259 u123 123) u125 125),Z4027⟩⟩,⟨⟨(R u70 Z274 70),(R u71 Z1146 71),Z2265,Z3572⟩,⟨Z510,(R (R Z1427 u90 90) u96 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3827⟩,⟨(R u7 Z688 7),(R u1 Z1649 1),(R u56 Z2863 56),Z3946⟩,⟨Z952,(R u70 Z1949 70),Z3333,Z4068⟩⟩,⟨⟨(R u71 Z312 71),Z1216,(R (R Z2323 u105 105) u125 125),Z3619⟩,⟨Z561,(R Z1477 u125 125),(R u115 Z2682 115),Z3863⟩,⟨(R u71 Z732 71),Z1757,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3974⟩,⟨Z1003,(R u71 Z2003 71),Z3384,Z4112⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u6 Z1060 6),Z2161,Z3445⟩,⟨(R u65 Z402 65),(R (R (R u26 Z1293 26) u28 28) u58 58),Z2422,Z3722⟩,⟨Z618,(R u32 Z1540 32),(R u56 (R u50 Z2754 50) 56),Z3903⟩,⟨(R u65 Z835 65),Z1848,(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4006⟩⟩,⟨⟨Z141,(R u7 Z1113 7),(R (R Z2217 u105 105) u123 123),Z3515⟩,⟨Z477,(R Z1370 u123 123),(R u57 (R u50 Z2497 50) 57),Z3764⟩,⟨Z656,(R Z1585 u96 96),Z2820,Z3929⟩,⟨(R Z923 u51 51),(R u6 Z1912 6),(R (R (R Z3315 u96 96) u112 112) u120 120),Z4034⟩⟩,⟨⟨(R u70 Z278 70),(R u71 Z1153 71),(R Z2274 u112 112),Z3578⟩,⟨Z521,(R Z1451 u61 61),(R u115 Z2626 115),Z3831⟩,⟨(R u7 Z700 7),Z1693,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3952⟩,⟨(R (R Z976 u28 28) u52 52),Z1958,Z3341,Z4078⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 (R u26 Z1226 26) 57),(R (R Z2328 u105 105) u125 125),Z3641⟩,⟨Z569,Z1481,Z2700,Z3875⟩,⟨(R u48 Z752 48),(R u115 Z1780 115),Z3095,Z3980⟩,⟨Z1019,(R u48 Z2016 48),Z3390,(R Z4120 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4131,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1034,(R u56 (R u48 Z2028 48) 56),Z3420⟩,⟨(R u71 (R u70 Z343 70) 71),(R u121 Z1255 121),Z2360,Z3656⟩,⟨Z578,(R u32 (R u26 Z1492 26) 32),(R Z2725 u61 61),Z3884⟩,⟨Z792,Z1812,(R (R Z3100 u122 122) u123 123),Z3987⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1079,(R Z2169 u122 122),Z3477⟩,⟨Z421,(R Z1343 u28 28),(R Z2432 u112 112),Z3739⟩,⟨(R Z631 u69 69),Z1553,(R u56 (R u50 Z2765 50) 56),Z3910⟩,⟨(R u26 Z856 26),Z1860,(R (R (R Z3235 u47 47) u61 61) u64 64),Z4015⟩⟩,⟨⟨Z189,(R u7 Z1124 7),Z2252,Z3531⟩,⟨Z490,Z1409,(R u50 Z2548 50),Z3782⟩,⟨(R u70 Z673 70),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u115 Z2845 115),Z3938⟩,⟨(R u115 Z933 115),(R u6 Z1925 6),Z3321,Z4043⟩⟩,⟨⟨(R u71 Z301 71),(R u56 (R u32 Z1172 32) 56),(R (R Z2299 u47 47) u61 61),Z3611⟩,⟨(R (R Z550 u28 28) u44 44),Z1457,(R u115 Z2639 115),Z3840⟩,⟨(R u71 Z720 71),Z1730,(R u57 Z2927 57),Z3959⟩,⟨Z995,(R u71 Z1988 71),Z3372,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4159,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1043,(R u57 Z2078 57),Z3433⟩,⟨(R u1 Z370 1),(R u121 Z1261 121),(R u126 Z2365 126),Z3675⟩,⟨Z590,(R (R Z1528 u90 90) u96 96),Z2745,Z3896⟩,⟨(R u1 Z808 1),(R (R Z1825 u44 44) u52 52),(R u126 Z3198 126),(R Z3993 u42 42)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u70 Z1093 70),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3501⟩,⟨Z448,Z1349,(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3756⟩,⟨(R u6 Z642 6),Z1573,(R (R Z2802 u114 114) u120 120),Z3916⟩,⟨(R (R Z896 u90 90) u114 114),Z1880,Z3247,(R Z4021 u42 42)⟩⟩,⟨⟨(R u70 Z271 70),Z1132,Z2259,Z3566⟩,⟨Z503,(R (R Z1422 u90 90) u96 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3823⟩,⟨(R u70 Z679 70),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u115 Z2850 115),Z3943⟩,⟨(R u115 Z942 115),(R u70 Z1940 70),Z3327,Z4065⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1213 u96 96) u120 120),Z2306,Z3616⟩,⟨Z556,Z1466,(R (R u115 Z2645 115) u123 123),Z3860⟩,⟨(R u71 Z727 71),Z1746,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z3969⟩,⟨Z1000,(R u71 Z1999 71),Z3378,Z4104⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z1053 u69 69),(R Z2086 u42 42),Z3439⟩,⟨(R u1 Z379 1),(R u26 Z1286 26),Z2419,Z3718⟩,⟨(R Z602 u5 5),(R u32 Z1537 32),(R Z2751 u125 125),Z3900⟩,⟨(R u65 Z830 65),Z1839,(R u126 (R (R Z3205 u122 122) u125 125) 126),Z3997⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u70 Z1103 70),Z2203,Z3510⟩,⟨(R Z468 u90 90),Z1359,Z2488,Z3761⟩,⟨(R u6 Z650 6),Z1579,(R u56 Z2810 56),Z3920⟩,⟨Z903,(R (R Z1901 u69 69) u97 97),(R (R Z3260 u123 123) u125 125),Z4029⟩⟩,⟨⟨(R u70 Z275 70),(R u71 Z1148 71),Z2269,Z3574⟩,⟨Z513,Z1428,(R u115 Z2621 115),Z3828⟩,⟨(R u7 Z691 7),(R u1 Z1650 1),(R u56 Z2869 56),Z3949⟩,⟨(R Z972 u28 28),(R u70 Z1950 70),Z3335,Z4072⟩⟩,⟨⟨(R u71 Z313 71),(R u57 (R u26 Z1220 26) 57),(R (R Z2325 u105 105) u125 125),Z3620⟩,⟨Z562,(R Z1478 u125 125),(R u115 Z2683 115),Z3864⟩,⟨Z739,(R Z1769 u51 51),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3977⟩,⟨Z1004,(R u71 Z2004 71),Z3385,(R Z4113 u42 42)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u6 Z1063 6),(R (R Z2164 u105 105) u122 122),Z3446⟩,⟨(R u65 Z405 65),(R (R (R u26 Z1295 26) u28 28) u58 58),Z2424,Z3724⟩,⟨Z622,(R u32 Z1541 32),(R u56 Z2756 56),Z3904⟩,⟨(R u65 Z837 65),Z1849,Z3211,Z4009⟩⟩,⟨⟨Z161,(R u7 Z1116 7),(R (R Z2219 u105 105) u123 123),Z3517⟩,⟨Z478,(R Z1371 u123 123),(R u57 Z2505 57),Z3775⟩,⟨(R u70 Z664 70),(R u32 Z1589 32),Z2821,Z3930⟩,⟨(R Z924 u51 51),(R u6 Z1918 6),Z3317,Z4036⟩⟩,⟨⟨(R u70 Z279 70),(R u71 Z1155 71),Z2276,Z3579⟩,⟨Z522,(R Z1453 u61 61),(R u115 Z2627 115),Z3833⟩,⟨(R u7 Z703 7),(R u50 Z1696 50),(R (R u56 Z2883 56) u64 64),Z3955⟩,⟨(R (R Z977 u28 28) u52 52),(R u7 Z1971 7),Z3351,(R Z4079 u42 42)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z1229 57),Z2329,Z3642⟩,⟨Z574,(R u32 (R u26 Z1482 26) 32),Z2703,Z3880⟩,⟨(R u48 (R u32 Z755 32) 48),(R u115 Z1789 115),Z3096,Z3981⟩,⟨Z1022,(R u56 (R u48 Z2019 48) 56),Z3412,(R Z4122 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4135,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1035,(R (R Z2061 u112 112) u120 120),Z3424⟩,⟨(R u71 (R u70 Z344 70) 71),(R u121 Z1257 121),(R u126 Z2361 126),Z3658⟩,⟨Z579,(R u32 (R u26 Z1493 26) 32),(R Z2726 u61 61),Z3885⟩,⟨(R u1 Z795 1),(R (R Z1820 u44 44) u52 52),(R (R Z3101 u122 122) u123 123),Z3988⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u70 Z1086 70),Z2170,Z3483⟩,⟨(R u26 Z424 26),(R (R Z1344 u28 28) u59 59),(R Z2433 u112 112),Z3742⟩,⟨Z633,Z1560,(R u56 (R u50 Z2766 50) 56),Z3911⟩,⟨(R u50 (R u26 Z860 26) 50),Z1866,(R (R (R Z3236 u47 47) u59 59) u64 64),Z4017⟩⟩,⟨⟨Z190,(R u7 Z1127 7),Z2253,Z3539⟩,⟨Z493,Z1410,(R u50 Z2551 50),Z3783⟩,⟨(R u70 Z674 70),(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2846,Z3940⟩,⟨Z935,Z1926,Z3322,Z4045⟩⟩,⟨⟨(R u71 Z302 71),(R u56 (R u32 Z1178 32) 56),(R (R Z2300 u47 47) u61 61),Z3613⟩,⟨(R (R Z551 u28 28) u44 44),Z1459,(R (R u115 Z2641 115) u123 123),Z3854⟩,⟨(R u71 Z721 71),(R (R Z1742 u97 97) u114 114),(R u57 Z2928 57),Z3960⟩,⟨Z996,(R u71 Z1991 71),Z3373,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4161,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1045,(R u57 Z2080 57),Z3434⟩,⟨(R u1 Z373 1),(R Z1263 u90 90),(R u126 Z2372 126),Z3683⟩,⟨Z596,Z1534,(R Z2747 u125 125),Z3897⟩,⟨Z814,Z1827,(R u126 Z3199 126),(R Z3994 u42 42)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u70 Z1095 70),(R (R Z2194 u44 44) u59 59),Z3505⟩,⟨Z451,Z1350,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3758⟩,⟨(R u6 Z644 6),Z1575,Z2806,(R Z3917 u42 42)⟩,⟨(R (R Z897 u90 90) u114 114),Z1886,Z3257,Z4022⟩⟩,⟨⟨(R u70 Z272 70),(R u71 Z1139 71),Z2263,Z3568⟩,⟨Z504,(R (R Z1423 u90 90) u96 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3825⟩,⟨Z682,(R u1 Z1644 1),(R Z2856 u120 120),Z3944⟩,⟨Z945,(R u70 Z1941 70),Z3328,(R Z4066 u42 42)⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1214 u96 96) u120 120),Z2311,Z3617⟩,⟨Z557,Z1468,(R (R u115 Z2646 115) u123 123),Z3861⟩,⟨(R u71 Z729 71),Z1748,Z3052,Z3970⟩,⟨Z1001,(R u71 Z2000 71),Z3380,Z4108⟩⟩⟩,⟨⟨⟨Z35,(R Z1055 u69 69),Z2154,Z3441⟩,⟨(R u65 Z396 65),(R (R (R u26 Z1291 26) u28 28) u58 58),Z2420,Z3719⟩,⟨Z613,(R u32 Z1538 32),(R Z2752 u125 125),Z3901⟩,⟨(R u65 Z832 65),Z1840,(R u126 (R (R Z3206 u122 122) u125 125) 126),Z3998⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1105,Z2205,Z3512⟩,⟨(R Z473 u90 90),Z1360,(R u57 (R u50 Z2493 50) 57),Z3762⟩,⟨(R u6 Z651 6),(R Z1581 u96 96),(R u56 Z2814 56),Z3921⟩,⟨Z909,Z1905,(R (R Z3263 u123 123) u125 125),Z4031⟩⟩,⟨⟨(R u70 Z276 70),(R u71 Z1150 71),(R Z2270 u112 112),Z3575⟩,⟨Z516,Z1431,(R u115 Z2623 115),Z3829⟩,⟨(R u7 Z694 7),(R u1 Z1653 1),(R u56 Z2875 56),Z3950⟩,⟨(R (R Z973 u28 28) u52 52),(R u70 Z1951 70),Z3337,Z4074⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 (R u26 Z1223 26) 57),(R Z2326 u125 125),Z3632⟩,⟨Z563,(R Z1479 u125 125),Z2693,Z3866⟩,⟨(R u32 Z745 32),Z1777,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3978⟩,⟨Z1009,Z2011,Z3386,(R Z4114 u42 42)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u6 Z1069 6),(R (R Z2166 u105 105) u122 122),Z3456⟩,⟨(R u65 Z408 65),Z1322,Z2425,Z3733⟩,⟨Z625,(R u32 Z1543 32),(R u56 Z2757 56),Z3905⟩,⟨Z840,Z1850,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z4010⟩⟩,⟨⟨Z162,(R u7 Z1118 7),(R (R Z2220 u105 105) u123 123),Z3521⟩,⟨Z480,(R Z1372 u123 123),(R u121 (R u115 Z2525 115) 121),Z3776⟩,⟨(R u70 Z667 70),(R u32 Z1590 32),(R Z2832 u51 51),Z3933⟩,⟨(R u115 Z928 115),(R u6 Z1920 6),Z3318,(R Z4037 u42 42)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u71 Z1156 71),Z2281,Z3589⟩,⟨Z526,(R Z1454 u61 61),(R u115 Z2630 115),Z3835⟩,⟨(R Z709 u47 47),(R u50 Z1699 50),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3956⟩,⟨Z979,(R u7 Z1974 7),Z3352,Z4080⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z1231 57),(R u48 Z2331 48),Z3645⟩,⟨Z575,(R u32 Z1483 32),(R Z2721 u61 61),Z3881⟩,⟨(R u48 (R u32 Z758 32) 48),(R Z1794 u97 97),Z3097,Z3982⟩,⟨(R Z1025 u5 5),(R u48 Z2022 48),Z3413,Z4123⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
