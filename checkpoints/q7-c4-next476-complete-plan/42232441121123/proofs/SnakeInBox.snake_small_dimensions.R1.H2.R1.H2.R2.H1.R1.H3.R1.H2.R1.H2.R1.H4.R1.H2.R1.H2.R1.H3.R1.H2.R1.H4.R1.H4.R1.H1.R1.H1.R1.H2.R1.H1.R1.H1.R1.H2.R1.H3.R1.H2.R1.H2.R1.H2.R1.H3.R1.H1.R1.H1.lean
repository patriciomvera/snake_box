import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2108574 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 10200743953) (lf 286739) (lf 286739)) (lf 128105521225897) (lf 15906611405) (lf 15839494332)) (node (node (lf 139273) (lf 128657222615126) (lf 139273) (lf 139273)) (lf 3288703017) (lf 136354006220952) (lf 3244315)) (node (lf 1261025489527668744) (lf 499757) (lf 6644342821) (lf 3375445)) (node (lf 12819095703) (lf 56630687883331) (lf 892973) (lf 3539321))) (node (node (node (lf 1105927) (lf 15704342545) (lf 1105927) (lf 1105927)) (lf 129205167055019) (lf 16040714443) (lf 140203706269886)) (node (lf 10403111059) (lf 1499191) (lf 999920078253867210) (lf 3260715)) (node (lf 10404368998033204142098) (lf 69823216705583) (lf 128108608643239) (lf 3318163)) (node (lf 6644129827) (lf 1477220814650114056) (lf 69826438291535) (lf 1187973))) (node (node (node (lf 7379382255801213173892) (lf 100066832859176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906218155) (lf 14698602707) (lf 3514795)) (node (lf 83572884127876) (lf 136901614297241) (lf 122610245099727) (lf 3391803)) (node (lf 2214830101) (lf 4094042145) (lf 136355080093864) (lf 3424615)) (node (lf 30239724216359) (lf 1663051) (lf 7315529777) (lf 15436128358))) (node (node (node (lf 253969) (lf 139650191573046) (lf 253969) (lf 253969)) (lf 7449600047) (lf 122610110881991) (lf 3293455)) (node (lf 118207768879251) (lf 103916399648923) (lf 23622975520) (lf 3227975)) (node (lf 14832607389) (lf 5167947843) (lf 131407411962059) (lf 3482023)) (node (lf 1035927981531652230) (lf 5167996997) (lf 3080313) (lf 12482723847)))) (node (node (node (node (lf 1204357) (lf 12214255633) (lf 1204357) (lf 1204357)) (lf 8560118005452542083208) (lf 5436465223) (lf 25636626494)) (node (node (lf 1187977) (lf 128657491050586) (lf 1187977) (lf 1187977)) (lf 797232803100295312) (lf 1558296054712582170) (lf 3391779)) (node (lf 119309428007063) (lf 103916332482716) (lf 195719646969892) (lf 3490133)) (node (lf 1318945) (lf 98531217821735768159698950) (lf 1957999) (lf 3359103))) (node (node (node (lf 581639) (lf 17046683665) (lf 581639) (lf 581639)) (lf 1417261) (lf 8781650092566125297862) (lf 3187075)) (node (lf 14161240211) (lf 105015777091763) (lf 999919527894007962) (lf 3391797)) (node (lf 102814874558611) (lf 105015911309471) (lf 131407143526599) (lf 3473761)) (node (lf 2751766563) (lf 119311039013063) (lf 131407411994831) (lf 11275378728))) (node (node (node (lf 630801) (lf 119858042454056) (lf 630801) (lf 630801)) (lf 12684992677) (lf 22817767492) (lf 3211529)) (node (lf 30238247673875) (lf 136351858475160) (lf 140202699612319) (lf 3375425)) (node (lf 6241361941) (lf 175926021586976) (lf 61030076801099) (lf 3359083)) (node (lf 56628003266595) (lf 58829979607107) (lf 202317522141232) (lf 16644087928))) (node (node (node (lf 9961593105864873607174) (lf 126456320278586) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040468655) (lf 122609976533143) (lf 3162391)) (node (lf 100615985488019) (lf 105015911211163) (lf 876643) (lf 3408201)) (node (lf 2214846487) (lf 598085) (lf 1071986469458690250) (lf 3391859)) (node (lf 26940786663433) (lf 6241755205) (lf 136904835801273) (lf 14362001415)))) (node (node (node (node (lf 73733) (lf 13422362641) (lf 73733) (lf 73733)) (lf 58827831877675) (lf 7449731143) (lf 141304358887647)) (node (node (lf 1204243) (lf 136354877866086) (lf 1204243) (lf 1204243)) (lf 12550824083) (lf 122610379350219) (lf 3309863)) (node (lf 7969822190145161576584) (lf 4228341791) (lf 61029808136231) (lf 3424599)) (node (lf 270361) (lf 127008023109831) (lf 7449960495) (lf 3473791))) (node (node (node (lf 1630343) (lf 102264782405656) (lf 1630343) (lf 1630343)) (lf 7315267629) (lf 5436448841) (lf 3252619)) (node (lf 1677893651) (lf 105015642742935) (lf 6241869853) (lf 3522869)) (node (lf 120407194820755) (lf 140200551833775) (lf 1044962122311188646) (lf 3375461)) (node (lf 3020234789) (lf 128107668906181) (lf 140203773452495) (lf 12483338298))) (node (node (node (lf 1679505) (lf 139649252048936) (lf 1679505) (lf 1679505)) (lf 3288719403) (lf 1761367) (lf 3244301)) (node (lf 47832447000599) (lf 11584834534455803985946) (lf 1004422578034032798) (lf 3506497)) (node (lf 10537361557) (lf 6644342851) (lf 13355938164705535279146) (lf 3506539)) (node (lf 88859811084653856798556166) (lf 120410416455883) (lf 1859763) (lf 1105937))) (node (node (node (lf 1302663) (lf 117661166649416) (lf 1302663) (lf 1302663)) (lf 12819226791) (lf 999917878962077846) (lf 3375385)) (node (lf 7895918115861830975622) (lf 846779546229620890) (lf 6913024067) (lf 3539273)) (node (lf 10551816850933027127318) (lf 1630279) (lf 1071985919098699946) (lf 3539315)) (node (lf 1333091880732491784) (lf 14027432139) (lf 136904768684216) (lf 15435874311)))) (node (node (node (node (lf 1122437) (lf 14630469649) (lf 1122437) (lf 1122437)) (lf 10994736881380318609451) (lf 14966989007) (lf 140754603065566)) (node (node (lf 1234000593027235859) (lf 139654620758136) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 20670021652) (lf 121510733373595) (lf 3457321)) (node (lf 50031738724379) (lf 8523341879) (lf 1612345298024710182) (lf 3359067)) (node (lf 2617548835) (lf 1646665) (lf 8523735119) (lf 1089543))) (node (node (node (lf 79791760533807327459983364) (lf 126454038577176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 90673421238059478307651620) (lf 114912858317001) (lf 3350935)) (node (lf 1946361877) (lf 855785096552431766) (lf 761885) (lf 3473719)) (node (lf 981871590655615122) (lf 1144019320927797406) (lf 136904835915945) (lf 3506533)) (node (lf 11544076420) (lf 8560226109437932765320) (lf 1144045712428351662) (lf 14362386518))) (node (node (node (lf 1417373) (lf 119858981978166) (lf 1417373) (lf 1417373)) (lf 3154468903) (lf 188022327394326) (lf 3162383)) (node (lf 47832447049751) (lf 105016045559987) (lf 6241787937) (lf 3424579)) (node (lf 12684894365) (lf 11880144576919061954627) (lf 131407546245323) (lf 3375473)) (node (lf 127005875314855) (lf 119860593524939) (lf 3080313) (lf 11274616839))) (node (node (node (lf 1695903) (lf 136352864600136) (lf 1695903) (lf 1695903)) (lf 1450033) (lf 136903762043033) (lf 3490073)) (node (lf 18143619768341) (lf 4094124077) (lf 15772475619) (lf 3260747)) (node (lf 14966595743) (lf 56630151028807) (lf 7315742765) (lf 3424633)) (node (lf 128104447402121) (lf 14027432133) (lf 17248788669) (lf 16643981319))))) (node (node (node (node (node (lf 548883) (lf 10201735192) (lf 548883) (lf 548883)) (lf 128104984289417) (lf 8707854109071898132676) (lf 2089087)) (node (node (lf 270353) (lf 136353804124246) (lf 270353) (lf 270353)) (lf 401453) (lf 136354006106264) (lf 3277083)) (node (lf 119307817394327) (lf 499741) (lf 7315431461) (lf 3391829)) (node (lf 14966579351) (lf 56630687948871) (lf 15906726093) (lf 3187075))) (node (node (node (lf 73735) (lf 15704662122) (lf 73735) (lf 73735)) (lf 102266259734699) (lf 14966972615) (lf 17249067257)) (node (lf 12013723795) (lf 170428463505446) (lf 999920078253867162) (lf 3309867)) (node (lf 10404369013426501156891) (lf 69823216705567) (lf 131407277777095) (lf 3375457)) (node (lf 10699552938607316860963) (lf 1477224663142154248) (lf 69826438291503) (lf 10200743941))) (node (node (node (lf 7379454313395251101828) (lf 102265856147496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686309) (lf 14430134419) (lf 3547567)) (node (lf 85771907383428) (lf 136901614182553) (lf 140202699612375) (lf 3440955)) (node (lf 4093911069) (lf 175926021685296) (lf 128108541313192) (lf 3457383)) (node (lf 56628003282983) (lf 43435877294147) (lf 202317522370640) (lf 15704342533))) (node (node (node (lf 385041) (lf 109963645616186) (lf 385041) (lf 385041)) (lf 11879702699) (lf 122610110881943) (lf 3326223)) (node (lf 100615985504407) (lf 103916399583387) (lf 193520221159456) (lf 3293511)) (node (lf 8117414157133615939732) (lf 5167947843) (lf 131407411962027) (lf 3506545)) (node (lf 1384489) (lf 5436448837) (lf 141303956185305) (lf 12483354682)))) (node (node (node (node (lf 1204359) (lf 12215001142) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 7449747535) (lf 210015244632126)) (node (node (lf 1319057) (lf 136354072559706) (lf 1319057) (lf 1319057)) (lf 97318457409680) (lf 190221686366234) (lf 3522851)) (node (lf 6789122479188201341064) (lf 1564735) (lf 195720318058532) (lf 3539285)) (node (lf 2214846489) (lf 118211393167559) (lf 7449960551) (lf 3383707))) (node (node (node (lf 1122439) (lf 17046839422) (lf 1122439) (lf 1122439)) (lf 3288703019) (lf 1712209) (lf 3195139)) (node (lf 7748434236364146507923) (lf 105015777091751) (lf 1810525) (lf 3424565)) (node (lf 120407060603027) (lf 140200551866551) (lf 131407143297191) (lf 3490145)) (node (lf 3020202019) (lf 128107668906183) (lf 131407411994799) (lf 12214255621))) (node (node (node (lf 9887797121271134814212) (lf 126455112319016) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906349229) (lf 22817767444) (lf 3227913)) (node (lf 47830433718291) (lf 136351858360472) (lf 140202699579599) (lf 3408193)) (node (lf 6241624093) (lf 175925887369248) (lf 13355938164705535475786) (lf 3391851)) (node (lf 56628540137507) (lf 12175256455500821782594) (lf 202317387923504) (lf 17046683653))) (node (node (node (lf 1302673) (lf 128655343566906) (lf 1302673) (lf 1302673)) (lf 11745452199) (lf 999917878962176198) (lf 3211543)) (node (lf 118209782145171) (lf 855787295844221098) (lf 811075) (lf 3424585)) (node (lf 2080595991) (lf 630853) (lf 1071986469458690218) (lf 3424627)) (node (lf 1333091880732508196) (lf 7315497029) (lf 140754200363224) (lf 14362402902)))) (node (node (node (node (lf 172037) (lf 13422960712) (lf 172037) (lf 172037)) (lf 58827831861283) (lf 12322920481182758551622) (lf 141304358887615)) (node (node (lf 1543675923) (lf 139653412798566) (lf 1543675923) (lf 1543675923)) (lf 102266796662930) (lf 122610379350171) (lf 3375401)) (node (lf 7969822190145161560200) (lf 8523341883) (lf 1612349146651181126) (lf 3473751)) (node (lf 88521290514576) (lf 963883583378350214) (lf 8523735143) (lf 3506559))) (node (node (node (lf 1122313) (lf 109961363914776) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 5436448841) (lf 3260675)) (node (lf 1946329107) (lf 855785096552530086) (lf 6241869901) (lf 3359031)) (node (lf 120409073901723) (lf 140200551833759) (lf 1071984270166769830) (lf 3391845)) (node (lf 3020234789) (lf 119310502109321) (lf 140203773452463) (lf 13422362629))) (node (node (node (lf 1286277) (lf 102266795671606) (lf 1286277) (lf 1286277)) (lf 3288719399) (lf 22951944262) (lf 3260685)) (node (lf 30238650327059) (lf 1414164371881812010) (lf 1144036915530088606) (lf 3522881)) (node (lf 12684861595) (lf 5033746499) (lf 13355929156955920744490) (lf 3539307)) (node (lf 88859811120685952352403462) (lf 129206509478091) (lf 1728691) (lf 1187975))) (node (node (node (lf 1433735) (lf 119860189937736) (lf 1433735) (lf 1433735)) (lf 16040452263) (lf 999917328870719638) (lf 3408153)) (node (lf 7896026205551489900678) (lf 855786745484361882) (lf 6913024035) (lf 3162443)) (node (lf 10805829787) (lf 47833655337027) (lf 1941613) (lf 3252619)) (node (lf 101716168335525) (lf 13758980293) (lf 1153058409375531192) (lf 15436144742)))) (node (node (node (node (lf 1220741) (lf 14630920282) (lf 1220741) (lf 1220741)) (lf 102816082665643) (lf 16040730831) (lf 140754603065534)) (node (lf 10134659219) (lf 20669825044) (lf 122610245066907) (lf 3506473)) (node (lf 50031738740763) (lf 8523341871) (lf 1612349146650951718) (lf 3391835)) (node (lf 2885984291) (lf 44535120453701) (lf 8523735087) (lf 1106053))) (node (node (node (lf 79791760605864921497911300) (lf 128653061865496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879686315) (lf 114912791199888) (lf 3416479)) (node (lf 204821) (lf 855784546461073558) (lf 14832853197) (lf 3506487)) (node (lf 1286173) (lf 4228358193) (lf 128108608430249) (lf 3539301)) (node (lf 1368103) (lf 8560262138234951729288) (lf 7449976913) (lf 14630469637))) (node (node (node (lf 1679517) (lf 126456051843126) (lf 1679517) (lf 1679517)) (lf 7449468971) (lf 188022327394326) (lf 3211535)) (node (lf 84022336846697872777953286) (lf 105016045559979) (lf 23623073872) (lf 3490115)) (node (lf 14832378013) (lf 1613893) (lf 131407546245291) (lf 3408241)) (node (lf 127005875364007) (lf 128656686547147) (lf 3080313) (lf 11275395112))) (node (node (node (lf 1695919) (lf 139651399532616) (lf 1695919) (lf 1695919)) (lf 3288719401) (lf 136903761928345) (lf 3522841)) (node (lf 1261025489527685140) (lf 4094124061) (lf 15705358563) (lf 3342667)) (node (lf 10671579287) (lf 56630687899719) (lf 7315742797) (lf 3449251)) (node (lf 101716168319113) (lf 14832771277) (lf 17181802716) (lf 16644104312))))) (node (node (node (node (node (lf 548899) (lf 11274616849) (lf 548899) (lf 548899)) (lf 6789194545579406164104) (lf 1695823) (lf 25636626542)) (node (node (lf 401425) (lf 139652339056726) (lf 401425) (lf 401425)) (lf 401449) (lf 1794139) (lf 3490077)) (node (lf 101715094462601) (lf 12685107373) (lf 195720318304324) (lf 3424597)) (node (lf 14966841503) (lf 98530627489893313900199942) (lf 15906726061) (lf 3219847))) (node (node (node (lf 188423) (lf 16643981329) (lf 188423) (lf 188423)) (lf 128654538801323) (lf 16040714439) (lf 17249059064)) (node (lf 14161207443) (lf 170428463505430) (lf 999920078253801626) (lf 3440941)) (node (lf 102815008792731) (lf 69823216672799) (lf 131407277777063) (lf 3408225)) (node (lf 1351717) (lf 1477224663142137864) (lf 110621361574202983892762670) (lf 10201636888))) (node (node (node (lf 237585) (lf 109962437656616) (lf 237585) (lf 237585)) (lf 12685025453) (lf 14698569875) (lf 3383707)) (node (lf 85772108734596) (lf 101717040758936) (lf 122610245099679) (lf 3522875)) (node (lf 6241394717) (lf 175926021685280) (lf 136355079848104) (lf 3506535)) (node (lf 56628540153895) (lf 58829979623499) (lf 202317522370608) (lf 15704563818))) (node (node (node (lf 647185) (lf 117660227125306) (lf 647185) (lf 647185)) (lf 11879702695) (lf 119311441649815) (lf 3391763)) (node (lf 118208171548823) (lf 105015911276715) (lf 1859683) (lf 3342663)) (node (lf 1302559) (lf 565315) (lf 131407411765419) (lf 3539313)) (node (lf 26940786663461) (lf 6241787981) (lf 141303956185273) (lf 13422362631)))) (node (node (node (node (lf 9798992004) (lf 12482723857) (lf 9798992004) (lf 9798992004)) (lf 8560118009301034107016) (lf 5302214727) (lf 210015244632126)) (node (node (lf 1450129) (lf 139652607492186) (lf 1450129) (lf 1450129)) (lf 12550856883) (lf 190221619118106) (lf 3162407)) (node (lf 7969714099905612644488) (lf 4228341815) (lf 1892455) (lf 3359063)) (node (lf 270367) (lf 127007486189767) (lf 8523735147) (lf 3408255))) (node (node (node (lf 1237127) (lf 92369177608216) (lf 1237127) (lf 1237127)) (lf 3020251173) (lf 5436465225) (lf 3219847)) (node (lf 1220629) (lf 105015777091735) (lf 761947) (lf 3473717)) (node (lf 120409073885339) (lf 140200551866543) (lf 1071984270166999238) (lf 3514795)) (node (lf 3020202019) (lf 119310502125705) (lf 140203773485263) (lf 12214902838))) (node (node (node (lf 1286289) (lf 128654135607336) (lf 1286289) (lf 1286289)) (lf 8707709976289488486564) (lf 22817570836) (lf 3178765)) (node (lf 30238650343447) (lf 1531963) (lf 140202699579551) (lf 3440961)) (node (lf 85837127663781805736280084) (lf 4765294659) (lf 13355938164705535475754) (lf 3441003)) (node (lf 56628540203047) (lf 12175328513094859710530) (lf 3031138) (lf 17046741118))) (node (node (node (lf 1433745) (lf 136351925076026) (lf 1433745) (lf 1433745)) (lf 12819226795) (lf 999917878962176150) (lf 3227927)) (node (lf 118209782210711) (lf 855787295844221082) (lf 811043) (lf 3457353)) (node (lf 4228112411) (lf 13423386756) (lf 1071986469458493610) (lf 3473779)) (node (lf 1333088032240467976) (lf 7315628109) (lf 140754200363192) (lf 14630469639)))) (node (node (node (node (lf 303109) (lf 14362001425) (lf 303109) (lf 303109)) (lf 10994520702001000833058) (lf 14027448523) (lf 141304358756543)) (node (node (lf 1812111379) (lf 136355146301546) (lf 1812111379) (lf 1812111379)) (lf 4093943829) (lf 121510733439179) (lf 3408169)) (node (lf 1269787) (lf 4228309039) (lf 1612349146651181094) (lf 3490135)) (node (lf 88521290481808) (lf 1035941177416278150) (lf 7449927759) (lf 3539327))) (node (node (node (lf 40134926082057) (lf 117657945423896) (lf 40134926082057) (lf 40134926082057)) (lf 7315234853) (lf 663629) (lf 3293443)) (node (lf 172051) (lf 855785096552530070) (lf 6241869853) (lf 3408183)) (node (lf 120409073868947) (lf 860289795624386718) (lf 1071983720075411622) (lf 3424613)) (node (lf 335909) (lf 8560262142083443769540) (lf 1076488969238724782) (lf 13422862408))) (node (node (node (lf 1417349) (lf 109963377180726) (lf 1417349) (lf 1417349)) (lf 4228259887) (lf 22951944214) (lf 3293453)) (node (lf 47830836371475) (lf 1414164371881811994) (lf 1144036915530023070) (lf 3547567)) (node (lf 14832345243) (lf 6644359235) (lf 13355938164155175485482) (lf 3285391)) (node (lf 100617059377319) (lf 129207314784459) (lf 15168323762) (lf 10200743943))) (node (node (node (lf 1695879) (lf 126457259802696) (lf 1695879) (lf 1695879)) (lf 16040583343) (lf 136903762043081) (lf 3424537)) (node (lf 7896026205551422750854) (lf 1548349) (lf 7181459523) (lf 3195211)) (node (lf 10805829783) (lf 56629748359235) (lf 893035) (lf 3375481)) (node (lf 101716168335497) (lf 14832738507) (lf 17248919773) (lf 15704342535)))) (node (node (node (node (lf 1351813) (lf 15435874321) (lf 1351813) (lf 1351813)) (lf 129204361732267) (lf 13893198023) (lf 140754602934462)) (node (lf 10403094675) (lf 169328817504276) (lf 122610245001371) (lf 3522857)) (node (lf 50031738707987) (lf 8523341855) (lf 131407277777123) (lf 3440987)) (node (lf 2886000675) (lf 1477224663142154308) (lf 69826438324327) (lf 1187845))) (node (node (node (lf 110512261243017) (lf 136349643374616) (lf 110512261243017) (lf 110512261243017)) (lf 11611234469) (lf 114912791167120) (lf 3449251)) (node (lf 237589) (lf 101717107875993) (lf 14832853149) (lf 3522871)) (node (lf 1946378261) (lf 4228358177) (lf 136904835670185) (lf 3359079)) (node (lf 30239321546787) (lf 8560262142083443769480) (lf 7449976881) (lf 14630821978))) (node (node (node (lf 1679533) (lf 128655075131446) (lf 1679533) (lf 1679533)) (lf 4228243495) (lf 122610110882003) (lf 3244303)) (node (lf 84023517438318590189256710) (lf 105016045559963) (lf 23623073824) (lf 3162439)) (node (lf 12684861589) (lf 4899512387) (lf 130307900334283) (lf 3441009)) (node (lf 819750800968704134) (lf 1679437) (lf 3080313) (lf 12214255623))) (node (node (node (lf 927837191354318982) (lf 119861129461846) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719401) (lf 136354006221000) (lf 3162395)) (node (lf 1261021641035644936) (lf 4094124077) (lf 7315677253) (lf 3391821)) (node (lf 12819095707) (lf 47834057990211) (lf 7315742765) (lf 3473785)) (node (lf 128105521160357) (lf 14832738501) (lf 17181802684) (lf 17046683655))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11275477032) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560081976655523119240) (lf 5436465227) (lf 210015244632126)) (node (node (lf 663569) (lf 126458467762266) (lf 663569) (lf 663569)) (lf 97318524526761) (lf 190221686366282) (lf 3440927)) (node (lf 119307280507017) (lf 12685107357) (lf 195720318304292) (lf 3473749)) (node (lf 8191210140627843104918) (lf 98531217785703672605851654) (lf 130307833036972) (lf 3416479))) (node (node (node (lf 319495) (lf 16644186232) (lf 319495) (lf 319495)) (lf 128655344107691) (lf 16040845519) (lf 3162371)) (node (lf 12013756563) (lf 170427993604118) (lf 990912328639266970) (lf 3375413)) (node (lf 120407194837147) (lf 105015911309487) (lf 128108608413863) (lf 3440993)) (node (lf 2751766563) (lf 128106595147973) (lf 140203773485287) (lf 11274616837))) (node (node (node (lf 368657) (lf 117659019165736) (lf 368657) (lf 368657)) (lf 15906250925) (lf 6241689621) (lf 3178761)) (node (lf 1237015) (lf 136351858475176) (lf 140202699612367) (lf 3350935)) (node (lf 4093878293) (lf 1441185969645944864) (lf 1925227) (lf 3539303)) (node (lf 30239724199971) (lf 58829979639883) (lf 1657385143260282928) (lf 16643981317))) (node (node (node (lf 647215) (lf 119859250413626) (lf 647215) (lf 647215)) (lf 12819243183) (lf 122609976631447) (lf 3490067)) (node (lf 118209782161559) (lf 105015911276699) (lf 843875) (lf 3375433)) (node (lf 2214846491) (lf 5167980613) (lf 129207851638955) (lf 3359091)) (node (lf 22542605918217) (lf 7315529805) (lf 141303956054201) (lf 13422878792)))) (node (node (node (node (lf 1089541) (lf 12483436602) (lf 1089541) (lf 1089541)) (lf 1400875) (lf 7449731147) (lf 210015244632126)) (node (node (lf 1712273) (lf 128658296356966) (lf 1712273) (lf 1712273)) (lf 12282388627) (lf 122610379350227) (lf 3211559)) (node (lf 7969822186296669536392) (lf 4228341807) (lf 56631493189671) (lf 3408215)) (node (lf 270365) (lf 127008023060679) (lf 7449960527) (lf 3441023))) (node (node (node (lf 1368199) (lf 100065759117336) (lf 1368199) (lf 1368199)) (lf 3288703013) (lf 663631) (lf 3227907)) (node (lf 1677893651) (lf 105015642841239) (lf 6241869901) (lf 3506485)) (node (lf 102815008776339) (lf 140200551866527) (lf 1071984270166999206) (lf 3539297)) (node (lf 303139) (lf 128106595147913) (lf 140203773485231) (lf 12482723845))) (node (node (node (lf 1417361) (lf 136350717116456) (lf 1417361) (lf 1417361)) (lf 1433647) (lf 186923151294484) (lf 3195149)) (node (lf 47830836387863) (lf 34638576050203) (lf 1144036915530088654) (lf 3473729)) (node (lf 10805813403) (lf 5033730115) (lf 109411845445267746617638954) (lf 3457387)) (node (lf 88858040197222780681601030) (lf 12175328519692063703115) (lf 1859795) (lf 1187847))) (node (node (node (lf 1695889) (lf 139650460008506) (lf 1695889) (lf 1695889)) (lf 16040452267) (lf 972895731106496662) (lf 3277079)) (node (lf 6715326495144419672198) (lf 855787295844155546) (lf 7181492323) (lf 3490121)) (node (lf 4228112407) (lf 13691822212) (lf 1062978719843958954) (lf 3506547)) (node (lf 1333091880732508168) (lf 100344827939109294114947140) (lf 140754200232120) (lf 14630838362)))) (node (node (node (node (lf 565253) (lf 14362484822) (lf 565253) (lf 565253)) (lf 10994736874783114616866) (lf 14027448519) (lf 140203773386943)) (node (node (lf 1812127763) (lf 139653681234026) (lf 1812127763) (lf 1812127763)) (lf 20670021668) (lf 121510733439131) (lf 3424553)) (node (lf 50029725442067) (lf 4228309023) (lf 13208364209366475784230) (lf 3539287)) (node (lf 88521156264080) (lf 1035945575865442438) (lf 7449927727) (lf 1105925))) (node (node (node (lf 79790579942186610048679940) (lf 119856968712216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315365933) (lf 663625) (lf 3326211)) (node (lf 1946361877) (lf 828762948696850582) (lf 761933) (lf 3424567)) (node (lf 837756402579759250) (lf 1144019321196232862) (lf 136904835915977) (lf 3457381)) (node (lf 368677) (lf 7969930299079227113608) (lf 1144045712696787118) (lf 14362001413))) (node (node (node (lf 1679493) (lf 117659958689846) (lf 1679493) (lf 1679493)) (lf 7449485359) (lf 188022327394326) (lf 3326221)) (node (lf 47832446984211) (lf 1414164371814563866) (lf 1144036915261587614) (lf 3391811)) (node (lf 10805813397) (lf 6644392003) (lf 131407546245347) (lf 3342703)) (node (lf 127005338443943) (lf 129207314800843) (lf 2039929) (lf 10201653272))) (node (node (node (lf 1433759) (lf 128656283091016) (lf 1433759) (lf 1433759)) (lf 8781505959783715651750) (lf 119311441666201) (lf 3473689)) (node (lf 1253401) (lf 499771) (lf 7181459491) (lf 3244363)) (node (lf 12819112095) (lf 47834058006599) (lf 7315742797) (lf 3408249)) (node (lf 128105521160359) (lf 15906480331) (lf 17248919741) (lf 15704580202)))) (node (node (node (node (lf 1613957) (lf 15436226662) (lf 1613957) (lf 1613957)) (lf 129205167038635) (lf 14966972619) (lf 1153061708313116862)) (node (lf 14161191059) (lf 169328817504276) (lf 120410684874907) (lf 3162411)) (node (lf 10404224882845128286226) (lf 69823216705591) (lf 128108608643271) (lf 3490139)) (node (lf 6644097059) (lf 12101424440460528091144) (lf 61030076833839) (lf 1089553))) (node (node (node (lf 6198790635083801870468) (lf 139648178307096) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12684992683) (lf 114912656949392) (lf 3482023)) (node (lf 86321931657363) (lf 136901614297257) (lf 121510666272924) (lf 3359035)) (node (lf 4093878299) (lf 4228259873) (lf 136355080093896) (lf 3408231)) (node (lf 56627600613411) (lf 8560262142083443753096) (lf 7449747505) (lf 15435874309))) (node (node (node (lf 918828892453732484) (lf 136351656640566) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449468967) (lf 119311441748119) (lf 3260687)) (node (lf 100615582834835) (lf 103916399648939) (lf 193520221159456) (lf 3211591)) (node (lf 14832345237) (lf 4899512387) (lf 130307900334251) (lf 3457393)) (node (lf 1035923583082487942) (lf 5436448843) (lf 3080313) (lf 12214919222))) (node (node (node (lf 1187857) (lf 126458199326806) (lf 1187857) (lf 1187857)) (lf 401455) (lf 119311374549144) (lf 3195163)) (node (lf 1261025489527685128) (lf 4094124061) (lf 7315677221) (lf 3440975)) (node (lf 14966579355) (lf 56630151012419) (lf 893005) (lf 3506553)) (node (lf 101716705222793) (lf 15906480325) (lf 17181671612) (lf 17046757502))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226e09b800900bd 0x11ba44ec1d90a61 0x1e2c3ba489f81ce 0x22862e685db0ece) (w 0x196a451c65b00d1 0x1c034862b0f0a 0x229e0e581cd114b 0x2272454c38f08d5)) (q (w 0x131c250489d8ba2 0x160c02f48ab87ae 0x1dd42ec48ad8b0a 0x1c34458c645115f) (w 0x1aca45ac4531167 0x1e0c32648b78f16 0x22ee02586271173 0x189c00348bd800e))) (q (q (w 0x22fe31480b50c4f 0x193a460c58b0a29 0x196c461c04b0c5a 0x2316311861c8cb7) (w 0x22b2463c2910019 0x12ec02f48c9860e 0x2336222800c9197 0x22ee00381b71175)) (q (w 0x1752467c6450e01 0x1aa414c48d189f2 0x233c38648d38c76 0x235e0e282a291ab) (w 0x1cda46cc0d10549 0x237628288db8c7e 0xa6a46fc1350945 0x133431048e1815a)))) (q (q (q (w 0x1d843a148e3865e 0x229a473c6b911cb 0x1dda474c0d901ae 0x23b639988eb8f0e) (w 0x128a10dc21b05dd 0x17ea170c5d305c2 0x1e2c34948ef87ee 0x1f2478c1eb0e7a)) (q (w 0x1e2c3a448f384ea 0x13a42ba854c8e93 0x16cc212807c91eb 0x23ce21288f291ef) (w 0xa641a280f90549 0x18f435386c90d6e 0x3e63c4878f0c8a 0x18b431584eb000d))) (q (q (w 0x23be1fa88ee8c5b 0x142247cc4e70a0d 0x1e2c39e48fb86d2 0x1a8247fc6a711fb) (w 0x11ba350c6830eaa 0x14dc23a85310b9e 0x23ac3544901871e 0x114a481c5df11d7)) (q (w 0x1dcc37049058706 0x241e1c785308dc3 0x1c44484c77b0f1d 0x243632086ee9217) (w 0x243e00a80130535 0x32488c6450d7d 0x1d843be4913851e 0x139c28449158dda))))) (q (q (q (q (w 0x24662618472922f 0x246e3bc877b0eb9 0x1e222efc8ed0bbd 0x247e3ba891d8f16) (w 0x1ab2490c5e10c0e 0xa6c284892391b6 0x1e1c381492589ce 0x1aba494c6e9124f)) (q (w 0x24b6384892b8e5a 0x1d84383492f8536 0x24ce22689318e6e 0x177249ac6410e11) (w 0x1ddc2ee4937923e 0x24ee38189398c76 0xa5a358c6430d61 0x1314239493d9206))) (q (q (w 0x250631d873e927f 0x1acc322869303d9 0x5c009844c9287 0x13041eb84a8928b) (w 0x1a9c3c58766928f 0x18fc34c49498b9a 0x19143ac85c48d33 0x1e24304494b8f12)) (q (w 0x1664302494d8c8a 0x177448f8608929f 0x25464a686a6923f 0x54008828503e1) (w 0x19fe3c2867e92a7 0xa7a4aac3190c11 0xc64151495785ea 0x12ac17a85fe92b3)))) (q (q (q (w 0x18f43bc85da92b7 0x1e0c33e495d8d9a 0x257e31e87788cfb 0x2586359878b0d91) (w 0x181a4b1c5930c0d 0x1cb433c49659212 0x25a645b869292cf 0x18124b5c7870e65)) (q (w 0x1e1c354496d926e 0x19043bf85dc92df 0x102c30249718cf2 0x25bc365440b89c2) (w 0x25d61b8851292e7 0x1c9a4bbc8cf0f11 0x25ee27189798c7a 0x9c403e497d8e0a))) (q (q (w 0x26064b7867292ff 0x4c0088101053e 0x24743914983802a 0x14b24c3c605130b) (w 0x16c430c4989871e 0xbb24c6c4cb1317 0x14ba4c7c28d0656 0x164c28a499183b2)) (q (w 0x139c28c499389ce 0x265e2738512932b 0x5448b49998b26 0x24cc47d499b802e) (w 0x267e1388336933b 0x1a5a4d0c91d0e61 0x168430246978ef6 0x1a76321869c8b43)))))) (q (q (q (q (q (w 0x22bc322873d1329 0x269609a82f29347 0xe924d3c1910201 0x188c3e549a9886e) (w 0x26b617a82ec9357 0x11324d7c4d90749 0x26ce31d89b18e06 0x440c881010ce6)) (q (w 0x1c924dac0170026 0x113a4dbc7030f0e 0x4d4254497d92fa 0x26ee4a686929373) (w 0x113a4dec7371335 0x26fe17a85ff0956 0x270639e878b0dcd 0x18e603486390cc5))) (q (q (w 0x198e277837b0a25 0x1cdc303863f0f21 0x14e43df899b0b26 0x271647e87309387) (w 0x25144bbc9770c11 0x1c144bc84da938f 0x1e2c38649c9886e 0x1c1c31f89bc9397)) (q (w 0x1dec38849bd928a 0x242e4858452939b 0x25544d549cf8c12 0xa6c35386450f12) (w 0x4c16087ab1357 0x27464da87a3002a 0x26c600b80131361 0x26ae00a80131355)))) (q (q (q (w 0x270c3d389bb03d9 0xad415b830b0376 0x26ee06380150022 0x1a9c4a6c3131299) (w 0x26ec146829b0f5e 0x4c2f886230f96 0x26ac3d589d1002a 0x271c19e84e09357)) (q (w 0x1abc3e5829f086e 0x18ec32087250c46 0x1ecc4a289b10e12 0x5400989ab08f6) (w 0x26ae3e389b50f46 0x254a2e3c5730b8d 0xa6c354863b0d2a 0x5400982c30f4e))) (q (q (w 0x18ec37489a892a7 0x11ec4a287b30e06 0x254c00b80110bde 0x1f1c4d589b50f46) (w 0x26ae23c85f092a7 0x19144d8c70d08a5 0x270e0dd82b69377 0x183e32287890c1d)) (q (w 0x14224e3c4f90a59 0x2746383863f0e6e 0x181a4e9c6410e71 0x249c3bb49d58632) (w 0xd224ebc5dd128a 0xc7c30449d984ae 0x27760dd82a293b7 0x11324efc7610dd9))))) (q (q (q (q (w 0x162430249e19276 0x27961c6852c93c7 0x4da465c4bd1195 0x128423980a1097a) (w 0x4024f3c4410952 0xff41b749e9806a 0x27b60ec820a93d7 0x1bca4f7c3f306dd)) (q (w 0xc4c30546f38f06 0xf241e288bc8c17 0x122c2438119023a 0x251a108c2110426) (w 0x24c422443c98882 0x27c61b48505128f 0x114a4f9c0bb0531 0x18a431349f586f6))) (q (q (w 0xdc41ad83b88c4f 0x1412314c453089a 0x14124fbc3690bbe 0x2ec22549f986d2) (w 0x27f623d880313f7 0x23ea4ffc5d9104d 0x19340254a01836a 0x19143b385cc8c9b)) (q (w 0x2282502c7751407 0x14ec2964a0789d2 0x282e2ba89f89413 0x283605d819101f5) (w 0xa5a507c8e91015 0x64407f4a1185ee 0x28560c884e09427 0x64450bc2f70689)))) (q (q (q (w 0x286e195880f1433 0x1132458c8b10e79 0x2dc14c4a1d8176 0x63418b8348816f) (w 0x28862ce8604943f 0x288e18b80d90549 0x11d429e83970771 0x23c044806f0fa6)) (q (w 0x289e1b48812944b 0x28961ad850d144a 0x28a6119822f0695 0x1a3602588b90d19) (w 0x8cc45cc22f0685 0x28b619d82989457 0x63c32dc65b00d1 0x28c60c8834a945f))) (q (q (w 0x1a3c315c7850c55 0xc2c15d4a33800e 0x13a42ba8504946b 0xa8c4b286b6946f) (w 0x28ee23a8a269473 0x1da441184e90b99 0x28fe31185fa947b 0x2906359878b0ce1)) (q (w 0x201a521c2a501fe 0xdac2824a45836a 0x1802523c4e90af6 0xa92524c5730956) (w 0x29360688a4b861a 0x28f2527c1e50685 0x10dc2e549399272 0x294e21b85c294a3))))))) (q (q (q (q (q (q (w 0x6ec29c88c1103d 0x2340448205041a 0x295e0f285c494ab 0x18124d4c3691351) (w 0x233c3b34a598b1a 0x28ec05d85cd089a 0x6ec15380d1102e 0xb0c103880b1006)) (q (w 0x2240da8807057e 0x17a40d284e9011a 0x28f431d86b51046 0x2912467c939104e) (w 0x24e441388cf14aa 0x69451e863b0e7e 0xa7a467c82309d2 0x141a51ec2f5015a))) (q (q (w 0x1e243228a458e62 0x190e32186d294ab 0x24ca52dc795068a 0x141a499c9f906d2) (w 0x6441a24a5d8bbe 0x17f2530c31314bf 0xc4c3044a638ae6 0x299e1ed84a894cb)) (q (w 0x141a534c5751045 0x233c4118a6b89d2 0x29b62ef8a6994d2 0x3dc02687a10189) (w 0x163452a860494df 0x29c617a860094ab 0x1ccc539c5750a0d 0x13a42ec87770c76)))) (q (q (q (w 0x29b653688268e67 0x204c4cec3691339 0x29bc4018a6d08f6 0x233c41184e9015a) (w 0x2676274899c94df 0x182253ac2bf056d 0x233c4ce4a778616 0x29524cec8131046)) (q (w 0xee252ac4e90aea 0x1c443144a7986e2 0x1e3c322863d0e02 0x18a604780890f12) (w 0x296253dc445026d 0x2674411882b0c52 0x26764e586a68c53 0x23404482bf13d9))) (q (q (w 0x12ac2c385fa94fb 0x1cdc31f87070896 0x13c53fc5750a0e 0x233c41184e900a2) (w 0x17ea314c6290c46 0x178c53f4a818956 0x13a4028804f0c52 0x204a314c8cf1046)) (q (w 0x11241b48a7f93fa 0x1cdc31f87071507 0x10dc26d463f8956 0x17ea543c813150b) (w 0x13c02885870c7e 0x208c2748a730bc6 0x233c52a463f919e 0x112252ac82b1046))))) (q (q (q (q (w 0xa142e24a8986d2 0x2a3624883d89517 0x11524cec99d0531 0x344547c6450e1a) (w 0x27c0614a918e02 0x1152549c04d0f42 0xef44094a959166 0x2a660688454952f)) (q (w 0x1ac02680a90271 0x1df446d89f89537 0x2a762ee84e90aea 0x203a54fc93b0895) (w 0x15cc2834aa185ee 0x2a964e587749547 0x144026848f097d 0xbcc2d38224954f))) (q (q (w 0x207c415880f0c36 0x7141858319061a 0x1b402782a7054a 0x190438a84549553) (w 0x201c55486bb1557 0x28405181130586 0x1f4c40580f50136 0x205c045808900d6)) (q (w 0x30c0894aa9818e 0x1e8455480df0582 0x2aa60458089009a 0x2ab640b80c71529) (w 0x64431d867301f5 0x2abe05d844b0e06 0x209c3118aa91006 0x1ac06384d7155a)))) (q (q (q (w 0x1372554c4ab00de 0x18ec3928aad8322 0x2ac605d844b0e06 0x1abc559c1b50535) (w 0x201c22587090c82 0x200c08682c3015a 0x2ad604580891562 0x1c34322872309b9)) (q (w 0x2ade068819108aa 0x2ad655484ab1569 0x245a55cc28503dd 0x204c1db835b036a) (w 0xdc4047808906f6 0x2ad655a85ee9577 0x1ac55a862309ad 0x25e43bc4ab580de))) (q (q (w 0x6442ee84dd12f3 0x4340568a9e957b 0x22c0448abd1006 0x2ad44138aa90956) (w 0x1f4c3d0800c9553 0x31c05680ab156b 0x1c3438184550896 0x1dd43bb86450c76)) (q (w 0xee255fc8170bb2 0x1443d0839706de 0x23c044806f0fa6 0x114c46a84489583) (w 0x2b0e1bd88d586d2 0x2b1631d870313f5 0x204c23d8ab11005 0x2b1e40f88171586)))))) (q (q (q (q (q (w 0x17b408480bb1005 0x29bc31480ab0c7e 0x188c56388d1156a 0x29be40b8abf104e) (w 0x2afe38787870ed1 0x124c55484ab14dd 0x2a9c035806f09a2 0x2a9e39686ba94df)) (q (w 0x2a444fe4ac78e2a 0x2a82548c28f1016 0x2a6414c880b051a 0x1914320870d0d5e) (w 0x27f405d87010e12 0x190640b880308fe 0x1c04564c3711375 0xda440f84490a62))) (q (q (w 0xb0c40981dd1586 0x17a4320847b0582 0x174440b806d0fa6 0x15c417282228c83) (w 0x1744036804f0c36 0x200c548800c9597 0x207c561881308f6 0x1e8431f8acb0b4e)) (q (w 0x17b440b84ab0fa6 0x18fe25586410c46 0xc34320c2f705a9 0x18c434081211016) (w 0xd3405e80070c5e 0x1124225809301b2 0x1c34381845508a6 0x1ddc322863b0d7e)))) (q (q (q (w 0x202c3e7879d0eea 0x1afe27b85cc8c63 0x2a4627381cb0a29 0x15c42c485a7103e) (w 0x1cf43b386bf1046 0x17743ba86310c8a 0x1b4027880f0446 0x231c41382a10956)) (q (w 0x18c62e887d30f42 0x1e8431889131015 0x2aa4537863f0fa6 0x13442488485102e) (w 0x1ac26b806b00de 0x39c088463180de 0x19143c489548c7f 0x15a23b3c8af0d7f))) (q (q (w 0x251c28548af89f2 0x24d42244a6f86d2 0x248c47d4aa98f26 0x1d02565c1b5052e) (w 0x2b3e3c78acd8ef6 0x1e3c35bc77b0d6d 0x2b4e4aa82a315a3 0x25043b44ad58632)) (q (w 0x7144a0c5cd0a2a 0x2b660e2851495af 0x2b6e29e880709ce 0x69456ec0bb0535) (w 0x201c16182071006 0x2b6c56a81bb038a 0x23404485db104e 0x1e2432287750d4e))))) (q (q (q (q (w 0x18143c7863d0e82 0x1c8c54288130b26 0x164c30287890c8a 0x2b8623a85f095bf) (w 0x2b7c2ec882715b6 0x1dd43a08a851026 0x1e3c322863d0e46 0x2b6e2c986050f12)) (q (w 0xe3c29b84750779 0x1c8a56fc08f0112 0x204c5428ae38d7e 0x2b6e56d881f15be) (w 0x25e654289790bb1 0x209a35fc6bf0ee9 0x20ac56d8ae58ece 0x18ec3818a8895b7))) (q (q (w 0x2b9e54287250c77 0x1d0431e878f0c09 0xedc1b885130c7b 0x207c2c984e706de) (w 0x1443d0847515be 0x2ba6415808f0112 0x207c575c5930c09 0x278c2b84aed9056)) (q (w 0x13e42ea828d0446 0x20ac036804f15da 0x19143c48a591046 0x2ba441385d90eea) (w 0x2b6c4058ae71026 0x12fc22084910956 0x20ac3188051009a 0x19164b688268923)))) (q (q (q (w 0x12fa56dc1b50a11 0x13431884910986 0x6d447c449180a2 0x2ba627d85d48c63) (w 0xc2c576c5890c35 0xc2c57685c495df 0x298e17a8a6295db 0xa94578c30d101d)) (q (w 0x16ec26d4af3918e 0x162c277851295eb 0x2be629c880695ef 0x44257dc1b5052d) (w 0x2240738afd8582 0x164c4b64aff8116 0x2c0e3c587589603 0x158c1124b058f12))) (q (q (w 0x2c262b283da960f 0x2c2e3e987a1118d 0x1752586c1351569 0xbb45868a9b160e) (w 0x13c3108b0b05d6 0x2a6e2fc849100da 0x299a583c3b71025 0x31c1524b0b826a)) (q (w 0x1cae396872a961f 0x25ea588ca9b0c39 0x644271497b8322 0x1d0c2894b13886e) (w 0x2c5622987130ec2 0x1d0c4cb4b1786f6 0x1c9c5424b198ec2 0x197632e80689637)))))))) (q (q (q (q (q (q (q (w 0x2c7615288e90545 0xa9258fc8b70e01 0x34454c8319158e 0x2c8e48586049643) (w 0x29a2592c57514d5 0xdec4cb4a698b4e 0x1624534881f164f 0x24ec2244a698c32)) (q (w 0x1c2449582989277 0x2ca63b0875e9257 0xdc42294b2b8b92 0x2cbe0868802965b) (w 0x15d45284b31818e 0x18f44cc4b33850a 0x137259ac5930c7b 0x1b4e36986d50e5e))) (q (q (w 0x173430289090ed5 0x2cde27385931213 0x1c4a367cb290d9d 0x14425f4b3991ca) (w 0x2ec07d4b3b809a 0x200c0638a0c967b 0x2a6e54d880e967f 0xa94185830d0c3a)) (q (w 0x31c59f80e71016 0x1dd43c586b308da 0x17643bf872d0cf2 0x19e62488b3b0882) (w 0xe7259fc0a105d9 0x2d0e21b8b4186d2 0x266440f838f1026 0x1d0c376846b06e2)))) (q (q (q (w 0x11042ec877d0ec2 0x19e441584911676 0x2c6658c877c8cf3 0x18625a2c369089d) (w 0x3ac0064b478b4e 0x120c1c7844108e6 0x175c24887a10fa6 0x244a5a4cb3b0cf2)) (q (w 0xe72489c7a10fa6 0x24561b485d9122a 0x204c239843706e2 0x12445a4847701ce) (w 0x2d2659d86790882 0x64427185bf0691 0x11dc15d88030616 0x146428983950376))) (q (q (w 0x1f4c037837108ca 0x2d2e2e884e5103e 0x11cc5a6c0eb1569 0x244c2ea4b4b9696) (w 0x204c21b8914969f 0x1c9c5a58b4e922b 0x1d843bd87430d9a 0x2d242ec877d0ef2)) (q (w 0x19e422084910956 0xb241054b499676 0x2d3e0e288071697 0x23404485190376) (w 0x11dc1d584e71016 0x175c3e9806f072a 0x1d843a1881f06e2 0x2d2433c85d90efa))))) (q (q (q (q (w 0x1d843768b4096a3 0x2d441c789148ddb 0x1f4c579491586e2 0x110423980c70f42) (w 0x12445884af39016 0x2d0618c882a9623 0x1dd43c586b315e5 0x124459d8b490bb2)) (q (w 0x2cec22089150baa 0xc2c5888af0922b 0x13e44114af19682 0x2bce2c9858d103e) (w 0x181a5a0c56705e5 0x25d44f34b5195e6 0x24e427c8561103e 0x20ac3108b110b12))) (q (q (w 0x1394248806b16a2 0x1df43b0874315e2 0x17643bc877b0f1e 0x2cec5a4880b122a) (w 0x18642fc82f092eb 0x12a419a85610ace 0x1244036806b0142 0x1f4c00685d11676)) (q (w 0xeac5a74b118f42 0xdc41ca851908ee 0x2240378b1108e6 0x2cec2208491011a) (w 0x207c272880b0bae 0x1f4c03684f903c2 0x1d0c036806b0672 0x24542ec877d0ec2)))) (q (q (q (w 0x24e44ba86791692 0x245658c85d88cf3 0x1af233cc679102d 0x1e3c30449758daa) (w 0x2c663bd86ea9623 0x1bba5a4c5670951 0x1bb435c46ef954e 0xdc456f8813086e)) (q (w 0x1bb44b1881e8ddb 0xa9435e86d50f2a 0xc64415880b018e 0x1104235846d1016) (w 0x2cec40b8679104e 0x19d235ec82b0922 0x2d3435e46758ef6 0x205c220849108da))) (q (q (w 0x158425446bd9676 0x17ac2918b0d0b6a 0x1bc30c833508d6 0x11b42f782ad00d6) (w 0x205c248861d0882 0x209c35e86231676 0x1752376c06d0cf2 0xab419a86ed118e)) (q (w 0x1af4311861d0bde 0x1ac3d087d308da 0x205c220849100da 0x1af633c88271676) (w 0x28ec1ce897b0dd5 0x11e440184ab086e 0xdc435e84751026 0x1bae40b8679104e)))))) (q (q (q (q (q (w 0x2ec1528b1f089d 0x3ac4058a3b15e2 0x1e843e984ab001a 0x31c35e84791006) (w 0x19e441386eb08e6 0x124459d88170882 0x11ec53788128cf3 0x18a42ba80bb1006)) (q (w 0x19e42558823119e 0x1bae1b8890a8d7b 0x1c5439687930c09 0x231e3bd87348ddb) (w 0x114c5428371152d 0x1dec3c587110e46 0x1634302878f0f12 0x12ac2f586231056))) (q (q (w 0x1c4633c808f0112 0x17524b1c2851461 0x1c44411497b851a 0x6d428346bd8d7a) (w 0x1412388c77b0e6a 0x15d44f847359262 0x14dc4098a6f89d2 0x1af625588230d7a)) (q (w 0x2b9a54bc9c90891 0x2a9e29b88130956 0x115a578c77b0e09 0x1c04068878b0e1a) (w 0x11ec4fe83711006 0x23c04483bf0772 0x2c345738812961b 0x1441b789131016)))) (q (q (q (w 0x19e425585d50f42 0x1af655386bd09f2 0x1af43d087d31199 0xa3415d46bd9676) (w 0x164c30c882a8fa7 0xdec58348cd8b12 0x2a9e047808906e2 0x15cc583c2850b95)) (q (w 0x2c7e3118618961b 0x1c1439189fd150d 0x1e3c3c4877b0f16 0x12ac41585930c0a) (w 0x29fa382c6bd103e 0x19e4273851306f6 0x1af440f88cd0956 0x1e2638286230922))) (q (q (w 0x17141428a25100d 0xbd42fe85730a0a 0x204c23d880314be 0x1d6c39b84e714d2) (w 0x1c1c3c387610d96 0x233433c87890e06 0x187418586bd103e 0x1c1638286230922)) (q (w 0x1cfc3c387031505 0x1122382c4ab0e0a 0xda41ce87379252 0x1c244e98aba8f13) (w 0xd6c29e8449100e 0x2c541b88aa7077a 0x2242c98ac31026 0x2cc2384c4e7011e))))) (q (q (q (q (w 0x112c22b80ad0176 0x1e1c3b087030e26 0x2a9c289873f0e86 0x20ac31188cd06de) (w 0x2243d080510e12 0x124425584e70116 0x1af440f87050cf2 0x1e2c55389b08d7b)) (q (w 0x176449d877506b6 0x1c2619582ba8e0b 0x1452466c9d10891 0x15042c982bd141e) (w 0x1e7422a80c70216 0x1f3c045808900fe 0xe041c184e70a1a 0x17643be87610e86))) (q (q (w 0x187a494c0ad104e 0x1624185830d1536 0x202c45385150546 0x42c26e82bd031a) (w 0x1e7425580c70126 0x1f3c045808900fe 0x19e41c083830922 0xc2c3104491815a)) (q (w 0x150424884548c3f 0x1d843a184e70a1a 0x1de43bd87270efa 0x20ac3ba878b0d66) (w 0x1e1c381844b1252 0xd6c1dc85d90eee 0xdc449d8089011e 0x209c382848108fa)))) (q (q (q (w 0x12ac33c86bd08a2 0x124635e88271166 0x36c32f87550cdd 0x124445a465f80d2) (w 0x124633c86bd104e 0x1ace0d88301052d 0x193e3c2864f0096 0xe1c29d86df100e)) (q (w 0xdc420481410772 0x1e7422984db09ba 0x1f3c047808900fe 0x1c342258813103e) (w 0x1e2c38186a90e4e 0xda41b287870ef6 0x1de43ba835b06d6 0x12ac2ec893b0eee))) (q (q (w 0x124433c86bd104e 0x173455f84528923 0x144c4e285048cf3 0x1c0e49182968d53) (w 0x1962382c8dd0ed9 0x13a444746598f06 0x604239470d89ce 0x1de63fd807c8e87)) (q (w 0x22ce0da87030c61 0x22d619984cd0c39 0x173246ec3fb0bf5 0x24a61b487058e0a) (w 0x26c60da83691199 0x136a4bfc02f12fd 0x1da42e6439b8736 0x274618682a28ed3))))))) (q (q (q (q (q (q (w 0xcda4e9c4e713e1 0x17418449f1830a 0x1024229405d80b6 0x7ec1df49fd89c2) (w 0x12b455e41fb83fa 0x283e19488f283fb 0x146c3a0c9650e81 0x54c477805e92cb)) (q (w 0x161a512c4a10496 0xb52534c05b00b2 0x7641594a7f863e 0x1b763c186dc9507) (w 0x172a543c0a915d1 0x139c28a4a9b8ae6 0x170c581873c9577 0xdc421583b68e7b))) (q (q (w 0x2ba622085d4957f 0x2c0e13c81bb0409 0x2cfa598c4c30c41 0x11d42f94b3b8522) (w 0x9ac1794b3f8a7a 0x2d3e2c48620969b 0x4425a8c5a70c41 0x14b25a9c03d08f6)) (q (w 0x42a5aac58906e2 0x11ec2f94b57807a 0x94c1514b598a7a 0x18ac0034b5b84aa) (w 0xa9a5aec6490c57 0x11625afc1bb018e 0x2d8606882a7158e 0x1d7e3af87610e51)))) (q (q (q (w 0x195602587210ca9 0xa8a5b1c4f90a69 0x8925b2c26104be 0xf4c2b44b678482) (w 0x196632c806896d3 0xbb25b5c21f05d5 0x1e1c3a54b6d82aa 0x2dbe14882ec8e97)) (q (w 0x1d3a355c77b0d55 0x1104235474f8ec2 0x13e42d485688ec3 0x2c143034b7187ae) (w 0x2dd61468a8296e7 0x27ba11dc23b0515 0xfcc1ed49ef803e 0x2de600e81b896ef))) (q (q (w 0x77a1b7c01f06dd 0xbc0f041df805e 0x64e045819283c3 0x312145c08d0515) (w 0xb407a40c58036 0x77601781dc81eb 0x3c2079c02d01e5 0xb407740f1805a)) (q (w 0x23ce01888f281df 0x65a020c02b0081 0xac01f41978116 0x6560458194807f) (w 0x30a144c08d0511 0x6c06040c38036 0x10ee047843a8183 0x10a21fc08f087d))))) (q (q (q (q (w 0x7c1b640438056 0xe56018839486db 0xe5a1c9c0310725 0x23c21e43978062) (w 0x27ae00f89ea887b 0x2bfa53ec53914f9 0x23411d4aff88f2 0x6e611e81b88477)) (q (w 0xda01dc0110075 0x4401c40378022 0x8f601483868073 0xe121c3c0290711) (w 0x9c0e943858052 0x73e01381ce83a7 0x36a0e8c02703a1 0x9406e40db804a))) (q (q (w 0xe2601888f681bb 0x283a47bc2c316a5 0xb0c5ac4a0f8062 0x198e2c5866296a7) (w 0x2a1a585c4451615 0x9c4534a87814e 0x23a601288e8914f 0x24a2354c4e70d51)) (q (w 0x18bc0034b5989d2 0x18ce31980068c5f 0x1a31ac635000d 0x194c02540078c6e) (w 0x1946328804a8c6f 0x1a2025c6570095 0x199c04c40698cc2 0x26633280988ca7)))) (q (q (q (w 0x5c20a6c6850299 0x1a2c0d141718d0e 0x68e34481a28caf 0xd6211cc6a50471) (w 0x1b641ac46618db6 0xd6636b83588ccb 0x104a1f7c6fd07dd 0x1db42e644138dfe)) (q (w 0x1a163b585cc8ccf 0x1732343c76f0b99 0x1cb438a45cd8ee2 0x1a2e396871e8d13) (w 0x532329c72d0ca5 0x1cb4330414d8e5a 0x19ee36a867a8cc3 0x195a352c6d50d89))) (q (q (w 0x1e2c38c46578daa 0x1b063c386c08d8b 0x26236ac7870e35 0x1e1c0d140998f0e) (w 0xd663c383588347 0x1da21f7c78707dd 0x1dec33246d78f0e 0x1a163bd86848ccb)) (q (w 0x1a7a334c7830cd1 0x1e1437a469f8f06 0x192e3b9864a8db3 0x18ba336c7730cd9) (w 0x1d5437c462f8ee6 0x18ce3aa86328db7 0x1b8a31bc7550c6d 0x1c8431a46e38e42)))))) (q (q (q (q (q (w 0x1a639080688c6b 0x12a003c6c7000d 0xb4006404b8d8e 0x1d603a800c805b) (w 0x32363c7970019 0xac00640218042 0xbe017800c8057 0x32018c0310019)) (q (w 0x1cc006407180e2 0x1bd63e8800c80e7 0x3237cc7ef0019 0x1f6c00646fd8fc6) (w 0x1c563f9800c8dff 0x3238cc7d70019 0x1fdc006471b8fce 0x1c863ff800c8e3f))) (q (q (w 0x32396c7fb0019 0x1fac00647558fbe 0x2e005807c801b 0xea03ec79b00f9) (w 0x8c01b403b8046 0xe60118038806f 0xda01dc0810075 0x20401c40378102)) (q (w 0x10600c80408073 0x10a01fc019007d 0x98c11d40438032 0x6e600e81b88477) (w 0x82131c00f0d8d 0x6401540218f32 0x1b1e3cf86f48057 0x1be203ec7a100f9)))) (q (q (q (w 0x1ec437e46f58f7a 0x1bf63d486fe8df3 0x1c6237fc7c10e29 0x1ed438d47158f4a) (w 0x1c6e3e2871e8e33 0x1cb238fc7cd0e41 0x1eb43aa47218f92 0x363dc800c8e5b)) (q (w 0x137e26f875f0b95 0xd0a3aac1b311f1 0x7143b4c2a312c2 0x9042b8476b861a) (w 0xa3c38c476d8ad2 0xc341a1476f90aa 0x1dce29b85f08ee3 0x1dee018802f0a69))) (q (q (w 0x15123c1c05b026d 0x1e1629785350756 0xa4a3c3c0eb0569 0x224021478b8012) (w 0x1e5e0c180f48087 0x135a3cdc18301e1 0x133a3dec07500e2 0x135a267c4d300f2)) (q (w 0x109c2dc84d380ee 0x10dc01a83a28fa3 0x1f6e27485048faf 0x152a3efc95510a5) (w 0x29943ef47e38b16 0x1f9e21183968fbf 0x3ca3f5c4190879 0xb423740f38306))))) (q (q (q (q (w 0x1db411147ef8062 0x1ec20f87f38ae2 0x1fee0bf81388fef 0x196a3ffc0d108b1) (w 0xef24b0c435085e 0x15b25bdc4190846 0xbdc57d421d843a 0x17744a6877496fb)) (q (w 0x102c25b865a929b 0x1b641e6440b89ba 0x19fc4514b7f9146 0xc4c4a88b7c9703) (w 0x2e16273887e9707 0x1ddc5c3c4e70dad 0x1bde31786f69713 0xdac2244b8b879a))) (q (q (w 0x2a025c7c4b7171b 0x1c3724a818ae6 0xa42068007847a 0x17343588b7c9723) (w 0xda405a80069727 0x139c01484490896 0x17ea003c4ed09d6 0x1b5c3c64b958ae6)) (q (w 0x19725ccc9db172f 0x13b45c84b9b8cda 0xb042f64b9d89ce 0x2e863178680973f) (w 0x2e8e2298b9d0dad 0x1b143a482110a99 0x121c20680068e93 0x1b544a28453095a)))) (q (q (q (w 0x1e3457889cd0d0a 0xa143b54ba58f1e 0x206c00586f48ed7 0x21a42d3886a9037) (w 0x17ba5d3c4e709d2 0x121a5d4c2c108f6 0x13825d5c6d51746 0x17aa5d6c0870106)) (q (w 0xc344304baf8a6e 0x2ece21b83a29763 0x2ed6315866b01b5 0x22f25dbc2850685) (w 0xb042f74bb9823a 0x2e0c4a6884e9777 0x2ef64818b7c929b 0x25364a6889910a2))) (q (q (w 0x230a2bdc57b1185 0x10941c94bbf8af2 0x13bc2ce89089783 0x242618f82a48b3b) (w 0x1e525e1c4ef162d 0x12b42254bc58c86 0x18cc3374bc78176 0x2f260b084be8cdf)) (q (w 0x261e2c989871509 0x11225e5c72b09b5 0x1bcc3264bcd936e 0x2f4621b8876979f) (w 0xa5a5e9c2850b91 0xad217ec2fd0362 0x10c426d4bd581ce 0x2f6617b829897af))))))))) (q (q (q (q (q (q (q (q (w 0x2f6e0e181bf1149 0x21825eec0e708d9 0x28c43b8883f0582 0x20743f8865a97bf) (w 0x10dc2c685c297c3 0xc8c3044be38aea 0x17f42b98a508647 0x12b45444be585ea)) (q (w 0x2f5e25b8bd697cf 0x2fa605d892f13f5 0x1a1436a8549090d 0x2fae4ef86768a93) (w 0x2fb625c84b71185 0x2e325f7c6a50f29 0x101c5c544b38966 0x121c26d836b023a))) (q (q (w 0x13ac27684e90916 0x1a1436a872b0892 0x1e3c3c6879315e2 0x107c5bb4b8b895a) (w 0x2fc645685fc971b 0x17fc2fd8a250945 0x2fce0da850a944b 0x170a5fac1b51279)) (q (w 0xe925fbc57f086a 0x2c0174bf9806a 0x4841288b8097f7 0xb4c14c8343012a) (w 0x1aac18982f705aa 0x190c3c686c10f1e 0x2f414c4b818f2a 0x13725ffc2ff17fb)))) (q (q (q (w 0xfba600c4b9031e 0x12dc1e1857f086a 0x1a0c317863706ca 0x2540cd81210d02) (w 0xb5416982970532 0x1b0418982f71702 0x1e3c3558bff0f1a 0xbdc0c683448787)) (q (w 0xfbc0db83c287df 0x1e9c4028485052e 0x1aac17b83130fb2 0x18243ca86430f1e) (w 0x25cc14c43c38626 0x300e05d8a5f1703 0x17142e1827d12c1 0x301623a83be84fb))) (q (q (w 0x2202603c47b175d 0x1a8410b4c0989d2 0x11d45d742178242 0x2ebe1b4850a8d43) (w 0x202c4018aff102d 0xda405a844c95ff 0x2d945cd80dc9817 0x257c3614b9b854a)) (q (w 0xd861b08448981b 0x18bc607c0b5153d 0x228c3268bed06c2 0x113a608c6590cba) (w 0x228c3268bed06d6 0x249c6084c138cb2 0x7aa608c5dd0eee 0x225212bc25704be))))) (q (q (q (q (w 0x2140f84c1589d2 0xe445fd4c178102 0x11dc1c7846e9833 0x11cc2608bfa9837) (w 0x306a60cc4411832 0x11e45dd4c1d81ce 0x29165018a449777 0x300a60fc92b0895)) (q (w 0xe40f64c2185ee 0x189c0f6c64b037e 0x2f405a864d0ca2 0x30963c686089847) (w 0x18bc3268bed06c1 0x309e32c88a30cba 0xda454489af13d1 0x1ab44ef80bb006a))) (q (q (w 0x26be3578967126a 0x18b2614cbed13f5 0xd84315462d89da 0x2e405883618c9a) (w 0x19644518bed153e 0x1934059862a8163 0x2a7c224836b06ca 0x2ce32c88a317da)) (q (w 0xd8632c83611145 0x114a2d0c90b0b41 0x2394333490b8822 0x30b605a844a9857) (w 0x2ffc14c80b50241 0x110423c8bdc985f 0x30ce33e864c9863 0x22f261ac09708a9)))) (q (q (q (w 0x13e429741a7834e 0x1abc4b380fc986f 0x30e6073810e81fb 0x115261dc42d09c1) (w 0x17743fc4c3d8126 0x310636082d4987f 0xe7e2168377073d 0x310e21683770745)) (q (w 0x31160b580970241 0x11045ee4a7f94fe 0x2de17f80b6988f 0x13b427583ed1179) (w 0x8c5d987e485ff 0xe72624c0291767 0x76c29a4c4b8822 0x313e0bf84a6989b))) (q (q (w 0x116a628c17f0155 0x464245445b847a 0x315610782d298a7 0x10dc542814509c1) (w 0x31661898a1898af 0x1752629c4b118a5 0x112a62dc445051e 0x317e25c8c5d817a)) (q (w 0x1712627cc4f0941 0x105c21d4c618b02 0x318e2558a84882f 0x14c2632c4e70d09) (w 0x319e34284e5165a 0x22a2634c2f7176d 0x17d425048a988ea 0x31b63668c5898d7)))))) (q (q (q (q (q (w 0x2bf6073847915f9 0x4423b9c47b0ee5 0x2622637c0e708f2 0x31c22a4c718a6e) (w 0x18bc3408c2e98e7 0x1a141aa816b0342 0xbdc2298c3508aa 0x64a617c9cd0d56)) (q (w 0x31d6087811102ae 0x18241e18b8b1091 0x2e0c18987d90f4e 0x1c4c4ef8c488787) (w 0x272c3734b8b88b2 0x31e6043896098ef 0x37263dc4371089 0x52426e4c7d8126))) (q (q (w 0xdcc2294c7f831e 0x10d41f585c29903 0x31de63b839c9907 0x10d40c6830f0cb5) (w 0x192c3284c85885e 0x32262bf8581190f 0x31bc15c8c731109 0x218441f81890616)) (q (w 0x2f7c1a180330376 0x7ac3b88a310696 0x1a644e586cb03e2 0x2df435686a712de) (w 0x214414282f7036a 0x31be1bd839c97bf 0x25361e18bdf1299 0x2f7e27981bf0a29)))) (q (q (q (w 0x1802645c1910691 0x15fc5f94c8d8ae6 0x22fc3264c8f86d6 0x324627786d6917f) (w 0x115a649c58d0c0d 0x305a64ac029004a 0xda451b4c17836a 0xc842cd8606992f)) (q (w 0x21c04285c88643 0x326e46d86669933 0x268651b89a114b1 0x181452c8593111d) (w 0x327e496844c993b 0xe4a592c1b51649 0x2c92650c569083a 0x236c5924ca3918e))) (q (q (w 0x92c1844ca58d5a 0x32a613f8342994f 0x1e8a655c9350d0d 0x444a9890f01fa) (w 0xddc59140fd8026 0x23ac14c4b238b32 0x32b605d88eb8bba 0x21c04083a51021)) (q (w 0x1fce2e887f2995f 0xa62460c4ef1181 0xafc10440af815e 0x9741534cb183b2) (w 0x5ec0774cb3854a 0x132c2d88620996b 0x32e627686d6996f 0x1a1245dc1af1175))))) (q (q (q (q (w 0xcac1754cbb89da 0x182c5828a8a997b 0x32fe3558296960b 0xa9465983170cb1) (w 0x13a464d8b249983 0x330e4b5875a9937 0x67410a4cc59516 0x246c2ed4cc784b2)) (q (w 0x8fc1794cc98b86 0x234c35a4ccb85da 0xbc2666c2a511a7 0x1b5c35a4ccf82aa) (w 0x334e18582ec99a3 0xa921ffc3ff0bf5 0x229266ac30d19a2 0xe8a66bc3810706))) (q (q (w 0x2ce428c49c19382 0x6dc5354cd988ae 0x6040bb810a94d7 0x2c7c30e8275066a) (w 0x33760c9810a99b7 0x42c66fc1790325 0x2466d84790f2e 0x188c2f7801b0032)) (q (w 0x33860bb861c99b7 0xcd259ec67b1679 0x248c2854ce382fa 0x1bf40da8369052e) (w 0x42c23d82c30f6a 0x6c00c8009021a 0x2a6459e871699cb 0x1c5459ec0d10322)))) (q (q (q (w 0x18743cb8cdf19ca 0x243d6878b05b2 0x17ec2b987b900a6 0x339e31185ff05ea) (w 0x339c674c28d0611 0x15402986230bfe 0x2f0e5e187c499cf 0x42c256818909b9)) (q (w 0xb4c16a80c7185e 0x2734360872b08aa 0x1e3c3c687930f4a 0xf0c3048c21057e) (w 0xa343d882f70626 0x1e6400d8019001e 0x30be3dc8ce70f9a 0x1a5d2cba512a9))) (q (q (w 0x1cac22984db0812 0x1e4c57889cd0d0a 0x33ae00789550f1e 0x64c0b98cdf0945) (w 0x5ec2514ced8ba6 0x33be2e9879701ea 0x17fc2b982f519c9 0x42c08685e70bf6)) (q (w 0x2e9437a8ced19de 0x14c00d80190012 0x30bc3d68b210f4a 0x2e9667387cd0f72) (w 0x22f2617c2850df9 0x339e1b58ce586ca 0x30b40db81af017a 0xa5c496844899df))))))) (q (q (q (q (q (q (w 0x33c629e85f0925b 0x12a2679c3310f15 0xccc03e889b0842 0x15402980570f16) (w 0x187413a85d30f42 0x161a44dcb1f0c46 0xb6403e85fd0b5a 0x9d402a8057065e)) (q (w 0x33d6311861d163e 0x14c02b889b097d 0x14dc1c9489b99ea 0x15c26384be99eb) (w 0x33cc03e4cf780a6 0x2e9444d818519ee 0xedc2f482b899e7 0x115438c80c70772))) (q (q (w 0x1b5c33c870f06f6 0x10ec3e284ef0f16 0x15c03e85af04e6 0x186c213801f0032) (w 0x226c3f3862319e6 0x1ee400486ff174a 0x1f9e26484be8f17 0x226c02980570f16)) (q (w 0x1f9c03e478b974a 0x186c213878b0b66 0x188c029805719e6 0x186a3c5cba51136) (w 0x2b0c3da47e78b4e 0x4342d9847b0dfe 0x1f41968cdf0c36 0x2adc26384c90f4a)))) (q (q (q (w 0xa343d68797097e 0x15c311889b0f16 0x12ac029801b0032 0x1e2e3dc8009174a) (w 0x12ac1608ceb0f59 0xa3455b87ac9137 0x1a1c49a89fa99d7 0xafc0da86fc99e7)) (q (w 0x1c54675829317d2 0x226e25580091136 0x15c1dd8417077d 0x2e9220bc01f0032) (w 0x1ee43c587cd1136 0x14e464d86fc8f17 0x2614542489b8012 0x1c542738cf299d7))) (q (q (w 0x24561871908f6 0x1dcc558871499ef 0x1ed267cc4ab0012 0x33dc3e08cf915ce) (w 0x1e2c3dc8ba50956 0x43c0ba819299ef 0x2ac43d28cf98226 0x2e94255878b19ee)) (q (w 0x1e2e029801b0032 0x2e9602a805319d1 0x33a665f86cd0685 0x33ee0da8cf7850a) (w 0x267605d899d1531 0x22f23b8c2850ee1 0x33fe2758cfd89da 0x30e600d80191871))))) (q (q (q (q (w 0x1eb414281c503d5 0xa6c05d87a50582 0x7aa680c69d0d62 0x341634c8d03850a) (w 0xa5c3d686ad038a 0x15cc2fe82f5174a 0x6d4680873b0c62 0x14dc2f786fd0dfe)) (q (w 0x243c584750a7a 0x12ac17a892c974b 0x2fcc2b985fb0bfa 0xa5a496c1b506d2) (w 0x25ac358875b17ca 0x6d4142892d0e76 0x2e943da80090dfa 0x2f9616185ee925b))) (q (q (w 0x26fc14c4d0188f2 0x1ce439d89350d62 0xbd4495844e937f 0x15cc2fd85fd0956) (w 0x1c5405d89bf0a0a 0x14e437f84e71a02 0x1e2c1b48009125a 0xa6a496cba50f6a)) (q (w 0x26fe0da8369193e 0x1ac43b24ba58f6a 0x15cc17a85c30532 0x25f425585fb0bfe) (w 0xc643e64765886e 0xbd416c8c030c36 0x25f42c484ab0bfe 0xa4c3d684370eca)))) (q (q (q (w 0x2e943d48191057e 0x11d405d87b506d2 0x2423c87150bda 0x1d963c5892d0bd6) (w 0x1bf437f81b51249 0x11d420b853d0a6e 0x1cac27049258012 0x113418c8976925b)) (q (w 0x316437c828d0f5a 0x188c3e6892d0da2 0x64449287b5086e 0x1e2c00487650176) (w 0x834132828a924b 0x15400c801d0412 0x6d44d7829a92ef 0x341e1b48924935f))) (q (q (w 0xa340f581c50f59 0x253435686f90d32 0x1bfc0da82850536 0x188c29e85370dfa) (w 0x105c05d80090eca 0x341e0048d070e32 0x11d4684c3690f69 0x24963c589251a0e)) (q (w 0x341e27584ed0c4d 0x3c6478cff11f5 0x342e0da879f0f32 0x17240b485991735) (w 0x190c3ad82a50692 0x1cc439d896b116e 0x254414b83011a16 0xc645d280b5017a)))))) (q (q (q (q (q (w 0x1bf43d681b5050a 0x1e642f882c30582 0x188c3e684510f3e 0xe6449287a508f2) (w 0x1e2c0048765086e 0x43c072819282d3 0x14c00d80190226 0x105c0b487b492a3)) (q (w 0x1e9423c89510bca 0x5a63c58765124a 0xd1220bcb190749 0x11543dc476592ba) (w 0x24960c4810a8f17 0x247c390495d818e 0xc4c0048169123f 0x6c00c8cf89737))) (q (q (w 0x33840c94ba580a6 0x6d452e4ce199be 0x34361c787c099f3 0x5a4687c5d90e41) (w 0x25543d64d118012 0x1be43ba828d123a 0x5a43908b9b0bba 0x13f42244d138012)) (q (w 0xa6a27ec9270dae 0x14042264d15888e 0x8842b54d179406 0x180c0b486249a33) (w 0x1c842558c0e9a37 0x1c8268ec00902d2 0x347e0048169181e 0x128c08a80b50ca5)))) (q (q (q (w 0x347c25686f50986 0x174c68e8455001a 0x272c3bf8d1b0f9a 0x194e0048d110eea) (w 0x28b268ec0b50531 0x186c2c485c5016a 0x15cc18583190f9a 0x1ddc4b784ab0bf6)) (q (w 0x303c688877d1652 0x34443ba88b7054a 0x240b487210ca6 0x11b423b8d088ca7) (w 0x113425686f50986 0x1f343bb8927153e 0x31c2e98d1b1a22 0x1e9406b800d0126))) (q (q (w 0x5a439086530192 0xbd414c4a2d8012 0x12ac68dc5ff1a13 0x34443bb896f153e) (w 0x28b400481690e42 0x1f2329c6530126 0xbdc68e4a2d8b66 0x194c396828d0f62)) (q (w 0x1c842f0877712de 0x228a329c00902d2 0x332426d841117da 0x115422980d912c2) (w 0x130c03e87b9049e 0x1e6400784c9098e 0x1cac3ba89cb0f3e 0x5a43908d110efe))))) (q (q (q (q (w 0x2d942e24a9f8012 0x130c37a4d1d84fe 0x137406c84ad001a 0x31e4326818d1982) (w 0x1e64007842f086a 0x1cac3ba88b70f3e 0x347e0048d110efe 0x136c2568a9f0de9)) (q (w 0x34743bf872b1a3e 0x1df45948775116e 0x18ba54fc0091a22 0x11241a68297035a) (w 0x115422980d90cba 0x1e6400784c30f72 0x112268fc6530f3e 0x47c3178489069e))) (q (q (w 0x197414b867f0356 0x347c18b86f51146 0xd0c1a5830d09b2 0xa0c2e5842f0602) (w 0x1e7c3cc800f153e 0x1b544b789270ca6 0x1e0432189cb0eee 0x2ca43ba88b71a3a)) (q (w 0x30040048d110efa 0x6ae688877f0e56 0x15a4244c41f1519 0x15c2fe86010c22) (w 0xb7c1494a8d8ba2 0x242e886110ad6 0x1222149ca8d0542 0xb7c111448980ae)))) (q (q (q (w 0x15a42b785af05bf 0x2a3414985fb0912 0x6ac2b985750e36 0x6ae00485d100aa) (w 0x3442149c1af0c5d 0x6ae0d587cd0d7e 0x1e64007862d1405 0x1f02244c8a30ca6)) (q (w 0x13a4273871b0b4e 0x1e642444a9f8012 0xcfc27044898f3e 0x1cac3be8b290b92) (w 0x18842c48d110efe 0xc643e681ab0616 0x347c21784889a3f 0xc5c18a8d110eea))) (q (q (w 0xcec5fe89608913 0x1e7c3cc800f0506 0xa0c18083429a3f 0x122468887810c86) (w 0x34445e5877e9a43 0xe0c29d87c09797 0x434228845308fa 0x64445187a501ba)) (q (w 0x1ea410384e1031a 0x7413c8b5b050a 0x194c3cc801b0032 0x6ec15280c71396) (w 0x1dd445b84890546 0x3c6908bed0cd6 0x34443bf872b0f3e 0x12b437a8ced02d2)))))))) (q (q (q (q (q (q (q (w 0x14c5e584ab0012 0xd0c2b98a708ca7 0x2f2c25586530b96 0x1e04321877d1652) (w 0x81a329c4891a22 0xa2c3d487c10a76 0x7412781c1039a 0x2f2e0dd80550032)) (q (w 0x33b60c783030689 0x122468887810c86 0x349623b846c9a47 0x364066800d0f4a) (w 0x1c645e58d2318f2 0x1e640078653086e 0x31c15181ab0ba6 0x1dd445b8489054a))) (q (q (w 0x6ae69080091a22 0x51e0a581470895 0xd140a281410895 0xf942244141828e) (w 0x2d942e4414587c6 0x50c1a143e584fe 0x166430641438692 0x1ec405d8bd88913)) (q (w 0x240d5872d051a 0x194e688877712de 0x6419982af19b9 0x6ac39680530036) (w 0x39c3c542af8012 0x337c310478b818e 0x6c00c82af0216 0xc4463c4bcb80a6)))) (q (q (q (w 0x31a417e85cb061e 0x2f2c15e86fd050a 0xa343d88799001e 0x25bc00481ab0e5a) (w 0x190c3be8b290eee 0xc246468d110f02 0x194c3d2805500a6 0x1cb414687b117fe)) (q (w 0x1ddc4b780090356 0xc441f74bcb9a22 0x9fc1418c7907df 0x18042b985c30b8a) (w 0x154029800f0612 0x190c3be8b290f32 0xa343d88bff0f02 0x25bc00481ab0e5a))) (q (q (w 0x2f2c2c48d110eee 0x1cb468987cd0f16 0x1dd44e580090356 0x194e32987a51a22) (w 0x6ac39682a9055d 0x164463c42a98012 0x2a340c687c5036e 0x17d463f84db09ba)) (q (w 0x1e9415486210c36 0x1cac3cc800f157a 0x162432984ab0efe 0x284402a80530612) (w 0x6ac396828d0f62 0x1c84688877712de 0x1f320b4c00902d2 0xbdc14c81691736))))) (q (q (q (q (w 0x6ac396828d0f62 0x34443bb896f0012 0xd0c0c78c8482d3 0x1e64007834b0b92) (w 0x190c3be8b290f3e 0xbdc0b48d110f02 0x6ac396828d0f62 0x140c22442a98012)) (q (w 0x284432984ab124e 0x1ddc4b7828d0f62 0x240d5872d1a22 0x63c0c68960855f) (w 0x194e3cf8799001e 0x194c1a283111a3d 0xaa413f82af0b86 0x190c3be8b29036e))) (q (q (w 0x284417b81690f02 0x6ac396828d0f62 0x24688877712de 0x6ae3c085dc82d3) (w 0x1152154c4e50ba9 0x27d437f42af81b2 0x2a3629987c08ca7 0x2e6e66b84f30dad)) (q (w 0xf2a5e5c6e10479 0x139c33c4bd9869e 0xc2c08a82ec98ff 0x115a642c6090916) (w 0xa92552c5dd154a 0x14d2192c325019a 0x2ec4d74c8d83ba 0x33765ca8504935f)))) (q (q (q (w 0x24ae05d892b13f5 0x344607d8a8f0ce1 0x1eb2689c1910176 0x124c25f4d1f967a) (w 0xbb431185ff0c3a 0xc2c18c86f90f9a 0xa6415282f505ee 0x19cc338896f116e)) (q (w 0x5a4029805701f6 0x2405d81910f5a 0x1f413782f29a43 0x130c26584cd0ff6) (w 0x1f34311861b0c3a 0xc2c18683190df2 0x1eb40b480530012 0x300c4ad897c9a47))) (q (q (w 0x14f43da8369086e 0x3dc2f785eb058a 0x3469180bb0322 0x1222693c0091a3e) (w 0x258445184e1130a 0x108c262807d049e 0x1bd4220846f08da 0x3c00484ad17da)) (q (w 0xd82694c79f0f32 0x12241a4819904fe 0x2474321829b0546 0x1cbc57886ab0d6e) (w 0x1e6400787270e46 0x34a426e87ad0f3e 0x348406380cd0192 0x188c3e680bb0322)))))) (q (q (q (q (q (w 0x349c60183030602 0x2468f800d1a46 0x259c36840c98f5a 0x1bf414289e90692) (w 0x242f185e712ee 0x13946558b44819b 0x12ac25f84410baa 0x300c17a80cd0bfe)) (q (w 0x6440b4805300ae 0x11d43da8d230176 0x2468f800d0192 0x18842028b088193) (w 0xbac22088a30942 0xc0437a88c30986 0x12dc25c800d05ea 0x12ac68f8cad095a))) (q (q (w 0x1e7c3cc800f00ae 0xc2c064872102d2 0xc643e68317062a 0x243d6830d0df2) (w 0x240648721157a 0x2c2605d8100819b 0x9e410286fd03d2 0x33415183490376)) (q (w 0x1e0445b89670c86 0x6442ee87750efe 0x3dc1648019003a 0x2406487210f5a) (w 0x33629c85f08193 0x43c089817501e9 0x5d600d80190012 0x112428582ff0a11)))) (q (q (q (w 0x7a63cf8799001e 0xc3417fc2ed0df1 0x3d40bd82a50302 0x11440b48009018e) (w 0x16b41124d1f8f5a 0x285a690c26f00fa 0x6240864a17861a 0x34a61bb84529a4f)) (q (w 0x69a5fec30317f9 0x1e640078d2b8362 0xcb41794d2d8f3e 0x9d419c4d2f8442) (w 0x34ce135856a9a63 0x1be41758d210c41 0x154004830b061a 0x28b2690c7ad02d2))) (q (q (w 0x25e43da4a2d8b62 0x43423c84770e42 0x6c00c8009018e 0x30ba69ac0c90f4a) (w 0x2423c89510586 0x1b343c083431a1e 0x254600486b712ea 0x6345f6866b01b9)) (q (w 0xd0c69a822f0126 0x190c14b8299068a 0x17743bb878112de 0x31c08684790e42) (w 0x3c0048951054a 0x1eb43cf801b0032 0x254622880c90f4a 0xcfc141896109c1))))) (q (q (q (q (w 0x1cac3cf8799001e 0x31e2617c5db0efe 0x30bc2e285c9046a 0x25bc594829717fa) (w 0x16242ed87770efa 0xc5c69186210e42 0x244a8830b062a 0x14c0c98799001e)) (q (w 0x2f5c4614d238f5a 0x1e7c00780dd0cd6 0x43423b87b51816 0xa941a480c7031a) (w 0x249c45b872b0c86 0x1ddc3ba877f0f02 0x1eb400d80190bba 0x302e22880c90f4a))) (q (q (w 0x1cac69bc4ad09b9 0xda69cc5dd0efe 0xe842188d3b990e 0x11cc1b88369073a) (w 0x78c69c86f50882 0x42c23b82c70f6a 0x22dc15280c7021a 0xd043be877513be)) (q (w 0x242eb8c0b0bba 0x1e7c00d8019001e 0xc0406487a50f5a 0x1d8425f43418606) (w 0x2c7c30e85ff11e6 0xd043e484790c46 0x15c69182f51a42 0x1e9402981930f42)))) (q (q (q (w 0x119c08643418192 0x10c600d801908ba 0x343a22ec22105e5 0x14cc36b889b0eee) (w 0x1f1427d826f04d6 0x1be41968d2f05e6 0x1fec3d6816919aa 0x1394265807d00a6)) (q (w 0x11a400483410986 0x6c00c810d018e 0x64c1a084310baa 0x5a406487a500a6) (w 0x11e4450872088cf 0x5a42ea84e508ce 0x64c1a084310012 0xd0606487a500a6))) (q (q (w 0x1e940048479123d 0xa9435b8b108863 0x6c00c810d018e 0x14c0c980c90f4a) (w 0x1eb41a087cd0632 0x1f3418c80c90862 0x10c21a0c7ad0682 0x10c63d683190192)) (q (w 0xd5c04b8ba1023d 0x67c243848b142e 0x190c5fe82a50546 0x1aac35b86850daa) (w 0x25543c7878d0f2a 0x1eb43cc800f0632 0x1bd4256818902ca 0x43466f846d0882))))))) (q (q (q (q (q (q (w 0x2402980190036 0x3243d2834101ca 0x285c17a82fe88cf 0x1eb40b48009068a) (w 0x1e863118d0e85ff 0x257c3d0489b8012 0x18743d0c0090d9a 0x14c66f84670f9a)) (q (w 0x6400d810d02ee 0xd0406487a501ca 0x23944cb86fe923f 0x226c112877d0b4e) (w 0x247c50b86f905e6 0x1f3430e86210b12 0x5cc238837108ce 0x4340c48cdf02ee))) (q (q (w 0x14c00d80190012 0x1dc3d6816900aa 0x3243d2834101ca 0xd2c1f28c2e88cf) (w 0x61c0c4843705fe 0x11dc3da8165099a 0x1dd445b877d1652 0x25bc5fe87810c86)) (q (w 0x11e439085dd0eee 0x3943d6800908ce 0xf9606487a50682 0x8bc69a8bed0cd5) (w 0xa941a1818901ba 0x11443cf800f05fe 0x190c3ba88b702ca 0xa6405a82970f02)))) (q (q (q (w 0x1c842ee877712de 0x1eb4004846708f2 0x247e06487a50682 0x247c18c83e50f99) (w 0x1eb40b482ed05ea 0xcbc21887cc87cb 0xf961a0846707ca 0xf940998be70de9)) (q (w 0x1ddc49384770f6a 0x11e439083410bba 0x2406487a508ce 0x285c0c489508683) (w 0xd043d8830d05ee 0x1c842ee87810c86 0x1eb4004846708f2 0x1bfa1a0c0c90f4a))) (q (q (w 0x81c229853b0706 0x2d6c0f28c110f52 0x11f41a18279045e 0x3c004801d0e42) (w 0x272c3cf87990032 0x288c5fe87810c86 0x22dc15181990376 0xd043dc830d0eea)) (q (w 0xbdc3bb896f052e 0x310c1b043e58f5a 0x12ac17e81c103ce 0x188c16185ff0dfa) (w 0x1e64007800919b6 0xc2406487a50f3e 0x1ee402a8053059a 0xa6405a8bfd0682))))) (q (q (q (q (w 0x1eb417b82970332 0xa8c1f2847b0f6a 0x25bc4ef88b71446 0x1ddc3be8775124e) (w 0xd043dc80c90f4a 0x14ba0f3c7ad061a 0x1f045658a9f09ca 0x17a416186fd038a)) (q (w 0x2415181bb19b6 0x1eb418682cd00a6 0x1f2423d87b505ee 0x3243d281e70bba) (w 0xd9c1ae8d2c85fb 0x17fc37e84ab0892 0x2d466d86230586 0x25bc5fe82970532))) (q (q (w 0x1ed417e86b5124e 0x79c2ee87c908f6 0xbdc06487a50012 0x15402982cd0612) (w 0x22dc68f810c83cf 0x17743b287750312 0x3243d2801b0032 0x1eb418683410f72)) (q (w 0x14c166830905ee 0xc3467d42fd80aa 0xb0c37e82f70f5a 0x79c0ba82fd0f92) (w 0x2406487a50682 0xc0c0c7876482eb 0x5dc0b982fe83cf 0x115217ec1890326)))) (q (q (q (w 0x28a414b435d81ae 0xd0454a87b886c3 0x18842d8843a86cf 0x10c60eb853287cb) (w 0x13242638a2d00fa 0x136c25686f507ca 0x2429d83b90856 0xf9600f801900ae)) (q (w 0x119e32b83010431 0xdc41f28b9b0dfd 0xc2c1b380d708a6 0x272c3cf8799001e) (w 0x22dc511877f0e56 0x1c842ee87770eea 0x11f43d687b90012 0x22e414b43678682))) (q (q (w 0x28cc0e846578602 0x114c66b88b986fa 0x1e7c3cc800f1822 0x247e2ee87751396) (w 0xf94299832f1459 0x1f0429d845306e2 0x195c48f81cb07cb 0xa9415180d70376)) (q (w 0x272c0ba86f906ce 0x1e04321877f0e56 0x11f43ba88b71446 0x17743bb896f17fa) (w 0xd043dc80090e42 0xf921b3c7a90f5a 0xc5415181bb039a 0x5d437c87a906ce)))))) (q (q (q (w 0x1cac3ba89cb116e 0x2439085dd0efe 0xd0423e87ad0f72 0x27f44ae845486cf) (w 0x136a1f2c01b0032 0x247e5f688c3028a 0x1e7c3cc800f1146 0x288c3bf872b124e)) (q (w 0x1acc5fe8775116e 0x1ee42ee877712de 0xa8a4a8c7ad0682 0xf944a883150382) (w 0x1e941b381e3058e 0x1dd44e588b70192 0x1c842ee877f0e56 0x1eb41a087b90012))) (w 0x6cf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,12544231877068374728708),(5,927837191354343568),(6,14362493014),(16,1196039),(21,1196169),(22,10134634628),(23,11208376452),(24,13355860100),(27,145138219417609),(28,145140366901257),(29,145140367032329),(31,92369178460297),(32,109961364504713),(33,13423149193),(37,15089778950057228369924),(46,13758865594),(52,14942214005766452543494),(56,10671505540),(57,11745247364),(58,13892731012),(62,113261375897733),(76,1878015339741216787),(87,169328817414163),(88,462804125168054410030650213721834789060612),(89,56494644185553516849444606166612099076),(91,169328750338073),(96,10201768082),(97,10470203538),(98,10470228117),(100,12214902809),(102,1121523315305283753),(109,10256632915856673923090),(110,10256777031044749778962),(119,819742003801809042),(120,963857191877664914),(121,1004420376862851223),(122,963870386419851410),(124,1724912746170343449),(126,10201530373),(160,186938452066333),(161,175926021586973),(162,22817677389),(163,22817513501),(166,129660688624812113319378964),(180,1466501),(184,15495544262687186960406),(186,140199947444283),(201,10805821596),(202,10805821592),(203,10805805208),(209,15385025933329542971427),(211,12629004707941658114783833872163454980),(213,3539065),(220,1400997),(231,10846928735012546469922),(232,10847144907794660253730),(233,10847144912193109418018),(238,100067236446375),(239,126455515512999),(240,126456052433063),(243,8120680477),(244,881516071572998191781100355602),(246,983013855503596981728575774744),(253,65289669010055928265121957),(254,8120918041),(264,7017978669840536462358482102829060),(267,17614096474918247351157474233877225490),(269,7010609527555657932954),(270,8781713157803979694253),(284,126941195826498353548836900),(285,1450155),(286,12027736546106405347394),(299,1333126515751460900),(305,1196037),(318,61146719138570880019747796696910839812),(324,97318457409704),(325,11879694508),(329,14647012052442963558404),(340,14094319715),(343,188022327271455),(367,851278747542061227),(368,8191345281054270775475),(382,11806735950827450572862),(383,96721076151658147108864032),(400,210015244214319),(401,210015244214303),(402,1396185707164459033),(416,14429896837),(428,15385025950923876761667),(430,188022327271443),(432,1441321209576136736),(435,1148554258985435269),(438,1638597),(439,1671365),(450,12027664488512367419458),(451,12027736550504854511682),(452,9408915964909761839248),(457,117661570236615),(458,126457663258823),(459,126458200178887),(461,1585317651268821061),(463,12101455968956655894536),(481,11275329595),(484,1058466323385409690),(503,21475319839),(511,140752253984965),(517,520009945262988431917185308998007185784836),(521,15495760461860801429574),(523,1896059428487593992),(536,8781695141206178521257),(541,14027440332),(542,14027440328),(543,14027423944),(557,846849518089026347398855147542),(558,8670825501388973662362),(563,71950509692393369080550081174222176291),(580,210015244378174),(584,1810577),(601,22817759309),(615,139652943790294),(617,1144036915261587631),(623,486439342659993632),(638,27985289308),(676,15534036572138132701275),(701,118780983649254736360767492),(718,8523702375),(720,572013783364001862),(739,1657454962382864432),(742,3539042),(751,2924665),(773,210015244632123),(775,227057674862654),(783,140203706269759),(787,14351864145614343290884),(788,9187532510326904512532),(789,14499438098204019703812),(790,1769969080590188548),(791,14647012050793696116740),(792,195720318345257),(793,14794586003383372529668),(794,14942159955973048942596),(795,14794631044877875544068),(796,15089787958356128956422),(797,27985150025),(798,69826371182662),(799,65289927187904618030112904),(800,172627486793754),(801,3547457),(802,136349173669998),(805,3252489),(806,14315015698961427202052),(807,118788325313782835046383620),(808,14610163604140780027908),(809,1540357526196510793),(810,14942204997467551956996),(811,175942530482221),(812,14351918195407746891782),(813,1582216129875072045039775274549252),(814,14610172612439680614406),(815,1582161660512826952449269436645382),(816,15827747808692906000451),(817,1612347497383649353),(818,15532599903513553174595),(819,3473506),(820,3186967),(822,3252503),(823,10293580449398241935364),(826,3449113),(828,6577381446),(829,3547417),(830,3186971),(831,3219739),(834,3448930),(835,3506274),(836,3514711),(837,3514715),(838,10883921301251450601476),(843,3449129),(844,3481897),(846,3547433),(847,3186987),(848,1153058409308414153),(850,3547451),(852,495455339551440964),(853,3449141),(856,3547445),(857,20669898793),(859,3449143),(862,16711917713),(863,25301082167),(864,3416379),(866,3383643),(867,1196049),(871,3023169),(873,21542699040),(874,3416411),(875,3416162),(876,3219787),(877,3285323),(878,3187015),(880,3252551),(881,3318087),(885,25704325207),(886,23019380846),(887,2695479),(889,3187019),(890,14630928474),(891,12212041833064035303428),(892,12483444794),(894,11275485224),(895,15436234854),(897,23958356004),(898,7248560196),(900,9408681751339450286230),(902,15705358435),(904,231454446207017),(906,10201743384),(908,13422968904),(909,15704670314),(911,17046847614),(912,16644194424),(917,3514721),(918,12215009334),(921,8121049124),(922,187473981096004),(923,22079569988),(926,197369720045648),(928,197370860912702),(929,8191322758108935610527),(932,562164749229097570219611947317471586861060),(933,3416427),(935,3481963),(938,1603340847884378153),(943,3023201),(944,999919528296767686),(946,66524614721568),(947,8523817015),(948,279256165937184806),(949,463903750927867945),(950,1071985919098699949),(951,109963175854134),(952,1441184870067265577),(953,1121523314298650777),(956,9150512897751291920504),(957,1071983720074985604),(961,923340188796805266),(962,74962182506741867878875302),(963,7932955736791659724947),(964,50582904184902),(965,1540331688143544453),(971,1004420376862843026),(973,1004420374849577106),(976,176488865325189),(990,1144036915261096068),(1000,1144045712428490966),(1001,855786745819873430),(1003,1477220814649892889),(1005,195720318378052),(1007,210019204644991),(1009,13355929156956256485450),(1011,1153061708111863998),(1013,14966989000),(1015,972895731106070660),(1017,8781708636061336756398),(1019,8781708649257959547066),(1021,1004422574141300882),(1023,1540278906014588953),(1037,981897980142665818),(1101,206725435089029),(1102,8560329690579088072873),(1103,7969961829224420925593),(1104,991330),(1105,14462598659850004201478),(1106,1582191371073917402547305542893572),(1107,2089281327771555914135819929124868),(1108,9187519002281500098761),(1109,9408897944465281007823),(1110,1067482314773233796),(1111,1071986469458731210),(1112,2941049),(1113,59380540604457),(1114,1153061706769293471),(1115,3383607),(1116,138849662660683214131357996978021152636932),(1117,188186834612586615306801168388),(1118,1541626551262151142884897198227460),(1119,1541626551262151142886546465669124),(1120,196819762864166),(1121,14499483139698522718212),(1122,140204444467390),(1123,3449189),(1124,8744815140767158894724),(1125,995415925716025476),(1126,53882244333604),(1127,128657424261157),(1128,129208120131762),(1129,20871348244),(1130,50583373946950),(1131,1396172513494884393),(1132,1396163717401862169),(1133,3481957),(1134,140753327759565),(1135,8191345281055680061587),(1136,20670750756),(1137,1148548761293119647),(1138,3481959),(1139,2941239),(1140,2089303614319446410256819423412228),(1141,8120664084),(1142,3088741),(1143,17181548747),(1144,1616818657256849444),(1145,1076469725167599760),(1146,199018987479082),(1147,9187383865151929393302),(1148,195720318345252),(1149,195719647010852),(1150,3383655),(1151,2941237),(1152,9187518998432269516950),(1153,2531449),(1154,188023401275471),(1155,8560329705974398525606),(1156,1396185707433091094),(1157,188023938146383),(1158,3514697),(1159,2523141),(1160,3383611),(1161,12282388625),(1162,66527836299334),(1163,195719982514212),(1164,9408825884121859932310),(1165,3088753),(1166,3383679),(1167,118789949816213272380178436),(1168,69827109437502),(1169,2924853),(1170,6789090952341407989793),(1171,3416405),(1172,7248560201),(1173,6174507033),(1174,28790358048),(1175,22884417556),(1176,2924885),(1177,59380205166612),(1178,3514709),(1179,3137657),(1180,15704662137),(1181,8120926276),(1182,8120664100),(1183,8080642293666678038678),(1184,60480052543526),(1185,1400642026651025416),(1186,2785285),(1187,23958618180),(1188,2531426),(1189,210563859578928),(1190,17047027771),(1191,25636626511),(1193,8053252101),(1194,25636626487),(1195,169337474547732),(1196,170432825581606),(1197,17180631101),(1198,6789090951241090211863),(1199,3449209),(1200,200560190634605774638665482244),(1201,175925887311897),(1202,4685968447310783823910),(1203,3514649),(1204,2548009),(1205,3416421),(1206,8523817070),(1207,3416373),(1208,2302073),(1209,2629941),(1210,3547447),(1211,127555698237573),(1212,8120926281),(1213,124258908332215),(1214,414375150746861588),(1215,927846537807249552),(1216,2531609),(1217,32987496521733),(1218,3137889),(1219,69825901330505),(1220,8781695141208057897161),(1221,1153061707843354831),(1222,1153061707843297487),(1223,1148521271623344282),(1224,8781695141208057634985),(1225,196821105041446),(1226,196819494158374),(1227,196819964190790),(1228,196821105041478),(1229,23891599365),(1230,47832782790681),(1231,1144019321196175518),(1232,8523702340),(1233,66527366266918),(1234,8080529691030267969683),(1235,153933305774088),(1236,22012305416),(1237,1121523864993988761),(1238,855786745484230717),(1239,4899282969),(1240,53882244374569),(1241,27984953364),(1242,204805),(1243,2892117),(1244,8191340772507713495187),(1245,27716673606),(1246,843781),(1247,4899282964),(1248,1616836251590639624),(1249,828762948696719399),(1250,2941285),(1251,1071985919501590726),(1252,22884876361),(1253,3383639),(1254,3449175),(1255,69824827408446),(1256,170428262178854),(1257,59380540866633),(1258,210015244632119),(1259,991237),(1260,1441212907815034912),(1261,210015244214327),(1262,170435509993527),(1263,3481929),(1264,8120729620),(1265,25637544063),(1266,8781695141208057831625),(1267,67103463630901187827941534),(1268,10330505466592283009044),(1269,1810629),(1270,70126220762173494508462216),(1271,1663173),(1272,1144036913717919918),(1273,20670021657),(1274,188023401275465),(1275,66527702040649),(1276,195720318304329),(1277,22817767449),(1278,1585455091161882656),(1279,25234964625),(1280,195719647010857),(1281,3383394),(1282,3088482),(1283,991339),(1284,8781690634857973596329),(1285,195720251195465),(1286,18790686742),(1287,8818439988574923710608),(1288,20670013476),(1289,153933305790472),(1290,23622975513),(1291,175925820317728),(1292,175926021677081),(1293,96723474268936069720817689),(1294,22817570841),(1295,175925551824927),(1296,210015244607591),(1297,170430141227039),(1298,77379443800617322860904580),(1299,13422960709),(1300,175924880646176),(1301,175926021562405),(1302,1148549312122437765),(1303,1582216129875072058551673668288516),(1304,175925887369241),(1306,824256599484973119),(1307,23891632196),(1308,572017629976780838),(1309,1121515618656460869),(1310,169337475473444),(1311,140204444582108),(1312,2547993),(1313,2287643980713353723912),(1314,7248560164),(1315,23891632205),(1316,12617359453),(1317,170428262178838),(1318,1396163717200535577),(1319,11806195463339110621221),(1320,202317387866160),(1321,202317522370633),(1322,139653681979537),(1323,13577299093585620426789),(1324,25636626539),(1325,210560637960224),(1326,66527702040612),(1327,175926021685273),(1328,1441221703773937689),(1329,17180762173),(1330,25636626491),(1331,70730351788228314702381210),(1332,15906717853),(1333,195720318378029),(1334,136355147096209),(1335,7181402185),(1336,15839494205),(1337,195720251195428),(1338,9187302805307043135638),(1339,25637150847),(1340,8560226109437798056007),(1341,8080624266071344644251),(1342,1121523313090568337),(1343,6369374852115496924540640952549399),(1344,17180762205),(1345,8523251547150365376681),(1346,23623073865),(1347,128658296758419),(1348,22817767497),(1349,202317522370601),(1350,8781695123062088835174),(1351,27716673558),(1352,1612349146650828835),(1353,14161191057),(1354,8120885270),(1355,6174613572),(1356,188022327271449),(1357,202326044966960),(1358,8121049161),(1360,12483436605),(1361,195728975347748),(1362,66526292525078),(1363,7969876225090996854855),(1364,25703448644),(1365,28790415382),(1366,23623073817),(1367,6174220310),(1368,753689),(1369,20669866004),(1370,1196177),(1371,50583373799449),(1372,162730472685576),(1373,196819964190758),(1374,8120926233),(1375,7969898771128894758983),(1376,1044961571750092945),(1377,56631023558729),(1378,27985149977),(1379,2810167),(1380,27717591127),(1381,53880969199657),(1382,3449191),(1383,3137895),(1384,3137847),(1385,69823149563942),(1386,8523276326),(1387,495452590436704297),(1388,13208364209366475661353),(1389,195719646969897),(1390,20669825049),(1391,1121523315238314129),(1392,1121523864994128056),(1393,23690469431),(1394,136349173669943),(1395,753737),(1396,124259512541362),(1397,25636626535),(1398,13577956699949817651248),(1399,140754602025023),(1400,3449173),(1401,124804301578351),(1402,193521496465500),(1403,196819762864198),(1404,1121524415823224872),(1405,20670021673),(1406,9187446923243293974664),(1407,1121476027580071960),(1408,8523817063),(1409,6789163017631221293095),(1410,572017633063821353),(1411,202317387923497),(1412,153933775577096),(1413,70730351788226115544768659),(1414,202326044966953),(1415,170434436251703),(1416,28186763326),(1417,193520221102105),(1418,495452590436966470),(1419,495452590436966473),(1420,3449161),(1421,28186476617),(1422,51509674140279809521464314398301536260),(1423,140204444598494),(1424,69824827285529),(1425,69824827482185),(1426,23891632169),(1427,1612349146651091017),(1428,3481969),(1429,233653603532848),(1430,22952861783),(1431,65287897892914880188579864),(1432,1148548761561784510),(1433,202317320757289),(1434,8523669574),(1435,1040487),(1436,2941271),(1437,855787295843999891),(1438,5838921753),(1439,9445854480257496055977),(1440,71032767638504118662086810),(1441,22012305478),(1442,186923151335444),(1443,1153061708111864030),(1444,71032767724088456044175514),(1445,614088383898493834126666432648),(1446,7010605019008228188314),(1447,140202632265839),(1448,1148547113099706558),(1449,1153058407294771353),(1450,1044962122310475847),(1451,60755311598650549368701076),(1452,7248633929),(1453,170427993694255),(1454,9777071615334374490116),(1455,170435510722615),(1456,391851654179504153),(1457,1071985919434211494),(1458,170431751839791),(1459,130307832791211),(1460,8781713157805590569165),(1461,8670825501939333480621),(1462,8154316667875466035357),(1463,855787295844024467),(1464,1062978720179642575),(1465,202868419051582),(1466,8523251548799699968169),(1467,128656686538949),(1468,1409189),(1469,8560293671679284551816),(1470,20670013481),(1471,2150128559605563465813169839144966),(1472,21542436884),(1473,8523309097),(1474,126458199302230),(1475,3416167),(1476,3088487),(1477,900767758927708167),(1478,128657827389637),(1479,2785357),(1480,252562438029986288850331385860),(1481,6577152041),(1482,17181671533),(1483,3137634),(1484,69825565515831),(1486,29923681371371338769514500),(1487,1153058409375260825),(1488,10441154401987918348292),(1489,1032545359131655478444669681668),(1490,118759605084293),(1491,1148549309102055482),(1492,1153058407294886041),(1493,8458611583518269317304675373039620),(1494,2883601),(1495,195720318099492),(1496,1144014369366466619),(1497,180333329301511),(1498,1338772741642229448518014897012740),(1499,175926021685289),(1500,123875410563966681466545386598760192196612),(1501,1153058408234410137),(1502,8120655913),(1503,118780983649272328546811908),(1504,131406002454727),(1505,8633675265726562885705),(1506,3137857),(1507,22817759257),(1508,121510666272957),(1509,14647174204573161676866),(1510,23690182724),(1511,12212086874558538317828),(1512,128656283091025),(1513,202317522141225),(1514,7932955736791659724953),(1515,23622950985),(1516,12175256455500821782597),(1517,17115392637100354808231985657279463428),(1518,8191327264458147291289),(1519,1612349146650714147),(1520,4665206772184756009858194104090628),(1521,202318663213129),(1522,1153058408301404313),(1523,22817759305),(1524,6174310425),(1525,2695449),(1526,1769965783800217604),(1527,3137851),(1528,9445791415016285667460),(1529,195720318058537),(1530,8120664105),(1531,24696963149),(1532,12101424440460393652249),(1533,7600842276523323031684),(1534,2523165),(1535,20670013469),(1536,2883613),(1537,4161241113),(1538,75264192528649149941842056),(1539,1153058409308299417),(1540,128657222557782),(1542,3088699),(1543,8120926227),(1544,20106155578099720460747616279288922116),(1545,56493771962711792333906370367485689860),(1546,136355146301539),(1547,19864559633),(1548,4685778901166925887904199184875652),(1549,8523364151435908554902),(1550,8523364151435908800665),(1551,6174507028),(1552,4161232921),(1553,27038928882457232248535300587749578342955208458244),(1554,27918327870),(1555,462796979918535004008360628671263985942532),(1556,14500672089999947202564),(1557,2941026),(1558,22817767443),(1560,9187478468235586101401),(1561,10441199443482421362692),(1562,188022327042067),(1563,1071985919501590694),(1564,7969961814929762885765),(1565,193519348686880),(1566,188022326992915),(1567,25234964487),(1568,1878035133500973082),(1570,1270064574820999191),(1571,8191340775807120760985),(1572,22013345799),(1573,12101564055897871294532),(1574,8781690634857772146863),(1575,990912328639266975),(1576,67405362877754689415446675),(1577,190221618995229),(1578,1414224295399751739),(1579,23622918173),(1580,175930383753241),(1581,124259512279187),(1582,22817767453),(1583,2785309),(1584,202317521879085),(1585,23624130633),(1586,3448935),(1587,15533698868694855499863),(1588,175926021677097),(1589,9482693929058885583050),(1590,230905965142041),(1591,12101528030949210136644),(1592,9187550532427432255689),(1593,22952468567),(1594,7969822189045649948808),(1595,1544778657552711748),(1596,24482445145825900224364548),(1597,109962437730344),(1598,10256777031044749778965),(1599,6912925766),(1600,188022327418947),(1601,202317522116677),(1602,945890769034245238156711133275),(1603,9777116656828877504516),(1604,1193513826516074500),(1605,175926021586969),(1606,71939609680754869359984808),(1607,23891386409),(1608,27985272935),(1609,210015244607550),(1610,22951944199),(1611,23891632201),(1612,24696963089),(1613,876585),(1614,210022426263679),(1615,20737196052),(1616,71939794188743398412320967),(1617,28253708329),(1618,20737515561),(1619,130304812990620),(1620,175926021685295),(1621,2793570),(1622,8120664089),(1623,180333329285137),(1624,75264192600692997936677000),(1625,170427993677846),(1626,819740354534367378),(1627,1148544913002586302),(1628,3416099),(1629,3448867),(1630,9408686257138436554922),(1631,28253323300),(1632,117579473290159396143366150),(1633,3023205),(1634,196270208417833),(1635,1342104577746755623),(1636,66527836340304),(1637,855786745484386458),(1638,279256165936971796),(1639,8154307660125851435165),(1640,2547810),(1641,846779546229489727),(1643,17115575191167699038926681480905146372),(1644,3800470679781103681558),(1646,1603422219597004868),(1647,14966595740),(1648,140754602434716),(1649,860289795624386715),(1650,1541633978902386855166546592972804),(1651,170849024859902946555495235588),(1652,34088887386148),(1653,25703448649),(1654,21475344413),(1655,841827034553727050306499428356),(1656,1121515067961442473),(1657,6577422361),(1658,9187528014428490023111),(1659,34088887328804),(1660,66527702040617),(1661,4161241129),(1662,2008146737596386213003116612206596),(1663,245135098992517561557031370756),(1664,1153058408234295449),(1665,162730472685604),(1666,233648972677156),(1667,1751954682080706564),(1668,20671078420),(1669,107599305108412568095129618),(1670,968384434159001702),(1671,25234964626),(1672,391830761445179412),(1673,5838675990),(1674,169331032367140),(1675,227071968452628),(1676,8781713157805590405295),(1677,169341972348948),(1678,1657495094422855727),(1682,8191322758109136625814),(1683,7969682573058819293217),(1684,188022327468105),(1685,1541626550355567458638367574507524),(1687,9408897926320587399322),(1688,1144045709810909342),(1689,8781713157805590306983),(1691,23623065632),(1693,188180185631259202587132502020)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108574,get4 s2108574 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108574 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32cc1a480c71a4d 0x6c00c831516b6 0xf963d680c90f4a 0xa9406382fd0219) (w 0x1e94029801b0032 0x2fb217ec7ad0192 0xbb445182f506c2 0x64c0b989fd09ba)) (q (w 0x3c063810d0312 0x1e64029801b0032 0x3243d281690f3e 0x1cac4e5877712de) (w 0xc2c1f28a230efe 0x1e04321836705fa 0x1eb42ee8775116e 0x240ba86f90e42))) (q (q (w 0x272c22a83410f72 0xd043dc85dd0eea 0x33821b0c0090e42 0x23121b3c0530c46) (w 0xd0407a87970302 0x8921f2c3610012 0x12fc17985fb0ab6 0x15c03b84c902fe)) (q (w 0x23160b4805500a6 0x1f437f85af1785 0x162421388c5145a 0x2546004861b0c3a) (w 0x1014451862d1595 0xa8c03e80d70382 0xc2c196832f054a 0x1e6400782f512a2)))) (q (q (q (w 0xd043dc8a230f3e 0x1bf43da85e70f5a 0x42c086847b0586 0x3243d2801907ca) (w 0x1be41b083670036 0x1f02519c00902ea 0x131c0e286190b62 0xcbc25f82a300fa)) (q (w 0x25442ff830b065a 0x1bf4519805300ae 0x11ec2f382c30f6a 0x641f2810d0216) (w 0x3243d287ad0036 0xd841b383410f72 0xf9600481750df2 0x1ed430d8a2d0ca5))) (q (q (w 0x434085847b0bce 0x1e9400d801901ea 0xd9c1a087b90192 0x1aec344800906c2) (w 0x231430e465387ca 0x1872462c5e70c36 0x241a087971136 0x1e5e1f289750f02)) (q (w 0x1e5c08688c50215 0x3243d2801b0032 0x5d437c836106ce 0x1722329c6530012) (w 0x226e1428797886e 0x27d454648c58b12 0x77446286190846 0x179c2f487b50dfa))))) (q (q (q (q (w 0x434085847b0586 0xcb4197807d01ea 0x1aec59486890ca6 0xd841b383e50d72) (w 0x6400481750df2 0x1ee406487a50036 0x164c4b241758682 0x14cc37f837b038a)) (q (w 0x240f182c70bd2 0x1f3418c83410f72 0x11f21b0c7ad02ea 0xe4c1b087a90586) (w 0xd0406487a50732 0xd9e288845286c3 0x272c37f860d0546 0x1dd429d891d116e))) (q (q (w 0x1c8416385dd040e 0x64004801d08f6 0x1eb418c80c90f4a 0xd043dc81750f9a) (w 0x194e1a0847c87cb 0xd861f283610f69 0x42c03d826704e2 0x3d419c8d31021a)) (q (w 0x6c00c80090326 0x5d406487a500a6 0x70432d48c58682 0x2ff41518d2917ae) (w 0x1adc4e6872b0d66 0x18343c787930d56 0xb0c37e83610b12 0x241f287b50ca6)))) (q (q (q (w 0xc643cf8799001e 0x1ee43d681750f9a 0x42c0b280790682 0x6400d8181021a) (w 0x23140bb80c90f4a 0xf963b3872086c3 0x241b082890586 0x1eb40ba87cd00aa)) (q (w 0x6c0c0810b00ee 0x5dc06487a50032 0x6ac3904289918a 0x77415182c312ea) (w 0x5dc08582890376 0x2446280770302 0x3243d2801b0032 0x1eb40ba87cd0632))) (q (q (w 0x1adc3c789548357 0xc640dd8ad28513 0xd860ba87cd0f5a 0x1f041b885890a65) (w 0x1e3c4fa84530c1a 0x194e35d86b70d12 0x14bc1b884e50cf1 0x1acc0f447678a66)) (q (w 0x2bc435586430282 0x18343c78795118e 0xda40da87670b12 0xa8c06b81c50f82) (w 0x1ed437e8653054a 0x2423d82c30bd2 0x1eb418c80c90f4a 0xd043dc81750f9a)))))) (q (q (q (q (q (w 0x1eb400483e506c2 0x1f320f4c1750f9a 0xd863d681750d7e 0x1eb40ba89550f99) (w 0x1e5432182fe87cb 0x6240c9817307ca 0x6415280c70216 0x6ac18c80530036)) (q (w 0x1e940f481750f9a 0x27620d5c7ad0192 0x230c08588a30312 0x195c30680c701b2) (w 0x50422a8d2917ae 0x1a2439586cd0f1e 0x1aec35b892712de 0x11ec3da81ab0d6a))) (q (q (w 0x7a41b085dd0f92 0x1e6400d8019001e 0xc6406487a50f3e 0x1ee40ba87cd0f5a) (w 0xa243d640c98682 0xbf20d5c1750f9a 0x6ac1f287950c86 0x5d43e683190192)) (q (w 0x17041a540c98f5a 0x6ae1b4844c82eb 0x73a0f4c2530685 0x66414b42898d1a) (w 0x7a612e81e885fb 0x1ec417b8a4f1421 0x39c16542ff8656 0x3240b482b30576)))) (q (q (q (w 0xd0418582fe8683 0x1bf42eb80c90376 0x190c3bb896f0012 0x77c15d42ff8f02) (w 0xf960dd82ba86c3 0x14c004849b0ff5 0x170613981de8937 0x1f2329c27103bd)) (q (w 0x1882346c3310666 0x99c14546bf8656 0x16b426386208ecf 0x2a0c3b382048f5b) (w 0x115c3dc47fb83b2 0x14d406383710722 0x23160648169056e 0xc2c1588925068d))) (q (q (w 0xd1e064801b0032 0x249606481690569 0x744b2c5391961 0x19324ecc0c90032) (w 0x28b42e04a338972 0x1ee41bd8cd8949f 0xacc06380e70376 0x139c0648169056a)) (q (w 0x32423c8c38951b 0x64c0bb82b4953f 0x3240b480530206 0x2b4e18582b48207) (w 0x2d6e18d831d0cb5 0x14dc1b88b350dfd 0x1c6423a83bf076e 0x64270842b086e))))) (q (q (q (q (w 0x2a7c38a8191003e 0x27643d44b9b8012 0xd244c982850f82 0xad415b830b0376) (w 0x2b3432180fb018e 0x2e6c393872f0cea 0x2a7c38a80bb0322 0x2e6e00480c902d2)) (q (w 0x1224180827f1825 0xad41858a5f0692 0x190c07d80c7019e 0x1cbc5788675123a) (w 0x1e6400787270e46 0x2ec06481690f3e 0x1ee455884b90322 0x9fc63c44899736))) (q (q (w 0x297c1a483011787 0x302e0c88799001e 0xdc43e085370771 0x273456684531326) (w 0xc2c0dd8c0b0d9a 0x31c06782b5056e 0x3240b4801f0032 0x2421b87190856)) (q (w 0x12e424484e11a22 0x1ee405d81911562 0x52422444899736 0x11342c080b51a16) (w 0x1c3c4b5892717e6 0xda406386fd08aa 0x178c3da810b12ee 0x1e945d2847b0206)))) (q (q (q (w 0x645cd87b90912 0x196a244c0090036 0xa0c13f8599031a 0x10dc52885c309c2) (w 0x2ca439385fb0ae6 0x12dc25c8713139a 0x31c57384550956 0x40c3dc87b50216)) (q (w 0x640078a9f08f6 0x17bc3cf87990036 0x12ac66e4b9b8912 0x17541b48b4509ca) (w 0x3423a845f0f6a 0x25ac49389cb08aa 0x31c07d86730ce2 0x64405d81690012))) (q (q (w 0x2d144ad8a5e88bf 0x19cc33a89270d9a 0xbd452f4b458176 0x1d1c25586430bfe) (w 0x1bfc21b899312fa 0x2d144f487a913b2 0x240c880bb06d2 0x14f429b865293b3)) (q (w 0xc2c0dd89d90e32 0x1c5422f82b5056e 0x12242f785ed1736 0x117e00480c902d2) (w 0xc2c1958c210f61 0x1e6c30e44898192 0x11fa4ecc5ef08ea 0x27642f7861d08c6))))))) (q (q (q (q (q (q (w 0x3dc24482b50c46 0x1f3400480c902d2 0xcac4a8448988be 0x18624a8c6230192) (w 0x1f044688a2d091e 0x161c25584bf13a6 0xc242fe85ff0ae6 0x14c02b862312a2)) (q (w 0x42c071816900aa 0x11ec08187b90f6a 0x12243d28a9f174a 0x6c00c845f0f9a) (w 0x743fd41038192 0x3240b480550032 0x1e940c48b5688bf 0x1ec417b8cad068a))) (q (q (w 0xac44c987cd0656 0xc2c3b382050376 0x15400d8019003a 0x190c3be88e50192) (w 0x2422f86ff0f02 0x1f4265879a8913 0x1f3431081830f16 0x75428a89930b12)) (q (w 0x139c06480090376 0x14fc24489250566 0x3240b4845f0dfe 0x1dd44e5877d11ca) (w 0x2408187210bc2 0x1f42d488c488bf 0x13e41598329064e 0x7ac38d86f90376)))) (q (q (q (w 0x6d41428b2516fa 0x5a422f86fd0a82 0x1ddc4b7896b0192 0x1dd44e5877d0d32) (w 0x2408187210bc2 0x2ff435988be88bf 0x13b427583ed089a 0xda447d8a8917e6)) (q (w 0x6d43cf8799001e 0x1acc05d8c228913 0x1e7c3cc800f0536 0x283438a448f836a) (w 0x32400480c701ce 0x268c06389c28f17 0x1e6e064816908ae 0xa543d283471519))) (q (q (w 0x139c47d89b30176 0x76410686ff04f2 0x190c24487a90412 0x1e044b5892712de) (w 0x741b485e10eee 0x40c39080c90032 0x1f214ac45f0012 0xd1e0648329064e)) (q (w 0xd0a244c68d0191 0x1ea4321820d04f2 0xc2c2ee8bf50f02 0x40c3908019003a) (w 0x1ec400482f708be 0x31c1c682b5068e 0xdc44cc84570f82 0x1dd44e580c902d2))))) (q (q (q (q (w 0x1c842f0877d11ca 0x1f0200ec0090206 0x16242c9871b138e 0x10ac2e58bd30aea) (w 0x7c00c80090772 0x3434006468d850a 0x1a341b8801d1332 0x17843be8b2911ca)) (q (w 0x1c8422f89770dfa 0x268a00ec0090206 0x122437f82b30376 0x241b8838b071e) (w 0x187a346c0c902d2 0x1c542c48c8b0832 0x10ac23b8bd30876 0x15c34683b90776))) (q (q (w 0x24142801f0032 0x15b419582228d1b 0x1ec20c84150c42 0x1c6c21d80c900aa) (w 0x2f4c2b985750b12 0x15c1dc842b0b96 0x24142801f0032 0xad41c6848880af)) (q (w 0x115c3cd80c70f82 0x1a343dc805706e2 0x3240b4801d0f9a 0x1e0432187751396) (w 0x1bf42f0877d1652 0x40c390845f12ee 0xa543da401d8012 0x9cc699401d803a)))) (q (q (q (w 0x273422a405783be 0xa5607682ba8207 0x5a403b80ed06c1 0x2d340ef43618192) (w 0xd0628681690682 0x1c5405d89ad053d 0x5a40da83410582 0x2437e801d0192)) (q (w 0xb045e387148683 0x24d43bb85e10f92 0x3241a086af12de 0xd8409c86f5003a) (w 0xd0600480530a1a 0x1f3422fcb871849 0x3241a0830b0656 0x122617b88b28683))) (q (q (w 0x1ec4346c4e71725 0xd0600486fd0682 0xdc41568b4f0a25 0x139c261846b08da) (w 0x1f3237ac4410192 0x1ab447286f514c2 0x7416087150d96 0x2b2c38c84750192)) (q (w 0x1f2400484e705ee 0x2df44b787770bc2 0x258c37e46f58f62 0x1bd437e479b8012) (w 0x89237ac3410012 0x32f4137807d0f5a 0x1c543d0879b05ea 0x188452782bb01ce)))))) (q (q (q (q (q (w 0xcac26183610c3a 0x24286816900aa 0x1561a086f50192 0x6d41b0c96f0535) (w 0x1e2c1f285148f37 0x2ec3cd86730e7e 0x1bf427381690e2a 0xe521f2c0090192)) (q (w 0x39c623847308ee 0xd041f284410192 0x39c1f2478b8a1a 0x1e2c03d81df0576) (w 0x1e2e064850d02d2 0xb043d0c9af0e29 0x23943be85e10f92 0xdc41c585130f6a))) (q (q (w 0x1e2c1a382ad08e6 0x2437e84e7003a 0x1bd41a084410192 0x1ddc4b588fa855b) (w 0x1c8423b85d90f6a 0x6d416080e7021a 0x32400d801907ca 0x2437e84e7003a)) (q (w 0x13041a3805319be 0x6e37a8341055a 0xab61f58365091d 0x1543e685930035) (w 0x1561bd87d68037 0x6ce14081b303d5 0x245c47d896f0559 0x176467c81b50eee)))) (q (q (q (w 0x7406482c10e42 0xab600486fd09ce 0xb0438a80bb0f35 0x1a643be85e10f92) (w 0x7406480090d2a 0xedc2f483b88683 0x114c27083710856 0x1c6400e801f0032)) (q (w 0x19cc387872513d2 0x1c5405d81910f36 0x1bf400e80c90582 0xf9600d87b90012) (w 0x1c642298abf09c1 0x1c54240819100aa 0x277c4e5872b055a 0x1df43ba877f12d6))) (q (q (w 0xf9439085d90eee 0x1bf400f80190682 0x6e00d87b90012 0x11ca02ac0c70575) (w 0x131423642ad872a 0xc040db829e8683 0x192401d89a687cb 0xfae1b583691186)) (q (w 0x2ff44d9879f001e 0x259c4b780bb07ca 0x78c2ec87770efe 0xafc39082bd0e2a) (w 0x24064801d0036 0x2ff41f589b28037 0x2ec3cf800f12de 0x7415f8d0e87d7))))) (q (q (q (q (w 0xfaa247c0090192 0x123c3bb877f12ce 0x11d41dd43eb8f52 0x14dc00f8019071e) (w 0x16240dd8c368deb 0x2c942e481eb0e36 0x6c3e08009050a 0x641df842b036a)) (q (w 0xd843ad8695003e 0x14dc14d86ad11b6 0xb2c00483690e32 0x1f0400e80f703c6) (w 0x2ec1f581b50036 0x17ec2768aa28033 0x64407d80cb0c4e 0x12e432680190bce))) (q (q (w 0x1bd43dc89fb0956 0x1c6414d86ad11b6 0x241b5836906ca 0x1f043cf8799001e) (w 0x3dc0f182cb0036 0x6d41b08673003a 0x2ec22680bb07d6 0x2ec1f581b5125e)) (q (w 0x1bf41408a308033 0x25bc3658777091e 0x2400c830107ca 0x5ec07840198176) (w 0x2a2c5778342803f 0x31c22c4281850a 0x14d415d87b906e2 0x6ec17f84f90b4e)))) (q (q (q (w 0xa1459281eb0e36 0x25ac00d87c102d2 0x1dd44e5877d0d32 0x25bc50886f90656) (w 0xb0439085e10eee 0x1e9415e86fd036a 0x24064801d0032 0xbb424d85d485ff)) (q (w 0xa5a1f5c4f902d2 0x1f041f5848f85ea 0x25bc50886f90036 0x1bf40da85e10eee) (w 0x1e941608721057a 0x24064801d0032 0xaf45fa86fc87d7 0x643d282c10e42))) (q (q (w 0xbd400480c9003a 0xaec0dd8d028937 0x126c176813901c6 0x1df434c816900a6) (w 0x1ddc4b78a110df2 0x6d416087210bc2 0x643d282bd0dfa 0x14e00480c9003a)) (q (w 0xa6c181836b117d 0x13b427586b3052e 0x1e6400785070a16 0x102a24dc1b50f3e) (w 0x7ac14f827b017a 0x6ec17a81890366 0x4cc15d82ed030e 0x1e64007816501c6)))))))) (q (q (q (q (q (q (q (w 0x1df434c81690f3e 0x1dfc3958775123a 0x1f340da8a110df2 0x17843bb896f05fe) (w 0xb0439082bd0dfa 0x643d28009003a 0x16ac68c400f8192 0x3c03e416989f2)) (q (w 0x126c2b98b7102d2 0x6c3e083eb00a6 0x25bc50886f912d6 0xb0439085e10eee) (w 0x1e9415e86fd036a 0x24064801d0032 0x14bc1c68544801f 0xaac1a385a90a6a))) (q (q (w 0x6c3e084f9001e 0x1ddc4b78a110df2 0x6d416087210bc2 0x643d282bd0dfa) (w 0x3e00480c9003a 0x3c3e284e90dad 0xb0439085e10eee 0x2400e80190f4a)) (q (w 0x6bc14d40098192 0x660678454801f 0x6e0e182570a29 0x228c0f582311185) (w 0x1d540d3401d97b6 0x6c00e405391f2 0x762738d2b00a6 0x24141c083cf0cc1)))) (q (q (q (w 0xdac1b288ba80a7 0x32618e860c80fb 0x16242c9877b0dfd 0x13e42d3853482d3) (w 0x5a60048168834f 0xa2a118c153026d 0x8fc16f427b848a 0xbfe2ef8a3685bf)) (q (w 0x112a1a3c8b10cc5 0x55417743eb99de 0x192401d440b82c2 0xf940808c290937) (w 0x1e742efc0bb0322 0x139c501466180fe 0x1dd429d881f0deb 0x2446447558bba))) (q (q (w 0x1e6600488ac8f17 0x232a02fc00900bd 0x243f7479f8012 0x1dee004877a8f4b) (w 0xba018c0090061 0x2403a402f8012 0xb6004802c80eb 0x1ef2038c00900e1)) (q (w 0x2403947a98012 0x1ec60048c1880e7 0x28923dac00917f5 0x245f847b98012) (w 0xee4028836e8013 0x1ef6044808f06e2 0x26243e0c453102d 0x272c49c84f90b4e))))) (q (q (q (q (w 0x81a3e2c5e10eea 0x207c4d181bb16f2 0x22402787bd0f8a 0xd3422947bd811a) (w 0x1f26141865a8f8b 0x22410385e90409 0x1d7452947cd811a 0x139c2c48515159a)) (q (w 0xcac18447d78ae6 0x7843f7c04f009a 0x17fc29c806d0c36 0x204c3eb86bd0bc6) (w 0x6ec29c881f0a7a 0x30604f80c08faf 0xacc15b818101e1 0x12dc26d47fb8ba6))) (q (q (w 0x2c38a48ad886a 0x1b6c34147159006 0x26dc22546db879a 0x231605e8c011177) (w 0x14b227fc4ff052d 0x5428548c98062 0x2c39648cb802e 0x75c29749179016)) (q (w 0x228c31686d6924b 0x103c0b6809504c2 0x1b54243848b0c12 0x53e0a78138881f) (w 0x586200816100bd 0x17124a8c4450e59 0x246e14285db1236 0x1d5a4bbc2910e59)))) (q (q (q (w 0x194c15a47578c72 0x15d42a54653856e 0x26b615f85ec934f 0x176c3be88e51325) (w 0x114c1b78aa69367 0xdbc1df49c380a2 0x23c044805113b3 0x228c3168ada93d3)) (q (w 0x1fc3ce859b0b32 0x201c1ad86050f9e 0x29dc15d4a258a76 0xeda516c5271226) (w 0x32c4058a2d144a 0x23c04480d1019e 0x2aca512c0c7103e 0x2894401810d015a))) (q (q (w 0x14ec403808b0112 0x25bc4b580c7103e 0x17643ba891d0eee 0x272c22a8b0113d2) (w 0x3d24f4c5d90eea 0x289608981110136 0x113405680bb165d 0xda4493808b0112)) (q (w 0x27a440985d90eee 0x253a4f4ca95018e 0x1ac5124a2d923a 0x432527c08b0112) (w 0x694056820716be 0x22c044893d0532 0x22dc3bb896f011a 0x1822529c5db0eea)))))) (q (q (q (q (q (w 0x300c4014a5f972e 0xbd467d88070586 0x161c2ab861b0616 0x17bc2fd804f00a2) (w 0x14122abc6bd0bfe 0x10dc1b485c31986 0x18c44e2899894c3 0x14f41db880706e2)) (q (w 0x2241b78a611026 0x13e440f84e5011e 0x2bcc02780510b0e 0x17ec2b985571056) (w 0x129a2abc5eb0d7a 0x296c3064a77826a 0x202c40183190322 0x205c23780eb01c2))) (q (q (w 0x18f42e78371154e 0x207c55a836f15e6 0x180427c882b05ea 0x15cc2ba88230c46) (w 0x296e2ab86bd00a2 0x207a546caf30c09 0xedc28f83711332 0x2a560478089077e)) (q (w 0x2a5447287911519 0x2a7e311882a952b 0x1441b78557152a 0x29845798a9e952b) (w 0x139452d8a951026 0x24d450e45578aae 0x28fa52dc3690e72 0x207c27c8a550b0e)))) (q (q (q (w 0x205c21b839d06f6 0xda452d880308f2 0x155c39c890d009e 0x17fa51fc0510d7a) (w 0x2442f1807d12ae 0x18a427c8ab51582 0x27ec05d84b9089a 0x11d423d88171006)) (q (w 0x24d43588a3f1026 0x1fc3ce87390e76 0x255e2ab86bd0f9e 0x178c4038b950c61) (w 0x155c35e8ac10a7a 0x15cc4fc4a3f903e 0x2bcc31e4a5589ca 0x1af42fd86231056))) (q (q (w 0x28fc409837b14aa 0x18f640b881f12ae 0x28fe41188cf14e5 0x17ec2f385e30419) (w 0x14242b981b5100e 0x18f45bc8a3b0a0a 0x13c4ab8a3f09f2 0x1af4272808d0112)) (q (w 0x38415645578aae 0xbc231ec5cf08ee 0x23b42844957826a 0x6ec10348ed8bb2) (w 0xaec0fb82b4947f 0x180417a834294ab 0xa6252dc5730b7a 0xfac03e84470296))))) (q (q (q (q (w 0x141447c8ab50122 0x13943e7807f0f3a 0x1ddc4b7892712d6 0x52e2ab88270bb2) (w 0x18bc37984ad00a5 0x2f405a86510c9a 0x151c224844d07da 0x233c2818235035e)) (q (w 0x13943e7807f0f3a 0x272c3bb89270efe 0x155c41385d90eea 0xbd42ab8827127a) (w 0x52c24885730c02 0x23c04483b7102e 0x14341cb805106de 0x27d4409405380de))) (q (q (w 0x17643ba89cb00a6 0x14e2ab8827102e 0x28425181fd1035 0x173c036806b00de) (w 0x7f62488557104e 0x2ad2467c4ad1035 0x2ad20fec80303fa 0x14c2e7846d01c2)) (q (w 0x14c2e7846d03fa 0x2445fe807c83fb 0x15cc28288f9156a 0x25ac3e7807f0f3a) (w 0x209c2ec877712de 0x1132539c4e50aae 0x30c600809100fa 0x1e7408680ad147a)))) (q (q (q (w 0x22c044807f009a 0xaec1644a3d8f9e 0x17440c883450616 0x2a5640182f50aae) (w 0x201c10281a51279 0x2a5415b880b038a 0x29cc30082f5147a 0xdc423485190376)) (q (w 0x23c0468089076e 0xdbc24885d109ca 0x249c0fe805300a2 0x1df4472877712de) (w 0x1e04321877f0e56 0x7f62ab88270bb2 0x1ddc4938a1d1005 0x28f62ab88270bb2))) (q (q (w 0x6d4403853f14a5 0xbd451e80e71016 0xda423785730c02 0x204c1ca88fb13f2) (w 0x17643bb896b03fa 0x12442e784e500de 0x14c2ab88270a1a 0x1dd448e8a8c83fb)) (q (w 0x28f62ab88270bb2 0x25e20bac17509c1 0x18f440984c3119e 0x1b4035806f08ee) (w 0x20ac55a80530a1a 0x7f42ab8827147a 0x200c0c8817480a7 0x15cc30082f500a6))))))) (q (q (q (q (q (q (w 0x1e0439586430296 0x155c41385d90efe 0x155c53640538922 0x52e029881f09f2) (w 0x2241df851f076d 0x207c028836f011e 0x27da0a5c14b00a6 0x13e441184e50aea)) (q (w 0x52c4098053103e 0x2d82029c557104e 0x14b440581bb06e2 0x14c29c8a7d0f9a) (w 0x7f605d89328297 0xd0a2abc2850695 0xec080463d95da 0xc6c2d186068f9b))) (q (q (w 0x237e22288de919f 0x1f22499c0c70219 0x1fc3ce87c984fe 0xb042f849f78f9e) (w 0x44404d80c2947b 0x22c044804d0226 0x14b40ec85448137 0x14c4bd4a538a6a)) (q (w 0x14e40f0820494db 0x19642cd85c894e7 0xdc1bb864713ee 0x22b41d2839d031a) (w 0x1b24373814109c2 0x1fc38087230eb2 0x14b2546c4370f9e 0x162440f83710a72)))) (q (q (q (w 0x272c30689f508a6 0x192254ac053123a 0x2a545464aa397da 0x293c23d881306d2) (w 0x202c18c80f70586 0x200a527c81703c6 0x202c40b8a4f1642 0x10bc19289f6949f)) (q (w 0x30042708349086a 0x1e5435b872b0c86 0xc644aa878f0f26 0x78c33049f78322) (w 0x27de4fb880a951b 0x200c16184790135 0x202c5728a4f13ee 0x2ad409a82228137))) (q (q (w 0x202a4fbc06d009e 0x2de41064a4f92aa 0x2a9e5b98a8a952b 0xbd467d4abf8b1a) (w 0xc0463c4ac18bfe 0xd241a18b07031a 0xa142cd8a5b0286 0x124418c87cf0f3a)) (q (w 0x1e5432187911652 0x202c04d8807149e 0x18042b98aa6949f 0x202c18c834305ea) (w 0x201c1428a4f0922 0x183c364409b8136 0x293c40583190136 0x40e081878e8137))))) (q (q (q (q (w 0x139c0e287410a29 0x1604326460f8632 0xa344a6880e949f 0x18042b98a8a94b7) (w 0x2a9c17a8bb6954f 0x190c3c88b290922 0x209a553c6070f2a 0x2a9c4038a7d1242)) (q (w 0x11044bd4aa78136 0x110469b881a95b7 0x2b96036806b00de 0x2b945368c59101d) (w 0x1e4c3ca872b0c86 0x114457f81910c0e 0x2484413809b0542 0x12dc00e866094db))) (q (q (w 0x200c55880190196 0x115460089c308f6 0x204c3e7807f0f3a 0xe0c1c08817103e) (w 0x2b3439589f50a26 0x19d434b86ab139a 0x1e3c3c988c715e2 0x209c53688170c1a)) (q (w 0x2a9c40f84e71242 0x2bfc0c88ae4803b 0x2ec55940cb902e 0xb0415f8803100e) (w 0x32c22a80c7056a 0x1e4c35589cd0e56 0x14c2ea86050f1e 0x26c146830b0542)))) (q (q (q (w 0x191400e8313101e 0x114c1b88a52803b 0xe2065c0530732 0x7bc46186458c92) (w 0x6ec40382850366 0xdc429685350a76 0x1e7460088ad08a6 0x1df434c805300fe)) (q (w 0x1dfc39587751396 0x204c00e85890bb2 0x248407b84809243 0x272c22889e90196) (w 0x742c485d90eea 0x1822065c8270136 0x3ac0554921863a 0x15ac2208ab513ee))) (q (q (w 0x208c25680ad1036 0x13a42b984fd089a 0x1bc1b488fb175e 0x25ac029806d00d6) (w 0x201a4e1c28d124e 0x14d429d81bb1a06 0x270c409838f1312 0x6a405949c380a6)) (q (w 0x6ec40385990366 0xe3c4c485350a76 0x14c3e7807f0f3a 0x1df434c8777124e) (w 0x6a600e85890bb2 0x29420d9c42d1895 0x19643268235045e 0x204c1b48bd70366)))))) (q (q (q (q (q (w 0x1e7460089c30352 0x2ca43bb87cf00fe 0x1cac3be89df0d32 0x26c2c485d90efe) (w 0xc4c407831d003a 0x18240658817104e 0x209c2ec8775123a 0x72065c01d0b36)) (q (w 0x32c40f81a98b26 0x6ce2c9881e8197 0x13b4316868f03a5 0x25ac34c850903d6) (w 0x2d422a870f0e26 0x6d408589bf018e 0x22c044879d1526 0x175440983690f9e))) (q (q (w 0x166c15080530ee6 0x296c1608807050a 0x32c0d4881f14fa 0x6a6301809b003a) (w 0x23220e9ca7d0365 0x207c2ea8537088a 0x2ac4256881b0b26 0x1ac03781d314b6)) (q (w 0x1624301805300da 0x200c04d801d0196 0x179c15a42358352 0x200c4d78806885b) (w 0x6a611a88130352 0x32c00e81d30135 0x19ec58441a98352 0x6a457f81910de2)))) (q (q (q (w 0x8d604d82a10196 0xda411a843717f1 0x14c6388813006a 0x2bfc40b801d0b12) (w 0x26c15080cb0352 0x74c403801d0366 0x7604d801d0196 0x205a04dc943054d)) (q (w 0x14d41b8838f0ffe 0x272c39988230b4e 0x7441585e10eea 0x188c2f540cb80a6) (w 0x13a436b870e8353 0x169c1b8882308ae 0x14dc40b852f0a62 0x14c00e882b15be))) (q (q (w 0x7942ba85c48367 0x16242d388071046 0xe3c29885350a76 0x2ca44e58455102e) (w 0x32c2f0877d0eea 0x20ac0dd81b3104e 0x205a065c053003a 0x6ce1b8838f08ae)) (q (w 0x74e29a85a71271 0x15d43998b2914ad 0x178440388230efa 0x209c29d85890b4e) (w 0xe3c56f85310a6a 0x14c0dd80d1102e 0x32e065801d1056 0x15d42e28ca30eb9))))) (q (q (q (q (w 0xa142c485a71046 0x29f429b88070a5e 0x796029801d1056 0x14c00e81d31055) (w 0xaec1858a1a83a7 0x74c0d98913018e 0x1dd43c089cb0c86 0x20ac0f288270bba)) (q (w 0x6ec065880b003a 0x1d744638a0a8197 0x10dc27485750b86 0x16242d3882303a7) (w 0x7441580cb1026 0xd457c882683cb 0x2c644af83a30bba 0x79429a83710a5e))) (q (q (w 0x204c21b81bb00a6 0x1d5c2d241e58196 0x7943938a14846b 0x32e0658813086e) (w 0x79627681990a0d 0x1dfa2d2c9f70945 0x6443abc5e1125a 0x52c40b47ff886e)) (q (w 0x14bc296846103e6 0x17ec2c385a70c32 0x14431185eb0bda 0x744158053009e) (w 0x26bc40385390922 0x27620a5c7ff104e 0x2b7c29b88170c52 0x7ce047808900a2)))) (q (q (q (w 0x204c0f98939104d 0x27620f9c0bb0296 0x22402889890902 0x1dda314c053011e) (w 0x201c0da85dd06c2 0x3dc2eb86290a76 0x169c05d814b1026 0xd8600e882b03e6)) (q (w 0xa6c314c9bb0d4d 0x2b7c40b81b50176 0x209c29b852d06e2 0x14c0a5881306c2) (w 0x7441581f30b4e 0xa9c56381b28fff 0x201c53e880b01a2 0x14dc40b852d0ffe))) (q (q (w 0x169c1b0882715be 0x74415805303e6 0x32e0a588130196 0xe520a5c3710f81) (w 0x62c3e641b380de 0x6dc61480b10c92 0x1fc3ce863111f2 0x1dfc4b389270f9e)) (q (w 0x1ddc4b780bb001e 0x2c6065881f0bb2 0xf6426184410b49 0x2c42b9856b0ad2) (w 0x208c0a581b30732 0x144c12f85950b16 0x1bc02883710a32 0x20ac24884e700a6))))))))) (q (q (q (q (q (q (q (q (w 0x272c3be88e5003a 0x32c40f85d90eea 0xee454685408297 0x15d4411856913de) (w 0x14c04780890ae6 0x1ddc4b789270bae 0x32c2ec877f12ce 0x18c4330418b8732)) (q (w 0x259c49383990316 0x1ddc4b7814b0efe 0x52e065881f0bb2 0x2ec0a581ab1025) (w 0x52e2ec8777124e 0x2ec50e8503053d 0x25bc493849114e2 0x2c20c5c5d90eee))) (q (q (w 0x170c2e2842f04a6 0x2aec59484e713f2 0x207c2ec877d11ca 0x15cc0c540b18196) (w 0x2c60a585890162 0x17b42f787d70409 0x204a0a5c08d0112 0x3441dc8cd906f6)) (q (w 0x17ac51d8817072e 0x22403781bb03ee 0x32c40f84e7011e 0x289a037c80b06b6) (w 0x23404482070a7a 0x23c15f806e811f 0x141440381a50296 0x74415863111f2)))) (q (q (q (w 0x15cc065881f09ce 0x2c441386230bf6 0x1be00e882b0922 0x74415862313fd) (w 0x23e03788db0efa 0x1bc39d86b113e5 0x23c24885ff05ea 0x23e18b834480df)) (q (w 0x2d45ae40b1831a 0x13b427580cb806e 0x1e744fc8bf30356 0x52e1b4806f0f9e) (w 0x22f20c5cd170535 0x14140db81af09d6 0x1e7425b84470a16 0x6ae05a87cf00fe))) (q (q (w 0x33f20d9c9270891 0x1f449e8a5d0602 0x6ac0d9836b06ca 0x1f3c03f879d016a) (w 0x110448c41ab92d6 0x209c3aa87bc83e7 0x204a12fc01d1056 0x192401b825f1352)) (q (w 0x6ac2bf85811186 0x1bc03f879d0316 0x1df44ef89270eea 0x2ff415082c703c6) (w 0x209c2ec877712de 0x52c64480368317 0x1e741b48437074a 0x249c4b5806f00fe))))) (q (q (q (q (w 0x52e3be89df0eee 0x205a0d5c37f0a25 0x31c1b0c0e708aa 0xa140f581bb0576) (w 0xa341958807036a 0x200c0c5880b057a 0x272c3be869900de 0x7441585d90eea)) (q (w 0x2df4403418b904e 0xdfe0378803057a 0x287c30089611619 0x70417a82f905f6) (w 0x1fc3ce8771050a 0x190c3be8b290f9e 0x204a285c80b0f02 0x285c0c7825f0296))) (q (q (w 0xc34151850b100e 0x62c407837f1016 0x22dc3bb896f0922 0x17643c086430eea) (w 0x2384085414b904e 0x8120c5c2a5018e 0x234044804f16f2 0x2a6c300425f8296)) (q (w 0xbd4181833b12c2 0x42c05683e50532 0x1fc3ce82a7018e 0x200c3e7808b0112) (w 0x1ddc4b7849100de 0x1dd445b877d1652 0x6ec413814b0bb2 0xa8c18b831504be)))) (q (q (q (w 0x1dd445b825f0376 0x62a03fc8270bb2 0x200c0458089036a 0x22dc3bb896f00de) (w 0x209c0a585d90eea 0x3d20c5c07f100e 0x169c29a8b3b08ca 0x2b440f810b0226)) (q (w 0x208c0dd81c505ea 0x2c940f5893d0536 0x22c044806b036a 0x25ac037880300a6) (w 0x1df434c877712de 0x209c150814b0bb2 0xc2c03f8807050a 0x20ac0c5830d101e))) (q (q (w 0x2a8414c407f803a 0x2a4c2ea4113851a 0x25bc02980ad0226 0x1fc40585d90eee) (w 0xd844054113904e 0x272c08580c700fe 0x44c41385d90eea 0x200c0a5808b0112)) (q (w 0x7454f407f80de 0x29cc106411380fe 0x234044806d0586 0x1b603f806f1006) (w 0x22cc40f87e70b0d 0xb645bc806d100e 0x13c02680510612 0xbd42fd85731226)))))) (q (q (q (q (q (w 0x7441586230bfe 0x17ea026c07f0d7a 0x1fc35e85730226 0x3d43f782b2809f) (w 0x42c23c87d7014a 0x1ac16185ef0bda 0x1bc401808b0112 0x13402985d50bfe)) (q (w 0x20ac03f86bd0bf6 0x1d741404051803a 0x201c0da8cbf0d9a 0x17fc17a804f00a2) (w 0x1fc00e882b0d7a 0x13402985d51526 0x74415807f0c46 0xa3419582b2803b))) (q (q (w 0x13e4c284da809b 0x1b9a028c18d145d 0x14e1bd839d1376 0x25fa035c67b0e15) (w 0x764448406d803a 0x2c3bd406f909e 0x28400f407f803a 0x2264f2807e803f)) (q (w 0x22e00e800b0dfd 0x32d2046c4f90e35 0x10741ca40f58142 0x52e13582228227) (w 0x1fda0c5c28d1979 0xd5c5ce425f884e 0xb661a98b908503 0x2f821b0c4e9134d)))) (q (q (q (w 0xa466b437f8f7e 0x1f600a807c88cb 0x2e8a248c0151a55 0xa3c3c3450b986a) (w 0x15f62be8a6a8b4b 0x245c017802d0575 0x198600e84cd0016 0x9cc35ec01d0f69)) (q (w 0x1dc60da8be88eab 0xdba3c3c18111e5 0x1e761dd83bd07f2 0x3ea3dac8d311b1) (w 0x2ec0c888d91482 0x9d42da47bd81a2 0x10dc63b89f48f83 0x186a3e6c37b06d2))) (q (q (w 0x16b430c47cf8b5e 0xcc43e747d78996 0x1fbe10785708f9f 0xe0c1c089751639) (w 0x77a3fbc6790b9a 0x119c14b47ff857e 0x1a8c55d81af0b16 0x1a406b88e90c5e)) (q (w 0xc5418b84550cba 0x1ac4472870f061a 0x1b5c3fb83830702 0x139c63f85cd0cce) (w 0x55c01e810e862f 0xaca233c193032a 0x30ac57b480383aa 0x202e1b28b1c900f))))) (q (q (q (q (w 0xfc620a83f10875 0xb220ac4e70a09 0x21d2407c01d0016 0x28409b48139686) (w 0x12840aa8136902f 0x60419a481f8952 0x209e0da88429047 0x1aa2415c3f507b5)) (q (w 0x14ba354c36906f6 0x273422948c999ea 0x23860ed852e91a7 0x31e2489c4750225) (w 0x7fc01f4919831a 0x83c12641ff803a 0x120601e8480925b 0x24e63268d1d0cb1))) (q (q (w 0x128a49ecb890bb1 0x205a4a1c18502fa 0x16cc310481782f6 0x258607582ba92bf) (w 0x14ba483c53b120d 0x10741ec497f8a72 0x173c0c18c50934f 0x9b411149a98ba2)) (q (w 0x270e1868b1c8447 0x1be24ecc2230ad9 0x31824f2c01d0016 0x1d044c949e98506) (w 0x9cc0ee47418b26 0x7ac19d829693ef 0x22dc34e86b10546 0x6d428487310e76)))) (q (q (q (w 0x205a19dc1c509ce 0x7cc25089f982aa 0x10844ffc4410952 0x14c43c3852e9417) (w 0x3ba3c3c01d056e 0x2856235847308ee 0x286e00e87990ad5 0xee41da847b007d)) (q (w 0x3ba513c01d0a6e 0x1d5415d4a2f8886 0x13243bc4a3b8c36 0x18fa3bcc01d098e) (w 0xc4299463f857a 0x290600e86bd0016 0xa5a529c38d0a65 0x295e0db88f9046e))) (q (q (w 0x1e623c5c01d0f15 0x7402f4799803a 0x23ce00e88f280bf 0xfa020c01d0081) (w 0x741c4403f803a 0x1e7e00e879e8713 0x2a507c01d141d 0x743d8400b803a)) (q (w 0x1ee600e87b88f63 0x582004c01d0011 0xba4111401d803a 0x9bc213800a82c3) (w 0x330252dc61b0c3a 0xf1432d40d381a6 0xc1c182805e878b 0x176c60682d294d7))))))) (q (q (q (q (q (q (w 0x13bc4504a6d8626 0x29ce2d9861a94e3 0xe4a481c9031421 0x2f042984a7d8a76) (w 0x139c4a44a8d8a5e 0x2a6e1428c8a9527 0x136a54fca1f18f1 0x2a862568369179a)) (q (w 0xbd417b898f10d1 0x2ad601787fa954f 0xfa563c30516d5 0x1bfa56fc2c1057e) (w 0xf5402f4ae5888a 0x2bb625184a1025a 0x203a577c1d9056d 0xaca579c5b10b66))) (q (q (w 0x14ca57cc1db0662 0x90c1454aff8a76 0x32586c20b0412 0x2e463c400d8016) (w 0x11cc22180708173 0x2cbe26680ed0a56 0x2d16075844308e5 0x19425a6c00b0e3d)) (q (w 0xccc14a4b4f8dc2 0xaec4b0802c852b 0x2d14265800a96bb 0x2d860768af296bf) (w 0x38e19980e30571 0xaea529c5b114a5 0x2ac25b5c33301d2 0x13345af4b73895a)))) (q (q (q (w 0x14ec5294b5f968a 0x38e15e80e29713 0x21a25c8c1d50571 0x76c4b04b9398d2) (w 0x2d725cdc28f0016 0xc429a4b5d83b6 0x2e6c0ed8b5d0ba2 0x33125aec4cd0996)) (q (w 0x7ca5cdcb250aea 0x27bc1dc4b9d805a 0x2e9613881dc9747 0x2ee257fc38f15fd) (w 0x24641a441198232 0x63c0c88d3a9233 0x201e27788069773 0x2aea5e6c29105e5))) (q (q (w 0x243434348b19162 0x1c121cec37b073a 0xce25edc57509d2 0x229c1514be184e2) (w 0x163404686fe97e3 0x17a0b4c1690b26 0xb743004bfb860e 0x29ac3004c0b894a)) (q (w 0x306651b8880981b 0x2132611c6250bf5 0x131c2524c29836a 0x21a450c88389857) (w 0x30de2778514985f 0x43c08881570185 0x55e5c9884a821f 0x12920a8c151026d))))) (q (q (q (q (w 0x17ea5c9c18502fa 0x310e2528c398c2a 0x311e13a826d0ad5 0x1ca625c3a706d9) (w 0x2740a84c51888a 0x205c0a98600813b 0x205a0a8c4d708de 0x312c0a84c6182a6)) (q (w 0x30e41b683b100f6 0x27bc62884a70942 0x1e0c1b7415180ee 0x111403a47838016) (w 0x31c626384a11873 0x2e4c63887831885 0x2e4c0a8833713de 0x14e4646415193de))) (q (q (w 0x4d43d287a88f07 0x11143d44c43894e 0xdb41d88c430882 0x302c2fd861513de) (w 0x21b20a8c15113de 0x3c21d8c86b05fe 0x1d45bb4c0b8142 0x31de03d833496ef)) (q (w 0x31fe4328a991061 0x2c524dac9b50f45 0x224c1bd84ef0b16 0x322644b887b110a) (w 0x21a2645c2d510d9 0x16dc03f4c8d8b26 0x11ac23c80f49947 0x111453b4cb188e6)))) (q (q (q (w 0x32ce005841f14ef 0x2dde46f8b770941 0x87613a821d13b1 0x5f403884450945) (w 0x5540be813693b3 0x5464f58150996b 0x32f627285350e19 0x1862660c8170951)) (q (w 0x13bc6554cd584ea 0x335e44a88910892 0x21ba66dcab1107d 0xac1024ce1929a) (w 0x1d86261876099df 0x225267cc21f0add 0x33f64a3893b146e 0x223a4dcc9b900e9))) (q (q (w 0x21aa685c5930b1a 0x1af415d4d0d8626 0x1802687c00b005a 0xe042294d1180ba) (w 0x343668686089a2f 0x34664f58d1106dd 0x11bc68fc0eb0059 0x348e30789169a43)) (q (w 0xb42693c31910a5 0x75c29a4d298d82 0xaf46054d2b8b66 0x343c0ea82b30576) (w 0x15ac135807e9817 0x1f9c2648611034e 0x343e5a884f916e2 0x1c2696c28f00e1)))))) (q (q (q (q (q (w 0x276c42d4d338262 0x34de2c98d3590d2 0x34e62b4826f0add 0x119263fcc7f10a5) (w 0x34f60e68d3b81ae 0x5264f081491275 0x216a69fc0bb13c1 0x215c21b885518de)) (q (w 0x155c4254c6f90aa 0xb4448886e69a83 0x174c01782ba9223 0x35161f788a29a87) (w 0x351e4f28a651699 0x21a269bcd370c09 0x110449f4d498626 0x2ec65d8886e927f))) (q (q (w 0xb23b1c90d0ec5 0xf0c4354d4b8142 0x350e2228d428787 0xe526a6c8170945) (w 0x35462368d4f8846 0x354e35e880f0571 0x27426aac31310c5 0x164c3054d57838a)) (q (w 0x356e16082b49ab3 0x212a6aec30d10b5 0x1dac4264d5f96fa 0x21826b0c85d111e) (w 0x21bc44988510ed6 0x359663488409ac7 0x134a6b3c5930c1d 0x16345cd44d380f6)))) (q (q (q (w 0xf0e4a683c31086 0x210c434833b10a5 0x15a469c85b89ad3 0xc6442f4d3980ea) (w 0x155e2ab884c9ad7 0x216a6b6c2e30949 0x1c46514d6f8632 0x2e6a651c07300ea)) (q (w 0x1dec37e871b0b12 0x11142e781511a1e 0x308c1b6853b1896 0x1c8417f871a9897) (w 0x35ce1ad84451ae3 0x15bc69c86111ad9 0x11142e78d730ad2 0x18042fd8c4b13de))) (q (q (w 0x14dc1b64c4b9a32 0xacc19d89169a73 0x1d40388ae50dfa 0x11142e9802f00e6) (w 0x5441ad85fb0bca 0x312c1b6853d1a72 0x27bc53b8d709897 0x14d269ccd1906b6)) (q (w 0x252a6b6c423084e 0x21324a5ca590b1a 0xe4a5fac89517ea 0x343c2d383a71662) (w 0x25b21d3cb7102a2 0x343e390871f02d2 0x343c6b8c2910ba9 0x2bb418286009a1f))))) (q (q (q (q (w 0x34626b9cc4b1a32 0xe9c27c8c4b1a1e 0xc6442e43a79a72 0xfcc096805e9a1f) (w 0xbfa69cc4a10946 0x29dc390871b06b6 0x34646258b77171a 0x15ba6b9cd73171b)) (q (w 0x35de2538d7585c6 0x35de6bb83f314d5 0x2d062e8849d1681 0x15b42dc86110bf5) (w 0x129c039807505c6 0x18046bb8b4114ee 0x312c68c81511ae6 0x310a0a8cb8d074e))) (q (q (w 0x17c31185e307e6 0x346418383050bf6 0x54630081511896 0x34e21d3c57510b9) (w 0x34643008151060a 0x255442e41519896 0x2d060ee8d6c87e7 0x2e3644789f51101)) (q (w 0x20ea621ca5907e5 0x283441c4c4b941a 0x2e365c688769a33 0x15d4274858d14c1) (w 0x21344d7883a9a73 0x2fcc4264d7390ee 0x109c2db4d778fb6 0x5464f581509af3)))) (q (q (q (w 0x228a10dc3050435 0x8fc13b4d7b831a 0x30a661488cc847f 0x1ca26bec3c319c1) (w 0x2cae21b82851656 0x11c2655ccab0891 0x1c826bfc031005a 0x1cc2da4d819276)) (q (w 0x174c24b8cca9b07 0x36161898bb0892f 0x2fe26c3c79710f5 0xc9c00547638ec6) (w 0xab640782ac97f3 0x25da6c4c11308e5 0x2c3904977851a 0x363613985b89b17))) (q (q (w 0x237a4abc29112ad 0x35ac44c4cb39966 0x363e68586069ad7 0x182430285931add) (w 0x364e47f82989b23 0x11b26cac12b0945 0x144a1d5c4730756 0x37c0164d9789e2)) (q (w 0x366e3a787909b33 0x292c0b58097114d 0x2f442e14d9d8c82 0x368621b887a9b3f) (w 0x368e05e8303053d 0x2bb26d2c3d50805 0x9c28c4aed8f3e 0x87c02f4da78052)))))))) (q (q (q (q (q (q (w 0xfb61f685049b53 0x168e0e185a31575 0xbb4175812d1b51 0x36a45638bfa9b53) (w 0x36a6204851297f7 0xd226d5c00b0df9 0x7c26d6c083010a 0xc9c6c54daf8072)) (q (w 0x8840054db18652 0x1d41ed4db3898a 0x24746a486089b6b 0x1af26dbc5d90eea) (w 0xdec1d14db983aa 0x36ee0438081102a 0x36f625181150c81 0xda6dfc2f70685))) (q (q (w 0x2141a54dc19a7e 0x13ec6b84dc38106 0x128453d84a49b8b 0x371e1e084a494f7) (w 0x14226e4c26d05d9 0x356441847038e06 0x372e5fe865a9ab3 0xeda55ac4451569)) (q (w 0x342c4b64dcd8876 0x373e31285fe92db 0x226e8c4411569 0x18943cf84bd0492) (w 0x83c17b8a6c9ba7 0x16242c98a1b10d2 0x15bc21085b894db 0x161411d82871436)))) (q (q (q (w 0x182c4ea88528adf 0x189425e80088b73 0x29b427288a09bab 0x26ce0dd89b294db) (w 0x29b44d9860b10d1 0x26ce01e8205126e 0x1dd448e8a6d0b71 0x9144d982bd0bb6)) (q (w 0x12f46e98dd5060a 0x26ce29f85410f3e 0x21a2536c4e714b9 0x240e0d28a6d1206) (w 0x16e2536c9b31b9d 0xaf42ed8775123a 0x91410245b98b26 0x26cc2fd42458492))) (q (q (w 0x16e458149b38c4a 0x2ca447285c51326 0x17642c9803d0efa 0x36dc29f85411206) (w 0x29b44d985730f16 0x1e6425e85fe8b73 0x17ea481c6250bfa 0x182a4d9ca6b0976)) (q (w 0x139c4368a6d972e 0x1e2c4d94b038b26 0x224448186251606 0x240e4b685b98b72) (w 0x240c448859d1129 0x1e3c30645b98b72 0x115409189cd02da 0x18dc06b80990d06))))) (q (q (q (q (w 0x25ac47c81b700fa 0x5b61b584e714da 0x240e25d8a6b0bf9 0x2af26dbc21f12ad) (w 0x304255ec8390956 0x253c6568add0466 0x2de1918321016e 0x16e45808abd1845)) (q (w 0x1e7c2c2896c8643 0x2af63c58dce8647 0xe140e780b502d9 0xd3437286910c5e) (w 0x10bc02586550ca2 0x264c0d781b704a6 0x170c6418da71332 0x23e420a8c990b8a))) (q (q (w 0x25ac59488e51336 0x164c27387770efa 0x12143cc813b0bb2 0xe64190857303c6) (w 0x5b64b685410a7e 0x3c05b8abd10d1 0x1efc3f8881d0176 0x1ddc4b78775123a)) (q (w 0x16e419188390bb6 0x223a007c16d0642 0x1dd448e800f14b2 0x2aa007c16d0bb6) (w 0xa3c07583ab0926 0x26cc58140b78882 0x3c44886250bfa 0x23e403e850482db)))) (q (q (q (w 0xc863c585fe839f 0x2c0c191c799097a 0x139c0e7496d8c4a 0x22444b6816c839f) (w 0x2fb424d416d801e 0xa0c33a8ac50202 0x28844a5878f0f1a 0x15d441287c70176)) (q (w 0x225444881e30322 0x3c2dc883d02da 0x3e2a0853f0732 0x2ffc508807d0891) (w 0x12ac4818c0f10de 0x25bc49387fd1052 0x5b62fd85dd0eee 0x23ac24dc0b500f9))) (q (q (w 0x105409d886f05ee 0x15cc3cc832314ba 0x17743bb896b02da 0x224c27387fd1052) (w 0x2184511888482db 0x8141db82bd08ee 0x2cc2ef883f007a 0x1f2c414839903c6)) (q (w 0x9e413f83710ffa 0x22dc4b385c515ee 0x249c4b78b2911ca 0x6dc0dd842b085e) (w 0x1dfc1ad81a5035e 0x33243bb877d0eea 0x177417f8a5d1162 0x5b444b85750b16)))))) (q (q (q (q (q (w 0x226429f85410c4a 0x3e007889309ce 0x165c55d82530b89 0xeaa059c8e51652) (w 0x130c23b8d7f01c2 0x18540b084a882db 0x16e6261861882c3 0x173c09a8b4912ad)) (q (w 0x12a41d58d889163 0x252e261818102fa 0x21a443289f510c5 0x20746dd881092db) (w 0x2af61988d8a9367 0x202a562cd5710bd 0x1fe43e38cd7120a 0x1b5c38786b5104a))) (q (q (w 0x202e44884e71106 0x2242580c3f50951 0x205c5334ac5958a 0x6040884a678756) (w 0xcc44074b0382ee 0x4465818111144a 0xeac4798a0b101d 0x2d2613a84411296)) (q (w 0x1872611c38111d1 0xf5c3b64b499692 0x21742c5827c9907 0x9f642087dd1012) (w 0x1d823f1c4ef0fc5 0x109450547618716 0x156409384a49417 0x36ee69984a899af)))) (q (q (q (w 0x218c432834710d5 0x1dc2da434790d2 0x2f4c4264dcf80f2 0x8413183ea9ba7) (w 0x37565088d810d8e 0x33926ebc27f1821 0x2e3c6168cb903ce 0x1ebc3f0880d1276)) (q (w 0x9e449641e7924e 0xbdc6df81a505a6 0x8a40f3892d9422 0x12ac3cf85f50bf2) (w 0x79e18586c112de 0x22ac08a864113c9 0xcc419981e70946 0x1b0430c86210616))) (q (q (w 0x17643c086430eee 0x24f443441e7801e 0x17e4185892c99cb 0x245a6ecc6190c42) (w 0x24f442d4ddb861a 0x37626eecce5061a 0x37746de879f0b0a 0x1b044b781e719ca)) (q (w 0x17643c086430eee 0x12543b641e7801e 0xb4224ac5cf0f3e 0x58c08a849f0fde) (w 0xd144758189015a 0x1ddc36085cf05ee 0x127e2ec87810c86 0x31521f6c3e907d9))))) (q (w 0x1fbe300856b05ea 0x1fbc3cc85f7093d 0x1b0418585cf19ca 0x188424a85d90eee) (w 0x79e00781e70c32 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,12544231877068374728708),(4,140753260478620),(5,113261375897747),(6,963883581633183830),(7,1144050660432199899),(12,188022327074841),(13,108209781791925588034134052),(14,130306960498860),(15,117658147291287),(16,1196039),(21,1196169),(22,1237138),(23,1368210),(24,1630354),(27,145138219417609),(28,145140366901257),(29,145140367032329),(31,11275534473),(32,13423018121),(33,13423149193),(37,15089778950057228369924),(38,1148520721666203814),(39,25703448656),(40,193141617416390632146481496068),(41,463918595744276548),(42,855784546461073431),(43,8707921675162345603239),(46,13758865594),(47,13691617436),(52,14942214005766452543494),(53,2793753),(54,113262516822174),(55,9150409311109021220904),(56,1302674),(57,1433746),(58,1695890),(62,2545817330752501710854),(63,8781690634858308944030),(68,71939646596776409353797790),(69,1035941175671111782),(70,127008827916394),(71,1441184869798641695),(76,1878015339741216787),(77,2029326516585909895176),(78,102265185853589),(87,169328817414163),(88,175925887426591),(89,233653469503535),(91,576946859539163205082763395219),(92,200560190634605772989733584900),(96,14161215637),(97,10470203538),(98,10470228117),(100,210015244632095),(101,163420175698353037527213981700),(102,1121523315305283753),(105,963211045192985778154459234310),(109,10256632915856673923090),(110,10256777031044749778962),(113,9408663729243554046105),(119,819742003801809042),(120,963857191877664914),(121,1004420376862851223),(122,100065961246871),(124,1724912746170343449),(126,10201530373),(129,25703407638),(135,7969822186296669520008),(136,5172549303713279510615029317836936),(137,126457461932231),(140,15121510078609214046209153087049875460),(160,186938452066333),(161,175926021586973),(162,22817677389),(163,22817513501),(164,8120729629),(165,102266125508775),(166,129660688624812113319378964),(167,981873240057274514),(168,129758010237125),(171,11806952137354264756286),(176,636378257294305665178062389419),(180,9798934639),(182,77077618169577488527204505),(184,15495544262687186960406),(186,1585442998010216480),(197,1148521271623344298),(201,10805821596),(202,10805821592),(203,10805805208),(209,15385025933329542971427),(211,1148547113099509926),(212,140204444549336),(213,13208364209366475857987),(217,27985150020),(220,1400997),(231,107598382906308073802039302),(232,10847144907794660253730),(233,7382851657),(238,100067236446375),(239,126455515512999),(240,126456052433063),(242,195720317820963),(243,5030626912197303227197557751365753),(244,175925887361063),(246,983013855503596981728575774744),(249,1148538315932745878),(253,65289669010055928265121957),(254,59380205166617),(255,101716705083529),(264,7017978669840536462358482102829060),(267,17614096474918247351157474233877225490),(269,855786745283059866),(270,8707921659766834151599),(273,105015844110507),(280,851282594758877330),(282,2555858464789129534723152861593606),(284,126941195826498353548836900),(285,1450155),(286,12027736546106405347394),(287,71938096881095543866368166),(290,6973698017312745242760),(299,1333126515751460900),(303,1058470172212977850),(305,1196037),(317,12685025454),(318,500934527718312655369971165519584879149060),(320,3652793136153727483908),(324,12628761323979081256974991411682344964),(325,11879694508),(329,14647012052442963558404),(330,9408807852129016660127),(340,14094319715),(342,569519521387309359252769194142),(343,188022327271455),(364,30830375736082308503060484),(367,103915862737067),(368,8191345281054270775475),(382,169328817528867),(383,8121049156),(395,3800421122589392420868),(400,1153051812507123899),(401,1153051812507115707),(402,1396185707164459033),(413,56629412683817),(416,8080646800015889784982),(419,70730646913609997017358394),(428,15385025950923876761667),(430,188022327271443),(432,199018987479114),(435,1540292102368976935),(438,1638597),(439,1671365),(447,569483248557709473859642834972),(450,12027664488512367419458),(451,12027736550504854511682),(452,1148549312122773662),(457,117661570236615),(458,126457663258823),(459,126458200178887),(461,1585317651268821061),(462,3800470679781775056964),(463,12101455968956655894536),(467,128655075156022),(469,8597182655677521797270),(472,1117021362931138618),(481,1144042960696180863),(482,145655974592827369775372087065332959723524),(484,1058466323385409690),(498,20669898772),(501,102762089178921758734991364),(502,195719647174733),(503,21475319839),(504,1712331),(505,1720503712730833002),(511,140752253984965),(517,995399983804268701),(519,69293757475227655877804535325673963524),(521,15495760461860801429574),(522,195720318345284),(523,1896059428487593992),(534,77682671366174216857993366),(536,8781695141206178521257),(541,14027440332),(542,14027440328),(543,14027423944),(557,846849518089026347398855147542),(558,8670825501388973662362),(559,8523669566),(562,2089303612203088261587729672962052),(563,65289410679062857648423062),(576,9150562459340311437449),(580,59380540596265),(583,20671078436),(584,188186834760201105790816354310),(586,1071985918763294931),(587,8154447284909244899501),(589,2545817330752703037446),(601,22817759309),(615,139652943790294),(617,139652943757487),(623,486439342659993632),(638,27985289308),(639,169332106354748),(645,1032545359131655478444669755396),(676,15534036572138132701275),(683,11806970141853008494624),(695,628944572835395723853338845340),(701,118780983649254736360767492),(702,23891632173),(718,8523702375),(720,572013783364001862),(721,1612358492499599401),(722,968378385838825619),(732,1153061708313092311),(736,131407075934375),(739,1657454962382864432),(742,3539042),(751,841892324332669875820286836740),(773,210015244632123),(775,572017632728244265),(783,140203706269759),(787,14351864145614343290884),(788,20737351750),(789,14499438098204019703812),(790,1769969080590188548),(791,14647012050793696116740),(792,195720318345257),(793,14794586003383372529668),(794,14942159955973048942596),(795,14794631044877875544068),(796,15089787958356128956422),(797,27985150025),(798,111232982473814757773639728),(799,65289927183393321821347976),(800,172627486793754),(801,3547457),(802,215509111078921),(805,3252489),(806,14315015698961427202052),(807,118788325313782835046383620),(808,14610163604140780027908),(809,8486331036855090610326),(810,14942204997467551956996),(811,175942530482221),(812,14351918195407746891782),(813,1582216129875072045039775274549252),(814,14610172612439680614406),(815,1582161660512826952449269436645382),(816,631416825583015253458940182582),(817,1612347497383649353),(818,15532599903513553174595),(819,3473506),(820,3186967),(822,3252503),(823,10293580449398241935364),(826,3449113),(828,6577381446),(829,3547417),(830,3186971),(831,3219739),(834,3448930),(835,3506274),(836,3514711),(837,3514715),(838,6912696361),(843,3449129),(844,3481897),(846,3547433),(847,3186987),(848,1153058409308414153),(850,3547451),(852,495455339551580233),(853,3449141),(856,3547445),(857,20669898793),(859,3449143),(862,113261375971486),(863,1148548761762881719),(864,3416379),(866,3383643),(867,1196049),(871,3023169),(873,21542699040),(874,3416411),(875,3416162),(876,3219787),(877,10441334570166161858626),(878,3187015),(880,3252551),(881,3318087),(885,25704325207),(886,23019380846),(887,2695479),(889,3187019),(890,3383399),(891,12212041833064035303428),(892,12483444794),(894,11275485224),(895,15436234854),(897,53880633655332),(898,7248560196),(900,9408681751339450286230),(902,15705358435),(904,231454446207017),(906,927837191354384408),(908,13422968904),(909,15704670314),(911,17046847614),(912,16644194424),(917,3514721),(918,12215009334),(921,8121049124),(922,187473981096004),(923,22079569988),(926,197369720045648),(928,69825901084710),(929,8191322758108935610527),(932,562164749229097570219611947317471586861060),(933,3416427),(935,3481963),(938,131405465313438),(939,8120827936),(943,3023201),(944,9408825884671951364297),(945,13614057454504576884761),(946,66524614721568),(947,12819243180),(948,279256165937184806),(949,463903750927867945),(950,1071985919098699949),(951,109963175854134),(952,6174351385),(953,1121523314298650777),(956,9408956492909703970936),(957,130857387704466),(961,616566079247609641456335503534),(962,74962182506741867878875302),(963,574474002033287802400930152614),(964,50582904184902),(965,130307900022971),(971,202317522083888),(972,15906726044),(973,27984732180),(974,1044953874296258696),(975,14832853164),(976,83572682203177),(978,118761685926034),(980,139652943757458),(982,1148547112294277310),(984,69823546725018708227637398),(986,3210012724991398977556),(988,1153043565163274450),(990,47832917008409),(992,1076488969238724799),(994,188022327386179),(996,193141617527008043445176549380),(998,6912925769),(999,1153061708111470767),(1000,1144045712428490966),(1001,855786745819873430),(1003,1153061708111732943),(1005,195720318378052),(1007,210019204644991),(1009,1630362445917511754),(1011,1153061708111863998),(1013,14966989000),(1017,8781708636061336756398),(1019,255045269985381617284002398212),(1021,64685316704144714168991890),(1023,9187514478338759835815),(1025,7010591510958326538409),(1027,7181492294),(1029,614088990132462182360209145911),(1031,113261375897751),(1033,1477307135037325382),(1035,102265051635863),(1037,981897980142665818),(1039,67103463608383188885553298),(1041,860289795624386711),(1043,102265856147493),(1045,128657693196491),(1101,202317522083881),(1102,8560329690579088072873),(1103,7969961829224420925593),(1104,991330),(1105,14462598659850004201478),(1106,1582191371073917402547305542893572),(1107,2089281327771555914135819929124868),(1108,9187519002281500098761),(1109,9408897944465281007823),(1110,2883661),(1111,1071986469458731210),(1112,71032767724088454567911571),(1113,59380540604457),(1114,1153061706769293471),(1115,3383607),(1116,138849662660683214131357996978021152636932),(1117,23690182676),(1118,1541626551262151142884897198227460),(1119,1541626551262151142886546465669124),(1120,196819762864166),(1121,14499483139698522718212),(1122,753693),(1123,3449189),(1124,616566079173800140566827688102),(1125,23891640325),(1126,53882244333604),(1127,210015244574767),(1128,129208120131762),(1129,28253544518),(1130,50583373946950),(1131,1396172513494884393),(1132,1396163717401862169),(1133,3481957),(1134,140753327759565),(1135,999920078253678739),(1136,8781695141208057634991),(1137,1148548761293119647),(1138,3481959),(1139,2941239),(1140,2089303614319446410256819423412228),(1141,8120664084),(1142,66527030706212),(1143,17181548747),(1144,1616818657256849444),(1145,131404995747998),(1146,199018987479082),(1147,9187383865151929393302),(1148,195720318345252),(1149,195719647010852),(1150,3383655),(1151,2941237),(1152,9187518998432269516950),(1153,1153051261811777723),(1154,188023401275471),(1155,8523413693780588830886),(1156,1396185707433091094),(1157,188023938146383),(1158,3514697),(1159,2523141),(1160,12138236856667090534426),(1161,9187514495933093601479),(1162,66527836299334),(1163,927841590474686518),(1164,6490571638195020065915256388501508),(1165,66527836340265),(1166,3383679),(1167,118789949816213272380178436),(1168,25636626463),(1169,2924853),(1170,8781695141208057569449),(1171,3416405),(1172,7248560201),(1173,6174507033),(1174,792376537183740426608500523067),(1175,22884417556),(1176,2924885),(1177,7969714099905478328343),(1178,3514709),(1179,3137657),(1180,4103759084610776780966226186021081914384891908),(1181,8120926276),(1182,991335),(1183,986406529182982294),(1184,60480052543526),(1185,990912328639176863),(1186,2785285),(1187,23958618180),(1188,2531426),(1189,631419848451025172784362283167),(1190,17047027771),(1191,25636626511),(1192,120410684702774),(1193,8053252101),(1194,25636626487),(1195,986391685037899923),(1196,170432825581606),(1197,17180631101),(1198,6789090951241090211863),(1199,1148544913472209071),(1200,7932955736241568268435),(1201,175925887311897),(1202,9187518980837935972488),(1203,3514649),(1204,2548009),(1205,3416421),(1206,12618608891992795988026),(1207,3416373),(1208,2302073),(1209,2629941),(1210,3547447),(1211,12550823990),(1212,8120926281),(1213,124258908332215),(1214,414375150746861588),(1215,9187550532427431878822),(1216,2531609),(1217,32987496521733),(1218,3137889),(1219,69825901330505),(1220,8781695141208057897161),(1221,1153061707843354831),(1222,1153061707843297487),(1223,1148521271623344282),(1224,8781695141208057634985),(1225,196821105041446),(1226,196819494158374),(1227,196819964190790),(1228,196821105041478),(1229,23891599365),(1230,47832782790681),(1231,1144019321196175518),(1232,8523702340),(1233,66527366266918),(1234,8080529691030267969683),(1235,119860459299015),(1236,1022439721631121555),(1237,1121523864993988761),(1238,1153058409375260841),(1239,4899282969),(1240,53882244374569),(1241,1477307135977652241),(1242,1245189),(1243,2892117),(1244,8191340772508049162427),(1245,27716673606),(1246,843781),(1247,4899282964),(1248,1616836251590639624),(1249,51509674140279809521450803599419424772),(1250,2941285),(1251,1071985919501590726),(1252,22884876361),(1253,3383639),(1254,3449175),(1255,69824827408446),(1256,170428262178854),(1257,59380540866633),(1258,210015244632119),(1259,991237),(1260,999920078253711519),(1261,210015244214327),(1262,170435509993527),(1263,3481929),(1264,8120729620),(1265,25637544063),(1266,927843789497942074),(1267,67103463630901187827941534),(1268,24696963117),(1269,1810629),(1270,70126220762173494508462216),(1271,1663173),(1272,1144036913717919918),(1273,20670021657),(1274,188023401275465),(1275,131403854708903),(1276,121508518387863),(1277,22817767449),(1278,1585455091161882656),(1279,77077212341207866380173498),(1280,195719647010857),(1281,3383394),(1282,3088482),(1283,991339),(1284,8781690634857973596329),(1285,77077839544019371282784442),(1286,18790686742),(1287,1076469725167837367),(1288,20670013476),(1289,153933305790472),(1290,549710364954050971720331018386),(1291,175925820317728),(1292,175926021677081),(1293,1071985919098437788),(1294,22817570841),(1295,175925551824927),(1296,210015244607591),(1297,170430141227039),(1298,534854781291855223646099546248),(1299,75264155603631956639121576),(1300,175924880646176),(1301,175926021562405),(1302,27717001295),(1303,7933050311282644942999),(1304,175925887369241),(1305,14315092277748352286724),(1306,824256599484973119),(1307,23891632196),(1308,572017629976780838),(1309,633902376736029476273035395222),(1310,1121523865061089433),(1311,8560081976655388672039),(1312,8781695141206715383966),(1313,2287643980713353723912),(1314,7248560164),(1315,23891632205),(1316,12617359453),(1317,170428262178838),(1318,1396163717200535577),(1319,14315164335341316472836),(1320,202317387866160),(1321,9408884439712907468966),(1322,8597038522895112151190),(1323,195733740118061),(1324,25636626539),(1325,9445881488109351452819),(1326,66527702040612),(1327,8523628606),(1328,60480388087881),(1329,17180762173),(1330,25636626491),(1331,318543013706612852211906151264424379760796),(1332,15906717853),(1333,13691756731),(1334,69826371141691),(1335,7181402185),(1336,8121049191),(1337,1153061707843092655),(1338,9187302805307043135638),(1339,990912328102273171),(1340,8560226109437798056007),(1341,67103500542403732950991004),(1342,8597223187524143866025),(1343,6369374852115496924540640952549399),(1344,17180762205),(1345,8523251547150365376681),(1346,23623073865),(1347,128658296758419),(1348,22817767497),(1349,202317522370601),(1350,8560329705974331408550),(1351,27716673558),(1352,1612349146650828835),(1353,2531431),(1354,8560118009301235474568),(1355,6174613572),(1356,188022327271449),(1357,175926021529625),(1358,8121049161),(1359,6490571636079399881589655332765700),(1360,6107562057),(1361,1193505031496794116),(1362,66526292525078),(1363,9408875406121816080445),(1364,25703448644),(1365,28790415382),(1366,23623073817),(1367,6174220310),(1368,753689),(1369,20669866004),(1370,8080637790615867154584),(1371,50583373799449),(1372,162730472685576),(1373,196819964190758),(1374,77078171513339708706111608),(1375,572016533485109289),(1376,140752252813353),(1377,56631023558729),(1378,93700901641122298884218921),(1379,1058450378587521197),(1380,27717591127),(1381,53880969199657),(1382,3449191),(1383,3137895),(1384,3137847),(1385,828762948696719423),(1386,8523276326),(1387,495452590436704297),(1388,13208364209366475661353),(1389,1017933926738911415),(1390,20669825049),(1391,136901614297225),(1392,1121523864994128056),(1393,23690469431),(1394,126458535764070),(1395,753737),(1396,124259512541362),(1397,25636626535),(1398,8670969634171383144620),(1399,8523224525002509721750),(1400,3449173),(1401,1148549312122437783),(1402,193521496465500),(1403,196819762864198),(1404,9408879910273146044591),(1405,20670021673),(1406,9187446923243293974664),(1407,8781690628810659405990),(1408,8191349784655307579546),(1409,7969853728537095381128),(1410,572017633063821353),(1411,202317387923497),(1412,153933775577096),(1413,70730351788226115544768659),(1414,8560118008201522495624),(1415,170434436251703),(1416,28186763326),(1417,193520221102105),(1418,495452590436966470),(1419,495452590436966473),(1420,3449161),(1421,28186476617),(1422,51509674140279809521464314398301536260),(1423,140204444598494),(1424,69824827285529),(1425,69824827482185),(1426,23891632169),(1427,1612349146651091017),(1428,3481969),(1429,194071184875561),(1430,22952861783),(1431,77077839584549566758051999),(1432,1148548761561784510),(1433,202317320757289),(1434,8523669574),(1435,1040487),(1436,2941271),(1437,855787295843999891),(1438,5838921753),(1439,9445854480257496055977),(1440,69823805015482680128946344),(1441,22012305478),(1442,999917328065290387),(1443,1153061708111864030),(1444,42540468471372006302786449463880261818),(1445,614088383898493834126666432648),(1446,1144027566728003710),(1447,12064512921968861904900),(1448,1148547113099706558),(1449,1153058407294771353),(1450,1044962122310475847),(1451,60755311598650549368701076),(1452,7248633929),(1453,2576059161281805723769204740505604),(1454,631421359645211193615417008303),(1455,9408807860375689478291),(1456,9408915964910835785879),(1457,1071985919434211494),(1458,170431751839791),(1459,130307832791211),(1460,8781713157805590569165),(1461,9408663734191356371091),(1462,8154316667875466035357),(1463,855787295844024467),(1464,1062978720179642575),(1465,745497),(1466,8523251548799699968169),(1467,70730351792736862400454843),(1468,1409189),(1469,8560293671679284551816),(1470,20670013481),(1471,2150128559605563465813169839144966),(1472,21542436884),(1473,8523309097),(1474,126458199302230),(1475,3416167),(1476,9408879922918737649830),(1477,900767758927708167),(1478,12618626915188338131050),(1479,2785357),(1480,7010591510958125162646),(1481,990912328102305951),(1482,17181671533),(1483,3137634),(1484,69825565515831),(1485,7382851625),(1486,1148538315932745874),(1487,1153058409375260825),(1488,10441154401987918348292),(1489,8560226110537645736072),(1490,105015575642279),(1491,1148549309102055482),(1492,1153058407294886041),(1493,8458611583518269317304675373039620),(1494,2883601),(1495,195720318099492),(1496,1144016572148334655),(1497,180333329301511),(1498,1338772741642229448518014897012740),(1499,175926021685289),(1500,22971214066318568870453252),(1501,1153058408234410137),(1502,8120655913),(1503,118780983649272328546811908),(1504,131406002454727),(1505,24482555826290342481674244),(1506,3137857),(1507,22817759257),(1508,121510666272957),(1509,14647174204573161676866),(1510,855786744947359891),(1511,12212086874558538317828),(1512,128656283091025),(1513,202317522141225),(1514,7932955736791659724953),(1515,23622950985),(1516,12175256455500821782597),(1517,876612),(1518,8191327264458147291289),(1519,1612349146650714147),(1520,1144019320927740062),(1521,202318663213129),(1522,1153058408301404313),(1523,22817759305),(1524,6174310425),(1525,2695449),(1526,1769965783800217604),(1527,3137851),(1528,51509674117993261889263134031764127748),(1529,195720318058537),(1530,1117021361723490364),(1531,24696963149),(1532,7600918848713782444179),(1533,8670956115124821647538),(1534,2523165),(1535,20670013469),(1536,2883613),(1537,4161241113),(1538,75264192528649149941842056),(1539,1153058409308299417),(1540,128657222557782),(1541,529900603504439915668638515355),(1542,129757137699003),(1543,8120926227),(1544,20106155578099720460747616279288922116),(1545,56493771962711792333906370367485689860),(1546,136355146301539),(1547,19864559633),(1548,1603410124566347844),(1549,8523364151435908554902),(1550,8523364151435908800665),(1551,6174507028),(1552,4161232921),(1553,2089303614319630877697556518928388),(1554,27918327870),(1555,462796979918535004008360628671263985942532),(1556,8633832889514162094148),(1557,9408830389920309264538),(1558,22817767443),(1559,11806952137353191014462),(1560,9187478468235586101401),(1561,10441199443482421362692),(1562,188022327042067),(1563,1612349146919657510),(1564,14698569935),(1565,193519348686880),(1566,188022326992915),(1567,25234964487),(1568,1878035133500973082),(1569,210022425870463),(1570,1270064574820999191),(1571,1062978719843868847),(1572,22013345799),(1573,1261136548725604374),(1574,8781690634857772146863),(1575,990912328639266975),(1576,14698569903),(1577,190221618995229),(1579,23622918173),(1580,175930383753241),(1581,124259512279187),(1582,22817767453),(1583,2785309),(1584,103916332343447),(1585,23624130633),(1586,3448935),(1587,15533698868694855499863),(1588,175926021677097),(1589,9482693929058885583050),(1590,230905965142041),(1591,99140403674553782354083894),(1592,1148538865957069002),(1593,22952468567),(1594,7969822189045649948808),(1595,932350138709885086),(1596,24482445145825900224364548),(1597,109962437730344),(1598,10256777031044749778965),(1599,12618536819004387033146),(1600,188022327418947),(1601,8781708649257691111597),(1602,945890769034245238156711133275),(1603,9777116656828877504516),(1604,9371999958215457046654),(1605,94909827262544455701856282),(1606,1035930177400332346),(1607,23891386409),(1608,27985272935),(1609,210015244607550),(1610,22951944199),(1611,23891632201),(1612,24696963089),(1613,876585),(1614,210022426263679),(1615,20737196052),(1616,71939794188743398412320967),(1617,1144042963716554898),(1618,20737515561),(1619,130304812990620),(1620,175926021685295),(1621,6577422404),(1622,8120664089),(1623,180333329285137),(1624,75263823593768775060996251),(1625,8117553783566612283539),(1626,995400533492850834),(1627,1148544913002586302),(1628,3416099),(1629,3448867),(1630,1071985367463542883),(1631,28253323300),(1632,67103463608383188885536919),(1633,3023205),(1634,196270208417833),(1635,1342104577746755623),(1636,66527836340304),(1637,855786745484386458),(1638,279256165936971796),(1639,8154307660125851435165),(1640,2547810),(1641,846779546229489727),(1642,1153061707239121071),(1643,591806976304193572902125428893),(1644,3800470679781103681558),(1645,139648178307164),(1646,1603422219597004868),(1647,14966595740),(1648,139650460352638),(1649,860289795624386715),(1650,126456320434234),(1651,170849024859902946555495235588),(1652,34088887386148),(1653,25703448649),(1654,21475344413),(1655,6789194545579406164114),(1656,1121515067961442473),(1657,6577422361),(1658,9187528014428490023111),(1659,34088887328804),(1660,8707921672961711890605),(1661,4161241129),(1662,136355146072132),(1663,245135098992517561557031370756),(1664,1153058408234295449),(1665,162730472685604),(1666,233648972677156),(1667,1751954682080706564),(1668,20671078420),(1669,128658296529007),(1670,1720503712999268458),(1671,1053942376886517823),(1672,129757137707194),(1673,5838675990),(1674,169331032367140),(1675,188023401275459),(1676,1261134349702316054),(1677,169341972348948),(1678,1657495094422855727),(1679,14429905047),(1680,972895731106496695),(1681,510086308730547715104307994665),(1682,8191322758109136625814),(1683,837769594772381754),(1684,15384863813639971618842),(1685,9408879933363896836265),(1686,12282388639),(1687,9408897926320587399322),(1688,1144045709810909342),(1689,14698143899),(1690,14094348402495188885606),(1691,1720501513976463487),(1692,8523702345),(1693,17115575191170419564760693161626566660),(1694,17115575191170419306506276129692844036),(1695,8120729625),(1696,11806952127454230577184),(1697,986404329623052438),(1698,118486536589754042849296390),(1699,14094456499881630875806),(1700,1035930177400258623),(1701,1269911),(1702,67103500542408130997485719),(1703,126458804109511),(1704,69521204589670402100879510),(1705,7600914343464887763102),(1706,900822188578897983),(1707,1396172513293557801),(1708,14094150225416195727384),(1709,9187334333253817671830),(1710,1035927976698961979),(1711,1387235140342431803),(1712,70730646769477211386249275),(1713,76775275885572456511946812),(1714,11806735954669432430646),(1715,69825901027369),(1716,8486340043503917629498),(1717,1144050657008746559),(1718,1040455773703495846),(1719,1035927978377003071),(1720,124258908332179),(1721,1053952275243008106),(1722,71335294344902343942168731),(1723,1603410121479520324),(1724,1144045712696926382),(1725,14462598659850205528070),(1726,139653681725608),(1727,122060287959186),(1728,136349240492100),(1729,1076488969238724754),(1730,1144016572147818555),(1731,13577947662515201490992),(1732,69521425950599286816833686),(1733,1117005968963780728),(1734,1144045712428351655),(1735,1720503715952058430),(1736,210022157435007),(1737,24092573716),(1738,8191345281055679815827),(1739,1612349146650951747),(1740,12282175639),(1741,3137899),(1742,427446162526816703371887788096476451831812),(1743,13577857590521580322922),(1744,139651399532625),(1745,20669825053),(1746,71335294317890093301997764),(1747,196819494387719),(1748,13208364209366475874383),(1749,927837192025522216),(1750,21475344401),(1751,89470250856639041773010968),(1752,9150512907099087233144),(1753,581899224159214536245994938515),(1754,128656552321170),(1755,8670956106328527184019),(1756,927842139895029918),(1757,999919527894007967),(1759,175926021677104),(1760,1189016826643021833),(1761,21475328017),(1762,1053968770736283795),(1763,999920078253408331),(1764,6936818042713390014618),(1765,6247175299542130881206250610147332),(1766,65289595236593181960732808),(1767,131407344877727),(1768,986404329220399256),(1769,13577857572929394262096),(1770,12545173215156965703739),(1771,20106155585527360696459897928683667460),(1773,7600878309168632029243),(1774,1035930181091401791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108574 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x295224fc9fb105d 0x1fbe2e885611982 0x3604363802107d5 0x542ec8777124e) (w 0x25bc14783eb9422 0x175467285d90eee 0x184c25e84ab0fde 0x2e9c36b4c55801e)) (q (w 0x33062ed8777174f 0x190c6608ddd1259 0x1ddc3c0896f0d82 0x79c2fc8c550bb6) (w 0x31563cf8585001e 0xccc0058dd513c9 0x1ddc4b789270c3a 0x59c10b4cc18bb2))) (q (q (w 0x59e1a1834504a2 0x23ac0cd8095027a 0xb541698217852e 0x190c6608ce51bba) (w 0x1ddc3c0896f0d82 0x315400485d905ea 0x16bc2d68547090a 0x12f4255800f03ce)) (q (w 0xb52128c79f0452 0x1ddc3608ce51bba 0xbd41188d2d0bb6 0x15642ea8601014e) (w 0x128c25081150ac2 0x1902118c1e704a2 0x176c3bb86c11bb6 0x12ac1f586f884a3)))) (q (q (q (w 0x17643bb896f088a 0x184c0168a54868b 0x184c2ff43eb8bf6 0x129409381531816) (w 0x16b41f587990ab2 0x292c6198c44824f 0x1b1c5fe8bf70cae 0x2ca46ed891704a2)) (q (w 0x190c3ba88b70efa 0x1ddc4b7890f0f02 0x8b410b42518bb2 0x3774169829705aa) (w 0x25bc2a3848505ea 0x1e0432187770d82 0x335c3cc42178bb2 0x49c12882170c02))) (q (q (w 0x174c2c48485174e 0xd142ec8777088a 0x16b42d782310882 0x79e2a0800f03ce) (w 0x36fa10bc58b06c1 0x1882116c7810c86 0xcc431042318666 0xd1603c8c7684a3)) (q (w 0x21fa1f5ca690c01 0xd8462546138b16 0x299e5058a66974f 0x302e3ba870d1405) (w 0x1c3436b4c338bb2 0x111461c8d8298ab 0x79e0f38c3298ef 0x218c435866310c9))))) (q (q (q (q (w 0x64441d4cc190d2 0x220446c883a99af 0x360621083da91b3 0x210a6c1ca0d1061) (w 0x21ac2c58dbd9516 0x2af43104dd590d2 0x37c04e8b56957b 0xf5c41e84a9057a)) (q (w 0x9446c581931842 0xc5a04ec86d0462 0x217c41287f90f8e 0x308441e816d1106) (w 0xc2c04e830b10da 0x14fc2a086210e42 0x12f40f3800f1122 0x5b61188abc813b))) (q (q (w 0xb52118c947039d 0x139c17b86850d86 0x217c18681151122 0x22ac251886d02da) (w 0x2760f3800f013a 0x5b606b80b51999 0x27455ec4450e41 0x2f424d409d83ce)) (q (w 0x23e4666c44b16af 0x33f450187310e02 0x139c41287f90956 0x371a6ecc8950aea) (w 0x1d3c32087e3022a 0x371e2e686670d4a 0x139c007861f1bb2 0x22542ba889110da)))) (q (q (q (w 0x308204ec1e7013a 0x20f442f8dd9861a 0x21b41d580e501da 0x17526edc53f03ce) (w 0x362c19987ef1a5a 0x1fbe25e85af0b5a 0x1b2252acd2d14a9 0x7341a18abb11fa)) (q (w 0x2a440b34ddd84fe 0x1904169816d017a 0x307c36186cd0e7e 0x217c34284fd061a) (w 0x139c24284ab0fde 0xbdc2c085470b12 0x22442a0888310da 0x16bc2d68d8b1bb6))) (q (q (w 0x13f60f3809d001e 0x1a1418686c30c81 0x4540bd8a5510be 0x21b427e84a31286) (w 0x362c44884e70a82 0x27400785af0b5a 0x34cc251417b83ce 0x16bc2d68d8b09fb)) (q (w 0x2ffc482893894ab 0x1ac44ba836b10be 0x1c143ae87ef0d12 0x8a434286870b9a) (w 0x376c4418a550f3e 0x21b441287f90f8e 0x59444884e70a82 0x3c2d785ad1b16)))))) (q (q (q (q (q (w 0x2af40bd81e7013a 0x2abc41e417b83ce 0xeac2a0c0c701ce 0x84c61686f68fdf) (w 0x23d41c1893517b2 0xdac40386870fc6 0x1a1467e874d06ca 0x1fe43e387ef1106)) (q (w 0x15d444884e70a7e 0x1bde24284ab112a 0x217c533830d1015 0x2742c4853f0dee) (w 0x12f425d84ab001e 0x3e0f3886d02f6 0x19041888bff18f1 0x23e42e285c3045e))) (q (q (w 0x231c35586a50eb6 0x1d343a9874b049e 0xf0421087e30b6a 0x3c25184a1022a) (w 0x162444887f90f8e 0x21b444a8575013a 0x30b2007c1e702f6 0x228c2be81e797da)) (q (w 0x1cc4380838308ca 0x280c403830f0622 0x8be2ba84e71b8e 0x2740bd8c77001d) (w 0x12844fc84a8801f 0x187450587c0813b 0x44c04e417b8c32 0x1a96220846d08d6)))) (q (q (q (w 0x21ea37bc5ad13c9 0x9d415647ef86d2 0x5ec30c894b0fae 0x202e35285e30c3a) (w 0x225a4a5c9c10a25 0x37324e0cd0b0b16 0x1f024fcc03100ea 0x295630e8619068a)) (q (w 0x299e1c583db0139 0x2abe2398b450059 0x2af622084a10226 0x128c25081131961) (w 0x202c0074d338882 0xdec59a480b8882 0x36761868d9c966b 0x18643e783330ded))) (q (q (w 0x2d467f46f78c3a 0x371e2c98a6c99ff 0x2bd26e6c4e710c2 0x1cac3008ad90956) (w 0x1ae435d82f511ca 0x139c6e68d570ed6 0x139c5cb4af58ae6 0x376e2c9860b1b9b)) (q (w 0x164c5824ddf90a2 0x2a7e54f8b06960b 0x1adc59480b30d9a 0x355c17c82fb0d72) (w 0x1f2c3fe88611ac6 0x377c57a8b05050a 0x210c6b3885285f7 0x2afa17dc2fb10de))))) (q (q (q (q (w 0x12ec6a64abf8aea 0x29ea57ac3db00b6 0xcc4ae4b059726 0x257622a84e1015a) (w 0x353643d89b110a1 0x30b406480db08a9 0x1a4c493891d1396 0x19b401c81f10d2a)) (q (w 0x8a41b586510c96 0x1e7c4668ab1118a 0x16045ad466d8956 0xdac459c8b319d2) (w 0xa1427388cd118a 0x12e425b88b296b7 0x18c2459c28516b6 0x18042b98dbd1986))) (q (q (w 0xe0c33688b305ea 0x209c2c98285162a 0x203443287e11086 0x139c4a68ce10f5e) (w 0x22ce4a688688cdb 0xc42354b5b8cda 0xeac23a8d5781d6 0x150c1cc8b5b0882)) (q (w 0x218a1d5c2a1001e 0x29b44324d6394da 0x358c1b4843700a6 0xe72029c4e70b26) (w 0x221443d8369086e 0xe926dec4e700a6 0x2734395844d12ba 0x1e4c41c8af11632)))) (q (q (q (w 0x35245328c210f1e 0x21fc43a8369086e 0xafc6de88691126 0x257600783ab0a7a) (w 0x1e4422780bb1ab1 0x264c39f88e5124e 0x15cc2fe82450376 0x164c273836914c2)) (q (w 0x35546108832848b 0x104122844f90c6 0x2ec0c8897c848b 0x35661b48d55886e) (w 0x30826efc87b107e 0x21a46f0c8391a92 0x9166ef82451bc7 0x178c3dc84ab0f3e))) (q (q (w 0x25742208c310d4a 0x3c1d582bf0a7a 0xeac17d88b28757 0x288c27f893885f7) (w 0xbdc5c781410cae 0x1adc3428b290c86 0x1e443ca8af10d56 0xc7c4ed8b230f1e)) (q (w 0x224c42d887f10ea 0x21a43df87f1103a 0x3c17d853d1b7a 0x26bc41f431f8756) (w 0x22ca27fc87b10a2 0x253442188531ace 0x178c23c824492bb 0x1a94255879f0bd2))))))) (q (q (q (q (q (q (w 0xc7c17d853d1a66 0x1722122c3ab001e 0x10dc14289bb0eb2 0x2194421886306f6) (w 0xbee6708593129a 0x2c1218fc0eb0ca5 0x188c30e85fb14d2 0x11146c084a88757)) (q (w 0x17bc085847e9377 0x34ce6108714960b 0x9d418586f70b5a 0x250237bc61d0666) (w 0x32d425487fb0376 0x250654389ba8ff7 0x26ee4238b9b1101 0x2d243fd8c031071))) (q (q (w 0xeac25d89410e1a 0x187418587c10842 0x188c2a18ba90dee 0x3c1228b1f0b12) (w 0x2d242c487fb154e 0x12ec4a08cb50e1a 0x1bdc3e084210756 0x187458f85431752)) (q (w 0x1fee122800f0c46 0x27ac3fd85e9076d 0x1f04210841b0756 0x2ea4479803f0dee) (w 0x188c2a1861d0666 0x1fee122800f163e 0x2c52553c1b519d1 0x379e2738de588ca)))) (q (q (q (w 0x6bc54888ff052d 0x379e6ee8de711ff 0x2014420884702da 0x357a6f4ccfb0f4e) (w 0x55e0ab897392e6 0x209c67b4de99bd2 0x2417a8de91086 0x29541858589097a)) (q (w 0x187413a833502ca 0x1fec58f85431692 0x2d2600782450c46 0x2c7c2fd85590949) (w 0x5f45a485598c46 0x187458f8275066a 0x91431187fb14aa 0xda465547fb801e))) (q (q (w 0x9ec1248cee9693 0x16b400486bd0016 0x9263cf84bd04ea 0x108465a8c770951) (w 0x12ec12487c11282 0x188c30e8333163e 0x161a124c00f057e 0x111402e824b024e)) (q (w 0x1ee42fd85ff0ba6 0x202c3118b1f0492 0x3792093c00f0a7a 0x21540b68ddd11fe) (w 0x139c56187b31022 0xde43588dca8493 0x15fc3c48ddd0e16 0xda453084370892))))) (q (q (q (q (w 0x20543f4887110ae 0x8a427382490f6e 0x277c1d2478985ea 0xb0c58287070066) (w 0x10dc41c80ad0892 0x21d43de8c1f06d2 0xbd43c4885b10fe 0x12ac25e879f0012)) (q (w 0x5940bb817d0ab2 0x49c52a83351046 0x16243fd853d1016 0x188c30e82750616) (w 0x3e0078245163e 0x49e4328c211069 0x20c2122c4e71691 0x308441f47899562))) (q (q (w 0x1fee16185f08f73 0x2e5c532480b88f2 0x23fe23d85f09047 0x5f40c08d890951) (w 0xab62208475055a 0x20ba4a0c0b30d71 0xd143104b05861a 0x1bde37b861898ef)) (q (w 0x32d658382831771 0x2fb2677ca231145 0x27f41a588a30506 0x25bc4e5872b0d96) (w 0xc4418786a70d5e 0x2ec61089f3183e 0x29e24fec2f70322 0x3fc22b835b0066)))) (q (q (q (w 0x249c4b386890892 0x34452686b50d76 0x15cc2e14a4d8322 0x17ce16185f299ef) (w 0x1ed22cec59d10d5 0x16bc15647b58176 0x18640bd861d0fae 0xab6610882e82f7)) (q (w 0x219441887bd10a5 0x29563118a549b13 0x5b441c88011bcd 0xab46e5c0fd0f6a) (w 0x372c4294ddd824e 0x211a6e5cddd024e 0x37760ab824919f6 0x3774434824910c9))) (q (q (w 0xbd46e582c308f6 0x156425584bd0012 0x295419a816502fa 0x9d418585890bae) (w 0x5ec2f68b1f0c3a 0x92600786230bd6 0x2c7c21089eb0755 0x1f0423f841b0772)) (q (w 0x2b7c5cf85eb02f6 0xccc479800f0bda 0x188c30e8b1f0492 0x3c1248b9f0dee) (w 0x2c84429417b8c46 0x926432886f1062 0x182422580bb107d 0x1b5c501878d0e02)))))) (q (q (q (q (q (w 0x2e9a1d5c2491b0a 0x11cc25480c70782 0x30bc4cc83711962 0x19d4566874b0c86) (w 0x182c3c7878d0f2a 0x342c220817b1b0a 0x1bde2ba8a608ab3 0x156452ac86b10c6)) (q (w 0x156623a8ddf1a16 0x22144498ac310f5 0x372e6de887e974f 0x5ec38685590755) (w 0x11ac53386a48ab3 0xeac220855908da 0x12ec255817b0e1a 0x2ec43fb88608757))) (q (q (w 0x224c3e587fd1052 0x29b22acc70d110a 0x299e68587f78e1a 0x1f84432831710a5) (w 0x299c3d7880d10d2 0x35f416189ab0ab2 0xeae0bd800f0756 0x1ff441489fd107d)) (q (w 0x299c6eec8850f96 0x18ec4194de58f12 0x1e3c3c686ab13e6 0x295468582f70c16) (w 0x379423a8ddf1a16 0x12ac00782bf0be2 0x35f40bd870d0756 0x14c43f463b82f6)))) (q (q (q (w 0x342c5a48d6294ab 0xb042f8847b174e 0x3c386863b1862 0xeae1d584ab02f6) (w 0x11b231dcddd10dd 0x2aea5a4c4751aae 0x2e9e41c882f1846 0xc222c3c3f70b0d)) (q (w 0x54e2c3860102a6 0x21a2536ca6d0c75 0x342c536859d8b3a 0x29b60bd870d0c76) (w 0x11cc03c84750729 0x16440b813708da 0x128c2508a8702a6 0x4de1d58a6d0882))) (q (q (w 0x54e236891308e5 0x16740bd8a670ab1 0x19021d5c17b0ab2 0x1566189860b17de) (w 0x11ec0bd80531911 0xeac160800f0be2 0x1fdc434460b826e 0x11ec6448d0b0c16)) (q (w 0xeac160800f0be2 0x21d21d5c17b026e 0x35f2305c88f0dee 0x4dc1d589ab0586) (w 0x23fa09bc17b001e 0x36f444943ab8586 0x3c670863b0756 0x139c617463b82f6))))) (q (q (q (q (w 0x1e3c3ca86850c86 0x1fde1248d850c12 0x324306825d1825 0x239448e83e51326) (w 0x19dc338892712de 0xee401981010ce6 0xe0c25083f113de 0x2c5425584b906e2)) (q (w 0x20c40c880bb1562 0x1ebc40687e110ca 0x19b415f8ab51bb6 0xa841cc84e70b26) (w 0x21fc4fe883884bb 0x21a43df87f1103a 0x5ec00787f704ba 0x359c336425d8c76))) (q (q (w 0xeac4a688b31086 0x18ec0bd800f04ba 0xbec459425d8732 0x11fc3fb85f1057e) (w 0xe9464080ca85f7 0x2c644e68cbb089a 0x10dc1b4878f15e2 0x352443a8b830c12)) (q (w 0x14c43487bf0fe2 0x97417d80f714aa 0x32e0bd800f0c76 0x35fc2b380a315d1) (w 0x1e7c2fc85f5049a 0x3d40ff81fb0946 0x301456f8105058a 0x17ac04e83f113de)))) (q (q (q (w 0x110423a846d0be2 0x12ac55e8bb08147 0x11e44378ddf0f72 0x4dc06580a30d4a) (w 0x376c0bdc17b001e 0x28c35284791bc2 0x5ec00781370196 0x1804630815283f7)) (q (w 0x15cc25584a10946 0x2ec1b48a6112fa 0x164c27384370322 0x7ec434883110c6) (w 0x28c352847902f6 0x3c09b80cb0882 0x167c0e68c368147 0x311461a8ba08197))) (q (q (w 0x13c42798c8b1802 0x1a14360872b08aa 0x1e3c3c68793139a 0x226417b831314ca) (w 0x1f1c3fc88911106 0x1fe42ba81ce826f 0x8ba0a9c891104a 0x54c0008c2d0956)) (q (w 0x1cc441287f90f8e 0x22442778a030e02 0x13bc501870118be 0x28c4418891112a) (w 0x199448283ce82f7 0x114a0fdc381139a 0x165445141ff8d12 0x146428981e9045f)))))))) (q (q (q (q (q (q (q (w 0x1b341f781ff0e8a 0x1bcc313838103f6 0x7ee17b864d1186 0x7ec2bf84b70461) (w 0xa5c0db81af0936 0x14520fdc2f70532 0x19640ffc59703d2 0x2e3c1f785810c9a)) (q (w 0x24d436581cf120a 0x25bc46d88e51396 0x7ec35686a70d5e 0x2cc60941fb85ee) (w 0x304a118c1b70a06 0x8c447c858103fe 0x1b2c482844d07de 0x236c47289cb126a))) (q (q (w 0x1ab435386af12de 0x1f1c0fd80b50532 0x220c44888250ff2 0x7ee2a3848505ee) (w 0x7262cb81c90a29 0x307a118c18d09b9 0x7ea126c0bd0972 0xbdc0bd824d09ce)) (q (w 0x189a0bdc0a31122 0x304432685950356 0x295c0e781af0afe 0x20543db81ff0357) (w 0x23ac05e80b50fd2 0x1df4472896b05ee 0x28443c0864307de 0x7ee2ec877712de)))) (q (q (q (w 0x7fe188818d0ec9 0x193445181c90c4d 0x92c00e41c99186 0x53e0b9814e803b) (w 0x36120b9c3e117b1 0x14344e0425d859a 0x126e0ed87b085f7 0x27fa281c2cd0fbd)) (q (w 0x12b426d45678986 0x18ee0c289d88b3f 0x1982332c4b91189 0x16cc5ae46618996) (w 0x1d960088bb88cdb 0xc7a3d8c5d11945 0xe0c2d0431f851e 0x1fde01589f88b43))) (q (q (w 0x103a40bc0111969 0x232c49c440f8026 0x36406b8bf09167 0xfdc4d348ff854a) (w 0x1fc1368571188e 0x1864266806d0a6a 0x16e427c87e7131a 0xa3c4b045b98b4e)) (q (w 0x24e61478b6a9227 0x1d92336c3310cd9 0xa443d847658106 0xf0e30183c28f63) (w 0x21b24b0c2f719f5 0x23e20bdc0a302f6 0x31724e0c581036e 0x2e3c4e088c317da))))) (q (q (q (q (w 0x1c8422284fc93b3 0x27e661681ce89fb 0xbdc4f98b7d1059 0x26b629e89ac93ff) (w 0xafc4d6847f0bdd 0x1b344ec8d4494ab 0x1ad435b896b124e 0x295e1c1838111fe)) (q (w 0x249c4ba89d919dd 0x1654387871712d6 0x93c52b8b1508a6 0x1f5438a8b05105e) (w 0x1f744fe4a579002 0x295c17b899d1012 0x25244ff4a5781fa 0x295e3118a5714aa))) (q (q (w 0x256e4ce895b156d 0x16242d78a551375 0xc2c186861b10ae 0x188c52b8127001a) (w 0x295e0bd84c9098e 0x1ecc40887e5062d 0x1f3442a4a678f9a 0x2a1e32b876494db)) (q (w 0x299e5a98a6714d9 0x20143d387d9062d 0x3582536c2f70ed6 0xc2c2ba861b0b5e) (w 0x245c42089610912 0x188c5338a6d05ee 0x299e00587188913 0x29b636b870f08a9)))) (q (q (q (w 0xcc40ea82b9018e 0x2e7c2a187cd14ce 0x122416086231752 0x2ad62c586f68913) (w 0x1ca42828a811509 0xe9437489df12d6 0x1b413382050066 0x2ad444085af0c36)) (q (w 0x10dc1b48703034a 0x211c1618b5310e2 0xbdc311800d0ed6 0x220455a88709503) (w 0x2a0442b87cf1752 0x295c2448623001a 0x12260bd84c70992 0x23da52bcdc71bb9))) (q (q (w 0x2dec26b818302f2 0x2a0623d803d0a7a 0x208c55ec7cd10f5 0x253452b8a811b96) (w 0x28c2244c17b0912 0x210c1428dd50d9e 0x15cc17a8a550f9e 0x256c2fd85ff10a6)) (q (w 0x131c264862313ca 0x20c455884ab10ca 0x60c69682b48d9f 0x1fcc2ce4a31830a) (w 0x107c253801f056a 0x374451889e5066e 0x167643784d3057e 0xa842ce8b1716b5)))))) (q (q (q (q (q (w 0x1f4443785930492 0x20c455884ab0d9e 0x1f8418b424990ca 0x1676432880d0f5e) (w 0x1f3c4b68b391981 0x27942ce88531752 0x167626384c90c46 0x114c0e681cb1a75)) (q (w 0x273451182a3054a 0xc644ea878f0d6e 0x164c40687af10a6 0x1f345408b5a8d9f) (w 0xa84437886500a6 0x9242ce886f0d9e 0x14e0bd848910ca 0x92638a895b122d))) (q (q (w 0x212c64b8b5310e9 0x12265018c9b0e62 0x272c5c78c811179 0xe9437486e7124e) (w 0x6bc0db82050066 0x10dc1b48703034a 0x55c1618b5310ea 0xc340b6806d04ce)) (q (w 0x1f3c2d7885b0c36 0x22c17b8489111e 0x27f441c86650c46 0x207443487bf0fe2) (w 0x122643f84c9098e 0x21a424488231125 0x2672029c17b00a6 0x1bbc1d2448985ee)))) (q (q (q (w 0x74421b83690546 0x19243478875006e 0x55c31681e316a6 0x186c42d830b02da) (w 0x13b438685af0f9e 0x27f441c824f05ee 0x207443487bf0fe2 0x131c26486230116)) (q (w 0x31140d08ba082af 0xb541698355186a 0x2734360845508a6 0x2994332878f0f1a) (w 0xbdc0ab88931a92 0x1fc43df887f10d2 0x5ec242805309ce 0x55e4f9883e80a7))) (q (q (w 0x228c188816b1915 0x1cc41c1845513b2 0x19e436189350d12 0x1f1c34286871406) (w 0x220c44887f9104a 0x1de4127886d05ee 0x21b40bd8485026e 0xaf45c8413780a6)) (q (w 0x2244273813682f7 0xa3c078405380a6 0x11ec0ea82b90566 0xafc2f886151aa6) (w 0x1d02078c53d135a 0xbe453f41378376 0x341c317864d0d02 0xc2c09b41a189da))))) (q (q (q (q (w 0x82413281e0826f 0x2d5c14b41d5841a 0xa9469e8452841b 0x1adc4e68a230546) (w 0xad43ff82ba84cb 0x27a432642d5851a 0x22b446780c90cb2 0xe0c393875d0f1e)) (q (w 0x1fea188c4e7162a 0x167623d83558a7a 0x1cc14881351a5d 0x1b3e3328c788c5b) (w 0x428a89c5039d 0xf2c2a78215198e 0x12c1c086a30df6 0x17ea377cb150caa))) (q (q (w 0x2d4c40047d19206 0x30b403e89b3100a 0x111c68d47f393f6 0x325428387f30956) (w 0x317c31186310a0a 0x177c5a988388fe7 0x2c9464b884b10ea 0x25143f9881d111e)) (q (w 0x19d43558b19139a 0x1c3431188c715e2 0xa0c13f86ce8fe7 0x1fee2c585c50b86) (w 0x25144fd883b0faa 0x162c36785c28fff 0x2ab445ec83b1047 0x2cc6d3899b1382)))) (q (q (q (w 0x1c0438388fd11b6 0x21da3ffc2310ffe 0x2d4c3d987e50ff6 0x1fee56182310ffe) (w 0x20bc3d180b11179 0x19c40678a8e8163 0xec27081010d9e 0x6444c188c30c92)) (q (w 0x2c66e180b10176 0xa4012802719b1 0xa0c13f80b08d9f 0xe644d68b530c7a) (w 0x10bc37740b183c6 0x162c2e285c30506 0x12dc367881110ee 0x9fc2e246ef8972))) (q (q (w 0x21dc377858b117b 0x17fc17a80b10f66 0x1fec25584b70972 0x2132058c6cf0c46) (w 0x9fc14287a71046 0x2132377c63d0506 0x1fee58385c30b16 0x5c3d5833b0f4d)) (q (w 0x31e44a08d1c8677 0xc04181833b04fa 0x8c43ff8ba90dde 0x73a13ec7fb0d9e) (w 0x25ac13f82150002 0x153c66385150e7e 0x195437d86a30796 0x1e9c14183810096))))))) (q (q (q (q (q (q (w 0x162c5cd85c5162a 0x12e42ff82f50aae 0x21c36784d90956 0x73e3fd842f086a) (w 0x211443b858b1735 0x1f3405881cf04fa 0x2adc41c40b18c46 0x26b45a9885b039f)) (q (w 0x9f4542887484fb 0x256c41c427d8c46 0x188c4d68b5310b6 0xcac5118c6e8677) (w 0x186c45b890d06fe 0x163c39887390506 0x325c2e585890b22 0x21d421b86f706d2))) (q (q (w 0x9f425b84b90676 0x12ac118427d8c46 0xc0418185ff06fe 0x16442c7843505ea) (w 0xa145cd8b070c7a 0x2c4447827d1096 0x1b34393874d0eba 0x1c3431182cd0fe6)) (q (w 0x19d435585de8163 0xbd4047427d95e2 0x12ac25c85ff18f2 0x170c141827f155a) (w 0x1b34393875d0b8a 0x215c41a819104fa 0x26ec5cd89ad16a6 0x220455a861310e2)))) (q (q (q (w 0x1edc40a87e910fe 0x23e38686230162 0x23a058c4fb18b5 0x1f441918573090a) (w 0x23e2eb80530c46 0x162c21b873d0cc5 0xf2e18c88fe8677 0x20fa2a7ccc50c61)) (q (w 0x29d22abc82904fa 0x9f45d34663851a 0x1d7c64c46ef959a 0x6ec33186ef175a) (w 0x24140f185131576 0x31c4e684e7159a 0x16742ab84550b26 0x14c46389cd1336))) (q (q (w 0x155e1cc81e30bae 0x9c401783291965 0xa3415f8663056a 0x31c06888610ddf) (w 0x20fc66d84ab1a26 0x254c68987a28e7b 0x164c3328bad0622 0x155c393859d0e7a)) (q (w 0x1b3c04785d700a6 0xdec5a1455789ce 0x23a4331885486f7 0x264c06383810376) (w 0xdec43d84551332 0x2b344cd89b3120a 0x1cf64638b19139a 0x1f345d687b30621))))) (q (q (q (q (w 0x1c9c55e85930cca 0x175c02985570e7a 0x155e27386cf011e 0x27640f880bb0c89) (w 0x2bc434b86ab1566 0xe2322c1b5118e 0x7c422a88a3019e 0x1a54387873f0036)) (q (w 0x10bc46186490dae 0x153c5fb85c90b02 0x1d740da84e70d9e 0x33e33282850c8a) (w 0x1a74229851103d5 0x1cf6398873b1396 0x16ec4618d7b09c1 0x1cf43188c8f1382))) (q (q (w 0x199406785970b2a 0x1c9c0da84e70d9e 0x20a442882850c8a 0xa1432240cf8f96) (w 0xa3416082b68c8b 0x191413e8841105a 0x2c541c083830796 0x31c35b84e70b26)) (q (w 0x264c0dd89cd08aa 0x305c4024645959a 0x1a5c4cd86450e7b 0xe640674645918e) (w 0x2eb418840cf957a 0x1f3432283118e4e 0x26f406785930cca 0x175c02986cf0aae)))) (q (q (q (w 0x216a067c4e7011e 0x34425580c70dde 0x167441c8ab11a26 0x3462eb805310ea) (w 0x341c31381af11f5 0x320405a80370c8e 0x273450e844d074a 0xda44638af11632)) (q (w 0x183419f85c88aaf 0xa0c2c08a50867f 0xcfc2cd859906fe 0x1e3c45684e1031a) (w 0x10dc2ab87270eba 0x1fc43df81e301a2 0x1922068c8930cca 0x7c405d80390c9e))) (q (q (w 0x1a5c3558c8f1566 0x155e14281b5118e 0x2a2c18d858118f1 0xa14064860d0b92) (w 0x25ea064c78f0eba 0x224c2728d9115ca 0x19160c684e08637 0x1b3e2c085bb06fe)) (q (w 0x230c0c683011a81 0x1efc32386490cb2 0x304a377c81d0fe2 0xe405d801907ca) (w 0x1a7435881f10dde 0x1ce439d89cb126a 0xc6c36785070e62 0x22b4064859b0b32)))))) (q (q (q (q (q (w 0x155c36687270f1e 0x199440e87f10f7e 0x212c14281b51126 0x2ebc17a8a488033) (w 0x231c5788cbf1512 0x1664367431b836a 0x3244568a510b36 0x6418d87270eba)) (q (w 0x1994068884b050a 0x33c3df87f11126 0x6604785d700a6 0x20543db827d1069) (w 0x21c40f1853d0756 0x192456e80388193 0x323c0f88da31186 0x32442381b5050a))) (q (q (w 0x231c34b86ab1382 0x32643f88150f6e 0x1e3c43f8aeb1109 0x32600c808f0192) (w 0xbd431380af006d 0x2fb4300864d0c92 0xdd422484ab0972 0x23ec5a183a5035e)) (q (w 0x231c57886ab1632 0x33e1b4843709ce 0x1d74393833f09c1 0x280406740d18f1e) (w 0x15fc2c080d1118e 0x32421b8a610ae6 0x21fc44284e70b26 0x643db88150fd2)))) (q (q (q (w 0x3543174019811e 0x168c5ef86511146 0x323c4ec8c5f08aa 0x2bc44e68acd1382) (w 0x2c541c08383118e 0xcbc30e408f89ce 0x6c40f840c98992 0xc6e323864d0072)) (q (w 0x172219fc3811b2d 0xa3415943ab8f92 0x48e341812287cb 0x1ff43e587c91b0d) (w 0x10dc1d545579052 0xc5413f83488757 0x180417a81748d9f 0x1c9c36684ab09b2))) (q (q (w 0x332c11241758ae6 0x15c461c8160844b 0x245c4bb870882c3 0x1802377c6bd101e) (w 0xd2417a84d90b8e 0xbba26cc4ab0686 0x40c51044998932 0x21443b8883e8b8f)) (q (w 0x126624c8cf88e13 0x1e923afc39508dd 0xe523b8c4410522 0x38409a846f0792) (w 0x11042f8853d0f4a 0x11223f9c2c308f2 0x2c641d280371546 0x29842c080d115e2))))) (q (q (q (q (w 0xada3fdc369086e 0xada3ffc02d005e 0xca41e4882380da 0x1ffc2d2813501d6) (w 0x82a075c28d057e 0x15bc50d83d71b1a 0x2de402c858519f2 0x11d402081d50372)) (q (w 0x17543b885e30bce 0x2c320eac0eb0882 0x1e9401780730bc6 0x29ac2fb8da48adf) (w 0x2f8410247ff8bf2 0xbb40dc823b098a 0x10f43ff89571162 0x11042b781350792))) (q (q (w 0x203a102c5d101d6 0x11ac4ab81830442 0x10f41ca87ff08de 0x179c3d281350792) (w 0x1104020836d040a 0x29da102c01903aa 0xdb62fc8a6b07aa 0xbb411084c50671)) (q (w 0x4d41b689571162 0x174410284750f4a 0x64075844103aa 0x75619187d081d7) (w 0x14f42f540eb81d6 0x1fcc075420588ea 0x36cc4ab40eb8032 0x4d41b6846d0792)))) (q (q (q (w 0x11e422087a501c2 0x5a4307432383aa 0xa444bb86fd0dfe 0xc8c22085d509fe) (w 0x179c15b8d228647 0xb4039807102d2 0x1bf438f86ff00ea 0x10f62e887a5005e)) (q (w 0xf241788db31161 0x174421e813506da 0x1dc221ec1d50882 0x10f42ea832308ea) (w 0x3ae00c80eb0882 0x12a2134c2690415 0x2884687432381ea 0x10f66c78d6f1b1e))) (q (q (w 0x28322b7ca0d105d 0x2ad444b460f9302 0x1bfe386889310f6 0x1fce00c84410f49) (w 0x1ffe42d8ab510a9 0x23f6300840314d5 0x2172481c3190549 0x21023ffc70d0ffe)) (q (w 0x200a4a0c85d1736 0x182a401c28d064e 0x25b6386853d0a26 0x1efc40e85df1071) (w 0x3b403a880e9303 0xafc401844108e6 0x11d403a83949307 0x118c35e8662933b))))))))) (q (q (q (q (q (q (q (q (w 0x26744c184c1098a 0x13824c1c2bf1006 0x182a4ceccd717a2 0x2a2c422460b8e1a) (w 0x226a4dec575156a 0x21345e883690ec6 0x21123b1c8771076 0x342c3b18ab51736)) (q (w 0x260c685860b0e1a 0x1fcc23a86ff08f2 0x3ac00c84411b8a 0x10f462a878c8ec7) (w 0x1fcc23a86ff0ec6 0x3ac00c84411b8a 0x1d8e13e878e81d7 0x1fce254882b0945))) (q (q (w 0x1d7a415c15f0189 0xdc4690475f81ce 0x18143c78acd0a26 0x378c220859309ce) (w 0x138439586ae9307 0xbdc0c8843713e6 0x260c437883f10f6 0x28c26084410ebe)) (q (w 0xcda3afc01901d6 0xadc15c828f00e6 0x1d7c2318db9066f 0x28c26284c1057e) (w 0x20c2231c01901d6 0x25344318843135e 0x1d7c16089aa8ebf 0x3ac00c84630a86)))) (q (q (q (w 0x1d7e15f8cf088c7 0xb0419b831f005d 0x153c421433781ce 0x1e924c1c593129a) (w 0x118c23a875f063e 0x13724e2c0190882 0x2b3439580d102ea 0x1e741b889970e8a)) (q (w 0x260c4a688310322 0xcdc01f8de30b26 0x3ac05184c50ebe 0x5d600c846308ea) (w 0x12f406280b70f49 0x17944c185730bf6 0x131419b81751bc6 0x11d43af80eb0146))) (q (q (w 0x271400c844108c6 0x118c23a875f19c2 0x2c3205bc01901d6 0xc7c08741758d7a) (w 0x218c44d8842821f 0xcde27387fa863f 0x164c3d7880d10c6 0x1eac19b885488c7)) (q (w 0x28ac0b343378b26 0xa5c548818f012e 0xb4c19b8a171496 0xc4c2c982f70ab2) (w 0x13163b284e0866f 0x2ca43218c99066d 0x1aac35b8acd0d82 0x1e3c3c687910f2a))))) (q (q (q (q (w 0xcde2c9846314ca 0x13841d28bd7150d 0x1aac58c872b0c86 0x1e4c3ca8369086e) (w 0x34d46a488750f1e 0xde44a54337866e 0xfbc60085570eca 0x1b34393875d142e)) (q (w 0x29842b9857f019e 0x10dc41487fd0f96 0x21ec1b48703036e 0x1f22067c2f709ce) (w 0xfbc1a18bd71802 0xde617b86cd0e4e 0x2c6415185111685 0x33c2ca83790d6e))) (q (q (w 0x1ff4414886110f6 0x21bc5d888930f96 0x13141d240cf866e 0x2c642bf85810e56) (w 0x27540688a610f26 0x214c1b4843709ce 0x33a19bc59310c6 0x3dc0f184850a8e)) (q (w 0x1adc48187fe819f 0x11bc063843d0f1e 0x1e3c566896d06e2 0x33c37f843d1a16) (w 0x110423c82c31356 0x33e07580b70032 0xcde6f18ddb066d 0x10f64378bb10f71)))) (q (q (q (w 0x33c0f180b7066e 0x14f440540cf81d6 0x31c481856e866f 0x378c4cc837108de) (w 0x1e3c33a86b7159a 0x11d419b843d1a6e 0x3ac00c8441019e 0x3ac4ae40cf816e)) (q (w 0x3ac67080cf016e 0xfe421d40b7819e 0xc8a067c3bd0776 0x1104235846d0226) (w 0x110465884a881d7 0xc8e6e482f08227 0x39c160882317a9 0xef623a8cf08777))) (q (q (w 0xfe637e87a10e31 0x118e018802d08e5 0x1f0c3fa88210cb5 0x155e6d084da898b) (w 0x1f0447984210225 0x75430e80c90656 0x28c2618623163e 0x6600c80b70986)) (q (w 0x20fa051c6a7052d 0x1b415a40b78f6a 0x44e14682bf0cc6 0x221405bc0b710c1) (w 0x1bfe14889a48ab3 0x200a39ac4e70e69 0x203c08947a1857e 0xbc29841138f42)))))) (q (q (q (q (q (w 0x109429847b58726 0x25ec0ee47fb8a5e 0x108420e852c9007 0x240e29c87b49047) (w 0x252e29887550a59 0x21da4aec8df1205 0x13a4530496d9686 0x266642a885d1307)) (q (w 0x125c2ea82910f69 0x6429c895d0f3e 0x25762c686f68f6b 0x1394046871f0e32) (w 0x2c2c25d88de8e3f 0x643da84f90e3e 0xb842c286008f6b 0x1292170c5d515da))) (q (q (w 0x160c1ea86011aea 0xb8617085d317f6 0x2962252c4e90cf1 0xb8465145858ec6) (w 0x1262170c01911be 0x1e7c25e8799043e 0x1ec424cc4bb14d6 0x125e3cf84970baa)) (q (w 0xee2170c01905c2 0x2ddc018802b07e2 0xee23b1c8df0942 0x10ec58580310056) (w 0x13e43b184bb13d6 0x14e43da82e10b9e 0x163427f47b58032 0xc41f88a26934b)))) (q (q (q (w 0x237c2508b770e3e 0x26ae00c84f90b9e 0x2c2c38f8031144d 0x26ac25d89eb0876) (w 0x643da82e109f2 0x1ed646f807485c3 0xb824e2cb9b10a1 0x125c00c47b58f6a)) (q (w 0x1ef441d44978f6a 0x1ed64408d0f10ba 0x4d446f8ccb0f3d 0xb8424b85d100ea) (w 0x110446f846285c3 0x12643d88ae8892f 0x13e458584628f63 0x1ec625d84410f62))) (q (q (w 0xe442398b3b08c5 0x110425d8a6b0f62 0xb8600c82e1092e 0x26ac38f85390ec5) (w 0x237c00c85cf09f2 0x1ec652c8876892f 0x26ae01780310a61 0x34c24eac4451ae1)) (q (w 0x328c1728a1b00e2 0x25ec17384a3097a 0xada172c9d50baa 0x1c40ea83390bca) (w 0x31440168ca3005e 0x27544d582e50ba6 0x152c6cd860685cb 0x16da173c4e90b1a))))) (q (q (q (q (w 0xb9400c427584ea 0xee438f42e585c2 0x10ec585802b0062 0x13e424b84bb13d6) (w 0x2c2a4ecc01905ca 0x13e424b871f0976 0x644ec853705ca 0x1b4479852e892f)) (q (w 0x11144d549d99296 0x28065db885093d3 0x30a250ecb011615 0x1ec41b48d770aea) (w 0x1c04383891d11b6 0x2b46a687b18896 0xac40ec80ab144e 0x2afc4164a218a66))) (q (q (w 0x377c3d880bb1076 0x1ec62f282b701be 0x288429c85370a42 0x255c5b387d10672) (w 0x1e4170830b14d6 0x13e42e884e500f6 0x237c4f583f50956 0x12a420e842107e2)) (q (w 0x173c00c8075026a 0x189a170c49705ca 0x287446f42e586fa 0x326c4224497826a) (w 0x28c62c68876943b 0x29261b489fb1065 0x14b429c8c391005 0x1ec6b68423084e)))) (q (q (q (w 0x14ba401c2e10032 0xbca52ac26b04de 0xc44a54225844a 0x644ea8ca294af) (w 0x135c2f1877094ff 0xb8452b8a7f03aa 0x1c400c85d513aa 0x1ea23b8c9d51006)) (q (w 0x275417087710882 0x1ea622988568ee3 0x1dc03882910449 0x9bc37f80729007) (w 0x1bfa52bcd7913ab 0x2904299807304d6 0x9d42994a5794ae 0xce213aca5700da))) (q (q (w 0x89425589eb1442 0x109c03a81351966 0xb8413a807b0832 0x13e42e885cf09ca) (w 0xa6213ac0190ee2 0x2ccc4284a218d56 0x1e3c621889710f6 0xeec1618a210eba)) (q (w 0xbd4056815d018a 0x118419180ab0be2 0x135c09a838f08d2 0x14a421180311482) (w 0x17442e782e104ea 0x9d600c877109f2 0x1552230c3390449 0x35cc18c86071b36))))))) (q (q (q (q (q (q (w 0x26946b945299282 0x38427f85290c0f 0x161c3e885e308de 0x13943cf8a770782) (w 0x147c29c84f90b9e 0x83c09a85d11996 0x14dc3b8871f0dfe 0x1adc15245298032)) (q (w 0x250430689a58f1e 0x31c07084ff0c0e 0xc2c47785e308de 0xc143cf852914ee) (w 0x14e427c85cf14d6 0x14dc3b8871f0a3e 0x118426983230032 0x4d427c85d105c2))) (q (q (w 0x9d429b87710e3e 0x257441d44618032 0x1ec43e844ff9066 0x1e7c182895716ce) (w 0x12ac29c852109ca 0xb8426982250616 0x13e429b871f026a 0x32cc3b885d10032)) (q (w 0x1c7c23082e109a6 0x643b882750a6e 0x13045fc89128a3f 0x148438f84610a3e) (w 0x1dc417082750a6e 0x41401f42758032 0x11d43ce846f0be2 0x200a082c5cf071e)))) (q (q (q (w 0x13e413a8133030a 0x9d600c82e10ee2 0x27ac1dc83fb0875 0x162437b87190ec6) (w 0xbc01580750a66 0x173c27c808d0062 0xb8600c89ab09ca 0x9d421dc5b1163d)) (q (w 0xcb44af44618032 0x147c21d800a8a3f 0x1c6a21dc01904ea 0x16242d3852183a6) (w 0x147c230807f14ce 0x118621d801904ea 0x9d4230851d163d 0xb84230c0190a6e))) (q (q (w 0x11ec124443b8876 0xc401586110f3a 0x64039800d1482 0x9d421d84c70986) (w 0x139437b808c8493 0x290453389ab0b12 0x14741968a728a3b 0x131c00c82490c46)) (q (w 0x29ca124c2750876 0x181e19685298c46 0x6412486f78016 0x92613a843b098e) (w 0x15d464b8cc3160d 0x10dc0d3871b0e33 0x1af45338dab0062 0x1d8e0da88448e3f))))) (q (q (q (q (w 0x14e426386070e3d 0x10ec00c82490a6e 0x10ec26386f704ea 0x1bba124c2750032) (w 0x9d417084c700e6 0x29ca170c2490542 0x131c3778af90bca 0xa8400c82e108c2)) (q (w 0x9d4124832b051a 0x1bfc3118a5a85c3 0x9d4124832b05c2 0x92431180c88493) (w 0x13e42db424984ea 0xbc03989ab0a66 0x1e1c541402f8062 0x2492170c1d9057e))) (q (q (w 0x357c434443b8b56 0x16de0be87f288c3 0x2652303c3350c2e 0x9a230bc6b911ca) (w 0xaa134c1750eaa 0x2c9463d46f78016 0x207a38fcd9f0b86 0xcc453947719b6a)) (q (w 0x1e7631187ce8f0f 0x31da3d8c6230c35 0x2a2c63d47d18b62 0x16dc31049258b86) (w 0x26ae31185ee92bb 0x2df2510caf50139 0x15d46644a57994a 0x205e40b85ca94b7)))) (q (q (q (w 0x16cc0eb83930a65 0x16de03c85b694ff 0x1df44b58b290e3d 0x2e6c427471f8eee) (w 0x1c7c2ee8a81912a 0x257603c895c8e3f 0xe443e88b450ee1 0xcec44847718986)) (q (w 0x15d443c8883112a 0x92c2c3433b912a 0x17fc5348ca68497 0x6343e445878bf6) (w 0x13841f6858f150f 0x25e462b8a5b0b96 0x21d444784370aea 0x25ac38687bf0fe2))) (q (q (w 0x1dfc3958b290eee 0x17643be89df1366 0x2a3e021810a87db 0x2a8e4408b2710ed) (w 0x3442098c1310951 0xf8c26d4abd87ee 0x10340b943e387d2 0xfa620e87f282e7)) (q (w 0x81e0eb803d040d 0x12a2206c32f0c41 0x4d45b743e987d2 0xcb430d85f700e6) (w 0x154c2dd85548bef 0x1d2c26d8bd10aab 0x17643bf872b0eee 0x111c22a8c188b77)))))) (q (q (q (q (q (w 0x23ac05680ab018e 0x25ac3ba89cb0b76 0x16ee14885d90eee 0x1d6c1d2881709c1) (w 0x1ce44b5890d0e56 0x10dc64b857506d2 0x16ec4128879112a 0xc8c17a85d509ca)) (q (w 0x1cc5e68291041e 0xf7420183c1093a 0x31442fb8151181a 0x54619687eb0986) (w 0x25ac64b87630e65 0x20f2201c5d90eee 0x100c43c884f135e 0x9ac29944039ae6))) (q (q (w 0x130c03986ff0726 0x5460a8832d098e 0x86e3cf84930435 0x86c0a88dc500e5) (w 0x1f6a0a8c32d18a2 0x15d40b9c55102e6 0x193434f86f3042a 0xbf44cd857d1802)) (q (w 0x26cc55185150a26 0x1d2c4ef88e50e56 0x1df43bf896b12de 0x176430583dd0eee) (w 0xbd4535833b0e1a 0x86c16684850bfe 0x5442c486110b66 0x54612784c3065a)))) (q (q (q (w 0x124e2e883930a69 0xbdc47584471491 0x1cac63f899d0fb6 0x1dfc4b589271396) (w 0x12762ec87770eea 0x220c42f84891079 0x2be4512849d10da 0x151423e82010406)) (q (w 0x9dc12082268403 0x15cc5348cdf0402 0x8062a281d70b66 0x4ac1848287047d) (w 0x180402e83db094e 0x124c10081d700e6 0x16cc0a8854503ae 0x131c26184c918a2))) (q (q (w 0x64c0ac83ea8403 0x80c51284028407 0xe4c29981db058e 0x13242d9804308fa) (w 0x80e26184c714fe 0x80c10086150b0d 0x29bc44a420182a2 0x333452e420390f2)) (q (w 0x277c3bb89271892 0x15d427485d90efa 0x1cac5d684db17a2 0x80c2ec8cfd0efe) (w 0x80610082278956 0x8fe43a84ef1405 0x21fc41c893308a9 0xe9453881890066))))) (q (q (q (q (w 0x10dc056844709c2 0x8fc4758cad12f2 0x272c3958b8d05ee 0x1df43ba877f13be) (w 0x80402983470bb2 0x546261847d02a2 0x1552100c29100e5 0x1bfc53b820f0782)) (q (w 0xcb462880730552 0xbd45fa423f8e96 0x1cc11f81350646 0x1ddc10d853b09b6) (w 0x8042ec877f0e56 0x1cca11fc151065a 0x114c440424180fa 0x14cc1b884db0aaa))) (q (q (w 0x295413583c109ca 0x1cc37f8a77041e 0xcb42d9821b047e 0x1dd44e587770e96) (w 0x130c2ec877f0e56 0x4d46848322847f 0x25bc223820100e6 0x80617f85d90eee)) (q (w 0x111c0dd8cbd11d9 0x6d41428ab303d6 0xa1e29d843084ef 0x114c1b88277109a) (w 0x54411f82011102 0x1a643bb896f0b66 0x17643ba89cb0efa 0x123c19142018986)))) (q (q (q (w 0x14d42e88073026a 0x7ac0dd845306e2 0x1cec4e5869d0d62 0x2c940da82850e62) (w 0xd2c2df8550847f 0x1b34393874d09c2 0x81c41e827d0322 0x8ec0dc83c105ea)) (q (w 0x1bfc53b8323041e 0x14ec03981350522 0x1f1c1968399109e 0x220c11f8575104a) (w 0xcb410d8201112a 0x6e62d981510986 0x1dd4100c4e91405 0x228c05a82e4840f))) (q (q (w 0x193446183ef11d6 0xbdc0d781b7171e 0x21ac5088c5f08a6 0x281c3e187f51102) (w 0x1ddc4b78927049e 0x1e0432187751396 0x1dfc3958bad0bb2 0x6e60dc84c30bb2)) (q (w 0x19e44278371050d 0x220c2d984e91936 0x54426181b9112a 0x8542c7817282a3) (w 0x35434f86f31826 0x2d5c62f807d0c9a 0x249c64a845308aa 0xb343ba89cb0e96)))))))) (q (q (q (q (q (w 0x232c523857d146e 0x17643bb896b0aea 0xe120dcc733035e 0x3004217864d0dba) (w 0x21fc3098af714b6 0x291c46583650372 0x25ac2ba8a370afa 0x1cac3be88e50eee)) (q (w 0x2eb40dcc5d90efe 0x86e2ec877f0e56 0x131406a8cb90c4d 0xe0c5c783810c9a) (w 0x317c22984551382 0x1f0c3fa8881111e 0x1ddc493896b0436 0x1cac5d687751396))) (q (q (w 0x35612785d90efe 0x5ca10dc1511865 0x195437d86a3042a 0x15f452380010096) (w 0x1f1c4b5874b02a6 0x15d4448858b104a 0x23a43e9885e8003 0x115446080c70376)) (q (w 0x20943e3870f0e7e 0x13bc58a83810706 0x2c5400081738b16 0x220c332824f090a) (w 0x22442c584ef0986 0x2254029832d059a 0x54626181510436 0xddc5288a8709c1)))) (q (q (q (w 0x1d6c2298215886e 0x12dc25c89cb0e56 0x80c398873912d6 0x1fe43e38399192e) (w 0x22542ba8883104a 0x35c248884e8407 0x11546008507050e 0x1cc41b883e306ca)) (q (w 0x19e438286890e56 0x20943fc86871406 0x23a414182888437 0x230454585c503ca) (w 0x24141c085750b16 0x114c22a8c01148e 0x25ac1f68b8d1336 0x1df44728b290eee))) (q (q (w 0x1cac5d687751396 0x29720f2c5d90efe 0x7242328581035a 0x6b61c080d901ae) (w 0x1e1a11dc53914fd 0x10dc38c423f8c46 0x24a2144c84304ef 0x8ec50e84e90aea)) (q (w 0x2cf42ce88308553 0xb9643280f110a6 0x7ac0dd8b2d0a65 0x1cc439d89cb0d3a) (w 0x209c4218507050a 0x2194274857505ca 0x3082172c5370b66 0x2d4c539882f0616))))) (q (q (q (q (w 0x19e409343098c46 0xa1c1b88309061a 0x75c4bf859d09ca 0x14ca078c0f10b66) (w 0x17341b8897513ba 0x21020ebc30d0cf2 0x13a40eb430994ae 0x75c4b0884683af)) (q (w 0x3c411f8309061a 0x16cc154853705ca 0x75e144886281e3 0x131c264824901e1) (w 0x3c60a880190986 0x6d4674830b0a51 0x213411fc28505ee 0x21ac00c84c70476))) (q (q (w 0x20ea11dc4c30492 0x8fc42689fd0b3a 0x21ac41087f50f86 0x130c078823b1102) (w 0x3c60a882490032 0x5464418bbd108d 0x8ee42188271a05 0x8ec4e88b7d1081)) (q (w 0x1df434c877712de 0x6ec11fc775116e 0xdc40d38c4d1a56 0x13e42d7862d08a6) (w 0xa2607887751396 0x21c40a8c53b02a1 0xaa629783711686 0xc3415181bb034e)))) (q (q (q (w 0x22dc3be89df09f2 0x2d8a172c4c30eea 0xb9442b81db0552 0x16bc316828910ca) (w 0x277c07884f90986 0x69a144c5d90efa 0xc341b882a993ba 0x22dc441885f08a6)) (q (w 0xc3463442e59396 0x14ec5a188788613 0x21b21a3c4f90876 0xd1a1f5c62d0612) (w 0xfac4278d2b06e2 0x217c17286c90dce 0x130c316886d09f2 0x130c2638a7c85cb))) (q (w 0x16bc5b184f90a5e 0x2df21f5c0f103b6 0xdc41f5884f0c52 0x16bc17281db16c6) (w 0x220c078862d10da 0xedc2890986 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69291039887359135283248042041133088796),(3,12544231877068374728708),(4,140753260478620),(5,113261375897747),(6,963883581633183830),(7,1049465171914481850),(12,16711991515),(13,108209781791925588034134052),(14,15906611389),(15,117658147291287),(16,1196039),(21,1196169),(22,1237138),(23,1144041864204763282),(24,1630354),(27,145138219417609),(28,145140366901257),(29,145140367032329),(31,11275534473),(32,13423018121),(33,13423149193),(37,15089778950057228369924),(38,1148520721666203814),(39,25703448656),(40,193141617416390632146481496068),(41,1035948325181276280),(42,855784546461073431),(43,8707921675162345603239),(46,13758865594),(47,13691617436),(52,14942214005766452543494),(53,2793753),(54,113262516822174),(55,9150409311109021220904),(56,1302674),(57,1433746),(58,1695890),(62,2545817330752501710854),(63,8781690634858308944030),(68,71939646596776409353797790),(69,1035941175671111782),(70,127008827916394),(71,8539208913156592195588812284411908),(76,1878015339741216787),(77,2029326516585909895176),(78,8191340772507713486999),(81,27649343524),(87,169328817414163),(88,1053968771340230803),(89,233653469503535),(91,76773504844988201302474812),(92,200560190634605772989733584900),(96,14161215637),(97,10470203538),(98,10470228117),(100,1153061707037761695),(101,1612347497383387183),(102,1121523315305283753),(103,8560262140983932141704),(104,230905965559888),(105,963211045192985778154459234310),(106,579425459516234542723730456648),(109,10256632915856673923090),(110,10256777031044749778962),(113,9408663729243554046105),(117,569519521534910338388012220568),(119,819742003801809042),(120,1148546562806997167),(121,1004420376862851223),(122,100065961246871),(124,1724912746170343449),(126,10201530373),(129,25703407638),(130,75264192600717190279798952),(135,4665489063923407512143168527319176),(136,5172549303713279510615029317836936),(137,9187406393047214530718),(140,15121510078609214046209153087049875460),(145,14757800614821955338267),(147,963872585039921214),(152,8191340772507713265811),(155,105014568673383),(160,186938452066333),(161,175926021586973),(162,22817677389),(163,22817513501),(164,8120729629),(165,102266125508775),(166,129660688624812113319378964),(167,119857573224594),(168,74961998039294532639178811),(169,107603548566656448660209682),(171,1387248333408419900),(176,42706621968369845023651002124703621292),(179,435579043755315770397467999636953747382290),(180,9798934639),(182,391847256468676627),(184,15495544262687186960406),(185,1030041073096857482842730192983),(186,70125298424964860758704264),(189,7010587002960048496790),(197,1148521271623344298),(201,10805821596),(202,10805821592),(203,10805805208),(208,234974297003670316004045373371446145005264809475751940),(209,15385025933329542971427),(211,1148547113099509926),(212,140204444549336),(213,267919925962115268240096580871525649321124254770577412),(214,2194624166878898414530382237116577753461997849535978717188),(217,27985150020),(220,4665484103698445001249919234064400),(228,32702247757060326469492569090925101119817442705412),(231,8486186877131021803575),(232,10847144907794660253730),(233,7382851657),(234,140753260732603),(235,900822191330648122),(237,9408956497308019286191),(238,100067236446375),(239,126455515512999),(240,126456052433063),(242,70730646913609992655003694),(243,14500672089999544549380),(244,175925887361063),(246,983013855503596981728575774744),(249,1148538315932745878),(253,7895751455734026125371),(254,59380205166617),(255,66524480495647),(256,3383403),(257,1117021364810612809),(258,1153058408234557609),(259,3088491),(262,11363505130766130610182),(264,7017978669840536462358482102829060),(266,500954132330151616249995368688034422767620),(267,199018786119754),(269,41210895654807114286761157567753936951),(270,8707921659766834151599),(273,105015844110507),(274,8633932013241554550938),(275,136355147129032),(278,207262103068720),(279,118478825963314075041660934),(280,23623073823),(282,2555858464789129534723152861593606),(284,126941195826498353548836900),(285,1333167755557814310),(286,12027736546106405347394),(287,1697959326315249702),(288,36573953957338075038351366),(290,6912966729),(292,16711901371),(293,130307833028797),(294,491549),(296,1148548761762848943),(299,1333126515751460900),(302,139650191056955),(303,1058470172212977850),(305,1196037),(306,1042376646128157990407521828868),(308,72241877939066984071413896),(314,139654688628923),(315,7181246505),(317,12685025454),(318,15532482791228523544580),(320,3652793136153727483908),(323,8781690621113876734121),(325,11879694508),(329,14647012052442963558404),(330,9408807852129016660127),(340,93701159918084272224190519),(342,819738699226374198),(343,188022327271455),(362,75264118629071318339141782),(364,30830375736082308503060484),(367,103915862737067),(368,75264192600716638376313001),(371,572016533485207614),(381,139653681111143),(382,169328817528867),(383,8121049156),(388,175925820317737),(392,1039908020453239810199916691460),(395,3800421122589392420868),(397,64473561576999749137483089975401644036),(399,13577704460441560662074),(400,1153051812507123899),(401,846779546229661850),(402,1396185707164459033),(411,1121514518205505689),(413,9150639029330942427256),(415,1612349146651091011),(416,8080646800015889784982),(418,113812272791734),(419,812163627843035709718678929478),(426,1121515067961319577),(428,15385025950923876761667),(430,188022327271443),(432,199018987479114),(435,1540292102368976935),(438,9482684920208349946003),(439,1671365),(444,1039893209746705806559329435652),(445,180326819881033),(447,569483248557709473859642834972),(450,12027664488512367419458),(451,12027736550504854511682),(452,1148549312122773662),(457,117661570236615),(458,126457663258823),(459,126458200178887),(461,1585317651268821061),(462,3800470679781775056964),(463,12101455968956655894536),(467,128655075156022),(469,61146719064304150249773517953772339204),(472,1117021362931138618),(477,75263565298804501731590297),(478,1121514518205628585),(481,128655344074879),(482,145655974592827369775372087065332959723524),(484,1058466323385409690),(485,6287861445035046257876057496616964),(497,23622950981),(498,855786745887121574),(500,8634076146023964139674),(503,21475319839),(504,1712331),(505,1720503712730833002),(508,109962438312082),(511,140752253984965),(517,995399983804268701),(518,1148548761762881695),(519,8458710629300250961646061441122310),(521,15495760461860801429574),(522,195720318345284),(523,1896059428487593992),(534,77682671366174216857993366),(541,8671014676765800259753),(542,1144016572148547710),(543,14027423944),(551,900822190257070152),(557,846849518089026347398855147542),(558,8670825501388973662362),(559,8523669566),(560,1387235141550932070),(561,122060220809362),(562,2089303612203088261587729672962052),(563,65289410679062857648423062),(576,9150562459340311437449),(580,47832715681817),(584,188186834760201105790816354310),(586,1071985918763294931),(587,70730351788228314702241939),(588,8670987649670008258747),(589,69823546725023656029962390),(591,1531323939065397302),(594,7181361222),(601,22817759309),(610,579387977797812130688010534940),(615,139652943790294),(617,139652943757487),(620,13578244850610369708080),(623,486439342659993632),(638,9150584980638191050872),(639,8633977029992951595032),(641,210018935758907),(645,1032545359131655478444669755396),(654,70126220861262032025141394),(655,1148544913472184495),(656,128652659245129),(672,9150553435095270621276),(676,15534036572138132701275),(679,60480388128809),(683,1585406720233947228),(684,76774685571731203803299900),(691,9408825884121323061434),(695,1261107961422856214),(701,118780983649254736360767492),(702,23891632173),(706,38387342700277415222050820),(707,140753193631930),(718,136902687924377),(719,23623065680),(720,69825901289551),(721,1612358492499599401),(722,968378385838825619),(731,8634076146023964074143),(732,1153061708111864023),(736,131407075934375),(739,572015983461064726),(742,3539042),(751,841892324332669875820286836740),(761,9445854489604351402137),(771,42373990440961601020782400536692834478),(773,1053968770064564326),(775,20736843798),(779,170980970905638),(783,140203706269759),(787,14351864145614343290884),(789,14499438098204019703812),(790,1148547112294113455),(791,14647012050793696116740),(792,195720318345257),(793,14794586003383372529668),(794,14942159955973048942596),(795,14794631044877875544068),(796,15089787958356128956422),(797,120960977461407),(798,111232982473814757773639728),(799,65289927183393321821347976),(800,172627486793754),(801,3547457),(802,23622975519),(805,3252489),(806,14315015698961427202052),(807,118788325313782835046383620),(808,14610163604140780027908),(809,8486331036855090610326),(810,14942204997467551956996),(811,175942530482221),(812,14351918195407746891782),(813,1582216129875072045039775274549252),(814,14610172612439680614406),(815,1582161660512826952449269436645382),(816,77077249216667869783638070),(817,9187320822454331687062),(818,29),(819,3473506),(820,3186967),(822,9408879931715770310831),(823,10293580449398241935364),(826,3449113),(829,3547417),(830,3186971),(831,3219739),(834,3448930),(835,3506274),(836,3514711),(837,3514715),(838,6912696361),(843,3449129),(844,3481897),(846,3547433),(847,3186987),(848,1153058409308414153),(850,69521425968616984666505402),(852,495455339551580233),(853,3449141),(856,3547445),(857,20669898793),(859,3449143),(862,113261375971486),(863,1148548761762881719),(864,3416379),(866,3383643),(867,1196049),(871,175925551816736),(873,21542699040),(874,3416411),(875,3416162),(876,3219787),(877,10441334570166161858626),(878,3187015),(880,3252551),(881,3318087),(885,25704325207),(886,23019380846),(887,9408767321931125080118),(890,3383399),(891,113261375897737),(892,12483444794),(894,11275485224),(897,53880633655332),(898,7248560196),(900,1144006674530418780),(902,15705358435),(904,231454446207017),(906,927837191354384408),(909,15704670314),(911,9150639012835180265580),(912,16644194424),(917,3514721),(918,12215009334),(921,8121049124),(922,187473981136964),(923,22079569988),(926,19865600017),(928,69825901084710),(929,8191322758108935610527),(932,562164749229097570219611947317471586861060),(933,3416427),(935,3481963),(938,131405465313438),(939,8120827936),(943,1121515067961434281),(944,9408825884671951364297),(946,342297763620593673),(947,12819243180),(948,279256165937184806),(949,463903750927867945),(950,1071985919098699949),(951,109963175854134),(952,42373889021485942711203463083947671710),(953,1121523314298650777),(956,9408956492909703970936),(957,130857387704466),(961,616566079247609641456335503534),(962,74962182506741867878875302),(964,102264782684218),(965,130307900022971),(971,202317522083888),(972,15906726044),(973,27984732180),(974,1148554809949216943),(975,14832853164),(976,1121499123834806441),(978,118761685926034),(980,1540348732519268406),(982,1148547112294277310),(984,140204444598462),(986,8634040096882087157866),(988,1143997876692041787),(990,47832917008409),(992,1076488969238724799),(994,188022327386179),(996,193141617527008043445176549380),(998,6912925769),(999,1153061708111470767),(1000,9408879931165477650614),(1003,1153061708111732943),(1005,195720318378052),(1007,210019204644991),(1009,1630362445917511754),(1011,1153061708111863998),(1015,139651399532613),(1017,8634076146023964197018),(1019,972889683188547730),(1021,1044962122311262374),(1023,1053968770065154102),(1025,1053946778959995034),(1027,7181492294),(1029,1121523864993865881),(1031,113261375897751),(1033,1477307135037325382),(1037,981897980142665818),(1039,67103463608383188885553298),(1041,1044962122311262411),(1043,102265856147493),(1045,14832304277),(1101,202317522083881),(1102,8560329690579088072873),(1103,7969961829224420925593),(1104,991330),(1105,14462598659850004201478),(1106,1582191371073917402547305542893572),(1107,2089281327771555914135819929124868),(1108,9187519002281500098761),(1109,9408897944465281007823),(1110,2883661),(1111,1071986469458731210),(1112,71032767724088454567911571),(1113,4103821730129905604458846211468615068827123718),(1114,1153061706769293471),(1115,3383607),(1116,138849662660683214131357996978021152636932),(1117,23690182676),(1118,202317522370607),(1119,1541626551262151142886546465669124),(1120,196819762864166),(1121,14499483139698522718212),(1122,753693),(1123,3449189),(1124,616566079173800140566827688102),(1125,23891640325),(1126,53882244333604),(1127,210015244574767),(1128,129208120131762),(1129,28253544518),(1130,50583373946950),(1131,1396172513494884393),(1132,93700385060214147364929591),(1133,3481957),(1134,140753327759565),(1135,999920078253678739),(1136,8781695141208057634991),(1137,1148548761293119647),(1138,3481959),(1139,2941239),(1140,2089303614319446410256819423412228),(1141,8120664084),(1143,17181548747),(1144,1616818657256849444),(1145,131404995747998),(1146,199018987479082),(1147,9187383865151929393302),(1148,195720318345252),(1149,195719647010852),(1150,8707854109071696756923),(1151,6287802019077125185725624316198916),(1152,9187518998432269516950),(1153,616563963369094326634698580114),(1154,188023401275471),(1155,8523413693780588830886),(1156,1396185707433091094),(1157,188023938146383),(1158,3514697),(1159,2523141),(1160,12138236856667090534426),(1161,968378385771577491),(1162,66527836299334),(1163,927841590474686518),(1164,6490571638195020065915256388501508),(1165,66527836340265),(1166,3383679),(1167,118789949816213272380178436),(1168,25636626463),(1169,2924853),(1170,1657434625310310508),(1171,3416405),(1172,7248560201),(1173,6174507033),(1174,792376537183740426608500523067),(1175,22884417556),(1176,2924885),(1178,3514709),(1179,3137657),(1180,1148518521434792083),(1181,8120926276),(1182,991335),(1183,986406529182982294),(1184,1053942379638014006),(1185,990912328639176863),(1186,2785285),(1187,23958618180),(1188,2531426),(1189,8560329705973794521246),(1190,17047027771),(1191,25636626511),(1192,120410684702774),(1193,8053252101),(1194,25636626487),(1195,986391685037899923),(1196,170432825581606),(1197,140743327277081),(1198,77077802704576068928028831),(1199,1148544913472209071),(1201,175925887311897),(1202,9187518980837935972488),(1203,3514649),(1204,2548009),(1205,3416421),(1206,1477309334060613702),(1207,3416373),(1208,2302073),(1209,1445781935498248251),(1210,3547447),(1211,12550823990),(1213,124258908332215),(1214,414375150746861588),(1216,841892324333381506139230371880),(1217,60480388161609),(1218,3137889),(1219,69825901330505),(1220,8781695141208057897161),(1221,1153061707843354831),(1222,1153061707843297487),(1223,1148521271623344282),(1224,8781695141208057634985),(1225,196821105041446),(1226,196819494158374),(1227,196819964190790),(1228,8633977046484485242934),(1230,1585395725117882474),(1231,1144019321196175518),(1232,8523702340),(1233,66527366266918),(1234,210560637919254),(1235,119860459299015),(1236,1022439721631121555),(1237,140204444418232),(1238,1153058407294886057),(1239,4899282969),(1240,53882244374569),(1242,1245189),(1243,2892117),(1244,8191340772508049162427),(1245,1053959971824058454),(1246,111228554858840585612877922),(1247,4899282964),(1248,23891599405),(1249,51509674140279809521450803599419424772),(1250,1144006672785457259),(1251,1071985919501590726),(1252,22884876361),(1253,3383639),(1254,3449175),(1255,69824827408446),(1256,170428262178854),(1257,59380540866633),(1258,1076480720217006255),(1259,991237),(1260,8560329705973794463902),(1261,210015244214327),(1262,170435509993527),(1263,3481929),(1264,8120729620),(1265,25637544063),(1266,927843789497942074),(1267,67103463630901187827941534),(1268,1044962122311360723),(1269,1810629),(1270,70126220762173494508462216),(1271,1663173),(1272,1144036913717919918),(1273,20670021657),(1274,188023401275465),(1275,131403854708903),(1276,881516070650818640470322839558),(1277,22817767449),(1278,3209999194948445978628),(1279,169336066211899),(1280,11807060213846898098236),(1281,3383394),(1282,3088482),(1283,991339),(1284,8781690634857973596329),(1285,77077839544019371282784442),(1286,18790686742),(1287,1076469725167837367),(1288,20670013476),(1289,153933305790472),(1290,549710364954050971720331018386),(1291,175925820317728),(1292,175926021677081),(1293,1071985919098437788),(1295,175925551824927),(1296,70730351788228314702233751),(1297,170430141227039),(1299,75264155603631956639121576),(1300,175924880646176),(1301,175926021562405),(1302,27717001295),(1303,7933050311282644942999),(1304,1053952272491208776),(1305,14315092277748352286724),(1306,824256599484973119),(1307,23891632196),(1308,572017629976780838),(1309,633902376736029476273035395222),(1310,1121523865061089433),(1311,8560081976655388672039),(1312,8781695141206715383966),(1313,2287643980713353723912),(1314,7248560164),(1315,23891632205),(1317,170428262178838),(1318,574467049787041904899951878169),(1319,14315164335341316472836),(1320,202317387866160),(1321,9408884439712907468966),(1323,7181131817),(1324,25636626539),(1325,66527836332112),(1326,66527702040612),(1327,8523628606),(1328,60480388087881),(1329,17180762173),(1330,25636626491),(1331,927851486079336520),(1332,15906717853),(1333,13691756731),(1334,6577381398),(1335,7181402185),(1337,1153061707843092655),(1338,9187302805307043135638),(1340,8560226109437798056007),(1341,67103500542403732950991004),(1342,8597223187524143866025),(1344,1117021361723605102),(1345,8523251547150365376681),(1346,23623073865),(1348,22817767497),(1349,202317522370601),(1350,8560329705974331408550),(1351,60453080139243292447654036),(1352,1612349146650828835),(1353,2531431),(1354,8560118009301235474568),(1355,6174613572),(1356,188022327271449),(1357,175926021529625),(1358,8121049161),(1359,500948815418089239960512506049772910592004),(1360,6107562057),(1362,66526292525078),(1363,34088887386153),(1364,25703448644),(1365,28790415382),(1366,23623073817),(1367,999917328870719671),(1368,753689),(1370,58830785101897),(1371,50583373799449),(1372,162730472685576),(1373,196819964190758),(1374,120960038035642),(1375,69826169520169),(1376,140752252813353),(1377,56631023558729),(1378,93700901641122298884218921),(1379,1058450378587521197),(1380,27717591127),(1381,53880969199657),(1382,3449191),(1383,3137895),(1384,3137847),(1385,828762948696719423),(1386,8523276326),(1387,495452590436704297),(1388,13208364209366475661353),(1389,1017933926738911415),(1390,20669825049),(1391,136901614297225),(1392,1121523864994128056),(1393,23690469431),(1394,126458535764070),(1395,753737),(1397,25636626535),(1398,8670969634171383144620),(1399,8523224525002509721750),(1400,3449173),(1401,1148549312122437783),(1403,196819762864198),(1405,20670021673),(1406,9187446923243293974664),(1407,8781690628810659405990),(1409,7969853728537095381128),(1411,202317387923497),(1412,153933775577096),(1414,8560118008201522495624),(1415,170434436251703),(1416,28186763326),(1417,193520221102105),(1418,495452590436966470),(1420,3449161),(1421,28186476617),(1422,51509674140279809521464314398301536260),(1423,140204444598494),(1424,69824827285529),(1425,69824827482185),(1426,23891632169),(1427,1612349146651091017),(1428,3481969),(1429,194071184875561),(1430,22952861783),(1431,77077839584549566758051999),(1432,1148548761561784510),(1434,69825901289545),(1435,1040487),(1439,9445854480257496055977),(1440,69823805015482680128946344),(1441,22012305478),(1443,1153061708111864030),(1444,9187478466036227449015),(1445,614088383898493834126666432648),(1446,1144027566728003710),(1447,12064512921968861904900),(1448,1148547113099706558),(1449,1153058407294771353),(1450,1044962122310475847),(1451,310768716663095302),(1452,7248633929),(1455,9408807860375689478291),(1456,9408915964910835785879),(1457,1071985919434211494),(1458,170431751839791),(1460,8781713157805590569165),(1462,8154316667875466035357),(1464,1062978720179642575),(1465,745497),(1466,8523251548799699968169),(1468,1409189),(1469,8560293671679284551816),(1470,20670013481),(1471,2150128559605563465813169839144966),(1472,21542436884),(1473,8523309097),(1474,126458199302230),(1475,3416167),(1476,9408879922918737649830),(1477,900767758927708167),(1479,2785357),(1481,990912328102305951),(1482,17181671533),(1483,3137634),(1484,69825565515831),(1485,7382851625),(1486,1148538315932745874),(1487,1153058409375260825),(1489,8560226110537645736072),(1490,105015575642279),(1492,1153058407294886041),(1493,8458611583518269317304675373039620),(1494,2883601),(1495,195720318099492),(1496,1144016572148334655),(1497,180333329301511),(1498,1338772741642229448518014897012740),(1501,1153058408234410137),(1503,118780983649272328546811908),(1504,131406002454727),(1505,24482555826290342481674244),(1506,3137857),(1507,22817759257),(1508,121510666272957),(1509,14647174204573161676866),(1511,12212086874558538317828),(1512,128656283091025),(1513,202317522141225),(1517,876612),(1518,8191327264458147291289),(1521,202318663213129),(1522,1153058408301404313),(1523,22817759305),(1524,6174310425),(1525,2695449),(1526,1769965783800217604),(1529,195720318058537),(1530,1117021361723490364),(1531,24696963149),(1534,2523165),(1535,20670013469),(1536,2883613),(1537,4161241113),(1539,1153058409308299417),(1540,128657222557782),(1541,25301958886),(1543,8120926227),(1544,20106155578099720460747616279288922116),(1546,136355146301539),(1549,8523364151435908554902),(1550,8523364151435908800665),(1551,6174507028),(1552,4161232921),(1554,27918327870),(1555,462796979918535004008360628671263985942532),(1557,9408830389920309264538),(1558,22817767443),(1559,11806952137353191014462),(1561,15705358457),(1562,188022327042067),(1564,14698569935),(1565,193519348686880),(1566,188022326992915),(1567,25234964487),(1568,1878035133500973082),(1569,210022425870463),(1570,1270064574820999191),(1571,1062978719843868847),(1572,22013345799),(1573,1261136548725604374),(1575,990912328639266975),(1577,190221618995229),(1580,175930383753241),(1581,124259512279187),(1582,22817767453),(1583,2785309),(1585,23624130633),(1586,3448935),(1587,15533698868694855499863),(1588,175926021677097),(1589,9482693929058885583050),(1590,230905965142041),(1592,1148538865957069002),(1593,22952468567),(1594,7969822189045649948808),(1596,24482445145825900224364548),(1598,10256777031044749778965),(1601,8781708649257691111597),(1602,945890769034245238156711133275),(1603,9777116656828877504516),(1605,94909827262544455701856282),(1606,1035930177400332346),(1607,23891386409),(1608,27985272935),(1609,210015244607550),(1610,22951944199),(1611,23891632201),(1612,24696963089),(1613,876585),(1614,210022426263679),(1615,20737196052),(1616,71939794188743398412320967),(1620,175926021685295),(1621,6577422404),(1622,8120664089),(1623,180333329285137),(1627,1148544913002586302),(1628,3416099),(1629,3448867),(1630,1071985367463542883),(1631,28253323300),(1633,3023205),(1635,1342104577746755623),(1636,66527836340304),(1639,8154307660125851435165),(1640,2547810),(1641,846779546229489727),(1642,1153061707239121071),(1643,128653061865505),(1645,139648178307164),(1646,1603422219597004868),(1647,14966595740),(1648,139650460352638),(1649,860289795624386715),(1650,126456320434234),(1651,170849024859902946555495235588),(1652,34088887386148),(1653,25703448649),(1654,21475344413),(1657,6577422361),(1658,9187528014428490023111),(1659,202326045212752),(1661,4161241129),(1662,136355146072132),(1663,245135098992517563206298812420),(1664,1153058408234295449),(1665,162730472685604),(1666,233648972677156),(1667,1751954682080706564),(1669,128658296529007),(1670,1720503712999268458),(1671,1053942376886517823),(1673,5838675990),(1674,169331032367140),(1675,188023401275459),(1676,1261134349702316054),(1678,1657495094422855727),(1679,14429905047),(1680,972895731106496695),(1682,8191322758109136625814),(1683,837769594772381754),(1684,15384863813639971618842),(1686,12282388639),(1688,1144045709810909342),(1689,7600842271575117381691),(1691,1720501513976463487),(1692,8523702345),(1695,8120729625),(1696,11806952127454230577184),(1697,986404329623052438),(1699,14094456499881630875806),(1701,1269911),(1703,126458804109511),(1704,69521204589670402100879510),(1706,50582434381849),(1708,6174613529),(1709,9187334333253817671830),(1710,1035927976698961979),(1713,7379535368840882700360),(1714,11806735954669432430646),(1715,69825901027369),(1716,8486340043503917629498),(1717,1144050657008746559),(1726,139653681725608),(1728,131407344664779),(1729,1261110160446144534),(1731,13577947662515201490992),(1732,7896044233144138186810),(1733,1117005968963780728),(1736,210022157435007),(1737,24092573716),(1738,8191345281055679815827),(1740,12282175639),(1742,52178486636574304610812633008891363332),(1743,13577857590521580322922),(1745,20669825053),(1747,196819494387719),(1748,13208364209366475874383),(1749,927837192025522216),(1750,21475344401),(1751,89470250856639041773010968),(1752,9150512907099087233144),(1754,128656552321170),(1755,8670956106328527184019),(1757,999919527894007967),(1759,175926021677104),(1760,1189016826643021833),(1762,1053968770736283795),(1766,3137639),(1767,131407344877727),(1769,13577857572929394262096),(1771,20106155585527360696459897928683667460),(1772,3959873561),(1776,8486340027008492027963)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2108574 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36423284f31141 0x214c229845501ae 0xa263d7886910ca 0x304427385950a25) (w 0x72c18683ef0cae 0x1fa418682a31802 0x114c3d4887f0f6e 0x1df4472877712de)) (q (w 0xa243c08643116e 0x272c3bf872b175a 0x18b402985d90eea 0xb96261824f01e2) (w 0x31a417e88b91821 0xbf601482f70cae 0xc3415180d701b2 0x22dc4b7824f10b6))) (q (q (w 0x249c4a287810c86 0x1dd44e584550eee 0x17643bf872b1802 0xfbc61e865e87d7) (w 0x115417b8cad0532 0xfb61c183811386 0x25bc493894507d6 0x1e0432188b70eee)) (q (w 0x1dfc3958bad0512 0x14c2ec87751396 0x130c12780f10c5a 0x143c0fd43eb8052) (w 0x21fc42b830d0546 0x2eb414488b707d6 0x1dd44e5877f0e56 0x3c431680530bb2)))) (q (q (q (w 0xb9617284c3049e 0x76c3168ce500a5 0x6aa1f5c0f10986 0xfbc47580b509ce) (w 0x6ae60082f71422 0x114c43f87b70fd2 0x23943bb896f12d6 0x190c3ba89cb0efa)) (q (w 0x1dfc3958bad0f02 0x10445e944038bb2 0x5ec32f884b085e 0xfbc4758839187a) (w 0x2ca412782f713fa 0xa843c086430efa 0x1ddc49389450052 0x1dd44e58455018e))) (q (q (w 0x244039417b8bb2 0xfbc656865e8823 0x5ec1c1841105ee 0x1dd44e5824f08aa) (w 0x1cac5d687810c86 0xcc415085d90efe 0x1edc0d5417b8052 0x100c014817b10fe)) (q (w 0x1ddc4b7896b049e 0x1e04321877d11ca 0x17643bf872b175a 0xb9431684c300a6) (w 0x5ee0ed83eb01e2 0x9c44ec8cf5034d 0x13e426484c70986 0x14e421d41ab8032))))) (q (q (q (q (w 0x188c3f341db89f2 0x3c40bd80190356 0x5ee012865e81e3 0x1f1429d84911b55) (w 0x325c5238a3714ce 0x115406b8a410e66 0xa0c45941ab922e 0x291c52d85c5085e)) (q (w 0x840d585890aea 0xc40d3871b0d8e 0x1ddc4b5800b0d7a 0x300445b877d1652) (w 0x115406c877f0e56 0x245c2ee87751396 0x132426384c3001a 0xb9629d83b88357))) (q (q (w 0x11520d5c1ab0ef1 0x7fc4e58c3d176a 0x1dd427a84f711d6 0x176445082f713fa) (w 0x3436382630042 0xa8437789e50986 0x1af401881a70e36 0x6ac26484c70016)) (q (w 0x2aea0d5c0f10ef2 0x139c5c781ad0b2e 0x1df44728777124e 0xe0406c88a70bb2) (w 0x8460080d70706 0x1154229877f0e56 0x130c00687751396 0x2c2ec86c704c6)))) (q (q (q (w 0x132448b84c9098e 0x195c48f41ad898e 0x197c06d830f0cd6 0x115422980b50706) (w 0x272c39586430532 0x7fc656892712de 0x1ddc3ba877f0f02 0x279433285dd05ee)) (q (w 0x340d682a10dde 0x1b1c13180210986 0x6ac04587790016 0x8607884c70992) (w 0x162460381d314cd 0xcd4244861b0e2a 0x2794261800d122e 0x640d3871b0492))) (q (q (w 0x131c00586bd0062 0x8431180f10992 0x1c54160810a8357 0x12f45588cdf0186) (w 0x161c407800b0956 0x69c124802b0356 0x2c01880190d7a 0x188c26384c901e2)) (q (w 0xa146d740218042 0x17d46ca40f18c96 0x13e42b581ab9436 0x69c65e88a0835b) (w 0x1dd44e5845306e2 0x213a0ffc5b30bba 0x129444a83470612 0x1c4c38b89df0c86)))))) (q (q (q (q (q (w 0x217c28f886d08a6 0x21e2131c95f0662 0x32f42ba82030436 0x98c1b881a7112a) (w 0x9c42d981ff10be 0x1144010895f0662 0x230c17c834283ff 0xb42101cdad0f92)) (q (w 0x86e17c83430456 0x6b2101c1410405 0xfc45d141ad888a 0x22dc19f89c284c7) (w 0x17843be877511ca 0x7941cc80d485f3 0x188206ac451049e 0x121406a41e58042))) (q (q (w 0x206ac62d03fe 0x2c540b9892718be 0x2244277858b059a 0xcb406a88950003) (w 0x7fc12784850c5a 0x354619805281ab 0x114a0b9c1ff08a2 0xbdc5ff816d05fa)) (q (w 0x216c18689d11446 0xa220b6c81d10d2 0x11445d6845307da 0x22dc4b7816d192a) (w 0x1dfc39587751396 0x249c4a287810c86 0x228a144c5d90eee 0xa22101c9450406)))) (q (q (q (w 0x14c0b985af04a2 0x11440ff80d50042 0x8cc52e40d5849e 0x25140a3864d046e) (w 0x51e2ec8777124e 0x193421780d318f1 0x15f452d8bf700fa 0x20743df8733146e)) (q (w 0x93c42d8bfd0fe2 0x39c68c40d3911e 0x34c14682bb018e 0x25bc59488b712ce) (w 0x1df43ba877f12d6 0x17742c487550eee 0x1dc03d887f1662 0x147c196862d01aa))) (q (q (w 0x325c0dc40d38042 0x22042ee877712d6 0x18b41278485102a 0x5ce01080d50a3e) (w 0x2b6413489bd1099 0x1ffc29f81070212 0x7cc2358a1501de 0x1dc386851306e2)) (q (w 0x18b422084970a3e 0x2cc42c4807b0042 0x2ca44728173065a 0x34e06985dd0efa) (w 0x8406989d50d7d 0x302450240d3865a 0x218a077c0d50bba 0x1b043208173992e))))) (q (q (q (q (w 0x4542ee877712d6 0x17643be89df12da 0x1fcc0f98371071e 0x844af830b1442) (w 0x3bc22080d300f6 0x218a077c5d91816 0x6b403941b99686 0x16bc4af861904da)) (q (w 0x7ea0d6c02101de 0x6ac62341fb89ce 0x16bc310861904da 0x7fe2ae8c6a8357) (w 0xfc413184810769 0x7ec43f423393de 0x3540d6823790ca 0xeb45a5424f81a6))) (q (q (w 0x284c418426988ee 0xefc06380e10066 0x714421826908da 0x3c1b883950a32) (w 0xa2642988690882 0x7cc06380e11b05 0x8741f889ef0512 0x259c03981ab03fe)) (q (w 0x139c3be877f11ca 0x186422088690bb2 0x93c598827104ce 0x3bc2d78251035a) (w 0xa26010807b01a6 0xe54134847713fd 0xa9406381f308da 0x3840f942698882)))) (q (q (q (w 0xbf61ca86a50906 0x3840198a13105d 0xc2623683bf018e 0x9a418484770559) (w 0x22dc3bb896f0882 0x17643bf89670eea 0x27bc17e8021001e 0x6ac0ff821d07e2)) (q (w 0x99c30c844100e6 0x93c598830b04e2 0x3bc2d78251035a 0xa24010807b01a6) (w 0x1ec24b807281a7 0x354441862d0882 0x7ca077c0d30042 0x110403d838f1442))) (q (q (w 0x24341b88b428357 0x325c510873903e6 0x110403d81ab10f2 0x308441e41ab912a) (w 0x11b40ffc477035b 0x224455a88791442 0x110403d84e90356 0x21b444a885f061a)) (q (w 0x3bc01080d51106 0x310437441ab81a6 0x128c5a1811505ee 0xdc41c784bd10f2) (w 0x110427c81a71436 0x2cc4136827110da 0x384016421d8b5e 0xe5424181f3049f))))))) (q (q (q (q (q (q (w 0x6ac10e807b0d4a 0x3bc436885f061a 0x34c01080d51106 0x217c18681fe84cf) (w 0x34c06a888310da 0x185a134c26701de 0x224442f8ac5038a 0x20f40c88a4284db)) (q (w 0xcc136884f007a 0x2741f889ef077e 0xdc4134846d018e 0x6ac10e800f0882) (w 0x3bc436885f061a 0x8406980d51106 0x7fc235409d84ce 0xc342208267013a))) (q (q (w 0x84077886d10be 0x27606a80d31106 0xcc43aa891300e5 0x1dc03d809d04a2) (w 0x34c01080d51106 0x642d98b1e813b 0x299a04ec021013a 0xda443c40d38a42)) (q (w 0x3be1d3899881ab 0x34c09982270945 0x16240108497013a 0x6ae01086210b62) (w 0xd6c6d5842b05c9 0x15d417f891b1992 0x362c1c486f70e36 0x1fca0ffc5b10b12)))) (q (q (q (w 0x2740ff821d8266 0x8431085b1092e 0x4cc40141ab8356 0x162404e80d3044f) (w 0x18842d881ab088a 0x89c0ff42518042 0x11140108621013a 0x1c6a0d5c2510356)) (q (w 0x362c1978a67153a 0x89e197813500ea 0x21dc40881410481 0x277c3218c4906d2) (w 0x1ddc3be8781124e 0x36d406a80910bb2 0x12a425584bb19fa 0x6ac18582270946))) (q (q (w 0x1dea06ac09d0042 0x35606a85cf088a 0x16c4113c00b01a5 0xcbc04e80d50b12) (w 0x8cc4dc40d58356 0x2904044838d0b9e 0x90604e80210a76 0x2c6d58b250e35)) (q (w 0x83c2a94251865e 0x17e425482f10782 0x111446f8291026a 0x18642ba807509d2) (w 0x4d62ec87770e96 0xc046478b650989 0x217442681411446 0x101409a888117ea))))) (q (q (q (q (w 0x249c4b5830b04a2 0x190c3ba88b70eee 0x90404e85d90f02 0x840d5832f01aa) (w 0xc041818a9e84cf 0x1c4467d86cd0eba 0xa1442f87f90f8e 0x16442748575109e)) (q (w 0x9041858267112a 0x99e0d5832f01aa 0xa8c18081c118f1 0x317c5fa884d1ba6) (w 0x9441578c95026a 0x249c59488b71396 0x1ddc3be877512d6 0xc2c4dd85d913ae))) (q (q (w 0x3541208941013a 0x99c01081ab065e 0xcbc06a82411502 0x7fa09ac2670356) (w 0x35409a85b10016 0x3560d5832f013a 0x89209ac1911065 0xa342d886ef0266)) (q (w 0x35415086bf0656 0x296a06ac021013a 0x31e41098c110b1e 0x36fc17b827f05a6) (w 0x243c360896b02e6 0x195c3be89df1892 0x2ff43c086431b5a 0x6ae2ee877712de)))) (q (q (q (w 0xddc5c7827f0405 0x21ac4b688771b7e 0x249c6d681ab1102 0x31243c086430eee) (w 0x6ae2ee877d13be 0x25740ffc5cf13d1 0x81c43542418a76 0x1e141d78b0313fe)) (q (w 0x8fc0dd852f0a6a 0xb1c2ee877712de 0x6ac12085b70b9e 0x1884185833502ca) (w 0x21aa103c09d0042 0x6ac186817382e6 0x25ac077822702ca 0x1c6a0d5c5dd0eee))) (q (q (w 0x31e2100c00b0402 0x296c2be85c504aa 0x2a943f442278aea 0x217211fc029004a) (w 0x8fc113886b061a 0x296c5e185c4844f 0x1df4594823f0aea 0x69413c8a3e8483)) (q (w 0x28446df82a3007a 0x904435885d11b2 0x25ac5fe82270cae 0x1dd445b877d1652) (w 0x25bc48787810c86 0x9020d2c5dd0eee 0x25ac5fe82270cae 0x1df4594877712de)))))) (q (q (q (q (q (w 0x89e2ee87810c86 0xbdc5fa853b0349 0x8040b2822710d6 0x243c10385890356) (w 0x17743bb877512de 0x69601087d1013a 0xc345b2890b0405 0x69606a81a48357)) (q (w 0x152c10982d908a5 0xa940d580d70a9a 0x17343218975061a 0x1d343438689126a) (w 0x2e3c64b82078d0a 0x1a1c333893511b6 0x21b40b284e90aea 0x362c441889510be))) (q (q (w 0x6943e387f9104a 0x843e8850d013a 0xd7431341a581aa 0x17741008774844f) (w 0x1b9411e84528403 0x325c1b28a2b0096 0xec43998b8f0282 0x25ac3d7886510d6)) (q (w 0x1dd44e58777124e 0x17743c086431b5a 0x13d427b88a48097 0x280c475809504fe) (w 0xbdc1f786411b7e 0x7645c442419b5a 0x251464a824084a3 0x272c3bb86c1124e)))) (q (q (q (w 0x17743c086430eea 0x30245014241880a 0x9062ee87750482 0xfbc32b8dd71b7d) (w 0x1fd45088141035e 0x25bc49382410f86 0x190c6d684050eee 0xc2c02585dd0f02)) (q (w 0x143420285b10c42 0x1f22025c0d50042 0x296c2e2842f18be 0x20344358575148e) (w 0x1fa2120c7af0fc2 0x956014802508ae 0x213441d81d901c5 0x20843e18b7d13fa))) (q (q (w 0x1ddc4b78a071102 0x17743ba89cb04aa 0xccc31085890482 0x2ca4025820102ca) (w 0x1ddc3be896b124e 0x354010809d0bba 0x231c1bc404b834a 0x94430f8879192e)) (q (w 0x1fe43e384050b62 0x27f441e4201904a 0x7641008d8b01c6 0x213c41287f90f8e) (w 0x21b404e802114ae 0x3540258883112a 0x73455d404b834a 0x170c0a287c881ab))))) (q (q (q (q (w 0x38e64c89450b8a 0x228c0718577177d 0x32644a282af062a 0xa0c2bc85c4828b) (w 0x8060258c32834b 0x9060e683150545 0x9462da840d1b15 0x2d431b81230131)) (q (w 0x54c4e08a4701ae 0x25ac44888250f8e 0x14c1668485055e 0x266441892718be) (w 0x288c23281e71145 0x69457b80cb1522 0x1c5c59488e512ea 0x1fe43e380990e26))) (q (q (w 0x22442c58883104a 0x69204cc927080a 0x7346138acd0eba 0xa8c0018005067e) (w 0x162c0a2858b11fe 0x162028c5f055e 0x31e4451857b0b85 0x2ff42c581a50196)) (q (w 0x1f1c002870b0d62 0x94420288250ff2 0x22441578021013a 0x1c3c39f875b112a) (w 0x217c44a80990d6a 0x80402982511106 0x16010809d0096 0x1afa04cc1431231)))) (q (q (q (w 0x6ec02640cb8b6a 0x2b3441e88c1057a 0x19dc356875d0bbe 0x2cc42785c50e0e) (w 0xe642ba8b9b04fe 0x20943e3833b0002 0xcac44888951106 0x8435f8589090a)) (q (w 0x804002804b00a6 0x16113864c8003 0x1fc1eb8c8302c1 0x169c27c832f0c32) (w 0x22c424c404b96a2 0x75403888df06da 0x17d410f856c8247 0x2b940a2cc7115da))) (q (q (w 0x1034025808b07ae 0xf5c61c814482a7 0x186437a8152828b 0x404e85d90eea) (w 0xdb46db41538042 0x22c572807115da 0x274025861d170e 0x2e1c04541618042)) (q (w 0x17643bb8161065e 0x16b4010809d0096 0x1862025c00102a6 0x48a0a2c5ad028a) (w 0x48e0a28d8b065e 0x404e80210096 0x1a0c090821a8097 0xa9406b8633000a)))))))) (q (q (q (q (q (q (q (w 0x13641be87c882a7 0x13ac1b2844906b2 0x1b045c781ab02a6 0x216c6ae89270282) (w 0x249c4a2881d10d2 0x5861868ce482a7 0x584151836705f1 0x1ddc4938945116e)) (q (w 0x17643ba89cb120a 0x2e4c24a84a88357 0x1774564877483cf 0x1dd445b82a90403) (w 0x12ac24f421b8bba 0x7e423e81110c76 0x4460bb853b03ee 0x4440258d6510a5))) (q (q (w 0x12c19a830b034e 0x249c1008001013a 0x17643c086430eee 0x40f2830b0436) (w 0x5043e48dbe8223 0x444596852c83ef 0x13e42ec87751396 0x7140f741118002)) (q (w 0x8cc13188430066 0xdec5c787c910c6 0x5b20fcc869120a 0x25bc2428153038e) (w 0xcd40b28927128a 0x7e415181ab013a 0x59418581411b5a 0x8fc00781e70782)))) (q (q (q (w 0x1df44ef86991652 0x190c3ba89cb116e 0x1ddc49389450f02 0x27419a8ce30bb2) (w 0x7e602580010042 0x80c14281c303dd 0x8cc13188410066 0x24141bd8b8f10aa)) (q (w 0x7e4404885b10a6 0x1a644ef89cb0c86 0x1df43ba8781124e 0xc2c2ec823f0eee) (w 0xcd467181e702ca 0x840078001013a 0x79408883970096 0xcfc0b08b1c8223))) (q (q (w 0x23944068869120a 0x1dd44e588b70efa 0x16045e741618bb2 0x54c4a280e3079e) (w 0x2e3c0b68067038e 0x27446d681410356 0x1df4594896f061a 0xabc3c08643116e)) (q (w 0x25140b087751396 0x19e2ec8777124e 0xd2c2c0818f1185 0x4c2071c2851236) (w 0x2104119807112a2 0x228c32c814701c6 0x251411f87810c86 0x249c5c781651012))))) (q (q (q (q (w 0x38e01085d90eee 0x38c18782530459 0x139c42a851306e2 0x245c4828b271576) (w 0x1214033885b10a6 0x239400785890a8e 0x17643ba89cb0efa 0x169c04e804b047e)) (q (w 0x19e00080210222 0x169c27c833300fd 0x1db4111407f96a2 0x38e40f85cf0ae2) (w 0x1bdc131837b14cd 0x17643be89df01c6 0xccc1cb800b0116 0x27403f800f0c42))) (q (q (w 0x316c03840e38042 0x173c2b08dba8223 0x27403f808b0222 0x98c3b741118042) (w 0xaec37b837b103e 0x203c00586bd1a86 0x4c6150809d0042 0x2aec0dd893900e1)) (q (w 0x4441cb81310b12 0x277c02580e3001e 0x1fc2ec877d11ca 0x4010809d00ce) (w 0x2e3c1f781f68223 0x32644f2808b120a 0x2514088830b0666 0x2ca44e58643047e)))) (q (q (q (w 0x1df43ba8781124e 0x27403f85d90eee 0x19c07185890042 0xe4a033c0010096) (w 0x6ec29a852f02a2 0x21942d384f913a2 0x17643ba88b7046e 0x19c000804b10ae)) (q (w 0x12c0fd886481c7 0x274071807f10fe 0x19e03380010042 0x1b044ef82d70371) (w 0x38e2ec87770efa 0x13e464182230ae1 0x8402583d70c42 0x44600080670b5a))) (q (q (w 0x66c33f812105a1 0x9fc05a8c111146 0x36fc32b8dad11d6 0x317c17b8a1107de) (w 0x2514360896f090a 0x1ddc49387810c86 0x16b4310830b0bb2 0x8fc6728021080a)) (q (w 0x402580670222 0x3562cb80d480cf 0x249c4b7820d0891 0x14bc53e85348223) (w 0x274463481bb109e 0x13f2090c6b50d96 0x20943fc81110956 0x48417b896f0532)))))) (q (q (q (q (q (w 0x169c436885f09f2 0x1fc5a88d8b0616 0x840338053013a 0x34a2090c0010096) (w 0x30ac37482f7022a 0xc2c43685f51686 0x21e41eb8571041e 0x52c29a8371071a)) (q (w 0xf5c5b88c830ae2 0x169c27c86190242 0x12c033805316a2 0x118a000c0210002) (w 0x42208021092e 0xc144ab84628097 0x14e2208aed043e 0x218a033c00b08c5))) (q (q (w 0x3ba090c86b03a6 0x1b040908641061a 0x4541c785dd0eee 0x110451087f303e6) (w 0x842da85890096 0x12e04e80011662 0x2cbc0f989130061 0x2cc42da804b16c2)) (q (w 0x274000844100ce 0xfa40f9404b8042 0x486220818102fa 0x27422080670096) (w 0x6e2025c0210002 0x1b044ef8643125a 0x1ddc3be878112de 0x17d41b8838f0bba)))) (q (q (q (w 0x250c0f9879f0bf2 0x2d442dc830b0302 0x12c029844100ce 0x4c6010809d0002) (w 0x24544344141872a 0x52e6ae8c2e828f 0x34920a3c147122a 0x190c0a3415181ca)) (q (w 0x5040a885db0f02 0x14c220806706e2 0x45988589013a 0x506098804b0042) (w 0x259c6c18a4b0add 0x176c3ba877f116e 0x50449f80c701ca 0x110404e805300ce))) (q (q (w 0x50602580210002 0x54e076839503e5 0x4c422080670282 0x586010809d0002) (w 0x6ec0f1851b1301 0x34b415a82bb0596 0x259c0b0839902a2 0x1dfc493896f11ca)) (q (w 0xdc42ec87770efa 0x19c0a080ed03e6 0x84098809d0882 0x5060008b310b12) (w 0x369c26d85bf0131 0x30bc0a3859709ce 0x190c395877d11ca 0x176c3bf89b50f02))))) (q (q (q (q (w 0x8a41b884ab0616 0x54419989430f3e 0x14c09881f3072a 0x19c0a081810096) (w 0x40108441013a 0x7cc07080748097 0xa942b740538722 0x1dd43bf88b712ce)) (q (w 0x32dc18580530bb6 0x12c1c881f3018e 0x2d7c5ce40678002 0x404e839100ce) (w 0x15d442640678096 0x41c0848b0d0e3e 0x7cc2358ad90376 0x1624212860b0a2a))) (q (q (w 0x1c34220809d1662 0x17643be88e50a7e 0x12c000802100ce 0x25b457b881281c3) (w 0x2c3c0f9410986e2 0x22dc070830b0212 0x1df43ba89df11ca 0x403387ff0bb2)) (q (w 0x38423b876081c3 0x3aa070c04b0002 0x371450a40eb8906 0x384075838b0213) (w 0x1e400084410042 0x2cc2070c0670096 0x2740708a0b066a 0x12c000802100f2)))) (q (q (q (w 0x427d8ada81c3 0x207a075c0e100ce 0x85c61740b18162 0x1d2c4b386431896) (w 0x17643bb877f0f02 0x10740f980c701ce 0x2cc418580b10782 0x19c07080eb1416)) (q (w 0x401080790882 0x83c07140678096 0xc2c1b8838b0ada 0x5142b381150bea) (w 0x1f5c1e488ab0f5a 0x110403385ad07ae 0x12e02580010042 0x19e43a889b1095))) (q (q (w 0x38650583451661 0xe443b883d113cd 0x2c2071c0790882 0x8746c540b1883a) (w 0x21e2075c4410722 0x22441288ab50716 0x48c44a84e901d6 0x19cc3a5855081d7)) (q (w 0x17e41778a0d041e 0x12a4251883d0782 0x4cc06480e50b12 0x31c220832f11c6) (w 0x19c445b82a48193 0x14c185883d141a 0x362c063885f196e 0x2ad4084887880a7))))))) (q (q (q (q (q (q (w 0x7cc06480531122 0x13a4220857501d6 0x2740108123112a 0xa52029c04b0002) (w 0x362c06580c9965e 0x1502065c28d0d7e 0x109425081f30956 0x110409180cb0842)) (q (w 0x27401080530d7e 0x2e2029c04b0002 0x190c07d84e30d9e 0x1d4c11486750e56) (w 0x12ac3cf874d0ea2 0x3d41e084a306c2 0x7cc2b38191018e 0x21e40a8838f107a))) (q (q (w 0x1fe43e3844103a6 0x2254029885f02ca 0x48459885b50b12 0x84000809d1b16) (w 0x24e439040b98096 0x2cc42da80b9165e 0x2740108d8b0242 0x2c205cc04b0002)) (q (w 0x38c07080790882 0x7cc07381ac8163 0x2cc418580e10162 0x401080b91416) (w 0x2c6025805310da 0xbdc37486c105a5 0x286c43c820f1686 0x7cc25e8371071e)))) (q (q (q (w 0x13e418581811286 0x21b42208b510b4e 0xb2458640b99b16 0xe5423b83ad03c2) (w 0x1104598818108da 0x9b4427800f1b16 0x3e43680b906e2 0x2d0c43c81510359)) (q (w 0x16242898745121a 0x362c22084e7001e 0xc341b880b91122 0x20f2007c85f10da) (w 0x3c0f980e51bb2 0x3e6c5886d10be 0xbdc05d8d930a2d 0x20f469682950376))) (q (q (w 0x1104273815302a2 0x7cc1b8889110da 0xccc598858901da 0x846c5800f00fe) (w 0x14c0258001013a 0x24445a1400f8162 0x15b417b8879041e 0x4542fa83710716)) (q (w 0xf24455830b0ace 0x1eb42d683d70fae 0x422080b1001e 0x6025805310da) (w 0x15d4655836b040d 0x1e8c3ea880109d2 0x49a007c8351076 0x3e1cc800f149a))))) (q (q (q (q (w 0x17ec2ff824b1725 0x3624156800f0956 0xea40b2830b0a1a 0x17ac4c58393180e) (w 0xe2409083330a46 0x187400c8b1f0b4e 0x412480210c46 0x14c42e7881e801f)) (q (w 0x1bdc069853704c6 0x92404e800b0d7a 0x169c2c486231316 0x400c8021163e) (w 0x274303400f801e 0x2c7c2d3898b0492 0x187400783330032 0x601080010c46))) (q (q (w 0x3c000844500e1 0x3e2d986188003 0x1872010c00b0e35 0xcc1d2404b8656) (w 0x14e2c683608067 0x18ac034837d08a5 0x1fe0e8868f0d22 0x114417b830d0ab1)) (q (w 0x55a04ec86110de 0x21bc17b883f0c1e 0xae40ec88508163 0x300c1a5830b050a) (w 0x25bc365843d0322 0xbdc41f801902ae 0x2c605880c710de 0x10f205cc4ad19b5)))) (q (q (q (w 0x2e444640cb84ea 0x32a069c2c30173 0x32e15f80d30586 0x34e06580cd0031) (w 0x1c941d2876509c5 0x386383892713be 0x2b62071cac31109 0x12fa075c1c511e2)) (q (w 0x426b40ed8802 0xc11e40f589a2 0x1b9422a84530cbe 0x12b422440038c72) (w 0x14e40838b0c81f7 0x42606681d915de 0x48627c853905c1 0x27ca091c5390bd9))) (q (q (w 0x27cc01b41318d56 0x2fb4300864905ea 0x1f2c2b984490956 0x5063558af11052) (w 0x317c2268b8f19fd 0x6d40db81410a0a 0x231c41487fd0f96 0x33fc226414195e2)) (q (w 0x23ec2bf858118be 0x10dc1d28141175e 0x2bc441487fd0f96 0xe643f788c71632) (w 0x5162bf8a4e8283 0x214a0a3cbc51431 0x285a0a8c82f18b2 0x5420a9c2f71702)))))) (q (q (q (q (q (w 0x1e5435b864312b2 0x26920abcc430f1e 0x4020b0c9550632 0x974151406b80d6) (w 0x5b6556883482cb 0x21ba0c0c31910b1 0x2184442883f0912 0x2ec412e8d268357)) (q (w 0xbac0be8d30835b 0x19ec07f417d85e2 0xe8c28887968387 0x1a5c58c8b291572) (w 0x64427187270e52 0xd61428437006a 0x71e42d8aeb10c1 0x4fe0c7813f0695))) (q (q (w 0x78640c80011051 0x18120f2c9f70a61 0x29a407641e7881e 0x7ce558883283df) (w 0x443984ad1016 0x299a0fbc8450a72 0x186c471832d131a 0x2e6c52b81d70b12)) (q (w 0x7dc2dc887703c6 0x9d45b9887283af 0x7de43d8833089e 0x323c14d84eb117d) (w 0x1aac34283010606 0x1e3c67481bd118e 0x6d418c895515aa 0x2eec42a81f9850a)))) (q (q (q (w 0x11e42f58539108a 0x20443f2887b03ee 0x252a0ebc1d70f66 0x7da0fdc4690306) (w 0x31c0b042018c46 0x81e29b8ae08407 0x83602c821f1435 0x135210bcaa912a9)) (q (w 0x203c23887a50882 0x1be210dc00b0062 0x285c1a4815919a6 0x53e0c48193029e) (w 0x30c0af815d0bfd 0x624369814e8187 0xa1416280c3021a 0x12b42e9802b1b56))) (q (q (w 0x203c3d284411036 0x1c52061c2a10016 0x30c5f2814f9562 0x1e94220881b095a) (w 0x30e10d86230016 0x1be20acc9ab0435 0x1bbc1dd830b1a66 0x564061872d0cc2)) (q (w 0x1e9423885d30436 0x30e0058031101e 0x30c23a800b0a39 0x1c9c5788bc682b3) (w 0x206c25684e302bb 0x17a40c881590032 0x299c21b84790e2a 0x5d210dc0c308ea))))) (q (q (q (q (w 0x86e005821b0056 0x12b410d80351b55 0x56404580191036 0x11e438a847514ce) (w 0xd453341598186 0x22c23c871508ea 0x30c00c881b095a 0x86e2bf80e0806b)) (q (w 0xda44e984490b02 0x6440d84ad006a 0x11d453384370116 0x14e41fc40358186) (w 0x11d423c8159006a 0x226a01ac00b0186 0x1814061c7911652 0x820acc00b02d2))) (q (q (w 0xc435e81a71936 0x5645a641698016 0x2a6438a415982d2 0xafc16189cd122e) (w 0x15d42e181750eba 0x240c299808d0b12 0x1af40ac86fd0a72 0xd400680310056)) (q (w 0x23600584370732 0x2c7c2fd858919ed 0x1c9c26d84ab0c46 0x27d438989cd1652) (w 0x10dc01a80f5001a 0x2d320acc08d0116 0x2340458159166a 0x1812006c035001a)))) (q (q (q (w 0xba046cb4d1b9a 0x234045402f8a6e 0x2c0068a67005e 0x2d34017808b0b26) (w 0xbe0068a670016 0x1fdc1db858311b9 0x2b02046c0310056 0x16d4185808d13d6)) (q (w 0x3d43118b1f0c3a 0x36ac286802f006a 0x2c0068a670a7a 0x12b423d814e806b) (w 0x440d800d14ce 0xd601a802f805e 0xd4017c02f019d 0x299c00580310056))) (q (q (w 0x14dc0174035801a 0x3453380350116 0x3600580310056 0x7aa015c6ed08a9) (w 0x298c14b402f836a 0x342ec8d8a806b 0x69c2748020811b 0x8600580310d7a)) (q (w 0x18020a7c4ad17d1 0x28d439641598f32 0x351c4aa860912ee 0x180c005880f0d7a) (w 0x2e0468775123a 0x8604580211141 0x84006893d1b15 0x346c5800b169a))))))))) (q (q (q (q (q (q (q (q (w 0x86123828a8017 0x2b9a045c57510ed 0x2dec067408d895a 0x5d6575887e82d3) (w 0x215210ec9c90895 0x2a1411e421f950a 0x47c1a986810dc2 0x8c424584870812)) (q (w 0x88e60084ad0b3e 0x89e41d8ab710b9 0xce2114c3691065 0x109c30e422d80f6) (w 0x2a119c3450c36 0x181443042378666 0x18141308608847f 0x9c15387dc848f))) (q (q (w 0x5e4233424b804a 0xf45ee80e70c7e 0x946081860882f3 0x162429881bb1471) (w 0xe3c143800a84a7 0x2dea130c4cb099a 0x21c2131c5f115be 0x99e41a8847135e)) (q (w 0x12840aa879916e1 0xf241eb84c10882 0x1d4039800a84d3 0x6143a1407380e2) (w 0x9b6256885880eb 0x1b2138c44500e5 0x1d6018853500ea 0x9e62d485ab0015)))) (q (q (q (w 0xa1e41f802b1069 0x20ea144cb410015 0x11aa14ac83f0b1a 0x1b5a0fdc46f03f6) (w 0x169403942a989e2 0xb1e266800a8573 0xb264c6861d14e6 0xb24197832d0015)) (q (w 0x2ac441b42c9931a 0x1cac54281d68597 0x336c18c86090f26 0xb0c25582050592) (w 0x88c22941d78246 0x1cac245816d186a 0x1e343c989cd0daa 0x336c16589550f1e))) (q (q (w 0x18ba111c249059a 0xd4408f86811972 0xb4636a86d70916 0x13e43f381850111) (w 0x14e42d38b4703b6 0x7d44f583b885af 0x2e244c584230832 0xb66197832d0016)) (q (w 0x16c407a817f1005 0xb5c16c861b0c3a 0xb0c0eb847f0446 0x143429c81230bd6) (w 0x2adc43f41d78956 0x249c4fc42239072 0x345c47f42d792d6 0xc5a16cc6b50e1e))))) (q (q (q (q (w 0x20d43d188010faa 0x75c25582231562 0x2ac457388328447 0x12ac111820505cb) (w 0x21d418b88708447 0x2b9c40887e50f66 0x75c1118b531a02 0x197c22a41d78956)) (q (w 0x1cc42e2825b1396 0x27042c083010472 0x36c55542238eba 0x230c0e4866b0e8a) (w 0x270446382228393 0x11241b2807d0392 0x10d43e484e7185a 0x7262cf842f0462))) (q (q (w 0x165c467832b1b0d 0x27040638c79056a 0x272c46d8b2908aa 0x7243808707123a) (w 0x167c21a842f0f92 0x1994558828d0462 0xad4195887a8393 0x112c22a80c703ce)) (q (w 0x1c8c57889cd123a 0xafc0e487270e4a 0x21cc42a8871051a 0x2b9c40887e50f66) (w 0x72612481d70956 0x88e443808d10e9 0x20ba0e4c2490392 0x2d4c4d6825b9562)))) (q (q (q (w 0x17ac161847e85d7 0xbac0e485390246 0x7da0e4c1d70956 0x12ac17241d795ce) (w 0x7260e48d01040a 0x35c4e683691755 0x5843c7878d06ca 0x20d2172c955042e)) (q (w 0x101c36d42eb9562 0xbe611884db023e 0x1adc511824b05a1 0xd441f082f90e4e) (w 0x1b5436b848b090e 0x317c6168449128a 0xb4616684ab124e 0x3741ab819f0cdd))) (q (q (w 0x121c56a809702d6 0x22140b086d70916 0x1b5416887b70fd2 0xb460e486230956) (w 0x155a17ec9551109 0x31c0c488f712aa 0x1e3417e845509ba 0x3dc168870f0e4a)) (q (w 0xb4625581c90c46 0x10241e58b4f0479 0x2a1445684db0cae 0x1cac32184530f8a) (w 0x1e4c3ca86b7139a 0x25bc22489550f1e 0x199418c8c25124e 0x1eec40c887d111a)))))) (q (q (q (q (q (w 0x12ac0e4862305a2 0x22b417c423d8492 0x30b43e2848b090e 0x273436a872b0892) (w 0x1e3c3c6879315e2 0xfd44d342d18cca 0x13e42c485690a5a 0xb440e3823f0a72)) (q (w 0x8f442c885710ba 0x188c2fa84ab059a 0x321211ec2490392 0x2a1416887250daa) (w 0x221c43f88751126 0xb44575423f859a 0x21ca168cac310f6 0x5d2168c2d11586))) (q (q (w 0x22144388a85130a 0x5d6166823f05a2 0x5d4084c2c30211 0x8f414687a10b3a) (w 0x72431185f90956 0x4dc15a41758492 0x21ec2e380c70cc6 0x296209bc28d1586)) (q (w 0x224c11eca85130a 0x327209bc13710ea 0x151c442887119d6 0x16740848137047f) (w 0x188c255828d0f42 0x4260ba82c30392 0x21cc42a82e510f5 0xb9444941378f66)))) (q (q (q (w 0x2b0c3df888710b6 0x12ac2ce823f026e 0x5d412481c90c46 0x8f442a423f8212) (w 0x29bc09b423d90c2 0xbf46758870826f 0x12ac11e813705a3 0x1dcc12481c90c46)) (q (w 0xb0c0ba8109047e 0x2dd42c988388213 0xc64558825b057e 0x4de30286090616) (w 0x121c3e2839b0a15 0x251422484530916 0x2bc44e686d50e56 0x4dc3c7878d0f26))) (q (q (w 0x42466d82cb05d6 0x9240e486230956 0x2a1463288748213 0x4de3c9872b0f1e) (w 0xae20bacae710e9 0x4dc3048d910616 0x21ec0a08b1a826f 0x86a09bc137047b)) (q (w 0x139c46689d3036e 0x4da10dca89086e 0xb0c19b8479019a 0x4240e486230956) (w 0x8fe4aa825a826f 0x2a1410084750ebe 0x1c04493891d0e4a 0x25c33780dc8403))))) (q (q (q (q (w 0x121c245835702d6 0x2b5434286d5033e 0x8fc0b0878f0f1a 0x114423a875f093e) (w 0x75c4fd87d50f46 0x4dc31180b90402 0x92425581c90212 0xa3415f8ad281bb)) (q (w 0x283411f8609018e 0x1c9c3918675123a 0x37441b819109ba 0x188c25581370172) (w 0x2bba06ec2490392 0x9d40584109913a 0x1dcc66d84ad111a 0x1e41cb80ce8163))) (q (q (w 0xf429e88f708ce 0x167405c413788f6 0x2c606580b10032 0x38c0ebc4ad1119) (w 0x2c443d88930032 0x806193845c81c7 0x255211fc44300e5 0xfdc1ec425b972e)) (q (w 0x21ea15cc56b0ae2 0x334415142e58282 0x18ac1b188c285f3 0x8b603c822c85fb) (w 0xc262ca8da90b85 0x7b632881ed19cd 0xc5e21181830015 0x202a148c29100e5)))) (q (q (q (w 0x109c07a43338a72 0x187430d8dcf066b 0x2f242fe43398c46 0x1e4517433b8bf6) (w 0x5a4067846b08e2 0x40e0818a5880f3 0x1f5c3e788b50015 0xcfe0278a6482d3)) (q (w 0x3b62ff80ed0bf9 0x7ea0f2c1e50a59 0x14dc1c788a9084e 0x2bec42041fb88ea) (w 0xd2e547847e868f 0x20e2016c0e90059 0x61430c40e99562 0x54443043518c36))) (q (q (w 0xab6156885282a3 0xd6627489f31075 0x1ca038c9a900e1 0xc4c43340ab8156) (w 0x21ac274825a86bb 0xd8e3428c6c86c3 0x13a4353891d07e5 0xd8417b836306b2)) (q (w 0x85a156c1ad055a 0x51c4aa4217895a 0x6b4432883510ae 0x21045c18860828f) (w 0xd86346883886b3 0x2194423868d10fd 0xd661ac885286c7 0xcea17cc30d05f1))))))) (q (q (q (q (q (q (w 0x3d202ec5fd00ba 0x1f9c5a3818504be 0xf1c1e2425f89f2 0xdb63dc886e86cf) (w 0x221a164c6230591 0x2c21bbc839178e 0x2c4a102c2050c46 0x21d41bb84ad136e)) (q (w 0x1721bdc839110e 0x161a1c0c58703de 0x31a441641ef83de 0x5a41c043899432) (w 0x5760ae8b12871b 0x1da21c9c6230b71 0x28409c439585ea 0x9bc0c582f3060e))) (q (q (w 0x109c6e785b51476 0xa34195804b0c36 0x9be311895a8273 0x262c007832f0015) (w 0xb0c091400f8c3a 0x413a8d7c8247 0x1dc2698a7a8737 0x9d42c343a38002)) (q (w 0x6ec0ab43a78002 0x35f405b85390a66 0x413a81ad024e 0xb9c3da40b78032) (w 0xbd43008573013a 0x7640d680b7024e 0x11cc6be85390a66 0x107c20e84a30142)))) (q (q (q (w 0xf0455e8d8107b6 0x9d403984450032 0x2e5c621409d8002 0x2f8c4ce40b78356) (w 0x1e4c594872b03ee 0x33a0abcc430f22 0x414480847503ea 0x55c29b8207071e)) (q (w 0x6b405b84c106da 0x139400c800104ea 0x55e24d8900816f 0x3d44f8842d04c5) (w 0x429b81570746 0x6ae15f80cc82af 0x35f20fbc47f1afa 0x55c0fb849b14ea))) (q (q (w 0x28409585d5016e 0x129c62784a1014e 0x640008275013a 0x2761d38073088a) (w 0x3432050c63b133d 0x2c8443240a79926 0x35f205bc83110a6 0x4ae00082750b3a)) (q (w 0x55e44b87ef17b5 0x218c2c680c31925 0x682061c86b1086 0x12dc2268455187a) (w 0x2bc44e686c10972 0x1e345cc833f06e6 0x22044e783690f1e 0x217443b8bd11a1a))))) (q (q (q (q (w 0x1fd441087c310d6 0x13a45cb80a68343 0x12140d681a1035a 0x4ac000827502ae) (w 0xccc1cd41a1813a 0x68604e80190342 0x6840fbcc5b00e5 0xad405082b6840f)) (q (w 0x42e8807301be 0x413a82070582 0x338204ec1a1013a 0x358a050c94d0186) (w 0x55c2c684e903a6 0x2f440278d0c8187 0x413a81570186 0x13e04e812b0956))) (q (q (w 0x30e4388d391101 0x190c2748a191075 0x29c3c687950dae 0x13c00082750626) (w 0x16340e98584814f 0x21ac40688310f5e 0x13c0008275014e 0x3552053c39b03c6)) (q (w 0x2c406fc87b0fde 0xe6c0538001107e 0x13e027809d0956 0x25944f6824316f1) (w 0xafc1de8041013b 0x7ec4c440a78a72 0x11e407283408257 0xafc04e40e58882)))) (q (q (q (w 0x76c005409d8a72 0x64072804f04d2 0x41411f812a82af 0x27620fdc5370343) (w 0xa3c03a4207830a 0x2f740c283bb11e6 0x1d623c889f0722 0xeea018c5a50061)) (q (w 0xc40c280750ba2 0x11e45ee889f0722 0x2622018c23f0582 0x1d629b838f04a6) (w 0x6a2129c24f1835 0xcb4144426388f2 0x1f9c5a3825f06a2 0x291213ac4f90b4e))) (q (q (w 0xb9e2748289836a 0x28e0da8a030145 0x39c1608043021d 0xd062e88652821f) (w 0xdb600585a90111 0x58a0afc15f0215 0x2a14419437382ee 0x18145328c8c8737)) (q (w 0xe9e25682308747 0xea64168c691061 0x1ca048c09100e5 0xa3c03940a5814a) (w 0x27e04f8072851f 0x1ca054c0a900e5 0x4bc03940bf817e 0x1ce0948072825f)))))) (q (q (q (q (q (w 0x802094c5a7115d 0x8fc5a44201851a 0x34e00080d2875b 0xc220b2c2a102c9) (w 0x2514003430989ce 0x52e0a58868800f 0x51a09cc0010271 0xc408741478c06)) (q (w 0x1ae035844a821f 0x16f450f81430cb5 0x7420a1c5810afe 0x2d414d41d18d22) (w 0xaf423b8178875f 0xc040db829682f3 0x24c22a83868763 0x1b746838b43129e))) (q (q (w 0xe1e27384eb0c9a 0xe9447d81b51b81 0x277c48e89cb070e 0x17643be877513c2) (w 0x230c32483690fc2 0x10dc433800110de 0xe1e431880d0f5e 0x162401b841701a1)) (q (w 0xb7c0d6856b1806 0x76c0ff85d503ee 0xda441381b50a72 0x218c21b800110de) (w 0x76e17a801909f2 0x341c05a8c9f0539 0x180417a81db0a12 0x5cc1b487af0fc2)))) (q (q (q (w 0x244683417390c6 0x1f840b985730a0a 0x5ce43183690f5e 0x76e2bf8581070d) (w 0xe1c01b84330749 0x2ebc68381b70c8e 0x2d40ed8bf30a0a 0x1f840a489e11a7e)) (q (w 0x1df44ef83690f5e 0x5ca0a4c8630bb2 0x2fb40a281738c92 0x1ebc40685810972) (w 0x2fb40b941db8956 0x6dc25587af101a 0x28cc43181db175e 0x76c5d781b7096e))) (q (q (w 0x1ebc406814910da 0x7b20a4c86710c6 0x323c1d785091b46 0x27042ce8843104e) (w 0x1f8446386970d56 0x21a427387af101a 0xa220b9c0f70732 0x2d4c42181db89ce)) (q (w 0x7b6311805d0ae6 0x21bc1d181730f1d 0x5ce434801903da 0x219c2ce808d10c5) (w 0x43c6b441ed8032 0x7b6431836903da 0x7b20ffc4ad1585 0x21a40ff886508f2))))) (q (q (q (q (w 0x7b6431801910ce 0x7b4256815d1061 0x7b600c886710c6 0x219c25681730f11) (w 0x2bf20b9c1ed0032 0x11e408741ed8312 0xa761478120821f 0x4ae29b84410255)) (q (w 0x4ac05b84f903ed 0x21bc0b9804f09f2 0x7e442942df8002 0x16743b988430582) (w 0x1ebc40687e105be 0xb7e0b9800110de 0x6341c3c6590289 0x34427082150b36))) (q (q (w 0x272c21b8a2d08a6 0x172c2cd8386842b 0xe1e21b87c90756 0x64418f81571061) (w 0x19141c38c3b0b32 0x1cac3ad821510ca 0x1cc439c896b118e 0xb7c43184370292)) (q (w 0x12e4433800110de 0x20343f084ad096e 0x328429a41498f5e 0x29440dd85890ae6) (w 0x1a5c594823b063e 0x136c27c87270e52 0x188c43784370786 0x210c0a48173050a)))) (q (q (q (w 0x7e4437421590c6 0x301c2ce86231086 0x5cc3d7880d0fc2 0xb0c10a85ea8477) (w 0x218a10ac23b0be2 0x85423d823b95ce 0x1cdc0dc42158292 0x394134894b06e2)) (q (w 0x13e41b4821710ce 0xccc0a488630142 0x188c43782a1035a 0x2860b984790bd6) (w 0x6b4050810500e9 0xccc2f5862310de 0x854150817308f2 0x218c5718b1280eb))) (q (q (w 0x188c43780b708ea 0xa840a485f10bda 0x218a050c0751062 0x1d441881491ab2) (w 0x241c27c82ac816f 0x1e4437803f03ea 0x11d4350838f0c46 0x20c41508173016e)) (q (w 0x2192050c0a100ea 0x20c40a480a1156e 0x14dc11d407580ea 0x1d60a4817300ea) (w 0x2b9a050c5b904bd 0x2ac205bc8630292 0xb043b940e58292 0x52407288308293)))))))) (q (q (q (q (q (w 0x5cc03a8853016e 0x2de2808d1480eb 0x136c26e83e700a1 0x8fc127846e80a3) (w 0x5ce11f846e81cb 0x1aa0dcc94d00e9 0x2b444ed42158176 0x93e4a489f28477)) (q (w 0x26a12fc4cb058d 0x14e44c8409b836a 0xab605d883684d3 0xb1e41982f71255) (w 0x97a117c597045d 0xb7e30c861b065a 0x14dc4c485cf04a5 0x2bac567899284a7))) (q (q (w 0xed629d89ec863f 0x194a1ddcb1310f5 0x21da1dfc28d01ce 0x224a1e1c8750b16) (w 0x9dc42842fb85f6 0x14dc43d8539078b 0xe021e3c89705f6 0x33a21e4c623009e)) (q (w 0xcac1e443cb85ee 0x221a1e7c5890f62 0x22021e8c4371542 0xf5e2c5888903fe) (w 0xf4602783c307a2 0x211a1ecc3cf078d 0xf6e438888104ee 0x141c32e80d70525)))) (q (q (q (w 0x1cc41af82af08aa 0x1a1c50187050d12 0x326c3d388050fb2 0xa4e2c8857509d2) (w 0x15cc3938c630bf5 0xf1c31182890d0a 0xa8c68286b8855f 0xabc65e81bb06bf)) (q (w 0xc2c149884d036a 0x3d420283db0846 0xd4458f85390a6e 0xf1c2c487b10c46) (w 0x217413b88408527 0x9de1ec85390526 0x21dc422808b05cd 0x14dc29c82770527))) (q (q (w 0x188c16f83c884ef 0x16241e38277055f 0x162415783c684ef 0x21340a181da855f) (w 0x1b344fa88770a7a 0x101435d86b70d12 0x20843e187f50b2e 0xc2c2c5885d1102)) (q (w 0xd4458f82af01ea 0xf1c3d883d90c46 0x14f41e841438b12 0x21740a188d7109a) (w 0xf643d8830b0b16 0xf1c2c482af04ee 0x14f464d884a8287 0xabc0a1888f07a2))))) (q (q (q (w 0x2f44550414384ee 0x1634444887703b7 0x50c6858537009e 0x9de2c688888287) (w 0x9dc3018b730529 0x33ac5184295809e 0x1624018825307e6 0x342c14a84ad0b1a)) (q (w 0x121a157c04f04ee 0xf8c3e280d916fe 0x9444e686d50e56 0x1e3c3c68793042e) (w 0x1fd41f9885d1a1e 0x28c2173c4ad1042 0x2204173814903b6 0x16346858295055e))) (q (q (w 0x13c13b85990b36 0xc2c610807483b7 0xbec2c488390f62 0x1ef443f427783b6) (w 0x9dc09c82df10b6 0x16243d8830b0c46 0x9de41c81db05f6 0x2a1439385490e49)) (q (w 0x9dc23d83c3095a 0x17ac000888f110e 0x76c17d81430c46 0x11ec1eb83c284ef) (w 0x188c2f5800108f2 0x9dc0ed82fb0286 0x52b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2089179),(1,465523227369552851621757041318335533416454),(2,465520734843924533565080400602136404082692),(3,1531278305306198087),(4,140753260478620),(5,13825851550),(6,136903023509662),(7,1153061707843354811),(12,16711991515),(13,108209781791925588034134052),(14,15906611389),(15,117658147291287),(16,15906250926),(21,69826371051542),(22,12282224791),(23,162730942472230),(24,1121523315238166681),(25,1477255999693332548),(26,169341971439652),(27,145138219417609),(28,145140366901257),(29,145140367032329),(31,11275534473),(32,13423018121),(33,13423149193),(37,1153061707239088311),(38,1148520721666203814),(39,16712024283),(40,7139678079222123952531103358697476),(41,199020128329802),(42,855784546461073431),(43,8707921675162345603239),(46,140753327833274),(47,13691617436),(51,13577839576126963171430),(52,14942214005766452543494),(53,414348759582015496),(54,113262516822174),(55,9150409311109021220904),(56,124809536331924),(57,12550643867),(58,16711630906),(60,574469468155680921612702646408),(62,2545817330752501710854),(63,3813566278610727844145420400216484857193218052),(68,71939646596776409353797790),(69,128656283115592),(70,745545),(71,8539208913156592195588812284411908),(72,19),(76,792306108178103035390045765636),(77,247720522044063752),(78,1121523313090568328),(79,1728661),(80,1153061708111863994),(81,6577160233),(82,1728663),(83,9187518998431061581976),(84,1728667),(85,945853788618670228),(87,169328817414163),(88,1144051208040030334),(89,233653469503535),(91,169331435216965),(92,139652607705214),(95,10537345173),(96,14161215637),(97,1053959973971681366),(98,10470228117),(100,77077839584549566758142111),(101,1144051206966288510),(102,1121523315305283753),(103,8560262140983932141704),(104,230905965559888),(105,1121516718235394174),(106,196819494035503),(109,10256632915856673923090),(110,136904030249129),(111,1144024264971354137),(112,844302915038301849454167556136),(113,9372067512209867350142),(114,118761685827737),(116,126454038577244),(117,33249260510064489745686564),(118,140752119627932),(119,1053952276182188086),(120,14648047899600256008216),(121,1004420376862851223),(122,122609909481630),(124,1724912746170343449),(125,22817759300),(126,10201530373),(129,69826169724950),(130,75264192600717190279798952),(132,70126220825224439517225110),(135,9187446932590686437529),(136,15384998921626242383878),(137,9187406393047214530718),(140,15121510078609214046209153087049875460),(144,9187537021625664159913),(145,1153058409308037273),(147,963872585039921214),(148,1148547663124029642),(149,9187519004480791830729),(151,12550660251),(152,28253323289),(154,109961363914785),(155,616563660694859006316511436950),(156,9445881512302566924471),(159,175925081907227),(160,231464244330569),(161,136904903041135),(162,1747456580682645508),(163,7896044233144138719318),(164,1121523314298642585),(165,11806952137355204690022),(166,129660688624812113319378964),(167,6107201561),(168,11807060223746261581878),(169,32439284269076),(171,1121516718168285337),(172,129207381754012),(174,50583642382361),(175,66799940656189649328455816),(176,8523276310),(178,1396255526421454886),(179,435579043755315770397467999636953747382290),(180,1153061708111732919),(182,1585384726779887702),(184,15495544262687186960406),(185,118761685827734),(186,126457259802716),(188,7933045818130055897241),(189,193134968324319696343904960528),(190,76775607935975732257636522),(192,981884782848458815),(197,1148521271623344298),(201,10805821596),(202,10805821592),(203,10805805208),(208,9187523510828929720488),(209,15385025933329542971427),(210,202317522362413),(211,1148547113099509926),(212,140204444549336),(213,1121523315305275561),(214,139650460467263),(217,27985150020),(220,139654688358568),(225,1950076232515371016),(227,1720514711068786742),(228,1153058408637096105),(231,8486186877131021803575),(232,14905428604010761609250),(233,7382851657),(234,140753260732603),(235,139652607492189),(237,136904902172783),(238,100067236446375),(239,126455515512999),(240,8456454161),(242,8560329705973257519272),(243,1032557449865667722269186719750),(244,175925887361063),(246,9187446923242824073249),(247,1153051812439998650),(249,109961364078664),(251,15168397495),(252,4685720715242793648132),(253,1121523315238314152),(254,59380205166617),(255,56630956449865),(256,1058448729051619482),(257,10134478903),(258,1121514518205505662),(259,8560329705974935437503),(262,1071985919098577069),(264,7017978669840536462358482102829060),(266,50579682566152),(267,69825095827511),(269,463921344053542952),(270,6174613524),(271,1585377032211759158),(273,126458468565094),(274,8633932013241554550938),(275,8633895965198249590871),(276,109961363890200),(278,139651869827254),(279,14462747309973788819462),(280,23623073823),(281,1153061706232447158),(282,2555858464789129534723152861593606),(283,1148531167496429742),(284,126941195826498353548836900),(285,170982581428279),(286,139651399532636),(287,1761491),(288,170431214968879),(290,6912966729),(291,25636626479),(292,16711901371),(293,20805238791),(294,491549),(295,6577160217),(296,69824827342870),(297,9187550532426693943449),(298,22952984583),(299,1333126515751460900),(301,8523628599),(302,139650191056955),(303,140202699579566),(304,77077802691065819533222057),(305,1148554809748152473),(306,1042376646128157990407521828868),(307,963880282695598166),(308,9187550532427431993513),(310,119858982002742),(311,1148554800016056345),(312,1794259),(314,77380661353286779440382120),(315,1121524965511651430),(316,131407411994782),(317,12685025454),(318,15532482791228523544580),(320,3652793136153727483908),(323,9371909843334975389718),(324,7248560169),(325,11879694508),(327,1499315),(328,1532083),(329,128656283598920),(330,1121524965511995503),(334,1121525515335164073),(340,27985240131),(342,119856968712213),(348,8781708649257623994538),(355,900803494532415547),(356,1148554809681043643),(357,119856968728666),(360,9371909869722047004727),(362,75264118629071318339141782),(363,126034501655466353759485958),(364,1029997245735376249102268497924),(367,1153061708313059515),(368,75264192600716638376313001),(370,231464244936830),(373,117657945473110),(380,53880029634598),(381,1144042963648626799),(382,7971157823259966379557825250639876),(383,8121049156),(388,1657521482702315599),(392,1039908020453239810199916691460),(395,122608902586519),(397,64473561576999749137483089975401644036),(399,8523669542),(400,1153051812507123899),(401,846779546229661850),(402,1396185707164459033),(409,1121523315238051993),(410,131406606549150),(411,1121514518205505689),(412,9408961002557383819454),(413,140753327833292),(415,69825163034683),(416,8486524692189158899862),(418,113812272791734),(419,1387208752063021110),(421,537330661960730806152038891668),(424,140754603065503),(426,1121515067961319577),(428,1144016572148678710),(430,981886981871714367),(431,279253416218509348),(432,1035911481138683928),(433,1035945574523011158),(435,17780270328602092265278209970992627716),(438,71032952232065437472768158),(439,1671365),(441,66497967581804913314971796),(443,1531350331774140518),(444,1039893209746705806559329435652),(445,1035947774485659750),(447,569483248557709473859642834972),(448,140753193615546),(450,12027664488512367419458),(451,61147063865267412328170725057044201476),(452,1441244249936347195),(454,9445881503505467261111),(457,1148554809949610199),(458,851214418124865574),(459,126458200178887),(461,1585377030198493208),(462,3800470679781775056964),(463,12101455968956655894536),(465,210022157467775),(467,23623065631),(468,11806753969073981734936),(469,61146719064304150249773517953772339204),(470,1121518367435989175),(471,20669825043),(472,2523181),(474,69822882502625414641688712),(477,12987651852156495691801),(478,1121514518205628585),(479,69521167570067170323136665),(482,1144006672785432649),(484,140204444565690),(485,34088820277284),(487,1148554809882108015),(498,855786745887121574),(503,21475319839),(511,140752253984965),(517,995399983804268701),(521,15495760461860801429574),(522,195720318345284),(543,14027423944),(557,846849518089026347398855147542),(559,8523669566),(560,1387235141550932070),(562,2089303612203088261587729672962052),(591,1531323939065397302),(601,22817759309),(615,139652943790294),(623,486439342659993632),(639,8633977029992951595032),(641,210018935758907),(645,1032545359131655478444669755396),(655,1148544913472184495),(679,60480388128809),(702,23891632173),(718,136902687924377),(719,23623065680),(720,69825901289551),(721,1612358492499599401),(736,131407075934375),(742,3539042),(751,841892324332669875820286836740),(761,9445854489604351402137),(787,14351864145614343290884),(791,14647012050793696116740),(792,195720318345257),(793,14794586003383372529668),(794,14942159955973048942596),(798,111232982473814757773639728),(800,172627486793754),(801,3547457),(802,23622975519),(805,3252489),(806,14315015698961427202052),(807,118788325313782835046383620),(808,14610163604140780027908),(809,8486331036855090610326),(810,14942204997467551956996),(811,175942530482221),(812,14351918195407746891782),(814,14610172612439680614406),(818,29),(819,3473506),(820,3186967),(822,9408879931715770310831),(826,3449113),(829,3547417),(830,3186971),(834,3448930),(835,3506274),(836,3514711),(837,3514715),(843,3449129),(844,3481897),(846,3547433),(847,3186987),(848,1153058409308414153),(852,495455339551580233),(853,3449141),(856,3547445),(857,20669898793),(859,3449143),(864,3416379),(866,3383643),(874,3416411),(875,3416162),(876,3219787),(881,3318087),(885,25704325207),(897,53880633655332),(898,7248560196),(900,1144006674530418780),(902,15705358435),(917,3514721),(922,187473981136964),(926,19865600017),(928,69825901084710),(932,562164749229097570219611947317471586861060),(933,3416427),(935,3481963),(939,8120827936),(943,1121515067961434281),(946,342297763620593673),(947,12819243180),(949,463903750927867945),(953,1121523314298650777),(961,616566079247609641456335503534),(965,130307900022971),(971,202317522083888),(972,15906726044),(973,27984732180),(974,1148554809949216943),(976,1121499123834806441),(984,140204444598462),(992,1076488969238724799),(996,193141617527008043445176549380),(998,6912925769),(1005,195720318378052),(1007,210019204644991),(1009,1630362445917511754),(1011,1153061708111863998),(1015,139651399532613),(1021,1044962122311262374),(1027,7181492294),(1029,1121523864993865881),(1041,1044962122311262411),(1045,14832304277),(1102,8560329690579088072873),(1103,7969961829224420925593),(1105,14462598659850004201478),(1110,2883661),(1117,23690182676),(1118,202317522370607),(1120,196819762864166),(1121,14499483139698522718212),(1122,753693),(1123,3449189),(1124,616566079173800140566827688102),(1125,23891640325),(1126,53882244333604),(1127,210015244574767),(1128,129208120131762),(1129,28253544518),(1130,50583373946950),(1133,3481957),(1136,8781695141208057634991),(1138,3481959),(1139,2941239),(1140,2089303614319446410256819423412228),(1143,17181548747),(1146,199018987479082),(1148,195720318345252),(1149,195719647010852),(1150,8707854109071696756923),(1154,188023401275471),(1156,1396185707433091094),(1158,3514697),(1159,2523141),(1166,3383679),(1168,25636626463),(1169,2924853),(1170,1657434625310310508),(1171,3416405),(1172,7248560201),(1175,22884417556),(1176,2924885),(1178,3514709),(1179,3137657),(1181,8120926276),(1186,2785285),(1187,23958618180),(1190,17047027771),(1191,25636626511),(1193,8053252101),(1194,25636626487),(1196,170432825581606),(1199,1148544913472209071),(1201,175925887311897),(1202,9187518980837935972488),(1203,3514649),(1204,2548009),(1205,3416421),(1207,3416373),(1208,2302073),(1209,1445781935498248251),(1210,3547447),(1213,124258908332215),(1214,414375150746861588),(1217,60480388161609),(1219,69825901330505),(1220,8781695141208057897161),(1223,1148521271623344282),(1225,196821105041446),(1226,196819494158374),(1227,196819964190790),(1230,1585395725117882474),(1232,8523702340),(1233,66527366266918),(1238,1153058407294886057),(1239,4899282969),(1240,53882244374569),(1242,1245189),(1247,4899282964),(1248,23891599405),(1250,1144006672785457259),(1251,1071985919501590726),(1253,3383639),(1254,3449175),(1255,69824827408446),(1260,8560329705973794463902),(1261,210015244214327),(1262,170435509993527),(1263,3481929),(1264,8120729620),(1265,25637544063),(1269,1810629),(1270,70126220762173494508462216),(1273,20670021657),(1274,188023401275465),(1278,3209999194948445978628),(1279,169336066211899),(1280,11807060213846898098236),(1281,3383394),(1283,991339),(1284,8781690634857973596329),(1286,18790686742),(1287,1076469725167837367),(1288,20670013476),(1289,153933305790472),(1291,175925820317728),(1292,175926021677081),(1295,175925551824927),(1297,170430141227039),(1299,75264155603631956639121576),(1300,175924880646176),(1310,1121523865061089433),(1315,23891632205),(1321,9408884439712907468966),(1327,8523628606),(1328,60480388087881),(1330,25636626491),(1332,15906717853),(1333,13691756731),(1334,6577381398),(1338,9187302805307043135638),(1340,8560226109437798056007),(1345,8523251547150365376681),(1346,23623073865),(1348,22817767497),(1349,202317522370601),(1350,8560329705974331408550),(1352,1612349146650828835),(1353,2531431),(1354,8560118009301235474568),(1355,6174613572),(1356,188022327271449),(1357,175926021529625),(1360,6107562057),(1363,34088887386153),(1366,23623073817),(1367,999917328870719671),(1368,753689),(1372,162730472685576),(1375,69826169520169),(1379,1058450378587521197),(1381,53880969199657),(1382,3449191),(1386,8523276326),(1387,495452590436704297),(1388,13208364209366475661353),(1390,20669825049),(1392,1121523864994128056),(1395,753737),(1399,8523224525002509721750),(1400,3449173),(1401,1148549312122437783),(1407,8781690628810659405990),(1411,202317387923497),(1412,153933775577096),(1414,8560118008201522495624),(1416,28186763326),(1417,193520221102105),(1418,495452590436966470),(1420,3449161),(1423,140204444598494),(1424,69824827285529),(1425,69824827482185),(1426,23891632169),(1428,3481969),(1429,194071184875561),(1434,69825901289545),(1435,1040487),(1439,9445854480257496055977),(1441,22012305478),(1449,1153058407294771353),(1450,1044962122310475847),(1451,310768716663095302),(1452,7248633929),(1457,1071985919434211494),(1458,170431751839791),(1460,8781713157805590569165),(1462,8154316667875466035357),(1465,745497),(1470,20670013481),(1473,8523309097),(1474,126458199302230),(1475,3416167),(1477,900767758927708167),(1479,2785357),(1482,17181671533),(1485,7382851625),(1487,1153058409375260825),(1490,105015575642279),(1492,1153058407294886041),(1494,2883601),(1495,195720318099492),(1497,180333329301511),(1504,131406002454727),(1507,22817759257),(1509,14647174204573161676866),(1518,8191327264458147291289),(1523,22817759305),(1525,2695449),(1529,195720318058537),(1531,24696963149),(1534,2523165),(1535,20670013469),(1536,2883613),(1539,1153058409308299417),(1540,128657222557782),(1543,8120926227),(1544,20106155578099720460747616279288922116),(1546,136355146301539),(1550,8523364151435908800665),(1551,6174507028),(1552,4161232921),(1558,22817767443),(1562,188022327042067),(1567,25234964487),(1570,1270064574820999191),(1572,22013345799),(1577,190221618995229),(1580,175930383753241),(1582,22817767453),(1583,2785309),(1586,3448935),(1587,15533698868694855499863),(1588,175926021677097),(1593,22952468567),(1594,7969822189045649948808),(1596,24482445145825900224364548),(1598,10256777031044749778965),(1603,9777116656828877504516),(1605,94909827262544455701856282),(1607,23891386409),(1608,27985272935),(1610,22951944199),(1613,876585),(1614,210022426263679),(1620,175926021685295),(1621,6577422404),(1623,180333329285137),(1627,1148544913002586302),(1628,3416099),(1629,3448867),(1630,1071985367463542883),(1631,28253323300),(1633,3023205),(1635,1342104577746755623),(1639,8154307660125851435165),(1642,1153061707239121071),(1643,128653061865505),(1646,1603422219597004868),(1647,14966595740),(1648,139650460352638),(1651,170849024859902946555495235588),(1652,34088887386148),(1654,21475344413),(1657,6577422361),(1662,136355146072132),(1664,1153058408234295449),(1665,162730472685604),(1667,1751954682080706564),(1673,5838675990),(1678,1657495094422855727),(1679,14429905047),(1680,972895731106496695),(1691,1720501513976463487),(1696,11806952127454230577184),(1701,1269911),(1703,126458804109511),(1704,69521204589670402100879510),(1709,9187334333253817671830),(1710,1035927976698961979),(1715,69825901027369),(1717,1144050657008746559),(1736,210022157435007),(1740,12282175639),(1742,52178486636574304610812633008891363332),(1743,13577857590521580322922),(1747,196819494387719),(1750,21475344401),(1752,9150512907099087233144),(1766,3137639),(1776,8486340027008492027963)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2108574 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbec0008b731111 0x162c14a883b03b6 0x1a844ce427784ee 0x76c44b82770c46) (w 0x1d214ac6d10e56 0xb2414a830b1432 0x9dc2c4883b0f62 0x225c13181db112e)) (q (w 0x21ea14ac1db0286 0xb0c23c81a9078a 0x50c2c481db04a6 0x21ea129c29504ee) (w 0x7f62ba84e903fa 0x41610281051311 0xa540fec1fd107d 0x76c13b8253020a))) (q (q (w 0xf22082c5890286 0x41613b81050592 0x11e40ed81fd112d 0x4140a185f108ea) (w 0x50c08285ed0c46 0x7f62118b1e820b 0x10dc0278aa11119 0x1d9a129c1db10f6)) (q (w 0x27b42e882b30486 0x259413481d9057e 0xaac2118532852b 0xcc40c285ed0016) (w 0xabe58f87b10c46 0x11fc2e8810714e9 0x6ac13481d9052a 0xa561e7825284d3)))) (q (q (q (w 0x14cc0ee812308fd 0x61407a807b0846 0x2c7c0d487b10c46 0x9dc0828253052a) (w 0x1ec20d4c5890286 0x2142103cb1f040e 0x76c44b80b11936 0xffc1b741db8352)) (q (w 0x7d411983b90392 0x108c529841903ba 0x6142f680f500f6 0x76c58f87b10c46) (w 0x50c13b81050352 0xabc0ed41058b12 0x9dc0a18589020a 0x1dc07a851e820b))) (q (q (w 0x2c44e2407b80f6 0x225c08281d310f6 0x1bc433d8a128287 0x92467041858742) (w 0x75a0d4c23d03ae 0x1b344b141c98032 0x92403a82f70262 0xc6a05cc83f0172)) (q (w 0x44418a86950cb2 0x1f2c3fe8c1f1402 0x4c642882851052 0xcf404c81c106bd) (w 0x10d421781310602 0x1c9c50f84dd0b3e 0x6d43e587fd0d9a 0x2663328851050a))))) (q (q (q (q (w 0x340c35981bd19cd 0x1a5c3558c2d0892 0x75c332809915e2 0x21846708249111a) (w 0x1ff405c80f70292 0x6a41cc88290f96 0x175204cc851036a 0x16f456c40b98522)) (q (w 0xa2434981eb0e7e 0x218450181c50dae 0x4c644984e7036a 0x270400d890500a1) (w 0x1c3c39f88850c62 0xefc39887230d26 0x1ff46708a030dae 0x139c0da88290f96))) (q (q (w 0x1c2442881311126 0x75c38482c103ae 0x214404c80190262 0x21245c188668037) (w 0x3c607886508133 0x1944317834f090d 0x6a619085fa8263 0x1ddc4b784470531)) (q (w 0x225c17a85db05fe 0x226425581a90bfe 0x74e5038898838b 0x2e3c1d88cb90261) (w 0x1ddc493896f0daa 0x20a43e587fd0bb6 0x2d40ea893b111a 0x1ddc493844b017a)))) (q (q (q (w 0x225c0e288990bb2 0x3372098c62503a6 0x12ac25b864d1a0e 0x1ff41d8807d0366) (w 0x28444b588290f96 0x17743bb896f17fe 0xa6405a886f1132 0x22642ee877712de)) (q (w 0x4c4312886f05ee 0x6ce21784da8263 0x30b449d8c5f19cd 0x7162ec8777124e) (w 0xeea0e9c23f1839 0x54c437824903ae 0x54e41f80bb0322 0x29c00c81d71625))) (q (q (w 0x21ec00d815310c2 0x5043934153907e 0x50643d847f02a6 0x1d943e489df073d) (w 0x59414184b70d72 0xfbc1a1824d152e 0x21845468a170376 0x7dc17b825d0fde)) (q (w 0x167c446824910de 0x50c29c843709f2 0x1f2c3fe882901c6 0x221443d801b03c6) (w 0x11e417286cd0e4e 0x38e00d80b10282 0x37e00d853d01bd 0x38c00d80cb0be1)))))) (q (q (q (q (q (w 0x14e40e480de8197 0x32e41f801b0196 0x32c16180e30199 0x1fbc10d40cb8036) (w 0x32c44980b110f6 0x6c0f180d303ae 0x1cac5d6401b81c6 0x2c60f1873d0d36)) (q (w 0x20404184ad0429 0x20c04387568197 0x34e4b880fe819b 0x188c09180cb1001) (w 0x334412882903c2 0x2c2206fc0b1100a 0xc641a486cd0cea 0xb0c15f88011012))) (q (q (w 0x209404280810106 0x37c0588805019a 0x32bc5f58100810b 0x204440083690176) (w 0x20404183bd0666 0x2c440280cd104a 0xc6408488088103 0x114c6d680c706e2)) (q (w 0x1cbc4e6864308aa 0x20440a84e10e4e 0x14e406f8083010e 0x20140668825010a) (w 0x38454440818162 0x1240588087095a 0x2012041c369008e 0x33441280b1077a)))) (q (q (q (w 0x2140418810810b 0x33441280191032 0x32c40c40838102 0x20c16188010032) (w 0x33441280b1100a 0x22ec2cf40838102 0x6440c8087095a 0x21606688250102)) (q (w 0x20444e68c73026d 0xb0c2cf81ff0e4e 0x21c04280bb1002 0x20c40a80b1100a) (w 0x194022804906fe 0x20640308063008e 0x33441280810032 0x44643803a808b))) (q (q (w 0xa34090403b808a 0x14b40fe8206808f 0x14e4024c4f90b4e 0x18e55c87d880c3) (w 0x26543a2868908b1 0x19601380250052 0x1fe401380291345 0xafc1de8bb28103)) (q (w 0x2ae44ac87d90fba 0x1d1c486869d12ea 0x188c3fe89930e8a 0x1fa401380230052) (w 0x34a041c08100ca 0x21601180250322 0x3122043c2bf0495 0x1943f48087167e))))) (q (q (q (q (w 0x1d1448680810106 0x18c6d3874712ea 0x8c6d387470d3a 0x18a032c4e7004e) (w 0x2343f240638356 0x6ac0d0408188ea 0x1f9429b81610fba 0x1fc40128081011a)) (q (w 0x20631187fd00ca 0x64462481c30de1 0x4ac01180250faa 0x2043f6804f09f2) (w 0x1f62040c0650fe2 0xccc3ee80838136 0x8c01280810062 0x20603287f1004e))) (q (q (w 0x1f7404185390be5 0x8c012803108f2 0x1943f88081004e 0x1f541b481848107) (w 0x20435087e50106 0x1fc401180250052 0xa45c5408180ca 0x2043f48399004a)) (q (w 0x1f5423d80628053 0x9c0118025141a 0xa43f280650fe2 0x3252011c6710d26) (w 0x1f7415386bb0d12 0x1fa401380250046 0x20412a40238102 0x392011c0231396)))) (q (q (q (w 0x30fa012c38f08ee 0x9462440278046 0x1dd44ef89cb04aa 0x9c03287f10efa) (w 0x9c04287d4804f 0x212a011c0230ff2 0x150a013c1c1039a 0xa62f685ef08ea)) (q (w 0x842031c04511d1 0x1932032c023008a 0x1144614081808a 0x21602286508107) (w 0x1a2043c0450ca9 0x1962034c023008a 0x197204dc0450046 0x228a058c023008a))) (q (q (w 0x189a065c023008a 0x8c31740cd8046 0x37e011863281a7 0x31e2070c0230c69) (w 0x11460840e38046 0x11423240e58046 0x8c022807c81ff 0x8c022874880fb)) (q (w 0x486022864e8203 0x462095c0231a0d 0x367208cc023008a 0x1142ef4141808a) (w 0x1140118b568287 0x8c02287c882a7 0x8c022808e82cb 0x11401189fc811f))))))) (q (q (q (q (q (q (w 0x706022827c830b 0xc420e1c0450635 0x1141d541c98046 0x11413241cd8046) (w 0x5ee022817a83ab 0x75e011804506f1 0x44602280230221 0x1601180450009)) (q (w 0x76e022802303f1 0x1fe011804500fd 0x786011804519cd 0xe01180450005) (w 0x7de02280230469 0x79e011804503cd 0xbf20fcc04505b1 0xb5a0fec0450046))) (q (q (w 0x512103c023008a 0x1141c34145808a 0x8c1b342118046 0x1141174215808a) (w 0x114028421b8046 0x11407840518046 0x8c02281c481e3 0x1efc0ed884a8047)) (q (w 0x7160668080808b 0x4da06fc0df0d05 0x31c42381378586 0xa946b3883505a2) (w 0x21fc5e384ad0632 0x112117c01b10fa 0x4de00d813709ce 0x8d644389f510e5)))) (q (q (q (w 0x6cc3c78af1000d 0x114c11a84ad000f 0x1a143c9872b026e 0x2bc41178455018e) (w 0x36443c786b7139a 0x3fc4cb41378036 0x163444a40ff9522 0x6340b24235820a)) (q (w 0x8de1988236847b 0xea2125c6d90195 0x94e03a831318b2 0x3d40058cd50c39) (w 0x21044d7885481eb 0x1f041a84255905e 0x97619c862301ea 0x6a080c1010eb1))) (q (q (w 0x9962c485930f62 0x194a125c24b0799 0xb2a13bc28f1a3e 0x2b9c439427d81ee) (w 0x9f613e88370b3a 0x340435889f3106d 0xe7420a887d0e76 0x17ec2ff857305ea)) (q (w 0x139c13e84ab086e 0x2bc066428986d2 0x6641ba8037015f 0x23ec5a183a51326) (w 0x1aac58c8acd0c96 0x34404282f5118e 0x15cc2c081450c02 0x188c00d859314c2))))) (q (q (q (q (w 0x10dc25c84b70512 0x1eec29e887306d2 0x139c13e84ab03c6 0xdd40574037910e) (w 0x23ec5a189930332 0x231c3558b19159a 0x20dc30080d105ea 0x29844058573028a)) (q (w 0x6c59a859310fa 0x1eec21b82890c46 0xdc44384e70956 0x26a01bc27d0972) (w 0x10bc30488cf063a 0x27043c780d10102 0x164c25b84b90382 0x20dc13e81e30f76))) (q (q (w 0x2be00d88730b3a 0x24d44b386b10285 0x1eec05787390e76 0x21cc2ce883703c6) (w 0x21f41378858815f 0x180c3118205135a 0x167441b80af0287 0xde443803710e6)) (q (w 0x272c3068b5508a5 0xdc44e740af923a 0xb84023889d06ba 0x66601b84f90a72) (w 0x1d643228b230421 0x6640c080af0e46 0x21f44d0888909f2 0x12e401b85390f76)))) (q (q (q (w 0x10dc1b4827d096e 0x2d5430641998036 0x13e458c891d1686 0x138444487270e46) (w 0x64421b83691342 0x14e40cc880b106e 0x27400d8181006e 0x14e40cc880b0082)) (q (w 0x260a0c0c399006e 0x1845ca8889020a 0x9f425581810c46 0x50c41b4181806e) (w 0x50e0c088730b3a 0x7d426a842715fd 0x8fc03c846b0306 0x11d41de838f02e6))) (q (q (w 0x14e442c8b2110fa 0x21cc2ce8837006e 0x1e60a1801b0302 0x222443e80c70205) (w 0xa3c14e83bd15de 0x50c00d8079057e 0xde01b818110e6 0x1e641b8d1310f9)) (q (w 0x1b2444484f9015d 0xdc4248a9b157e 0x340c3cd8694815f 0x2bc18582bb0376) (w 0x6d403a80c7051a 0x20dc4a68079055a 0xdc42485370292 0x72203cc01b10fa)))))) (q (q (q (q (q (w 0x1eec2c98665011e 0x1e444380371092 0x180203cc87d0036 0x5dc16d819302b6) (w 0x15ac6cc810b056a 0x2fca047c2c1051a 0x342057cb071986 0x4ac2c48509118e)) (q (w 0x2bc2b98145011e 0x19944df80ad016a 0x2640da89af106e 0x2684443888909f2) (w 0x10c1b48b35086e 0x1eec43e807910e6 0x1e600d80371092 0xe644d7810f106d))) (q (q (w 0x262047c0371092 0xdc01882c1077e 0xc0c07140998036 0x2a6c2d185c902de) (w 0x1d6c2c08a0d12c6 0x153c33986cb0e7e 0x3461428593170e 0x20dc06881fb110d)) (q (w 0x1eec04788730132 0x6c01b80791092 0x21243dd81da80f3 0x6c01b807910b2) (w 0x22240828b9a80f3 0x17f453480ec811f 0x33a418582648133 0x2e7a068c28501d6)))) (q (q (q (w 0xb2c075cba90a86 0x21240da80d110b2 0x17ec25582f5006e 0x23bc094888709ce) (w 0x34603c86230676 0x32fc366875d0c79 0x3442b981b50207 0xa1403c862305ea)) (q (w 0x221a068c0371092 0x16242cb82df04ea 0x287c5458b0701c6 0x4ec3dd86cd0eba) (w 0x1d44c788590602 0x15cc0da810305ee 0xdc42482850bfa 0x3442ff80ed02aa))) (q (q (w 0x3c2095c0790c46 0x1aac6478baf15ba 0xc0409588c70d2e 0xa143dd81b50206) (w 0x17f42b980371092 0x188c06880ed0276 0xdc424808f00f2 0x824121820a806f)) (q (w 0x23e21b887480f3 0x712068c0e103a1 0x89205ec0b5017a 0x772081c077065e) (w 0x2ec497412b84d6 0x5be23d8a3c8287 0x5ea0bbc23b1211 0x91c22a848b012e))))) (q (q (q (q (w 0x24744e586c51242 0x4120bdc4490e02 0x112a0c0c589138e 0x2734493878f03ce) (w 0x2a4c4f941938e1e 0x12b4122419985ee 0x6660cc81c59066 0x25320aec4ad02b9)) (q (w 0x2a2442a415782ae 0x25409e811e8393 0x4f65e3839a812b 0x2ec41941d1806e) (w 0x7d60c9845483cf 0x2aba053c031014d 0x97a0fdc391047e 0x2ca449242098cda))) (q (q (w 0x11ac30882608417 0x1a8423a838f047e 0x10ac53c8452844b 0xa9211dc4db02da) (w 0x8fc0bc40938126 0x1acc5fe80f082f3 0x231c34b86ab191e 0x90e42581b50f7e)) (q (w 0x95a12fc5af04bd 0x151c0fb8b6512d2 0xe5212bc603020a 0x1442fe8027062a) (w 0x95c54585730b02 0x1c9c3ae8a1f0366 0xa140da82430d9a 0x2d4c5d4884b10b6)))) (q (q (q (w 0x12b40ba86230732 0x3dc00088870f7e 0x4400a81f0804f 0x14629b821e8023) (w 0x6ec27c89e30a5d 0x71c5928d0310ba 0x1cac02888db0c06 0x71c35686990d5e)) (q (w 0x9241ac40518c06 0x2a8442c421f8002 0xb0c121c437043e 0x1c9c57881c884af) (w 0x9861cc8a850393 0x214c0d682f7154d 0xa14130826d0492 0xb0c10f42619082))) (q (q (w 0x214c0d683ca843f 0x1a9c48e805084d7 0x87c13682c31082 0x9be136894680a3) (w 0x323c28484eb0179 0xa6c1d781e104de 0x1eac1a383010606 0x210410f81b500a2)) (q (w 0x142213ec8610586 0x13b442081b504de 0x9be161821f04fa 0x1cac24583a7023d) (w 0x19f434a869b0daa 0x9bc1b5808101e2 0xebc1a383010606 0x6d41358051059a)))))))) (q (q (q (q (q (q (q (w 0x3dc3d5886104c2 0x9b41618841050a 0x141a028c21f10b2 0x1a544b5896f006a) (w 0x139c0da81bf1a06 0x63c181814c806b 0x236c4e08085027e 0xebc05a86ad0d5e)) (q (w 0xe4323864b019a 0x2e1c34a86cb03e2 0x6d4142836506d6 0x216c2738035119a) (w 0x3dc3d58399180e 0x144311821f04da 0xd61618841036a 0xd601a825710a9))) (q (q (w 0x2ca439586450421 0x1e443c984b70972 0x215c2818b23067e 0x55c43084370f56) (w 0x2154311824910a6 0x136a028c0350ee6 0x10dc028826d0392 0x14601a877310aa)) (q (w 0x14442d8dcd038d 0x48c12140518c46 0x215442b87cd10b6 0x1442f7847b08f2) (w 0x9b45584035806a 0x14601a882f0032 0x544556824904d9 0xe640e086cd0e4e)))) (q (q (q (w 0x78c01a882f0f56 0x214c0d68c20819b 0xda44be826d0492 0x2ec0668855086e) (w 0x180c01a882f0322 0x89408280ee819b 0x144066886100c2 0x9240c2885280a3)) (q (w 0x20bc3d58ab104da 0x144066c857006a 0x14401a825480a3 0x14dc1628ae081df) (w 0x3bc0668051006a 0x127c0da8142819b 0x2104417801904da 0xd60288035019a))) (q (q (w 0x804028cd4b0575 0xbca066c28d04e6 0x3c614680ef9a96 0x40a07bc1b51a05) (w 0x2f44f0410382fe 0x2e3c01184eb016e 0x32e44b789270dae 0x17743bb896f0762)) (q (w 0x8e01b888b0f76 0x22f201bc3030531 0x6c44c40b78b22 0x50e03a886c827f) (w 0x4e20a6c20b0f21 0x5414f41398c46 0x167442540138026 0x2ac441c81751736))))) (q (q (q (q (w 0x55e4478151895a 0xd94285417f820a 0x1124544848b090e 0x2bc44e686d5095a) (w 0x18144a9878f0f1a 0x175c01180c30056 0x2dcc01140c3820a 0x8fc4bd84e509fe)) (q (w 0x682061c0c30062 0x8ea0c2c537014e 0x2734395844906b6 0x18143c7879315e2) (w 0x41401f81a1895a 0x31c5b98286837f 0x6fc15f8aef0383 0x30c0a48537030a))) (q (q (w 0x30e082828d0046 0x5fc0dfcb370035 0x6a0e3c02302ff 0x76402681c98186) (w 0x11e15f8249008e 0x13631181a90271 0x8fc68f8d511a41 0x12b43a081748403)) (q (w 0x29d415a81bb0616 0x21c2105c023057e 0x12b44c385930056 0x31c01184ad02ea) (w 0xa343af82010416 0x11c02682490036 0xa2c54a421181ba 0x41c58682b1158e)))) (q (q (q (w 0xa3423f820b051a 0x178c00d87a1057e 0x9240e381a90422 0x82e06e8047009a) (w 0x10e41e983b311f9 0xc14535827b152a 0x12b4011421f8c02 0x2b408a8162844b)) (q (w 0x1e2c112844b0916 0x2bc436a821f0f32 0x44c0ca878f0f1a 0xad418583290c12) (w 0x6c3d082bf051a 0x6a410885e30046 0x11c0268249038e 0x44e105859d01ba))) (q (q (w 0x6c12881bf10fd 0x87c016800c822b 0x45418582ed0f16 0x178c3d082bf051a) (w 0x1340e381a90422 0x31c06e80470492 0x82c2ce8113003e 0xc1413d8a94803f)) (q (w 0x1640108a94805b 0x10401681590c02 0x178c00f83bd1016 0x1340e381a90422) (w 0xafc3d080dd008e 0x2344061401f8492 0x188c00d8249051a 0x8600f85ed04ee)))))) (q (q (q (q (q (w 0x13400d814d1939 0x722016c105003e 0x92401680418592 0x23442f38200805b) (w 0x8fc146802d0352 0x3b42af8cce805b 0xb42fa801d0132 0x92414685730042)) (q (w 0x15b200ec23f12f6 0xb7417182bb0b82 0xc1c47780c50156 0x179c68f85fd0676) (w 0xa34468820104ee 0x8fc00f810f0492 0xb612480408043 0x2bc439584ad03a1))) (q (q (w 0x6c64e878f0f26 0x924011802d0272 0x72016c01f021e 0xb446880210a86) (w 0x7600f828d047e 0x862af807305e1 0xb6006879d09a9 0xb403b832905a9)) (q (w 0xeb468f8d210716 0x11d40c28249047e 0x13ec4bd402d803a 0x740c2802d047e) (w 0xb64c381f2803b 0x3bc1f2822103bd 0x102a020c01f051a 0x15c0ef87990442)))) (q (q (q (w 0xdda023c28d0576 0x18243c78af1166e 0x11c185832b0036 0x194c16085e50352) (w 0x92414685d5014a 0x3340ef4047803e 0xb8c47782bb0ada 0x1e6400484bf05ba)) (q (w 0x6a414680ab02aa 0xddc1328512809b 0x5b202bcaf1159a 0xdc402b872703ea) (w 0x17a430d83b70036 0xa3407780410ac6 0x7427285430046 0x31c4f584ab007e))) (q (q (w 0x173c075882b009a 0x12fc1fd801f008e 0xbaa02bc1a90492 0xc2c195801b04a2) (w 0x15a02cc0c7003a 0x352c02c82ed060e 0x6a4255882b009a 0x7c124828d01d6)) (q (w 0xbaa026c0470b9e 0x36641858251095a 0x6c1a08041018e 0x11c02686230bca) (w 0x92400e801f0046 0x2a425581628083 0x10fc21483c1090e 0x17a023c05b060e))))) (q (q (q (q (w 0x1b54023879916d2 0x3040ca86090f1a 0xca4036820d18ea 0xad429285270616) (w 0x6c26780a5056e 0xa3431185e50bc6 0x10c12484f90046 0x2d8a023c01f0a6e)) (q (w 0x6c2d486090dd6 0xc9c19582ab0016 0x15a2026c30b0652 0x15e535878b11de) (w 0xaa02ccb6d01d9 0x15c2c4852500aa 0x1343f3801b00b2 0x7c23f82670bde))) (q (q (w 0x6a429b84f90492 0x10414688d1008e 0x149402b404d803a 0x13e414682b300b2) (w 0x56c0af40558352 0x16a4052805701da 0x15419483270016 0x11c0d4804d0582)) (q (w 0x234427c85370086 0x7400f828d0082 0x10dc26f40418492 0x12b44238871050a) (w 0x27c0b18189139e 0x1e643c585f505d2 0x15c41b885ed0ae6 0x208c29682ab0ad2)))) (q (q (q (w 0xdb400d85a90ff6 0xca4193832b13b2 0x10400f80230616 0x7414688d109f2) (w 0x2b9c43840478492 0xdc40c0404d895a 0x273448e84530c0a 0x356a02ac7270e46)) (q (w 0x2ac422a839b018e 0x15425680230326 0x924011828d009a 0x61c183819680af) (w 0x22409780a505da 0x289a02dc28d11c2 0x16453583fb07fa 0x14ac06785e70352))) (q (q (w 0x7c01f82b50576 0x15c0a4805b0b52 0x11c02484cf0036 0x234427c8249003a) (w 0x16240e08041051a 0x133c02b814900b6 0x13e402380490036 0x74011828d11a2)) (q (w 0x1752023c0410492 0xa340778563014a 0x16e14680578576 0x1e3c1ad8af101f5) (w 0x6c20d860d0772 0xca41958a0f0016 0x8c0ef805b0616 0xfc2c48249008e))))))) (q (q (q (q (q (q (w 0x16e00f804102de 0x16c036c3270199 0x2ca459b806680b7 0xcac00d860d0f22) (w 0x15c033c01f0616 0x162403681df00b6 0x15e023801f051a 0xb040dd831f06f5)) (q (w 0xac06382b50576 0xdea015c023009a 0xad402dc2c10b26 0xa340ef822101e2) (w 0xf92036c01f0492 0x6c015806d00b6 0xae124828d0f62 0x944063805b0ca5))) (q (q (w 0xcac033801b009a 0x8c146802b0616 0x682015c01f0492 0x1e3c57883770b26) (w 0xc2c195801b0c12 0x7c01f82490046 0x6842c980e8809b 0x1ec400d803f095a)) (q (w 0x15c015816f009a 0x7c0118041008e 0x12a00fc249003a 0x40c19a402b8c46) (w 0x188c195861b0056 0x74124828d0392 0x4e40bf401d803e 0x7c1248023003a)))) (q (q (q (w 0xcbc196800c803b 0xae3c1852c803f 0x18a01fc2490571 0x8bc4ac84550b42) (w 0x1adc4e68377136a 0x4dc6c8878f15e2 0xdca020c01b006a 0xa4405c82ed013e)) (q (w 0xfc110800d024a 0x362fa87990f16 0xbb2010c5d10041 0x74006822d00e6) (w 0x1e2c3cc80210c46 0x342ad817c801b 0xa44311878b003a 0x4ac5d282ee801b))) (q (q (w 0x7e2d6801e807f 0x102023c8c9072d 0x11c01580450552 0x6c11686090f1a) (w 0x92400e830b006a 0x1cc403e88f88057 0x1162738a030e0a 0x11e43f8027039d)) (q (w 0x4ec2b980910089 0x156c0158275008e 0x92402c832305e2 0x8fc06e8155007e) (w 0x1e6401082910baa 0x340d484ab0f16 0x1c0a006c01d006a 0x28a00ac017002a))))) (q (q (q (q (w 0x51431e402189ce 0x288c482809b02ca 0x1b2c387875b0482 0x93460f81110d6a) (w 0x139c00a8021108e 0x860df8035002b 0x104154878d1b21 0x82015c50d0036)) (q (w 0xbd41ee802b0c46 0xac31185fd0676 0x86124800d003a 0x1a0404a8037023d) (w 0x25c0b5835701a6 0x1aac36a848b090e 0x1e3c3c68953033e 0x25540b0825b15aa))) (q (q (w 0xd416685d70036 0xae1248023003a 0x11c09488ef0675 0xd4010802b0c46) (w 0x360068249003a 0x3740d486230055 0x92401184ad001a 0x861248224801b)) (q (w 0xb7c00f825f0c39 0x84015401f8c46 0x36006801f0043 0xd2a00fc12b0ae1) (w 0x3142f685ef0a6e 0xae66f82c501e6 0x211a01bc4ad0439 0x2bcc65e8a6d1362)))) (q (q (q (w 0x12b406383170306 0x211c60489b0807f 0x11625688d48083 0x79429980710669) (w 0x17a4020804506e2 0x2b401f810d0216 0x10c14984ad006e 0xc1c66f802b180e)) (q (w 0x8c00e81dd0132 0xb2403d800d0492 0x3e0108623001e 0x32ac46d81530a0d) (w 0x89c2748c1f0cce 0x12b41758023095a 0x924006801d0046 0x17fc2fd82f50ae6))) (q (q (w 0x188c00780dd0246 0x852007c0210592 0x195c676832504b2 0x20d447a80530632) (w 0x20ea015c90f1102 0xac54c868509d2 0x1d2c4e686ab0046 0x25643ca86430f1a)) (q (w 0x13c302878f0d6e 0x188c00d800d020a 0x4d2015c01d006a 0xde26d84dd086e) (w 0xbd4011824f0389 0x188c1028d010bfe 0x3438680210c06 0x54406e8249001e)))))) (q (q (q (q (q (w 0x4141248023001e 0x2a24045403f801a 0x24d423c83551b3e 0x1b5c343883b0eb6) (w 0x41401f84ad19e6 0x8c007800d0e1a 0xd4c05e403f8492 0x270414c8a910fc6)) (q (w 0x1d3c35888070aea 0x1e9c42688db11ca 0xf7456b86670b9a 0x9c04c82f514d6) (w 0x1c3401a80210c46 0x3c0068249020a 0x82020c03f003a 0x10416280290c46))) (q (q (w 0xfe01f800f003a 0x29ac02383dd0029 0x188c04c84ad05ea 0x34007801d006a) (w 0x841248023007e 0x45c0c68170802b 0x1a4043838501ae 0x331c35186e301c2)) (q (w 0x23d40d288c11522 0x1d343ae873f0166 0x1c1436b8667069a 0xf745ac88070d0a) (w 0xc2c202809914d6 0x8419c825d0c46 0x1c3400e8035059a 0x924011803f001e)))) (q (q (q (w 0x89a010c00d020a 0x1aa425688770b3a 0x8c01f801d1102 0x3408280150492) (w 0x8400b87048083 0x34007870d0082 0x8c00781568043 0x3600681050492)) (q (w 0x17ec31181370055 0x37400680210ae6 0xfc01a8249002a 0x972006c00f003a) (w 0x3e0068339068a 0x25cc0068c6900e9 0x212c00680751aba 0x1b343558460802b))) (q (q (w 0x7b441c401d801a 0x1d417b89631a82 0x5400e884b001a 0x2cac41640158086) (w 0x307c05d81e7006e 0x3403a82f7095a 0x5a408280010046 0x17200ec10f0c46)) (q (w 0x340dc4021801a 0x2a2c27481008057 0x22c43b88450f66 0x5d201bc4ad011a) (w 0x8f201fc4ad09ce 0x1cac09e4041831e 0xe8c3c7879315e2 0x64011801b001a))))) (q (q (q (q (w 0x10e00c8023095a 0x1162f7816908fd 0x23941b280d50495 0x46c27386671956) (w 0x122c26d81b307be 0x319438e8727090e 0x12b40068075006a 0x13600080228097)) (q (w 0x1d2029c1190919 0x42202bc00d1bc2 0x27fa02cc2bf0a72 0x6c411c405b8d56) (w 0x124071883b0af2 0x167c09f830f059e 0x94c1c483ef0916 0x16c366871d0e4e))) (q (q (w 0x2ac4332882d050a 0x1d42eb80fd05ee 0x52429b89ad001a 0x273c0038a5e8093) (w 0xbac18980550c12 0x14dc02486230036 0x12b40a4800d00ea 0x13c14e802a800f)) (q (w 0x1c024c0230002 0x12b404682c6800f 0x1d401580010046 0x1c23f81ab001a) (w 0x48c082803680ab 0x401186230142 0x16201bc00d00ea 0x9a404e81071782)))) (q (q (q (w 0xdc01585390356 0x20b2003c00700aa 0x8c2568ab106c2 0xde00680750032) (w 0x188c41c89ad0389 0x6401184ad1562 0x15a01bc007006e 0xdc00d8a651b9a)) (q (w 0xde0068075000e 0x8c42cf89c101c5 0x199c39288db0166 0x1ecc2b984e7040e) (w 0x4fc3118ba90042 0x175c0ff8665166e 0x6401184ad006e 0x16741b14055800e))) (q (q (w 0xdc006800710e2 0x8c2568055048a 0x23a02ac0070032 0x6c4a6833f0b3a) (w 0x3403a8055004e 0x6401184ad006e 0x353c5ee4007800e 0x7ba01bc479113e)) (q (w 0x122022c021008a 0x2f44df404996e6 0x13ac276857f0b02 0xbdc21b8acb015e) (w 0x12441688330452 0x29c0c285d701fa 0x3403a80070062 0x10c31180448063))))))))) (q (q (q (q (q (q (q (w 0xafc0188019001a 0x1c11f8031006e 0xb400e813e806f 0x175c01b8015021e) (w 0x6401184ad000e 0x188c1c640158062 0xc400c8007001a 0x5423a875f129a)) (q (w 0x1e0068075000e 0x1e54321845f0295 0x1c00d81ad1a6e 0x80c0b94015801a) (w 0xd400d8475071e 0x253419b8015000e 0x81200ac00d00ea 0x50200ec0150c06))) (q (q (w 0x1d7435a873f0612 0x1b5c17c83650d86 0x1e9c273870518ca 0x1d401382f70ed6) (w 0x15cc0038035001a 0xb1400086230042 0x1c31186a10bde 0x5600e801508ea)) (q (w 0x400686230701 0x1d2013c061003b 0x59a016c00d14ca 0x195c32082d3016a) (w 0x32e4321829917fa 0x1e343ca86ab0d82 0x13c2a3802d0f1e 0x308411482170046)))) (q (q (q (w 0x6c0d6833305ee 0x1c01a8015004e 0x72013c00d00ea 0x76013802b0726) (w 0x5400e80190445 0x1e3c01f8684803b 0x1c00a801b0fbe 0x7428680190046)) (q (w 0x188c680401b801a 0x8c00a8198804f 0x1d400e850d0032 0x6600d8027001a) (w 0xa42a182630589 0x1c00d86230032 0x5600e850d002a 0x143400785470095))) (q (q (w 0x40118015000e 0x12b4023400f8056 0x8c00a8007006a 0x9d40f740198002) (w 0x1c00686230042 0x6e0158001002a 0x6c015800f0031 0xc340ea807e801f)) (q (w 0x27340bb80d701b2 0x190c17b81e90f1e 0x3c0f189db0f2a 0x6bc35b89590026) (w 0x1d417b86ab052e 0x6e0038035001a 0x42c43881fd0065 0x38c0c4859d0cd6))))) (q (q (q (q (w 0x33b450b81e918fa 0x3e4161864307de 0x3c4ed81470f2a 0x24c05680131632) (w 0x6bc0db830d0532 0x31c17b86ab052e 0x1adc4ac80751212 0x6c0038035001a)) (q (w 0x1d41868b11002a 0x4e0038035001a 0x21c45c285731251 0x188c2ce81230042) (w 0x6e00a8001001e 0x7e200ec015106a 0x1b5c536838312a6 0x167400c803f162a))) (q (q (w 0x1b3450c801d001e 0xd442c48035061a 0x1c311823301ea 0x1d40008023002a) (w 0x175c009813f001a 0x1b5c39f80fe8043 0x843d1814b09ce 0x1b0c320811d07de)) (q (w 0x286400e834304fe 0x162401a830d0d9a 0x188c11980f506a2 0x40118015000e) (w 0x4fc006807505ee 0x104a010c5d70026 0x12bc029816506fa 0x19410a821301c6)))) (q (q (q (w 0x1840918cd70f46 0x3d41a885890042 0x9fc3118233003a 0x33b450b83430506) (w 0x1c741698a1907de 0xc3400786c30d9a 0x4011803505ee 0x1c2eb8013027e)) (q (w 0x600a800d00ea 0x2734007853918cd 0x435b82a30376 0x1d40038035061a) (w 0x143c00c400f801a 0x4c09f88d30d0a 0x435b82a30bae 0x1d40038035061a))) (q (q (w 0x49a000c00f001a 0x1d40038035061a 0x6c0008015001a 0x175c009813f0002) (w 0x12003c1310003 0x2242002c4eb09da 0x441e400d8002 0x4e0008882801f)) (q (w 0x217a00ac00110f1 0x444a40198002 0x7600086248037 0x213a010c0010f8d) (w 0x403740278002 0xae0008c8a8053 0x35aa016c00119f9 0x46d840318002)))))) (q (q (q (q (q (w 0x60008c148067 0x25c115819d02cd 0xac1698ced0686 0x1e343ca86c10c86) (w 0x299417b816115aa 0x52015c1430032 0x1d9c54140358f2e 0x76414783b500f2)) (q (w 0xfe1478aee806f 0xde01e853b006d 0xf615e80e7007d 0x307a00bc01703c1) (w 0x440e1403f8222 0x10e22080228023 0x8a022c2710045 0x12ec011404787aa))) (q (q (w 0x12e09980228093 0x8a027c12d0045 0x129c0114053897a 0x12bc25881648047) (w 0x257c064800a80ab 0x2e1048cb70c42 0x7ea02bc5750035 0x9a02cc2370412)) (q (w 0x30845be800f007a 0x2e02c800a807b 0x14c02780bf02c5 0x15a4023805e80b3) (w 0xde15e8036808f 0xbb202dc2350c09 0xa34005404f809e 0x35447382408017)))) (q (q (q (w 0x17e27580d080bb 0x121a030c30f1951 0x172c02a816507c2 0x1d6c39f87050612) (w 0x139c343868b0dae 0x86c1c1899680ab 0x15fc0a280830136 0x314c4e080e300aa)) (q (w 0x1a2c46d83ef00c2 0x1a1c33386cb0e7e 0xbdc01080130dae 0x11a02ac00d09ce) (w 0x5142e240478f32 0xc5406d406182ca 0x2f2a031c6690136 0xdac20a406586ca))) (q (q (w 0x32c04d8083028a 0x96c06b805e80cf 0x6415282a303b6 0x2d8a02fc0210062) (w 0x12d462e4069871e 0x1be2be808080db 0x253c65c8c5f01c9 0xec449382471242)) (q (w 0x25ac465807192de 0x1c3ba891d0eee 0x1f0c03840738bba 0x1dd448e87770aea) (w 0x1ce00380730bba 0x16e039805b000d 0x66c0488c01002d 0x15343ed8507034a))))) (q (q (q (q (w 0x231c594872b0e96 0x1e3c3c687910f26 0x8d402b800100b6 0x16e00380730036) (w 0x1dda039c605000d 0x25bc48785d900e2 0x24dc00385d90eee 0x124535800880e3)) (q (w 0x52004c1a900a6 0x3c3558c1d03ae 0x10c0a18c21007a 0x8402d801d0012) (w 0x1824003404380e2 0x11c183804e80a7 0xda40bd404f841a 0x4c55881930006))) (q (q (w 0x2b9c00a4003895a 0x2ac411f800f183a 0xa3402784ad0006 0xc2c189831d0286) (w 0x16244aa801900a6 0x3427c859b0b32 0x16c03880070b26 0x6ec07b802880a7)) (q (w 0x32ec1b8805f16c6 0x1a5c0068013139e 0x2401540298d6e 0x151c00e80070086) (w 0x7a021c07100b6 0xe3c0348a0903a6 0x121c00a800f0782 0x10c2568be7178e)))) (q (q (q (w 0x1c400684f90052 0x7e578800700b6 0x8fc00a8c1d001d 0x13c0018be7178e) (w 0xc7418c8143051a 0x7c18580310626 0x1e3c3c68af10daa 0x166c00684f900a6)) (q (w 0x1c2c485930b32 0x1a12001c07100b6 0x4c2298c350502 0x2bc45f389cd0042) (w 0x1b54243848b0f1e 0x124011401f8f1a 0xbcc0228a6b0aca 0xc039402385da))) (q (q (w 0x83402c80468007 0x6240c88143001e 0xd0c1a482f505ee 0x13e4003802904fe) (w 0xc3ca86430f1e 0xa602d80710a1a 0xc4c0a1828d009d 0x1c014830b0062)) (q (w 0xa602d84f900e2 0x6412d86570009 0xa3401140058042 0x9e42d4804b0066) (w 0x311427580de8047 0x50c32086d7186a 0x1b0401080050046 0xc4c0118142800b))))))) (q (q (q (q (q (w 0x32ec01480050062 0x4c6008455115a 0x1e34038805b000e 0x1cac3c789cd0d56) (w 0xc3ca86430f26 0xc4c01e802a800b 0x1400480070286 0x1c402d8547003a)) (q (w 0x16001878f0d56 0x7c00a8025001d 0x142568be7178e 0xc3c78af100e2) (w 0x3459b80068007 0x1ba001c0710006 0x2542454005948e 0x37c49386d50896))) (q (q (w 0x249c22483651972 0x2c2003c927185a 0x7da004c0b7074e 0x2514003401d96ca) (w 0x1f45088927095a 0x12b41d38c0f0892 0x1b43bf872b12de 0x1342ee8777124e)) (q (w 0x14ec01340078006 0x68c0dd81bd0a5e 0x169c27c856b041e 0x13b4283857300ae) (w 0x25ac00c83b1002e 0x116a00fc07d12de 0x1cac1d381b301b6 0x7c4349869b1396)))) (q (q (q (w 0x1b7c00580390026 0x4840a186490cd6 0xdc0138b7d050a 0x1f41b2801f0542) (w 0x30b4224800f002a 0x1b42598bc717ce 0x12b4010892712de 0x22005c50d009a)) (q (w 0x15c00d802d00ca 0x262568a850366 0x6ec03080630545 0x242a381a7003a) (w 0x114c21a80d706e2 0x4c54c859f08aa 0xe9c28680210c06 0x6402684ad0366))) (q (q (w 0x280c39880048013 0x6c0008d1d0136 0x2772000c02100ae 0x5404d8069062a) (w 0x745fb81cd00c2 0x180c00085470b4e 0xe9c004850d0042 0x6402684ad0366)) (q (w 0x602684ad118a 0x7a432483010105 0x440f580390136 0xdc01381b503e2) (w 0x5400784350082 0x2a14558859f09ba 0x12b40d983a70042 0x1c943ad80010cca))))) (q (q (q (q (w 0x1a5435a86cb0e1e 0xc003804d0016 0x72c10c81a28003 0x51400b807d0d3e) (w 0x2704616844905ee 0x249c648803f040e 0x174273802112d6 0x248c1d84005918a)) (q (w 0x24c425940099382 0x26c004808100ce 0x1439283a70366 0x8400c805d118a) (w 0x142002c00d095a 0x62c10781a30376 0x50c146832b131e 0x5c14b82f505ee))) (q (q (w 0x1b4616844900fa 0x25ac493896f1382 0x1400684e7095a 0xc02680070002) (w 0x6ec01780268017 0xad415d8165057a 0x31c21a828d0656 0x11542cf8143001e)) (q (w 0x4c02a8ab10cca 0x12b40d983a70042 0x6d401d4011809a 0x53c0ae806b1452) (w 0x4e25681910176 0x15fc1b587350965 0x9c0da81f0802b 0x73401a803902f2)))) (q (q (w 0x20c007864b0436 0x5940048013010a 0xe9c00680150042 0x231402684ad0366) (w 0x1c3c392875b0022 0x12b400586950d96 0x1340038001000a 0x6)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h25 h26 h28 h32 h41 h42 h44 h47 h48 h50 h52 h56 h58 h59 h61 h64 h81 h90 h97 h114 h122 h123 h125 h126
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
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
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u106 := (R u42 Z2117 42)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108574 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3979,(R u1 Z15 1),(R u1 Z15 1)⟩,Z995,(R u70 Z1951 70),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4127,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1174 32),(R (R Z2272 u106 106) u112 112),Z3445⟩,⟨(R (R Z553 u28 28) u44 44),(R u32 (R u26 Z1492 26) 32),(R u50 Z2551 50),Z3707⟩,⟨(R u71 Z729 71),Z1760,(R u56 (R u50 Z2766 50) 56),Z3864⟩⟩,⟨⟨⟨Z88,Z4005,Z88,Z88⟩,Z1045,(R u71 Z2000 71),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u65 Z405 65),Z1322,(R Z2323 u125 125),Z3522⟩,⟨(R Z602 u5 5),Z1549,Z2624,Z3756⟩,⟨(R u1 Z811 1),(R (R Z1823 u44 44) u52 52),Z2823,Z3902⟩⟩,⟨⟨⟨Z189,Z4033,Z189,Z189⟩,(R u70 Z1093 70),(R u121 Z2102 121),Z3337⟩,⟨(R (R Z471 u90 90) u106 106),Z1411,Z2419,Z3591⟩,⟨(R u6 Z644 6),(R u32 Z1601 32),(R (R Z2695 u114 114) u120 120),Z3787⟩,⟨Z903,Z1852,(R u56 Z2875 56),Z3928⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4076,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1130 7),Z2201,Z3388⟩,⟨Z504,Z1460,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3645⟩,⟨(R u70 Z679 70),(R u42 Z1698 42),Z2738,Z3830⟩,⟨(R Z950 u81 81),(R u6 Z1912 6),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3985,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1001,(R u7 Z1965 7),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4135,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1210 u96 96),(R (R Z2298 u41 41) u47 47),Z3479⟩,⟨Z563,(R (R Z1528 u90 90) u96 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3713⟩,⟨Z739,Z1772,Z2806,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4013,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1057,Z2005,Z3318⟩,⟨(R u65 Z412 65),Z1349,(R Z2328 u125 125),Z3564⟩,⟨Z612,Z1572,Z2632,Z3761⟩,⟨(R u50 Z849 50),Z1830,Z2844,Z3906⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4039,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1100 70),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3352⟩,⟨Z477,(R (R Z1424 u90 90) u96 96),Z2424,Z3614⟩,⟨(R u6 Z651 6),(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2712,Z3801⟩,⟨Z911,Z1869,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3934⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4084,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1146 71),Z2214,Z3422⟩,⟨Z512,Z1468,(R u57 (R u50 Z2493 50) 57),Z3653⟩,⟨(R u7 Z691 7),(R u50 (R u42 Z1707 42) 50),(R Z2747 u125 125),Z3835⟩,⟨Z957,(R u6 Z1923 6),Z3098,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3991,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1013,(R u7 Z1977 7),Z3245⟩,⟨⟨Z368,Z4155,Z368,Z368⟩,(R u121 Z1261 121),Z2304,Z3505⟩,⟨Z578,(R u32 Z1537 32),Z2613,Z3719⟩,⟨(R u48 (R u32 Z758 32) 48),Z1789,(R u56 Z2810 56),Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4018,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1073 6),(R u48 Z2022 48),Z3322⟩,⟨(R u42 Z425 42),Z1365,(R u48 Z2333 48),Z3570⟩,⟨Z619,Z1578,(R Z2644 u123 123),Z3775⟩,⟨(R u26 Z856 26),Z1839,Z2849,Z3912⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4047,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1113 7),Z2170,Z3375⟩,⟨Z484,(R Z1449 u25 25),(R Z2430 u112 112),Z3618⟩,⟨(R u70 Z664 70),(R u1 Z1650 1),(R Z2724 u61 61),Z3808⟩,⟨Z921,Z1880,(R u121 Z2943 121),Z3941⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4103,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1153 71),(R Z2221 u123 123),Z3432⟩,⟨Z522,(R Z1479 u125 125),(R u57 Z2502 57),Z3660⟩,⟨(R Z709 u47 47),Z1746,(R Z2752 u125 125),Z3841⟩,⟨(R (R Z977 u28 28) u52 52),(R u70 Z1935 70),(R (R Z3102 u122 122) u123 123),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3997,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1028 u5 5),(R u71 Z1993 71),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4166,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R (R u26 (R Z1292 u25 25) 26) u28 28) u58 58),Z2311,Z3512⟩,⟨Z590,(R u32 Z1541 32),(R (R Z2618 u52 52) u59 59),Z3733⟩,⟨(R u1 Z795 1),Z1799,(R u56 Z2814 56),Z3897⟩⟩,⟨⟨⟨Z163,Z4026,Z163,Z163⟩,Z1079,Z2038,Z3328⟩,⟨(R u42 Z434 42),(R Z1373 u123 123),(R u48 (R u42 Z2342 42) 48),Z3577⟩,⟨(R Z628 u69 69),(R Z1585 u96 96),Z2682,Z3782⟩,⟨(R (R (R Z896 u81 81) u90 90) u114 114),Z1848,(R Z2857 u120 120),Z3920⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4068,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1122 7),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3382⟩,⟨Z493,Z1455,(R u48 Z2450 48),Z3625⟩,⟨(R u70 Z673 70),(R Z1661 u41 41),Z2729,Z3826⟩,⟨Z933,(R (R Z1900 u69 69) u97 97),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3945⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4110,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1163,Z2259,Z3437⟩,⟨Z528,(R u32 Z1483 32),(R u121 Z2525 121),Z3666⟩,⟨(R u71 Z721 71),Z1752,(R u56 Z2757 56),Z3860⟩,⟨Z987,(R u70 Z1944 70),(R u126 Z3200 126),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3980,(R u1 Z16 1),(R u1 Z16 1)⟩,Z996,Z1952,Z3211⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4129,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u56 (R u32 Z1178 32) 56),(R (R Z2275 u106 106) u112 112),Z3446⟩,⟨Z560,(R u32 (R u26 Z1493 26) 32),(R u50 Z2560 50),Z3708⟩,⟨(R u71 Z730 71),Z1763,(R u126 Z2787 126),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4006,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1051 u69 69) u81 81),(R u71 Z2002 71),(R u126 Z3291 126)⟩,⟨(R u65 Z408 65),(R (R (R Z1344 u25 25) u28 28) u59 59),(R Z2325 u125 125),Z3524⟩,⟨(R Z604 u5 5),Z1550,Z2626,Z3758⟩,⟨(R Z814 u25 25),(R (R Z1824 u44 44) u52 52),Z2824,Z3903⟩⟩,⟨⟨⟨Z190,Z4034,Z190,Z190⟩,(R u70 Z1095 70),(R u121 Z2106 121),Z3339⟩,⟨(R (R Z472 u90 90) u106 106),Z1421,Z2420,Z3593⟩,⟨(R u6 Z647 6),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R Z2696 u114 114) u120 120),Z3789⟩,⟨Z905,Z1853,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3929⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4078,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1139 71),Z2203,Z3390⟩,⟨Z506,Z1462,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3649⟩,⟨Z682,(R u50 Z1699 50),Z2739,Z3831⟩,⟨Z951,(R u6 Z1918 6),Z3095,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3986,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1002,(R u7 Z1968 7),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4137,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1213 u96 96) u120 120),(R (R (R Z2299 u41 41) u47 47) u61 61),Z3486⟩,⟨Z574,Z1534,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3715⟩,⟨(R u48 Z746 48),Z1777,(R u56 Z2807 56),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4014,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1060 6),Z2011,Z3319⟩,⟨Z417,Z1353,Z2329,Z3566⟩,⟨Z613,Z1573,Z2639,Z3762⟩,⟨(R u26 Z850 26),Z1833,Z2845,Z3909⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4042,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1103 70),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3353⟩,⟨Z478,(R (R Z1427 u90 90) u96 96),Z2425,Z3615⟩,⟨(R u6 Z653 6),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2721 u61 61),Z3803⟩,⟨Z913,(R Z1874 u5 5),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3937⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4085,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1148 71),(R Z2217 u123 123),Z3424⟩,⟨Z516,(R Z1476 u125 125),(R u57 (R u50 Z2496 50) 57),Z3654⟩,⟨(R u7 Z697 7),(R u50 (R u42 Z1710 42) 50),(R Z2748 u125 125),Z3837⟩,⟨(R (R Z973 u28 28) u52 52),(R u6 Z1924 6),(R (R Z3099 u122 122) u123 123),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3992,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1022,(R Z1979 u47 47),Z3246⟩,⟨⟨(R u1 Z370 1),Z4157,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1263 u81 81) u90 90),Z2306,Z3508⟩,⟨Z579,(R u32 Z1538 32),(R (R Z2615 u52 52) u59 59),Z3721⟩,⟨(R (R Z789 u96 96) u112 112),(R Z1794 u97 97),(R u56 Z2811 56),Z3885⟩⟩,⟨⟨⟨Z141,Z4020,Z141,Z141⟩,(R u6 Z1074 6),(R u56 Z2023 56),Z3323⟩,⟨(R u42 Z428 42),(R Z1370 u123 123),(R u42 Z2334 42),Z3572⟩,⟨Z622,Z1579,(R Z2645 u123 123),Z3776⟩,⟨(R u50 Z858 50),Z1840,Z2850,Z3915⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4063,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1116 7),(R (R (R (R Z2191 u41 41) u44 44) u47 47) u59 59),Z3376⟩,⟨Z486,(R (R Z1450 u25 25) u61 61),(R Z2431 u112 112),Z3619⟩,⟨(R u70 Z667 70),(R u1 Z1653 1),(R Z2725 u61 61),Z3809⟩,⟨Z924,Z1881,(R u121 Z2944 121),Z3942⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4104,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1155 71),(R Z2222 u123 123),Z3433⟩,⟨Z525,(R Z1480 u125 125),(R u57 Z2503 57),Z3661⟩,⟨(R u71 Z714 71),Z1748,Z2753,Z3854⟩,⟨Z979,(R u70 Z1938 70),(R Z3103 u123 123),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3998,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1032,(R u71 Z1994 71),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u65 Z396 65),(R (R (R u26 (R Z1293 u25 25) 26) u28 28) u58 58),Z2315,Z3514⟩,⟨Z596,(R u32 Z1543 32),(R (R Z2619 u52 52) u59 59),Z3735⟩,⟨(R u1 Z798 1),Z1800,(R u56 Z2815 56),Z3898⟩⟩,⟨⟨⟨Z164,Z4027,Z164,Z164⟩,(R u70 Z1086 70),(R (R Z2061 u112 112) u120 120),Z3331⟩,⟨(R u42 (R u26 Z437 26) 42),(R Z1374 u123 123),(R u126 Z2363 126),Z3578⟩,⟨Z633,(R u32 Z1589 32),Z2683,Z3783⟩,⟨Z898,Z1849,(R u56 Z2862 56),Z3921⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4071,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1126 7),(R (R (R Z2196 u41 41) u47 47) u59 59),Z3384⟩,⟨Z495,Z1456,(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3629⟩,⟨(R u70 Z674 70),Z1693,Z2730,Z3827⟩,⟨Z942,(R (R Z1901 u69 69) u97 97),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3946⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4112,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u32 Z1168 32),Z2269,Z3439⟩,⟨(R (R Z550 u28 28) u44 44),(R u32 Z1484 32),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3670⟩,⟨(R u71 Z723 71),Z1754,(R u50 Z2759 50),Z3861⟩,⟨Z991,(R u70 Z1946 70),(R u126 (R (R Z3205 u122 122) u125 125) 126),Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3981,(R u1 Z17 1),(R u1 Z17 1)⟩,Z998,Z1958,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4131,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u56 (R u32 Z1181 32) 56),Z2276,Z3456⟩,⟨Z561,(R u126 Z1516 126),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3710⟩,⟨(R u71 Z732 71),Z1768,(R u126 Z2788 126),Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4009,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1053 u69 69) u81 81),(R u71 Z2003 71),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨(R u65 Z409 65),(R (R (R Z1345 u25 25) u28 28) u59 59),(R Z2326 u125 125),Z3530⟩,⟨Z609,Z1553,Z2627,Z3759⟩,⟨Z845,(R (R Z1825 u44 44) u52 52),Z2832,Z3904⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4036,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1097 70),(R u121 Z2109 121),Z3341⟩,⟨(R (R Z473 u90 90) u106 106),(R (R Z1422 u90 90) u96 96),Z2421,Z3596⟩,⟨(R u6 Z648 6),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R Z2699 u114 114) u120 120),Z3791⟩,⟨Z907,Z1860,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3930⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4080,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1142 71),Z2205,Z3403⟩,⟨Z507,Z1465,Z2488,Z3651⟩,⟨Z686,(R u50 (R u42 Z1701 42) 50),Z2742,Z3832⟩,⟨Z952,(R u6 Z1920 6),Z3096,Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3987,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1003,(R u7 Z1971 7),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4139,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1255 121),(R (R (R Z2302 u41 41) u47 47) u61 61),Z3498⟩,⟨Z575,(R u32 Z1535 32),Z2594,Z3716⟩,⟨(R u48 (R u32 Z749 32) 48),Z1778,(R u56 Z2808 56),Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4015,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1063 6),(R u48 Z2016 48),Z3320⟩,⟨Z421,Z1354,(R u48 (R u42 Z2330 42) 48),Z3568⟩,⟨Z616,Z1575,(R Z2641 u123 123),Z3763⟩,⟨(R u50 Z852 50),Z1834,Z2846,Z3910⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4043,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1105,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3372⟩,⟨Z480,Z1428,Z2427,Z3616⟩,⟨Z656,(R u1 Z1644 1),(R Z2722 u61 61),Z3805⟩,⟨Z916,(R Z1875 u5 5),(R (R (R (R u57 (R (R Z2929 u25 25) u41 41) 57) u58 58) u59 59) u61 61),Z3938⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4087,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1150 71),(R Z2219 u123 123),Z3425⟩,⟨Z519,(R Z1477 u125 125),(R u57 (R u50 Z2497 50) 57),Z3656⟩,⟨(R u7 Z700 7),(R (R (R Z1743 u97 97) u106 106) u114 114),(R Z2750 u125 125),Z3839⟩,⟨(R (R Z975 u28 28) u52 52),(R u6 Z1925 6),(R (R Z3100 u122 122) u123 123),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3995,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1025 u5 5),(R u71 Z1988 71),Z3247⟩,⟨⟨(R u1 Z373 1),Z4159,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u26 Z1286 26),Z2307,Z3509⟩,⟨Z580,(R u32 Z1539 32),(R (R Z2616 u52 52) u59 59),Z3722⟩,⟨(R (R Z790 u96 96) u112 112),(R Z1795 u97 97),(R u56 Z2812 56),Z3886⟩⟩,⟨⟨⟨Z161,Z4022,Z161,Z161⟩,(R u6 Z1076 6),(R u56 (R u48 Z2025 48) 56),Z3325⟩,⟨(R u42 (R u26 Z431 26) 42),(R Z1371 u123 123),(R u42 Z2336 42),Z3574⟩,⟨Z625,(R Z1581 u96 96),(R Z2646 u123 123),Z3778⟩,⟨(R u50 (R u26 Z860 26) 50),Z1846,(R Z2855 u120 120),Z3916⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4065,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1118 7),(R (R (R (R Z2193 u41 41) u44 44) u47 47) u59 59),Z3378⟩,⟨Z487,(R (R Z1451 u25 25) u61 61),(R Z2432 u112 112),Z3620⟩,⟨(R u70 Z668 70),(R u1 Z1656 1),(R Z2726 u61 61),Z3823⟩,⟨Z929,Z1886,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3943⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4107,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1156 71),Z2257,Z3434⟩,⟨Z526,Z1481,(R u57 Z2505 57),Z3663⟩,⟨(R u71 Z717 71),Z1749,(R u56 (R u50 Z2754 50) 56),Z3858⟩,⟨Z985,(R u70 Z1940 70),(R u126 Z3198 126),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4003,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1034,(R u71 Z1997 71),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u65 Z399 65),(R (R u26 (R Z1294 u25 25) 26) u58 58),Z2317,Z3515⟩,⟨Z599,(R u32 Z1544 32),Z2621,Z3737⟩,⟨(R u1 Z804 1),(R (R Z1820 u44 44) u52 52),Z2817,Z3900⟩⟩,⟨⟨⟨Z187,Z4029,Z187,Z187⟩,(R u70 Z1089 70),(R (R Z2062 u112 112) u120 120),Z3333⟩,⟨(R u42 (R u26 Z440 26) 42),Z1409,(R u126 Z2365 126),Z3579⟩,⟨(R u6 Z638 6),(R u32 Z1590 32),Z2693,Z3784⟩,⟨Z900,Z1850,(R u56 Z2863 56),Z3922⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4072,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1127 7),Z2197,Z3385⟩,⟨Z496,Z1457,(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3642⟩,⟨(R u70 Z676 70),(R u42 Z1695 42),Z2732,Z3828⟩,⟨(R Z945 u81 81),Z1905,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3949⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4123,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u56 Z1170 56),(R (R Z2270 u106 106) u112 112),Z3441⟩,⟨(R (R Z551 u28 28) u44 44),(R u26 Z1486 26),(R u50 Z2547 50),Z3672⟩,⟨(R u71 Z726 71),Z1757,(R u50 Z2760 50),Z3862⟩,⟨Z992,(R u70 Z1949 70),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3982,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1000,(R u7 Z1962 7),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4134,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1190,(R (R (R Z2297 u41 41) u47 47) u61 61),Z3463⟩,⟨Z562,(R u126 Z1517 126),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3712⟩,⟨Z735,Z1769,(R (R Z2802 u114 114) u120 120),Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4010,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1055 u69 69) u81 81),(R u71 Z2004 71),Z3317⟩,⟨(R u65 Z411 65),(R (R (R Z1346 u25 25) u28 28) u59 59),(R Z2327 u125 125),Z3563⟩,⟨Z610,Z1571,Z2630,Z3760⟩,⟨(R u26 Z847 26),Z1828,Z2843,Z3905⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4038,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1099 70),(R u42 Z2135 42),Z3351⟩,⟨Z474,(R (R Z1423 u90 90) u96 96),Z2422,Z3613⟩,⟨(R u6 Z650 6),(R (R u32 Z1611 32) u64 64),Z2700,Z3792⟩,⟨Z909,Z1866,(R (R u56 Z2883 56) u64 64),Z3933⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4081,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1144 71),Z2209,Z3408⟩,⟨Z510,Z1466,(R u57 (R u50 Z2490 50) 57),Z3652⟩,⟨(R u7 Z688 7),(R u42 Z1704 42),Z2745,Z3833⟩,⟨Z954,(R u6 Z1921 6),Z3097,Z3956⟩⟩⟩,⟨⟨⟨⟨Z35,Z3988,Z35,Z35⟩,Z1004,(R u7 Z1974 7),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4153,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1258 121),Z2303,Z3500⟩,⟨Z577,(R u32 Z1536 32),Z2610,Z3718⟩,⟨(R u48 (R u32 Z755 32) 48),Z1780,(R u56 Z2809 56),Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4017,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1069 6),(R u56 (R u48 Z2019 48) 56),Z3321⟩,⟨(R u26 Z424 26),Z1360,(R u48 Z2331 48),Z3569⟩,⟨Z618,Z1576,(R Z2642 u123 123),Z3764⟩,⟨(R u50 (R u26 Z854 26) 50),Z1835,Z2847,Z3911⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4045,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1110,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3373⟩,⟨Z481,Z1442,(R Z2429 u112 112),Z3617⟩,⟨(R u70 Z661 70),(R u1 Z1647 1),Z2723,Z3806⟩,⟨Z919,(R Z1876 u5 5),(R u121 Z2942 121),Z3940⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4089,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1152 71),(R Z2220 u123 123),Z3427⟩,⟨Z521,(R Z1478 u125 125),(R u57 Z2499 57),Z3658⟩,⟨(R u7 Z703 7),(R (R (R Z1744 u97 97) u106 106) u114 114),(R Z2751 u125 125),Z3840⟩,⟨(R (R Z976 u28 28) u52 52),Z1926,(R (R Z3101 u122 122) u123 123),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3996,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1027 u5 5),(R u71 Z1991 71),Z3257⟩,⟨⟨(R u1 Z379 1),Z4161,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R (R u26 (R Z1291 u25 25) 26) u28 28) u58 58),Z2309,Z3510⟩,⟨Z587,(R u32 Z1540 32),(R Z2617 u52 52),Z3724⟩,⟨(R (R Z791 u96 96) u112 112),(R Z1798 u97 97),(R u56 Z2813 56),Z3896⟩⟩,⟨⟨⟨Z162,Z4023,Z162,Z162⟩,(R u6 Z1077 6),(R u56 (R u48 Z2028 48) 56),Z3327⟩,⟨(R u26 Z433 26),(R Z1372 u123 123),(R u48 (R u42 Z2340 42) 48),Z3575⟩,⟨(R Z627 u69 69),(R Z1584 u96 96),Z2681,Z3780⟩,⟨(R u50 (R u26 Z863 26) 50),Z1847,(R Z2856 u120 120),Z3919⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4067,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1120 7),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3380⟩,⟨Z490,(R (R Z1454 u25 25) u61 61),(R Z2433 u112 112),Z3623⟩,⟨(R u70 Z670 70),(R u1 Z1659 1),Z2727,Z3825⟩,⟨Z931,Z1892,Z3052,Z3944⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4108,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1158,Z2258,Z3436⟩,⟨Z527,(R u32 (R u26 Z1482 26) 32),(R u57 Z2506 57),Z3665⟩,⟨(R u71 Z720 71),Z1751,(R u56 Z2756 56),Z3859⟩,⟨Z986,(R u70 Z1941 70),(R u126 Z3199 126),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4004,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1039,(R u71 Z1999 71),(R Z3261 u125 125)⟩,⟨(R u65 Z403 65),(R (R (R u26 Z1295 26) u28 28) u58 58),Z2320,Z3517⟩,⟨(R Z601 u5 5),Z1547,Z2623,Z3739⟩,⟨(R u1 Z808 1),(R Z1821 u44 44),Z2819,Z3901⟩⟩,⟨⟨⟨Z188,Z4031,Z188,Z188⟩,(R u70 Z1091 70),(R (R Z2063 u112 112) u120 120),Z3335⟩,⟨Z448,Z1410,(R (R Z2377 u106 106) u112 112),Z3589⟩,⟨(R u6 Z641 6),(R u32 Z1595 32),(R (R Z2694 u114 114) u120 120),Z3786⟩,⟨Z902,Z1851,(R u56 Z2869 56),Z3927⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4074,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1129 7),Z2200,Z3386⟩,⟨Z503,Z1459,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3644⟩,⟨(R u70 Z677 70),(R u50 Z1696 50),Z2733,Z3829⟩,⟨(R Z947 u81 81),(R u6 Z1909 6),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3950⟩⟩,⟨⟨⟨Z315,Z4126,Z315,Z315⟩,(R u56 (R u32 Z1172 32) 56),(R (R Z2271 u106 106) u112 112),Z3443⟩,⟨(R (R Z552 u28 28) u44 44),(R u26 Z1487 26),(R u50 Z2548 50),Z3683⟩,⟨(R u71 Z727 71),Z1758,(R u56 (R u50 Z2765 50) 56),Z3863⟩,⟨Z994,(R u70 Z1950 70),(R u126 (R (R Z3207 u122 122) u125 125) 126),Z3978⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
