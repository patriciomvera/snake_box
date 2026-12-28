import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2108574 : Store4 := (node (node (node (node (node (lf 548883) (lf 12819243183) (lf 122609976533143) (lf 3162395)) (node (lf 1946361877) (lf 11584834533905444192282) (lf 7181492323) (lf 3162443)) (node (lf 6241624093) (lf 565315) (lf 892973) (lf 3375481)) (node (lf 15503581351) (lf 7315529805) (lf 17181802684) (lf 92369177608216))) (node (node (lf 92369178460297) (lf 97318323159184) (lf 190221686366234) (lf 3522857)) (node (lf 84023517546408279781031942) (lf 499757) (lf 61029808136231) (lf 3473751)) (node (lf 14966595743) (lf 98530627489893313900199942) (lf 69826438291503) (lf 3539327)) (node (lf 8560118009301034123428) (lf 5436465227) (lf 140754602934462) (lf 128654135607336))) (node (node (lf 647185) (lf 169328817618964) (lf 999919527894007962) (lf 3473719)) (node (lf 119307280507017) (lf 69823216705583) (lf 136904835915945) (lf 3391845)) (node (lf 1368229) (lf 1477224663142137864) (lf 7449747505) (lf 11274616839)) (node (lf 129205167055019) (lf 16040845519) (lf 3449251) (lf 136351925076026))) (node (node (lf 1187977) (lf 855785096552431766) (lf 140202699612319) (lf 3547567)) (node (lf 10404368998033204142098) (lf 4228259873) (lf 131407546245347) (lf 3539307)) (node (lf 11544101029) (lf 58829979639883) (lf 3080313) (lf 12482723857)) (node (lf 12685025453) (lf 6241689621) (lf 3244303) (lf 139652607492186)))) (node (node (node (lf 303109) (lf 16040452267) (lf 999917878962077846) (lf 3490077)) (node (lf 1278101) (lf 105015911276699) (lf 1892579) (lf 3342667)) (node (lf 14832345243) (lf 1638597) (lf 1957999) (lf 3473785)) (node (lf 26940786663461) (lf 100344827939109294114947140) (lf 25636626542) (lf 117657945423896))) (node (node (lf 368657) (lf 417811) (lf 122610379350171) (lf 3260715)) (node (lf 118209782210711) (lf 103916332482716) (lf 1612345298024710182) (lf 3391835)) (node (lf 12819095703) (lf 127007486189767) (lf 131407411994799) (lf 12214255621)) (node (lf 8560118009301034107016) (lf 7449731147) (lf 17249059064) (lf 109963377180726))) (node (node (lf 1302673) (lf 1499191) (lf 6241869853) (lf 3391803)) (node (lf 7969714099905612644488) (lf 105015911309487) (lf 136355080093864) (lf 3539301)) (node (lf 1400999) (lf 119310502109321) (lf 1657385143260282928) (lf 14362001415)) (node (lf 3288703019) (lf 5436465225) (lf 3383707) (lf 126457259802696))) (node (node (lf 1543675923) (lf 136901614297241) (lf 1144036915530023070) (lf 3490115)) (node (lf 120409073885339) (lf 175925887369248) (lf 1071986469458690250) (lf 3408241)) (node (lf 56628540153895) (lf 12175328519692063703115) (lf 141303956185273) (lf 14362001425)) (node (lf 15906349229) (lf 186923151294484) (lf 3391763) (lf 136355146301546)))) (node (node (node (lf 319495) (lf 8781505959783715651750) (lf 136903762043033) (lf 3211559)) (node (lf 47830836387863) (lf 855787295844155546) (lf 7315431461) (lf 3391829)) (node (lf 1302559) (lf 56629748359235) (lf 7449960495) (lf 3219847)) (node (lf 1333091880732491784) (lf 15906480331) (lf 210015244632126) (lf 136349643374616))) (node (node (lf 1417361) (lf 12550856883) (lf 122610245066955) (lf 3391797)) (node (lf 117659959279767) (lf 4228341791) (lf 131407277777063) (lf 3375457)) (node (lf 1318945) (lf 126457663258823) (lf 140203773452463) (lf 14630469637)) (node (lf 1342104577880981547) (lf 14027448519) (lf 3219847) (lf 128655075131446))) (node (node (lf 1695903) (lf 1396146124410372118) (lf 761885) (lf 3309887)) (node (lf 7969822190145161560200) (lf 140200551866527) (lf 61030211084387) (lf 3457383)) (node (lf 1859755) (lf 7969930299079227113608) (lf 24831082546) (lf 16643981319)) (node (lf 7315267629) (lf 663629) (lf 3178765) (lf 119861129461846))) (node (node (lf 3422740499) (lf 136351858475160) (lf 23623073824) (lf 3293511)) (node (lf 1286173) (lf 5033746499) (lf 1071985919098699946) (lf 3506545)) (node (lf 10847144912193109417990) (lf 129207314800843) (lf 140754200232120) (lf 15435874321)) (node (lf 3288719399) (lf 22951944214) (lf 3227927) (lf 3288719399)))) (node (node (node (lf 79790579942186610048679940) (lf 3288703017) (lf 136354006220952) (lf 3408169)) (node (lf 47832446984211) (lf 499771) (lf 195720318058532) (lf 3539285)) (node (lf 4228112411) (lf 47834057990211) (lf 8523735119) (lf 3408255)) (node (lf 128105521160357) (lf 15906480325) (lf 141304358756543) (lf 109962437656616))) (node (node (lf 1679533) (lf 4094058517) (lf 999920078253867210) (lf 3522869)) (node (lf 1261021641035644936) (lf 8523341879) (lf 1044962122311188646) (lf 3490145)) (node (lf 270361) (lf 1477224663142154308) (lf 1144045712696787118) (lf 17046683653)) (node (lf 15772000427) (lf 14966972619) (lf 3293443) (lf 117660227125306))) (node (node (lf 139273) (lf 105015642742935) (lf 122610245099727) (lf 3440961)) (node (lf 50031738724379) (lf 1144019321196232862) (lf 109411845445267746617638954) (lf 3391851)) (node (lf 3020234789) (lf 8560262142083443753096) (lf 15168323762) (lf 11274616849)) (node (lf 90673421238059478307651620) (lf 114912791167120) (lf 3293453) (lf 139652339056726))) (node (node (lf 1677893651) (lf 34638576050203) (lf 1859683) (lf 3424585)) (node (lf 4093911069) (lf 1613893) (lf 7315742765) (lf 3473779)) (node (lf 100617059377319) (lf 5436448843) (lf 17248919741) (lf 16643981329)) (node (lf 7449468971) (lf 122610110882003) (lf 3424537) (lf 7449468971))))) (node (node (node (node (lf 1161964988953313284) (lf 16040468655) (lf 999917878962176198) (lf 3195163)) (node (lf 1946361877) (lf 105016045559963) (lf 6913024067) (lf 3195211)) (node (lf 85837127663781805736280084) (lf 5167980613) (lf 15906726093) (lf 3408249)) (node (lf 15503646887) (lf 6241755205) (lf 17181671612) (lf 100065759117336))) (node (node (lf 109961364504713) (lf 1466419) (lf 190221619118106) (lf 3162411)) (node (lf 100615985504407) (lf 499741) (lf 1612349146651181126) (lf 3490135)) (node (lf 10671579287) (lf 98531217785703672605851654) (lf 110621361574202983892762670) (lf 1187845)) (node (lf 8560081976655523119240) (lf 5436465223) (lf 1153061708313116862) (lf 136350717116456))) (node (node (lf 385055) (lf 169328146415636) (lf 1810525) (lf 3506487)) (node (lf 119309428007063) (lf 69823216705567) (lf 128108608430249) (lf 3424613)) (node (lf 1400997) (lf 119311039013063) (lf 7315529777) (lf 12214255623)) (node (lf 15772115115) (lf 8781650092566125297862) (lf 3482023) (lf 139650460008506))) (node (node (lf 1319057) (lf 855784546461073558) (lf 140202699579599) (lf 3391811)) (node (lf 10404369013426501156891) (lf 175926021685296) (lf 131407546245323) (lf 3285391)) (node (lf 1368103) (lf 58829979607107) (lf 3080313) (lf 12483436602)) (node (lf 15906250925) (lf 22817767492) (lf 3260687) (lf 128658296356966)))) (node (node (node (lf 565253) (lf 12819226791) (lf 999917328870719638) (lf 3359007)) (node (lf 1237015) (lf 105015911211163) (lf 1925347) (lf 3391821)) (node (lf 10805813397) (lf 1671365) (lf 7449960551) (lf 3506553)) (node (lf 1333091880732508196) (lf 14027432139) (lf 210015244632126) (lf 119856968712216))) (node (node (lf 630801) (lf 3959873587) (lf 121510733439179) (lf 3309867)) (node (lf 100066162573463) (lf 1564735) (lf 1612349146650951718) (lf 3440987)) (node (lf 14966579351) (lf 127008023060679) (lf 140203773485263) (lf 12482723845)) (node (lf 1400875) (lf 7449731143) (lf 3162371) (lf 117659958689846))) (node (node (lf 1433745) (lf 30239992635415) (lf 6241869901) (lf 3440955)) (node (lf 7969822190145161576596) (lf 105015911309471) (lf 128108541313192) (lf 3359079)) (node (lf 1466535) (lf 128107668971721) (lf 202317522141232) (lf 14630469639)) (node (lf 3020251173) (lf 663631) (lf 3178761) (lf 128656283091016))) (node (node (lf 1812111379) (lf 136901614182553) (lf 1144036915261587614) (lf 3162439)) (node (lf 120409073901723) (lf 4765294659) (lf 1071986469458690218) (lf 3441009)) (node (lf 56628540203047) (lf 120410416455883) (lf 136904835801273) (lf 14362484822)) (node (lf 8707709976289488486564) (lf 186923151294484) (lf 3522835) (lf 139653681234026)))) (node (node (node (lf 581639) (lf 1450033) (lf 136903761928345) (lf 3227943)) (node (lf 47832447000599) (lf 846779546229620890) (lf 195720318304324) (lf 3424597)) (node (lf 2214846491) (lf 47834058006599) (lf 8523735143) (lf 3416479)) (node (lf 101716168335525) (lf 14027432133) (lf 210015244632126) (lf 139648178307096))) (node (node (lf 1679505) (lf 1499315) (lf 122610245066907) (lf 3424565)) (node (lf 1253401) (lf 8523341883) (lf 128108608413863) (lf 3408225)) (node (lf 2214846489) (lf 126458200178887) (lf 1144045712696983758) (lf 15435874309)) (node (lf 1342130966160048171) (lf 14966989007) (lf 3227907) (lf 136351656640566))) (node (node (lf 1695919) (lf 105015777091751) (lf 14832853197) (lf 3350935)) (node (lf 1269787) (lf 140200551833775) (lf 61030076801099) (lf 3506535)) (node (lf 1017911383730471076) (lf 8560226109437932765320) (lf 1859795) (lf 17046683655)) (node (lf 4094009381) (lf 663625) (lf 3195149) (lf 126458199326806))) (node (node (lf 3422773267) (lf 136351858360472) (lf 193520221159456) (lf 3342663)) (node (lf 1946378261) (lf 6644359235) (lf 1941613) (lf 3359091)) (node (lf 11745435815) (lf 119860593524939) (lf 136904768684216) (lf 15436226662)) (node (lf 4228259887) (lf 188022327394326) (lf 3277079) (lf 4228259887)))) (node (node (node (lf 79791760533807327459983364) (lf 401453) (lf 136354006106264) (lf 3424553)) (node (lf 47832447049751) (lf 4094124077) (lf 1892455) (lf 3359063)) (node (lf 4228112407) (lf 56630151012419) (lf 8523735087) (lf 3441023)) (node (lf 101716705222793) (lf 15906611405) (lf 140203773386943) (lf 117659019165736))) (node (node (lf 112161730035856) (lf 3422855189) (lf 999920078253867162) (lf 3359031)) (node (lf 1261025489527685128) (lf 8523341871) (lf 1071984270166769830) (lf 3514795)) (node (lf 88521290514576) (lf 12101424440460528091144) (lf 1144045712428351662) (lf 139271)) (node (lf 129205167038635) (lf 16040714443) (lf 3326211) (lf 119859250413626))) (node (node (lf 270353) (lf 855785096552530086) (lf 140202699612375) (lf 3473729)) (node (lf 50031738740763) (lf 1144019320927797406) (lf 13355938164705535279146) (lf 3441003)) (node (lf 335909) (lf 1663051) (lf 2039929) (lf 11275477032)) (node (lf 12684992683) (lf 114912656949392) (lf 3326221) (lf 126458467762266))) (node (node (lf 1677893651) (lf 94902964506261946789871642) (lf 843875) (lf 3457353)) (node (lf 6241394717) (lf 4899512387) (lf 7315742797) (lf 3506547)) (node (lf 127005338443943) (lf 5167996997) (lf 17248788669) (lf 16644186232)) (node (lf 4228243495) (lf 122610110881991) (lf 3473689) (lf 4228243495))))) (node (node (node (node (lf 73733) (lf 11745452199) (lf 999917878962176150) (lf 3244315)) (node (lf 204821) (lf 103916399648923) (lf 7181459523) (lf 3244363)) (node (lf 10537361557) (lf 598085) (lf 15906726061) (lf 3424633)) (node (lf 127005875364007) (lf 7315497029) (lf 15839494332) (lf 102264782405656))) (node (node (lf 109962438246537) (lf 450611) (lf 122610379350227) (lf 3195179)) (node (lf 118208171548823) (lf 12685107373) (lf 1612349146651181094) (lf 3539287)) (node (lf 12819095707) (lf 98531217821735768159698950) (lf 140203773485287) (lf 10200743941)) (node (lf 8560118005452542083208) (lf 7449747535) (lf 140203706269886) (lf 139649252048936))) (node (node (lf 647215) (lf 1387141673934684180) (lf 761947) (lf 3522871)) (node (lf 119309428007049) (lf 69823216672799) (lf 136904835670185) (lf 3457381)) (node (lf 1466533) (lf 128107668906183) (lf 202317522370640) (lf 12482723847)) (node (lf 1053944579064430763) (lf 1712209) (lf 3514795) (lf 117661166649416))) (node (node (lf 1450129) (lf 101717107875993) (lf 140202699579551) (lf 3424579)) (node (lf 102815008792731) (lf 175926021685280) (lf 131407411962059) (lf 3342703)) (node (lf 30239724216359) (lf 12175256455500821782594) (lf 3080313) (lf 13422362641)) (node (lf 12684992677) (lf 22817767444) (lf 3293455) (lf 136354877866086)))) (node (node (node (lf 73735) (lf 16040452263) (lf 136903762043081) (lf 3440927)) (node (lf 47830433718291) (lf 855787295844221098) (lf 7315677221) (lf 3440975)) (node (lf 14832607389) (lf 1630279) (lf 8523735147) (lf 3539321)) (node (lf 1333088032240467976) (lf 13758980293) (lf 25636626494) (lf 126454038577176))) (node (node (lf 9887797121271134814212) (lf 3691405331) (lf 121510733439131) (lf 3440941)) (node (lf 117658348617879) (lf 4228341815) (lf 128108608643271) (lf 3490139)) (node (lf 14966841503) (lf 127008023109831) (lf 140203773485231) (lf 13422362629)) (node (lf 58827831877675) (lf 12322920481182758551622) (lf 3187075) (lf 119858981978166))) (node (node (lf 1695889) (lf 1396149973036711974) (lf 6241869853) (lf 3473723)) (node (lf 7969822186296669536392) (lf 140200551866551) (lf 136355079848104) (lf 3408231)) (node (lf 1859751) (lf 128107132035209) (lf 202317387923504) (lf 15435874311)) (node (lf 3288703013) (lf 5436448841) (lf 3211529) (lf 136352864600136))) (node (node (lf 3422724115) (lf 101717040758936) (lf 6241787937) (lf 3211591)) (node (lf 102265185861787) (lf 5033730115) (lf 1071986469458493610) (lf 3457393)) (node (lf 10846928735012546469894) (lf 129206509478091) (lf 140754200363224) (lf 14630469649)) (node (lf 1433647) (lf 1761367) (lf 3162391) (lf 139654620758136)))) (node (node (node (lf 1122313) (lf 3288719401) (lf 136354006221000) (lf 3309863)) (node (lf 30238650327059) (lf 855786745484361882) (lf 195720318304292) (lf 3473749)) (node (lf 4228128799) (lf 56630151028807) (lf 7449927759) (lf 3359103)) (node (lf 101716168335497) (lf 15906513101) (lf 141304358887647) (lf 100066832859176))) (node (node (lf 1417373) (lf 1532083) (lf 122610245001371) (lf 3473717)) (node (lf 18143619768341) (lf 4228309039) (lf 1071984270166999238) (lf 3440993)) (node (lf 270367) (lf 1646665) (lf 1144045712696983726) (lf 15704342533)) (node (lf 102816082665643) (lf 16040730831) (lf 3252619) (lf 139650191573046))) (node (node (lf 113261375897744) (lf 105015777091735) (lf 14832853149) (lf 3375425)) (node (lf 17044376608787) (lf 140200551833759) (lf 13355938164705535475786) (lf 3539303)) (node (lf 1351717) (lf 8560262138234951729288) (lf 1859763) (lf 10200743953)) (node (lf 7315234853) (lf 114912858317001) (lf 3244301) (lf 128657222615126))) (node (node (lf 10109040946669330530323) (lf 1531963) (lf 23622975520) (lf 3375433)) (node (lf 4093878299) (lf 6644392003) (lf 893035) (lf 3391859)) (node (lf 12282306727) (lf 128656686547147) (lf 1153058409375531192) (lf 15704342545)) (node (lf 7449485359) (lf 188022327394326) (lf 3375385) (lf 7449485359)))) (node (node (node (lf 79791760605864921497911300) (lf 401449) (lf 1794139) (lf 3457321)) (node (lf 84022336846697872777953286) (lf 4094124061) (lf 61029808365607) (lf 3408215)) (node (lf 10551816850933027127318) (lf 56630687883331) (lf 69826438324327) (lf 3473791)) (node (lf 128104984289417) (lf 8707854109071898132676) (lf 140754603065566) (lf 119858042454056))) (node (node (lf 253969) (lf 4093943829) (lf 999920078253801626) (lf 3408183)) (node (lf 1261025489527668744) (lf 8523341855) (lf 1071983720075411622) (lf 3539297)) (node (lf 88521290481808) (lf 1477220814650114056) (lf 7449976913) (lf 1187847)) (node (lf 12550791339) (lf 14966972615) (lf 3350935) (lf 126456320278586))) (node (node (lf 401425) (lf 855785096552530070) (lf 122610245099679) (lf 3506497)) (node (lf 50031738707987) (lf 4228358193) (lf 13355929156955920744490) (lf 3457387)) (node (lf 368677) (lf 43435877294147) (lf 3080313) (lf 12214255633)) (node (lf 15906218155) (lf 14698602707) (lf 3162383) (lf 128657491050586))) (node (node (lf 1946329107) (lf 11584834534455804051498) (lf 876643) (lf 3490121)) (node (lf 4093878293) (lf 5167947843) (lf 7315742765) (lf 3539315)) (node (lf 127005875314855) (lf 5436448837) (lf 15906611389) (lf 17046683665)) (node (lf 7449468967) (lf 119311441649815) (lf 3490073) (lf 7449468967))))) (node (node (node (node (lf 172037) (lf 12819226795) (lf 972895731106496662) (lf 3277083)) (node (lf 237589) (lf 103916399583387) (lf 15772475619) (lf 3260747)) (node (lf 12684861595) (lf 630853) (lf 130307833036972) (lf 3449251)) (node (lf 1384489) (lf 7315628109) (lf 2089087) (lf 109961363914776))) (node (node (lf 237585) (lf 483379) (lf 122610379350219) (lf 3244331)) (node (lf 118209782161559) (lf 12685107357) (lf 13208364209366475784230) (lf 3359067)) (node (lf 14966579355) (lf 118211393167559) (lf 131407411994831) (lf 11274616837)) (node (lf 8560118009301034123400) (lf 5302214727) (lf 17249067257) (lf 102266795671606))) (node (node (lf 9961593105864873607174) (lf 169328817504276) (lf 6241869901) (lf 3359035)) (node (lf 6789122479188201341064) (lf 96114251522628260181950494) (lf 136355080093896) (lf 3506533)) (node (lf 1859749) (lf 128106595147913) (lf 202317522370608) (lf 13422362631)) (node (lf 1417261) (lf 5436465229) (lf 3547567) (lf 119860189937736))) (node (node (lf 1712273) (lf 136901614297257) (lf 1004422578034032798) (lf 3457347)) (node (lf 120407194837147) (lf 175926021586976) (lf 131407411765419) (lf 3375473)) (node (lf 56628003282983) (lf 12175328513094859710530) (lf 141303956185305) (lf 13422960712)) (node (lf 15906218149) (lf 22817570836) (lf 3326223) (lf 139653412798566)))) (node (node (node (lf 188423) (lf 16040583343) (lf 119311441666201) (lf 3162407)) (node (lf 30238650343447) (lf 855787295844221082) (lf 6644342821) (lf 3375445)) (node (lf 8117414157133615939732) (lf 47833655337027) (lf 7449960527) (lf 3187075)) (node (lf 1333091880732508168) (lf 14832738507) (lf 210015244632126) (lf 128653061865496))) (node (node (lf 1286289) (lf 3959840787) (lf 121510733373595) (lf 3375413)) (node (lf 117659959230615) (lf 4228341807) (lf 131407277777095) (lf 3318163)) (node (lf 8191210140627843104918) (lf 117661570236615) (lf 140203773452495) (lf 14362001413)) (node (lf 58827831894059) (lf 14027448523) (lf 3195139) (lf 126456051843126))) (node (node (lf 1433759) (lf 1396149973036711958) (lf 761933) (lf 3522875)) (node (lf 7969822190145161576584) (lf 140200551866543) (lf 1925227) (lf 3424615)) (node (lf 1466539) (lf 8560262142083443769540) (lf 811059) (lf 15704342535)) (node (lf 4094042157) (lf 5436448841) (lf 3227913) (lf 139651399532616))) (node (node (lf 1812127763) (lf 136351858475176) (lf 23623073872) (lf 3227975)) (node (lf 119857371906203) (lf 6644342851) (lf 1062978719843958954) (lf 3482023)) (node (lf 10847144907794660253702) (lf 129207314784459) (lf 140754200363192) (lf 14630920282)) (node (lf 3288719403) (lf 22951944262) (lf 3211543) (lf 3288719403)))) (node (node (node (lf 40134926082057) (lf 401455) (lf 119311374549144) (lf 3375401)) (node (lf 47830836371475) (lf 1548349) (lf 195719646969892) (lf 3490133)) (node (lf 2080595991) (lf 56630687899719) (lf 7449927727) (lf 3383707)) (node (lf 128105521160359) (lf 14832738501) (lf 141304358887615) (lf 102265856147496))) (node (node (lf 1679517) (lf 4094058533) (lf 120410684874907) (lf 3506485)) (node (lf 1261025489527685140) (lf 4228309023) (lf 1071984270166999206) (lf 3473761)) (node (lf 270365) (lf 44535120453701) (lf 1076488969238724782) (lf 16643981317)) (node (lf 12550774955) (lf 13893198023) (lf 3260675) (lf 109963645616186))) (node (node (lf 1187857) (lf 101717107859607) (lf 121510666272924) (lf 3408193)) (node (lf 50029725442067) (lf 860289795624386718) (lf 13355938164705535475754) (lf 3359083)) (node (lf 3020234789) (lf 8560262142083443769480) (lf 1728691) (lf 10201735192)) (node (lf 7315365933) (lf 114912791199888) (lf 3260685) (lf 136353804124246))) (node (node (lf 1220629) (lf 34638576115755) (lf 193520221159456) (lf 3408201)) (node (lf 2214830101) (lf 11880144576919061954627) (lf 7315742797) (lf 3424627)) (node (lf 15503532199) (lf 1679437) (lf 17248919773) (lf 15704662122)) (node (lf 3154468903) (lf 188022327394326) (lf 3408153) (lf 3154468903)))) (node (node (node (lf 110512261243017) (lf 97318457409680) (lf 190221686366282) (lf 3506473)) (node (lf 84023517438318590189256710) (lf 4094124061) (lf 56631493189671) (lf 3424599)) (node (lf 12819112095) (lf 56630687948871) (lf 61030076833839) (lf 3506559)) (node (lf 6789194545579406164104) (lf 1695823) (lf 140754603065534) (lf 126455112319016))) (node (node (lf 385041) (lf 169328817618980) (lf 990912328639266970) (lf 3424567)) (node (lf 101715094462601) (lf 69823216705591) (lf 136904835915977) (lf 3375461)) (node (lf 88521156264080) (lf 1477224663142154248) (lf 7449976881) (lf 10200743943)) (node (lf 15772016811) (lf 16040714439) (lf 3416479) (lf 128655343566906))) (node (node (lf 663569) (lf 828762948696850582) (lf 140202699612367) (lf 3522881)) (node (lf 10404224882845128286226) (lf 4228358177) (lf 13355938164155175485482) (lf 3506539)) (node (lf 11611218085) (lf 58829979623499) (lf 3080313) (lf 12215001142)) (node (lf 11879686309) (lf 14631485651) (lf 3211535) (lf 136354072559706))) (node (node (lf 172051) (lf 11584834534455804051482) (lf 811075) (lf 3539273)) (node (lf 6241361941) (lf 5167947843) (lf 893005) (lf 3252619)) (node (lf 12282355879) (lf 6241787981) (lf 17181802716) (lf 17046839422)) (node (lf 7449600047) (lf 122609976631447) (lf 3522841) (lf 7449600047))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101a3f7c17d0971 0x5dc25c47f1814e 0x1bcc38b87008fe7 0x11a3fac5510abe) (w 0x1c442ef47f78bbe 0x1fe600180470b5e 0xcac20147fb82d6 0x1fbe2aa87ee8ffb)) (q (w 0x1ffe1b8845f0871 0x200628285030075 0x1724401c7010ab9 0xfbc403c69b100b) (w 0x202e38b863a9013 0x16ac406c70f0ba1 0x2046001880f805a 0x12922d5c5ab0005))) (q (q (w 0x16c42e948138a16 0x205e2ef8815805a 0xea40cc5a70b41 0x13ac27881e90722) (w 0x207615388009037 0x203a40fc4530075 0x1a3a407c00302ba 0x16bc00148218b92)) (q (w 0x16fc31882409047 0x209e410869a904b 0x93a414c1690499 0x170c362482b8126) (w 0x90a417c493105b 0x11942d2483180ee 0x1bbc368483385a2 0x1fea41bc641106b)))) (q (q (q (w 0x1c0a41cc09b0132 0x20f6360883b8e26 0x10ea41fc1b50521 0x15fa142c557050a) (w 0x9a405648418722 0x185a421c26304b6 0x21160c586cb0e2e 0x137a423c1bd0529)) (q (w 0x83c02a44df88fa 0x1b5e38b86d69093 0x212e0bb84c10971 0x213623e84f509ad) (w 0x152427c1c309e1 0x2122428c531077e 0x7bc0d84849877e 0xb9405a824e90a7))) (q (q (w 0x18bc32a863f0482 0x1c5438d85c90b82 0x11fc00140b5844a 0x210242ac5b10b5e) (w 0x11ec24a4841871e 0x2166182849690af 0x18bc42dc7170d95 0x181c371862890bb)) (q (w 0x20ee41d86308c53 0xc7c1f7485f8ac6 0x19be37f866e90c3 0x1c6a431c32b0971) (w 0x219e34f88658e0e 0x90a434c5c50cf9 0x191a435c009000e 0x1bfc309486d8b92))))) (q (q (q (q (w 0x19ec377870890df 0x21ce23d849690e3 0x1baa43ac45b0815 0x158a43bc7050e0e) (w 0x1c5c38a4879907a 0x162c43ec70110f7 0x20b431a487f8aca 0x220e38986909103)) (q (w 0x1aec31b48858cee 0x90c444c697110f 0x1b1437786949117 0x1a5a447c3e7111b) (w 0x21f42b048918b8a 0x16fc38185609127 0x18e244bc691112b 0x217c11f46398b8e))) (q (q (w 0x226e22e840a9133 0x63244ec5bf0d99 0x227e31d85c90c2e 0x2286005800707cd) (w 0x228e22c83710881 0x154431787170de5 0x18762e1861c914b 0x1c542e486e70a8d)) (q (w 0x172438a858c914f 0x22ae28c85889153 0x22b61f783ab0b11 0x18ba43ec87d0b19) (w 0x8740c848af9152 0x180a458c009000a 0xae42c646038e22 0x22d6112824c9167)))) (q (q (q (w 0xa5c2c148b78572 0x1c142af48b98886 0x22f632c88bb8b82 0x1c12300c70f0c01) (w 0x1c5c32a48bf8b82 0x1022461c63b1183 0x144c2c548c58656 0x2326432858a918f)) (q (w 0x185a465c6bb0bf9 0x1c4c36048cd9016 0x23464498588919f 0x1582469c7130c61) (w 0x23562fe85c50e16 0xe9623a83a50b11 0x1c5246bc8d30cad 0x170435a48d99042))) (q (q (w 0x1a4c46ec47711b7 0x2386105805491bf 0x91c471c8d30bed 0x240038005017a) (w 0x239e43d86b091cb 0xcac25a48e98b12 0x23b6297859c91d7 0xb3414748ef88c6)) (q (w 0x144c25248f18462 0x11ec25448f388f6 0x23de23d84a291eb 0x2443948f98a26) (w 0x223c42c48fb8016 0x23fe43d86be91fb 0x188230dc7070c35 0x1b2c47a46218b8e)))))) (q (q (q (q (q (w 0xd02480c8030b92 0x169c39c490387a6 0x241e2368340920b 0x16fc484c69107cd) (w 0x1409c80bd0bee 0x1aca485c00b000e 0xfaa486c6910e26 0x22a430b48df91be)) (q (w 0x244636288fa921f 0x244e36587170ce9 0x179a48ac54108e9 0x240a2dec0470b7a) (w 0x128a2f3c00b000a 0x1c7248bc481062e 0x144c362858b0b86 0x2466260873311f6))) (q (q (w 0x163248dc85b0d7d 0x11ba46cc8a111b2 0x24761e9869311b6 0x244248fc7170d35) (w 0x244645086950b86 0xfba490c7070d3d 0x248e2c6886790ce 0x172438a88b31209)) (q (w 0x241611282430c5e 0x2400382690e52 0x2422492c90b0e4a 0x2412484c00b000e) (w 0x632482c009000e 0x58c48c8727121e 0x1412e825f0556 0x22a20c6c08b0012)))) (q (q (q (w 0x1cac31788a98566 0x63411182310486 0x1c2b985a70e72 0x241439489250012) (w 0x236416f8474831b 0x18dc39c824707a6 0x16fc2e286b30b4e 0x1cb445089090d2e)) (q (w 0x24003818d0826 0x63639b890b0e4a 0x22c22a4c4f30a91 0x90c31885bf0c32) (w 0x9ac3948727044a 0x22c6004800704d2 0x1a442df86771205 0x15c420988a10e5a))) (q (q (w 0x1c94458800b000a 0x63639b818d1216 0xfba458c4110ae5 0x24162e488d98d36) (w 0x24262e487150b25 0x125a487c4870969 0x246634a85c30d8a 0x162a492c5c50d8d)) (q (w 0x110c23849278572 0x228444187029253 0xafc2c6492b8ac2 0x24be0b1824c925b) (w 0x97a498c30d0979 0x1bbc33d49338306 0x24de44b83e6926b 0x162249cc17504bd))))) (q (q (q (q (w 0xca425a493b8a12 0x207e22a881e927b 0x110421c845501d9 0x2f24a0c3dd127f) (w 0xe5c1854943802e 0x25164208372872f 0xc2a4a3c17d034d 0x1c3c340438d871a)) (q (w 0x163e159858e8d03 0x3741b1835f1021 0x6b4210841f01b2 0x2514215857e835b) (w 0xf7445143638ab2 0x251644683e29147 0x1d9a4a4c3050926 0x214120494b86a6))) (q (q (w 0x253e44883e4929b 0x16aa4a8c31707dd 0xbe41a945ab8b5a 0x254e1f783e7061a) (w 0x124a4aac2290b55 0x124a4abc30510f2 0x2141f24959860a 0x2576209875712b7)) (q (w 0x21624afc55d0ef5 0x1744016496182b6 0x1724379855092c7 0x1fd24b3c70112cb) (w 0x13d44ac496988fa 0x21409c80b692d7 0x25be41c875e92db 0x8fa4b8c4f510ad)))) (q (q (q (w 0x2ea4b9c2270532 0x4e423a49758272 0x25e614c82e492ef 0xb343b1897b8272) (w 0x201640286ca92fb 0x9024bfc08507cd 0xadc17340818102 0x14742c44981826a)) (q (w 0x2616112824e9307 0xc844c3c2b70136 0x1844336804702da 0x7c439e80570bbe) (w 0x90408083e49313 0xc016822900fa 0x26242d885af0ba6 0xbac1be83370746))) (q (q (w 0x129425185450a8e 0x170431d86cb0dd6 0x157438087050b92 0x18c439e872300ae) (w 0xd4a19bc1870d22 0x13420684c50666 0x1d9a2e9c06700c2 0x126c2e98631860a)) (q (w 0x73419b45d385f2 0x1c142e086eb0a8e 0x124c2e9877b0aba 0x11f427a850b0d82) (w 0x73417443378eee 0x2034307498983a6 0x894128480d805a 0x26360e682e29317))))))) (q (q (q (q (q (q (w 0x24a42c2498f83a6 0x11a494c29705be 0x264609b8817902e 0x1534174850f06fa) (w 0xc0441149938a8e 0xf2c02385df0b62 0x264c17089150a8a 0x9340ae82b51252)) (q (w 0x1cf43918057044a 0x170437586b50cb2 0x262c04c809b0e0a 0x157438085c90c76) (w 0x4722efc76b0922 0x4dc04c80d5056e 0x17840168003008e 0x16c42da85d10b5e))) (q (q (w 0x183c30886130b5a 0x7340fa850f02de 0xbec1e9854d0a8a 0x68c26187670606) (w 0x15c3b585df02c6 0x1cf4391806500c2 0x12443b9818702aa 0x1bac38085c90c16)) (q (w 0x3562ae87050b82 0x2562181c13905d1 0xd4a2d6c49108fa 0x19c03084c30656) (w 0x184438885ae8b63 0x16b43b345af8006 0x1dcc36080d50b62 0xf4c4bb40d585f2)))) (q (q (q (w 0x1c142e086b50eae 0x130c13287670aca 0x1d7c0be81a3033e 0xcc018850701aa) (w 0x5543bb806500c2 0x124a06ac3370ee6 0x1b042d6c47d09ea 0x18fa06ac0d50eee)) (q (w 0x18c22d8c24d1192 0x8942a845d1881a 0x13040d1817d0ebe 0xcdc3b980d50ef6) (w 0x1ddc23e806500c2 0x15fa06ac6f502aa 0x1c5c2fa43378b4e 0x2ec305c63b0bbf))) (q (q (w 0x56c3ad460f849e 0x124a06ac0d50c27 0x245623e84fb060e 0x13cc494c4430b09) (w 0x2656156824e9327 0x147425249978126 0x225644a80d49333 0x15124cdc3d30a99)) (q (w 0x204c3b9499d87a6 0x67c0d481630982 0x151a4cfc06500c2 0x8ac12749a18312) (w 0x240e18289029347 0x1bca4d2c50d0b11 0x2142a883e71042 0x944049876b0ba2))))) (q (q (q (q (w 0x1d7c3ab8163044a 0x1d6c133826b0346 0x11f4032806102b6 0x18f43bb856b02aa) (w 0x22543bd80d50b7e 0x1bcc4cf86128de7 0x16fc36688950ef6 0x1ddc23e815501aa)) (q (w 0x184e28e84a281ab 0x1724379c6bf0929 0x171c32f48218e2a 0x2564182888e8b8f) (w 0x267e43c84948cbf 0x16324d3c13905c9 0xdd422049a98566 0x26b627a87769357))) (q (q (w 0x1ddc4d7c47d0929 0x16224d6c9ad01aa 0x12e2410c50d1042 0x60c25e49b18306) (w 0x26d614b85849367 0x1b044dbc4f50929 0x11f42ae87030b7e 0x11f418288fc9373)) (q (w 0x26ee133825e91fb 0x23f24dec2ab0b19 0x23f63b3877701aa 0x208623e84f51041) (w 0x254a4dfc30d06a5 0x17242e0868f0d3e 0x19c03087150e36 0x23f43bb877f134a)))) (q (q (q (w 0x254e48f862e91fb 0x1940308267128d 0x110c283857e9383 0x1b142e1869507ca) (w 0xc42e1c4f5092a 0x3543bb847d0066 0x15fa47ec8fd0b4e 0x159c2e149c38886)) (q (w 0x11f4019803111fa 0x1d9a2e1c0d50eee 0xf8c18288fd92ba 0x271e1e9846e938b) (w 0x35441049c98ece 0xf8a410c77f0eee 0x8742a349cb860a 0x13b42138372939b))) (q (q (w 0x13a2213c04d0066 0x109c0a7815106c6 0xd8e026859d0afe 0xfc2213c9530481) (w 0x24c4a9c5c90d36 0xbc04449cf8d1e 0x274e40383f093a3 0xfc24eac3570ecd)) (q (w 0x225c1f249d78126 0x276e14c876293b3 0x115a4eec91f0e01 0x1096019802f084a) (w 0x3424efc0490161 0x277c13489e18112 0x277e0318061005e 0x1dac4f1c08b13a5)))))) (q (q (q (q (q (w 0x16fc2fb80b693cb 0x2141f286910272 0x1dec4ef875713cf 0x277e221808b13ca) (w 0x1acc4f2c13908e1 0x2141f286910b7e 0x18dc0ad824293d3 0xf9411286970b8a)) (q (w 0x9ac03b875f0eb6 0x27a43ab80c904d2 0x11c24f5c06300c2 0xfc434d85c90d62) (w 0x27aa4f6c0930272 0x63a4f5c9df0886 0x56c43949ef843a 0xc5c3b3835105f2))) (q (q (w 0x27c6186806700c2 0x11aa4f5c9eb0ae1 0x13402489eb0b4e 0x236e46d870493d7) (w 0x27ce09c856108e2 0x1d5c064807713b1 0x110c031806113e6 0x277e4f5877b13be)) (q (w 0x12243b9889512e1 0x1b044b8c48b0eee 0x27ae2ae87030b7e 0xc141f7882707c5) (w 0x1a444ad4827862e 0x27a43ab49f58b7e 0x1dac41387670826 0x27ac3bd84890ee6)))) (q (q (q (w 0x1c4c37a49f78ab2 0x8944b249f98d3a 0x277c22189f693f7 0x1aec3214425884a) (w 0x25724fec6a313ef 0x8c44ed49cf939e 0x18dc4eb82410ebe 0x1a5c2e485c50d36)) (q (w 0x88c4ae80850d1e 0x17163b58757082e 0xcbc25c88270ee5 0x15543b5804d0296) (w 0xc3448249db8ece 0x171420989da93ff 0x273c20b45c58ad6 0x1d7c05880c70eae))) (q (q (w 0xbc2e282330112 0x110c03180610092 0xa6413f45c58ed6 0x3843af82ad139f) (w 0xc2d985b50c0a 0x1a404d82eb010e 0xfc41f783e307ca 0x16fc323869b0d22)) (q (w 0x1c8c38087030b92 0x1d8c2b0875f0e7a 0x1dac22182350466 0x1240268467083a) (w 0x10942e2877b0446 0x1c54459442593be 0x171640185b58b92 0x1262323c48709d1))))) (q (q (q (q (w 0xf8a401c305128a 0x21624edc71f1122 0x277e0ad823f1102 0x1c6c500c7070d9d) (w 0x18fe383863e9407 0x22cc1268a058e36 0x227437a4a078572 0x22760b48551094a)) (q (w 0x11ec504c1690949 0x90a505c4c50eb6 0x1d5c0aa8a0d810a 0x5a43ad826b0346) (w 0x1dec5058a0702c6 0x19403082250abe 0x1c542e487010c5e 0x162438d85c10d9e))) (q (q (w 0x1ac44e387670a26 0x144c2c487150b92 0x283e2068572940f 0x281c2ae877b1416) (w 0x1c0436789c70ece 0x1c6c2e485c10d62 0x281e28985890e2a 0xcac25f840d06ad)) (q (w 0x1ac2505c06700c2 0x1d9c4e385b58b6a 0x281e50387731416 0x236e4e388db0ab9) (w 0x281c2e2c5c50ef5 0x1a444e54a078efe 0x271c35985bf8b7e 0x170438d85889423)))) (q (q (q (w 0xc3425185c18d9e 0x144c23d830b06a2 0xcc2068a0b0ee6 0x284e3bf806700c2) (w 0x1dcc50ac5130b11 0x8cc2ac4a178efe 0x1ddc50b84871433 0x1c042e48715134a)) (q (w 0x1d9c509877b0aba 0x110c503875f1422 0xcc017845707ba 0x1dea2e4c77f084a) (w 0x56c24b4a0791a2 0x172422d84569427 0x1096019802f084a 0x215a2e4c2f906a1))) (q (q (w 0x14242cf4a1782b6 0x151a50ec2ab1437 0x8fa50dc2ab1436 0x122c4274a1f844a) (w 0x93c1568762909f 0x14f42374a21846a 0x142c24084a29447 0x289e260875a944b)) (q (w 0x33a514c15b047d 0x1840538a2b84d2 0x144c4684a2d80c6 0x28c638b86e6945f) (w 0x153c2524a338e2a 0x12242458536946b 0x10b42ac804d0096 0x8d414780ef146f)))))))) (q (q (q (q (q (q (q (w 0x1094024802f0b4a 0xd443b34a398af6 0x28f604589849477 0x237235cc6bb0d71) (w 0x4e423b48dd8272 0x1b442514a3f87a6 0x29061f786a10dde 0x1b4447b4a43862e)) (q (w 0x1ad44e34a458dde 0x17862f08046948f 0x292612788390499 0x1ddc27a8895135d) (w 0xae44fe824e912b 0x1622525c09313ae 0x13d44d74a4d90ce 0x26b629289ac949f))) (q (q (w 0x1dcc528c31711ed 0x26b62ce8509135a 0x90244bc89707c5 0x1bb2443c697110e) (w 0x29562a58a538dde 0x12da52bc30d07dd 0x296e2608a5982ee 0x22c52ec0c90ead)) (q (w 0x144c2e088f894bf 0x162443286f694c3 0x11ec28988658aa2 0x196e529865a94c7) (w 0x115a532c8350d41 0x2da533c02f0066 0x22c4b64a69810a 0x28e43b14a6b8eae)))) (q (q (q (w 0xaac15685a11473 0x29c3af8225049e 0x18ec202808b14d6 0x1aec2fe87010e2e) (w 0x299c1ee855d0e16 0xc1419c45fd884a 0x1d9c536c3d314d7 0xc3447c87730656)) (q (w 0x1bbc368867b0806 0x299c1ee855d0e12 0x17f62fe877f084a 0x1672522ca450e11) (w 0x122450c4a6f8a4a 0x1574438833894e3 0x21c63b383d3060a 0x1c4c36089711431))) (q (q (w 0x17f41ee855d0e06 0x9c40d3497194ce 0x12a40b181690eb6 0x11ec3af806500c2) (w 0x134198840f068a 0x1b443b9830d0ab6 0x17f42ae87090dde 0x19ec5354a7392e2)) (q (w 0xcac438467b8dde 0x2882438c30d14e6 0xf74205808b0446 0x1c0438b863b0ebe) (w 0x109453389710aba 0x299c1ee88710ab2 0x1dcc243877690e3 0x21c24b8c5130a1a))))) (q (q (q (q (w 0x1c4c36088950916 0x17f62fe855d0e06 0x1daa360ca450ab9 0x198432245fd8bfa) (w 0x288638d858c90e3 0x19f2522c7070cf1 0x19ec320467d93ee 0x27de112875e8cf7)) (q (w 0x282c3b383d30cf5 0x231c3b9467b861a 0x191433087210cf6 0x1d7c04589f7049e) (w 0x10143af82b90efe 0x17f43bd83dd0806 0x1dfc2128a670ed6 0x17e638385f88c8b))) (q (q (w 0x1b2c09c85df016d 0x1dcc28e84a3010a 0x11e424587770912 0x28b43ab82330ab2) (w 0x1014045877f0c8a 0x17f43bd8403061a 0x299c3b583dd084a 0x14dc27284408bbf)) (q (w 0x15b42578555146e 0xf74026859d0806 0x169c533876b084a 0x12c2fe877b0bbe) (w 0x19ee11a85588c8b 0x15c412a82d70c8a 0x10142ef85a70b42 0xf74212804b0092)))) (q (q (q (w 0x17f43bd8a670ed6 0xce446e86788bbf 0x1d5c22183d30ba2 0x177c20687670822) (w 0x1dac2fe877b061a 0x1a5404283ea8c8b 0x35424b86c50dde 0x11e420887570ba2)) (q (w 0x1dec2ef84430916 0x2aa33cc76b0bfa 0x191420580490466 0xf7433c8559084a) (w 0x17f43bd85df0822 0x1d9a2efca670ed6 0x2143ab84131006 0x1ddc06a85c309ea))) (q (q (w 0x16222fec5df0886 0x191635186bb0e3e 0x275233cc7070d85 0x1ac41f789c7061a) (w 0x1c5438387170d3e 0x1dfc28685890e36 0x184221856d0b4e 0xc0a401c5df00ce)) (q (w 0x8c42ac48c7843a 0x17f4401877691bb 0x1b0c0ad84948bfb 0x223424946c38e0e) (w 0x11f427a89489007 0x17f425f876713ab 0x29ba2fec4430eee 0x24741f149f78b4e)))))) (q (q (q (q (q (w 0x1d9c2218a10923b 0x1c1c3494a37897e 0x1c5c34d83f294d7 0xc343ab868f0126) (w 0xd641a9841312ba 0x1d9a539c06700c2 0x8cc3af8a731422 0x110c2ac80330616)) (q (w 0x28dc2fe84870bbe 0x13bc2be829294e7 0xc344a5457d8386 0x1a7c35883ef138e) (w 0x1c6c38a87070e2e 0x210a34fc06700c2 0x16343af82ab0306 0x110c3bf869f125a))) (q (q (w 0x177c51b83ed0092 0x15f43b180330616 0x29cc2ab842b085a 0x27dc2fe8a67090e) (w 0x98a2bec5fd084a 0x16743bf45fd8462 0x28ea34fc5090a26 0x19c030830d062e)) (q (w 0x252e10e854c9087 0x169c2ce49f789e6 0x1ac44ae89c8946f 0x1c5438387170d26) (w 0x1dfc28985890e36 0x1a4e2be87730886 0x11ec251831711f9 0x23f60aa88568e2b)))) (q (q (q (w 0x1a7c22187150bbd 0x169c212857d0ee6 0x174c3ad47158d26 0x13cc2498547043a) (w 0x1d5c4d382970b02 0x11ec4d687670826 0x1bbc32b86e90d8a 0x1c5434886950e26)) (q (w 0x15f43b9869f0bbe 0x169c21285a10556 0x1a444e245d38d26 0x110c2e986cd0e26) (w 0x1a4e44283e28ba7 0x27c2362c3050672 0xf8c3ad8697124a 0x210c1ab82f9098a))) (q (q (w 0x209c3b38a41061a 0x11ec03380610a26 0x1dc0428a5e8d2f 0x1a4435083e507e6) (w 0x1b3436887130dde 0x1a7c18588430946 0xcc34b877f0b4e 0x110c23d806300c2)) (q (w 0x1dcc2e985df084a 0x210c46c457d8afa 0x225c38082f90e2e 0x24641f145d38aba) (w 0x1a7e113823e8d2f 0x144c132896f0949 0xfc404580c70992 0x18c03080570e46))))) (q (q (q (q (w 0xc7c23d849b0e7a 0x1c2437786d1063a 0x1c5603b877b0aba 0xaac1568a390b45) (w 0x1fec252824d0a12 0x99409a875f044a 0x22c03480c708e2 0x18402b87230886)) (q (w 0xc7c212873d00c6 0x109603b85df063a 0xfc22d1c2ab0b49 0x11ec24d84c9084a) (w 0x1ad438486ef0da2 0x1c5c31d87050e0e 0xf9438a877f0e02 0x157438187130d22))) (q (q (w 0x18403382f906a6 0x106420a830d112e 0x15f41f6877b0ba6 0x1dec40384430bbe) (w 0x1b8c2f944258afa 0x174e023809d0bc6 0x15f43bd84251011 0x1c4441144258bbe)) (q (w 0xc8c368c66d0c77 0x11bc03483a30e2b 0x1cf439183ef07e2 0x1a4435a869b07ca) (w 0xc0438987070e2e 0x1c0c3828701060a 0x1dec221855d112e 0x109621285df0afa)))) (q (q (q (w 0x177e2a889f907dd 0x1a46251891b0925 0x1be2382c881047d 0x1c3c2ee4807905e) (w 0x11ec23e87e28bbb 0x56c3828a169047 0xb5423285a0905f 0x201e4038550910b)) (q (w 0x8943d348d9860a 0x1bd42a84919844e 0x2496156824c8deb 0x11ec4a4495d8456) (w 0xdc01c82a89293 0x11d41d183ee8073 0x1b3e46486ce92df 0x1a6a464c4891361))) (q (q (w 0x210401d469b9182 0x230621c81e9020e 0x26b601b80350a0d 0x96a4d8c18304c5) (w 0x1c3c33549c582fa 0x2726279854c8cd7 0xa5414681071035 0x27c623d84a49037)) (q (w 0x1514365ca310d95 0x28c61ee855893f3 0x28e61098163033d 0xa3251dc45b0b49) (w 0x10342ba4a5f8386 0x14942d24a67898a 0x7c20980ce94e7 0x142418684b494eb))))))) (q (q (q (q (q (q (w 0x52c0a4828c94ef 0x416082808894f3 0x29ee26284130ae9 0x173253ec2970519) (w 0x22c1284a7f8c76 0x27f41fa4a8182c6 0x2a0e112809304a2 0x1bb637686ef0d6d)) (q (w 0x176601686af0bb1 0x932542c4870979 0x11a543c1ff03fa 0x6ec14645dd8bba) (w 0x1b6638986d89513 0x1b72319c7070c65 0xf7420146dd8dde 0x121c29384e89517))) (q (q (w 0xdc42744a8d86e2 0x2a46519858a951f 0x2712549c37109dd 0x18c09d4a958462) (w 0x87e032821e8277 0x4fa54bc1c910a5 0x18c09e413f80c6 0x8860328220827b)) (q (w 0xf6a1ebc06707ad 0x19c1ec43db80ce 0x270626089c087b3 0x72516c4111459) (w 0x1400c401d800a 0x6e002801a8033 0xc8a425c4891095 0x4c19243238026)))) (q (q (q (w 0xc860098320864b 0x5b20b8c01102e1 0x440b7416d8022 0x276007809c82df) (w 0x27a050c00f0141 0x9ac53a409f801e 0x26c611989b094eb 0x245a53dc26b14f5)) (q (w 0x169c1b149178a16 0x1fee00887fa86c7 0x1a4241cc00f1071 0x11f446c469188f6) (w 0x16ce2d980029533 0xa2dbc5b70005 0x16ec00145b98b72 0x16ee2eb802c8007))) (q (q (w 0xb22eac5d50059 0x178c023402d8bb6 0x11e2f280468baf 0x1d22edc5eb00e9) (w 0x182408140758bd2 0x476306811c8207 0xbda0ecc62d03b1 0x199417b45e38cd2)) (q (w 0x17a633182f68bcb 0xe2217bc66705ed 0x1a341d643898d16 0x17ae37c8550875b) (w 0x1542304c6f70aa1 0x1bf42a8460d8df6 0xbde37782f68aa3 0x1ab2316c6bb0d45))))) (q (q (q (q (w 0x1aec08146638d76 0x178e35d85e28207 0x193a2ffc6610bfd 0x19842ed464f8cc2) (w 0x198638b86a68bb7 0x1aa2324c7130c91 0x1c4c03a46658e26 0x17a638985e880eb)) (q (w 0x1bd21c4c7130711 0x1c1c2f246678e26 0x182638386088bcb 0x188a2f6c70f0bd9) (w 0x1c4431246238e1e 0x19a638886828c4b 0x17c22e7c6ff0b9d 0x1bfc2d945f18dfe))) (q (q (w 0x1a0e37186868b67 0x16ea2dbc6e30b6d 0x1b8c2eb45bb8dc6 0x19c635786708baf) (w 0x11a2dcc6af0b71 0x194c00140478d5e 0xb6329802c8007 0x6200ec00d0039)) (q (w 0x3400d4019801a 0x7602c801c8037 0x6a00cc0590031 0x56442b401b80b2) (w 0x1a1e46182e28ca7 0x8ac1568169049a 0x13a40ee84f08d17 0x1a8e15682e28d1b)))) (q (q (q (w 0x15ca353c2271451 0xd1426646a9897e 0x92356c4b7097a 0x4ac056402580c2) (w 0x1aee027846a8d5f 0x1e9a371c47d0925 0x142c26a46ef9166 0x1bbe4d486ee8deb)) (q (w 0xf6237bc4811331 0x60425e46f98766 0x82410681528df7 0x1bfe04983f48dfb) (w 0x1c1e1e883cb102d 0xd5a387c1c31035 0x9321d9c3b3077a 0xa6435347118456))) (q (q (w 0x158445487008d4f 0x1fdc33483668e27 0x180e30187f68e2f 0x206e15988af0d4d) (w 0x199a454c47b0fa5 0x1a12457c70308f6 0x26661b388c38b66 0x113c514c30707c5)) (q (w 0x270e27989c29537 0x2a7600983a70e29 0x89c2a886390d4d 0xc1403f8714953f) (w 0x11ec00983e307ca 0x13cc2bf471588fe 0x2a8e33387189543 0x1812552c2690add)))))) (q (q (q (q (q (w 0x2aa606f8aa78b66 0x135a555c3f1022e 0x198633086d7035a 0x199a36bc55f0fbd) (w 0x8743454aad844e 0x1dbe3b780548d17 0x11f43de85250f7d 0x104c2b84aaf88f6)) (q (w 0x2aac2104ab184d2 0x16c23a4ab38cca 0x12fc2b64ab580be 0x2ae615687b4956f) (w 0xb8a55dc3d3067d 0x3744084abd843a 0x2b061348570957f 0x1e8a561c22b1545))) (q (q (w 0x1a9a389c81b0e26 0x1fb43d28ac590be 0x13ec40a47138e26 0x2b1e27c881489f7) (w 0x2192564c3bf065d 0x93a432c4810a3a 0x171c3904acb857e 0x21422283e4959b)) (q (w 0x17ce2db85f2959f 0x271a086c10d08ad 0xf8a474c51311d2 0x1a044b14ad1921a) (w 0x2b561e987ca95a7 0x8fa56bc21d0a95 0x29c12e4ad982ae 0xf361e6846e95b7)))) (q (q (q (w 0x1fe256ec2990481 0x29c2024adf82ce 0x1e4c13487b495c3 0x205a571c3030d46) (w 0x1632572c7710e9a 0x13cc4cd42c38586 0x2ba622289ca95cf 0x256a1e6c44f0799)) (q (w 0x107a445c0851116 0x134e304866509a6 0x2052575c9350bf5 0x1c82576c451089e) (w 0x112c5144aef8c9e 0x3741d089988897 0x108420f846f060e 0x1ae41f1847f08fa))) (q (q (w 0x1c7c53586090cca 0x2666222871b0e32 0x10ea514c8010b01 0x23062c1857f1182) (w 0x1512578c15b0931 0xd02579c4ff07a2 0x7bc3014af5802e 0x904171806b01c2)) (q (w 0xacc14c827f04fa 0x192438d8633044e 0x180e39085c70e32 0xa7c57bc0870481) (w 0x4dc2384af9844e 0xf441c44afb88a2 0xc04227835d09fe 0x181430385b30b76))))) (q (q (q (q (w 0x9fc120806b01c2 0x89c15982990c06 0x18cc57c87190c92 0x4d4172435d8e36) (w 0x5741ae43898532 0x1d6420e869f0712 0xa6415987410e4e 0x1c842e3871b0c66)) (q (w 0x13aa1aec2b30b1a 0x902301c48b0372 0x2144d38afd91ae 0x151410a8706934f) (w 0x10341ac42158a8e 0x2c062098ab695ff 0x6ca581c47d0fa9 0x2ada314c0e10c52))) (q (q (w 0xc1424c4ab7881a 0x1d5c516876a960b 0x22fc3254a2d8ebe 0xbf617e83e2960f) (w 0x16cc584c07f13b1 0x1fdc4b18aed05fa 0xfaa585c5dd0bc2 0x1fdc4b18aed060e)) (q (w 0xbbc3334b0d8bba 0x1c0c4418b0a961f 0x7f40c54b0b8ac2 0x11f43f441f583ea) (w 0x16402e81909623 0x103c19584069627 0x10445604b15814e 0x1bce4b286f29583)))) (q (q (q (w 0x269a58bc88707c9 0x1c642c64b198532 0x258c57682fc9637 0x17743fb85e10b66) (w 0x272c4838942963b 0x24d40428017060a 0x18dc46588910c6a 0x250e576895a920f)) (q (w 0x18ea58fc6690fed 0x20c03d896305fa 0x17743fb8aed13b2 0x258c03e863a80f7) (w 0x27641f183070602 0x1f62ee87f715da 0x17aa17ec3ab07dd 0x1fc1f249d9906a))) (q (q (w 0xf742088ae09643 0x2c9603783f09647 0x2e631b88cb0171 0xfc2593c3c908e9) (w 0x15843a84b2980d2 0x2cb6324827e9657 0xcee1e483130675 0x2cbe08b806f01c1)) (q (w 0x1a24016873b0005 0x8ac565400386ce 0x2b2e1138b188e77 0x206113829f0101) (w 0xa7e0068abb0e8d 0xeac19c4abb8026 0x3400889ee8757 0x49e093843e9663))))))))) (q (q (q (q (q (q (q (q (w 0x10821fbc32307ed 0x6ac13e4b3381b2 0x2cde2458558966b 0x3ec23a4b398466) (w 0x25ea59dc3d3138e 0x11245994b3d8566 0x2cfe04383e49667 0x49c21c4b4188a2)) (q (w 0x2d0e2808546824f 0x18225a2c443138d 0x295c25c4b4788f6 0x2af25a4c60908f2) (w 0x10343fe4b4b8532 0x2d3632c8b3c8ffb 0x28ae05384111455 0x33a354c4130d51))) (q (q (w 0xc825a7c0a70822 0x12fc4754b518cda 0x2d5604583f096a7 0x16341ae89990f39) (w 0xacc3a08727044e 0x24d455d435d9036 0x19d24ccc3f50d42 0x17c3834b57923e)) (q (w 0x2d6e1e9879896b3 0x11c25aec069013d 0xfba5afc13701fe 0x12142d9430f861e) (w 0xf441c28544890b 0x2d5e5ab833896c3 0x14045b1c5cf0ba9 0x2d543ec4b6589fe)))) (q (q (q (w 0x4c41558b4f04c2 0x540b187b50f26 0xc0c1748ae305c6 0x195c0c8818b0d46) (w 0x18bc469861d123e 0xa640ad86a70c6a 0xce2571c7a5043a 0x2b8c3894b4f862e)) (q (w 0x4e4173471386ba 0x2d9e279858495c7 0x2da618384ff15e1 0xfca5b5c50d0b15) (w 0x2c4a5b6c013001e 0xc142d64b1382b6 0xb0428d858a96df 0x17c02e854a8583))) (q (q (w 0x2dce41685ea96e3 0x2dd638d847d0c11 0x16b447fc8ff1349 0x269428987e296ef) (w 0x22241f34b798b12 0x293e0ad8a4e9113 0x2dee27483b7065d 0x293a5bec679149d)) (q (w 0xaa25bfc635105a 0x85c1714b8183d2 0x2e16448860c9707 0x63443580b90e49) (w 0x40a05cc007000a 0xc4c5264b8781b2 0x20ec1204a4d8a32 0x2145c4c5611077))))) (q (q (q (q (w 0x1641a087649717 0x12044094b8d80be 0x2e3e11482409027 0x99c0d2407980f2) (w 0x7ec1284b9182fa 0x48c0554b93849e 0x118c29785a4972b 0x2e66166828c972f)) (q (w 0x28ce2c78a331399 0x12545cdc54f047d 0x2e7e33c8633173b 0x93c5c982b70bb9) (w 0x11f45b98a4e9727 0x2e8e46786e89743 0x14342498ba5939a 0x7dc0d84ba788fa))) (q (q (w 0x151443b855e9753 0xa3c0ed82949757 0x2096412863c975b 0x199c31e4baf849e) (w 0xc7418f87f89763 0x244e489833e9767 0x2ed61f98a650951 0x29a24d7c15d135d)) (q (w 0x49416b4a698bfe 0x275c53486a4976f 0x2042534c0930272 0x2eee1838bb98602) (w 0xcba5dec4c50ae5 0x14942cf4bbf897e 0x1834448895a9783 0x2f1647389c69787)))) (q (q (q (w 0x8745cf865905c5 0x109c4eb4bc782b6 0x8743514427810a 0x2f2623f88108d47) (w 0x18745e5c21d0315 0x2f3e1358570979b 0x22241214bd18822 0x11d25e9c15b060a)) (q (w 0x241c1214bd58d72 0x11fc2d5490782b6 0x2f66522834097af 0x31a45ec8bd05c9) (w 0x267a5edc08b0262 0xf841214bdd82b6 0x259424783e697bf 0x2f8e15c824c97c3))) (q (q (w 0x151a5f2c07f0481 0xb8a5f3c217150e 0xa8c1724be98542 0x103c2024beb826e) (w 0x40407e83e497db 0x3ec07b83e481fb 0xf8a07dc0fd05ca 0xb8a080c37d06fe)) (q (w 0xe2207cc2e701f2 0x26c1f8437f8562 0x2fbe33783228713 0x177a5f8c2ed06c9) (w 0x34c1474bf388f6 0x2fd62c684210556 0x27762b089dd07e5 0x23e162808f049d)))))) (q (q (q (q (q (w 0xb162e580850035 0x124a483c085120d 0x221c4ad4bf79542 0x254c2fa4887810a) (w 0x2fe609c8085016e 0x15ca5fdc0850179 0xab44bc4bfd8982 0x2bde1518af692f3)) (q (w 0xb6a5ffc1571021 0x11142384c01841e 0x30165b180189807 0x22f2603c1c10529) (w 0xfc2604c2a3026e 0x1fc2ed4c0b8132 0x30360bd84ba8bb7 0x2636150898d047d))) (q (q (w 0x303e18c85af02dd 0x2b62608c2cf0519 0x4042374ad98542 0x152a609caed102a) (w 0x305e10e8c1587a6 0x22ca60cc4a107dd 0x150c1744c1b8e36 0x307e18283e6983b)) (q (w 0xb8a610c22d0ccd 0x20340b64c2383e2 0x308e0fd8c22901b 0xdca612c61102d9) (w 0xb342d244318862 0x30a6100821e984f 0x30ae295845f0b49 0x258a5c8c4c11721)))) (q (q (q (w 0xaac12e4c2d88a2 0xaec15e8816985f 0x30ce10b8b589863 0x216261ac51d0b15) (w 0x2f4e0ad8bd30a9e 0x98a61bc92107e1 0x89c4174c398152 0x89c4524c3b8532)) (q (w 0x2a7e23d8a9e987b 0x86610c81590315 0x91a61fc45d0809 0x2f4a620c2a102ba) (w 0x2b2447c305111e 0x28741714bd38246 0x223a50ec21d139a 0x75c2ea4c43810a))) (q (q (w 0x8a407e84950b66 0xc0412182470a9e 0xfc2622c3e702b6 0x7d42524c478122) (w 0x74440a4c4982ce 0x2b7e56f87f70316 0x2b7a329c6531021 0x11ec5ff86531892)) (q (w 0xc741b485e28ca7 0xc0440745e390c2 0xaf42c8480f860e 0x121c29284bc95bf) (w 0x226611288989897 0x16b2626c1e1043d 0x201448b4c4f90f2 0x314e2e6801c98a3))))) (q (q (q (q (w 0x4e462080bd1286 0x15c3918c55810a 0x1dcc23d896498af 0x158438082250986) (w 0xd4c019830a98b3 0x316e0308067061a 0x23ac62ec3ef0ed5 0x247c44a84870a4a)) (q (w 0x15943818701119e 0x13cc275889498bf 0x50c2848857028e 0x20d40d184a302aa) (w 0x1c0c3848163119e 0x1dcc23d855d1202 0x1940308c5b18be 0x99462c875e98b7))) (q (q (w 0x61c19a8c570eae 0x232c38188d31106 0xfba62cc5650e16 0x86c40b4c5f85d6) (w 0x68c2b5819e98c3 0x2672631c06500c2 0x14242528a010dd6 0xaa24cec4f308f6)) (q (w 0x3196018802f059a 0x52427884310ab1 0x13451b814b0916 0x267401880330a0e) (w 0x13043b984c50ece 0x4a4056443182c6 0x26762ab825b04be 0x319e1e8844f08dd)))) (q (q (q (w 0x1525f9c22517e5 0x1a0c3034c698eae 0x24341f2468386ce 0x31b60438afb18d7) (w 0x12da637c48d1735 0x2424c4c718306 0x1d7c02a4c738016 0x31de0bd84b698eb)) (q (w 0x19e43198b9b092d 0x1ac0ff87f898f3 0x10842c683a90232 0x151a63dc665083e) (w 0x21de10e855f10ee 0x1b9263ec6630e3d 0x70c27745bd8b7a 0x31fe27a84d48dcb))) (q (q (w 0x23ca640c2670add 0x320e2af8709106a 0x321624b854f0485 0xcc1f7830b1085) (w 0x321e18583589087 0x322603380610066 0x14643fb88551425 0x1cf402b87230a36)) (q (w 0x130c3ad82f90b12 0x8cc4de82629427 0x284c1a849bd8966 0x244046875f137a) (w 0x1dcc03380610126 0x56c6424a138116 0x26f41a882f91917 0x1dc261875b00ce))))))) (q (q (q (q (q (q (w 0x26f603080630192 0x1fe2645c0771915 0x317c2c4851b0a32 0x1d7c04d80991916) (w 0x284c3ab80c9137a 0x18c03080570e46 0x1dcc261875b0e7a 0x1c0c46988cf0116)) (q (w 0x1574380891f10f6 0x247c1f88a2f1912 0x33a3fcc55d0e02 0x21452e49bd8162) (w 0x18c03083e700ee 0x157438183051106 0x274c04587f90ece 0x284e43d88aa8ff3))) (q (q (w 0x18c03080491379 0x68c54080c894bb 0x2264120815500ee 0x894032806300c2) (w 0x1c04405870311a6 0x2a8c2c64a818abe 0x9ac4d387569917 0x1d7c5e382250eb6)) (q (w 0xaac279829718ca 0xcc28384e10b3e 0x160c2b8857f0062 0x2e8c24944e18afa) (w 0x32361e983050a8a 0xc3450b891b11f1 0x1d9c26283510eb6 0x19c030830b191a)))) (q (q (q (w 0x141c243877308f2 0x1dfc4b880310066 0x15f42bf84f309c2 0x122c3bb44e18ada) (w 0x25c42c4491b89ea 0xc3447c8772991f 0x1841ac8351095a 0x1c746474c9180ce)) (q (w 0x1dfa647cc91106a 0x13846478c918b4e 0x3242647c0330616 0x323c3b38c8d12e2) (w 0x138627084791236 0xc14363889112fd 0x208428383369237 0xce418b8773090e))) (q (q (w 0x1d5c208876b07a6 0x21a401883051236 0xcc2be84e10d8e 0x21424585c2866f) (w 0x1034209876b0eae 0xcde27083370ece 0x20863bb80d5136d 0x138423c83370916)) (q (w 0x15c3918810866f 0x20f424b44e18e7a 0x58c0d1483d8aba 0x98c0cb825c9237) (w 0x161414b82e292e3 0x3524dbc4f30a7e 0x1c0c46788570916 0x323e19b877b0aba))))) (q (q (q (q (w 0x16cc34084450bc5 0x21c03f85d512c6 0x133c1f183e7070e 0x1c8c06a849103aa) (w 0x1c2c23c873d00ae 0x1c0448f87031106 0x35619b877b0aba 0xaac0e8c1d105c5)) (q (w 0x1fc2d982630baa 0xc1c180875f010e 0x35441e8899048e 0x11e439e80570e46) (w 0x171c38188d30aaa 0xcdc3bd855d0e1a 0x10942798585052e 0x2d543b5814d191e))) (q (q (w 0xc2c033806106a2 0x1574380891f0066 0xccc19b877b0ed6 0x1d9a06ac04d0936) (w 0x1c0448f80d512a2 0xcdc3bd876b0aba 0x122c285877681ab 0x157438488350946)) (q (w 0x3542a98403061a 0x20f623c83370ef6 0xc4019848b0a0d 0x324e1128af6991f) (w 0x18c03089d10191 0xaac1318270992b 0xcdc2aa813905ca 0x226264bc757052e)))) (q (q (q (w 0x5a43ad819f02aa 0x325464b825f0ebe 0x58c6478585052e 0xd4418684010952) (w 0x11e4033806500c2 0xcc18584250aaa 0x1c2441a883d01aa 0x1dec2ae870d0b8e)) (q (w 0x25fc3ab483d866e 0x1dec2ae87031106 0x131c5404c8f866e 0x29c3af815b0eb6) (w 0x13cc2c28297191e 0x21644ac8305080e 0x233c41e87670662 0x11e4026855d0e06))) (q (q (w 0x1dec24d84250aa6 0x11d206ac0d5066e 0x27ac3bd483d983a 0x35606a89eb866e) (w 0x1841ac84ad06a1 0x1dcc019830b00ce 0x255a256c9eb01aa 0x121c3bb847909ea)) (q (w 0x12b43b380d50ee6 0x2a0a06ac3370ef6 0x12d43af8163061a 0x35426089c118c6) (w 0x12b6042865e866f 0xb8a32fc21d05d1 0x7405e49579436 0xaec290858a93d7)))))) (q (q (q (q (q (w 0x247c43d88ac9437 0xb6c0a48294915b 0x2a0e04580c89503 0x318260ec1631169) (w 0x15c3918c61842e 0xbc4f04c638e7a 0x13324f0c06300c2 0x323e25e84b502fa)) (q (w 0x152a64ac0d511b9 0x172c63185dd0a36 0xce409a80190626 0x3ec23a8c670682) (w 0x1ac437386550cea 0xf4c39e80570d1e 0xc3426084b4992f 0x25441f785090ee6))) (q (q (w 0x35443d891f0b22 0x326e57685cc9933 0x1d9c1828c99192d 0x2cc1358a5d0826) (w 0x1dac0c3875f0572 0x275c4908c1a94bb 0x1dac52e87571837 0x8940474a5d8ebe)) (q (w 0xb9c1e883cb18c6 0x1ae42e38afb08ea 0x1c6c38f87210c7e 0x318e09c82b91166) (w 0x1d7a64bc18718ad 0x10444f04c6398c6 0x2974631875704d6 0x3b22e2c75f0b8a)))) (q (q (q (w 0x2786024802f0386 0x69a52ec8b30ebd 0x27320a0c1a90282 0x2a4628681a99522) (w 0x252c09a82a116b1 0x26dc07c82e705c6 0x1cf4391821d0a36 0x1c7452984250572)) (q (w 0x1d6c52e87210b8e 0x6a24dbc75f0b8a 0xb8c14b858509e6 0x26dc212875f0572) (w 0x6a62e2875b043a 0xae40d489090ca9 0x1c6a0d4c9b70ebe 0x1b3c25245c5986e))) (q (q (w 0x242615c847b02d2 0x27324dbc50112c5 0x2af252ec58509e6 0x294c2128a5d052e) (w 0x162c39085c70e3a 0x270443f877a94bb 0x29760d48a5d0eb6 0x1341ee8c030edd)) (q (w 0x1d8a025c04b0092 0x171c0258c95167a 0x162c38f87210d72 0x9241f68a2d0272) (w 0x300e43f877b0352 0x234227865318ad 0x104c3ab89e9188e 0x1c8c1f88afb1086))))) (q (q (q (q (w 0x1dcc3b3873d00ae 0x128c18f831d0ed6 0x248450086b912a2 0x29ac2fc861b0c66) (w 0x164438d871f0cf2 0x21fc3bd8c030ed6 0x23652e877308f6 0x1dac51681390095)) (q (w 0x194e0b081528097 0x27a4042844f1889 0x9a413387570eb6 0x12c1f8808b04ba) (w 0x29ac31989210d72 0x162438d871f0cf2 0x1cf402b87230ab2 0x8c4155824901aa))) (q (q (w 0x23415987630352 0xc34647404b940e 0x23606a833507de 0x2054421c5cd0035) (w 0x1d6c10e8219031e 0x12d425e84c302c6 0x2bec63383ef061a 0x187406a80570e46)) (q (w 0x1ae4380891f0e12 0x12c284855d0e16 0x2cc20c487f8ece 0xfb43fc808d10fe) (w 0x14242ae8701123e 0x2363bd81a90096 0x13aa3fcc2bd0b19 0x13cc3bb887f8386)))) (q (q (q (w 0x35442c8b0508fa 0x2f2c3ad4a07919e 0x23ac25e84c302c6 0x35450387670656) (w 0x146410c807c940f 0x12f426181630eb6 0x15c391832b11d6 0x1c0c44180d50e7a)) (q (w 0x14242ae87090c3a 0xf241d542198096 0x7540e6899a8757 0xf341d585dd12c6) (w 0x281c10c8767060a 0x1cf402b872315f6 0x24d430e8a530e06 0x157438586b90e12))) (q (q (w 0x1d8c15e804b0a12 0x2343b5877b0566 0x1574380887b0b1a 0x236025851b0ef6) (w 0x1dcc10cc5130095 0x144c3b9408d811a 0x215430881708757 0x233c30e84970316)) (q (w 0x1fc1f8869d0d42 0x56c063888f0116 0x18c030872313a2 0x1aa43b383050e7a) (w 0x1d6c10e851b0492 0x8643b989c104d2 0x5c60d4804b011a 0x31c210cc9c10755)))))))) (q (q (q (q (q (q (q (w 0x3542898773097e 0x6a4025808d0a12 0x1d5c621875a8793 0x5c61e4876702e2) (w 0x23402582190351 0x17fc5fd417182e2 0x5c451681390cfe 0xf260d48249011a)) (q (w 0xc141e483d315e9 0x3545a98767002e 0x28b43b5804b0a12 0x6a4124808d02e2) (w 0x8643ad804b0756 0x12e0d4804b011a 0x1daa046c89f04a1 0x12f4186832b0dfe))) (q (q (w 0x247c4dc87770a4a 0x12c3bf85650e02 0x169c2b6417181aa 0x11f4333869c8353) (w 0x1494186877707e6 0x12fc3b584b70972 0x354025877f1416 0x62427a85468433)) (q (w 0x1424292875b0eee 0xcac25c84bd0986 0x294c48f83f10ed6 0x5c42b287090e02) (w 0x1dfc0b182190ef6 0xd620b8c0d50096 0x2084249818985f2 0xfcc27a869d119e)))) (q (q (q (w 0x12e4292830d0eee 0x282c25f876b096e 0x12c3bf806700c2 0xfcc3b5421981aa) (w 0x313a1d5c30d0656 0x14943bb88950b92 0x247c1d583c9897a 0x15943818701119e)) (q (w 0x5c42a782190ef6 0x3540b1806700c2 0x26820b8c04b0efe 0x1c2427a89b914a6) (w 0x14942b2875b0eee 0x12f43bd84c30a12 0x1dac1958a0b0972 0x1dfc06a81630126))) (q (q (w 0x1baa0b8c1710096 0x1ddc27a854716fa 0x12dc10e85090a4a 0x1dfc4e084bf0eb6) (w 0xf2210cc0d50096 0x12c3bf806700c2 0xaac4be43c981aa 0xeac119808b04c6)) (q (w 0x233c48f85c70792 0x158438187010e1a 0x12c3bf82190ef6 0x5c60b181710ebe) (w 0x25aa10cc5af02d9 0x13d42a286eb0cf2 0x1ddc1e4c3d308fa 0x5c43b385090a4a))))) (q (q (q (q (w 0x1dea2d7c04b0efe 0xcfc2b08017144e 0xc3425b8a45117e 0x58c06a85af097a) (w 0x5e0b8876707a6 0x12c3bf84f306c5 0x148e2de852286c7 0xf4c00b86b512ed)) (q (w 0x10ea00bc1710ece 0x2f54385417193c2 0xf4c09c85af8aca 0x64c19b876a8b7b) (w 0x167425b84b507f6 0x15bc2bf85070a4a 0xc401985a70ada 0x1094025877f01aa))) (q (q (w 0x1dec621875b0982 0x21e452741938b7a 0x1dac2e18c86866f 0x1840198a0b097e) (w 0x22540c443fb80ce 0x13d438188cf0926 0xcdc3ad84c30ac2 0x1ddc23e83fb0ef6)) (q (w 0x64c3b3806700c2 0x10646434189810a 0x19c030803311d6 0x1144270433781aa) (w 0xc040e7822907ca 0x32141238a0d0316 0x220c469861d16d2 0x15843818709119e)))) (q (q (q (w 0xcdc261875b02b6 0x1d9c00b80b30ab6 0x62429280850326 0x18ba0e7c04b0efe) (w 0x2141218337920a 0x1b243108bca87f7 0x56c1fd854f092a 0x282c3b58363002e)) (q (w 0x1dec25f84b5061a 0x3540c98767039e 0x12c3bf81890a4a 0x9444fe83aa86c7) (w 0x27043af8093044a 0x1dac25a83630eb6 0x73c3bd8a0b097e 0x1dfc06a81890a4a))) (q (q (w 0x64c3b380170096 0x6261868c5c802f 0x27aa0c9c04d0661 0x250c03d85cd0266) (w 0x1c8c50b885702ba 0x232c441873d00ae 0x157438180850e16 0x5c203dc0170ee6)) (q (w 0x13a41b9845b07ba 0xcd403d84f309d6 0x142c3bb81890326 0x12a425181fd0a2a) (w 0x3540268033061a 0x12c3bf842508f6 0x1c0448f8709106a 0xce00b87730aba)))))) (q (q (q (q (q (w 0xe341a98c970991 0x13cc27a877709d2 0x156c06a806700c2 0x232c38188d31106) (w 0xcd400b855d0e16 0x4cc50b8c568267 0x1c2c4658883066a 0x157438188d30066)) (q (w 0x1d9a019c0170ee6 0x220c0428033183e 0x91a019c55d0e06 0x26d4042897f0922) (w 0x1c0c4698883084a 0x7c403d41338aba 0x25642a285470796 0x20d44f88a5308f6))) (q (q (w 0x5c3b9855d0e12 0x1ec279813280f7 0x67a019c0330a12 0x194030856f0862) (w 0x2ed418b876680f7 0x1dac199809306a6 0x58c0cb856d0ba2 0x11ec0338061009a)) (q (w 0x1d7c17c80170ee6 0x68c2628630809b 0x132033c06500c2 0x55403d806704ce) (w 0x285c42b84930eb6 0x1dcc23d804b0efe 0x169c2bf84f3002e 0x1dfc21280330ef6)))) (q (q (q (w 0x169c4af40178096 0x20b4384804b0efe 0x8944a64033802e 0x1ec133875f009b) (w 0xcc025877f02aa 0x19e00b86c90c72 0x1d6a03dc085048d 0x18e403d815b00ce)) (q (w 0x10942bf8583052e 0x1c242ae877b0d92 0x5e0198017105a 0x4d4019c2b705c9) (w 0x6403f8a7e80cf 0x2bc460f847f00f7 0x5c39e872312b2 0xab44d14133860a))) (q (q (w 0x6260ba825a82e3 0x2f220c9cbe10485 0xf8424c849302ba 0x1cf402b8723089e) (w 0x220c1f1419780fe 0x22641508810839f 0x73c1838301101e 0x15c391807f032e)) (q (w 0x64c0cbc8cf0e7a 0xd8e1ee887483fb 0x1dfc3bd8c5918b5 0x240c3b343ab8096) (w 0x20542e680190756 0x64c0cb84ff0a02 0x1c0400b80570e46 0x61c38489351106))))) (q (q (q (q (w 0x234c57b824904de 0x8943bd855d0e06 0x4cc5b28018832f 0x1c8c18283d30682) (w 0x220c467801700ae 0x4ce38489350e06 0x16cc18dc31b0945 0x3240458b930a2a)) (q (w 0x17544b1807700fe 0x1c8c27f85010326 0x1cf4031806100ae 0x20d444180170eae) (w 0x2bdc380880b0e12 0x1dec2ae870311a6 0x1dcc0fe847b044a 0x4cc3b38c890986))) (q (q (w 0x9bc0c38af7032e 0x234c4418701044a 0x9243bd855d0e06 0x29c1f8876a8327) (w 0x58c131808b032f 0x1d6c0ad821d0316 0x1d7c1328231059a 0x187400b87570326)) (q (w 0x1574380891f0e12 0x64e3bd804b0efe 0x1d5c13286a70eb5 0x1c1c4fb41fd802e) (w 0xa6c14e89810b0a 0x1a8c10e8165052e 0x294c39e80570e46 0x1d7c38685c70e12)))) (q (q (q (w 0xeac099876687f7 0x90409b80770192 0xfec3ad829912f2 0xab4126824f0116) (w 0x1d8c0fe875f0456 0x1d5c03180610326 0x1c0c4698425002e 0x1c342e387011016)) (q (w 0x25ca099c77b0aba 0x58c0cf819382aa 0x184156822b049a 0x202c38188d300ca) (w 0x1dec099855d0e02 0x22c41880c683fb 0x5c3ab8063049e 0x1c04405870311a6))) (q (q (w 0x67c0aa877b0aba 0xeae03080650266 0x50c44c823514f9 0x55411283ab0556) (w 0x1dec0328061033e 0x1960fe87630266 0xb7438389c90b09 0x310412082970546)) (q (w 0x94404580c700ee 0x18402b8723044a 0x5c3ab873d00c6 0x294c38188d3084a) (w 0x1574380880b0e12 0x1940b1877b0266 0x58c45a82b7056a 0x1574380880b00ca))))))) (q (q (q (q (q (q (w 0xff405840578ef6 0x31c0688525097a 0x58c0b480770ee6 0x293c0c582430eee) (w 0x184024822502b6 0x5c3ab80d500c6 0x187438188d3119e 0x924099855d0e12)) (q (w 0x15c3ad821d0ef6 0x1d7a02bc04b0efe 0x31c0458057032e 0x1dec2ae8701123e) (w 0x4cc031806113a2 0x324202bc0170eae 0xaa2032c0570096 0x160c018802f046a))) (q (q (w 0x15f4025877f0b4e 0x1942bf402f80ae 0xc602b857d09e6 0x10c40588c6504b5) (w 0x15c42b780c70822 0x18c030804904d6 0xbc2c180170eae 0x1dfc02b857d0afe)) (q (w 0x1bac50e40178096 0x1d6c0ad8b9f0cb2 0x160c14b8031002e 0x15c025877f0afa) (w 0x1dfc02b85a713a2 0xb3412d40178096 0x239c237402f8462 0x12609a89908063)))) (q (q (q (w 0xc5c19c89050ce9 0x15e2ff86988097 0x1f92030c01711c1 0x152031c7a302fa) (w 0x2f4c1314065802e 0x24f403240d5851e 0x65e1db83308267 0x1b920fec2311731)) (q (w 0x122437d43ab8916 0x1096240861287f7 0x31fa218c2f11539 0x1ccc572449988fa) (w 0x15f60098bb289c3 0x2ffa2dec009101d 0x2c9455545c38012 0x14cc02985348b93))) (q (q (w 0x13f627e89ae8a67 0x2e9a213c225084d 0x2db42e4453589ea 0x174610680648b93) (w 0x222a309c01f034d 0x4a4424463182b6 0x1bee10081a68dcb 0xd541ab83930615)) (q (w 0x1c1e412882a8dff 0x4e4415860b016d 0x182e1128093010a 0x2542391c20f0a6d) (w 0xc5c18283d316ae 0x1d5e296859e8e7b 0x1d6e231852b0b39 0x13c23abc2d30ead))))) (q (q (q (q (w 0x21c4524475f8356 0x177c2a8831f063a 0x178404c85b28ec7 0xad415b876787e2) (w 0x1d8c18f831d0d3a 0x89423d8bf30cce 0x42c00f80cc856f 0x96a3b5c13b027a)) (q (w 0x2764512477382f2 0x1dee1808a488eef 0xe2e1d7838b07ad 0x1f221d7c47b0925) (w 0x4a416b477f94da 0x20860ad8796901f 0x1a42412c38f06e9 0xfba418c305062e))) (q (q (w 0x147448448759242 0x199c38c859290f3 0x225620681968b27 0x2d6244fc1ab09ad) (w 0x66c01048bf826a 0x8ac4b3419b802e 0x6ac0f545638ac6 0x106600f841891c3)) (q (w 0x258c2ee822517cd 0x24f6457855c9207 0x250e09681250875 0x16924afc12301d9) (w 0x130c431496b8a62 0x25de26084b690c7 0x29224bec3b706e5 0x86c5a14991855a)))) (q (q (q (w 0x144c36788f29343 0x62c16e823e8d9f 0x202c3108639049a 0x56c24b86bf0d92) (w 0x257a16ec16908f6 0xd8c21c89a38212 0xeec4d7c3dd0882 0x12e437284b6936b)) (q (w 0x10f2372c01704be 0xa0c01d881f06de 0x270600b82a7054a 0x100c205840f0155) (w 0x5c40084ea9393 0xd3c209802093a3 0x276600b84bf06a6 0x5c22f846100a9))) (q (q (w 0x27861328ada80ab 0x12ea4f5c2270fe9 0x75c11f49f78652 0x20724fec15d10ae) (w 0x5c400481d802e 0xee00b803a9003 0x8a424c0171091 0x5c0104023802e)) (q (w 0x214600b88508043 0x1c3a40fc017103d 0x5c460470f802e 0x5e00b8a289183) (w 0x2e4a0e8c1d703a1 0xd7c40b4a07812a 0xa9c152803a86bf 0x157c583827c9417)))))) (q (q (q (q (q (w 0x12044f54a1d8566 0x28a6298859e944f 0x25ca516c4810fe9 0x130c197485f90be) (w 0x7760ee858094bb 0x12e20dfc1bf00c9 0x229253ec4b71592 0x8745714a7f88f6)) (q (w 0x14742e086f6953b 0x17064c08b588a3b 0x11ba0e2c1db0389 0x76e222830515a2) (w 0xa5c14c88f10f79 0x2aae0ba899c8def 0x82544c2a51511 0x8fa564c26904ce))) (q (q (w 0x13c2568c2e311ae 0x2b962a98ae38292 0x10e4074836f0075 0x5f412f4b078876) (w 0x52c0a281a29687 0x14bc298806496a7 0xec61d8832e96af 0x87a5b2c4c30975)) (q (w 0x2df60d381a503be 0x2d6244fc89f0519 0xb544d840838106 0x83c0324b938152) (w 0x2e9e1e0812d1733 0x30e2337c66f0ba9 0x2a45ab4bb385aa 0xb54051826097a7)))) (q (q (q (w 0x27de29789f697ab 0x27da5f0c44513d1 0x9945ea49f78986 0x2fce0bc826297ab) (w 0xfea5ffcb4b0f79 0x8cc0c282630802 0x293c27a8ba49807 0x30de24484bc983f)) (q (w 0x2d9261cc38d06a5 0x36455f4b658656 0x22fe45f82e681b3 0x301255fc651058d) (w 0x1dda602c1370272 0x20144f847778902 0xce4434860c900b 0x11f44034339862e))) (q (q (w 0x1fec1264c4789ea 0x3166153803a98af 0x15fa62dc5ad0fa9 0x12242ac4c5d8b52) (w 0xb7611282dc98c7 0x1e32632c45f0879 0x1292638c7bd12f6 0x42c0444c7f8902)) (q (w 0x1e7a066c0cd019e 0x52c2ac410b97fe 0x1f02643c4bd17ff 0xb4c0324c898e26) (w 0x10f2648c2d5191f 0x13aa64ac12d024a 0x19264bc20f040e 0x32761678c9985a2))))) (q (q (q (w 0x1f0264fc10712bd 0xb5a650c7bf189e 0x89c4e74ca380a6 0x242e4858724939f) (w 0xc5c240850b1481 0x1fac3e787d90fce 0x1f04113827e994b 0x32a628987bc994f)) (q (w 0x102c20184111729 0x30d65018c349957 0x1f0c2af82271075 0x42409280ec9077) (w 0x11e425e8822995b 0x32c64af8440995f 0x6e4032848b1525 0x32ce107859c9527))) (q (q (w 0xf8c24082271709 0x32d63e087e90fca 0x1f0a65bc9e90f25 0x4a40324cb98e26) (w 0x32f622d8a8a9977 0x251444b85ad0fd1 0x81c10081ea997f 0x144c28687e29983)) (q (w 0x331615987be9987 0x1632663c31d07dd 0x6e42774cc5998a 0x6fc2754cc98916) (w 0xae43d34ccb8916 0x199b 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2150128559605563465812070193315844),(11,140753260478620),(12,145138219417609),(13,145140366901257),(14,145140367032329),(16,11275534473),(17,13423018121),(18,13423149193),(22,15089778950057228369924),(23,1148520721666203814),(24,25703448656),(25,1441184869798641695),(28,13758865594),(29,13691617436),(35,14942214005766452543494),(36,193141617416390632146481496068),(37,463918595744276548),(38,169328817659929),(42,140202699612334),(43,2793753),(48,113262516822174),(49,9150409311109021220904),(50,13825851550),(51,175925887426591),(58,15384809751750262292499),(60,169328817414163),(61,19948751871265214679793668),(62,6896318870306825787283518563336196),(64,169328750338073),(65,200560190634605772989733584900),(70,16624574878776999966588936),(71,11437553313092523515929),(78,10256632915856673923090),(79,10256777031044749778962),(80,10256777044239291965458),(90,1724912746170343449),(92,83570937184261),(102,972878684850667656),(106,529895767727392498004994080920),(108,1845887460767726323996291728719876),(124,175926021586973),(125,186938452066333),(126,22817513501),(128,22817677389),(129,129660688624812113319378964),(130,1269909),(133,11806952137354264756286),(134,121510666272957),(142,15495544262687186960406),(147,990912328639266975),(153,71939646596776409353797790),(157,10805821596),(158,10805821592),(159,10805805208),(160,1044936280432255112),(182,1324087980348211239),(183,1324114368627277863),(184,170428262178838),(196,855785096552530089),(198,8053252101),(201,20670881851),(203,126457461932231),(205,101716705083529),(212,140204444549336),(214,7017978669840536462358482102829060),(223,129206442090654),(226,1053946229137195179),(231,27985150020),(232,175929175818285),(236,126941195826498353548836900),(237,6107562057),(238,140750106239147),(250,1333126515751460900),(254,1148521271623344298),(266,61146719138570880019747796696910839812),(268,163424407381515613988601249796),(271,11879694508),(272,11879678120),(322,8191345281054270775475),(335,180333329301511),(347,3800421122589392420868),(352,210015244214319),(353,210015244214303),(354,213310087798793),(366,56629412683817),(379,15680173856103229587523),(382,188023938146383),(385,175925887369241),(391,188022327418947),(397,13208364209366475857987),(400,12027664488512367419458),(401,12027736546106405347394),(402,12027736550504854511682),(411,20737351750),(412,31133455808772301266649138),(413,12101455968956655894536),(430,11275329595),(431,145655974592827369775372087065332959723524),(433,1148538315932745878),(447,21475319839),(452,188022327271455),(453,1712331),(454,1663173),(459,1810629),(466,1720568580225490976),(469,129758144315579),(470,15495760461860801429574),(471,195720318345284),(472,117661771563207),(473,8560293671679284551816),(484,7382851657),(486,23622950985),(491,14027440332),(492,14027440328),(493,14027423944),(507,846849518089026347398855147542),(509,130857387475119),(524,9150562459340311437449),(530,1612358492768493638),(531,47832782790681),(536,3763473600595984793604),(549,22817759309),(578,14647196734112546209796),(588,199018987479114),(598,59380205166617),(617,127254827598955583088844850),(623,1630363545428901930),(624,569483248557709473859642834972),(637,118780983649254736360767492),(638,23891632173),(654,69826169856038),(657,2555858464789129534723152861593606),(665,139654017663206),(666,69826169569321),(676,1657454962382864432),(680,28991832114),(689,66527030632503),(702,255041944849009795357267329028),(711,210015244632123),(713,572017632392757298),(721,140203706269759),(725,1751936540138848260),(726,23891632196),(727,8120827936),(728,4685968424769788723238),(729,1787965337157812228),(730,23690469431),(731,1805979735667294212),(732,1823994134176776196),(733,14794631044877875544068),(734,2545817330752501710854),(735,27985150025),(736,6490571636079399881589655332765700),(737,188186834760201105790816354310),(738,25703407638),(739,3547457),(740,103366367607789083022286852),(743,3252489),(744,131405465313438),(745,1582161660512826952449269436645382),(746,14610163604140780027908),(747,14794640053176776130566),(748,14942204997467551956996),(749,1950086128187129875),(750,14351918195407746891782),(751,53881908805682),(752,14610172612439680614406),(753,583981372826607852083553026912561415094339),(754,15532599903513553174595),(755,22012305413),(756,15385025950923876761667),(757,28454961202),(758,3186967),(760,3252503),(761,1256540581128093700),(764,3449113),(766,855786745819873430),(767,3547417),(768,3186971),(769,130857723322541),(772,28253634610),(773,47832917008409),(774,28723396658),(775,18740379571072435491094536),(777,70125113957525223174881433),(781,3449129),(782,3481897),(784,3547433),(785,3186987),(786,3219755),(788,2150158261098418866105890958958610),(790,3514711),(792,50580890656793),(793,3449141),(796,3547445),(797,1769950938648330244),(799,3449143),(802,23019380846),(803,1071986469458731210),(804,3416379),(807,3547451),(809,8338730056619799150758),(813,3023169),(815,175925887311904),(816,562164749229097570219611947317471586861060),(817,3514715),(818,3416411),(819,27985199154),(820,3219787),(821,3187015),(823,12064512921968861904900),(824,3318087),(828,3449189),(829,15168323771),(830,2695479),(832,3187019),(833,10441334570166161858626),(835,170978219360304),(837,463903750927867945),(838,1071985919098699949),(840,495455339551440964),(841,22079569988),(843,53882244333604),(845,2810177),(847,169328817692708),(849,1441184870067265577),(851,20670013481),(852,1121523314298650777),(854,74962182506741867878875302),(855,122609909039255),(860,3514721),(861,1144036915261587631),(864,66527836299334),(865,231454446207017),(866,50582904184902),(869,3023207),(871,69825901084710),(872,1472713363241877508),(875,206724830806106),(876,3416427),(878,3481963),(881,195720318378052),(882,574474002033287802400930152614),(886,3023201),(887,210019204644991),(889,59380204978212),(890,13355929156956256485450),(891,9408875406121816080445),(892,14966989000),(893,70124745022643199228035208),(894,1076484567702298788),(895,1044953874296258696),(898,196266852499492),(899,26296424243129542101901332),(903,8781708649255744790706),(904,1396149973305188390),(905,17047027771),(906,12544231877068374728708),(907,2150128559605563465813169839144966),(913,1076488969238724799),(925,1396185707433091094),(926,6912925769),(939,1153061708111470767),(941,1153061708111732943),(943,1071985919098699819),(945,2089330851720246208809240014929924),(947,56826261582579266695856629688150573060),(949,65289410679062857648423062),(951,981897980142665818),(953,7010591510958326538409),(955,58830784872498),(957,421967250557172200506530028280550434848772),(959,1477307135037325382),(1015,8560329690579088072873),(1016,7969961829224420925593),(1017,1044962122311188649),(1018,8120975410),(1019,14462598659850004201478),(1020,25636626463),(1021,2089281327771555914135819929124868),(1022,9187519002281500098761),(1023,9408897944465281007823),(1024,15906726044),(1025,187473981096004),(1026,66527836299302),(1027,59380205125682),(1028,8120885318),(1029,3383607),(1030,1541596841306040192501829603557380),(1031,860289795624386711),(1032,188186834870841032338734891012),(1033,196819762864166),(1034,14499483139698522718212),(1035,1582216129875072045039775274549252),(1036,140204444467390),(1037,8523309097),(1038,130307900022971),(1039,14832853164),(1040,102265856147493),(1041,15705358435),(1042,128657693196491),(1043,56631023558729),(1044,11437445230550093021225),(1045,11437373172956055093273),(1046,3481957),(1047,486445388631785513),(1048,495455339551580233),(1049,1148548761293119647),(1050,3481959),(1051,2941239),(1052,2089303614319446410256819423412228),(1053,9371783728252496347156),(1054,1585442998010216480),(1055,7010609527555657932954),(1056,17181548747),(1057,215509111078921),(1058,1616818657256849444),(1059,855786745484402842),(1060,131404995747998),(1061,136904701427881),(1062,199018987479082),(1063,130857655943355),(1064,1148549312122773662),(1065,1342104578082308139),(1066,1769969080590188548),(1067,195720318345252),(1068,195719647010852),(1069,3383655),(1070,2941237),(1071,8120655908),(1072,188023401275471),(1073,8523413693780588830886),(1074,69826169856050),(1075,25703407686),(1076,3514697),(1077,20669939717),(1078,3383611),(1079,3252519),(1080,3547447),(1081,195719982514212),(1082,28253544518),(1083,66527836340265),(1084,572015983460802601),(1085,3383679),(1086,25301082174),(1087,1071986469458690235),(1088,2924853),(1089,3416405),(1090,1153061706769293471),(1091,50581561819161),(1092,20737196052),(1093,50580890615833),(1094,2924885),(1095,4899282964),(1096,3514709),(1097,3137657),(1098,9187514495933093601479),(1099,8120926276),(1100,66524480462884),(1101,8080642293666678038678),(1102,4058747620857481674793),(1103,7342702750563246543845719276347490),(1104,2785285),(1105,1058466323385409690),(1106,20737441842),(1107,210563859578928),(1108,126458199302230),(1109,25636626511),(1110,227057674674255),(1111,25300885554),(1112,1121523864993988761),(1113,25636626487),(1114,170428463505446),(1115,170432825581606),(1116,17180631101),(1117,3448953),(1118,66524614721568),(1119,6490571638195020065915256388501508),(1120,1153043565163274450),(1121,1490727761751359492),(1122,8523395679932774949014),(1123,175925887311897),(1124,127558852591799),(1125,3514649),(1126,2548009),(1127,3416421),(1128,8523817070),(1129,3416373),(1130,2302073),(1131,2629941),(1132,59380205166642),(1133,8120926281),(1134,124258908332215),(1135,414375150746861588),(1136,8707709976289488437291),(1137,2531609),(1138,32987496521733),(1139,3137889),(1140,69825901330505),(1141,8781695141208057897161),(1142,1153061707843354831),(1143,1153061707843297487),(1144,1148521271623344282),(1145,196821105041446),(1146,196819494158374),(1147,196819964190790),(1148,196821105041478),(1149,23891599365),(1150,195724143591527),(1151,23958904939),(1152,66527366266918),(1153,4103759084610776780966226186021081914384891908),(1154,27716673606),(1155,40135530192921),(1156,572017632728244265),(1157,1245189),(1158,2892117),(1159,1071985919501590726),(1160,843781),(1161,1616836251590639624),(1162,23891632205),(1163,1612347497383649353),(1164,12483739699),(1165,8560081976655388672039),(1166,6174613572),(1167,3383639),(1168,3449175),(1169,69824827408446),(1170,1396148323769270310),(1171,210015244632119),(1172,15839232093),(1173,991237),(1174,210015244214327),(1175,1396207697866973234),(1176,1071983720075149383),(1177,1040432681274720406),(1178,3481929),(1179,8120729620),(1180,828762948696875158),(1181,25637544063),(1182,8121016370),(1183,8191340772507713487006),(1184,8191340775256492556446),(1185,990912328639176863),(1186,23958618180),(1187,70126220762173494508462216),(1188,59380540866633),(1189,202317387923497),(1190,169328817618969),(1191,28790456340),(1192,188023401275465),(1193,27716673558),(1194,1751936542353440772),(1195,111232982473814757773639728),(1196,195720318304329),(1197,22817767449),(1198,170428262178854),(1199,102265051635863),(1200,195719647010857),(1201,14315015698961427202052),(1202,27716763698),(1203,25300844594),(1204,8121049138),(1205,1148544913472209071),(1206,18790686742),(1207,1585455091161882656),(1208,8597038522895112151190),(1209,20670013476),(1210,153933305790472),(1211,9187550532427431878822),(1212,175925820317728),(1213,175926021677081),(1214,119860459299015),(1215,22817570841),(1216,175925551824927),(1217,210015244607591),(1218,170428463505430),(1219,170430141227039),(1220,175924880646176),(1221,170427993604118),(1222,1441321209710395437),(1223,175926021562405),(1224,421967250557172199599724983105136296509444),(1225,12617359453),(1226,1396148323769270294),(1227,11437373171306787651609),(1228,900767758927708167),(1229,202317387866160),(1230,7896156824236415303832),(1231,66527702040612),(1232,24696963117),(1233,121508518387863),(1234,25636626539),(1235,34088887402521),(1236,25636626491),(1237,70730351788228314702381210),(1238,15906717853),(1239,77077212341207866380173498),(1240,127006345191574),(1241,1071983720075411639),(1242,631421661544606689548570247354),(1243,14315164335341316472836),(1244,8121049124),(1245,9187302805307043135638),(1246,534854781291855223646099546248),(1247,8560226109437798056007),(1248,8670969634170108092603),(1249,17180762205),(1250,8523251547150365376681),(1251,23623073865),(1252,67103316034430050258829470),(1253,22817767497),(1254,202317522370601),(1255,172627486793754),(1256,1071985919098437788),(1257,8120885270),(1258,7181402185),(1259,188022327271449),(1260,75264155603631956639121576),(1261,25703448644),(1262,66526292525078),(1263,441392899683663913),(1264,7932955736241568293017),(1265,10134429783),(1266,23623073817),(1267,6174220310),(1268,753689),(1269,8120975419),(1270,50583373799449),(1271,162730472685576),(1272,196819964190758),(1273,8120926233),(1274,27985149977),(1275,9408879922918737649830),(1276,197369720045648),(1277,27716763703),(1278,1603450799047196717),(1279,27717591127),(1280,3449191),(1281,3137895),(1282,3137847),(1283,7890624882220939580216320238682118),(1284,13208364209366475661353),(1285,13691756731),(1286,169328146415641),(1287,1121523864994128056),(1288,753737),(1289,27717001295),(1290,25636626535),(1291,195720318345257),(1292,15168323767),(1293,210015244574767),(1294,4686017963266446606378),(1295,169328817659940),(1296,28186763326),(1297,193521496465500),(1298,196819762864198),(1299,66527634972731),(1300,1153061707843092655),(1301,9187446923243293974664),(1302,66527634972722),(1303,8523817063),(1304,124259512541362),(1305,572017633063821353),(1306,1612349146650796070),(1307,140204444598494),(1308,6789163017631221293095),(1309,1148548761561784510),(1310,170434436251703),(1311,193520221102105),(1312,495452590436966470),(1313,495452590436966473),(1314,3449161),(1315,28186476617),(1316,421967250557172199599835663569578553819140),(1317,572004985123258393),(1318,69824827482185),(1319,23891632169),(1320,1612349146651091017),(1321,3481969),(1322,233653603532848),(1323,22952861783),(1324,1071984270166999209),(1325,1121527164602957993),(1326,8597223187524143866025),(1327,1058450378654703794),(1328,8523669574),(1329,8523669554),(1330,2941271),(1331,9445854480257496055977),(1332,5838921753),(1333,3449173),(1334,22012305478),(1335,1153061708111864030),(1336,15503868087),(1337,1148547113099706558),(1338,9187383865151929393302),(1339,1044962122310475847),(1340,104466222637223),(1341,1153058407294771353),(1342,8560329705974331408550),(1343,20737482802),(1344,628930063954456742795341447322),(1345,7969714099905478328343),(1346,1071985919434211494),(1347,1396176911071592495),(1348,1058450378587521197),(1349,999919528296767686),(1350,1062978720179642575),(1351,8781713157805590667471),(1352,572016533485109289),(1353,8707921669111542030494),(1354,8523251548799699968169),(1355,163831125254187),(1356,59380809146418),(1357,2785357),(1358,175926021529625),(1359,6912696361),(1360,17181671533),(1361,25703497778),(1362,1153058409375260825),(1363,1274554979637575684),(1364,163425615716985368466472091652),(1365,7896156824236415328408),(1366,27985199163),(1367,1148549309102055482),(1368,1153058407294886041),(1369,567647814387152177130150909221282089320452),(1370,2883601),(1371,1153058409308414153),(1372,1144014369366466619),(1373,22013345799),(1374,175926021685289),(1375,122106156644342787438133278),(1376,1153058408234410137),(1377,210563053871159),(1378,8120655913),(1379,118780983649272328546811908),(1380,136901614297225),(1381,4161232921),(1382,3137857),(1383,22817759257),(1384,279256165601640484),(1385,12212086874558538317828),(1386,128656283091025),(1387,202317522141225),(1388,169328146489385),(1389,7932955736791659724953),(1390,169328750510100),(1391,210015244632095),(1392,8191327264458147291289),(1393,1071985919098699943),(1394,1071985918092066983),(1395,202326044909616),(1396,22817759305),(1397,2695449),(1398,1769965783800217604),(1399,3137851),(1400,195720318058537),(1401,24696963149),(1402,12101424440460393652249),(1403,20669939741),(1404,20670013469),(1405,2883613),(1406,176475643199508),(1407,75264192528649149941842056),(1408,1153058409308299417),(1409,128657222557782),(1410,195720318099492),(1411,71032583247640519694049452),(1412,8120926227),(1413,2454364694592251014790606676344836),(1414,56493771962711792333906370367485689860),(1415,229252805451826),(1416,136355146301539),(1417,19864559633),(1418,8523364151435908800665),(1419,50581561819156),(1420,34088820293657),(1421,27918327870),(1422,56493771962711792333906369267974062084),(1423,12212095882857438904326),(1424,22817767443),(1425,9187478468235586101401),(1426,188022327042067),(1427,193519348686880),(1428,188022326992915),(1429,25234964487),(1430,15384863813639971684378),(1431,1270064574820999191),(1432,19864559623),(1433,190221618995229),(1434,11585325427914766245938),(1435,15772303538),(1436,15772303543),(1437,23622918173),(1438,175930383753241),(1439,22817767453),(1440,2785309),(1441,8523224525002509721750),(1442,23624130633),(1443,28253675570),(1444,127252061132348256254877746),(1445,175926021677097),(1446,230905965142041),(1447,12101528030949210136644),(1448,14462634706242028232770),(1449,1044933531653185672),(1450,22952468567),(1451,140203773452446),(1452,24482445145825900224364548),(1453,109962437730344),(1454,10256777031044749778965),(1455,23622557717),(1456,202317522116677),(1457,9777116656828877504516),(1458,8781690628810659405990),(1459,14765490285),(1460,23891386409),(1461,210015244607550),(1462,22951944199),(1463,23891632201),(1464,24696963089),(1465,23958667314),(1466,25703571506),(1467,8523702340),(1468,210022426263679),(1469,71939794188743398412320967),(1470,8560118008201522495624),(1471,20737515561),(1472,130304812990620),(1473,175926021685295),(1474,22884925490),(1475,1062180362358285082164988190740),(1476,66524480421908),(1477,66524480421913),(1478,180333329285137),(1479,169328817373203),(1480,9187518980837935972488),(1481,1148544913002389663),(1482,100065961246871),(1483,1148544913002586302),(1484,131405465510046),(1485,169331434946596),(1486,1603450799382822948),(1487,231454445895716),(1488,7181058089),(1489,3023205),(1490,196270208417833),(1491,16040845503),(1492,1342104577746755623),(1493,66527836340304),(1494,855786745484386458),(1495,2287666511357552017428),(1496,20871659570),(1497,9408807852129016660127),(1498,3800470679781103681558),(1499,860289795624386715),(1500,188187741565205743310615920644),(1501,20855593827941525949038596),(1502,1121515067961442473),(1503,9187528014428490023111),(1504,1153061708111863998),(1505,53882244186137),(1506,25703448649),(1507,59377789141033),(1508,245135098992517561557031370756),(1509,162730472685604),(1510,233648972677156),(1511,1153058408301404313),(1512,1153058408234295449),(1513,9408915964910835785879),(1514,9408663729243554046105),(1515,1751954682080706564),(1516,1896059428487593992),(1517,6789090951241090211863),(1518,66527702040617),(1519,1387159817151725604),(1520,745497),(1521,1396185707164614694),(1522,169328817618963),(1523,13578199813512034140207),(1524,175926021586989),(1525,21475344413),(1526,8191322758109136625814),(1527,14647174204573161676866),(1528,12175256455500821782597),(1529,7010587004609718722710),(1530,945890769034245238156711133275),(1531,1603422219597004868),(1532,5838675990),(1533,153933775577096),(1534,1121523315305283753),(1535,15168323751),(1536,1144045709810909342),(1537,71939609667253416863654063),(1538,22971214066318568870453252),(1539,8670825501388973662362),(1540,8120680477),(1541,188022327271443),(1542,8781695141206178521257),(1543,16949421711509181412519286739407257604),(1544,9408686257138100986026),(1545,118789949816213272380178436),(1546,202317522083888),(1547,202317522083881),(1548,1540292102368976935),(1549,69824827285529),(1550,170435509993527),(1551,7382851625),(1552,229254751510547),(1553,175925887361063),(1554,1765440743830519847),(1555,1148548761762881719),(1556,12819243180),(1557,1148547112294277310),(1558,14315092277748352286724),(1559,828762948696719423),(1560,2576059161281805723769204740505604),(1561,24482555826290342481674244),(1562,1616862092395864126),(1563,130857387475110),(1564,8560226110537645736072),(1565,59380540596265),(1566,20737441851),(1567,8080646800015889784982),(1568,20669898772),(1569,4899282969),(1570,7221379711216800929596384078774276),(1571,7181205554),(1572,108209781791925588034134052),(1573,1148547113099509926),(1574,12685025454),(1575,8121049156),(1576,544994385696841801),(1577,215509111209993),(1578,841892324332669875820286836740),(1579,421967250374600801396843684066801486004228),(1580,112162871140524),(1581,1603410124566347844),(1582,139654621659356),(1583,188022327386179),(1584,193141617527008043445176549380),(1585,15503868082),(1586,9408830389920309264538),(1587,2883661),(1588,927837191354384408),(1589,23690182676),(1590,753693),(1591,169332106354748),(1592,11806952137353191014462),(1593,23891640325),(1594,927841590474686518),(1595,8781695141208057569449),(1596,231451761541156),(1597,567654461237064956950974956052653791035396),(1598,3137883),(1599,1612349146919657510),(1600,1153058409375260841),(1601,69827109380134),(1602,1603450796698271764),(1603,1071983720075509958),(1604,1144050657277575288),(1605,69825565540402),(1606,60480388087881),(1607,1148531167496429726),(1608,140201558532279),(1609,20669980701),(1610,990912328102305951),(1611,1062978719843868847),(1612,1148531167496462510),(1613,1193505031496794116),(1614,140201558532283),(1615,103916332343447),(1616,1117021362931138618),(1617,932350138709885086),(1618,9371999958215457046654),(1619,94909827262544455701856282),(1620,1035930177400332346),(1621,75263823593768775060996251),(1622,121508854186139),(1623,1071985367463542883),(1624,67103463608383188885536919),(1625,1153061707239121071),(1626,74962034928263681832353860),(1627,139648178307164),(1628,139650460352638),(1629,113262516879511),(1630,1148538315999994054),(1631,136355146072132),(1632,8707723493685574607012),(1633,128658296529007),(1634,1720503712999268458),(1635,188023401275459),(1636,129758144315565),(1637,1071986469458526366),(1638,837769594772381754)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108574,get4 s2108574 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108574 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12f2667c64904f5 0x2b2668c53102f6 0x5e412d826304ca 0x13c29d4cd380ca) (w 0x335e0af815299ab 0x33663de892d0f5d 0x2642be4cdb8a26 0xfec0324cdd82d6)) (q (w 0x24dc07f889699bf 0x3386042893681ff 0x98a671c5570df9 0x1eba672c55702fe) (w 0x1eac1e987a9169e 0x39c01d4b4f8f52 0x339e27381b9087a 0x1e7a674c65f0f35))) (q (q (w 0x21b433a4ceb8cbe 0x3394032486d84f6 0x33b61bf87f699cb 0x10f266dccdb0b11) (w 0x1ef2677c12b0246 0xf7444d4cf18566 0x2ae655c87c29137 0x1efa378c8690de1)) (q (w 0x257c21d435d86ba 0x33d61de833099e7 0x257267bc2b30f6d 0x144c2c7495d82d2) (w 0x10fc09380ec99f3 0xab43d74cfb8aae 0x33fe353879e99fb 0x1ec43f1868b0f41)))) (q (q (q (w 0x1e9434587b49a03 0x1e52681c7c30fce 0x144c4844d059696 0x1aee02986ba9a0f) (w 0x307a684ccef0159 0x1c4c1ae87970a1a 0x1ef416e87a686bb 0xae43d94d0b8f2e)) (q (w 0x1f5443c87aa9a1b 0xa5243cc7d30f36 0x197c3d04d0f8386 0x344615c87ae8cbf) (w 0x2e82242c4850bc1 0x293c3ca4d13844a 0xf0425e4d15844a 0x14344534d17877a))) (q (q (w 0x56c44c48a7934a 0x22663f487a10f62 0x1ec268cc0eb0529 0x6640a94d1b8572) (w 0x84268ec17504b6 0x8d4687417382e6 0x347e14384ee9a1f 0x1ec252fc23514bd)) (q (w 0x8944034d2189ea 0x349645987b09a47 0x349e3f189510fa9 0x23fe3f488ff0dc5) (w 0x1e32694c96d0f1d 0x349c3e54d2b92da 0x1fa427a88fe9a4f 0x11f42868c8c91ff))))) (q (q (q (q (w 0x310c3c74d2d89ea 0x14e2697c7cb0f42 0x9a46844d318782 0x20fe152883e9a13) (w 0x32e2699c1350fed 0x295435b4d3586ba 0xf8a52ac3d3043a 0x10b45d64b85970a)) (q (w 0xacc55c4d378aae 0x305660a87ce9a73 0x102a378c6f115e9 0x155c14a4af5832e) (w 0x84407580649a77 0x19269ec235052a 0x1fb269fc2cb0592 0x330c2c54d0d9a1a))) (q (q (w 0x16242898d109a83 0x21741204d438b1a 0x102c1a2840490bb 0x351624184a2868b) (w 0x1fea6a3c6dd0e39 0x273c4ca811700de 0x2b542a24d498456 0x35361e987ce9a97)) (q (w 0x353e04382a3048d 0x12a2583c81f160d 0xea6a8c0130022 0xe1c2494d538376) (w 0x59c29089f0870f 0xa340748d528a43 0x2a2462c4d53851e 0xe8c2514c599aa6)))) (q (q (q (w 0x16c02e82e69aa7 0x355e00d81909aab 0x1c3e24582350e1d 0x57e0af81b903d5) (w 0x1c0443d8cf10b19 0xc5c19f41b98aba 0x7ae02f80590ed2 0x273a0c4c2330311)) (q (w 0xb8a19fc43b01a6 0x338400c4d598532 0x16c02e82e89ab7 0x199c31e824c9abb) (w 0x3586076843c9abf 0x25926b1c35b0879 0x220450f4d65844e 0x8d41494d67892e))) (q (q (w 0x22ee45d87ec9ad3 0x205a67cccf90f09 0x70c0a94d6b95ee 0x234666188d09adb) (w 0x12626b7c5a90b05 0x79400b4d718db2 0x35ce2d4881f08aa 0x6ac14c82271439)) (q (w 0x142428989d10f7a 0x163c49387a6943b 0x16a422a80169aeb 0x1ef423c89ea9aef) (w 0x320a4f5c513143a 0x163c3de4a1d82c6 0x67c44989eb143a 0x27ac6ba4a1d803e)))))) (q (q (q (q (q (w 0x9942af870110f6 0x35dc15281e1143a 0x132440f84551ae6 0x11ec4cf49eb898e) (w 0x287442f87bc943b 0x27ac6b7485f82aa 0x1c0443d8d74943b 0x320e28982650abe)) (q (w 0x7960f281e1033d 0x27ae2d489eb0afd 0x151c4798c831471 0x7c3848a53106a) (w 0x132442f855d0a26 0x13cc40e81b9098e 0x160a0dcca1d13d6 0x16a42c0880108aa))) (q (q (w 0x282c229857e90bf 0x2876551858e93d7 0x11ec3e08a39844e 0x20744f54c838a26) (w 0x1f9442f85a91906 0x217e46881b98372 0x8a442b8afb0b79 0x1c7c43286790d72)) (q (w 0x13d447f8b790e36 0x1d443bc87e50fd2 0x16420dcc1b910be 0x38c49081190e36) (w 0x26403a860707e2 0x215c0ae85bd0b76 0x89423d8a39119e 0x23f40cf485f860e)))) (q (q (q (w 0x1c6c0b182130cf2 0x13d45bc851d114e 0x114c505858091fb 0x1e3422189f291ff) (w 0x28340e98b0a93e7 0xb0404088ab1716 0x3172040c2270586 0xb060dc8a2f13e6)) (q (w 0xb0e40f850511a1 0x217a4f9c81d1add 0x16cc190816d00fe 0x175417586730c2a) (w 0x7c41e5802d0bb2 0x354447c88f302ba 0x2dc42a3854516c2 0x20d447d8857075e))) (q (q (w 0x1c0c38488cf14a6 0x3c42ae851308f6 0x13cc0c3841d1002 0x132426383350582) (w 0x27cc3de485f91a2 0x1ccc3a687710102 0x1c0c469870110f6 0x6e4161878d0abe)) (q (w 0x1f8a040c85f0582 0x1c0443d8081134a 0x320a040c85f0abe 0x1f942d4858113d6) (w 0x16f424942c18102 0x20742c142c390ae 0x2346400845510bf 0xb0a4f5c5a91906))))) (q (q (q (q (w 0x27ac16042c388f6 0x16f2160c0810fca 0xc824f5c07908a2 0x2bb462946d18da2) (w 0x86c2fc89f5017a 0x260c453871b0e32 0x13d43bc8737010a 0x1fa43f281870272)) (q (w 0x2040dc87910582 0x20626484c7066a 0x2be44b985bd07c5 0x110c47f8b090f86) (w 0x234c44187530efa 0x6e62bf85610e06 0x20ec160c07f0b79 0xebc07887c30532))) (q (q (w 0x13cc40088d1133e 0x158438188cf0372 0x1f9c23d87530efa 0x1ed44c387d88373) (w 0x67c1a88265081e 0x1f462a8793003e 0x1ce43be8335030e 0x84c10b830d0ea6)) (q (w 0x202c4658547144a 0x220c4698a53106a 0x5740b183c50796 0x1c0438582f902aa) (w 0x20145d587030e12 0x142c2b08c4f133e 0x16a40dc87eb09ea 0x11ec3f684c70992)))) (q (q (q (w 0x16aa03ec0810fce 0x7c42a340818bc6 0x20d4529851713e2 0x178e22d859c8373) (w 0x2bd241dc2cf0e1d 0x4a40928441068a 0x25443db49f388b6 0x1d92517c7bd0f72)) (q (w 0x1eca0f5c77103d6 0x21843bd4c5392ba 0x1de43a88737196a 0x8ac333869d0c7a) (w 0x1f9423d87d70f82 0x314e62987e48ef7 0x26ae1a2895f1355 0x33e08f8129019d))) (q (q (w 0x1924c8c22b1321 0xf744f98849136a 0xc7441c4c5d841e 0x317662e85a09907) (w 0x85265ac3710d19 0x1d0c3ae87b10a16 0x120437a42158f2a 0x32f61938cbc8deb)) (q (w 0x10f24dac3bf1369 0x2a3a6b7c4e301ce 0x31443df4a8f8a56 0x31463de87b70f72) (w 0x35ce028804f0a6d 0x2c2a6bacad70f41 0x1d742de4d77842e 0x2c846048bb89af3))))))) (q (q (q (q (q (q (w 0x1d143b088971536 0x23825dcc8830e56 0x35640aa827d0426 0x238611389730532) (w 0x15dc2bd81c71772 0x19244698443103e 0x1ffc0324bb98556 0x169416982d51772)) (q (w 0x1c342e387030b3a 0x1ef25dcc07d0aba 0xaac4704c09927a 0x35ee2ce85a50af6) (w 0x3024156893d0f5d 0x207c2828d7a927b 0x2464604893d067e 0x1c0c32488d31772))) (q (q (w 0x1f42ae870d0b8e 0x207c215868c867f 0x2a3c0df468d8aa6 0x1d7c13d41bf89d6) (w 0x1dc08780d3086e 0xa641728b890262 0x8a43fa475f8aa6 0x1d8423d82c3151f)) (q (w 0x1d7a5dcc7450f7a 0x171c38182270c92 0x2ee43afc55d0e1a 0x13cc400857901e2) (w 0xaac2a982d5037e 0x1a342ae8703119e 0xe1e1c18386837f 0x161427582971669)))) (q (q (q (w 0x20042bc875e966b 0x6fc48c8c09166a 0x1c0c32482ab0aa6 0x16742d2868d0aba) (w 0x1e0a0dfc07d067e 0x32c44b8433f92b6 0x1d7e50c855509ca 0x286603e859708aa)) (q (w 0x157c3818aaf0ccd 0x24f44704b359232 0x234c32485c7166a 0x24642af87030e1a) (w 0x1f40df857b1432 0x168250cc81f0a0a 0x44c3144b359922 0x18a617182e503de))) (q (q (w 0x2e240358bb981e6 0x24f413f827d1963 0x171c59a89191812 0xa5c381870d0c92) (w 0x107450c80170aba 0x1f40df852b099e 0x286640f81c708aa 0x1924604893d04fd)) (q (w 0xa5c119855f0e06 0x138c2ac85850446 0x10ec21c80d309ca 0x3322272c1bf1432) (w 0x10ae40f842b0a0a 0x315448c8bd50f09 0x1944f8866702c6 0x1cac3de8761155e))))) (q (q (q (q (w 0x234c4418509030e 0x1946738d1c9433 0x15fc2c285970072 0x160a557c52d0a56) (w 0x39c0838cd30b2e 0x2abc40084e3087a 0x72c65845978a56 0x24f413e8b9b04fe)) (q (w 0x133c20e82970cce 0x171c381864911a6 0x72e48c855d0e1a 0x72c2c28d6f1001) (w 0xcd450c859700ca 0x1c0c2ab8553098e 0x1c2c4658709106a 0x13941ee842b0aba))) (q (q (w 0x1f40df852b0a5a 0xc0410c41bf8992 0x6e40e788051612 0x158427a87030e12) (w 0x1d143de87bf0a16 0x142c24c41cb8e56 0x1c342e38d588433 0x201616a85a489cb)) (q (w 0x328a49ec2d30b49 0x142c3e94a1980a2 0x2bb40dc8c24955f 0x72c27a84fd1026) (w 0x1cac3de87610f7e 0x1c2441a8703119e 0x126469441cb8aba 0x26ae4da89aa966b)))) (q (q (q (w 0x208c1248d650395 0x72e2ae8701030e 0x208c0e589190ccd 0x13240df855d0e06) (w 0x1efc48b87b8837f 0x1e3a0e5c7bd0f6e 0x20ac3c74b9b8272 0x25b43c2482b8faa)) (q (w 0x328e4e68796984b 0x32c63de87bf0a16 0xb0a647cc8f0b49 0x14143014b7396e6) (w 0x20146474cc9903e 0xc7417b864c991f 0x251416142f784f6 0x1824325827e8c9b))) (q (q (w 0x34c3f2847b0532 0x323c3d982ad0456 0x33243ff843b0f82 0x67a664c1bf00fa) (w 0x13c457282650286 0xdc465a8a19043e 0xbda572c55300a6 0x2eba17bc5b301c2)) (q (w 0xbda5d7c09900fe 0x258c30085b30602 0xec08880f10baa 0x332c01c81ab06b6) (w 0x161427584e90c06 0x1074279850109fe 0x3c45b942f788f6 0x180c01c803b0c03)))))) (q (q (q (q (q (w 0x2dce5d7847b0b0a 0xbdc5b986011001 0x2b9464787b3175e 0xa645658791003e) (w 0x1de43a88737044e 0x1a342a9847b0f82 0x169415583dd0fae 0x6fc3f2807d1992)) (q (w 0xb0217bc4c70992 0x2b961f28601810e 0x359435f868f10ae 0x1de43a88443197e) (w 0x2dce3f484f508f6 0x273c37a80d31ac5 0x15442f5864f0dba 0x168c5b98cb5844e))) (q (q (w 0x1f943e0847b00fa 0x6fc17b87e909ea 0x33261568aca85ef 0x29405487910f66) (w 0x131c0df87c1068a 0x19416a875e9a3b 0x1d7e22a852d0a56 0x19524b8c23312e1)) (q (w 0xb8c4f88d6390b6 0x2ee26b7c21702d6 0x19644e7827d175e 0x18241568b170c96) (w 0x1074221875f0f66 0x89c28084cf08f6 0x13243eb87c10532 0x14ac0328d1d0fca)))) (q (q (q (w 0x6fc17b807d0a5a 0xab432589ce9773 0x48c4b887b30c12 0x2ee421d894301a6) (w 0x11ec26487c1044e 0x14b429580650fca 0x2ee60df82f700fa 0x16cc4698af90ba9)) (q (w 0x128c18083070d9a 0x35bc5d7857d0d22 0xec3d981c7055a 0x39c091836f12e2) (w 0x1cdc21d84391286 0x142423d87790ea2 0x14b429580650222 0x240a073c299044e))) (q (q (w 0xc1c3d98af910c2 0x1d7c316863910e2 0x18342a888070dd6 0x39c40f81c70c12) (w 0x1cdc1138d1d0fae 0x13243e087790ea2 0x19408887e508f6 0xbdc03e852d0a56)) (q (w 0x339a073cbb9037e 0x13cc0a985850072 0x22d40aa82c302c6 0x234c4388a1f15f2) (w 0x128c36686d5119e 0xab46b78baf0afa 0x89c14c85970f66 0x1f043bc87510e6e))))) (q (q (q (q (w 0x194088850908f6 0x10ac3eb852d0a56 0x39c2a9855707ba 0xbdc26487e500fa) (w 0x279c3c840e7837e 0xd14264c08b014e 0x2fc459088c28ebf 0x183437a831f1122)) (q (w 0x1b6c18083070eee 0x1d7c3eb8609197e 0x11ec26387510e6e 0x110c3f484f50fca) (w 0x1dea3afc227083a 0x1d7c3d989ab055a 0x110c03e82f7098e 0x1f04073845508a6))) (q (q (w 0x2be45ac407d837e 0x15140e689cf0562 0x193c37488570a8e 0x1b640f686790c66) (w 0x1bd429b86db0dc2 0x10e4069835b0776 0x1d4439b807d0876 0x13d417b85090fca)) (q (w 0x6fc07387c10fd2 0x335c0e281dc80fb 0x2dcc3e041c582ea 0x7765768b20839b) (w 0xc7c2be87f709fa 0xabc15886bf0d1e 0x89c65a8d650eee 0x73417bc4f508f6)))) (q (q (q (w 0x1fa403e83dd0fae 0x1de43a8873701ce 0x1f60df87c10fca 0x39e21c89a30881) (w 0x16742d089b50e45 0x100c0cb80e6837f 0x1920e6c3dd080a 0x1b2c504464f8a56)) (q (w 0xc143e746cb939a 0x27cc3ad8b988ebf 0x159c2d081bf0b3a 0x244c251477b839a) (w 0x330c28587ea9187 0x167450c87229227 0x14466a49718b42 0xc9c1ba80e69347))) (q (q (w 0x279e1ee8b369357 0x10ec21c81971955 0x1dec03e49f387ba 0xc5c530477b87ba) (w 0x2dce1568d4894c3 0x16743ab82d50c9d 0x1a1c45a464f8b42 0x2e6603f8bc88d0f)) (q (w 0x20425dcc21d15a1 0x1ae41f8807115f6 0x1c7c18e89210c12 0x144c2c78a410e36) (w 0x1ed4394875d0e86 0x110c5114bc988f6 0x20d435c85851412 0x1a2c3208643052e)))))))) (q (q (q (q (q (q (q (w 0x140427f8bc912ba 0x1eaa511c4f308f6 0x288e51187d91a0e 0x144c2c7847b1585) (w 0x28ca561c7a50f2a 0x17044a54a338a26 0x294c0dc86590b83 0xa6c14e86410c7e)) (q (w 0x1d4c3da8d0312ba 0x288c519821d0e72 0x341c3d3429d9586 0xa7614e87c30f2e) (w 0x27324aec4f51521 0x114c6794a2389ea 0x358201bc375006e 0x545ed4a33992a))) (q (q (w 0x2a461f8847500ee 0x2c8456f809d07e1 0x185c441887b123e 0x17c400d81910c32) (w 0x71c18385d50b9e 0x207c34b89e918da 0x14045cf4ac38886 0x16242d9871b0baa)) (q (w 0x14046184bc98452 0x20be5e4882f15a2 0x11ec34b8c6d060e 0x20ba5e4c21d0a26) (w 0x144c5e48451089e 0x2e8c50b482f843a 0xa5c2c284f31946 0xc7418f8ac3105e)))) (q (q (q (w 0x2084289821d1482 0x1d843dc87450f2e 0x11ec3898cb90e56 0x2b0e38987bc905f) (w 0x122c01b4bc9905e 0x100c1db82331462 0xf741a2840d01ce 0x1f426583351792)) (q (w 0x28e43db43458492 0x30c6556871897b7 0xf4c0258a390f71 0x11ec2898bdb060a) (w 0xc141e983388097 0x1f0c3ec87cf044e 0xd02651c47b0096 0x248435c83e71522))) (q (q (w 0x1c7c3c68a6b148a 0x33c44d48acb0e36 0x1f4c3e4830507a6 0x99c65187bd0fce) (w 0x2a4603e8345098a 0x1c741f5808519f1 0x23cc36688351106 0x13cc2c081e502c6)) (q (w 0x144c23d8305191a 0x33dc565878683cb 0x8c0f283eb8f6e 0x21409c88de83cb) (w 0x33561828cb587a6 0x2b2a66bc7cf0f26 0x1ef4673c78d19e2 0x79666b81e519e7))))) (q (q (q (q (w 0x159c4608443103e 0x2a441ee8b23039a 0x1f41a28267098a 0xd1414e8ac2868b) (w 0x261c6378902853b 0xa6454d80fb131a 0x18fc3048a530b8e 0x1c743908a6b0c66)) (q (w 0xafc4968a4d0e36 0x1f9c3d787d30f92 0x1ef4399874d0ee2 0x1f414e84c51946) (w 0x1e4a14ec3451232 0xafe3e787a5120e 0x1e5c3d38d071585 0xd1465c89038e26))) (q (q (w 0x159c20881e4920f 0x734221881f0ad6 0xa7448384c513e6 0x152a0f2c34500fa) (w 0xf4c10e89050dce 0x1ee43cb87b7062e 0xa7665c85130e26 0x16842bf89ad1465)) (q (w 0x31c20b43458b4e 0x2ab436649058ae2 0x11044ce8163094a 0x307c3ea4907995a) (w 0x89c4d3499d8f36 0x208c62e89070f1a 0xaac39183bb068a 0x132c558864f0b42)))) (q (q (q (w 0x79451b85090b4e 0x307c3df49f380fa 0x1bdc4f94a338f2e 0x31742848a33120e) (w 0xeec1a28cad1046 0x132c558864f0e46 0x1f42d385a1146e 0x15ac1a846f783ca)) (q (w 0xed41a283970dee 0x8432787230776 0x168416a8ab11092 0x1f451b85a70996) (w 0x56c56846f783ca 0x15f45204907843a 0x28ce6b7847b13e7 0x1d643ca879b175e))) (q (q (w 0x33fa548c9070e4e 0x42e08588d791ae 0x2ee2548c9191522 0xa5c54887971042) (w 0xaac2848455002e 0xb5c08889711232 0x28dc62e85a1041e 0x1f40f285a70dee)) (q (w 0x15fc271843c9523 0x2a445dcc5a7146e 0x28dc10782d7024a 0x169c37b89710b42) (w 0x2e1237bc07d03ca 0x20045494a91860a 0x2a4e40f8455041e 0x11042a985570389)))))) (q (q (q (q (q (w 0x2a4c39183bb195a 0xb5451b820f103e 0x71603e85a70b42 0xe40f485970a0d) (w 0x15fc2c185530aae 0x169c51b81c51182 0x71603e84c50ef6 0x1ea45d78d6f13e5)) (q (w 0x11ec413872d0eca 0xc5431c8d6a8b2f 0x13fc3628d6f0d32 0xc1464683d307c6) (w 0x1da43a487c50f56 0x71c23d85970e5e 0x24d41a046c5852e 0x9ac4828695002a))) (q (q (w 0xf4c3c6807707c6 0x1f243058b17060a 0xa5c36287af0fa6 0x110c22a881f002e) (w 0x44408f81251772 0x24644b882d7101e 0x1bdc262877b038a 0x168410782ab0a12)) (q (w 0x1f40f28a370b4e 0x1ee4565878880fb 0x79623d8a90838b 0x1e4a362c9e90f09) (w 0x9ac2b946f79596 0x26a2407c4110ef7 0x104c2b949f39862 0x4a457a84409527)))) (q (q (q (w 0xf742068065024a 0x30c60dc864095eb 0x1e0a4cbc22b132d 0x28642d24c5d855a) (w 0x32b64c387f698df 0xba43fb821b15d9 0x247c35c865712de 0xabc317863711a6)) (q (w 0x2b2c4a68b170562 0xa641138139010a 0xbe400a89be92df 0x18b41f180bb07e6) (w 0x18f432188831196 0x265e09c8093132e 0x1efa2bac26b0ae9 0x214383486590ca))) (q (q (w 0x33de10e86868e0f 0x16843ad852d15e9 0x1e0a0dfc59d037e 0x182c3d34af59632) (w 0x25c258cc7b90f0a 0x1d5451949718b4e 0x2e43838baf0f1a 0x24640e28af51467)) (q (w 0x71451987a699f3 0x1e6a519c91919f2 0x24640858597120e 0x1ef42cb87b899f3) (w 0x28cc135841319f2 0x110c22a8017052e 0xb5c08881251772 0x14242ad891912e2))))) (q (q (q (q (w 0x28dc2d0820f0556 0x169c2b681bf0ade 0xe5c1a2459780fa 0xed41a98a370776) (w 0x15b40df8723082e 0x1f42b78ac9154a 0x28dc2cb82d51092 0x165c32785a70b42)) (q (w 0x292c3d341bf8b4e 0xd163dc87c30f0a 0x16341f280850f25 0x199c4b287190d1e) (w 0x165e48c83451a72 0x1104045835b1669 0x23e41868cab0816 0x280436c85c718e2))) (q (q (w 0x1c6c38c87210bf2 0xf740df8d390b1e 0x13d4646464f9986 0x28ce3df87b712e3) (w 0x103466b8cc30c9e 0x1f9c41387ce8c9f 0x328c3e94a4b8fb2 0x208c3278596966b)) (q (w 0x26ac0e6464f837e 0xf7432784050806 0x110c0df88230b2e 0x1d8c3da459788a6) (w 0x1ce43a9877d1572 0x208c48c87d90fce 0x208c48c8a1c8c9f 0xadc3d347639986)))) (q (q (q (w 0x1d843de87450f72 0x22c432787630e56 0x1f42cb8d3504d6 0x25bc3c94597837e) (w 0x1f6439c87530efa 0x2ee64118a389357 0x33e636289ab1986 0x18cc4a685bf0f0d)) (q (w 0xa642c7871b0e32 0x330c5198cc3044e 0x15cc67c840d19ae 0x165c221807d04ce) (w 0x6fc69a81bf1046 0x28ce1138a908b7f 0x1ef2548c04b0fa5 0x330c5ed8a330096))) (q (q (w 0x9a42b984131496 0x1f441185bf1646 0x165e2cb8443037e 0x27c22dfc9ab0f85) (w 0x28ce3c687831906 0xd12283c3910a0d 0x292e2df8919143a 0x141c2c281070551)) (q (w 0x287650e85be8553 0x2874432c8650f79 0x3b4092825d0446 0x10e4154803512be) (w 0x292c1338aab0876 0x165c69a85bf1986 0xcc250ec1bf1046 0x10142058051081a))))))) (q (q (q (q (q (q (w 0xaa401a895f01da 0x28741ee843b0872 0x225420540ed8b2e 0x1d8c32742a9880a) (w 0x24643278865037e 0x208c3334597837e 0x163c57789ce8c9f 0x12c652458f8566)) (q (w 0x1f42b98413037e 0x1d8e076859704d2 0x330c3b18bb90f79 0x1f42b98413194a) (w 0x6fc076859704d2 0x1f8c4b887c88b2f 0x22c41358d348ec7 0x6fc03e80ed0b2e))) (q (q (w 0x165e1358a9281db 0x16fc2cb8ca30fcd 0x16fe0df807d1972 0x18242e3847b18e1) (w 0x34e42c6871b0e42 0x28e2432c919068a 0x2c3244ac51308f6 0x23cc56f859103f6)) (q (w 0x234c41a887b1882 0x17dc2fd85f51106 0xe341a98015017a 0xc3418f84390716) (w 0x27a4520844308a2 0x1ee43c28139010a 0x225439587610e8a 0x144c41782671556)))) (q (q (q (w 0x7ee124833508f6 0x1dc43e9896f0f19 0x7ec3de87330e9a 0x16fc0df807d10ca) (w 0x1e5c683882e83f7 0x7ec2cb87131586 0xcd42df81bf00fa 0x99c14e8ac283f7)) (q (w 0xa7620b88650ae6 0xf9c1a0830f00f5 0x29ac522892100f7 0x16341e983050e36) (w 0x1d3467887c91036 0x2a4402587bd0e66 0x16fc0fd829d0166 0x57a0fdc1bf00fa))) (q (q (w 0x10ec40f857b0aee 0x2fc1368b950336 0xe2c1c68aff1592 0x10142b9856d01ce) (w 0x279a0afc3dd081a 0x1bdc55c819b8466 0x57c0e684110f86 0x6fc03e80ed03f6)) (q (w 0x10446738895037f 0x3b40fd815f039a 0xaa214ec1bf00fa 0x10e421d8585193e) (w 0x323446f84f30886 0xf4c09c8085060a 0x1e143db851308f6 0x10440df829d0f7a))))) (q (q (q (q (w 0x7ec1ee815f039a 0x16aa076c07d01da 0x31fa0afc963198e 0x2a9a0dfc51f02d6) (w 0x2bec0fdcb2f164a 0x1ae41f88483194e 0x1c7c49086090c92 0xacc4d4871b0e32)) (q (w 0x1f5c3f682270532 0xa7639b87510fca 0xb44b186890101 0x1fc54d89fd0582) (w 0xaa627a82c28103 0xd4e3f287790ea2 0xd4c590844305ed 0x1afc3bc87510e6e))) (q (q (w 0x1f942408d650d1e 0x12046b2868f1682 0x3b43eb87e50fd2 0x1794430836885ef) (w 0xfba28fc31d1242 0x14543fb45bf8c5a 0x12a42518c230bcb 0x19641bf85bf0da6)) (q (w 0x1a042d5831d0a3e 0x12a614c8963102a 0x12a427f844f0c99 0x90434f815d0582) (w 0x1292160c299044e 0x1774254c5171846 0x2a6c1bf850112c6 0x224432b82c310c2)))) (q (q (q (w 0x234c4168835123e 0xb0431a862f0c6e 0x6e458642c18532 0x2c32248c15d0922) (w 0x124442b85010952 0x195c43083e706fe 0x20b441a891f1122 0x18d4317863711a6)) (q (w 0x1cdc160807f0482 0x1f5c3f287790ea2 0x133c20e8299044e 0x124609a84708583) (w 0x147e0438451162d 0xbdc28f847b0581 0x3b43f282270532 0x145418d85aa8583))) (q (q (w 0xb0c27f8b0b12c6 0x1cbc25482f793fa 0x21c03f87490ed2 0x233c11382991712) (w 0x171c1bf8709106a 0x157438188d30e1a 0xac409a88bc8637 0xffe1ff86ae8c9b)) (q (w 0x338a357c37b17e1 0x9d469c482f8aa6 0x22f624489b290cb 0x20ea489c49b1225) (w 0x9d4377483b8a5a 0x26be22d89ae92bf 0x31b24d9c44508dd 0x122464349fd88a2)))))) (q (q (q (q (q (w 0x292e2988c02943b 0x3112548c0051809 0x1c63d4a939142 0x26c04c8c56954f) (w 0xe444be4aab849e 0x19410384f1192e 0x16742328061097a 0x178c2438bc111de)) (q (w 0x8a42ed45e38a4a 0x292e1698a4a8bb7 0x1c1a548c05b1521 0x161c1ae4707844a) (w 0x241e14c890686bb 0xb0607682c10f81 0x215e280815d10ad 0x215c40a8aed167d))) (q (q (w 0xc742ef4ac39536 0x2bbe1ca83d69593 0x1e0257fcb210585 0xa64113894d0d4e) (w 0x2fc62628c809773 0x99c5f884170ae1 0x19645618cec9807 0x18f431f88cf1106)) (q (w 0x89c18f831d1556 0x21c45618cac980b 0x1a7435288cf1106 0x301452083ef0a2a) (w 0x31a462e878303da 0x25ba602c7550e7e 0xa64213875d0e86 0x301611380b9180a)))) (q (q (q (w 0x30146018c3d1771 0x22e44f64c058b4e 0x300c4ce48b9884e 0x167c3d585090a5a) (w 0x71403282ab055a 0x118422f85a7180a 0x1d1c15b4c058582 0x30f639e872d0eca)) (q (w 0x2a42622c73d0f51 0x30f46224c57931a 0x1d0415b4c3d94f6 0xa6434587590e4e) (w 0x167c2968d00988b 0x241c61d82ab09ea 0xa641138c750f2a 0x241e2d38c3d188a))) (q (q (w 0x30ee333869d07e1 0xb4c0bc82610116 0x2ac455284cb00ca 0x89c48382690b4e) (w 0x30f62858970920f 0x1adc24989c3138d 0xd0433b8935119e 0x184100819f002a)) (q (w 0x30f43ea852d0b3e 0xf4c1828d6702aa 0x1e6c1358a7b0f8a 0xa642d380650d16) (w 0x1f5461e87c49387 0x270c3d587571562 0x301448385a700ca 0x241e160845f08c2))))) (q (q (q (q (w 0x26ae4d585131471 0x11ac095812114e9 0x104c00f84c50766 0x270e39e87ce8243) (w 0x26ac0908b3513e6 0x241e16089070e26 0x874658865b0605 0xa5c60187570f2e)) (q (w 0x15fc2c187a709e6 0x11842d380651172 0x27a422187b908be 0x24641a2465b8f0a) (w 0x4ac119825c868b 0xb640c449ab825a 0xb6635d82671356 0x92416c8a431791))) (q (q (w 0x196c3e18513068a 0x1d1415b42d98f72 0xd163dc87610e56 0x1d5c5178a650395) (w 0x1941a287a71562 0x72e22f84610b4e 0x9341278cdd07dd 0xd1631f8921130e)) (q (w 0x1e9c15c89270e36 0x144c3b0872b1232 0x1cf40908bc88cb7 0x9243e187b90096) (w 0xb640e587c30cb6 0x12e16089070f72 0x1e7c5b78a7b0f91 0x89c6b28ba10d7e)))) (q (q (q (w 0x2a6c18788108243 0x19dc33a8883123e 0x5740cf80150682 0xf4c1828d6702aa) (w 0x42c1358a7b0f92 0xab45d780610402 0x1d5c29687af0b3e 0xa6411381210fc6)) (q (w 0x1e344fe85a700ca 0x1ef4399874d12de 0x1f4c230845f0ee2 0x4844f987e68243) (w 0x12e160804b0f7a 0xc1445a867d0681 0x1f2400c816f07a6 0x61c53d85cd0c22))) (q (q (w 0xaac5d7810b10aa 0x14b43ab859f0f5e 0x7b414c854f1046 0x1ccc3a6896f0f1a) (w 0x169c03287710f7a 0x7ea085c45f08c2 0xfc41f7827f05e6 0x1c6c38c89210c92)) (q (w 0x1f9c67889a913fa 0x1f4c3de82990216 0x153c23d874d0e66 0x12e160841d0096) (w 0x329a085c94d0f25 0x2b0c3fb82b1022e 0x18b435f831f07e2 0x25942ef864b1122))))))))) (q (q (q (q (q (q (q (q (w 0x1de439b86090c1a 0x89c3eb87e50ea2 0x1540f687c10532 0x1f04160841d053a) (w 0x12c3f2847b0096 0x126448a83648097 0x5e405682608243 0x15cc2cc80650826)) (q (w 0x2b62628bf104ce 0x1b2a0bcc1630d9d 0xaac0bc419f89ea 0x72e300823e82f3) (w 0x162415585090e1d 0x26844b141fb8b1a 0x319c50d8adf0bba 0xc7c35a86eb0e36))) (q (q (w 0x1dea13fc47b1482 0xb06209829d898a 0x136216cc9fd16b1 0x18ac34483650362) (w 0x29042ec802d063a 0xc3e47f857e85e7 0x7ac3ac8a7b0ea9 0x16664ad8b210b7a)) (q (w 0x90411482251af1 0x2e3c161465b97e2 0x285c32d87590cfb 0x196c3b2867c8cb7) (w 0x110c1f08583052e 0x2db418284950b32 0x2d042d38a170926 0x315453d878c8b33)))) (q (q (q (w 0x293c5b7879f0f92 0x22842cc87710fc6 0x17e43198a451242 0x208c2d3867914d6) (w 0x86c10b82d88b33 0x196e28585470a8a 0x22844ad878f0e7e 0x142c16c85448cfb)) (q (w 0x27943bdc78f0d97 0x6e46a888fb10ae 0x1a3c34a885b105a 0x1f2a33ec4910cfa) (w 0x29ec39687470cb6 0x196e41384910cfa 0x1e0c39280670ef5 0x17d4048895280cf))) (q (q (w 0x7423a80bd05b2 0x4e447288150b9a 0x19e6ae8067010a 0x4c00780111769) (w 0x86c10b806685b3 0xcd45f88a7b12ae 0xf2c1794067830e 0x142c2a385450436)) (q (w 0x114422787650f96 0x1dee10b854685e7 0x1cb43e582f30a16 0x11442c1829700ce) (w 0x169c32d8443089e 0x1b2c3d0406785b2 0x86c10b821d0e4e 0x142c3d042f392ae))))) (q (q (q (q (w 0x1c9a32dc94b0a8a 0xb76005872905ba 0x2d641128c3117cd 0xa8415182dd042a) (w 0x124433e8ab105e6 0x136210ac65b05b2 0x1a24315836510a6 0x86c18e802d0bb2)) (q (w 0x307c2a38a410e4e 0x160c14b865f0a16 0x17c236844308a2 0xb7632d83cb07a2) (w 0x1e643e5850b183d 0x1cf403382dd042a 0x27b43c640678b4e 0x2fc453d87af042b))) (q (q (w 0xb744e387c885bb 0x22e43c642dd8b4e 0x169c5f88a7b0f5e 0xb344c38b4e85e7) (w 0x167c405886909c2 0x143c35f86c70436 0x2dbc2a685090a22 0x1f241e98971060a)) (q (w 0xb74227845105e6 0x110c24842dd8b4e 0xa84151858309c2 0x144428783d1052e) (w 0x87460f894b12ae 0x19c3f182dd0f3e 0x196435a86db0dd6 0x208c2d382750b32)))) (q (q (q (w 0x17e43198c5480cf 0xa5c01942dd94d6 0x110c228858316b2 0x151410d821713ca) (w 0x196435a86eb0a8e 0x1eac3c4813905ba 0x267460f8bf114f6 0x1f5461e8aaf0f8a)) (q (w 0x1cbc3b487490fa6 0x107441185a700ce 0x169c18788d109e6 0x245a019c55b0096) (w 0x19e28583d313f2 0xbce11282b91555 0x1e4a26ccba5142d 0x26ea2ccc77d05ba))) (q (q (w 0xb74519465b8462 0x1bb45b8467d9402 0x58c32d867d156a 0x21840c384a313e2) (w 0x22c490847b1402 0xb042cc83f10a26 0x12c33c892111f6 0x166619a81870ab6)) (q (w 0x1ed433ec1750cb5 0x1e4c5fc808b0126 0x233c4418ac28d97 0x6345fc87248ddb) (w 0x144c4fe8ab504fe 0x166435a82c10d96 0xb64019855b0096 0xc5c536459988f6)))))) (q (q (q (q (q (w 0x20e432d87a8862f 0x23cc045831d02c6 0xc5c3e783f111f2 0x280447d81eb10c2) (w 0x1b2e33c8a451242 0x1cf455a872d04fd 0x1ad44e1851313fa 0x156c02585990d96)) (q (w 0x166623d82d90066 0x2b0c0c880851085 0x186c3198b691526 0x11ec16c867914d6) (w 0x255433346cb82b6 0x1fdc048801a9087 0x1b34624819107e2 0x173442186190d3a))) (q (q (w 0xf2c18e881512c6 0x2bcc2a58a410a02 0x56c23d82d909b2 0x27f410e86cb0dd6) (w 0xfbc250818a8123 0x1afc364891f0c42 0x205469984749087 0x285c5b488570a7a)) (q (w 0x24428b85151086 0x56c23d82d913fa 0x1e9410e86cb0d6a 0x1b2a048c7390efa) (w 0x9a412f46cb843a 0xb743ca87810462 0xc7418f82f30d96 0x18fc23d85131482)))) (q (q (q (w 0x58c49083f10116 0x1d62365ca0111e6 0x23ec36588439626 0x242365c6790c36) (w 0x9fa048c9c3066a 0x1b2c13fc6b5156a 0x24428989fd0e7a 0x12c16c85991222)) (q (w 0x24623d80330ab6 0x24c045867d0f5d 0x1f24160878d17f2 0x1ea049c55b0096) (w 0x29ac522892112fe 0xb842a5407b860a 0x14044cd42d98b22 0x146c28c84e10436))) (q (q (w 0x319c23a813505b2 0x1ec35a86eb0e36 0x1ccc0c3809307a6 0x1ee3f389fd0e9a) (w 0x2f5c31d82eb092d 0x21400d85cb0b9a 0x2a4c0c883ef00fe 0x186c319892116d2)) (q (w 0x8740ad867914d6 0xaec2808b588127 0x2b7c2c8854b139a 0x166638d86eb043a) (w 0x11d2365c1fb0fcd 0x14f42708853826a 0x1b2c3f1453d8a02 0x1ccc049871b134a))))) (q (q (q (q (w 0x1e7c3f387710e9a 0x2c1414b89928127 0x19e45358c791396 0x14f2365c30502b6) (w 0x319c4cd851b0a32 0x1b2c35a86eb0b32 0x1ec3cf821d0126 0x1ccc3a687e713fa)) (q (w 0xcc2ad804b0122 0x1cbc16e878880f7 0x61c26285970ed2 0x8a450640918f8a) (w 0x258c2e685ab0036 0x6441808d4f102a 0x56c10e8b6910e6 0x18cc42b80910f36))) (q (q (w 0x1da439786790c36 0x1f62048c7d30e92 0x24438d87d3142a 0x62048c07b0066) (w 0x173414b85ab00f2 0x1144576858512c6 0xd0418883e30886 0x29ac3198a4514da)) (q (w 0x11d2049c30507a6 0x1c6c37586b505b2 0x19e44b0809285b3 0x13cc27f850105b2) (w 0x144c04883d3191a 0x1d243e987d908f6 0xcc03d872f0ed2 0x1fdc04b85b28067)))) (q (q (q (w 0x2d041f885210baa 0x280442b8b691586 0xc7c33c8a6b1242 0x1ee23d8a41063a) (w 0x24623082d10b41 0x258c00d81570321 0xc746a2453d8b96 0x1666630854a8b2f)) (q (w 0x38a365c23104b5 0x318460a40e38c0e 0x21563be87530e72 0xb9a2ccc3d30b31) (w 0x161242dc2b5042e 0xb9c14b846d0a92 0x229a2a4c44305c6 0x28d412648e5843a))) (q (q (w 0x241e2e2898291ff 0x18c63d286310f25 0x29c22c8331080d 0x244620883dd1646) (w 0xf8a48bc23513cd 0x29141a080191936 0x323428082d914d6 0x97a4a9c30507a6)) (q (w 0xf7433d495580c2 0x245e48b803292c3 0x15b2468c8d1061d 0x34fa4bfc40d098a) (w 0x2c8c1348adb08b2 0x29c49c49938462 0x268610181a69273 0xf7420181970871))))))) (q (q (q (q (q (q (w 0x79e0f381609357 0x1e524e1cb950881 0x346a472c7b111ca 0x35046888d411306) (w 0x27ce4b6878293cf 0x352a471c8e312d9 0x1c7436c8a5309aa 0x27e666189e70e32)) (q (w 0x1f9c3e78c3d0fd5 0x25840194a2f9046 0x14c16d828c92c3 0x26ac19880a50af6) (w 0x28ce1ee8403080a 0xa5469082ab1309 0x208c1ad843513f2 0x27e64f3871b0c7e))) (q (q (w 0x28d63d78c3d0f51 0x16142798d4b130a 0x6740b982ab0506 0x414074813b01a2) (w 0x2eb20b9c823087e 0x10a42bd85771982 0x22c4fc8173103e 0x1c74203863f14a6)) (q (w 0x279c03283310e36 0x544519845908ba 0x330c29983dd028e 0x282a0a3c555145e) (w 0xa4a0b9c585073a 0x207c214857b036a 0x6d615c8984833b 0x24445e7814712c1)))) (q (q (q (w 0xcc13588b1098a 0x28d43d84147922e 0x307c3ca439d9046 0x244c60f49118f62) (w 0x25863f387a50fd6 0x24263f189090f41 0x89457b87410b79 0x13d44e684950dc6)) (q (w 0x294c38d86330cf2 0x171c15c8d550e3a 0x1c644848c210e42 0x330c488882313ce) (w 0x27e6511879e9213 0x67a484c9931211 0x1ed43d287eb1226 0x264c484819f8fce))) (q (q (w 0x245c4118033028e 0xc1404288de828f 0x1f2c5cd878f15aa 0x1d8c61a84249213) (w 0x110c0c482ab1212 0x208c54589ab061a 0xb243b944259986 0x117403247738462)) (q (w 0x1094517490988b2 0x15cc26287731212 0xcc0a3891704ce 0x15ec12a828c884b) (w 0x132c4d5856d0ae6 0x9561ee84050462 0x34f414681e10441 0x54412a83271a7e))))) (q (q (q (q (w 0x23741188a8b029a 0x15e444f41e187ba 0x544108425589e6 0x9542c282a50442) (w 0x34bc2c487190db2 0x15cc203819d04ae 0x208c26583310ada 0x11641ee88dd0462)) (q (w 0x330c01989090592 0x12946b1865e833b 0x84666187e31736 0x84428e8c1f0f3d) (w 0x81414682971986 0x8c441186cb02c6 0x53413142058592 0xd441cc830a8423))) (q (q (w 0x1bfc2b4830f15de 0x1164010819d040a 0x10044b080331212 0x78448482c90422) (w 0xf7411888dd084a 0x51c48b85330066 0x10ec0288824833b 0x10145ca80ab0882)) (q (w 0x128c3b141e187ba 0x84641184c5040b 0x1ccc3b88c550f19 0x81419a88f90443) (w 0x18cc5008cc31046 0x279c38d8a6b0bf2 0x232c62a4205830e 0x1b34369888311a6)))) (q (q (q (w 0x1fac4898c3d0946 0x1f9c39c877d0f26 0x8164118187040a 0x23dc12ac9f90fc5) (w 0x1c6c38e8a0114a6 0x8140cf8cc313ce 0x11740558407061a 0xf740a3819d03c2)) (q (w 0x51e48b88230066 0x10e41e1845307b5 0x159c21788c0833b 0x5d40a88b7d0526) (w 0x1940ce836b1416 0x1034011840b0152 0xf7446e82310822 0x19f20a8c2670ee6))) (q (q (w 0x24240a8417587fa 0x546133877302ea 0x5d65cd8ad508e9 0x2ad46108afb0551) (w 0x6764118d5102ea 0x1e620cfc8230ec5 0x78627a8c3d139a 0x2b5418286f1182d)) (q (w 0x8163e5878f0f42 0x81461e8c1f0f31 0x330c0cf88231986 0x28bc208853302a2) (w 0x245c0198147081a 0x280435c819c82a3 0x1c6c38c871f0cf2 0x330c0cf841113ce)))))) (q (q (q (q (q (w 0x544019840d073a 0xcc0a3840d145e 0xb7438d4147922e 0x1104412843a82a3) (w 0x8161338bbc833b 0x5d20cdc19b0065 0x2de438f86b911fa 0x8c5178cc3033e)) (q (w 0xc3420380a704af 0x2de438d8a010946 0x208c5178cc3033e 0x99c0cd803307ba) (w 0xaa420882568553 0x95e133819b0066 0xcc12b840d0409 0x1edc60b879684af))) (q (q (w 0x66c12b8d348553 0x11ec4a9419b828e 0x1cac3b087b704af 0x95c3d4430b8a26) (w 0x18a212bc5130e52 0x287c09b806f131e 0x9f412b897902e2 0xacc28982990b1e)) (q (w 0x95e548847482e3 0x294c2e38b7102e1 0x1c84319863f0c92 0x26a438d87190e3a) (w 0x5c648c85130616 0x11d41a083cd18ad 0x18cc52286b90b8e 0x1c7c390830507a6)))) (q (q (q (w 0x336467887c90e36 0x230a0b8c91902e2 0x2bec42a8a91062a 0x1ad4375897906fe) (w 0x13cc27f80930cb2 0x1df43a98739191a 0xc146b3815d07a6 0x24e14c847b0f9e)) (q (w 0xb8c1e68afb18c1 0xa6432c86b506fe 0x22d42508a6c8617 0x1454185863f148a) (w 0x1df43da87cf0126 0x2ae43f387390ea6 0xd02049c1710f86 0x13fc28086b904ae))) (q (q (w 0xb64646871f148a 0xc141e9847b124e 0x5c628987b70f4e 0x61c20e84cf0125) (w 0x6d41ce40938166 0x22c4f3871b0c7e 0x2804108830d080e 0x28bc4f38cc30e36)) (q (w 0x104413588b10126 0x51c0cd803307ba 0x33cc44a81708127 0x1f0c55c86f682e3) (w 0x61c0cd8171036b 0x203a049c1470126 0xae41274171898a 0xc34203808b13e6))))) (q (q (q (q (w 0x280448c8cf311f2 0x336c38d85f90c7e 0x24c2068171036a 0x66c0a3803307ba) (w 0x66c0a389028127 0x24c0a38cb90126 0xd541c983d68127 0x65c4e1414786ae)) (q (w 0x65e1ee8403080a 0x11020cdc235166d 0x2b6a108c3dd1956 0x95e053826912aa) (w 0x205a187c40d1779 0xc5639a874f0eea 0x8421a8cd4d08dd 0xb3439188490776))) (q (q (w 0x28dc46885a10122 0x116c076845b0b4e 0x287a019c0330126 0x1c1c3c940938c5e) (w 0x1ed4213879281db 0x3b43da42118fb2 0x34ec21d40ed8fb2 0x11ec4014355837a)) (q (w 0xe4e1128aa286af 0x1dca1ccc48109ad 0xf6e03283cd84ce 0xff6262826b0c25) (w 0x102e25b83bf0971 0x10962298a0b14f1 0x109e1dd83b70969 0x12d2217c32f1095)))) (q (q (q (w 0x1f2a22ec4b90ba2 0x219c49344a194da 0x14ce23e8c8c8a3b 0x19ea2c7c7a90f62) (w 0xca309c81f1a6e 0x14344b8442f885e 0x19f61338a948cbf 0x2c1c14285050b09)) (q (w 0x347c21e42858ab2 0x3164281836f0b0a 0x177a142c2850aae 0x1eac3d8850388fa) (w 0x84628e82108de3 0x1f643c482b9134d 0x2692108c6f10422 0x1ec43c1815182a2))) (q (q (w 0x8943da875d0e52 0xa341fe82970422 0x142429c81bd0406 0x212c0bb830d096e) (w 0x61c142867b0aae 0x19f421783350982 0xcc24486130066 0x163c5ba88b28407)) (q (w 0xafa108cd2f057e 0x8461088d2f0a1a 0x12f466f81491a31 0x10dc0f38172857f) (w 0xafc29c8355105e 0x19ec2ab832f0612 0xcc142820307b2 0x52468c806486ab)))))))) (q (q (q (q (q (q (w 0x5820c0c4b70302 0x6f4417828d054a 0x19ec2ab81810a72 0xcc1428355097e) (w 0xcc24486130406 0xa16293870e8407 0x244415c82250b61 0xf6660f87a486ab)) (q (w 0x14241aa83fd8fd6 0x102c25a88c902c6 0xcc101884b050a 0x96c1dd8d08885f) (w 0x96e0c188bd1362 0x1e4a1aac50d06a9 0xd543e787a51886 0x15fc2b380c91a5e))) (q (q (w 0x4ec04483c3072a 0x29e450582a706d6 0x212c01284bd02c6 0x8d412d80b1085e) (w 0x80c0288033050a 0xa941438652872b 0x844112858e850f 0xa1c2c185670192)) (q (w 0x3a408284f30276 0xeec1da843d02e6 0xc241ca85090962 0x2c4217884b004a) (w 0xcc142823504b6 0x1e821cac20300a2 0x13cc1aa8d1b178e 0x11f40ad8d66885f)))) (q (q (q (w 0x1ed43f587a5060a 0x60c14b842f0f9e 0x102c0b1817714f2 0x89447287b4885f) (w 0x15a406886cb0422 0x9414385830ace 0x41421784c10966 0x1444d6813b09e6)) (q (w 0xec41db8173087a 0xa1411a8309072a 0x34630980330406 0x84668d8cf70f41) (w 0x11f43338719124d 0xa1669082250422 0x11f4691428787fa 0xa1c1fe89110422))) (q (q (w 0x212c14b89d905f2 0xca411a825b14f2 0x149c284840b02c6 0x34425f8133076a) (w 0x80c019805300a2 0x12fc212840a84b7 0x96c019820301a2 0x19ea068c0330912)) (q (w 0x344101c3dd0912 0x122401940d18066 0x2bc09f812e84b7 0xa4c0748800815f) (w 0x270421581c30b0a 0x351c2c5412f846a 0x13446af413f89aa 0x34841428211044a))))) (q (q (q (q (w 0x84610887b0850b 0x84423e850d027d 0x33dc3d2413f850a 0x10f41ad813f0f6a) (w 0xa4c14b8a0b08a6 0xaac0b181770292 0x8d4631812f1a7e 0x14e209fc03301a2)) (q (w 0x3ac09f4211841e 0x4bc10884b700c2 0x344019823518c6 0x34bc1aa80ec827f) (w 0x10f442085670192 0xa9c505808908a6 0x58c0a48293052e 0x12f40758129023e))) (q (q (w 0x12fc012832f19be 0x4bc108813f0982 0x8d469f8c631462 0x122406882ab0066) (w 0x212425b40ed8066 0x1e92097c45d00c2 0x6dc149413f957a 0x8d4229881f1416)) (q (w 0xeec1db88bc8423 0xa1e108843c850b 0x10b40a981e70b09 0xa14143828b0506) (w 0xb6c0c1840b0982 0x1564076805300a2 0x96c0688033046a 0x3b618c85aa81a3)))) (q (q (q (w 0x1f2a0f3cba10f31 0x60c540425b8a1a 0x14c02885570866 0x3440198d1717fe) (w 0x12fc19783fa8307 0x6f414a812f041e 0x2efc15f428380ca 0x4b468785390302)) (q (w 0x28c42198283009e 0xcc0c1823518c6 0xf0425a40d181a2 0xfbc3d54183877a) (w 0xa1627a8bc68507 0xafe38d863f1309 0xd563c3865f0f1d 0x101c2b980bf0041))) (q (q (w 0x154c195840d0dfe 0xcc24480d0817f 0x3442978a3681a3 0x25aa1cac0650066) (w 0xcc1ca83b1859e 0x14c40c0439581a2 0x122411a8065193a 0xed62d38a288303)) (q (w 0xe5422f81810065 0x2e8c4a5418181a2 0xfea1fec4f516de 0x1096032832f0a62) (w 0x116c22f8181097e 0x6060688033072a 0x3440c085a70121 0x99c37289c48303)))))) (q (q (q (q (w 0x14a463b439582fa 0x10be67f87bc885b 0x166c258c1250339 0x20d447a44b385ae) (w 0x18437d44d18c82 0x2682030ca1905ae 0x2d6a28ec0650ba2 0x15a66a58545149e)) (q (w 0x2ba2c5c2d31451 0x169c2cf40af81d6 0x184e2978c6e8b37 0x39a329c4b10b49) (w 0x2dfc3534037806e 0x266c5ee87cc8cbf 0x19f610e86c30dd6 0x2eaa365c489084d))) (q (q (w 0xcbc25d46e589ea 0x12c2378c53102f6 0x294c2b444b180a2 0x15a63818709119e) (w 0x1fa437bcc1f0f45 0x15a62b485610df7 0x1f92329c0510ca5 0x1f343eb87e900ce)) (q (w 0x141a033c7e909ea 0x26b45c041e983d2 0xa32283c57f0b06 0x8d403281bd193a) (w 0x1c1e09a8c608dff 0x153423a83870a1e 0x13d446d8b3b0dca 0x1d343e487e307a6)))) (q (q (q (w 0x1c0c46788230e66 0x7ac38586b914a6 0xe1e2ae8709126a 0x1d8e3ea8a510f95) (w 0x11ba3b9c4831591 0x1aba1bec38306fa 0x3ac5d64803874e 0x6f4608482585a2)) (q (w 0x20be1db819c837b 0x98a424c2d317e5 0x5fe169817f0466 0x16920d1c01f0345) (w 0x20bc220485585a2 0x29cc243812e90cf 0x109244ac04f00a6 0x109622f845b08c2))) (w 0xc240b98435108d 0x11842aa86ff0af2 0x117c167859f0df2 0x613))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2150128559605563465812070193315844),(11,140753260478620),(12,145138219417609),(13,145140366901257),(14,145140367032329),(16,11275534473),(17,13423018121),(18,13423149193),(22,15089778950057228369924),(23,1148520721666203814),(24,25703448656),(25,16711991515),(27,70730351788228314702233751),(28,13758865594),(29,13691617436),(35,14942214005766452543494),(36,193141617416390632146481496068),(37,1035948325181276280),(38,169328817659929),(42,140202699612334),(43,2793753),(48,574461911299320603914576052360),(49,9150409311109021220904),(50,13825851550),(51,9150639029330942427256),(58,15384809751750262292499),(60,169328817414163),(61,8539208913156592195588812284411908),(62,1049465171914481850),(64,176498243055150075532586969299796106145381292470237167451902099460),(65,200560190634605772989733584900),(70,16624574878776999966588936),(71,11437553313092523515929),(72,1153061707037761695),(73,226503422304292),(78,10256632915856673923090),(79,10256777031044749778962),(80,10256777044239291965458),(86,5172631010476250655314609458978974),(87,4503237214432419785080562626298008),(90,1724912746170343449),(92,83570937184261),(95,75264192600717190279798952),(102,972878684850667656),(103,7969853728537095381128),(104,139654688628923),(106,529895767727392498004994080920),(108,1845887460767726323996291728719876),(113,14757800614821955338267),(115,8191340772507713486999),(118,117571246046814917135220740),(124,175926021586973),(125,186938452066333),(126,22817513501),(127,8120729629),(128,22817677389),(129,129660688624812113319378964),(130,1269909),(133,11364338347281775820850),(134,121510666272957),(142,15495544262687186960406),(144,896376195015907564460742131778),(147,990912328639266975),(151,8560329705973794463902),(153,71939646596776409353797790),(157,10805821596),(158,10805821592),(159,11807060213846898098236),(160,1044936280432255112),(163,8560262140983932141704),(168,38387342700277415222050820),(175,56826586123418867738359853353319579652),(182,1324087980348211239),(183,1324114368627277863),(184,1121514518205505689),(185,8707854109071696756923),(186,1585395725117882474),(188,105014568673383),(191,140200014897302),(192,16711901371),(193,1044962122311393487),(196,104465954169001),(198,8053252101),(201,20670881851),(203,569519521534910338388012220568),(205,15772303547),(206,8634076146023964197018),(207,1053968770064564326),(209,70125113921492577663877273),(212,140204444549336),(214,7017978669840536462358482102829060),(218,1144016572148547710),(220,233653469503535),(222,1148521271623303343),(223,1612347497383387183),(226,963872585039921214),(229,93089834031252085212839942),(230,69521425968616984666505402),(231,27985150020),(232,175929175818285),(236,126941195826498353548836900),(237,6107562057),(238,14500672089999544549380),(240,111228554858840585612877922),(242,56631023444018),(243,900812291632070706),(244,130307833028797),(245,1477307135977652241),(250,1333126515751460900),(253,210022493020287),(254,1148521271623344298),(257,127008291610811),(258,1121515067961434281),(264,121510733242522),(266,8486186877131021803575),(268,199018786119754),(271,11879694508),(272,841892324333381506139230371880),(298,13577857607018147070054),(299,75263565298804501731590297),(301,1053952272491208776),(319,1039908020453239810199916691460),(321,1540348732519268406),(322,58828033327145),(323,999919527357014170),(334,1121515067961319577),(335,180333329301511),(340,13577704460441560662074),(347,3800421122589392420868),(351,210560637919254),(352,136902687924377),(353,107598382906308073802039302),(354,213310087798793),(364,230905965559888),(366,15532482791228523544580),(377,6287861445035046257876057496616964),(379,267919925962115268240096590777766046698299369606660100),(382,188023938146383),(385,175925887369241),(388,5172603777004644301016809153716399),(389,1039893209746705806559329435652),(391,1121514518205628585),(394,579387977797812130688010534940),(395,180326819881033),(397,7895751455734026125371),(400,12027664488512367419458),(401,12027736546106405347394),(402,12027736550504854511682),(411,20737351750),(412,31133455808772301266649138),(413,12101455968956655894536),(415,1531323939065397302),(418,1042376646128157990408595570692),(424,1585406720233947228),(425,107603548566656448660209682),(426,8633977029992951595032),(427,187473981136964),(430,128655344074879),(431,145655974592827369775372087065332959723524),(433,1148538315932745878),(446,23622950981),(447,21475319839),(451,8634112172071532306534),(452,188022327271455),(453,1712331),(454,1663173),(457,25703497783),(458,75264192600716638376313001),(459,1810629),(460,13355938164705535516714),(462,1053968770065154102),(466,1720568580225490976),(469,129758144315579),(470,15495760461860801429574),(471,195720318345284),(472,1148544913472184495),(473,8560293671679284551816),(474,1148554809680838831),(484,7382851657),(486,1121499123834806441),(491,14027440332),(492,1144006672785457259),(493,9187406393047214530718),(501,900822190257070152),(507,846849518089026347398855147542),(509,130857387475119),(510,58829241393193),(511,122609707712663),(517,1044962122311262374),(524,9150562459340311437449),(530,1148544913539555528),(531,1044962122311262411),(533,129207449116883),(534,8671014676765800259753),(535,1387235141550932070),(536,3763473600595984793604),(549,22817759309),(558,8560329705973794521246),(578,2170462963294257958714721599275012),(584,23623073823),(588,199018987479114),(592,1477309334060613702),(596,13209309965288223506479),(598,59380205166617),(600,8634076146023964074143),(601,42373990440961601020782400536692834478),(612,9150553435095270621276),(616,170980970905638),(617,127254827598955583088844850),(620,60480388128809),(623,1630363545428901930),(624,569483248557709473859642834972),(626,207262103068720),(637,118780983649254736360767492),(638,23891632173),(641,58829711130674),(643,140753193631930),(654,72241877939066984071413896),(655,4026941469),(656,1612358492499599401),(657,2555858464789129534723152861593606),(665,60480388161609),(666,69826169569321),(670,64473561576999749137483089975401644036),(676,13578244850610369708080),(680,28991832114),(689,66527030632503),(692,9150639012835180265580),(698,9445854489604351402137),(702,255041944849009795357267329028),(709,1153061707843035311),(711,8633977046484485242934),(713,572017632392757298),(715,1612349146651091011),(716,61146719064304150249773517953772339204),(717,140204444598462),(721,140203706269759),(725,1751936540138848260),(726,23891632196),(727,8120827936),(728,4685968424769788723238),(729,1787965337157812228),(730,23690469431),(731,1805979735667294212),(732,1823994134176776196),(733,14794631044877875544068),(734,2545817330752501710854),(735,28790415430),(736,500948815418089239960512506049772910592004),(737,188186834760201105790816354310),(738,25703407638),(739,3547457),(740,103366367607789083022286852),(743,3252489),(744,131405465313438),(745,1582161660512826952449269436645382),(746,14610163604140780027908),(747,14794640053176776130566),(748,14942204997467551956996),(749,238046012424211),(750,14351918195407746891782),(751,53881908805682),(752,14610172612439680614406),(753,1153061708111864023),(754,118478825963314075041660934),(755,22012305413),(756,15385025950923876761667),(757,28454961202),(758,3186967),(760,3252503),(761,1256540581128093700),(764,3449113),(766,855786745819873430),(767,3547417),(768,310768716663095302),(769,130857723322541),(772,28253634610),(773,47832917008409),(774,28723396658),(775,18740379571072435491094536),(777,9408879931165477650614),(781,3449129),(782,3481897),(784,3547433),(785,3186987),(786,3219755),(788,53171269989662569628597167924030169106),(790,3514711),(792,9371702677753190645810),(793,3449141),(796,3547445),(797,1769950938648330244),(799,3449143),(802,23019380846),(803,1071986469458731210),(804,3416379),(806,66524480495647),(807,229263879749682),(809,77077802704576068928028831),(813,9187320822454331687062),(815,7181131817),(816,562164749229097570219611947317471586861060),(817,3514715),(818,3416411),(819,27985199154),(820,3219787),(821,3187015),(823,12064512921968861904900),(824,3318087),(828,3449189),(829,15168323771),(830,1117002665999220777),(832,3187019),(833,10441334570166161858626),(835,279256165937184806),(837,463903750927867945),(838,1071985918763294931),(840,495455339551440964),(841,22079569988),(843,53882244333604),(845,2810177),(847,169328817692708),(849,1441184870067265577),(851,20670013481),(852,1121523314298650777),(854,74962182506741867878875302),(855,1486237360290619461),(860,3514721),(861,139652943757487),(864,66527836299334),(865,231454446207017),(866,102264782684218),(869,127558852665547),(871,69825901084710),(872,212949263467218831024366600196),(875,206724830806106),(876,3416427),(878,3481963),(881,195720318378052),(882,66527836332112),(886,1878217105560698884),(887,210019204644991),(888,631419546256441234327877312681),(889,59380204978212),(890,1630362445917511754),(891,1116985074618581099),(893,1117021361723605102),(894,1076484567702298788),(895,1148531167295135902),(898,196266852499492),(899,193141617527021554244058660868),(903,130857655845051),(904,1396149973305188390),(905,17047027771),(906,12544231877068374728708),(907,2150128559605563465813169839144966),(913,1076488969238724799),(925,1396185707433091094),(926,6912925769),(939,1153061708111470767),(941,1153061708111732943),(943,139651399532613),(945,108207494895616086009266279),(947,56826261582579266695856629688150573060),(949,65289410679062857648423062),(951,981897980142665818),(953,56630687850546),(955,58830784872498),(957,202317522370607),(959,1477307135037325382),(1015,8560329690579088072873),(1016,7969961829224420925593),(1017,1044962122311188649),(1018,8120975410),(1019,14462598659850004201478),(1020,25636626463),(1021,2089281327771555914135819929124868),(1022,9187519002281500098761),(1023,9408897944465281007823),(1024,15906726044),(1025,1486237360089260101),(1026,1148548761762848927),(1027,59380205125682),(1028,8120885318),(1029,3383607),(1030,1541596841306040192501829603557380),(1031,1121523864993865881),(1032,188186834870841032338734891012),(1033,196819762864166),(1034,14499483139698522718212),(1035,1582216129875072045039775274549252),(1036,140204444467390),(1037,8523309097),(1038,130307900022971),(1039,14832853164),(1040,102265856147493),(1041,15705358435),(1042,9408825868726549455007),(1043,56631023558729),(1044,11437445230550093021225),(1045,767593554413274295213503209522),(1046,3481957),(1047,70730351788228314501013658),(1048,495455339551580233),(1049,1148548761293119647),(1050,3481959),(1051,2941239),(1052,2089303614319446410256819423412228),(1053,140203504656559),(1054,1585442998010216480),(1055,855786745283059866),(1056,17181548747),(1057,19865600017),(1058,1616818657256849444),(1059,855786745484402842),(1060,9408663734191960432790),(1061,136904701427881),(1062,199018987479082),(1063,130857655943355),(1064,1148549312122773662),(1065,23622975519),(1066,1148548761762881695),(1067,23891599405),(1068,195719647010852),(1069,175925551816736),(1070,197366364127252),(1071,1153051812507123899),(1072,188023401275471),(1073,8523413693780588830886),(1074,139650191056955),(1075,8634076146023964139674),(1076,3514697),(1077,20669939717),(1078,99436436329816806195019802),(1079,3252519),(1080,3547447),(1081,195719982514212),(1082,28253544518),(1083,66527836340265),(1084,70730646913600100204798038),(1085,3383679),(1086,25301082174),(1087,1071986469458690235),(1088,2924853),(1089,3416405),(1090,1153061706769293471),(1091,50581561819161),(1092,20737196052),(1093,50580890615833),(1094,2924885),(1095,4899282964),(1096,3514709),(1097,3137657),(1098,9408897951063156179119),(1099,8120926276),(1100,9150639002939575582780),(1101,986406529182982294),(1102,4058747620857481674793),(1104,2785285),(1105,1058466323385409690),(1106,20737441842),(1107,69826236997680),(1108,126458199302230),(1109,25636626511),(1110,227057674674255),(1111,25300885554),(1113,25636626487),(1114,170428463505446),(1115,170432825581606),(1116,140743327277081),(1117,231464245330046),(1118,130857387475127),(1119,6490571638195020065915256388501508),(1122,8523395679932774949014),(1123,175925887311897),(1124,127558852591799),(1125,3514649),(1126,2548009),(1127,3416421),(1128,140753260732603),(1129,3416373),(1130,2302073),(1131,1445781935498248251),(1132,59380205166642),(1133,8120926281),(1134,124258908332215),(1135,414375150746861588),(1136,792376537183740426608500523067),(1137,20736843798),(1139,3137889),(1140,69825901330505),(1141,8781695141208057897161),(1142,1153061707843354831),(1143,1153061707843297487),(1144,1148521271623344282),(1145,196821105041446),(1146,196819494158374),(1147,196819964190790),(1148,196821105041478),(1149,23891599365),(1151,108210298332287599078989862),(1152,66527366266918),(1154,5192913417359302623669843194445960),(1155,572015983461064726),(1157,1245189),(1158,2892117),(1159,1071985919501590726),(1160,1053942379638014006),(1161,139653681111143),(1162,23891632205),(1164,12483739699),(1165,8560081976655388672039),(1166,6174613572),(1167,3383639),(1168,3449175),(1169,69824827408446),(1170,1396148323769270310),(1172,15839232093),(1173,991237),(1174,210015244214327),(1175,1396207697866973234),(1176,1071983720075149383),(1177,1040432681274720406),(1178,3481929),(1179,8120729620),(1180,7932928714643804070041),(1181,25637544063),(1182,1148548761762848943),(1183,8191340772507713487006),(1184,8191340775256492556446),(1185,990912328639176863),(1186,23958618180),(1187,70126220762173494508462216),(1188,59380540866633),(1189,202317387923497),(1190,169328817618969),(1191,28790456340),(1192,188023401275465),(1195,111232982473814757773639728),(1196,195720318304329),(1197,22817767449),(1198,69826169520169),(1199,210018935758907),(1201,14315015698961427202052),(1202,27716763698),(1203,25300844594),(1204,8121049138),(1205,1148544913472209071),(1206,18790686742),(1207,3209999194948445978628),(1209,20670013476),(1210,153933305790472),(1211,9187550532427431878822),(1212,175925820317728),(1213,175926021677081),(1214,119860459299015),(1215,1153058408234557609),(1216,175925551824927),(1217,210015244607591),(1218,170428463505430),(1219,170430141227039),(1220,175924880646176),(1221,170427993604118),(1222,1441321209710395437),(1223,175926021562405),(1224,51509674140279809521450803599419424772),(1226,1396148323769270294),(1227,574467049787041904899951878169),(1228,900767758927708167),(1229,202317387866160),(1230,1053959971824058454),(1231,66527702040612),(1233,139654017630367),(1234,25636626539),(1235,34088887402521),(1236,25636626491),(1238,15906717853),(1239,9408825884121323061434),(1240,127006345191574),(1241,23623065680),(1242,77077839544019371282784442),(1243,14315164335341316472836),(1244,8121049124),(1245,9187302805307043135638),(1246,534854781291855223646099546248),(1247,8560226109437798056007),(1250,8523251547150365376681),(1251,23623073865),(1252,67103316034430050258829470),(1253,22817767497),(1254,202317522370601),(1255,172627486793754),(1256,1071985919098437788),(1257,8120885270),(1258,7181402185),(1259,188022327271449),(1260,75264155603631956639121576),(1261,25703448644),(1262,66526292525078),(1263,441392899683663913),(1264,7932955736241568293017),(1265,10134429783),(1266,23623073817),(1268,753689),(1269,762599174271021207958375759878),(1270,50583373799449),(1271,162730472685576),(1272,196819964190758),(1273,1261107961422856214),(1274,27985149977),(1275,9408879922918737649830),(1277,27716763703),(1278,29),(1279,27717591127),(1280,3449191),(1281,3137895),(1282,3137847),(1283,7890624882220939580216320238682118),(1284,13208364209366475661353),(1285,13691756731),(1286,169328146415641),(1287,1121523864994128056),(1288,753737),(1289,27717001295),(1290,25636626535),(1291,195720318345257),(1292,113812272791734),(1293,210015244574767),(1294,130857387573446),(1295,169328817659940),(1296,28186763326),(1297,202317522362409),(1298,196819762864198),(1299,66527634972731),(1300,1153061707843092655),(1301,9187446923243293974664),(1302,66527634972722),(1304,124259512541362),(1307,140204444598494),(1309,1148548761561784510),(1310,170434436251703),(1311,193520221102105),(1312,495452590436966470),(1314,3449161),(1315,28186476617),(1316,421967250557172199599835663569578553819140),(1317,9408879931715770310831),(1318,69824827482185),(1319,23891632169),(1321,3481969),(1322,194071184875561),(1323,22952861783),(1324,1071984270166999209),(1325,1121527164602957993),(1326,8597223187524143866025),(1327,129205368488123),(1328,69825901289545),(1329,8523669554),(1331,9445854480257496055977),(1332,5838921753),(1333,3449173),(1334,22012305478),(1335,1153061708111864030),(1336,15503868087),(1337,1148547113099706558),(1338,9187383865151929393302),(1339,1044962122310475847),(1340,104466222637223),(1341,1153058407294771353),(1342,8560329705974331408550),(1343,20737482802),(1345,7969714099905478328343),(1346,1071985919434211494),(1347,1396176911071592495),(1348,1058450378587521197),(1350,1062978720179642575),(1351,8120975379),(1352,342297763620593673),(1353,881516078029394644726121103366),(1354,8523251548799699968169),(1355,163831125254187),(1356,59380809146418),(1357,2785357),(1358,175926021529625),(1359,6912696361),(1360,17181671533),(1362,1153058409375260825),(1363,69293757475227655877804560065021214726),(1364,163425615716985368466472091652),(1365,51509674140279809521464314400583319556),(1366,27985199163),(1367,1035945569489346646),(1368,1153058407294886041),(1369,567647814387152177130150909221282089320452),(1370,2883601),(1371,1153058409308414153),(1372,1144016572148334655),(1373,22013345799),(1375,122106156644342787438133278),(1376,1153058408234410137),(1377,14500744310326940532740),(1378,8120655913),(1379,118780983649272328546811908),(1381,4161232921),(1382,3137857),(1383,22817759257),(1384,279256165601640484),(1385,12212086874558538317828),(1386,128656283091025),(1387,202317522141225),(1388,169328146489385),(1389,7932955736791659724953),(1390,169328750510100),(1392,8191327264458147291289),(1393,1071985919098699943),(1394,12544200339223847501830),(1395,202326044909616),(1396,22817759305),(1397,2695449),(1398,1769965783800217604),(1400,195720318058537),(1401,24696963149),(1402,6715299424062457430066),(1403,20669939741),(1404,20670013469),(1405,2883613),(1406,176475643199508),(1407,881516070650818640470322839558),(1408,1153058409308299417),(1409,128657222557782),(1410,195720318099492),(1411,8670969634171383144620),(1412,8120926227),(1413,2454364694592251014790606676344836),(1414,56493771962711792333906370367485689860),(1415,229252805451826),(1416,136355146301539),(1418,8523364151435908800665),(1419,50581561819156),(1420,7896044233144138186810),(1421,27918327870),(1422,56493771962711792333906369267974062084),(1423,12212095882857438904326),(1424,22817767443),(1426,188022327042067),(1427,193519348686880),(1428,188022326992915),(1429,25234964487),(1430,15384863813639971684378),(1431,1270064574820999191),(1432,19864559623),(1433,190221618995229),(1436,15772303543),(1438,175930383753241),(1439,22817767453),(1440,2785309),(1441,8523224525002509721750),(1442,23624130633),(1443,28253675570),(1444,127252061132348256254877746),(1445,175926021677097),(1446,230905965142041),(1448,14462634706242028232770),(1449,1044933531653185672),(1450,22952468567),(1451,140203773452446),(1452,24482445145825900224364548),(1454,10256777031044749778965),(1455,23622557717),(1456,202317522116677),(1457,9777116656828877504516),(1458,8781690628810659405990),(1459,14765490285),(1460,23891386409),(1461,210015244607550),(1462,22951944199),(1463,23891632201),(1464,24696963089),(1465,52178486636574304610812633008891363332),(1467,8523702340),(1468,210022426263679),(1469,71939794188743398412320967),(1470,8560118008201522495624),(1473,175926021685295),(1474,53882244333618),(1475,1062180362358285082164988190740),(1476,66524480421908),(1477,66524480421913),(1478,180333329285137),(1479,169328817373203),(1480,9187518980837935972488),(1481,1148544913002389663),(1482,100065961246871),(1483,1148544913002586302),(1484,245135098992517563206298812420),(1485,128653061865505),(1486,1603450799382822948),(1487,231454445895716),(1488,7181058089),(1489,3023205),(1491,16040845503),(1492,1342104577746755623),(1493,66527836340304),(1495,3210012724991399182355),(1496,20871659570),(1497,9408807852129016660127),(1499,860289795624386715),(1500,169336066211899),(1501,20855593827941525949038596),(1503,9187528014428490023111),(1504,1153061708111863998),(1505,53882244186137),(1506,25703448649),(1507,59377789141033),(1509,162730472685604),(1510,233648972677156),(1512,1153058408234295449),(1513,9408915964910835785879),(1514,9408663729243554046105),(1515,1751954682080706564),(1516,1896059428487593992),(1517,7379535368840882700360),(1519,1387159817151725604),(1520,745497),(1521,1396185707164614694),(1522,169328817618963),(1523,13578199813512034140207),(1524,175926021586989),(1525,21475344413),(1526,8191322758109136625814),(1527,14647174204573161676866),(1528,1153058407294886057),(1530,945890769034245238156711133275),(1531,1603422219597004868),(1532,5838675990),(1533,153933775577096),(1534,1121523315305283753),(1536,1144045709810909342),(1539,8670825501388973662362),(1540,1035930176997244978),(1541,188022327271443),(1542,8781695141206178521257),(1543,16949421711509181412519286739407257604),(1545,118789949816213272380178436),(1546,13577947662515201490992),(1547,202317522083881),(1548,1540292102368976935),(1549,69824827285529),(1550,170435509993527),(1551,7382851625),(1552,229254751510547),(1553,175925887361063),(1554,1261110160446144534),(1555,1148548761762881719),(1556,12819243180),(1557,1148547112294277310),(1558,14315092277748352286724),(1559,828762948696719423),(1561,24482555826290342481674244),(1563,130857387475110),(1564,8560226110537645736072),(1565,53881908641814),(1566,58830785101897),(1567,8080646800015889784982),(1568,20669898772),(1569,4899282969),(1571,7181205554),(1572,108209781791925588034134052),(1573,1148547113099509926),(1574,12685025454),(1575,8121049156),(1576,70730646913609997017358394),(1577,93700901641122298884218921),(1578,841892324332669875820286836740),(1581,1603410124566347844),(1583,188022327386179),(1584,193141617527008043445176549380),(1585,15503868082),(1586,9408830389920309264538),(1587,2883661),(1589,23690182676),(1592,11806952137353191014462),(1593,23891640325),(1594,927841590474686518),(1596,231451761541156),(1598,3137883),(1599,1612349146919657510),(1602,1603450796698271764),(1604,1144050657277575288),(1605,69825565540402),(1606,60480388087881),(1607,1148548761763037367),(1608,140201558532279),(1609,20669980701),(1610,990912328102305951),(1611,1062978719843868847),(1612,1148531167496462510),(1614,140201558532283),(1616,1117021362931138618),(1619,94909827262544455701856282),(1620,1035930177400332346),(1623,1071985367463542883),(1625,1153061707239121071),(1626,50582434381849),(1627,139648178307164),(1628,139650460352638),(1629,113262516879511),(1630,9408825884671951364297),(1631,136355146072132),(1633,128658296529007),(1634,1720503712999268458),(1635,188023401275459),(1636,3959873561),(1637,1071986469458526366),(1638,837769594772381754),(1639,126032804361338648038555674),(1640,9408879933363896836265),(1641,64685132263725575643144350),(1642,6174613529),(1645,1720501513976463487),(1648,8120729625),(1650,7785453845094555959446),(1651,8486340027008492027963),(1652,11806880069859118907424),(1653,11806952127454230577184),(1655,990912328102043799),(1658,126458804109511),(1661,8117553791813754970268),(1662,1035927976698961979),(1663,1387235140342431803),(1666,11806735954669432430646),(1667,69825901027369),(1669,8486340043503917629498),(1670,1144050657008746559),(1671,129205368479898),(1673,7181099049),(1674,1603381534177189939),(1677,1053942376886517823),(1680,128655075156022),(1681,59380205125687),(1682,1720503712730833002),(1683,12618626915188338131050),(1684,1261136548725604374),(1685,1261134349702316054),(1686,8523702345),(1687,1053952275243008106),(1688,1144045712696926382),(1690,139653681725608),(1695,113262516986039),(1697,210022157435007),(1701,13577857590521580322922),(1704,196819494387719),(1705,13208364209366475874383),(1706,21475344401),(1707,89470250856639041773010968),(1708,175926021677104),(1709,1189016826643021833),(1712,67103500542403732950991004),(1714,27716763707),(1715,441390150904635428),(1716,103366643761306),(1718,8670987630975558926500),(1720,229255557242954),(1721,131407344877727),(1722,13577857572929394262096),(1723,2454364695498945379501578557374468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108574 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ce2ab8433108d 0x10a640f8429107d 0x10a421983090cf5 0x200c3714309859e) (w 0x6c427a843589b6 0x2bec4b186230d02 0x1d8c25188fb09fa 0x24d441a86b903d6)) (q (w 0x1c2438588cf0db2 0x15740cf83770e06 0x160c50580671046 0x14c42148275083a) (w 0xb3c18485090b2a 0x1fa20f5c1ed08b6 0x267a184c7cd13aa 0x1c0c4418abb15ca))) (q (q (w 0x11f42ae8709126a 0x2ad42378ad509ea 0x157465f870b0d72 0x12046b244298612) (w 0x2a0c1f845798f92 0x4c400a87d30f1a 0xf8423a8341144e 0x2e2c46d83d300ee)) (q (w 0xa6411385791712 0x24d448f86b91a4e 0x157438487010e16 0x7ac212804b18a2) (w 0x318a0f5c45b082a 0x109616782350866 0x2082219c4c31819 0x1c0423e89b91aca)))) (q (q (q (w 0xfbc6b287b88af3 0x12dc25d8479061a 0x247c2bc84c302f6 0x3b233dc55d0e02) (w 0xdfc5c487f700fe 0x57454d8963102a 0x2d041f78299044e 0x1d3c3ea87bf12e6)) (q (w 0x220c0f6867b0e6a 0x1c0448f870311a6 0x14c42ae870d0b8e 0x157438586b9156a) (w 0x3b621281eb08b6 0x177c3d1830d0865 0x1f5c298847d1742 0x3b43f487c1044e))) (q (q (w 0x3b60f5845b084a 0x2c340d8850f0869 0x258c04b86230d02 0xfc43008b410b7a) (w 0x1b644418b6d07de 0x16b413a8701123e 0x13d4639891509fa 0x26e42ae8703119e)) (q (w 0x258c3358320884b 0x28943728afb0796 0xc0421287d3155e 0x16b427e891518e6) (w 0x20d438188cf09ea 0x157438586b90e12 0x1c2c35c8ab50c47 0x25c2d5467b8aba))))) (q (q (q (q (w 0x2a6c18e8963062a 0xfbc1f88857063e 0x1d3c3ea87e31682 0x220c467867b0e6a) (w 0x2ad4380891f0e06 0x19ee2ae870b0d72 0x5b4409468183da 0x16f43de86110132)) (q (w 0x2b945a08d6515da 0x1be648f8b6d07e2 0x1ee4300822715b9 0x13f463986f90e92) (w 0x13d44dc85ad149e 0x234c44188cf0e02 0x157438488350e06 0x1c2c35c8ab51046))) (q (q (w 0x2045c446f98aba 0x25cc5a08299044e 0x1d3c3ea87e30f7e 0x233c41186f90e6a) (w 0x247c38188d31106 0x1c2c35c8ab50e02 0x7b434080818aba 0x7ac19a841d0df3)) (q (w 0x10d20f5c45b01da 0x1764344862b0362 0x1b6427e8915005a 0x142c3bc8737119e) (w 0x1eca21ac4f50fca 0x22c0b188390bfa 0x1a7436683f11026 0xc7418f87790e6e)))) (q (q (q (w 0x17f628584811482 0x7b420e8a41086a 0x120422d87d713fa 0xb3c13a87e50a16) (w 0x3b40f587e90096 0x25c5ac40ed88b6 0x1e5c2e1894b02b2 0x24543db83010866)) (q (w 0x26e427a8b6f0b5a 0x1c1c23a409783da 0x5661e983131336 0x247c35c86e907de) (w 0x1b1c467844f08a2 0xcd45b783090d7e 0x1f5c3bc87510e6e 0x1e8a0f5c7e909ea))) (q (q (w 0x125421980990b86 0xdf418083f115f6 0x18b435c86bf061a 0x18344b285df100e) (w 0xc263bc87510456 0x151c41c821b1019 0x13d42858813139a 0x2bec48a8861063a)) (q (w 0x349c47d83ef07e2 0x294c38188cf070e 0x1c0448f8709106a 0x157438586b9156a) (w 0x170e26086f0870f 0xff2344c5a70b15 0x1bc63cb83fd87a6 0x11f448c84f511b1)))))) (q (q (q (q (q (w 0x169c2c5891903ce 0xb043c241e78b86 0x1ee405687a714d2 0x58c52b84ba8b17) (w 0x1b2448f86210316 0x1e5c24a821d0d7e 0x11f427a858b1042 0x162e25f85310f72)) (q (w 0x28a43c182ab1595 0x712383c5a714f6 0xc3438382ad0bbe 0xb0448c84790866) (w 0x2b4298817b12ee 0x21c449784ba815b 0xab42ef8551061a 0x177e32f879482f7))) (q (q (w 0xa120bdc47d02f5 0xab40bd879b0532 0x2b434489190bbe 0x14c40f384bf0b16) (w 0x5ee37887b6815b 0x117c23081810159 0x2b6076803308b6 0x56c56882ab0769)) (q (w 0x79e10e82270532 0xcc22f85c30f42 0xa1622d81810f7e 0x1e844b782c10f1d) (w 0x1dd43a7873503ce 0x2b414287d50f7e 0x3b40c0803308b6 0x1f0440487b8815b)))) (q (q (q (w 0x1f5c562879a81db 0x1e5c4108bca83cf 0x24943538794850b 0x187438188d3050a) (w 0xed6380880b0e12 0x14b41f7830d07f5 0xfee0568701123e 0x162e4c0829b16b1)) (q (w 0x1f140f3c4c303cd 0x170e25b830d14da 0xab438881631896 0x202c3848935090e) (w 0x2a122efc45b0e02 0x177c3d581850b86 0x14b441d83fb0f72 0x24d4056848708b6))) (q (q (w 0x1c421fdc55d0e12 0xab41868c4b02c6 0x202c3eb87b307de 0xab45a545c3923e) (w 0x130c53687cc8bbf 0x1f02344c487085a 0x1a22378c83b0bbe 0x1bc43d18cd1061a)) (q (w 0x1ecc2e186550cea 0x116c41d87c1090e 0x116c22f8a5c8b87 0x14b45428487096e) (w 0x1a9a33ac0ad030a 0xc3433a87a3066e 0x14b42e18185150a 0x1f5c056883b0f82))))) (q (q (q (q (w 0x15f20c2c3fb08b6 0xfbc1f880990136 0x1cac3de87b90f4e 0x11ec28a84a2866f) (w 0xab41bf898d1616 0x1d2457d83fb8456 0xfbc14187d30e5e 0x1c2441a870311a6)) (q (w 0x2ad419b870d0b8e 0x1c0448f870b0d72 0x2b441d804b0aba 0x2c2a141c45b03da) (w 0x4c4c68b4b181e 0x1c4404c809b0b87 0x7b43d782ad0456 0x1c342e3880b11a6))) (q (q (w 0xfc438188831142 0x1ae457d8701123e 0x174a33ac55d0e16 0x2e2c120837f1652) (w 0x26441f889190532 0x19d4378c31f063a 0x1c0c46988831142 0xcdc38685c71016)) (q (w 0x247c38586b9156a 0x20ec025855d0e02 0x4c22d81ed015a 0x1c4424f831a8ceb) (w 0x19d43e987ab055a 0x1ae455a83371016 0x1574380891f0e16 0x7b4056883b0096)))) (q (q (q (w 0x16aa141c28308b6 0x2a6c333896300e2 0x2bec18e847b10ae 0x1ef43dc80ed07e2) (w 0x220c467872b0e8a 0x2ad4380891f0e06 0x12c2ae870b0d72 0x2b422d81851076)) (q (w 0x1fc23d82f681db 0xa64113837f1712 0x1cbc3a482f795f6 0x234c46783ef0fa6) (w 0x247c38488350e06 0x2ad438685c70e02 0x19d62ae870b0d72 0x247c1f8808b02fd))) (q (q (w 0xbda383c55d0e02 0x4c38387d30e5e 0x234c46781ed0cea 0x171c38488350e06) (w 0x1c2c35c8ab50e1a 0x20ec22d804b0aba 0x61407680ad0506 0x4bc5df8c4a81db)) (q (w 0x118422f845b0416 0x10b20c2c033090e 0x2f02141c4870982 0x3b401981850b4e) (w 0x304a02ac055015a 0x27415785ef131a 0xfbc03f831f0ba6 0x1ae42e3824107e2))))))) (q (q (q (q (q (q (w 0x2e2c44188d3123e 0x1c04385870d0c9a 0x27f42b082990e06 0x8746ab40ad844e) (w 0x25c3df40ed8b9e 0x294c38188cf0ac6 0x1ae457d8b6d0e12 0xfbc18683f10e16)) (q (w 0x32bc2b08701123e 0xfbc55a830d1896 0x220c48f86b91142 0x158438187010e16) (w 0x32bc6b240978a62 0x247c1f7830d1896 0x25c3d3855d0e02 0x177c3d140978a62))) (q (q (w 0x171c28187e90d12 0xfbc35086a5126a 0x1ecc1d887c10456 0x1f320c2c96b05a6) (w 0x32bc27a81eb0612 0x6141868c4b0fd2 0xec404b87c10f66 0x25ac169820b0a62)) (q (w 0xb8a04bc3ed00aa 0x355463088150536 0xb8c0e4827a830b 0x3ec0c2429b8536) (w 0xbde1c58c38830b 0x20d440585971321 0xc262b287090e02 0x7b41c383350d01)))) (q (q (q (w 0x1542d2438787da 0x25c20e8386885b 0x13e45ac43879076 0x2d0421a445b95ae) (w 0x9d452085fd1106 0x10d63f284810a16 0x20ec16783870fd2 0xe1e04b81ed083a)) (q (w 0x15743808d650f79 0x1bb43fb445f9046 0xc5c1f686f888c3 0x1c2449a841d08be) (w 0xfb41c3804b0aba 0x170c1f7445f812e 0x261c14c8af9175e 0x1ef43d782ad124a))) (q (q (w 0xcda281c9190ee2 0xfb455a83ef0de2 0x202c469850316da 0x1c2c35c8701123e) (w 0x220c450870d0b8e 0x1fda19bc55d0e06 0x16fa0c2c8a1030a 0x11ec2b1cc210afa)) (q (w 0x16fe44188a10f4e 0x117c296893d066d 0x25c1c380550096 0x1f8a04bc1ed07da) (w 0x193a19bc771084a 0x267a1c3c7af0456 0x3f44b181d703a6 0x157438188831142))))) (q (q (q (q (w 0xf2c5038b5881fb 0x1b9457985bd12c6 0x1ccc4dc85ad09fa 0x2bdc112874d0ee2) (w 0x1f8c0f687af044a 0x22c0538d2a83a7 0x232c0e9823104c6 0x233c4698a531016)) (q (w 0x1c0c38487010e16 0x28ec2b085090ba2 0x25c02780530fa6 0x1541d882cf1076) (w 0x233c5b7862283a7 0x1f540ebc5610e06 0x20ec0f6841d0ed2 0x117e02a80970762))) (q (q (w 0x282428e81e10f41 0xe7426380c10186 0xd8c20189c90156 0x13c41184a3061a) (w 0x15441d83dd0762 0xb3c51d850900a6 0x294c41a845f03c3 0x117e0e985610e12)) (q (w 0x4dc09a845b1399 0x1f546698ce90f36 0x13c029872f0e92 0x2b0c308445b83da) (w 0x12945b8818702da 0x29c23c890b04e6 0x20d42e3845b1462 0x1c34467888314a6)))) (q (q (q (w 0xa5c2b087030e12 0x17440de802f04c6 0x92461382310a12 0x13c02981d308be) (w 0x15441d809703da 0x2c0c4b341bd859e 0xb4c3d5822b0ac2 0xc6a0e9c7b912d6)) (q (w 0x74c22dc7d30902 0x25c02a87d50f72 0x2dbc3db41d3837a 0x233c32489cf08bf) (w 0x128406985610e06 0xcac2ae8709126a 0xdc0ce8363061a 0x14c02a896b0556))) (q (q (w 0x14760e983dd037a 0x117c512830d1391 0x233c1ee804f0f7a 0x170e38488350e06) (w 0x177e4a0835b0931 0x1c0c3d7822b0ccd 0x17f428585de8bfb 0x15402788230b86)) (q (w 0x74c28e87030db2 0x1e3a2e1c55d037a 0x1014198840f1596 0x202c127808b06c6) (w 0x8ac2ae82ad0e02 0x14c2e187bf0f62 0x74c02a851d07ba 0x35c438145c3837a)))))) (q (q (q (q (q (w 0x24f449f835b0a12 0x6f40e983dd0b86 0x34a22efc04f00aa 0xc341b1808b014e) (w 0x24f428488230946 0x177c41a88cb0fc6 0x14742ae87090e16 0x74e02a81d30b86)) (q (w 0x1a8c10e858b1295 0x1c343cd8a530b8e 0xcbc2ae84c30e12 0x1cbc3a487b90f56) (w 0x1eda28ec1ed00a6 0x113c2ec458b94da 0x2d640d9862b08de 0x2aec14c837f04f6))) (q (q (w 0x19242c58d550536 0x1c2c35c8709126a 0x234c435870d0b8e 0x88c069855d0e06) (w 0xf741958a310876 0x3c422a84f30a3a 0x12f44e884eb061a 0x2254155820b040e)) (q (w 0x25c0f6896b090e 0x14b449e84cf037a 0xc6a0d9c05503a6 0x10641a7427b88f6) (w 0xc6e1c6838b05ee 0xd3e3dc827b0fa5 0x10660de80970366 0x2d4c0d0801f04e1)))) (q (q (q (w 0x15640aa88210f6e 0x332c279899f12b2 0x233c02780530916 0x1ef42ae847b0e06) (w 0x28ec105820107ba 0x24f40d9807d0832 0x1540de81d30a5a 0x22c062840484e3)) (q (w 0x31c41278b530342 0x51411187af19fe 0xd8c18683fa818b 0x1c4412780110116) (w 0xb0a0a2cd5503da 0x5143a1829917ca 0x1c2441a88cf1aaa 0x1c342e387011016))) (q (q (w 0x157c38188d310d6 0x234c40585c7018a 0x157c38187010e1a 0x13cc07885590446) (w 0x14c2458ccb13a2 0xf7403e893d009e 0x81c100820b0556 0x31602a852d1476)) (q (w 0x10620a2cacb0f05 0x6f40e981b3018a 0xdc0bf40c584e2 0x20d40f0417f80a6) (w 0x25c3f287d714a6 0x68602a83b1018a 0x22c50f85db0b79 0x1a4420282970daa))))) (q (q (q (q (w 0x103c06986ff144a 0x27243c8819d061a 0x30f460f87cd18aa 0x1d4439b804f09ea) (w 0x12041ee80530ef2 0x1f9441d87e90a16 0x18d457b83b10f66 0x8940d086950bf6)) (q (w 0x15404b87d70f66 0x27ac24a41a1818a 0x233c46989f50dc6 0x1e444b685f709ea) (w 0x98c14b808b014e 0x8240d0823103fa 0x1f942d284810ba2 0x20ec1d882cf0fd2))) (q (q (w 0x1de43a8804f00a6 0x31402a80970fae 0xcac01b83628343 0x29b20d9c3dd00a6) (w 0x1b1c1b18869061a 0x6cc3e68b6f006e 0x6ce3f483dd00a6 0x103c0decacb0f21)) (q (w 0x1f3401b840503a7 0x11f40d987e5187a 0x1ecc15683dd00a6 0x25c3eb87c10fd2) (w 0x6ce06281a100aa 0x34c14c8b2d0ced 0x11543e6843b14da 0x312c4e8830d0656)))) (q (q (q (w 0x82c3e083dd090e 0x7862968a3b040e 0x332c3d184f30cf9 0xd8c06080c300c2) (w 0x14c0e683310836 0x1f42968a3b009e 0x6cc0f087e508f6 0x1f043d9822b055a)) (q (w 0x15404b87d70342 0xab40e94061818a 0x25c3eb87c10f66 0x73603081a1018a) (w 0x1ecc629816909a1 0x4e430742018fca 0x8043d1801f0f22 0xe2c1c68359002a))) (q (q (w 0x734202808b01ce 0x78403e83dd061a 0x1ecc11582ad0366 0x25c3eb81a10f82) (w 0x6ce0308055018a 0x1840d981d30805 0x1f043d982ad07ba 0x3143eb80550342)) (q (w 0x14b40bf4061812e 0x1f5c1ee8061127a 0x3140d08055012e 0xcc2988a3680c3) (w 0x163a030c05500c2 0x14bc03240979a42 0x5fe075819c818b 0x16942978061018a)))))))) (q (q (q (q (q (q (q (w 0xc4c62d41a180aa 0x179c1828a6d0b32 0x137c3e541b396e2 0x114421441b38366) (w 0x294c49a8abb0366 0x1c0c38488cf0db2 0x1f320e6c1110aba 0x7340e9c7e90792)) (q (w 0xd6c1ba81ab06ee 0x1940758287052a 0x6842ab850900c2 0x73602a85a50a5e) (w 0x157438186d909bd 0x130c0f0c8990dee 0x8040d181e08403 0x52414b82a7015e))) (q (q (w 0x87c1ad81ab0286 0x20941438295051e 0x142403080c501d6 0x6842ab80550b4a) (w 0xa2463140af839a 0x50c108843a8287 0x12820a1c055015e 0x157438489351372)) (q (w 0x1ecc30587908343 0x66406581a10fae 0xa2c09d815302aa 0xedc14380e9020a) (w 0x2c40bb84bd061a 0x50c2a9855700ca 0x2bc16882ab00c2 0x32e02a84cd082a)))) (q (q (q (w 0x41624481770815 0x686168814380ca 0x13d45b7867d0f31 0x10f20d1cd2f08fa) (w 0x73607484550d96 0x9413789bd0345 0x157438188cf0342 0x1940e6813b082a)) (q (w 0x18402a80af05a2 0x4ec0f587cc8277 0xb4403080c50196 0x130c0a140cb815e) (w 0x182c3c0413b80c2 0x252c066879b0f2a 0x50e1e2834b069a 0x10dc1b58a0b0525))) (q (q (w 0x6840a183c28343 0x122425e8149143a 0x1c2452980b1046a 0x122409940b18652) (w 0x2c62ae84f50162 0x8945b48a870629 0x1e8407d89870542 0x2c43ea88990f62)) (q (w 0xb441558c9d073e 0x202c3818883119e 0x9bc38685c70e02 0x32c09d80610aba) (w 0x4ce02a80af05a2 0x1bac15082a30b81 0x1cdc3618bc70cb2 0x1e8c10e87b30ea2))))) (q (q (q (q (w 0x1fa4288847d09ea 0x32c09d82ab0266 0x2d62099c0af05a2 0x35d412682a102ca) (w 0x2d0411288990f42 0x32741c48b6d0162 0x220c529880b123e 0x24ac38187090e02)) (q (w 0xaac4ce826f0aba 0x32c09d891100c2 0x4cc02a80af05a2 0xb44065813b0df6) (w 0x1840628133015e 0x1e1a057c0af05a2 0x2d040d940b18272 0x1b6452989351576))) (q (q (w 0x1c0c38488cf1106 0x1e22062c1d30aca 0xfcc485876918aa 0x220c469891f1196) (w 0x158438187010e16 0xb7436d84da8197 0x1de43f4879109ea 0xc6c18680cb0e6e)) (q (w 0xd6c06283350986 0x22c0518273030e 0x26c41438377005e 0xa5450581ab0292) (w 0x19408880eb11e2 0xb3411885090a5e 0x15403080af184e 0x31628786e4815f)))) (q (q (q (w 0x356410b8b591616 0x2aec43588cf08be 0x35544c68709126a 0x246457b870d0b8e) (w 0x32e2b0870311a6 0xc4c54d82170309 0x1efc25087cb1ab2 0x220c6aa80cb0faa)) (q (w 0x2aec38685c70e06 0x32e2b08709126a 0x130c329855314b1 0x2ee42bc87be8267) (w 0x12f43568347019e 0x24641da8163096e 0x9bc2b0870311a6 0x32c09984b10aa6))) (q (q (w 0x169415582d70222 0x1efa067c06100aa 0x32c156813388be 0x233c04b80650222) (w 0x2d62065c5610e06 0x1b9427e854703e6 0x27743a4413b89ea 0x1ec20a1c013001e)) (q (w 0x50c09d87bf055a 0x1b9461985468277 0x294c0a181a189ea 0x84c48d41a38e12) (w 0x3564388801f02aa 0x1efc3d8882b12e6 0x2bdc09d898d0346 0x202c3848a53119e)))))) (q (q (q (q (q (w 0x21ac38685c70e02 0x24642b0870311a6 0x4ec4c681a28367 0x1c0c46988cf15ee) (w 0x1c342e3870914a6 0x130c0d9413b8ac2 0x4ec3df82991132 0x142406580650222)) (q (w 0x1c0c469886b019e 0x184c03089190ac2 0xbf43fb40cb80aa 0x3ec0d088150a22) (w 0x247c3848a531106 0x31cc48a8d550e02 0x263c38188cf09ea 0x158438685c71372))) (q (q (w 0x2a1c17e8184819f 0x32a09dc22b055a 0x10c41f740cb815e 0x93c09d809909aa) (w 0x15442e38871055a 0x1b6c306862d1122 0x2dbc0d1c22b0c12 0x17ac448882d1536)) (q (w 0x8ac23e84f50c1a 0x1fa43d987c10222 0x1d443bc80650fae 0x126c03080cb0e6e) (w 0x32e05780550c26 0xfba0d9cc0b0b55 0xb433981cd8646 0x3ec5b78301131e)))) (q (q (q (w 0x1efc65089b91536 0x220c467872b0f72 0x3554380891f0e06 0xb62b0870d0b8e) (w 0x2e2403582170909 0xdfc4e78d591aca 0x74e6aa82270532 0x74a0f0c17d13ed)) (q (w 0x192444188a116da 0x171c380891f0e06 0x74e1cf85610e1a 0x1c040e98b031ac9) (w 0x35dc6ac41d38ac2 0x3ec113837f131a 0x220c0e987350e9e 0x35541cf870311a6))) (q (q (w 0xb42b0870d0b8e 0xe7c29785a50556 0xb605780550936 0x151c1e58b4118c1) (w 0x1efc27a89150dca 0x74e39587450ec2 0x11f442682770fe9 0x7ae2b087030db2)) (q (w 0x4c00783f30e91 0x169428481ea83e7 0x1e3c0be8bd483d7 0x1cd4353896f0f42) (w 0x7ac100c7d50eea 0x7cc16a870311a6 0x7ae2b08701123e 0xf2c35781af163d))))) (q (q (q (q (w 0x313c3728499109a 0x7cc08887030db2 0x171c6aa8701123e 0x7ac10085610e1a) (w 0x169428481d303e6 0xb4032811105aa 0x220c4698a53123e 0x1c0c3848701119e)) (q (w 0x154030841d0ac2 0xc2a016c0cb015e 0x168c3e68b6f0cf2 0x1cdc1cf852f03c2) (w 0x1e420d7c7790ea2 0x6bc0328bd512de 0x1de43a8873702fa 0x18402a865f0f46))) (q (q (w 0xb43eb87e90f82 0x27c2016c0cb015e 0x10c21240af82d6 0x1c342e38d55019e) (w 0x142c19b40438ac2 0x85c33d40cb83fe 0x233c27a8b6f0a8e 0x15843848a530e06)) (q (w 0x7cc20e80430196 0xb42b08701123e 0x15140808c608087 0x32e5b888a10a8e) (w 0x1fdc06584f7158d 0x2dc44508389056a 0x86c27c8546819f 0x1da420e81d68203)))) (q (q (q (w 0x1c2441a881302d6 0x10c3d587d30aba 0xe1c3de41af805a 0x11820e9c55d0e06) (w 0x220c450838902d6 0x20d443088130e06 0x142c5b88701123e 0x75e2ae870914a6)) (q (w 0x8bc2d986850241 0x21840eb87a70cce 0x74c28584810b2e 0x1b6441a891f1142) (w 0x1c2438088cf1106 0x4862ae81430e06 0x4840e9c45b0f71 0x486016841d035e))) (q (q (w 0x1dd439a88230ac5 0x1f8c28b81af8fc6 0x247c1c487030e16 0x1c0a0ebc5610e02) (w 0x247c1c4870b035e 0xad447f41af8e02 0x1f8c0eb81af02d6 0x1c044058709106a)) (q (w 0x4843ea87b10ac2 0x21540324121805a 0x38c03a41af8a6e 0x245404c807f0b76) (w 0x1de439b835310ae 0xe2411288cf0fca 0x2d040258275083a 0x1fda03ac7d71106))))))) (q (q (q (q (q (q (w 0x6fc4c3857d03ba 0x20d44388101144a 0x1d435086a514a6 0x1f5c3bc87510e6e) (w 0x220c1cf87e50a16 0x2804375810080eb 0x42cb816b163a 0x33c2858aab049a)) (q (w 0x2d0411283890a16 0x13ec2a24001873e 0x4040df8b590fee 0x1a6431c8af70a16) (w 0x1d4439b82250002 0x1840d7839f0ef2 0x1fa43f2838900aa 0x18f434e86cd0dd2))) (q (q (w 0x1f5c3d987e900ea 0xb4090804b035e 0x29e2000c05500c2 0x46c13182e5052e) (w 0xb3409a83f10116 0x171c380891f0462 0x68203ac5610e1a 0x294c3a687330202)) (q (w 0x1c0c4418b410e12 0x14243f180750ac2 0x204203ac055184e 0x208c42b8a9b151e) (w 0x2d043a78735119e 0x10c2ae87031106 0x20d42cb8a5316e2 0x1d4284855d0e12)))) (q (q (q (w 0xb40008055184e 0x1e24132899c8087 0xbc131808b12da 0x20d44658c7f02c6) (w 0x1f4c2b087090e16 0x8c428480430faa 0xb402a8c27059a 0x201403240438002)) (q (w 0x19b40e640758a6e 0x2dbc11783010c76 0x1d34399864f0b5a 0x1c0448f88cf0fc6) (w 0xe7c3de855d0e06 0x1d602a806100ea 0x1c2427a81b90101 0x2b2040c41d0aba))) (q (q (w 0x1c0c44188a10286 0x2043df87750aba 0xb4124804300ea 0x3e445f40758002) (w 0x1d40e987d48103 0x309a021c02d0086 0x58c01740758a6e 0x28043c8881304ca)) (q (w 0x17ec31a86eb18aa 0x6e43d185470d2a 0xcd427a8c1f042e 0x1de439b8067086a) (w 0xb343f287e90fae 0x1546138509083a 0x10c000802d0096 0xb60d989628003))))) (q (q (q (q (w 0x213a021c0eb1a1d 0x2154032806786e2 0x2b602a800100c2 0x3264030804300c9) (w 0x2b429580610087 0x14ac03340ad8002 0xa6a021c04300cf 0x16dc016860701c2)) (q (w 0x33e115824f0132 0x17a42a4831918c1 0x33c23f830107c6 0x3ec3248a9b0276) (w 0x1ef43d78cfd1106 0x33e44188a10ee2 0x38e15682b50b7d 0x38c3888c190611))) (q (q (w 0x220c450880b0e16 0x1c0448f88610e06 0x1a3422041218aba 0x27fc380413b992a) (w 0x307462541a18ac2 0x1584380880b0342 0x2b468287a68367 0x41558c4b02ee)) (q (w 0x157438685c70342 0x421682ab0366 0x540b4818e8343 0x1edc18d82f70f2e) (w 0x218418b8a9b18c2 0x107406741b38f7a 0x48403082d70222 0xaac07d8d550366)))) (q (q (q (w 0x1f409d835b0222 0x24d430e8a530286 0x1c0448f880b0e12 0x220c450870d0b8e) (w 0xb5c5db855d0e06 0x2b4000805500c2 0x8740b3818e8367 0xbdc3ca8015030a)) (q (w 0xc5c54d87a90636 0x1d743d787a710c2 0x24d448f85c70366 0x1c0438688830c3a) (w 0x15740a187030e12 0x2edc09d81110556 0x1f4000806105ae 0x68419980ad00aa))) (q (q (w 0x8b4524407d885a 0x165c4f880e30ff6 0x1c0c3b087bd10c2 0x202c38488350e16) (w 0x1574380891f0712 0xda42808ad281c7 0x11406788a10196 0x3ec0908a9b0a06)) (q (w 0x294c46982ad1aaa 0x1c342e3880b0e12 0x38c380891f0712 0x157438188831142) (w 0x140409b8814808b 0x5b410e887705d2 0x17842ee886f01fa 0x50c38685c70fee)))))) (q (q (q (q (q (w 0x2a6c088875d1142 0x32e2ae87031106 0x32c15781f109c9 0x31d443089f108f6) (w 0x107402287af0f4e 0x1c2441a8509099e 0x50c2ae8701123e 0x1f42928061015a)) (q (w 0xb5403240458002 0x323a065ca7300fb 0x9943c640cf80aa 0x1dc4217818912de) (w 0x15403080cb0f7a 0x3f6030806481c7 0x39e073842b19dd 0x39c273819302a5))) (q (q (w 0x22c051848b184a 0x14244f8816304c6 0x33c07180fd0466 0x1c2441a88d3015a) (w 0x22840a1870b1196 0x1142ae87031106 0x18403e800100aa 0x79c1974045808a)) (q (w 0x24940b184bd096e 0x1ee41158525090e 0x1574380880b069e 0x11400080ad0f56) (w 0x2b413d87b880fb 0x18403e80cb0fa6 0x116022800100aa 0x24d42c582270501)))) (q (q (q (w 0x157438187090c92 0x34c186832900fb 0x15dc0d58c65117a 0xaac2438a8d09e2) (w 0xdc42d28a190b3a 0x1142958055015a 0x8a40af40a38002 0x2a6c42b8b411812)) (q (w 0x233c0a187610f7a 0x220c4508701123e 0x35da067c55d0e06 0xdfc6ac898d1aaa) (w 0x228446982271682 0x1c0c441870d0b8e 0x14ac2d282ab0aba 0x50c0678055073e))) (q (q (w 0x2b402280a3069e 0x145c05740458002 0x234c0e583e28147 0x297425e40af9106) (w 0x2d2c0b187a3096e 0x8ac31e8657124a 0x5dc49885e8819f 0x18044b185ab17ae)) (q (w 0x2a6c35387a302ba 0x121c3bc87510e6e 0x234c11f82411106 0x147c0678baf0532) (w 0x8ac24387d70532 0x1f0409d835b0f66 0x19409282ab0a4a 0x12c03080cb14e6))))) (q (q (q (q (w 0x40568055008a 0xa640698cce819f 0x29b46328677044e 0x6ac15587c10aee) (w 0xca43e6837109e2 0x13c40a484bd061a 0x16740678371151a 0x12c5398525090e)) (q (w 0x15400080ad008a 0x232c26f8d288003 0x157c381870b0db2 0x294045835b0a12) (w 0xa440d5882f1136 0xf7421d84410af6 0x28ec03280eb0b42 0x327402a80610002))) (q (q (w 0xa9464e8a5e808b 0x1eda025c3dd160e 0x25a056c7bf0792 0x192405689cf055a) (w 0x34c19585610e06 0xf7401b819d06c6 0x15429b8509008a 0xde03080011476)) (q (w 0x14dc01b8bd31361 0xde03080011476 0x4a4092886706c5 0x19401b804587ba) (w 0xde02a800100c2 0x24d42e388e10b15 0x1c2438688d30c92 0xc3419585610e06)))) (q (q (q (w 0xd8c40f857b0aee 0x178c15581291286 0x12c1ee806514e6 0x1540308001006e) (w 0x1ef2071c331019f 0x33f463840e78d82 0x39e07386c10243 0x39a092c0a517d9)) (q (w 0x4942af870d0b8e 0xf74032830d01c6 0x28ec28480610096 0x33c01b80550002) (w 0x30944ca89f281c7 0x1c04385880b1196 0x22c052855f1232 0x12c03280e31136))) (q (q (w 0xdc02a800100c2 0x2a4198836281c7 0x33c03280e30277 0x8820a1c0610002) (w 0x9cc0b181870956 0x494119825d04c6 0x20d44658143066a 0x1c24385888311a6)) (q (w 0xd8c186855d0e06 0xf7403280e30152 0x142402a80cf00c2 0x202071c0011476) (w 0x11ec6a8846f0a82 0x20d463880e70a2e 0x1c342e386b90e12 0xaac2af870b1216))))))))) (q (q (q (q (q (q (q (q (w 0x207c0e3830d0886 0xcc409282d51286 0xdc02580cf06c6 0x18403280e30252) (w 0xde000805507ba 0x15401b82030c25 0x96461b404b8002 0xcb429783630096)) (q (w 0x12e01b8001172e 0x2df42b484f50f41 0x28240b180c10186 0x67c25283630806) (w 0x18451d8509077e 0x20d4263882307ba 0x154025855d0e12 0x1dfa061c0370002))) (q (q (w 0x33e18684a1144a 0xaac0678a3d06c5 0x24d441a880b0186 0xe742ae87090e02) (w 0x32f2061c0010096 0xdc00080c3081e 0x33e20d81968187 0x30c06783271391)) (q (w 0x14400083dd00aa 0x7f2061c04b006e 0x10e440f857b036e 0xb3461385a10776) (w 0x30c01b800107ba 0x86463840cf80aa 0x1b6446585c71a52 0x1574381870b0e1a)))) (q (q (q (w 0xedc1b1808b014e 0x28ec155893f06b6 0x12c06180cf136a 0x402a805107ba) (w 0x6ac03e404b806e 0xaac186832709da 0x19c4d780d30aee 0x1d6c45187ff1856)) (q (w 0xf74025852b06e2 0x28ea01bc0370002 0x24fa025c9b51432 0x5fc0324067876e) (w 0x1f3203ec3dd065a 0x1f940d78c3d064e 0x10c3f4847d00fa 0x17dc36c84da80fb))) (q (q (w 0x15ec148896d0356 0x110421d879106b6 0x3ac04880a50a12 0x22c1ee82d11066) (w 0x30f44e487cc8123 0xd8c04882030fca 0x11f41ee84f500fa 0x18402a80430fd2)) (q (w 0x1d203ec0370002 0x132203ac0651726 0xefc21c83630886 0xf7402180750776) (w 0x18402a807d184e 0x20a021c0370002 0x171c05b847710b6 0x1b840e385f90d72))))) (q (q (q (q (w 0x110c40f86db0dbe 0x2e541ad843b0932 0xd8c4d781390116 0x1f34092832b0f22) (w 0x1d4439b83dd0792 0x1fa402187b30222 0x11451d85370a12 0x154000806100ca)) (q (w 0x2a44d84075806e 0x11451d853700ea 0x4030805500ca 0x1441ee806680eb) (w 0xd8c05381bc80cf 0x28ec155804b00ce 0x402a8075136a 0x12e01b80430f82))) (q (q (w 0xa6433b864904f9 0x27443e681ab14da 0xd8c22a830d0656 0x121c15581291286) (w 0x1f041ee8a730a4a 0x15dc301406780ca 0x28ec2ce8943103e 0x6f203ac06507ba)) (q (w 0x21a453687cd024a 0x1d428484a30da6 0x1f9403283dd08f6 0xab4186822b00ce) (w 0x1e42033c7b30f82 0x19c1b180a51992 0x19e03287c10f66 0x214113885d094d)))) (q (q (q (w 0x8cc5d981630532 0x11ec09d81250f22 0xc343f287c107ba 0x28ec28480a906c6) (w 0x19403380cb05aa 0xdc000806100aa 0x29b2033c04b0086 0x89c3e681ab10da)) (q (w 0xc3419384ed0532 0xaac4d780d30aee 0xdc43ad88a30ffe 0x12c0338c2b0a56) (w 0x10c3e0800107ba 0xc1c0d14001806e 0x1d5423e84f5170a 0x1e243c787250e7e))) (q (q (w 0x265c0e240378456 0x325201bc335006e 0x10e2bf858303d2 0x2c640a280370886) (w 0xd0c08882ab0936 0x15b4476832f1602 0x214402282d5095e 0x16840198a370a4a)) (q (w 0x40c080550b4e 0x169c47680fc806f 0x12e000803300aa 0x23b40c080610965) (w 0xb540198a370a4a 0x42d385a10096 0x2c842d5406180aa 0x7cc07d89630602)))))) (q (q (q (q (q (w 0x228454d83e31086 0x220c30e862d0cb2 0x18f432086430c7e 0x12e40b18911124a) (w 0x241413680c90ad6 0x207c22a81c70112 0x4a415589190a0e 0x2b40128553023e)) (q (w 0x18401b884b0302 0x168402582d50a12 0x15451b85250b4e 0xf5c4ec80010066) (w 0x10c2218453072e 0x169c47685a11096 0xcc02a8a370a4a 0x11402580370002))) (q (q (w 0x28dc2d085250096 0x401980550b4e 0xde16685a08003 0xd02021c62b0361) (w 0x143424c4045802a 0x138c09380648097 0x155420584b70a52 0xfba02ac14b0aae)) (q (w 0x185431d80470632 0x42a030c16f0c22 0x89c14c879311c6 0x5f43d240678f86) (w 0xba4155821d04c2 0x195c0da8139134e 0x1e4c019810b11a6 0x22c3e18299044e)))) (q (q (q (w 0x111465b406780ce 0x1f606881b480eb 0x9ac03ac0750fc1 0x20c135807c8107) (w 0x2ff4019407d84ce 0x2a4423b408380fa 0x220c49a86b30682 0x209c3ec40898d2a)) (q (w 0x5a44228a088123 0x2b61cd84568153 0x2de233800108d5 0xf8a061c42706e9) (w 0x3045be40c9888a 0x2ff40be8b430982 0x33e26083948197 0x13042b740e3890e))) (q (q (w 0x16ac151896281cf 0x199c123822901d7 0xbac19040fb91a6 0x34456787e081fb) (w 0x29ac4a682270f86 0x29c066410b8c66 0x110c5b38b04823f 0x19e41f383e3047a)) (q (w 0x1f82092c29714d6 0x29ac24d80330192 0xa5c02680188193 0x110c57685850b9a) (w 0x1df439c84f307c6 0x2e62093c63314d6 0x124c5a083e71536 0x1e945c887b5024e))))) (q (q (q (q (w 0x1ce40aa815b02ba 0x29ac33c877d0ea6 0x2e641f34015802a 0x216427f85011682) (w 0xd043f38015160a 0x1d4c39c83d30192 0x19e45228a6b0efa 0x26da00ac3350ebe)) (q (w 0x49e5eb80c989fe 0x25ea00ac0151175 0x2cf43d34129959a 0x2bf44bc413b8f06) (w 0xae415f41438532 0x8940a141459166 0x15e02b80bc8287 0x1e220a4c8650e21))) (q (q (w 0xae43d6414b93ca 0x2ae44328ccc82a7 0x57e2ff80ba82ab 0x59e2a9817714f9) (w 0x5b63d78a150f69 0x3d609b80f505d1 0x5fe3b680010ef9 0x2b20c2caa70b11)) (q (w 0x27a43c3418f935a 0x1f1c222880f0327 0x65e3cc84c10002 0x20cc16788ef00c9) (w 0x197c0bd85090b3e 0x178c3e58187183e 0x2f843e3417b832e 0x1f3c3c383eb01a2)))) (q (q (q (w 0x2da45cc8242832f 0x18cc30482a10546 0x89438d8ad10cf2 0x8740ad82b91166) (w 0x1e6456087a9033b 0x65c208856d0982 0x1cb43b287470f9e 0x4ac22e417b82f6)) (q (w 0x169c0cb419f8802 0x68e04581448343 0xd601a81bb13a1 0x2b3a0d7c9db1165) (w 0x2220d9c6b514d6 0x294c60b41b589fe 0x19141f841b78e3a 0x6f60ad818a8377))) (q (q (w 0x87a0dfc4451115 0x13d43e541c783c6 0x7362228a108397 0x1f4a0e9c3b3028d) (w 0x271c3d441d7942a 0x1e3c4f687b083bb 0x78e182878683c3 0x16820f3c05305b5)) (q (w 0x7a650c859f0782 0x16320f5c5890f69 0x1d0a0f8c58903fe 0x7fe00780111316) (w 0x1632100cb470e35 0x58c2d842038b8a 0x192103c5090972 0x118c232832b0866))))))) (q (q (q (q (q (q (w 0x4244008a8c8417 0xdc422c83dd0872 0x11143d642119146 0x1e4c0dd87888427) (w 0x8860c1845c8433 0x8b63c9850d0f1d 0x67e203819f0805 0x2832117c1c31ad1)) (q (w 0x1194032423d844a 0x23bc2d08a2904c3 0x1e2a137c8ef193a 0x271c0bd427193d2) (w 0xae42c6871f0d72 0x110c4bf826f196e 0x2aa20bdc0e704d6 0x1994333842105de))) (q (q (w 0x8d41ef8c6284e7 0x5ee0c0817b04ef 0x9ee3c689ed0fa5 0xa06467888315fd) (w 0x18f434e8cc71555 0x1d5439f82b6850f 0x9ec4f487890e4a 0x1e1a13dc17b0886)) (q (w 0x25fc144c9e91422 0x1f1213dc44304f6 0x1d1c39687c9056e 0x29ec5e88a110eca) (w 0x5ee221817b04f6 0x7e448f85d307e1 0xa840ec86bf0a8e 0x19e437588570a02)))) (q (q (q (w 0xc042de881110ae 0xf446308b2107c6 0x7e64d983cb0922 0x145c50d82cd1829) (w 0x215c0458b5904ba 0x247c4168a5307e2 0x7e4347869510f6 0x26cc1e883cb18c2)) (q (w 0x27f44f482310922 0x97416687ce83f3 0xfc4180808b030a 0x248443d83e507c6) (w 0x1ad435986b114d6 0x1f14118826703f2 0x1d1c39687c70f52 0x5ec2218a110eca))) (q (q (w 0x7343e441858302 0x6040c281f98fb6 0x9ee4f48782830b 0x105a145ca7b17e2) (w 0x1304073856d04d6 0x5ec221828b030a 0x616508819682f7 0x2f444bf84430511)) (q (w 0x2484559417b82f6 0x1c6c38c83010132 0x22cc0d789fd028a 0xa2e4f487888513) (w 0x11bc06f83a10d05 0x7fc13942918922 0xa4435a863f130e 0x108420f82ef06f6))))) (q (q (q (q (w 0x228433282250cce 0x220c5a08b2107c6 0x17ca139c2750886 0x1bc08b809f05ea) (w 0x199c04fc421083e 0x1cbc3a487d9028a 0x169c221866504e6 0x1f62139c22502f6)) (q (w 0x22cc1a842939166 0x11c4045813114ea 0x1acc38c829307e2 0x169c05982730d3a) (w 0xc8a139c44302f6 0x26341d182f30cde 0x317c4e38c6708de 0x248435c85c707de))) (q (q (w 0x1c6c38f87210c7e 0x220c46983e31166 0x1f844fe82b91636 0x9cc398876d0fa2) (w 0x110c0bd85a7044a 0x319c14842738302 0x2c8462f8421083e 0x248433286b907c6)) (q (w 0x1c6c38c871f14d6 0xe3c4be429193fa 0x121c28484e9096a 0xa440b681eb0982) (w 0x9cc3d687ab0f62 0x169c2bb844304ea 0x2fd20f5c18102f6 0x271c14886b30cca)))) (q (q (q (w 0x1f6c3e987c90fce 0xa4450a427384ea 0x1f1a148c8270f9e 0x75a148c291104e) (w 0x1f643e289c711ce 0x75e13a82730522 0x75c065c26b0195 0x7ac11883cd0582)) (q (w 0x5ec2d3857b0886 0x5e412e41d78302 0x1f3c483808b0cb6 0x26920bcc231104e) (w 0x1f9c0f5c9c711ce 0x2de20bcc1790f92 0x133c3ec87c5178a 0xb04065817904e7))) (q (q (w 0x169c2218231079a 0x32e0eb826b02f6 0x1f1c3d482890f9d 0x1f9a0bcc7470e5a) (w 0x1d343ed87af0512 0x9cc0bc88270e66 0x169c22182750582 0x32c0eb818102f6)) (q (w 0x1ed40f587a884e7 0x5e64ea817883d7 0xa261498bc50f89 0x110c13a81eb02f2) (w 0x1aa40c0817b0b4e 0x9ac0eb80cb04e6 0x2a54289878c8197 0xae44f4827b04ce)))))) (q (q (q (q (q (w 0x5e62c4858d0556 0xf8c2108c5f0b91 0x19944508b4103af 0x1c6c38c8a6b1242) (w 0x9c4145827502f2 0x169c22180cb196e 0x1b42065c18102f6 0x18241d382f10452)) (q (w 0x1cb43e4847b11f2 0x1c6c50089c70e8e 0x199420f871f0d72 0x28443e441798e32) (w 0x5e40fd8b7883d7 0x23a43ed417987da 0x291a0bcc1790f8e 0x5e4139c7cf002a))) (q (q (w 0x5740da41798302 0xf4c23d86971292 0x2ff40bc41b59396 0x110c13581710822) (w 0x5e6065817b0b4e 0x81413dc8b304f5 0x1acc4e381a1081a 0x686347888310f6)) (q (w 0x1c643048665013d 0x9ec11281450e36 0xfb42068205067e 0x6144ad873f0e4a) (w 0x5e42d380750342 0x604221817b0196 0x8c41338c2e813f 0x25b413d858d0116)))) (q (q (q (w 0x1ad435885f910f6 0x27c3c5813908e2 0x169c221817900ea 0x2a5a04fc18102f6) (w 0x13d4453884d035a 0x16cc313868506ce 0x107c5b88073074e 0x199436c8a530842)) (q (w 0x35442c487190e3a 0x280428988f90c12 0x11ec18083070016 0x5e63f78b428197) (w 0x11143f080d100cd 0x51a033c6a9196e 0x29d43b580510666 0x5ee209801f098a))) (q (q (w 0x19c01982c100e9 0x11143f0406780fa 0x1f9c01980910343 0x301a048c0670f9e) (w 0xe4c459427b8592 0x13c41c883728523 0xeec277429389d6 0x1f3a14dc55309d6)) (q (w 0x2ec438842a5802a 0xbfc40a42b78456 0x1440f342bf8c76 0x14546a9854483cf) (w 0xe1418080fa8587 0x234c50b84971882 0x3ee0ad847b119e 0x91c11482a31775))))) (q (q (q (q (w 0x192164cc410486 0x203a16ac3bd0256 0xf0405b42d78982 0x169c2d0859f1ae6) (w 0x15fc086858085b7 0xbbe63e8420821b 0x51c20480510155 0x17144d2405183a6)) (q (w 0x1d5c44280648157 0xc44d441478eb6 0x160c056858083a7 0x31040758246815b) (w 0x1ff41e0819e81d7 0x67e20684bf0656 0x1672179c2270f85 0x1ed217bc59f025a))) (q (q (w 0x2bd43d3413b8276 0x25343c742fd9232 0xacc3dd430988fa 0x1efc23e82908627) (w 0xc5e3048b4c862b 0x11f4317887b1a49 0xc5414c83170612 0xbf60aa82fd1232)) (q (w 0x22ca0d7c445035d 0x1ee43c487ab0252 0x206c3da412982aa 0x2a7c3c643098f2a) (w 0x1e6c54f87d2862b 0xc140d743178f72 0xc2618487a68637 0x43215bc2ad056d)))) (q (q (q (w 0x22f2191c5810072 0x4b405b81e9077a 0xca65e0852514de 0x9ba197c36106bd) (w 0x5dc43143318b4e 0x1e3456787da8667 0x1e3c56787dc866f 0x25fc2d380668687)) (q (w 0x11144868a3e868f 0x1e343ed87c9066e 0x2b3c5b78786866f 0x141c0c783228697) (w 0x178c13783dd069b 0xcb445e426f8b4e 0x14b4032434f9922 0xffc67243518a56))) (q (q (w 0xd4e40c846508c6 0x15c437e819904d9 0x1942d3859f0ada 0x155c2a983f908ca) (w 0x20620ccc81906a6 0x25220ccc19908c6 0xd4e3dd87b7088a 0xd4c56588d90f0d)) (q (w 0xcdc23d83371232 0x169c155832309e6 0xcde13783dd0332 0xd0c1a583c90f8d) (w 0x8944b286bf0d1e 0x118c2ce8509073a 0x169c19b8c9d0eb6 0x208c13783dd0332)))))))) (q (q (q (w 0x169c19b8c9d0eb6 0x141a137c26f0332 0x2d2c3c0418f831e 0x51c1a6433792f6) (w 0x169c13782cd0687 0x33a0ccc3dd0332 0x612067c5570aa6 0x6cc51f4185888a)) (q (w 0x220c35984748367 0xf4c09c808507ce 0x65c0c283050f16 0x2b420c2c19907ba) (w 0x178a0cbc2250572 0x9a408f41998b4e 0x24e4012411f8822 0x6142ab8269023e))) (q (q (w 0x21c03f8126823f 0x1bac44786971336 0x1d7c00a821d02b6 0x1f3c39c87530efa) (w 0x266a137c1a10f4a 0x1fc3a5876d024e 0x6bc34b86eb000e 0xa8c1828125111e)) (w 0x49e0ad821d032e 0x1d1c39687650339 0xc6c3ce4127824e 0x93c1270f32)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089179),(1,2150128559605563465812070193315844),(10,231464244330569),(11,140753260478620),(12,145138219417609),(13,145140366901257),(14,145140367032329),(16,11275534473),(17,13423018121),(18,13423149193),(22,56826261577627506538706100289787707396),(23,1148520721666203814),(24,25703448656),(25,16711991515),(26,1071985919098577069),(27,1153061707239088311),(28,13758865594),(29,13691617436),(33,1819486138382254123),(34,1477255999693332548),(35,14942214005766452543494),(36,193141617416390632146481496068),(37,199020128329802),(38,169328817659929),(40,574469468155680921612702646408),(42,71637525826843543999307955),(43,1535745066797269000),(48,465523227369473613787282745677305660620804),(49,9150409311109021220904),(50,13825851550),(51,1144051208040030334),(58,139652607705214),(60,169328817414163),(61,8539208913156592195588812284411908),(62,1144051206966288510),(64,792306108178103035390045765636),(65,9372067506162687615102),(68,844302915038301849454167556136),(70,16624574878776999966588936),(71,11437553313092523515929),(72,9372067512209867350142),(73,226503422304292),(75,1053952276182188086),(78,10256632915856673923090),(79,136904030249129),(80,10256777044239291965458),(81,196819494035503),(84,33249260510064489745686564),(85,69826169724950),(86,140752119627932),(87,126033911165978120862957574),(88,109961363914785),(90,1724912746170343449),(91,122609909481630),(92,83570937184261),(95,75264192600717190279798952),(97,8634121188618381394123),(98,66527634784335),(100,1747456580682645508),(101,15532730523847142105157),(102,972878684850667656),(103,1121523314969731241),(104,139654688628923),(106,529895767727392498004994080920),(108,1845887460767726323996291728719876),(113,9187537021625664159913),(115,1153058409308160169),(117,6247170344759290147674115759194116),(118,14648047899600256008216),(122,175925081907227),(124,175926021586973),(125,126034316908762856543010820),(126,12027664488512367419461),(127,8120729629),(128,202317522362413),(129,129660688624812113319378964),(130,127558852665513),(133,15533302561266448433177),(134,140753327833292),(142,15495544262687186960406),(143,1121514518876848311),(144,96722551909213836820660283),(146,231452097151037),(147,8043681228430338916407),(148,76774685589762096732561494),(151,8560329705973794463902),(153,1603410123627642938),(157,11807060223746261581878),(158,10805821592),(159,11807060213846898098236),(160,1044936280432255112),(161,32439284269076),(162,8523276310),(163,1153061708111732919),(164,11438125340064792109094),(165,1585384726779887702),(168,38387342700277415222050820),(169,981884782848458815),(170,139650460467263),(172,500954132330151616249995368688034422767620),(175,1950076232515371016),(179,8560329699377060315305),(182,1720514711068786742),(183,1324114368627277863),(184,1121514518205505689),(185,8707854109071696756923),(186,1585395725117882474),(188,70126220825224439517225110),(189,616563660694859006316511436950),(191,8456454161),(192,16711901371),(193,1044962122311393487),(194,1121514518876848280),(196,104465954169001),(198,8053252101),(199,1153051812439998650),(201,109961364078664),(204,1148554809949610199),(205,15772303547),(206,4685720715242793648132),(207,75264450855133672457781449),(208,139652607492189),(209,10134478903),(212,140204444549336),(214,7017978669840536462358482102829060),(215,69825095827511),(217,50583642382361),(218,463921344053542952),(219,210563859292201),(220,233653469503535),(221,69826371051542),(222,162730942472230),(223,50031134801945),(226,963872585039921214),(227,15906250926),(229,128656283115592),(230,745545),(231,27985150020),(232,175929175818285),(233,69825163034683),(235,7018560576612438444822221092519940),(236,126941195826498353548836900),(237,6107562057),(238,1585377032211759158),(240,8633895965198249590871),(241,109961363890200),(242,56631023444018),(243,139651869827254),(244,1153061706232447158),(245,126457259802716),(248,25636626479),(249,22952984583),(250,1333126515751460900),(252,126458468565094),(253,210022493020287),(254,1148521271623344298),(255,20805238791),(256,25703538738),(257,69824827342870),(258,1121515067961434281),(259,4848070369274782550619647176532018),(261,77077802691065819533222057),(264,1058472920723677391),(265,119858982002742),(266,8486186877131021803575),(268,9371909843334975389718),(271,11879694508),(272,8560329705974935371934),(278,1144042958414012440),(279,129205234262170),(286,169328481959961),(298,13577857607018147070054),(299,75263565298804501731590297),(301,1053952272491208776),(304,1148540514956066990),(311,1144034165542682750),(312,119856968728666),(313,139651399532636),(315,127008224493755),(317,8670811988391068295322),(319,1039908020453239810199916691460),(320,126034501655466353759485958),(321,1121525515335098537),(322,1333167755557814310),(323,8437737437064202232645785816793092),(324,9371909869722047004727),(325,117657945473110),(328,8523628599),(329,8781708649257623994538),(333,1062978718837366954),(334,1121515067961319577),(335,180333329301511),(338,231464244936830),(340,13577704460441560662074),(347,53880029634598),(351,973041726472136837596660678660),(352,136902687924377),(353,13578415986297369542735),(354,213310087798793),(356,93089833923149201145905156),(362,122608902586519),(363,1121523315238051993),(364,230905965559888),(365,9408961002557383819454),(366,15532482791228523544580),(375,210562651480090),(377,139650460008499),(379,140754603065503),(382,76775423459525045114626073),(385,175925887369241),(388,1144016572148678710),(389,1039893209746705806559329435652),(391,1121514518205628585),(393,981886981871714367),(394,1035911481138683928),(395,1035945574523011158),(400,12027664488512367419458),(401,140753327833274),(402,12027736550504854511682),(404,9445881512852390068410),(407,17780270328602092265278209970992627716),(408,1148554809681043643),(409,1040455773166575785),(411,1441244249936347195),(412,31133455808772301266649138),(413,12101455968956655894536),(415,1531323939065397302),(417,9445881503505467261111),(418,1042376646128157990408595570692),(419,1121514518205505662),(422,140753193615546),(423,9408911461311208480951),(424,140203773485214),(426,8633977029992951595032),(427,187473981136964),(430,128655344074879),(446,23622950981),(447,21475319839),(452,188022327271455),(458,75264192600716638376313001),(460,13355938164705535516714),(466,1720568580225490976),(469,129758144315579),(470,15495760461860801429574),(471,195720318345284),(472,1148544913472184495),(484,7382851657),(486,1121499123834806441),(492,1144006672785457259),(493,9187406393047214530718),(507,846849518089026347398855147542),(510,7181246505),(535,1387235141550932070),(536,3763473600595984793604),(549,22817759309),(558,8560329705973794521246),(578,2170462963294257958714721599275012),(584,23623073823),(588,199018987479114),(596,13209309965288223506479),(598,59380205166617),(617,127254827598955583088844850),(620,60480388128809),(624,569483248557709473859642834972),(638,23891632173),(655,4026941469),(656,1612358492499599401),(657,2555858464789129534723152861593606),(665,60480388161609),(666,69826169569321),(670,64473561576999749137483089975401644036),(680,28991832114),(698,9445854489604351402137),(702,255041944849009795357267329028),(709,1477290641423122490),(713,572017632392757298),(716,61146719064304150249773517953772339204),(717,140204444598462),(725,1751936540138848260),(727,8120827936),(729,1787965337157812228),(730,23690469431),(731,1805979735667294212),(732,1823994134176776196),(733,14794631044877875544068),(734,2545817330752501710854),(739,3547457),(743,3252489),(746,14610163604140780027908),(747,14794640053176776130566),(748,14942204997467551956996),(750,14351918195407746891782),(752,14610172612439680614406),(753,1153061708111864023),(754,118478825963314075041660934),(757,28454961202),(758,3186967),(760,3252503),(764,3449113),(767,3547417),(772,28253634610),(773,47832917008409),(774,28723396658),(781,3449129),(782,3481897),(784,3547433),(786,3219755),(788,53171269989662569628597167924030169106),(790,3514711),(792,9371702677753190645810),(793,3449141),(796,3547445),(797,1769950938648330244),(799,3449143),(803,1071986469458731210),(804,3416379),(815,7181131817),(816,562164749229097570219611947317471586861060),(817,3514715),(818,3416411),(819,27985199154),(820,3219787),(821,3187015),(824,3318087),(828,3449189),(835,279256165937184806),(837,463903750927867945),(841,22079569988),(843,53882244333604),(845,2810177),(847,169328817692708),(851,20670013481),(852,1121523314298650777),(855,1486237360290619461),(860,3514721),(861,139652943757487),(866,102264782684218),(871,69825901084710),(875,206724830806106),(876,3416427),(878,3481963),(881,195720318378052),(886,1878217105560698884),(887,210019204644991),(889,59380204978212),(890,1630362445917511754),(898,196266852499492),(903,130857655845051),(904,1396149973305188390),(905,17047027771),(906,12544231877068374728708),(907,2150128559605563465813169839144966),(913,1076488969238724799),(925,1396185707433091094),(926,6912925769),(943,139651399532613),(947,56826261582579266695856629688150573060),(951,981897980142665818),(953,56630687850546),(955,58830784872498),(957,202317522370607),(1015,8560329690579088072873),(1016,7969961829224420925593),(1017,1044962122311188649),(1019,14462598659850004201478),(1020,25636626463),(1024,15906726044),(1027,59380205125682),(1029,3383607),(1031,1121523864993865881),(1032,188186834870841032338734891012),(1033,196819762864166),(1034,14499483139698522718212),(1035,1582216129875072045039775274549252),(1037,8523309097),(1038,130307900022971),(1040,102265856147493),(1041,15705358435),(1043,56631023558729),(1044,11437445230550093021225),(1046,3481957),(1048,495455339551580233),(1050,3481959),(1051,2941239),(1054,1585442998010216480),(1056,17181548747),(1057,19865600017),(1060,9408663734191960432790),(1062,199018987479082),(1063,130857655943355),(1065,23622975519),(1067,23891599405),(1068,195719647010852),(1071,1153051812507123899),(1072,188023401275471),(1073,8523413693780588830886),(1074,139650191056955),(1076,3514697),(1077,20669939717),(1080,3547447),(1081,195719982514212),(1082,28253544518),(1084,70730646913600100204798038),(1085,3383679),(1086,25301082174),(1087,1071986469458690235),(1088,2924853),(1089,3416405),(1091,50581561819161),(1092,20737196052),(1094,2924885),(1095,4899282964),(1096,3514709),(1097,3137657),(1099,8120926276),(1102,4058747620857481674793),(1104,2785285),(1106,20737441842),(1107,69826236997680),(1108,126458199302230),(1109,25636626511),(1110,227057674674255),(1111,25300885554),(1113,25636626487),(1114,170428463505446),(1115,170432825581606),(1116,140743327277081),(1118,130857387475127),(1122,8523395679932774949014),(1123,175925887311897),(1124,127558852591799),(1125,3514649),(1126,2548009),(1127,3416421),(1128,140753260732603),(1129,3416373),(1130,2302073),(1131,1445781935498248251),(1132,59380205166642),(1134,124258908332215),(1135,414375150746861588),(1140,69825901330505),(1141,8781695141208057897161),(1144,1148521271623344282),(1145,196821105041446),(1146,196819494158374),(1147,196819964190790),(1148,196821105041478),(1152,66527366266918),(1159,1071985919501590726),(1161,139653681111143),(1162,23891632205),(1164,12483739699),(1166,6174613572),(1167,3383639),(1168,3449175),(1169,69824827408446),(1172,15839232093),(1174,210015244214327),(1175,1396207697866973234),(1177,1040432681274720406),(1178,3481929),(1179,8120729620),(1180,7932928714643804070041),(1181,25637544063),(1186,23958618180),(1187,70126220762173494508462216),(1189,202317387923497),(1190,169328817618969),(1191,28790456340),(1192,188023401275465),(1195,111232982473814757773639728),(1198,69826169520169),(1199,210018935758907),(1201,14315015698961427202052),(1202,27716763698),(1204,8121049138),(1205,1148544913472209071),(1206,18790686742),(1207,3209999194948445978628),(1209,20670013476),(1210,153933305790472),(1211,9187550532427431878822),(1212,175925820317728),(1213,175926021677081),(1216,175925551824927),(1217,210015244607591),(1218,170428463505430),(1219,170430141227039),(1220,175924880646176),(1222,1441321209710395437),(1228,900767758927708167),(1229,202317387866160),(1231,66527702040612),(1233,139654017630367),(1235,34088887402521),(1236,25636626491),(1238,15906717853),(1240,127006345191574),(1241,23623065680),(1245,9187302805307043135638),(1247,8560226109437798056007),(1250,8523251547150365376681),(1251,23623073865),(1253,22817767497),(1254,202317522370601),(1255,172627486793754),(1256,1071985919098437788),(1257,8120885270),(1259,188022327271449),(1263,441392899683663913),(1264,7932955736241568293017),(1265,10134429783),(1266,23623073817),(1268,753689),(1270,50583373799449),(1271,162730472685576),(1272,196819964190758),(1277,27716763703),(1278,29),(1280,3449191),(1281,3137895),(1282,3137847),(1284,13208364209366475661353),(1285,13691756731),(1287,1121523864994128056),(1288,753737),(1289,27717001295),(1290,25636626535),(1291,195720318345257),(1292,113812272791734),(1293,210015244574767),(1295,169328817659940),(1296,28186763326),(1297,202317522362409),(1298,196819762864198),(1301,9187446923243293974664),(1302,66527634972722),(1304,124259512541362),(1307,140204444598494),(1311,193520221102105),(1312,495452590436966470),(1314,3449161),(1317,9408879931715770310831),(1318,69824827482185),(1319,23891632169),(1321,3481969),(1322,194071184875561),(1325,1121527164602957993),(1327,129205368488123),(1328,69825901289545),(1329,8523669554),(1331,9445854480257496055977),(1333,3449173),(1334,22012305478),(1335,1153061708111864030),(1336,15503868087),(1337,1148547113099706558),(1339,1044962122310475847),(1341,1153058407294771353),(1342,8560329705974331408550),(1343,20737482802),(1346,1071985919434211494),(1347,1396176911071592495),(1348,1058450378587521197),(1352,342297763620593673),(1353,881516078029394644726121103366),(1356,59380809146418),(1357,2785357),(1358,175926021529625),(1360,17181671533),(1362,1153058409375260825),(1366,27985199163),(1368,1153058407294886041),(1370,2883601),(1371,1153058409308414153),(1373,22013345799),(1375,122106156644342787438133278),(1381,4161232921),(1383,22817759257),(1384,279256165601640484),(1386,128656283091025),(1387,202317522141225),(1388,169328146489385),(1389,7932955736791659724953),(1392,8191327264458147291289),(1393,1071985919098699943),(1395,202326044909616),(1396,22817759305),(1397,2695449),(1398,1769965783800217604),(1400,195720318058537),(1401,24696963149),(1403,20669939741),(1404,20670013469),(1405,2883613),(1408,1153058409308299417),(1410,195720318099492),(1412,8120926227),(1413,2454364694592251014790606676344836),(1415,229252805451826),(1416,136355146301539),(1418,8523364151435908800665),(1419,50581561819156),(1424,22817767443),(1426,188022327042067),(1427,193519348686880),(1428,188022326992915),(1429,25234964487),(1431,1270064574820999191),(1432,19864559623),(1433,190221618995229),(1436,15772303543),(1438,175930383753241),(1439,22817767453),(1440,2785309),(1441,8523224525002509721750),(1442,23624130633),(1443,28253675570),(1444,127252061132348256254877746),(1445,175926021677097),(1448,14462634706242028232770),(1450,22952468567),(1451,140203773452446),(1452,24482445145825900224364548),(1454,10256777031044749778965),(1455,23622557717),(1456,202317522116677),(1457,9777116656828877504516),(1458,8781690628810659405990),(1460,23891386409),(1461,210015244607550),(1462,22951944199),(1465,52178486636574304610812633008891363332),(1467,8523702340),(1468,210022426263679),(1469,71939794188743398412320967),(1470,8560118008201522495624),(1473,175926021685295),(1474,53882244333618),(1475,1062180362358285082164988190740),(1476,66524480421908),(1478,180333329285137),(1479,169328817373203),(1481,1148544913002389663),(1483,1148544913002586302),(1485,128653061865505),(1486,1603450799382822948),(1487,231454445895716),(1488,7181058089),(1489,3023205),(1491,16040845503),(1492,1342104577746755623),(1493,66527836340304),(1497,9408807852129016660127),(1500,169336066211899),(1501,20855593827941525949038596),(1505,53882244186137),(1506,25703448649),(1509,162730472685604),(1510,233648972677156),(1512,1153058408234295449),(1515,1751954682080706564),(1516,1896059428487593992),(1517,7379535368840882700360),(1519,1387159817151725604),(1520,745497),(1521,1396185707164614694),(1523,13578199813512034140207),(1524,175926021586989),(1525,21475344413),(1527,14647174204573161676866),(1528,1153058407294886057),(1531,1603422219597004868),(1532,5838675990),(1533,153933775577096),(1534,1121523315305283753),(1536,1144045709810909342),(1549,69824827285529),(1551,7382851625),(1553,175925887361063),(1555,1148548761762881719),(1556,12819243180),(1558,14315092277748352286724),(1565,53881908641814),(1566,58830785101897),(1567,8080646800015889784982),(1568,20669898772),(1569,4899282969),(1571,7181205554),(1572,108209781791925588034134052),(1573,1148547113099509926),(1574,12685025454),(1575,8121049156),(1578,841892324332669875820286836740),(1583,188022327386179),(1584,193141617527008043445176549380),(1587,2883661),(1589,23690182676),(1593,23891640325),(1596,231451761541156),(1602,1603450796698271764),(1604,1144050657277575288),(1605,69825565540402),(1606,60480388087881),(1608,140201558532279),(1609,20669980701),(1611,1062978719843868847),(1619,94909827262544455701856282),(1620,1035930177400332346),(1623,1071985367463542883),(1625,1153061707239121071),(1626,50582434381849),(1628,139650460352638),(1629,113262516879511),(1631,136355146072132),(1633,128658296529007),(1634,1720503712999268458),(1642,6174613529),(1645,1720501513976463487),(1648,8120729625),(1651,8486340027008492027963),(1653,11806952127454230577184),(1658,126458804109511),(1661,8117553791813754970268),(1662,1035927976698961979),(1667,69825901027369),(1669,8486340043503917629498),(1670,1144050657008746559),(1671,129205368479898),(1673,7181099049),(1674,1603381534177189939),(1677,1053942376886517823),(1681,59380205125687),(1682,1720503712730833002),(1686,8523702345),(1688,1144045712696926382),(1690,139653681725608),(1695,113262516986039),(1697,210022157435007),(1701,13577857590521580322922),(1704,196819494387719),(1706,21475344401),(1709,1189016826643021833),(1712,67103500542403732950991004),(1715,441390150904635428),(1718,8670987630975558926500),(1721,131407344877727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2108574 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49e0938a110f51 0x4942c286eb15cd 0x56c10e8ad1052e 0x1eb40a98305044a) (w 0x110c22287c70f3a 0x169c08f826f024e 0xa5c343412587ba 0xa5415380ee824f)) (q (w 0x35cc29b820903fa 0xb3401b859f0782 0x169c45c40378462 0x39e13580e6832f) (w 0x34d2061c4890185 0x1304137c00101a2 0xc6e01983910186 0xcc06884c11a69))) (q (q (w 0xe4061434b8002 0x34418d85850696 0x358201cc0330002 0x30e000804f0d76) (w 0x4140bb853912ed 0x34467d8a310186 0x34d401984c10002 0x34401984890072)) (q (w 0x296c69a40c38002 0x10fc1ee86bb1a62 0x26b42c28107087a 0xe400080d10186) (w 0x2ff201cc0330912 0x2dac66240c384ce 0x1e9c60d87b8820b 0xb0469a41778f0a)))) (q (q (q (w 0x311a18dc00101a2 0x6dc5b5434b8ebe 0x1efc3cb87b70a1a 0x33601280cc836f) (w 0x32e21a9ca710065 0xd2a0dbc713036e 0x2f6a1a5c7eb05e6 0xd2c286847d0792)) (q (w 0x2b540188cc486b3 0x4068834b06b2 0xc601c831b0886 0xc6e3e28d2d0fa9) (w 0x171c23e897b0f1d 0x41438c87210cce 0xc400080d10566 0x14341e48150820b))) (q (q (w 0x1efc3b087850e56 0xc400080d1020a 0x32d2082c26f030e 0x19c0a8c7cf0ebe) (w 0xe521a5c0010f26 0x41411189190912 0x34413784c10696 0xe422180330002)) (q (w 0x67c47540318062 0x10440528c3e8073 0xa0c03240d187ba 0xcc06880310422) (w 0x67e19588c8820b 0x4b4097426f897e 0xa0e20089b0825f 0x2b84096823304ad))))) (q (q (q (q (w 0xa0c20887f1065a 0x95e2088ae10fe2 0x29c12b85571265 0x81c475425784d2) (w 0xe2103c4bf0656 0x6a2141c4bf0912 0xee4427432d8822 0x29bc19482f7016e)) (q (w 0x56c379434b8a4a 0xd7e23e8359844a 0x8940ad89650125 0x3cc17688108127) (w 0x3321b0c421083e 0x97a066c0a704d2 0x1e1a0a6c555029a 0x26a4654425f938e))) (q (q (w 0x111424843638b12 0x1e045a5878486d3 0xc9c207840886d7 0xdd6292864686e3) (w 0x24e213dc23104f5 0xf740b343858466 0x20e000808282cf 0x5221c3c47d1879)) (q (w 0x11ec16141498492 0xe2e45087148587 0xda090c1210f79 0x161c09440378002) (w 0xd8600383608253 0x121202bc05707c9 0x136c26e85110a1e 0x260407c8816871b)))) (q (q (q (w 0x3e628084ff0a7e 0x90a0b7c61502dd 0x2e721c8c22900fe 0xe4e28082a102ba) (w 0x22ac03483f10649 0x258c3358bd714da 0x356a192c47b08fe 0xc941a0885902b6)) (q (w 0x24dc49a887b123e 0x1d142ae87090e02 0x1f0c40a85cd060a 0x1cac1e987bb0002) (w 0xb62192c7b70ec2 0x269c284801917b2 0x88c0a7815509d6 0x13040b385591672))) (q (q (w 0x1f0c182882102b6 0x121c3db83d30002 0x9120a7c2970066 0x153c5eb807f1112) (w 0x161414b814f092e 0x4cc182872b0e8a 0x1542ac414f8f6e 0x2bc43cb84c102ce)) (q (w 0x1edc182814f09e6 0x1560198133090e 0x4ce27f85010649 0xc9400c83cf0681) (w 0x2c145eb815d0b96 0x1fc0998af10926 0x1d1407f893719c2 0x1c2449a83050e56)))))) (q (q (q (q (q (w 0x15207fc7b70aba 0x2bb406480558b9a 0x1cac3b0850108a2 0x2bb402a41338886) (w 0x574221872b0ec2 0x30b43db8133160a 0x4cc582815d089e 0x1cac3b080ff0f82)) (q (w 0xb2202ac7bb0f6e 0xe4424b8bbb010e 0x18cc42b82c11042 0x1cac3b087450cf2) (w 0xd6207fc7bd08f6 0x29ec3cb813388f6 0x2ac419187a709e6 0x3fc38d414f8b4e))) (q (q (w 0xcc0a787c306c6 0x7343db40ff8f7a 0x53e01987bb0582 0xc140a780cd1a15) (w 0x1114413414f8f6e 0x1ee4208814e848b 0xcc3dd87bd048a 0x6cc3c2414f8f6e)) (q (w 0x1eec3db814f088a 0x3fc362414f8066 0x53c01987bb088a 0x29ac06583e281ff) (w 0x53e2228a150e36 0x332192c1311455 0x8cc07140cd8822 0x12fc1ee8038872f)))) (q (q (q (w 0xfbc34d8a9c8073 0x23244d8830d0556 0xe5c3cb8bf90116 0x1ee425f878502ee) (w 0x3fc01884870072 0x1e9a1cdc0010f86 0x1aa43cb8269033a 0x1d843a2839b0582)) (q (w 0x3fc00087c30e56 0xe762ee80c88737 0x11d40ac851b026a 0xf4c50983ef05b2) (w 0x146c1ce4159923e 0xf4c63085990a9a 0xaa40828784873b 0xe7459385190272))) (q (q (w 0x1ba40ac87b910a6 0x1b1c46786790d72 0x1edc1e980550d7e 0x1eec00087c30736) (w 0x1d14222844f08a2 0x12f202ac72b0ec2 0x58c28484f316f6 0x294c14282a91336)) (q (w 0x121c35a86b70c36 0x1f0c1e9835d08de 0x15407f821d0b4e 0x1f0a0acc7b70f2e) (w 0xb042d38797033a 0x1cac3b087451602 0x5642b6428581fe 0x566142857304d6))))) (q (q (q (q (w 0x104c142ca110f6d 0x162a0acc05502b2 0x84422e830d0d26 0xc140d787bb01a2) (w 0x1543db81b7090e 0x1f0c124815505ae 0x3fc208856d0b4e 0x34405f820681a3)) (q (w 0x15b42d387c302aa 0x92407f841105ae 0x28fa068c159044a 0x5dc20687b70b6a) (w 0x15cc2b785a70f86 0x3443c2824900aa 0x15466a87b682b3 0xbf20bbc0d10f0a))) (q (q (w 0x840ca8863090e 0xcac2d380510f86 0x3fc0bb840d156e 0x56406887850492) (w 0x5644f687b882b3 0x346068878500aa 0x3fc06884bf0509 0x178c19440d180aa)) (q (w 0x1edc02a8a1082b3 0x15602a89e882ef 0x1e120dbc2690d51 0x1e9c0bb81b700aa) (w 0x2f7a02ac0ff01a2 0xe0402440d1891e 0x3ba024c46f08e2 0x154c3f940ef8246)))) (q (q (q (w 0x294244822081ff 0x29607f84070806 0x152091c0ff080d 0x21402b41778e26) (w 0x846502892c840f 0x13611288a50099 0x232110c46304c1 0x2143c5408d82b6)) (q (w 0x89c14c888684c3 0x83c65d42858f0e 0x345411287b0841f 0x1792154c6790c12) (w 0xb3c11042fd8a2e 0xa0a194c59d0b3e 0xa0e25f88eb0aa6 0xd7650a8a0311e5))) (q (q (w 0x1f3a1c0c4c3128d 0xee4278439b947e 0x70c69f8371174e 0x8c40538adb029a) (w 0x1f2428587ca829b 0xe8648987e686e3 0x13041d9c3fd0f49 0x1fac1d084bf0f9e)) (q (w 0x169c018834c876b 0xefe14c8ad0876f 0x14242cd82cd076d 0xf4c0ed87da8787) (w 0x1f7412287d4879f 0xdc41e783d78a16 0xf0c1da43cf8062 0x1f541fe879a8787))))))) (q (q (q (q (q (q (w 0xe243b343eb8f8a 0x1834403862d05f6 0x1c9c3ac8741044a 0x144427a847d1a26) (w 0x1ad45a2857e85f7 0x169c1ac82a909e6 0x1902154c3c3076a 0x58c1c4c24d179a)) (q (w 0x56c11282a9195e 0xef415582fb0f42 0x12fc05b839f07d6 0x169c17b8a370982) (w 0xaa61da85090b36 0xaa43d883fd0f29 0x1ea2154c3c30982 0x1f2c3cc81cb06be))) (q (q (w 0x12fc26083c30552 0x169c19483b68553 0x14241da82a905f7 0x142417d83b48553) (w 0x1e8407c813285f7 0x19644a887cb098a 0xe7c321863f0c5a 0x1dd439a874f0a2e)) (q (w 0xaac28587b10faa 0xbdc51b82fb016e 0xed42cd83c30b4e 0x13141e740f98a12) (w 0x89407c88290f42 0x166c155850b0f62 0x142417d82a90786 0x2e843cf40f9876a)))) (q (q (q (w 0x1ebc11283cf098a 0xaa417d80f90fc6 0x2b540ed40f98786 0x14343ee87cb0267) (w 0x3e466184bf0062 0xaa628687dc81f3 0xaa42c38be10459 0x2f1412d422d8062)) (q (w 0x142412b82831a4a 0x330c11684450a1a 0x107a17dc0310552 0xdf462f809b0e2e) (w 0x80c49086650d72 0x1c6c38c871f035e 0x1d3c69287b11a36 0x96a1afc4450eea))) (q (q (w 0x1f541af81b70266 0x1434661822d05f6 0xc415485190a36 0xaac56580548267) (w 0xe84284878d0b36 0x182c3e9422d8266 0x8b401b83290f5e 0x14242cd82ab0b4e)) (q (w 0x8b63c681330742 0x271c35a84d30d65 0x1ebc1b88225088a 0x1f6c1168aa50826) (w 0x169c2b680010fc6 0x8b609983a101f2 0x104420983d706e1 0x3e42d3856d0002))))) (q (q (q (q (w 0x96e11681330742 0xe840008be10fb9 0x142c12d878f0266 0x2adc0ba422d845a) (w 0x4cc3f5822d0b4e 0x1520bac65d0d72 0xcc40ba82ab12f6 0x8b4284878f0b36)) (q (w 0x1fac19681330fd6 0x1f3a0bac13301f2 0x9ac20881a90766 0x3e428481330506) (w 0x1f3a0d4c175045a 0x96e27a847d095a 0x2fe1a380bf11d5 0x5d412dc25b0f25))) (q (q (w 0x4cc11681a9017e 0xeda05fc50901f2 0x2fe11680bf0662 0x1044099825b0fd5) (w 0x2fc07c8573081a 0x3e405f856f0b4e 0x5d61de8a36817f 0xf4c01881db0fc1)) (q (w 0x12ea0d4c1330f9e 0x15bc0328253077a 0x166c2d382d3025a 0x12240c14253946e) (w 0x28dc2cd812d016e 0x8b405f81a9025b 0x166a0c1c50901f2 0x1e92097ca37025e)))) (q (q (q (w 0x1fac3da80671a26 0x2fc09681830266 0x4b628480f9045a 0x58c14b82ab01a9) (w 0x8c45e58303153a 0x1b2402a86210b8e 0x2fc527815b0cbe 0x6dc3c9821d0fd6)) (q (w 0x8b40c180670f4a 0x4b4129812d0266 0x2fe11680f90a12 0xf243e7806707b1) (w 0xa3206ac7eb017e 0xeec1b940f99a7e 0x1ed2096c4eb09de 0x17fc4ba413393f6))) (q (q (w 0x32e20c1c33d0cfe 0x6a613981a10302 0x231a116c0330341 0x15414c810b0cb2) (w 0x1d63c980750302 0xad430c85dd0a79 0x1d4c58b813f015e 0x1e9410e877d0e72)) (q (w 0x5941c4410b844a 0x42c15082df0102 0x11c44d983d10796 0x1d4c32c86b51302) (w 0x1e9410e815b0e72 0x2eea040c9fd044a 0x18cc59083e315b2 0x6844fe808114d6)))))) (q (q (q (q (q (w 0x89465c81810fc2 0x1d405981b70f6a 0xcd43be87390ea6 0x282203ac7a50352) (w 0x185c0c586cd0a7e 0x8940b4866706b2 0x11ec0ad87b50266 0x218402440818fce)) (q (w 0x1f6450b88571892 0x1ac430b869d0d9a 0x2594333814d0d7e 0x1df439c87531972) (w 0x2043f3847b02b6 0x9a40d086310f4a 0x20406a81a10c62 0x1e9403a80330352))) (q (q (w 0x2eec04380ea8103 0x21cc5b488570602 0x1ce43a988cf11a6 0xb12075c15b0efa) (w 0x42e18082c90b56 0x16ac31b82c5129d 0x64434b83010216 0x1df439c8753043a)) (q (w 0x186423d815b066a 0x1f9c040822901d6 0x6a403a80330342 0x122c09640758f4a) (w 0x1e7440d87ba8103 0x3b607685d481d7 0x17542d982ed083d 0x4b642f857e8217)))) (q (q (q (w 0x11441f08b8f0b79 0x137428881b08267 0x18ac2d982ed0932 0x4fe23e85d90baa) (w 0x313c38188d30265 0xa5c23e899f0abe 0x15fc2c187eb09e6 0x1df43a98443025a)) (q (w 0xea402341338fda 0x6ac328838d09ae 0x34c08c8295058e 0xba408182ab042e) (w 0x13d413a813705ca 0x10c26e411988fa 0xbfc1bd85110b72 0x8dc08c813f16c2))) (q (q (w 0x88c11282290476 0x57423e84f504ea 0x1b6452985c712d2 0x1c0c384870b0e1a) (w 0x1d4c2af8c4f133e 0x11f427a877d0e72 0x10e2d481330fda 0x42a08ccbbb07c5)) (q (w 0x234c3328a9b0726 0x157c38188cf1106 0x1f843be87390ea6 0x21c03f88d1112e) (w 0x1574381888307ca 0x10c3f581330fda 0x2f5c5fb40438b52 0x73c221844f12c6))))) (q (q (q (q (w 0x1ce43a983930b7a 0x2be44b988cf0efa 0x1fb42b0870311a6 0x234c120807f0f86) (w 0xa643f685610e06 0x10c2d482f30f86 0x42e1d3841e8087 0x2eea099c3cb08dd)) (q (w 0x220c59088971682 0xe6a09fc55d0e06 0x50c3e181810342 0x50e3c980850272) (w 0x29c401981a1147d 0x1f3c0c281430f6a 0x5435a41438f26 0x563e784170286))) (q (q (w 0x2a4463089350675 0x52410d844f0c82 0xdfc171851f123a 0x1ed453e897902c6) (w 0x2ce414c88650ebe 0x6040b387c305e6 0xf4c24389b30fc2 0x1df404880d50982)) (q (w 0x1d40c387390ea6 0x196435a87d90f9e 0x19c00a8411054a 0x13140a8401580ea) (w 0x1f42b9409180ea 0x24203ec01500ea 0x1d403e84c1045a 0x545fe407d8f26)))) (q (q (q (w 0x1f603a807d04d6 0x19c3e7875f0369 0x20c0d0807d0fce 0x5600a8075030e) (w 0x210c30f86b91569 0x11141034067830e 0x16ba03ac05900b6 0x2ea03ec05b00be)) (q (w 0x142c5d5408391aa 0x39c03a87548123 0x1de43be817f0b4e 0x2ee033875900fa) (w 0xb9c32c85f917f5 0x99c3aa875d0572 0x17402c805b04d6 0x19c3ac807d0ef2))) (q (q (w 0x2bac05e405d8176 0x1d541828085171a 0x16c18782d70eca 0x1d6403e877900b2) (w 0x5e43ae405980ce 0x3554045830d0572 0x24842e383f107de 0x1da423a86b50d7a)) (q (w 0x2ec02d805f00b2 0x1f43bc805d0982 0x272a02cc0670eb2 0x19c02f84450112) (w 0x16e18280290056 0x1de4033830f0eb1 0x16c3b2405d80fa 0x1de4019876d00ba)))))))) (q (q (q (q (q (q (q (w 0x1db202dc05900fa 0x9ac3aa803300ea 0x1de4033875900b6 0x26ca02dc05900fa) (w 0x1db402f844518d6 0x1f43bc80590066 0x24845aa817a80bb 0x26cc12286b50eca)) (q (w 0x174042875504d6 0x1da4033875900be 0x9c01584e100b6 0xf401f80290082) (w 0x1de402c80330eda 0x2d8c00e402780fa 0x38a00ec027000a 0x5d409740298462))) (q (q (w 0xae2438525096a 0x27bc3a0403d8982 0x1b4c31683f4807f 0x44007801311ea) (w 0x4400989008083 0xc3c14f40598ea2 0x22dc3a0874304ce 0x21a4310887113de)) (q (w 0x1d4c47986d30daa 0x4400680130b4e 0x16e02c80410e92 0x20a02ec2650709) (w 0x17e006800f0272 0x2aea033c26703fd 0x1043a4806714ce 0x1b4c434805900b6)))) (q (q (q (w 0xfc6a886d510e2 0x346a886d50c42 0xfa020c47b0022 0x67c3a1403f8186) (w 0x7343a384bf028a 0x1d4c020874d001e 0x57c33f40598b4e 0x3c39f81391576)) (q (w 0xc42438039001a 0x1043a680590e96 0x16e04687408073 0xe412b82d70e86) (w 0xc42438a310446 0x3400780590e96 0xe6020874d0022 0x89402d84c10ae9))) (q (q (w 0x3c12b84110e86 0x1d3401c8011001a 0xc140c140598082 0x2adc3a380590e7e) (w 0x3400780130072 0x266201cc0410e9a 0x1d2419a800f0026 0x104c01f40138072)) (q (w 0x34007896d0e7e 0x1d1c020874d0022 0x362fa86170026 0x944321862d16d9) (w 0x3c0068743044a 0x3601c87490022 0x3448f803903e5 0xcac20780a4801b))))) (q (q (q (q (w 0x1874598400f8986 0x343a8855f0e12 0x4e0068b2a8023 0x247c0f9800f1575) (w 0x1d343848701126a 0x4c00887410082 0x4402f873e8023 0x1e7a006c00d0ea2)) (q (w 0xa4a008c16502d6 0x132a009c4f10772 0xe62b78571081a 0xfe1d5838f0101) (w 0x10600680270359 0x205202cc02712c5 0x9c2ea405b804e 0x19e01385d880bf))) (q (q (w 0x11a03ac0270b75 0x175a023c00d004e 0x177203ec00d004e 0x1782040c027001a) (w 0x1fda041c00d004e 0x16aa044c00d004e 0x342d9408d801a 0x2ee006863a814b)) (q (w 0x16e205ec00d0b6d 0x345ac40d5801a 0x340138b0a81c7 0x50e0138aec825f) (w 0x16f20a4c0270af9 0x2a4a0a8c00d004e 0x19820afc00d004e 0x3620b2c00d004e)))) (q (q (q (w 0x2dca06cc00d004e 0x9c62a4167804e 0x340138c6082d3 0x34013807a82eb) (w 0x9c006896e80f7 0x5fe01382dc82f3 0x9fa0c1c0270a79 0x9c2cc419f801a)) (q (w 0x9c1a241a1801a 0x34013830a8353 0x9c00680ae8357 0x34013802c815f) (w 0x6b601386ec805b 0x676013800d0339 0x186006802700c1 0x6c600680271775))) (q (q (w 0x6d6013800d0a45 0x73e013800d0591 0x3ee006802701f5 0xafa0f9c027050d) (w 0xa020ffc027001a 0x322103c00d004e 0x9c1b040c9804e 0x9c1ce422d801a)) (q (w 0x341974237801a 0x9c17e423b804e 0x9c0244251801a 0x9c0764049801a) (w 0x9c006811881db 0x34013813e8233 0x1ccc0ce879e801b 0x4fe0408058804f)))))) (q (q (q (q (q (w 0x181a129c08d00b1 0x5d45f440bd817a 0x5ee135817a84b7 0x1e24144808b0f36) (w 0x111415c89851a0e 0x543e887d3159e 0x5ec23d802684e7 0x25443e34027802a)) (q (w 0x29ac1c5417b8fb6 0x111413fc1330e36 0x1ae401383ef02f6 0xfc404586090e3e) (w 0x18fc4908a6b04e6 0x9e00a8d430e36 0x1dea0bdc14911ed 0x14343f442738a2e))) (q (q (w 0xe9c37a4281817e 0x1c6450086d90946 0x120428985890e36 0xa1e09a81748507) (w 0xdaa144c6690111 0xa7e02a82b3167a 0x2dc0328cb30b41 0x1e5462187a8854b)) (q (w 0x1c8c17b42a98f06 0xafe16d85a7054a 0x520b2c1650dcd 0xb1628485130b36) (w 0x2da144c28906cd 0x9c2027c053009e 0x28443e340538166 0x14e029878b0582)))) (q (q (q (w 0x2f4431c894d0f15 0xce41d787d10d92 0x15411384f3052e 0x1f74096857f0b06) (w 0x14c22183d3070e 0x23205bc30508f6 0xc4400c82c780f2 0x29142e78a6d0682)) (q (w 0xb6402f82970c66 0x13cc28080c90b0a 0x169c00a8513191a 0xf4c228844f016e) (w 0x1cc426287c7060a 0x11ec0298443030e 0xc4416340198fb6 0xa5c3198a4514da))) (q (q (w 0x3243c5858505b2 0x1f44646880f09e6 0x169c00a8a610a26 0x110c39883d3016e) (w 0x114400c87db08f6 0xaf4040401980a6 0x1641e5858d1436 0x5fc42b871b05b2)) (q (w 0x1cc4289844f08a2 0xb043c58053030e 0x5a205bc0150f8e 0x1b2444888cb0c72) (w 0x61c39880b70d8e 0x2de3e382c10f16 0x2fc43e881970f59 0x5a62c385a7068e))))) (q (q (q (q (w 0x1f1c160878b016e 0xfba00cc7db0032 0x21ec48f859114ee 0xc4c1868922816f) (w 0x13041ca80290fde 0x8da0cbc019090e 0x1ac43738853149a 0x121c0cb8153016e)) (q (w 0x1cc43e88b770fba 0x113c22880190982 0x541e9830500a6 0x29b453b8590832f) (w 0x1ac42438a4510f6 0x2ddc23a87dd0d6a 0x1e2c09c83d3060a 0x642608197101e))) (q (q (w 0x29c20cbc01502a6 0x640cb80cf819e 0x1f7405f8532832f 0x65c2d3803d1542) (w 0x14e00c80530886 0x1f1c16081690f15 0xf045b2416980a6 0x100c095819508d2)) (q (w 0xcac09180ff00a2 0x306c3e8840d061e 0x1e2c00c84c10f5a 0x5402987c70582) (w 0x22c055405182d2 0xc3c5a187dd0fa2 0x1441338233072e 0x14c3e38169002a)))) (q (q (q (w 0x2fe43e840198032 0x121c05b40518f16 0x2a744ae86550fba 0x57a029c0190f3a) (w 0x1864467888311a6 0xaac13181631796 0x154045823100a6 0x144130815b089e)) (q (w 0x6dc3c582710e26 0x1f4400c879d097e 0x1ec0cf4051802a 0x1e74398851313fa) (w 0x5402887db0032 0x2e8c57840518fa2 0xf7c2ac40539296 0x121c075807b8462))) (q (q (w 0x29845bb87db0fba 0x1f4402887c7060a 0x1e2a028c0150032 0x1e7419a8c43019a) (w 0x5343ee40b78032 0x1f6c28980eb183e 0x643ce825704d2 0xa8c07140eb802a)) (q (w 0x2a74290854b0236 0x1ba4280896d118e 0x13642fb86570d9a 0x46e10e851301f6) (w 0x98408d826f0fb5 0x2dc3e380eb0f16 0x64028879d0e62 0x1cc40ce4051802a))))))) (q (q (q (q (q (q (w 0x6402887ad0f3a 0x2fc60f4051802a 0x26b405640b78fba 0xaac16240eb8b02) (w 0x87411280a915a2 0x2ac42658aa48153 0x56c05487ad04e2 0x110c14b80190f3a)) (q (w 0xdd43ed847b0afe 0x1442d3810d1082 0x196437589568153 0x13cc0ad810d973e) (w 0x1442d382970152 0x2a600c879d043a 0x145c194834b0fb5 0x27344a580e30a12))) (q (q (w 0x1cc432c86eb1302 0x23c43d682a101e2 0x56c086829900aa 0x1e7410e858109e6) (w 0x160c05681090032 0x46e02885a70152 0x2da4582823d01d9 0x46c33c861b0c66)) (q (w 0xa8402a88f10f5a 0x1cc40ad810d0532 0x13cc00c879d043a 0x2b408480f10b02) (w 0x1442d380a90b06 0x6600c879d016e 0x77c0d340518dae 0xf4c3e440a9834a)))) (q (q (q (w 0x2de06a816e815b 0x3c603f808704a5 0x2d42083c10701dd 0x18e40e7410d8176) (w 0x46e04286970d32 0x1cea0a6c1e70525 0x3cc210415f8422 0x1c6c535844d07ca)) (q (w 0x2fa0b4c7190cca 0x25320b7c509121e 0xa6413a891914fe 0x1e1c22281e4832b) (w 0x9d448c8195032f 0x69622281b2832b 0x1ea2082c1050e25 0x3cc06f41a79396))) (q (q (w 0x2b3c12f41b380d6 0x1e1a0efc019039f 0x292c11041e7810a 0x100c2ca820a8423) (w 0x2adc206832b01fe 0x26fc1f740ff8982 0x52e237814b078a 0x82e005800707d1)) (q (w 0x1a12034c069049d 0x2bdc076423d814a 0x186c3198b6915b2 0x1e7c0ad87330cf2) (w 0x23340fa40ed844a 0x2fc26781b5150e 0xad409341f58b0e 0x140402485810022))))) (q (q (q (q (w 0x4cc0fa89cd09e6 0x196435a86eb1302 0x874112815b01da 0x29ec558879f0f5e) (w 0x11140f585a7066a 0x2cc00087db0e66 0x1400481908023 0xb8c08a82e8800b)) (q (w 0x932024c53f04a2 0x772076c16b056a 0x24ec25b4115897e 0x2f2c3d88163090e) (w 0x20b42c3816d149e 0x187431b86b9022a 0x4562c3816d0c6a 0x49e00081810611))) (q (q (w 0xf4c09381db0f59 0x69a0edc26b02d7 0x307a0d3c6b514d6 0x49a0eec7b10502) (w 0x24641df412784d6 0x4520fac7a702aa 0x9ac3ca862f10f6 0x8b208ac1270426)) (q (w 0x2e7c3328b690a02 0x1c6c38c867918f2 0x77412381fb02b6 0x56c1c8855b0f6a) (w 0x223464241dd8f2a 0xe4411c81b107d2 0x8e61098944845b 0x2da424b847f01e1)))) (q (q (q (w 0x90c1c881b10472 0x77415082a3045a 0x84c3d6821d03ea 0x49c0ad81150e52) (w 0x4563da826b0f2a 0x233c07d885701e1 0x40a07dc3070602 0x17c07a81370546)) (q (w 0x18d431b882d10ae 0x173c046839100fe 0x195c0c8801b0b96 0xc0418380fb0c32) (w 0x11ec34b815b043a 0x1ca419a8b010f5e 0x169c09382130166 0x9ac3ca815b022a))) (q (q (w 0x2cc0ed87a88167 0xcc10988e88167 0x8da07dc7b50f5e 0x114452986b910a6) (w 0x74c38e871f089e 0x1ca43d5895f149a 0x1e9c08287b507a6 0x1aa43d485a70302)) (q (w 0x69c23741038166 0x1ea41e981030426 0xa081c0b30d52 0x1ac1d182f101ea) (w 0x107c579854b0a02 0xebc1f488f90842 0x294c2e3821d0a6a 0x29ac50080cb0cca)))))) (q (q (q (q (q (w 0x1c7439087950cf2 0x5b4160871b0e32 0x144c3d682130f52 0x40c3d7803301f6) (w 0x3d639485a70f6a 0x1cf43d780e702d5 0x104c20887a90f56 0x2ce05980f50ae2)) (q (w 0x1e0c019821313d1 0x60410940f58166 0x196435a813b13ca 0x1e0c394833502fe) (w 0x2b2a07dc1870166 0x84c0c087a702aa 0x1ea41e9830511be 0x1e0c09c808501f6))) (q (q (w 0x25a07dc5870166 0x1ed401e80ff017e 0x1e9a04bc0f501f6 0x27a4109818102f2) (w 0x1eac05987830e52 0xaa204bc09701eb 0x283a07dc0970166 0x25c05984bf04da)) (q (w 0x46a07ac0fb01ea 0x84c394833f02b6 0x11ec3ca87830066 0x25c05980f50f5e) (w 0x2ce0718474812f 0x35b207ac047157d 0x85c07a40fb846a 0x40e1be805881ff)))) (q (q (q (w 0x1d403e83c70189 0x7bc31480e10c0e 0x9f44e7811300d6 0xb8c4c686490e62) (w 0x1c0c469824101ee 0x1c342e382e5044e 0xa6400c87df00a2 0x1cc45af80b280d7)) (q (w 0x1534246866680eb 0x1d407b82e101c6 0x1c24529873102ba 0x9044b9870b0d72) (w 0xa64028870311a6 0x1ac15782b1044e 0xa34083826280d7 0x8c4104820d04f6))) (q (q (w 0xa5415380ee80eb 0x2ce03587ba80fb 0x1f6118807d01f1 0x2bda062c15b1795) (w 0xc0402c80a50452 0xf9462083e70706 0x1c245298a2281c3 0x14240be879d0aca)) (q (w 0x309c1668a730fba 0x98a077c0190fbe 0x2e4c3e880ef13c6 0xb34613852f00ca) (w 0x643ef83b10462 0xb3405940ef8166 0x1c2430e80c48167 0x58c00c87df0ac2))))) (q (q (q (q (w 0x22f207bc17d0f3a 0x98c09582d516ae 0x3dc03587bb0462 0x3bc108804f0166) (w 0xf044d18468809f 0x3be43e80508167 0x29207bc1c30535 0x150c23940f98452)) (q (w 0x16c04481351302 0xb343d6873109fe 0xb3c168876f073e 0x1eb411280ed1252) (w 0x13cc03587bb059a 0x1c2c35c87011016 0x1f7c2af870d0b8e 0xa8c15082970032))) (q (q (w 0x1ac52f87ba820b 0x1f740828297020f 0x20f409a8148820b 0x44e39887d107de) (w 0x12408c846d15ad 0x6b4280883d0f3a 0x70403e8b411092 0x309c089822108c6)) (q (w 0x8a411284a90f5a 0x220c39882230a9e 0x1c2441a8a530e06 0x1c2c35c8701123e) (w 0x1eec2af870d0b8e 0x12600c87df00d6 0x7044e8847912c9 0x1ac3dd82a70442)))) (q (q (q (w 0x2ca45af825280fb 0x1cc403e87d10ee6 0x1ae4380891f0fba 0x1eec50583770e16) (w 0x8fc0ea8b8900d6 0x1f7c2af870311a6 0x1242d281050032 0x1263ee8105020e)) (q (w 0x58c0a48bb30fa1 0x12a425284a30f5a 0x88c2a78229044a 0x14241a88111115e) (w 0x20d43ee87310092 0x157c38685c70e12 0x12608280190fbe 0x85c09a839f025d))) (q (q (w 0xb8c17281d10ede 0xaac16782d117d6 0x1c342e381050092 0x1ac3dd87310abe) (w 0x1263f080190fbe 0x1f6035870f0f75 0x5d45f58c9301e9 0x15142a381110796)) (q (w 0xddc03e850906a2 0x1c0c46987311416 0x294c139870d0b8e 0x1f74024855f0e12) (w 0x643ef806b0f76 0x234081407d8fc2 0x41a081c47b0926 0x2eaa03ec7dd00fa))))))))) (q (q (q (q (q (q (q (q (w 0x2544b280e3093a 0x16204ac55f0e02 0x1274046854507a2 0x2c3c081408d8906) (w 0x25404688cf0926 0x8944c288b5131a 0xaac1668beb0f5a 0x1ae42e3827300fa)) (q (w 0x1c344698a531016 0x1c0c38487010e16 0x1f8439880490abe 0x643ef806b0f76) (w 0xbc411e83648093 0x1b6441a86f5144a 0x1c0c38483d10796 0x1f7a03ec55f0122))) (q (q (w 0x1f2046c019145a 0x1f7c398808d0452 0x12602484f50032 0x11fc06880f1126d) (w 0x220c3338a9b001a 0x234c467839311a6 0x1eb411285610e06 0x1cc402487db009e)) (q (w 0x363f080190fbe 0x32024c06d00d1 0xa8403c404f81de 0x1a64b681430142) (w 0x25b40348b090141 0xe9404480830be2 0x1c0c46987310272 0x1fe438586b91196)))) (q (q (q (w 0x1f7c028870110f6 0x13c15c82bb0032 0x312034c3ed001a 0x2784131879d02c6) (w 0x1874034878b014e 0x8c415580510e12 0x13c0a9806b0f76 0x21404e4069801a)) (q (w 0x20c07085f100fe 0x1cc44e988ad0102 0x1fe438188d31106 0x1f7c028870110f6) (w 0x13c15c82bb0032 0x3600680690fa2 0x90200cc48b10fd 0x14443bd404f8546))) (q (q (w 0x1a600a87ec80a3 0xda035c0550f81 0x2412340378b4e 0xb043cf406d800e) (w 0x27a43c681eb183e 0x1f63f18079888a 0x11140eb408d817e 0x5a453589210cca)) (q (w 0x16240c6871b0e32 0x156c006831b0376 0x32048c0bf04ea 0x237423c835517c2) (w 0x2460488257030a 0x1ae41f182f90295 0x1c6c38f8a6b1242 0x2fc01084450b12))))) (q (q (q (q (w 0x22c5f082188043 0x9bc01082671686 0x3404881b7097e 0x52010c0bf0462) (w 0x2560468091829e 0x8400a40a1801a 0xa40be802f0043 0xda014c2670302)) (q (w 0x66a017c5a7025a 0x1b3c0f540d1823e 0x9740b182ab088a 0x38600682671376) (w 0x23a428981bb0f89 0x3422281eb088a 0x81406880e10116 0x60405080150462))) (q (q (w 0x3be04f8029005e 0x964544821f0281 0x38411880c116fa 0xf341338231082e) (w 0x4b40778567002a 0xa401781810142 0xd240b940c1813e 0x31340a083d506da)) (q (w 0x32070c5851416 0x34c0874103888a 0x40c1f2842100ee 0x19940708801103a) (w 0x4f438d871914d6 0xaac165858d07b6 0xf34133823104ba 0x3bc2b3800d002a)))) (q (q (q (w 0xbc0c080a1025a 0x304160809f0052 0x80c04887d28183 0xaac0c44091802a) (w 0xbc133800d0122 0x22c04f80290302 0x31340a040918182 0x16140e381408183)) (q (w 0xc3c40780230182 0x4b407785670122 0x27c014802f0142 0x8e0c08267079a) (w 0x860c083310041 0x29ac35c844503bd 0x545bc871b0e3e 0x6040068021006e))) (q (q (w 0x860688023019a 0xc9c20480b30025 0x297c69f81fd04b2 0x66c2a981c301f6) (w 0x4e282881d02c2 0xfc03a802f0a75 0x3dc0e180191a7e 0x8c0c080130336)) (q (w 0x4e010840d04de 0x23dc1d382f10219 0x82c210841f00e6 0x29ac50086090cca) (w 0x2342c4871b0e32 0x208c01b8015088a 0xcd41378013017e 0xfb40c0800d0042)))))) (q (q (q (q (q (w 0x8647481928027 0x122c0c0801300f5 0x1624186816e8047 0x1ac4490887b07de) (w 0x60413b40298d6a 0x252009c013005f 0x6040068013006e 0x294c12a40138046)) (q (w 0x2fc5bc871d06ba 0x14140b04023802a 0x122c0e184ef01f6 0x1d61a88c00806f) (w 0xb5c204832b0249 0x1034462407b8822 0x83c29d807b030a 0x34c6878c97174e))) (q (q (w 0x7ec38c86650846 0xa6c00c83df0916 0x541d5835b0336 0x70c01f857f0b4e) (w 0x53200cc181001a 0x39409685a700ea 0x200452f822f0212 0x122c0e18019103a)) (q (w 0x85200cc1810026 0x359a01fc7d30022 0x24a03ac00b0012 0x3244ab407b88f6) (w 0x261c430808102ea 0x195c34e86e901da 0x147c58b80af0c7a 0x1d4112807b0f36)))) (q (q (q (w 0x13c06f407588f6 0xbd405286050366 0x108420f806f022e 0x1c640c686330cca) (w 0x22cc0a282910e36 0x9d42ad8015044a 0x6040068013012e 0x13c0c08102809f)) (q (w 0x13c198802e809f 0x23c0fb823a805f 0x12c15c898d17d6 0x21ac3ea8789109a) (w 0x11f43c7404b844a 0x3402589d70c12 0x1c6436c89210c66 0x8945f187210b8e))) (q (q (w 0xc42c4871b0c7e 0x169c00a8019017e 0x2c2025c013012e 0x1ee237847107a6) (w 0x34112804d032d 0xd1c5e88583052e 0x25c02785870b4e 0xbc00c88230026)) (q (w 0xbc03c809f0302 0x6405f8181001a 0x352c4e581ca809b 0x1ba44488411053a) (w 0x2f0c333860d0f1e 0x2fc0268225088a 0x644118013012e 0x1360c0800d005e))))) (q (q (q (q (w 0x90437a82f101e1 0x18e43bb84f510ae 0x1c9c3d0882d0dba 0x89444e85eb0aa2) (w 0x3ac14b8a0b06ee 0x25c02785a70022 0x640c080bf1046 0x1e60268013005e)) (q (w 0x9b401c85a7009d 0x134017801300f2 0x248412583f0809b 0x1634645871b0046) (w 0x25c00a82b910f2 0x6401788230026 0xddc03a4023809a 0x111414b8a0b007e))) (q (q (w 0x4c04b85a701d6 0x340268019005e 0x472011c0230302 0xc8404c80d7026a) (w 0x19c406a804700ce 0x4044098ba90c56 0x1bac36681b9109a 0x199c2f582eb0db6)) (q (w 0x2a643bb8609100e 0x3ac5058377044a 0xafc2d382ab073e 0x25c13a804f05b6) (w 0x13401788230026 0x6405f8181001a 0x1f2c16081e0808f 0x4c3ea8831088a)))) (q (q (q (w 0x8c0c0800d009a 0x348a027c019017e 0x25c02780470016 0x6401788230026) (w 0x34017807c808f 0x6600c80bf0302 0x8942d380270095 0x6402384f30afe)) (q (w 0x25c0c08023013e 0x4e0178013009a 0x4c16d8a19057d 0x4c5a580548033) (w 0x4c02a8cfd11ae 0x18cc21740238f3e 0x1e32013c0130cb2 0xa644638ceb064a))) (q (q (w 0x9c3cf801300aa 0x1e02011c0250046 0x2140f3807b14aa 0x89c14c8445162e) (w 0x4006801300aa 0x3342d38147017e 0x9e0098322804b 0x592017c01302ed)) (q (w 0x1e6439689cd08fa 0x11140e681cb0f96 0x111423d81ea808f 0x13609b82868097) (w 0x1c7c53586b9039d 0x5400983630e36 0x342228033001a 0x51c20b404f8066))))))) (q (q (q (q (q (q (w 0x28c14440678ae2 0x17ac5c288350602 0x4cc1bc80db08f6 0x1ad420f842108de) (w 0x25c1158b470d56 0x1d6222801300aa 0x108a03cc0010019 0x339c02a407b81b2)) (q (w 0x18cc5dc407d8026 0x13e40ab81d8811b 0x9e401580e30f1e 0x10844d98069055e) (w 0x1ad414f833706fe 0x87404686590d56 0xa644f489fd0f02 0x154113855b0172))) (q (q (w 0x6dc25f8bf10026 0x248c13f8c8a8057 0xa2c15980290b1a 0x89c01585a7002a) (w 0x6dc0098055097e 0xe5c0174029888a 0xa400680010062 0x11140e682848053)) (q (w 0x1540178001001a 0xa420b80c30026 0x39c05f80468057 0x400685a702b2) (w 0xba023c01300aa 0xa40158047019e 0x27a418a87808053 0x154019800d088a)))) (q (q (q (w 0x2fc40cb402b8026 0x11144f485a70f1a 0x154019800d044e 0xae014802b0026) (w 0x544d4820100f9 0x15401482270056 0x215c071402b8026 0x20b40dc84911366)) (q (w 0x11ec10385eb0d66 0x2ac4013872d09e6 0x27f40a780690b4e 0x154113855b048a) (w 0x34222802b0026 0xc5a023c0290066 0x4c01487c50582 0x89c02381e50056))) (q (q (w 0x34222801300aa 0x2b2023c0290066 0x5438981d30582 0x4c02a80470022) (w 0xcc00684450056 0x33d457040298052 0x63a015c4110fe2 0x32023c02700ce)) (q (w 0x9bc08f8be106a6 0x3c444740678052 0x14c23f84ff0a02 0x78c14c83d313be) (w 0x2e403387810f0e 0x33c137855b044e 0x4c02a802904ae 0x13c2d3804680a7))))) (q (q (q (q (w 0x99c02980330026 0xa408f80530056 0x8401280688057 0x156c0158023019a) (w 0xcc00684450052 0x169c1a1402180a6 0x14c01980290026 0x8420682050e26)) (q (w 0x8600980550052 0x484289847b0b25 0x246466d87210b8e 0x4c010801502aa) (w 0xcac0d181228047 0x5438984c5081a 0x840098055012e 0x15438981710046))) (q (q (w 0x161c1a340238026 0xb0c0b340258046 0x192c375863d0d9a 0x2d1c33382b70602) (w 0x1a2c393847b100e 0x15448c80110532 0x13cc01080970026 0x9b400085a7004e)) (q (w 0x842d38ab70ae2 0x460128023081a 0x400985a70699 0x152012c03d0047) (w 0x18a2014c0131352 0x26344e7827d00fe 0x19242e3824115ee 0x1c6c38c87210c66)))) (q (q (q (w 0x3401884cf0052 0xa6456581e3035e 0x9400a815505ae 0x8404b89190022) (w 0x8a012c01300aa 0x8e012802f0332 0x44011803303f1 0x1c6c02586088047)) (q (w 0x4448c80150dde 0x126c019800d0042 0x2f4200ac0130046 0x440ca40258b4e) (w 0x8c24d8033001a 0x94009802100aa 0xcb41364025802a 0x169c01280390996))) (q (q (w 0x126c0088021002a 0x133c03a40118046 0x44010849b0032 0x560178001001a) (w 0x8404b8445007d 0x66000800d0022 0x169c013834b031d 0xbc00080110026)) (q (w 0xbc00a80188047 0x6a403040158046 0x57c04c809b055a 0xa64611871b1242) (w 0x61c49687210b8e 0x24645f1806d002a 0x15414c86330c7e 0x8e01080970026)))))) (q (q (q (q (q (w 0x31c3e281ff0089 0x38c09882c10bde 0x2fac4bc8c2316ba 0x2d413585c706fe) (w 0x5449681290e42 0x12403b806d148a 0x1a7c0ae82ad0482 0x1cec04582990c66)) (q (w 0x246431f8be300aa 0x8c01080970026 0x1541568a210022 0x8e01080970026) (w 0x1f1445484f311b1 0x169c16080e7004e 0x8400080151232 0x1e24012c0110026))) (q (q (w 0x6340f940278022 0x29043338c3b063e 0x246416080190096 0x19644bd8027002a) (w 0xbdc2848097055a 0x842d381e9054a 0x154000800d0022 0x156c01180690026)) (q (w 0x199c366817a8053 0xa4392812108f6 0x273c06e837f1232 0x9c17182170c96) (w 0x25c156865912f6 0x7a415282f70a12 0x3400880210b4e 0x4c02a82990002)))) (q (q (q (w 0xa62ad802300d2 0x1ec0ba83190759 0x10411d80e3088e 0xf40738b9b0e4a) (w 0xa9417b85090052 0x85c2d381e9004e 0x2fac4bc82e30436 0x1aac13e897b06fe)) (q (w 0x5448c864b0cb2 0x3404b8299055a 0x156c01180690002 0x4400980550042) (w 0x24642608b488003 0x1c440b18921002a 0x25c15680010c7e 0x5600980550042))) (q (q (w 0x21d4304849f0031 0x156c01180691232 0xab4000863f0e22 0x4c02a8021012e) (w 0xab40e24001802a 0x4c02a8021012e 0x401280010022 0x62ad802300d2)) (q (w 0x11fc01640118086 0x5600087e48027 0x1f5a00cc0010f21 0x43e640218002) (w 0x9600087b28047 0x16a2013c0010fd1 0x439b40298002 0xb600087a28057))))) (q (q (q (q (w 0x3222017c00100c5 0x465340318002 0xe60008cbe8067 0x2c4201ec0011a19) (w 0x72431440018002 0x9f45f582e300de 0x1c8432485c70066 0x26a414c81450e32)) (q (w 0xce48c806b004a 0xe040548c291389 0x2d0a01fc17d0466 0x130c01f40418466) (w 0x29c020401f803e 0x1062448332807f 0x6c201fc265007d 0x140c140438016))) (q (q (w 0x116289819e800b 0x32023c3dd0019 0x114c006404986de 0x13e074800c8097) (w 0x5d2006c4550019 0x192029c4470892 0x8445cb896b1726 0x18627a802680ab)) (q (w 0x18e648852f069d 0x19609b8135027d 0x1a9c00c803f0059 0xbbc2c4403f9596) (w 0x156031805480cf 0xea031c04f045d 0x7a01dc4e90092 0xa042c4401f84ca)))) (q (q (q (w 0x13e027828e8093 0x11bc09983d100c9 0x20dc076406588e2 0x11fc05b40698146) (w 0x1be1578b8280db 0x14c0ba837b083d 0x1b3440382c30a9a 0x183433186670dd2)) (q (w 0xc7c47b405388f6 0x32402d808104a2 0x215c071805309fe 0x20b41bf806f1666) (w 0x17ac32b86cd0cc6 0xac01086670c1a 0x5423d8299044e 0xee400803a80a7))) (q (q (w 0x1be0ba80c90a8d 0x17b404082b50139 0x1de1808bee80eb 0x16c0648307075d) (w 0x1b203dc0890102 0x22d40ce82910132 0xac01e8025130a 0x1f61958a8480db)) (q (w 0x16203fc44d167d 0x2d04097408989fa 0x220c0f887f91156 0x23646788d30726) (w 0x21ec38188cf18e6 0x23e2b080110e02 0x1c0c27a87350119 0x23c2b0870110f6)))))))) (q (q (q (q (q (w 0x124008408f8022 0x1c40214049811e 0x840558afb0cce 0x1b8c080804100e3) (w 0x288c01683c90046 0x1c7c33c8a530d72 0x12438d87190e3a 0x9c14080610002)) (q (w 0x1c2020c011011e 0x1c6438f821b0d72 0x1844c188a716ee 0x1c601380150902) (w 0x1abc04382a3170d 0x19a402d81431752 0x3f4026866d0c4a 0xe6437a85470202))) (q (q (w 0x1b8c48a8a251026 0x19e450086d914a6 0x1c6c38c871d0e3e 0xa0c03883ed0092) (w 0xa04030802b0792 0x9c02080150022 0x246424041811e 0x1c0a003c00b000e)) (q (w 0x234c003855d011a 0x442ae8703119e 0x282c00b40079126 0x26096800d0096) (w 0x18cc58a81ab0045 0x1ac565803f0032 0x1040148009008e 0x42005c0070056)))) (q (q (q (w 0xa9c027400d8b1a 0x1aa00bc0350076 0x4400682b303f6 0xba006c041000e) (w 0x1b45428163018a 0x540108923061a 0xca017c63f0c36 0xa4008800b0012)) (q (w 0x2e0038041099e 0x8c1ad8ae300f9 0x2c2228ae9083e 0x1c00a8487005e) (w 0x2e53580110082 0xaac159870f00d5 0x1c6c38c86650016 0x144c28c851b001a))) (q (q (w 0x1c02080110a12 0xfbc59284308017 0x2ba4490802b0042 0x107c210871b14d6) (w 0xea023c7190cca 0xa64035803500c6 0xbc10b82e3052e 0x171c38d84870022)) (q (w 0x1c24d800d0e42 0x8c400b402f8082 0xaac01e82b300d6 0x121c0038011005e) (w 0x263400940178082 0xac01282250522 0x149c69f89b08027 0x2cbc23f80bc805f))))) (q (q (q (q (w 0x1ac4e78aad164a 0x19240158013005e 0xbc03540138116 0x5c009803d0566) (w 0x2bec1f88c670116 0x1c02080110042 0x1c6c49086330e32 0x1c842e3871f0d72)) (q (w 0xfc0194013801a 0x24008806b0566 0x10426780290026 0x3438d8633000e) (w 0x1ac0b180368027 0x8740ad86a70316 0x641ad800f005a 0x2b3c20f80470046))) (q (q (w 0x104009844515d2 0x186c53580070936 0x1c64332871b0c66 0x3e4531400d801a) (w 0x29ac42b8a9b00be 0xc744fe80450cf2 0xac00880211482 0x3400a847b0016)) (q (w 0xa4004400f800e 0x17400c40098082 0xc41598acb0066 0x133c008800900d6) (w 0x2600780070082 0x42c07982f10005 0xfa420f8af310ae 0x32c3328a5311f2)))) (q (q (w 0x1cc33c8a6b1402 0x1c6c38c871d00ce 0x24222858914c6 0xac02084cf0022) (w 0x1c00680150016 0x1e48a80888007 0x19941f281b30841 0xf8c18080bd1106)) (w 0x264418b211106 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15704457315),(1,254),(2,960730933800335960648701935640),(3,1747592375670374404),(4,15384998938671155757060),(10,15436021862),(12,10201530392),(13,145140366901257),(14,2804229382568962916361),(15,1040442027123482777),(16,14362280022),(17,13422755912),(18,12214796342),(19,15704457322),(21,983045),(22,11275272232),(28,15704227908),(33,37936104177682),(38,351322555665358852),(40,202317388144687),(41,1035945570093195323),(42,140203236450487),(43,414348759582015496),(44,1747438439814627332),(45,1769956437951479812),(46,118209782292633),(47,1783467236833591300),(48,15704457325),(50,1585317649456660484),(52,56628540227631),(53,12483231802),(55,960752695719494657976284971012),(58,117570913933341456739786770),(59,14647174204573161676869),(60,2089050),(61,881444440688945097702243532804),(62,8781708652006201696422),(63,22817759261),(64,213860246470686),(65,217708537167902),(78,10256632915856673923090),(93,216058464190468),(122,38084041293694983679098910),(127,38084041293694983679123486),(153,23623073871),(168,37935634415634),(186,2878034376010418585604),(208,911157117252113673832617967620),(210,6107504665),(218,38085258972482823352860702),(222,162730942472230),(223,50031134801945),(272,140202699579566),(296,215511728971806),(301,792305202000310208326120210436),(424,140203773485214),(427,187473981136964),(436,23623065631),(507,846849518089026347398855147542),(549,22817759309),(743,3252489),(860,3514721),(898,196266852499492),(1067,23891599405),(1088,2924853),(1089,3416405),(1094,2924885),(1104,2785285),(1114,170428463505446),(1127,3416421),(1129,3416373),(1167,3383639),(1175,1396207697866973234),(1202,27716763698),(1209,20670013476),(1220,175924880646176),(1241,23623065680),(1251,23623073865),(1259,188022327271449),(1268,753689),(1272,196819964190758),(1278,29),(1295,169328817659940),(1347,1396176911071592495),(1383,22817759257),(1396,22817759305),(1401,24696963149),(1412,8120926227),(1419,50581561819156),(1424,22817767443),(1497,9408807852129016660127),(1523,13578199813512034140207),(1525,21475344413),(1553,175925887361063),(1555,1148548761762881719),(1573,1148547113099509926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2108574 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x2e02883690105 0x360ae82a1143d 0x22007ca870369 0x25cc44184451142) (w 0xda458483e302a2 0x1c2c35c88d3088a 0x1584381888300fe 0x10a004c00300f2)) (q (w 0x464698025001a 0xda4099809d07ed 0x185c30f891f0d72 0x15400d80210322) (w 0x2ec2e685ef0cda 0x92400f802d043a 0x8c0a883010022 0x2ba459083e30032))) (q (q (w 0xac441807f159e 0x4624d8079088a 0x9c01c80770015 0x11144e3813300c2) (w 0x1bc03a88b48017 0x133c625800f02c6 0xf4404c830d0016 0x275c4d983f107de)) (q (w 0x126c01585870042 0x1e4222813306d2 0x1a005c025044a 0x2f9c04089650d7e) (w 0xac03080270002 0xad44974001844a 0x1bc011808100fa 0x14940078af30342)))) (q (q (q (w 0xac2c38001099e 0xda400582250936 0x9403c84450266 0x21c1518b168003) (w 0x941128001000f 0x16a000c079088a 0x20461185cd0542 0x644002818b0036)) (q (w 0x13400f802d02b6 0x11c4011801907a2 0xac4e389e91366 0x27f4222813306d2) (w 0x1a7435986e90002 0x4430c863d0cae 0x6001800900f2 0x16590804307c5))) (q (q (w 0x1c467888310ae 0x2204006400b844a 0x2234225400d90ae 0x204006805900f6) (w 0x2c35983690266 0x941128069000e 0x2e00a84450056 0x220c42b807f0009)) (q (w 0x400a8445119e 0x1600180790012 0x9940b181bd0059 0xb3412e826302ea) (w 0x6404583d10462 0x27f41f889b300d6 0xac010805313d2 0x1e4222813306d2))))) (q (q (q (w 0x151c1a88060801b 0x2bcc0b181751766 0x88c015850913e2 0x3d412d8064801f) (w 0x88423781ed07a2 0x89c035800f184e 0x4cc124802b0b0e 0x26240ad801c801f)) (q (w 0x2140df81a500ae 0x1c12008c4450272 0x4e42b815d0542 0x13fc18383570895) (w 0xb40ad8190802f 0x9440d0801b00ba 0x17c02d80190b9e 0x3c0ba80130022))) (q (q (w 0xda400a80170056 0x3e03c84450266 0x1c174822701fd 0x3c09b8beb0546) (w 0x1ba41b48133001a 0x195c34e86b30d9a 0x11142c380050c32 0x24000800b0492)) (w 0x300f2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  intro h26 h28 h32 h41 h42 h44 h47 h48 h50 h52 h56 h58 h59 h61 h64 h81 h90 h97 h114 h122 h123 h125 h126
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
  have u106 := (R u42 Z2117 42)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108574 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u71 Z1144 71),Z2214,Z3441⟩,⟨(R u26 Z433 26),(R Z1454 u61 61),(R u57 Z2499 57),Z3661⟩,⟨(R u6 Z653 6),(R u50 (R u42 Z1701 42) 50),(R u56 (R u50 Z2766 50) 56),Z3858⟩,⟨(R u81 Z937 81),(R u6 Z1921 6),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z4015⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z1215 u96 96) u120 120),(R (R (R Z2299 u41 41) u47 47) u61 61),Z3515⟩,⟨Z500,(R u32 (R u26 Z1492 26) 32),Z2613,Z3721⟩,⟨(R u71 Z721 71),Z1768,Z2824,Z3886⟩,⟨Z999,(R u7 Z1962 7),(R (R Z3260 u123 123) u125 125),Z4043⟩⟩,⟨⟨(R u7 Z287 7),(R (R (R u26 Z1292 26) u28 28) u58 58),(R Z2328 u125 125),Z3577⟩,⟨Z562,Z1549,Z2682,Z3776⟩,⟨(R u81 (R u65 Z821 65) 81),(R (R Z1825 u44 44) u52 52),(R u56 Z2869 56),Z3945⟩,⟨Z1045,(R u71 Z2004 71),Z3333,Z4087⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z1373 u123 123),Z2424,Z3620⟩,⟨(R Z602 u5 5),(R u32 Z1595 32),Z2727,Z3809⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),Z1866,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3987⟩,⟨(R u70 Z1097 70),(R u42 Z2135 42),Z3385,Z4139⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u71 Z1152 71),(R Z2221 u123 123),Z3456⟩,⟨(R (R (R (R Z472 u66 66) u73 73) u90 90) u106 106),Z1466,(R u121 (R u81 Z2529 81) 121),Z3670⟩,⟨(R u70 Z668 70),(R (R (R (R Z1743 u66 66) u97 97) u106 106) u114 114),Z2806,Z3862⟩,⟨Z952,Z1926,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z4022⟩⟩,⟨⟨(R u6 Z256 6),(R u57 (R u26 Z1226 26) 57),Z2306,Z3522⟩,⟨Z519,(R (R Z1528 u90 90) u96 96),(R (R Z2618 u52 52) u59 59),Z3735⟩,⟨(R u71 Z729 71),Z1778,Z2845,Z3909⟩,⟨Z1003,(R u7 Z1974 7),(R (R (R Z3315 u96 96) u112 112) u120 120),Z4065⟩⟩,⟨⟨(R u71 Z301 71),Z1322,(R u48 Z2333 48),Z3591⟩,⟨Z575,Z1571,(R (R Z2695 u114 114) u120 120),Z3783⟩,⟨(R u81 (R u65 Z830 65) 81),Z1840,(R (R u56 Z2883 56) u64 64),Z3959⟩,⟨(R u6 Z1060 6),(R u48 Z2016 48),Z3341,Z4107⟩⟩,⟨⟨(R u1 Z370 1),Z1411,(R Z2432 u112 112),Z3629⟩,⟨Z616,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2747 u125 125),Z3827⟩,⟨Z907,(R Z1876 u5 5),Z3096,Z3995⟩,⟨(R u70 Z1103 70),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3403,Z4159⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1158,Z2259,Z3500⟩,⟨Z481,(R Z1478 u125 125),(R u50 Z2560 50),Z3708⟩,⟨Z686,Z1749,(R u56 Z2810 56),Z3868⟩,⟨(R (R Z977 u28 28) u52 52),(R u70 Z1941 70),(R (R (R Z3236 u47 47) u59 59) u64 64),Z4029⟩⟩,⟨⟨(R u70 Z272 70),(R u121 Z1255 121),Z2313,Z3564⟩,⟨(R (R Z526 u67 67) u73 73),(R u32 Z1537 32),Z2627,Z3758⟩,⟨Z739,(R (R Z1795 u67 67) u97 97),Z2850,Z3921⟩,⟨(R (R Z1025 u5 5) u17 17),(R u71 Z1991 71),Z3320,Z4072⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1346 u28 28) u59 59),(R u48 (R u42 Z2342 42) 48),Z3611⟩,⟨Z579,Z1576,Z2701,Z3789⟩,⟨(R u81 (R u65 Z837 65) 81),Z1847,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z3973⟩,⟨(R u6 Z1073 6),(R u56 (R u48 Z2025 48) 56),Z3372,Z4123⟩⟩,⟨⟨(R u1 Z382 1),(R (R Z1424 u90 90) u96 96),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3649⟩,⟨Z633,(R u1 Z1653 1),(R Z2752 u125 125),Z3831⟩,⟨(R Z924 u17 17),Z1892,(R (R Z3101 u122 122) u123 123),Z4003⟩,⟨(R u7 Z1116 7),(R (R (R (R Z2193 u41 41) u44 44) u47 47) u59 59),Z3425,(R u7 Z1116 7)⟩⟩⟩,⟨⟨⟨Z162,(R u32 Z1174 32),(R (R Z2272 u106 106) u112 112),Z3509⟩,⟨Z490,(R u32 (R u26 Z1482 26) 32),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3715⟩,⟨(R u7 Z700 7),Z1757,(R u56 Z2814 56),Z3882⟩,⟨Z992,(R u70 Z1950 70),Z3247,Z4036⟩⟩,⟨⟨(R u70 Z279 70),(R u26 Z1275 26),(R Z2323 u125 125),Z3570⟩,⟨(R (R Z551 u28 28) u44 44),(R u32 Z1541 32),(R Z2644 u123 123),Z3762⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R Z1820 u44 44) u52 52),(R Z2856 u120 120),Z3937⟩,⟨(R u81 Z1037 81),(R u71 Z1999 71),Z3325,Z4080⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1365,Z2419,Z3616⟩,⟨Z590,(R Z1584 u96 96),Z2723,Z3803⟩,⟨(R u50 Z858 50),Z1851,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3981⟩,⟨Z1079,(R (R Z2062 u112 112) u120 120),Z3378,Z4131⟩⟩,⟨⟨(R u26 Z424 26),Z1442,Z2488,Z3654⟩,⟨(R u6 Z647 6),Z1693,(R u56 Z2757 56),Z3839⟩,⟨Z929,(R u6 Z1909 6),(R u126 Z3199 126),Z4009⟩,⟨(R u7 Z1126 7),Z2197,Z3434,(R u7 Z1126 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R u71 Z1146 71),(R Z2217 u123 123),Z3443⟩,⟨(R u42 Z434 42),Z1457,(R u57 Z2502 57),Z3663⟩,⟨Z656,(R u50 Z1705 50),(R u126 Z2787 126),Z3859⟩,⟨(R u81 Z939 81),(R u6 Z1923 6),(R u126 (R (R Z3207 u122 122) u125 125) 126),Z4017⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1216,(R (R (R Z2302 u41 41) u47 47) u61 61),Z3517⟩,⟨Z506,(R u32 (R u26 Z1493 26) 32),(R (R Z2615 u52 52) u59 59),Z3722⟩,⟨(R u71 Z723 71),Z1769,Z2832,Z3900⟩,⟨Z1000,(R u7 Z1965 7),(R Z3261 u125 125),Z4045⟩⟩,⟨⟨(R u7 Z295 7),(R (R (R u26 Z1293 26) u28 28) u58 58),Z2329,Z3578⟩,⟨Z563,Z1550,Z2683,Z3778⟩,⟨(R u81 (R u65 Z824 65) 81),Z1830,(R u56 Z2875 56),Z3949⟩,⟨(R u81 Z1048 81),Z2005,Z3335,Z4089⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z1374 u123 123),Z2425,Z3623⟩,⟨(R Z604 u5 5),(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2729,Z3823⟩,⟨Z898,Z1869,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3988⟩,⟨(R u70 Z1099 70),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3386,Z4153⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u71 Z1153 71),(R Z2222 u123 123),Z3460⟩,⟨Z474,Z1468,(R u121 (R u81 Z2532 81) 121),Z3672⟩,⟨(R u70 Z670 70),(R (R (R (R Z1744 u66 66) u97 97) u106 106) u114 114),(R u56 Z2807 56),Z3863⟩,⟨(R (R Z973 u28 28) u52 52),(R u70 Z1935 70),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4023⟩⟩,⟨⟨(R u6 Z257 6),(R u57 Z1229 57),Z2307,Z3524⟩,⟨(R (R Z521 u67 67) u73 73),Z1534,(R (R Z2619 u52 52) u59 59),Z3737⟩,⟨(R u71 Z730 71),Z1780,Z2846,Z3911⟩,⟨Z1004,(R u7 Z1977 7),Z3317,Z4067⟩⟩,⟨⟨(R u71 Z302 71),Z1336,(R u42 Z2334 42),Z3593⟩,⟨Z576,Z1572,(R (R Z2696 u114 114) u120 120),Z3784⟩,⟨(R u81 (R u65 Z832 65) 81),Z1842,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3961⟩,⟨(R u6 Z1063 6),(R u56 (R u48 Z2019 48) 56),Z3351,Z4108⟩⟩,⟨⟨(R u1 Z373 1),Z1421,(R Z2433 u112 112),Z3642⟩,⟨Z622,(R u1 Z1644 1),(R Z2748 u125 125),Z3828⟩,⟨Z916,Z1880,Z3098,Z3996⟩,⟨Z1105,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3410,Z4161⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1163,Z2269,Z3501⟩,⟨Z484,(R Z1479 u125 125),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3710⟩,⟨(R u7 Z688 7),Z1751,(R u56 Z2811 56),Z3875⟩,⟨Z979,(R u70 Z1944 70),(R (R (R Z3237 u47 47) u59 59) u61 61),Z4031⟩⟩,⟨⟨(R u70 Z273 70),(R u121 (R u81 Z1257 81) 121),Z2315,Z3566⟩,⟨Z527,(R u32 Z1538 32),Z2630,Z3759⟩,⟨(R u48 Z746 48),(R (R Z1798 u67 67) u97 97),(R Z2853 u120 120),Z3927⟩,⟨(R (R Z1027 u5 5) u17 17),(R u71 Z1993 71),Z3321,Z4074⟩⟩,⟨⟨(R u71 Z313 71),Z1353,(R u126 Z2363 126),Z3613⟩,⟨Z580,Z1578,Z2712,Z3791⟩,⟨(R u81 Z840 81),Z1848,(R u121 Z2942 121),Z3977⟩,⟨(R u6 Z1074 6),(R u56 (R u48 Z2028 48) 56),Z3373,Z4126⟩⟩,⟨⟨(R u1 Z385 1),(R (R Z1427 u90 90) u96 96),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3651⟩,⟨(R u6 Z638 6),(R u1 Z1656 1),Z2753,Z3833⟩,⟨(R u81 Z925 81),(R (R Z1900 u69 69) u97 97),(R (R Z3102 u122 122) u123 123),Z4004⟩,⟨(R u7 Z1118 7),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3427,(R u7 Z1118 7)⟩⟩⟩,⟨⟨⟨Z163,(R u56 (R u32 Z1178 32) 56),(R (R Z2275 u106 106) u112 112),Z3510⟩,⟨Z493,(R u32 Z1483 32),Z2594,Z3716⟩,⟨(R u7 Z703 7),Z1758,(R u56 Z2815 56),Z3883⟩,⟨Z994,(R u70 Z1951 70),Z3257,Z4038⟩⟩,⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),(R u26 Z1277 26),(R Z2325 u125 125),Z3572⟩,⟨(R (R Z552 u28 28) u44 44),(R u32 Z1543 32),(R Z2645 u123 123),Z3763⟩,⟨(R (R Z789 u96 96) u112 112),(R Z1821 u44 44),(R Z2857 u120 120),Z3939⟩,⟨Z1039,(R u71 Z2000 71),Z3327,Z4081⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1370 u123 123),Z2420,Z3617⟩,⟨Z596,(R Z1585 u96 96),(R Z2724 u61 61),Z3805⟩,⟨(R u50 (R u26 Z860 26) 50),Z1852,Z3052,Z3982⟩,⟨(R u70 Z1091 70),(R (R Z2063 u112 112) u120 120),Z3380,Z4134⟩⟩,⟨⟨(R u42 Z425 42),Z1449,(R u57 (R u50 Z2490 50) 57),Z3656⟩,⟨(R u6 Z648 6),(R u50 Z1696 50),(R u50 Z2759 50),Z3840⟩,⟨Z931,(R u6 Z1912 6),(R u126 Z3200 126),Z4010⟩,⟨(R u7 Z1127 7),Z2201,Z3436,(R u7 Z1127 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u71 Z1148 71),(R Z2219 u123 123),Z3445⟩,⟨(R u42 (R u26 Z437 26) 42),Z1460,(R u57 Z2505 57),Z3665⟩,⟨(R u70 Z664 70),(R u50 (R u42 Z1707 42) 50),(R u126 Z2788 126),Z3860⟩,⟨Z942,(R u6 Z1924 6),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4018⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),(R u57 (R u26 Z1220 26) 57),Z2303,Z3519⟩,⟨Z507,(R u126 Z1516 126),(R (R Z2616 u52 52) u59 59),Z3724⟩,⟨(R u71 Z726 71),Z1772,Z2843,Z3903⟩,⟨Z1001,(R u7 Z1968 7),(R (R Z3263 u123 123) u125 125),Z4047⟩⟩,⟨⟨(R u7 Z297 7),(R (R u26 Z1294 26) u58 58),(R u48 (R u42 Z2330 42) 48),Z3579⟩,⟨Z573,Z1553,Z2693,Z3780⟩,⟨(R u81 (R u65 Z826 65) 81),Z1833,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3951⟩,⟨(R Z1054 u69 69),Z2011,Z3337,Z4103⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1409,Z2427,Z3625⟩,⟨Z609,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2738,Z3825⟩,⟨Z903,(R Z1874 u5 5),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3991⟩,⟨(R u70 Z1100 70),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3388,Z4155⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1155 71),Z2257,Z3463⟩,⟨Z478,(R Z1476 u125 125),(R u50 Z2548 50),Z3683⟩,⟨(R u70 Z679 70),Z1746,(R u56 Z2808 56),Z3864⟩,⟨(R (R Z975 u28 28) u52 52),(R u70 Z1938 70),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z4026⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z1232 57),Z2309,Z3530⟩,⟨(R (R Z522 u67 67) u73 73),(R u32 Z1535 32),Z2623,Z3739⟩,⟨(R u71 Z732 71),Z1789,Z2847,Z3915⟩,⟨Z1013,(R Z1979 u47 47),Z3318,Z4068⟩⟩,⟨⟨(R u71 Z303 71),(R (R Z1344 u28 28) u59 59),(R u42 Z2336 42),Z3594⟩,⟨Z577,Z1573,(R (R Z2699 u114 114) u120 120),Z3786⟩,⟨(R u81 (R u65 Z834 65) 81),Z1844,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3967⟩,⟨(R u6 Z1069 6),(R u48 Z2022 48),Z3352,Z4110⟩⟩,⟨⟨(R u1 Z376 1),(R (R Z1422 u90 90) u96 96),(R u48 Z2450 48),Z3644⟩,⟨(R (R Z627 u69 69) u73 73),(R u1 Z1647 1),(R Z2750 u125 125),Z3829⟩,⟨(R Z919 u17 17),Z1881,(R (R Z3099 u122 122) u123 123),Z3997⟩,⟨Z1110,Z2170,Z3422,Z4166⟩⟩⟩,⟨⟨⟨Z141,(R u56 Z1170 56),(R (R Z2270 u106 106) u112 112),Z3505⟩,⟨Z486,(R Z1480 u125 125),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3712⟩,⟨(R u7 Z694 7),Z1752,(R u56 Z2812 56),Z3880⟩,⟨Z985,(R u70 Z1947 70),Z3245,Z4033⟩⟩,⟨⟨(R u70 Z277 70),(R u121 (R u81 Z1260 81) 121),Z2317,Z3568⟩,⟨Z528,(R u32 Z1539 32),(R Z2641 u123 123),Z3760⟩,⟨(R u48 (R u32 Z749 32) 48),Z1799,(R Z2854 u120 120),Z3929⟩,⟨Z1032,(R u71 Z1994 71),Z3322,Z4076⟩⟩,⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z1354,(R u126 Z2365 126),Z3614⟩,⟨Z581,Z1579,(R Z2721 u61 61),Z3792⟩,⟨Z845,Z1849,(R u121 Z2943 121),Z3979⟩,⟨(R u6 Z1076 6),Z2038,Z3375,Z4127⟩⟩,⟨⟨(R Z391 u41 41),Z1428,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3652⟩,⟨(R u6 Z641 6),(R u1 Z1659 1),(R u56 (R u50 Z2754 50) 56),Z3835⟩,⟨(R u81 Z926 81),(R (R Z1901 u69 69) u97 97),(R Z3103 u123 123),Z4005⟩,⟨(R u7 Z1120 7),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3432,(R u7 Z1120 7)⟩⟩⟩,⟨⟨⟨Z164,(R u56 (R u32 Z1181 32) 56),Z2276,Z3512⟩,⟨Z495,(R u32 Z1484 32),Z2607,Z3718⟩,⟨(R Z709 u47 47),Z1760,Z2817,Z3884⟩,⟨Z996,Z1952,(R (R Z3258 u123 123) u125 125),Z4039⟩⟩,⟨⟨(R u7 Z285 7),(R u26 Z1286 26),(R Z2326 u125 125),Z3574⟩,⟨(R (R Z553 u28 28) u44 44),(R u32 Z1544 32),(R Z2646 u123 123),Z3764⟩,⟨(R (R Z790 u96 96) u112 112),(R (R Z1823 u44 44) u52 52),(R u56 Z2862 56),Z3940⟩,⟨(R u81 Z1041 81),(R u71 Z2002 71),Z3328,Z4084⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z1371 u123 123),Z2421,Z3618⟩,⟨Z599,(R u32 Z1589 32),(R Z2725 u61 61),Z3806⟩,⟨(R u50 (R u26 Z863 26) 50),Z1853,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3985⟩,⟨(R u70 Z1093 70),(R u121 Z2102 121),Z3382,Z4135⟩⟩,⟨⟨(R u42 Z428 42),(R Z1450 u61 61),(R u57 (R u50 Z2493 50) 57),Z3658⟩,⟨(R u6 Z650 6),(R u42 Z1698 42),(R u50 Z2760 50),Z3841⟩,⟨Z933,(R u6 Z1918 6),(R u126 Z3204 126),Z4013⟩,⟨(R u7 Z1129 7),Z2205,Z3437,(R u7 Z1129 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u71 Z1150 71),(R Z2220 u123 123),Z3446⟩,⟨(R u42 (R u26 Z440 26) 42),Z1462,(R u121 Z2525 121),Z3666⟩,⟨(R u70 Z667 70),(R u50 (R u42 Z1710 42) 50),(R (R Z2802 u114 114) u120 120),Z3861⟩,⟨Z951,(R u6 Z1925 6),Z3211,Z4020⟩⟩,⟨⟨(R u6 Z255 6),(R u57 (R u26 Z1223 26) 57),Z2304,Z3521⟩,⟨Z510,(R u126 Z1517 126),(R Z2617 u52 52),Z3733⟩,⟨(R u71 Z727 71),Z1777,Z2844,Z3905⟩,⟨Z1002,(R u7 Z1971 7),(R u126 Z3291 126),Z4063⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R u26 Z1295 26) u28 28) u58 58),(R u48 Z2331 48),Z3589⟩,⟨Z574,Z1560,(R (R Z2694 u114 114) u120 120),Z3782⟩,⟨(R u81 (R u65 Z828 65) 81),Z1835,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3955⟩,⟨Z1057,(R u56 Z2014 56),Z3339,Z4104⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1410,(R Z2430 u112 112),Z3627⟩,⟨Z610,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2742,Z3826⟩,⟨Z905,(R Z1875 u5 5),Z3095,Z3992⟩,⟨(R u70 Z1102 70),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3390,Z4157⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1156 71),Z2258,Z3498⟩,⟨Z480,(R Z1477 u125 125),(R u50 Z2551 50),Z3707⟩,⟨Z682,Z1748,(R u56 Z2809 56),Z3866⟩,⟨(R (R Z976 u28 28) u52 52),(R u70 Z1940 70),(R (R (R Z3235 u47 47) u61 61) u64 64),Z4027⟩⟩,⟨⟨(R u70 Z271 70),(R u57 Z1235 57),Z2311,Z3563⟩,⟨(R (R Z524 u67 67) u73 73),(R u32 Z1536 32),Z2626,Z3756⟩,⟨Z735,(R (R Z1794 u67 67) u97 97),Z2849,Z3919⟩,⟨Z1019,(R u71 Z1988 71),Z3319,Z4071⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1345 u28 28) u59 59),(R u48 (R u42 Z2340 42) 48),Z3596⟩,⟨Z578,Z1575,Z2700,Z3787⟩,⟨(R u81 (R u65 Z835 65) 81),Z1846,(R u57 Z2927 57),Z3969⟩,⟨(R u6 Z1071 6),(R u56 Z2023 56),Z3353,Z4112⟩⟩,⟨⟨(R u1 Z379 1),(R (R Z1423 u90 90) u96 96),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3645⟩,⟨(R (R Z628 u69 69) u73 73),(R u1 Z1650 1),(R Z2751 u125 125),Z3830⟩,⟨(R Z921 u17 17),Z1886,(R (R Z3100 u122 122) u123 123),Z3998⟩,⟨(R u7 Z1113 7),(R (R (R (R Z2191 u41 41) u44 44) u47 47) u59 59),Z3424,(R u7 Z1113 7)⟩⟩⟩,⟨⟨⟨Z161,(R u56 (R u32 Z1172 32) 56),(R (R Z2271 u106 106) u112 112),Z3508⟩,⟨Z487,Z1481,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3713⟩,⟨(R u7 Z697 7),Z1754,(R u56 Z2813 56),Z3881⟩,⟨Z986,(R u70 Z1949 70),Z3246,Z4034⟩⟩,⟨⟨(R u70 Z278 70),(R u26 Z1274 26),Z2320,Z3569⟩,⟨(R (R Z550 u28 28) u44 44),(R u32 Z1540 32),(R Z2642 u123 123),Z3761⟩,⟨(R u48 (R u32 Z755 32) 48),Z1800,(R Z2855 u120 120),Z3933⟩,⟨(R u81 Z1035 81),(R u71 Z1997 71),Z3323,Z4078⟩⟩,⟨⟨Z315,Z1356,(R (R Z2377 u106 106) u112 112),Z3615⟩,⟨Z587,(R Z1581 u96 96),(R Z2722 u61 61),Z3801⟩,⟨(R u26 Z856 26),Z1850,(R u121 Z2944 121),Z3980⟩,⟨(R u6 Z1077 6),(R (R Z2061 u112 112) u120 120),Z3376,Z4129⟩⟩,⟨⟨Z421,Z1439,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3653⟩,⟨(R u6 Z644 6),(R Z1661 u41 41),(R u56 Z2756 56),Z3837⟩,⟨(R u81 Z928 81),Z1905,(R u126 Z3198 126),Z4006⟩,⟨(R u7 Z1122 7),(R (R (R Z2196 u41 41) u47 47) u59 59),Z3433,(R u7 Z1122 7)⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1213 u96 96) u120 120),(R (R (R Z2297 u41 41) u47 47) u61 61),Z3514⟩,⟨Z496,(R u26 Z1487 26),Z2610,Z3719⟩,⟨(R u71 Z720 71),Z1763,Z2819,Z3885⟩,⟨Z998,Z1958,(R (R Z3259 u123 123) u125 125),Z4042⟩⟩,⟨⟨(R u7 Z286 7),(R (R (R u26 Z1291 26) u28 28) u58 58),(R Z2327 u125 125),Z3575⟩,⟨Z561,Z1547,Z2681,Z3775⟩,⟨(R (R Z791 u96 96) u112 112),(R (R Z1824 u44 44) u52 52),(R u56 Z2863 56),Z3943⟩,⟨(R u81 Z1043 81),(R u71 Z2003 71),Z3331,Z4085⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z1372 u123 123),Z2422,Z3619⟩,⟨(R Z601 u5 5),(R u32 Z1590 32),(R Z2726 u61 61),Z3808⟩,⟨(R u81 Z872 81),Z1860,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3986⟩,⟨(R u70 Z1095 70),(R (R (R Z2112 u73 73) u97 97) u106 106),Z3384,Z4137⟩⟩,⟨⟨(R u42 (R u26 Z431 26) 42),(R Z1451 u61 61),(R u57 (R u50 Z2496 50) 57),Z3660⟩,⟨(R u6 Z651 6),(R u50 Z1699 50),(R u56 (R u50 Z2765 50) 56),Z3854⟩,⟨(R u81 Z935 81),(R u6 Z1920 6),(R u126 (R (R Z3205 u122 122) u125 125) 126),Z4014⟩,⟨(R u7 Z1130 7),Z2209,Z3439,(R u7 Z1130 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
