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
private def s2108574 : Store4 := (node (node (node (node (node (lf 286739) (lf 4228243495) (lf 1761367) (lf 3162391)) (node (lf 1946361877) (lf 1531963) (lf 1144036915261587614) (lf 3293511)) (node (lf 6241624093) (lf 175926021685296) (lf 1071986469458690218) (lf 3391859)) (node (lf 88859811120685952352403462) (lf 14698520779) (lf 141303956054201) (lf 15704342545))) (node (node (lf 92369178460297) (lf 401455) (lf 136903762043081) (lf 3440927)) (node (lf 84023517438318590189256710) (lf 105015911211163) (lf 1925347) (lf 3473749)) (node (lf 4228112407) (lf 598085) (lf 7449960551) (lf 3359103)) (node (lf 101716168335497) (lf 14027432139) (lf 210015244632126) (lf 100066832859176))) (node (node (lf 647185) (lf 3959840787) (lf 121510733439179) (lf 3260715)) (node (lf 101715094462601) (lf 103916332482716) (lf 128108608643271) (lf 3440993)) (node (lf 88521290514576) (lf 127007486189767) (lf 131407411994799) (lf 15704342533)) (node (lf 10994736874783114616866) (lf 7449731143) (lf 3162371) (lf 139650191573046))) (node (node (lf 1319057) (lf 105015777091735) (lf 761933) (lf 3359035)) (node (lf 10404224882845128286226) (lf 105015911309487) (lf 136355080093864) (lf 3539303)) (node (lf 335909) (lf 128107668906181) (lf 202317522141232) (lf 10200743953)) (node (lf 90673421238059478307651620) (lf 5436448841) (lf 3178761) (lf 128657222615126)))) (node (node (node (lf 303109) (lf 11879702695) (lf 188022327394326) (lf 3375385)) (node (lf 1278101) (lf 94902964506261946789871642) (lf 193520221159456) (lf 3424585)) (node (lf 12684861595) (lf 1630405) (lf 1941613) (lf 3539315)) (node (lf 127005875364007) (lf 15772278987) (lf 140754200232120) (lf 17046683665))) (node (node (lf 368657) (lf 97318524526761) (lf 136354006221000) (lf 3211559)) (node (lf 118209782161559) (lf 855787295844155546) (lf 7315431461) (lf 3408215)) (node (lf 14966595743) (lf 1630279) (lf 8523735143) (lf 3473791)) (node (lf 128105521225897) (lf 14832771277) (lf 210015244632126) (lf 119858042454056))) (node (node (lf 1433745) (lf 4094058517) (lf 120410684874907) (lf 3375413)) (node (lf 7969714099905612644488) (lf 4228341791) (lf 131407143526599) (lf 3539297)) (node (lf 2886000675) (lf 15503909063) (lf 140203773452463) (lf 1187847)) (node (lf 129205167038635) (lf 13893198023) (lf 3227907) (lf 126456320278586))) (node (node (lf 1812111379) (lf 105015642742935) (lf 121510666272924) (lf 3309887)) (node (lf 120409073885339) (lf 140200551866527) (lf 61030076801099) (lf 3457387)) (node (lf 1368103) (lf 8560262142083443769540) (lf 1859795) (lf 12214255633)) (node (lf 12685025453) (lf 114912791199888) (lf 3195149) (lf 128657491050586)))) (node (node (node (lf 319495) (lf 12819226795) (lf 119311441649815) (lf 3490073)) (node (lf 30238650343447) (lf 11584834533905444192282) (lf 843875) (lf 3162443)) (node (lf 14832345237) (lf 1663175) (lf 7315742797) (lf 3424633)) (node (lf 1384489) (lf 5436448843) (lf 17248919741) (lf 102264782405656))) (node (node (lf 1417361) (lf 450611) (lf 1794139) (lf 3408169)) (node (lf 963870386419859607) (lf 499771) (lf 195720318058532) (lf 3539287)) (node (lf 12819095703) (lf 56630687948871) (lf 8523735087) (lf 10200743941)) (node (lf 8560118005452542083208) (lf 15906611405) (lf 140203773386943) (lf 139649252048936))) (node (node (lf 1695919) (lf 169328817504276) (lf 990912328639266970) (lf 3506485)) (node (lf 7969822190145161560200) (lf 8523341879) (lf 1044962122311188646) (lf 3457381)) (node (lf 6644129827) (lf 44535120453701) (lf 1144045712696787118) (lf 12482723847)) (node (lf 1417261) (lf 16040714439) (lf 3326211) (lf 117661166649416))) (node (node (lf 3422773267) (lf 855785096552431766) (lf 140202699612367) (lf 3440961)) (node (lf 1286173) (lf 1144019321196298414) (lf 13355938164705535279146) (lf 3342703)) (node (lf 56628003282983) (lf 8560262142083443769480) (lf 2039929) (lf 13422362641)) (node (lf 8707709976289488486564) (lf 1761491) (lf 3326221) (lf 136354877866086)))) (node (node (node (lf 79790579942186610048679940) (lf 16040583343) (lf 999917878962176150) (lf 3244315)) (node (lf 47830836371475) (lf 103916399648923) (lf 6913024035) (lf 3342667)) (node (lf 2214846491) (lf 1859787) (lf 15906726093) (lf 3539321)) (node (lf 1333091880732508168) (lf 7315529805) (lf 17181671612) (lf 126454038577176))) (node (node (lf 1679533) (lf 3959873587) (lf 190221619118106) (lf 3522857)) (node (lf 1261025489527685140) (lf 499757) (lf 1612349146651181126) (lf 3490139)) (node (lf 2214846489) (lf 13893181639) (lf 69826438291503) (lf 13422362629)) (node (lf 58827831877675) (lf 5436465223) (lf 1153061708313116862) (lf 119858981978166))) (node (node (lf 270353) (lf 1396149973036711974) (lf 6241869901) (lf 3424567)) (node (lf 50031738724379) (lf 69823216705583) (lf 136904835915945) (lf 3408231)) (node (lf 2751766563) (lf 1477224663142137864) (lf 7449747505) (lf 15435874311)) (node (lf 7315267629) (lf 5436465229) (lf 3482023) (lf 136352864600136))) (node (node (lf 1677893651) (lf 136901614297241) (lf 1144036915530088654) (lf 3547567)) (node (lf 4093911069) (lf 4228358193) (lf 131407411962059) (lf 3457393)) (node (lf 56628540137507) (lf 58829979639883) (lf 3080313) (lf 14630469649)) (node (lf 4228259887) (lf 22817767444) (lf 3260687) (lf 139654620758136))))) (node (node (node (node (lf 1161947396767268868) (lf 7449468967) (lf 22951944262) (lf 3211543)) (node (lf 204821) (lf 34638710399019) (lf 6241787937) (lf 3342663)) (node (lf 85837127663781805736280084) (lf 175926021685280) (lf 1071986469458493610) (lf 3424627)) (node (lf 100617059377319) (lf 15772262603) (lf 136904835801273) (lf 15704662122))) (node (node (lf 109961364504713) (lf 3288703017) (lf 119311441666201) (lf 3391779)) (node (lf 84023517546408279781031942) (lf 102816351084699) (lf 7315677253) (lf 3490133)) (node (lf 10551816850933027127318) (lf 630853) (lf 8523735147) (lf 3383707)) (node (lf 128105521160359) (lf 14832738507) (lf 25636626494) (lf 102265856147496))) (node (node (lf 385055) (lf 12550856883) (lf 121510733439131) (lf 3309867)) (node (lf 119307280507017) (lf 1564735) (lf 131407277777095) (lf 3473761)) (node (lf 88521290481808) (lf 127008023060679) (lf 140203773485263) (lf 16643981317)) (node (lf 10994736881380318609451) (lf 14027448523) (lf 3187075) (lf 109963645616186))) (node (node (lf 1450129) (lf 101717107859607) (lf 761885) (lf 3391803)) (node (lf 10404368998033204142098) (lf 105015911309471) (lf 128108541313192) (lf 3359083)) (node (lf 368677) (lf 119310502109321) (lf 202317387923504) (lf 10201735192)) (node (lf 12684992683) (lf 663629) (lf 3211529) (lf 136353804124246)))) (node (node (node (lf 565253) (lf 12819243183) (lf 188022327394326) (lf 3408153)) (node (lf 10470228117) (lf 11584834534455804051498) (lf 23622975520) (lf 3457353)) (node (lf 14832345243) (lf 1663173) (lf 893035) (lf 3252619)) (node (lf 100067236446375) (lf 129207314800843) (lf 136904768684216) (lf 17046839422))) (node (node (lf 630801) (lf 97318457409680) (lf 119311374549144) (lf 3227943)) (node (lf 118209782210711) (lf 846779546229620890) (lf 195720318304324) (lf 3424599)) (node (lf 10671579287) (lf 47834058006599) (lf 7449927759) (lf 3506559)) (node (lf 128104984289417) (lf 15906513101) (lf 141304358887647) (lf 126455112319016))) (node (node (lf 1695889) (lf 169328817618980) (lf 999920078253867210) (lf 3391797)) (node (lf 7969822190145161576596) (lf 8523341883) (lf 131407143297191) (lf 3375461)) (node (lf 3422871587) (lf 127008023109831) (lf 1144045712696983758) (lf 10200743943)) (node (lf 129205167055019) (lf 14966972619) (lf 3252619) (lf 128655343566906))) (node (node (lf 3422724115) (lf 855785096552530086) (lf 122610245099727) (lf 3350935)) (node (lf 120409073901723) (lf 140200551833775) (lf 13355938164705535475786) (lf 3506539)) (node (lf 30239321546787) (lf 7969930299079227113608) (lf 1859763) (lf 12215001142)) (node (lf 15906250925) (lf 114912791167120) (lf 3244301) (lf 136354072559706)))) (node (node (node (lf 581639) (lf 16040452267) (lf 122609976631447) (lf 3522841)) (node (lf 47830836387863) (lf 105016045559987) (lf 876643) (lf 3195211)) (node (lf 14832607389) (lf 1728711) (lf 7315742765) (lf 3449251)) (node (lf 26940786663461) (lf 5167996997) (lf 17248788669) (lf 109961363914776))) (node (node (lf 1679505) (lf 483379) (lf 190221686366282) (lf 3424553)) (node (lf 117659959279767) (lf 4094124077) (lf 1892455) (lf 3359067)) (node (lf 14966579351) (lf 12027664488512367419398) (lf 69826438324327) (lf 11274616837)) (node (lf 8560118009301034123400) (lf 8707854109071898132676) (lf 140754603065566) (lf 102266795671606))) (node (node (lf 113261375897744) (lf 1499191) (lf 999919527894007962) (lf 3522869)) (node (lf 1269787) (lf 8523341871) (lf 1071984270166769830) (lf 3506533)) (node (lf 87650737709102135901454371) (lf 1477224663142154308) (lf 1144045712428351662) (lf 13422362631)) (node (lf 3288703019) (lf 16040845519) (lf 3350935) (lf 119860189937736))) (node (node (lf 10109040946669330530323) (lf 855784546461073558) (lf 140202699612319) (lf 3473729)) (node (lf 1946378261) (lf 1144019321196298398) (lf 13355938164155175485482) (lf 3375473)) (node (lf 56628540153895) (lf 8560262142083443753096) (lf 3080313) (lf 13422960712)) (node (lf 1433647) (lf 1794259) (lf 3162383) (lf 139653412798566)))) (node (node (node (lf 79791760533807327459983364) (lf 8781505959783715651750) (lf 972895731106496662) (lf 3277083)) (node (lf 47832446984211) (lf 103916399583387) (lf 7181459491) (lf 3375445)) (node (lf 4228128799) (lf 1017928978064261316) (lf 15906726061) (lf 3187075)) (node (lf 1333091880732491784) (lf 6241755205) (lf 15839494332) (lf 128653061865496))) (node (node (lf 112161730035856) (lf 3691405347) (lf 122610379350227) (lf 3162411)) (node (lf 1261021641035644936) (lf 499741) (lf 1612349146651181094) (lf 3318163)) (node (lf 270367) (lf 14430052551) (lf 110621361574202983892762670) (lf 14362001413)) (node (lf 58827831894059) (lf 7449747535) (lf 140203706269886) (lf 126456051843126))) (node (node (lf 401425) (lf 1396149973036711958) (lf 6241869853) (lf 3473719)) (node (lf 50029859659795) (lf 69823216705567) (lf 128108608430249) (lf 3424615)) (node (lf 303139) (lf 128106595147973) (lf 7315529777) (lf 15704342535)) (node (lf 4094009381) (lf 5436465225) (lf 3514795) (lf 139651399532616))) (node (node (lf 1946329107) (lf 136901614182553) (lf 1004422578034032798) (lf 3162439)) (node (lf 6241394717) (lf 4228358177) (lf 131407411962027) (lf 3482023)) (node (lf 56628540203047) (lf 1486237360290627659) (lf 3080313) (lf 14630920282)) (node (lf 7449485359) (lf 22817570836) (lf 3293455) (lf 7449485359))))) (node (node (node (node (lf 73733) (lf 7449600047) (lf 22951944214) (lf 3227927)) (node (lf 237589) (lf 34638576115755) (lf 23623073872) (lf 3375433)) (node (lf 10805813403) (lf 175926021586976) (lf 1062978719843958954) (lf 3473779)) (node (lf 127005338443943) (lf 129207314784459) (lf 140754200363224) (lf 16643981329))) (node (node (lf 109962438246537) (lf 401453) (lf 136903762043033) (lf 3522851)) (node (lf 100615985504407) (lf 855787295844221098) (lf 7315677221) (lf 3539285)) (node (lf 10805829787) (lf 13758963909) (lf 7449960527) (lf 3408255)) (node (lf 128104447402121) (lf 15906480331) (lf 210015244632126) (lf 109962437656616))) (node (node (lf 9961593105864873607174) (lf 12483739827) (lf 121510733373595) (lf 3440941)) (node (lf 119309428007063) (lf 4228341815) (lf 131407277777063) (lf 3490145)) (node (lf 2617548835) (lf 14430101703) (lf 140203773485231) (lf 17046683653)) (node (lf 102816082665643) (lf 14966989007) (lf 3195139) (lf 117660227125306))) (node (node (lf 1712273) (lf 105015642841239) (lf 14832853197) (lf 3440955)) (node (lf 10404369013426501156891) (lf 140200551866551) (lf 136355079848104) (lf 3391851)) (node (lf 1376421) (lf 128106595131529) (lf 811059) (lf 11274616849)) (node (lf 15906218155) (lf 663625) (lf 3227913) (lf 139652339056726)))) (node (node (node (lf 73735) (lf 16040468655) (lf 122610110881991) (lf 3424537)) (node (lf 1237015) (lf 11584834534455804051482) (lf 193520221159456) (lf 3490121)) (node (lf 10805813397) (lf 1728709) (lf 7315742797) (lf 3375481)) (node (lf 126455515512999) (lf 15772377291) (lf 1153058409375531192) (lf 92369177608216))) (node (node (lf 9887797121271134814212) (lf 97318323159184) (lf 136354006220952) (lf 3309863)) (node (lf 100066162573463) (lf 855786745484361882) (lf 195720318304292) (lf 3473751)) (node (lf 12819095707) (lf 56630151028807) (lf 7449927727) (lf 3539327)) (node (lf 6789194545579406164104) (lf 14832738501) (lf 141304358887615) (lf 128654135607336))) (node (node (lf 1433759) (lf 169328817618964) (lf 999920078253867162) (lf 3424565)) (node (lf 7969822186296669536392) (lf 4228309039) (lf 1071984270166999238) (lf 3391845)) (node (lf 6644097059) (lf 1035945575865450695) (lf 1144045712696983726) (lf 11274616839)) (node (lf 102266259734699) (lf 16040714443) (lf 3260675) (lf 136351925076026))) (node (node (lf 1812127763) (lf 855785096552530070) (lf 140202699612375) (lf 3375425)) (node (lf 102265185861787) (lf 140200551833759) (lf 13355938164705535475754) (lf 3539307)) (node (lf 56627600613411) (lf 8560226109437932765320) (lf 1728691) (lf 12482723857)) (node (lf 12684992677) (lf 114912656949392) (lf 3260685) (lf 139652607492186)))) (node (node (node (lf 1122313) (lf 12819226791) (lf 122609976533143) (lf 3162395)) (node (lf 47832447000599) (lf 105016045559979) (lf 811043) (lf 3244363)) (node (lf 8117414157133615939732) (lf 1859783) (lf 893005) (lf 3473785)) (node (lf 1333091880732508196) (lf 5436448837) (lf 17181802716) (lf 117657945423896))) (node (node (lf 1417373) (lf 417827) (lf 1558296054712582170) (lf 3457321)) (node (lf 1253401) (lf 4094124061) (lf 56631493189671) (lf 3391835)) (node (lf 14966841503) (lf 12027736546106405347334) (lf 61030076833839) (lf 12214255621)) (node (lf 8560118009301034107016) (lf 1695823) (lf 140754603065534) (lf 109963377180726))) (node (node (lf 1187857) (lf 30239992635415) (lf 1810525) (lf 3359031)) (node (lf 17044376608787) (lf 8523341855) (lf 1071983720075411622) (lf 3539301)) (node (lf 1351717) (lf 1477220814650114056) (lf 7449976913) (lf 14362001415)) (node (lf 3288703013) (lf 8781650092566125297862) (lf 3416479) (lf 126457259802696))) (node (node (lf 1220629) (lf 101717107875993) (lf 140202699579599) (lf 3506497)) (node (lf 4093878299) (lf 1144019321196232862) (lf 131407546245323) (lf 3408241)) (node (lf 30239724199971) (lf 1663051) (lf 3080313) (lf 14362001425)) (node (lf 3288719403) (lf 6241689621) (lf 3211535) (lf 136355146301546)))) (node (node (node (lf 79791760605864921497911300) (lf 1450033) (lf 999917878962077846) (lf 3490077)) (node (lf 47832447049751) (lf 105015911276715) (lf 15772475619) (lf 3391829)) (node (lf 2080595991) (lf 1613893) (lf 130307833036972) (lf 3219847)) (node (lf 101716168335525) (lf 7315497029) (lf 2089087) (lf 136349643374616))) (node (node (lf 253969) (lf 3691405331) (lf 122610379350219) (lf 3195179)) (node (lf 1261025489527685128) (lf 12685107373) (lf 1612345298024710182) (lf 3375457)) (node (lf 270365) (lf 15503794375) (lf 140203773485287) (lf 14630469637)) (node (lf 58827831861283) (lf 5302214727) (lf 17249067257) (lf 128655075131446))) (node (node (lf 663569) (lf 1396146124410372118) (lf 6241869901) (lf 3506487)) (node (lf 50031738740763) (lf 69823216672799) (lf 136904835670185) (lf 3457383)) (node (lf 3020234789) (lf 128107668906183) (lf 202317522370640) (lf 16643981319)) (node (lf 7315234853) (lf 663631) (lf 3547567) (lf 119861129461846))) (node (node (lf 1946329107) (lf 101717040758936) (lf 1144036915530088606) (lf 3211591)) (node (lf 4093878293) (lf 4228259873) (lf 131407411765419) (lf 3506545)) (node (lf 88858040197222780681601030) (lf 1486246156383649867) (lf 141303956185305) (lf 15435874321)) (node (lf 3154468903) (lf 186923151294484) (lf 3326223) (lf 3154468903))))) (node (node (node (node (lf 172037) (lf 91277957943850287122169894) (lf 188022327394326) (lf 3277079)) (node (lf 1245333) (lf 34638576050203) (lf 23623073824) (lf 3408201)) (node (lf 10537361557) (lf 175925887369248) (lf 1071985919098699946) (lf 3506547)) (node (lf 127005875314855) (lf 14698537163) (lf 140754200363192) (lf 16644186232))) (node (node (lf 237585) (lf 401449) (lf 136903761928345) (lf 3162407)) (node (lf 118208171548823) (lf 855787295844221082) (lf 6644342821) (lf 3359063)) (node (lf 12819112095) (lf 13691846853) (lf 7449960495) (lf 3441023)) (node (lf 128104447385737) (lf 14027432133) (lf 210015244632126) (lf 117659019165736))) (node (node (lf 1302673) (lf 4094058533) (lf 122610245001371) (lf 3457327)) (node (lf 6789122479188201341064) (lf 4228341807) (lf 128108608413863) (lf 3514795)) (node (lf 2885984291) (lf 15503843527) (lf 140203773452495) (lf 139271)) (node (lf 129204361732267) (lf 16040730831) (lf 3219847) (lf 119859250413626))) (node (node (lf 1543675923) (lf 100617327796375) (lf 14832853149) (lf 3522875)) (node (lf 102815008792731) (lf 140200551866543) (lf 1925227) (lf 3441003)) (node (lf 1409189) (lf 119311039013001) (lf 24831082546) (lf 11275477032)) (node (lf 11879686309) (lf 114912858317001) (lf 3178765) (lf 126458467762266)))) (node (node (node (lf 188423) (lf 11745452199) (lf 122610110881943) (lf 3473689)) (node (lf 47830433718291) (lf 11584825526706189451290) (lf 1859683) (lf 3539273)) (node (lf 14832378013) (lf 1859781) (lf 7315742765) (lf 3408249)) (node (lf 126456052433063) (lf 1679437) (lf 17248919773) (lf 100065759117336))) (node (node (lf 1286289) (lf 1466419) (lf 136354006106264) (lf 3375401)) (node (lf 117658348617879) (lf 1548349) (lf 195719646969892) (lf 3490135)) (node (lf 14966579355) (lf 56630687899719) (lf 8523735119) (lf 1187845)) (node (lf 8560081976655523119240) (lf 15906480325) (lf 141304358756543) (lf 136350717116456))) (node (node (lf 1695903) (lf 169328146415636) (lf 999920078253801626) (lf 3473717)) (node (lf 7969822190145161576584) (lf 4228309023) (lf 1071984270166999206) (lf 3424613)) (node (lf 3422904355) (lf 1646665) (lf 1076488969238724782) (lf 12214255623)) (node (lf 128654538801323) (lf 14966972615) (lf 3293443) (lf 139650460008506))) (node (node (lf 3422740499) (lf 828762948696850582) (lf 122610245099679) (lf 3408193)) (node (lf 119857371906203) (lf 860289795624386718) (lf 109411845445267746617638954) (lf 3285391)) (node (lf 30239724216359) (lf 8560262138234951729288) (lf 15168323762) (lf 12483436602)) (node (lf 15906349229) (lf 14698602707) (lf 3293453) (lf 128658296356966)))) (node (node (node (lf 40134926082057) (lf 16040452263) (lf 999917878962176198) (lf 3195163)) (node (lf 30238650327059) (lf 105016045559963) (lf 7181492323) (lf 3260747)) (node (lf 1302559) (lf 1728715) (lf 892973) (lf 3506553)) (node (lf 1333088032240467976) (lf 6241787981) (lf 17181802684) (lf 119856968712216))) (node (node (lf 1679517) (lf 417811) (lf 190221686366234) (lf 3506473)) (node (lf 18143619768341) (lf 4094124061) (lf 61029808136231) (lf 3440987)) (node (lf 1318945) (lf 12027736550504854511622) (lf 69826438291535) (lf 12482723845)) (node (lf 1400875) (lf 5436465227) (lf 140754602934462) (lf 117659958689846))) (node (node (lf 139273) (lf 34638307581975) (lf 761947) (lf 3408183)) (node (lf 50029725442067) (lf 69823216705591) (lf 136904835915977) (lf 3359079)) (node (lf 2751766563) (lf 1477224663142154248) (lf 7449976881) (lf 14630469639)) (node (lf 4094042157) (lf 1712209) (lf 3449251) (lf 128656283091016))) (node (node (lf 1677893651) (lf 136901614297257) (lf 140202699579551) (lf 3522881)) (node (lf 2214830101) (lf 1144019320927797406) (lf 131407546245291) (lf 3441009)) (node (lf 56628003266595) (lf 58829979623499) (lf 3080313) (lf 14362484822)) (node (lf 3288719399) (lf 22817767492) (lf 3244303) (lf 139653681234026)))) (node (node (node (lf 110512261243017) (lf 3288719401) (lf 999917328870719638) (lf 3359007)) (node (lf 84022336846697872777953286) (lf 105015911276699) (lf 1892579) (lf 3424597)) (node (lf 4228112411) (lf 5167980613) (lf 1957999) (lf 3416479)) (node (lf 128104447402149) (lf 7315628109) (lf 25636626542) (lf 139648178307096))) (node (node (lf 385041) (lf 3959840803) (lf 122610379350171) (lf 3244331)) (node (lf 1261025489527668744) (lf 12685107357) (lf 1612349146650951718) (lf 3408225)) (node (lf 270361) (lf 118211393167559) (lf 131407411994831) (lf 15435874309)) (node (lf 10994520702001000833058) (lf 7449731147) (lf 17249059064) (lf 136351656640566))) (node (node (lf 1187977) (lf 105015777091751) (lf 6241869853) (lf 3522871)) (node (lf 50031738707987) (lf 96114251522628260181950494) (lf 136355080093896) (lf 3506535)) (node (lf 3020234789) (lf 128106595147913) (lf 202317522370608) (lf 17046683655)) (node (lf 7315365933) (lf 5436448841) (lf 3383707) (lf 126458199326806))) (node (node (lf 172051) (lf 136351858475176) (lf 1144036915530023070) (lf 3227975)) (node (lf 6241361941) (lf 4094042145) (lf 1071986469458690250) (lf 3359091)) (node (lf 88859811084653856798556166) (lf 129206509478091) (lf 141303956185273) (lf 15436226662)) (node (lf 7449468971) (lf 186923151294484) (lf 3391763) (lf 7449468971))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x106a3fdc18709a1 0xc2c27f47fd8152 0x1c8c38647ff861e 0x20062b385750dfe) (w 0x17d2401c5f50089 0xc02285c50e3a 0x201e0bc817b100b 0xce4404c3870635)) (q (w 0x20361a184169017 0x112a3fdc56b0ff5 0xea407c38b08e2 0x15ca408c51b0a32) (w 0x20562ef88138e1a 0x206620188178d4e 0x179a40dc7230ca9 0xb42e0881d8e36))) (q (q (w 0x1412410c003103f 0xa411c4a1071a 0x170c03f85c18b82 0x209e29084ba904b) (w 0x20a601685c70bd1 0x16f42db482b8bea 0x20be15f8810905b 0x207a418c4650075)) (q (w 0x1a6a40fc00302c6 0x171400148338bbe 0x20de24e856e906b 0x20e62ea864b0499) (w 0x96241dc8330d4d 0x25412d483d82e6 0x21062ec86d0907f 0x11dc2dd48438956)))) (q (q (q (w 0x1bec36e484585d2 0x201a424c65b108f 0x1c3a425c09d0136 0x213e366884d8e3e) (w 0xfdc194831d0635 0x214e0e282a890a3 0x21562b682990899 0x18ba42bc3a50b29)) (q (w 0x21660ca86d70e46 0x14a42dc49309e5 0x1c8c371485d8432 0x124c28584ec8dc7) (w 0x21761e8885c90bf 0x96a430c1f5037d 0x19641268303016e 0x177c2eb86490cda))) (q (q (w 0x2de11887210e4e 0x215a41ac5c71069 0x124425643a38746 0x218e19084ae90af) (w 0x1924432c7230dad 0x186c377864090cf 0x2136426864a8c83 0xcc420148698af2)) (q (w 0x19fe385867e90d7 0x1c9a436c34309a1 0x21c6355886f8e26 0x93a439c5db0d19) (w 0x198243ac009000e 0x1bec38a46618bbe 0x124425748778d16 0x21ee236841e90f3))))) (q (q (q (q (w 0x21f638887130ded 0x1c3243fc84f0af1 0x1c82440c4b910ca 0x221638688838e46) (w 0x14a4443c57b0b42 0x222e420864e9113 0x1a1c446c71f0d39 0x22463638650911f)) (q (w 0x225612788938d46 0x225e36886fb0d41 0x176c351489987f6 0x227644285769137) (w 0x227e2ea870f0aed 0x177432948a18d3a 0x228e434824a8ca7 0x1b62452c46f083d))) (q (q (w 0x18bc0cb48a78baa 0xfea454c6550bbe 0x114a455c00b000e 0x1bfa456c46b0716) (w 0x22be2b386490e46 0x157a31ac5d90c69 0x22c639085df0de6 0x22ce2ef87210b45)) (q (w 0x167a45ac52f0b3d 0x168a45bc4030782 0xe342284885910a 0x22ee45986489173) (w 0x2400282270335 0x185e38e8616917b 0x96245fc2d10b45 0x230e16888c18462)))) (q (q (q (w 0x231622a82af0b31 0x231e2eb87110ae9 0x1c6c30a48c98ce2 0x232e2eb87108c2b) (w 0x233632a87230cd9 0x1682467c5290b41 0x1b1c30848d190de 0x235640d862e91a7)) (q (w 0x167a46bc71f0d99 0x1c7c32548d9913a 0x176c38b857691b7 0xeec2cf46118c22) (w 0x236c33743bb8916 0x237e19484b891bb 0x1b02470c8330e41 0x239624688e38bae))) (q (q (w 0x85402948e78d3e 0x23ae46d860a91d3 0x1c00280bf04a2 0x220c35e48ed8012) (w 0x1332478c59f11df 0x151c2d948f38686 0xa9a47bc47511eb 0x133a47cc24305ca)) (q (w 0x14a425d48fb830e 0x124425e48fd8922 0x240624884b891ff 0x2443c49038a52) (w 0x226443149058016 0x242644186ca920f 0x167a319c7130c65 0x177431c45378a6e)))))) (q (q (q (q (q (w 0x177c36b88fe8c73 0xf941ac490b9026 0x243e2de8744921b 0xfea488c48306b1) (w 0x182c2ea89138d3a 0x1c002813f017e 0x1c7c35f49158016 0x239c1ff49178d3a)) (q (w 0x24662b5850091cf 0x241248dc8b30c5d 0x1c8c342491d8da2 0x1564245491f8dae) (w 0x1142e985fc8ab3 0x125c19784b88ba7 0x16842ec87288bfb 0x1cfc48285290da2))) (q (q (w 0x2194365492189b2 0x22ac47085a29247 0x1a7c471848491c3 0x1c8c353492587ca) (w 0x1a842ec891c924f 0x1c4c355491d9156 0x21c643884029253 0x22fc487492b8b46)) (q (w 0x93c32485df0e42 0x9e439a890f8462 0x24543988009000e 0x2c0038912925b) (w 0x24003890e9227 0x1ccc48d8196921f 0x9bc16181691242 0x234004800504da)))) (q (q (q (w 0x22ce16588b29237 0x90c12787370c92 0x16f43a2891b045e 0x24b400480070b16) (w 0x122a487c90f0e6a 0x9441f288e105f6 0x1afc2de86510e8a 0x244c35185d50bb6)) (q (w 0x243c21387391156 0x24543988009000e 0x18c445e48e18e86 0x8c4127864b0baa) (w 0x9e413d87350e66 0x243245ec009000e 0x1ce434e85d50d0e 0x142c484271156))) (q (q (w 0x245439888bd0016 0x162a45ec74311c2 0x1a9c20148e1884a 0x16a2489c5df121f) (w 0x133248dc5df0e42 0x1b442574921893a 0x1b4a496c6a10bb2 0xb442d0492f8bb6)) (q (w 0x24ce22a84869263 0x15dc455888d0e1d 0x24de16b85a2926b 0x1a2a49cc16904b1) (w 0x22841fd493b8df6 0x24fe28f859e927b 0x20c24a0c3410999 0x119c076483188ce))))) (q (q (q (q (w 0xfbc4a1c4530896 0x251e00b80be928b 0x1a424a4c1870365 0xb2c2d246918e36) (w 0x37c1bb88208b4b 0x6f421b843301b2 0xfbc45641b98372 0x252e44b83f6915b)) (q (w 0x9324a6c3210956 0x226c1fc494f8106 0x254e197840292a3 0xdb22e0c5c30b81) (w 0x100c1fd8329063a 0x255e11b85c092ab 0xfe24acc3210955 0x109c3b1895b8106))) (q (q (w 0x257e2b9878692bb 0xb24b0c16110c5 0x1bfc2b349638bce 0x259e38689658bbe) (w 0x13324b4c4931001 0x142c4ac496b89b6 0x20c09f80b892db 0x25c6425876a92df)) (q (w 0x92a4b9c50b10ad 0x2f24bac2330562 0x4fc2454977827e 0x25ee158830292f3) (w 0x205436b497d827e 0x25fe04183fa902b 0x260609d82cf0609 0x96a4c1c5330b3d)))) (q (q (q (w 0xb3c04e89858462 0x1140be8333130f 0x1542fa86290cfa 0xfe22fac1f70e92) (w 0x8dc03e824d0202 0x17142f48003005a 0xd441dc85f50b8e 0x12e42ae855f072a)) (q (w 0x195436b86f70976 0x1c3438885df0bae 0x1d2439780550ae6 0x17d60c8869d0c96) (w 0x6bc0da8277031d 0x18c02f804909ba 0x262e19087729313 0x17d24c4c4b31312))) (q (q (w 0x12ec2af814503aa 0x177c2eb86d70dee 0x1e1c2b9870d0e22 0x1b340aa84ab1312) (w 0x1e0c249850b0a42 0x76c0ea83068beb 0xb440e8626931b 0x263e118825c903b)) (q (w 0x76c4c8c1d50601 0xbec499859a9327 0x20ac0224933855e 0xe544cac13d1057) (w 0x157c2b183070a4a 0x15741ee8804932f 0x24cc4cb82fd0ab2 0x9640ad8163059a))))))) (q (q (q (q (q (q (w 0x1d2439780550462 0x175c37b86c10ce2 0x263c04d809d0e22 0x15cc38685df0caa) (w 0x48a2acc7770952 0x4f404d80d5059e 0x17dc0168003008a 0x171c2e585e70b8a)) (q (w 0x189c314862b0b86 0x7540fd852502fe 0xc7c1f285630aba 0x5140d784db0ee6) (w 0x1543bb855902d2 0x1d24397806300be 0x12a43bf819102aa 0x1bdc38685df0c3e))) (q (q (w 0x3562b987110bae 0x256218fc13f060d 0xdb22acc4a90926 0x19402f84db0686) (w 0x18a438e85c48b87 0x15643b945c78006 0x1dfc36680d50b86 0xf944bc40d5863a)) (q (w 0x1c442eb86c10ec6 0x136c13a87730af6 0x1dac0c381af035a 0xcc018851d01aa) (w 0x5543c1806300be 0x12aa06ac5f50efe 0x1b342acc4930a16 0x196206ac0d50f06)))) (q (q (q (w 0x170e168825911a2 0x159a2e5c4211315 0x6bc0c3876b0462 0x1dfc06a878709b2) (w 0x124c031805f0bea 0x35638081550f06 0x18222f3c5bd0b29 0x187e32a85f58e46)) (q (w 0x354313c1610ecd 0x144419184aa81ab 0x11542cd462b8926 0x96a4cbc5091267) (w 0x14cc25d4999858a 0x227e44f80d49337 0x15724cec3e50ac5 0x209c3bf499f87ca))) (q (q (w 0x6b40da816909b2 0x157a4d0c06300be 0x8e412d49a38326 0x2436190890c934b) (w 0x1bfa4d3c5230b3d 0x20c2b383fb1066 0x97404a87770b96 0x1dac3b181690462)) (q (w 0x1d9c13b827b035e 0x124c031805f02c2 0x195c3c1858302aa 0x227c3c380d50baa) (w 0x1bfc4d086268dff 0x175436c889f0f0e 0x1e0c249815501aa 0x189e36584ac81ab))))) (q (q (q (q (w 0x19da37fc7210bbe 0xc8444c45dd8bba 0x21fc256467792b2 0x268609f83029067) (w 0x168a4d4c5090b2d 0x142c3c149ab8596 0x26be24984ac935b 0x26b64d680d50f06)) (q (w 0x1bfe29186ff0b3d 0x166a4d8c89707fd 0x142c25649b3855e 0x1c3c2ea86cd136b) (w 0x218a4dbc4930ae6 0xc8448349b990fe 0x9dc13749078926 0x1e0c06a89069377))) (q (q (w 0x142c37f49078ee6 0xca41b646ff8926 0x1a6c3558954937b 0x1c8439385df0bae) (w 0x1e2c4d3806500be 0x1922483c9070f06 0x9dc4a44955924e 0x16524dfc06300be)) (q (w 0x1a841fc84550a3a 0x142c25686d10bb2 0x124c01980311383 0x241c2de80d50f06) (w 0x270e22a8594920f 0xc4483857d1381 0x3543c184930066 0x27064ae8772920f)))) (q (q (q (w 0x1a844e2c3f70642 0x176622a86d10bb2 0x1dcc4e3c3e50909 0x14742ec85949393) (w 0x26d42be80310066 0x176606a87830926 0x1e2c3c180d50dfd 0x273619083f69397)) (q (w 0x14024e7c2270abd 0x7324e8c5030632 0x16d42cb89d1052a 0x93214ac0490062) (w 0x1a9c202495592aa 0xbc04449d18bbe 0x275640b840493a7 0x10124ebc3710ee5))) (q (q (w 0x22841fc49d9812a 0x2776158876e93b7 0x11a24efc9270e19 0x2786019802f0876) (w 0x278e2ed86af0809 0x3424f2c0470165 0x279413c89e78112 0x2796030805f005e)) (q (w 0x1ddc4f4c08d13a9 0x175430580b893d7 0x20c1fc869d027e 0x1e1c4f2876313db) (w 0x279622a808d13d6 0x1afc4f5c13f090d 0x20c1fc869d0baa 0x19440b0824e93df)))))) (q (q (q (q (q (w 0xfe411886a30bb6 0x9ec03a876b0ece 0x27bc3b180c904f2 0x121a4f8c06100be) (w 0x101435385df0d7a 0x27c24f9c095027e 0x6624f8c9e508aa 0x58443c49f5844e)) (q (w 0xcbc3b9836b063a 0x27de194806500be 0x12024f8c9f10b11 0x12c02389f10b7a) (w 0x238e471871093e3 0x27e609f8577090e 0x1d8c064807513b5 0x1154030805f13f2))) (q (q (w 0x27964f8878713ca 0x127c3bf889f12e5 0x1b344b9c4a10f06 0x27c62b9870f0baa) (w 0xc84201883b07ed 0x256a4fdc32f1077 0x1d8a4fec5d50d3a 0x27ec3b9842713de)) (q (w 0x1e1c24f877f0eee 0x1c024ffc56f13e2 0x2592500c6a90e3e 0x11544ff4a038462) (w 0x19724ffc9e113ca 0x281e3578a058d8e 0x9343b5824313b9 0x176c353865113b2)))) (q (q (q (w 0x20c34d86a30bbe 0x1d8c215822f12ba 0xca448945db8eee 0x1dfc1fb84d10d36) (w 0x1dcc0c589fb0642 0x176c213827904f6 0x15ac3bb80490b06 0x141c14e81cc8bb7)) (q (w 0x15ac02480310b6a 0xd741b0831a93bb 0x14f43bf89fb0ee6 0x1ddc22a85d913ba) (w 0x176c2de85870ad6 0xac414645d988aa 0x12440bc84ba93bb 0x1a7442884029413))) (q (q (w 0x1c3c2ef85d50d4e 0x15ac22a85770e1a 0x27844ff85d90f0e 0x11ec21e877713ca) (w 0x11c24080470096 0x2a406745d98096 0x177c39088be90a3 0x13fa409c81313c3)) (q (w 0x252c25849e5893a 0x226c1fb49ff8642 0x222c4314a0b8e56 0x1b6a506c1610496) (w 0x28463938a0f8e26 0x1c9c32cc7130cb1 0xb4445f82591427 0x12ec4538700942b))))) (q (q (q (q (w 0x12ea453c1730ace 0x1d9c2488a1782e6 0x20c1274a1989ba 0x6bc3b181551437) (w 0x5a40b9876704f6 0x15d43c38a19142a 0x1924031805f0462 0x1b6c39085df0e1a)) (q (w 0x14a42cf87270bae 0x177c35e89c70ee6 0x2876294859f0e42 0x286450fc4210b15) (w 0x1dcc50e85730f0e 0x1af438686db138e 0x1c8439385df0bae 0xdc250cc5290b3e))) (q (q (w 0x17c1a184d70842 0x278435e4a1d80ca 0x28743b989c713c3 0x15ca50cca190efe) (w 0x1e1a471c9c711c6 0x286650c88139026 0x1e2a510c5090955 0x1a744e64a199432)) (q (w 0x271c35f8a238baa 0x17c46f8370944b 0x268c37f48df80ca 0x137425d87670a16) (w 0x175c37986db11be 0x167c39087270bbe 0x73237fc529092e 0x1284283856f0486)))) (q (q (q (w 0x167a46fc0490062 0x175e36d85d70e4e 0x154c37f88df0f05 0x1242108a1d0efe) (w 0x167a37fc78b0096 0x1e2c3bf88df8a52 0x73449f8506944f 0x289c24e856f0486)) (q (w 0x1e0c3c580490062 0x1c342ef8721134e 0x1dcc37f87870ae6 0x115450c876b144a) (w 0xbc23483ef087a 0x177e3c585d90066 0x12ba37fc8d90f0d 0x11b42344a1982c2))) (q (q (w 0xcc01785d90bbe 0x177e0b088568bb3 0xb0c513c51f0b69 0xb0c513855e9453) (w 0x26a615789a8944f 0x1212515c2310495 0x125c25c4a2d8aaa 0x13643b34a2f8a42)) (q (w 0x28ce0b0824a9463 0x2a451ac279019d 0x236251bc06100be 0x1c8c3794a398a52) (w 0x12ea51ec7211477 0x12842a74a3f8aca 0x29060258049093e 0xe3441182a308a5)))))))) (q (q (q (q (q (q (q (w 0xcf43b94a438ada 0x156418e83210636 0x153c0e782a9088a 0x17543668a430f06) (w 0x12401885770e1e 0x15b42b585d90096 0xcc017858f08d2 0x1e1c2ec85bb0b26)) (q (w 0x110c520856e8bab 0x175415380ef1483 0x1764023802f0b76 0x1dca2eac5bd0b26) (w 0x2344c24a4586d6 0x1b1636386c4948f 0x2392524c5d50b6d 0x4fc24648e5827e))) (q (q (w 0x1b7425c4a4b87ca 0x293620186ad0df6 0x1b744804a4f865e 0x1b044e34a518df6) (w 0x2206440857294a7 0x9622fbc5f70089 0x12fa52ac25b1096 0x227c4d7425784ae)) (q (w 0x96a44fc7830a16 0x2544ec82d1140e 0x2966438859e94af 0x26b252dc50b135d) (w 0xcbc48049ad8a7a 0x147c4d6877f14bb 0x22841fb49ad8b66 0x1a8c448824c9143)))) (q (q (q (w 0x297e37d86f89123 0xca42014a618ac2 0x2996064876294c7 0x175c4814a67811a) (w 0x1c0a535c52914d3 0x21be2b3859f10de 0x19ca536c4910a52 0x9142b7467394be)) (q (w 0x29c642386ac94df 0x29ce017803308d1 0x1dba53ac0830171 0xc841a945d58baa) (w 0x1c5253cc3e514ef 0x14f42d94a5194a2 0x13542db855094f7 0x12c2b7826704ca))) (q (q (w 0xe344a24a7d8092 0x2a062b78a7f8486 0x8bc53f89690f05 0x1764023849f0ade) (w 0x3b24b4ca7307de 0x2a0e023802f0486 0xc842b9887706a5 0xfbc0238a8090ef)) (q (w 0x2224141824c9503 0xdd43c5808309e6 0x9943b789450b76 0x14842b7822f0486) (w 0x2a043c1854f092e 0x12c20f80a90ec6 0x1b943258049008e 0x1c3c38f86cd12e6))))) (q (q (q (q (w 0xfbc4b4877f0ae6 0x21da141c5d914e6 0xca419d877307ca 0x3b2141c28309e7) (w 0x29da43bc047005e 0x227a345c6fb0d16 0x22260238945071a 0x1e2a4b4c5d91491)) (q (w 0x96c161896905a2 0x1c8c36686551112 0x15cc387870d0e3e 0x234141876b045e) (w 0x176453983ef083e 0x29cc1f784f30ade 0x1dfc24e87828507 0xa0a279c5290a46))) (q (q (w 0x1c7c366889f0942 0x15ca141c5730e1e 0xa0c3bb46cd94a2 0x222633c865e8507) (w 0x1a224b4c7270b45 0x281434649738e26 0x1a2e345865a8d1b 0x1a2a502c2310ed5)) (q (w 0xca450e877307ca 0x1a2c467877e8d17 0x96c32f86790e5a 0x1e2c3b5808d140a) (w 0x1a2e18884528cbf 0x10643b582d10cbd 0xa0c3c383ef082e 0x1e2c2ec8a730eee)))) (q (q (q (w 0x233e541868a8cbf 0x2e2306c7130c19 0x20c36b813f0bea 0x127c3bf85330972) (w 0x15bc24784a10f06 0x197c51b8763119e 0xca420c808d0f16 0x17641418787082e)) (q (w 0x17d6539877707de 0x29042a784f908a5 0x105c2c284c30ad6 0x17641f7804b0b66) (w 0x17d42de8a730eee 0x197e02482830f0e 0x197c2b7829f0d15 0x16dc2c4826105de))) (q (q (w 0x106420b85f50b7a 0xfbc2ec8049008e 0xa0c3c38a730eee 0xd4c472868884c3) (w 0x1d8c22a83e50b96 0x9842108773084a 0x1ddc14187870652 0x1a8404183fe8beb)) (q (w 0x35425786d10df6 0x123c21287630b96 0x1e1c13084550942 0x12ba32fc7770506) (w 0x125c06a85cb1362 0x20c53f878308aa 0x17d420f8047015a 0xfbc32f856f0bb2)))))) (q (q (q (q (q (w 0x1e1c13084250ec6 0x172e53987770506 0x1dfc268857d14f9 0x2b41338a7f0b96) (w 0x17d420f865f0ade 0xa0c3c38261084a 0x1764023877707de 0x27fc3b9426194e6)) (q (w 0x142c0418763084e 0x11543c180d5120e 0xca4438426784c2 0x1b1c395859e8507) (w 0x1c4c36745cb8d5e 0x271c19489d68beb 0x1c8c35586bd0806 0x167c39387210e26))) (q (q (w 0x16142de878b0a46 0x984032805f08aa 0x1a26113831e8cbf 0x1e0a355c2430add) (w 0x12b2133c2670cbe 0x197e38986cf02c2 0x2532367c8970955 0x1dcc467c4930a16)) (q (w 0x11543c1826709ae 0x1dcc22a8a2484cf 0x1c4c34f48e589ae 0x16142ed85869363) (w 0x114c43b8a430b1e 0x176422a856f071a 0x99c24e82610802 0x29cc1f98a7311ca)))) (q (q (q (w 0x176e121827284cf 0x147c29485b30f15 0xca41978a4490ef 0x158a472c06500be) (w 0x27fe28489d7844e 0x2722502c5bd0b65 0x1c8c34f86bd12ba 0x167c39387210e26)) (q (w 0x1dfc22a878b0a52 0xcbc4e0469f84ce 0x215a390c4910972 0x1c84130495d82aa) (w 0x99c3bf887708aa 0x1c8634f85bd0bb2 0x55411389890ecd 0x142425684ab0abe))) (q (q (w 0x1d8c4d082af0b2e 0x12444d68773084e 0x1bec33786f50da2 0x1c8434e86a10e3e) (w 0x99c3bf887704c2 0x16f42ec85b70586 0x1a744e2469f8d3e 0x115434f86d90e3e)) (q (w 0x1b4644783f68d3f 0x1d9c351892f13ed 0xdc418e84dd07ee 0x1dcc526832911ca) (w 0x19402f852913f6 0xa7c07646a38922 0xc3c1f984530ade 0x20c53347218616))))) (q (q (q (q (w 0x1ab41fc840700ea 0x1b7438f86fb0d3a 0x1c8447284b90db2 0x1e2c2de85b710ee) (w 0x17c023802f0d46 0x176422a849100c2 0x1dfc34f826114e6 0x2394487426784ce)) (q (w 0x2284386831d0e46 0x24b41fb469f8ae6 0x1c86119824a8d47 0x14a413a89710975) (w 0x101404680c709c2 0x18402f80550e5e 0xcc424884b30e92 0x15cc38a86fb0dba))) (q (q (w 0x16e243bc0750f0e 0x147c16182c50baa 0x8c440384bb04b2 0x121c13a813b0ed6) (w 0x11540468067018e 0x18402f80550e5e 0x98419885d90e92 0xb0c2dd45b980ea)) (q (w 0x13842dc84048bab 0x1bec36e84910966 0x1c4438986c10e2a 0x1e2c38687230caa) (w 0x1c7c34e83f910ee 0xc741b685730e1e 0xca4450805f00ca 0x1e1c34f842d0852)))) (q (q (q (w 0x115413082670802 0x16e61338787102e 0x27c2fc86ef0c0d 0x16e440c45d9808a) (w 0x16e613082670f0e 0x57415c82350495 0x17a42e2802d0006 0x19f43b385c58e3a)) (q (w 0x3dc1b6833509b6 0x121c19480670772 0x1cbc2018405090a 0x1d24032805f00aa) (w 0x1a9c1fc87730efe 0x1c8c34e864b0d82 0xc8c190871f0e26 0x1c3c388870d063a))) (q (q (w 0x1e1c22a85731142 0x9862dc826104ce 0x16e62b38a010805 0x17a625c89230955) (w 0x1c12325c88b0495 0x1c6c2f946559086 0x124424987ee8be7 0x113418b844e8d3b)) (q (w 0x1a9e098841e8d3f 0x1b760b0864b0bbd 0x1c4617684770b6d 0xc8432ac6550acd) (w 0x8cc11887b2902f 0x58419086a29087 0xd461a8848490ef 0x962380c7010acd))))))) (q (q (q (q (q (q (w 0x243e11c888f858a 0xb02496c4911299 0x100a497c0370072 0x21724a6c48b0772) (w 0x234436d497185c6 0xbcc02682f08db7 0x4241d1803a85e3 0x1472179c44b03de)) (q (w 0x9aa468c037006a 0x1c6c33d4989830e 0x26b628485628cf7 0x1b5a4e0c4910975) (w 0x27162ae86d79476 0x6b24e4c3ef0add 0x16ea4fbc21d02d2 0x10842c64a0188da))) (q (q (w 0x14f42dd4a3b89ba 0x7c21380ce9483 0x147c19484cc948b 0x294608380889493) (w 0x299e26e84270b19 0x178a48cc9190549 0x281c2044a73906a 0x29de118809504ba)) (q (w 0x1be637c86fb0d85 0x17be01686bb0bdd 0x96253ec49d09a9 0x101a53fc2050406) (w 0xdfc27f4a81865e 0x17ce2f980449507 0xa9a542c1c90549 0x42c1534a87825e)))) (q (q (q (w 0x1b9638f86e49513 0x1ba2326c7130c99 0xfbc20b46e98df6 0x127429f84fe9517) (w 0x28f42d04a8d8716 0x2a461218988951f 0x8aa0a0c0610281 0x74c430422b80c6)) (q (w 0x50e030814290c3 0xfa2116c0630459 0x1941f643e980ca 0xfae03283ea87db) (w 0x28da4dfc4d9137d 0x1400e4a37884a 0x660028018803b 0xcd200dc0050035))) (q (q (w 0x4c19b43358026 0xcce0098332866f 0x5f20c0c0110301 0x440bf417d8022) (w 0x27e007809e82ff 0x282051c00f0145 0x9ec52240a1801e 0x299e13d8a66948b)) (q (w 0xa522fec5210bf9 0x4440342958b7a 0x212e007884a900f 0x205a2f4c4910bd1) (w 0x17240014a938926 0x17362e680028b93 0xa2e7c5cf0005 0x17b401640038ba2))))) (q (q (q (q (w 0x17ae2f5802c8ba3 0x112016c5f10059 0x17ec02245ed8bf2 0x1ce2ff8072808b) (w 0x48a081c61d0205 0x18940a941238c42 0x54e31181528be3 0x81a0f0c64503c1)) (q (w 0x1c142b342078c8e 0x17ee38185668bf3 0x159a2ffc7070acd 0x1bec10345678e12) (w 0x187636386ae840f 0x40a310c6c70d71 0x19e430941038d8e 0x188e33c86668c27))) (q (q (w 0x1aca2f8c6790be1 0x1c7c33146258e46 0x191e38f86b48c8b 0x54a039c71f00e5) (w 0x1c7c38041538e3e 0x17ee38985fa8cc7 0x18ea300c71b0c01 0x1c7431e463b8e36)) (q (w 0x199e38e86928c7b 0x18122f2c70b0bc9 0x1c2c2e446058e16 0x19e637786968b93) (w 0x17422e6c6ef0b99 0x1bbc2f645d18dde 0x1a0635d86808bdb 0x1122e7c6bb0b9d)))) (q (q (q (w 0x19ac00140458d76 0xb6335802c8007 0x6200ec00d0039 0x3400d4019801a) (w 0x7602b801c8037 0x6a00cc0570031 0x57c42b401b80ae 0x1a4e46683008cd7)) (q (w 0x8e4162817304b2 0x13fc0f285068d2f 0x1abe1c6831a83cb 0x28ca359c2c50601) (w 0x135c2c546b58466 0x1aee01b80ec8d73 0x133c26a835d09c9 0x9602f80248d8f))) (q (q (w 0x2ca377c49f0999 0x4cc05746fb8266 0x11f402784788e03 0x11f6026848088f3) (w 0x12aa381c3d30aa6 0x22fc3d947058926 0x1c2629084ea8e0f 0x266a383c9ab0e0d)) (q (w 0xf141f5470b892e 0x2c609980b087d7 0x1c4e28381e50399 0x102238dc0510796) (w 0xf74415471d812a 0xc5420d471f87c6 0xf141e783708e47 0x11d423b8052919b)))))) (q (q (q (q (q (w 0x71e0e385029337 0x1ad254ac23904b1 0x22cc38646b58562 0x199c1be48b38aee) (w 0x1ad254cc803152f 0x1f7a45dc2cb1176 0x12443314a9b8922 0x172434a4a9d8e1e)) (q (w 0xfda550c37d153f 0x2a962308aa38646 0x1a0a4e1c5091385 0x2aa619a8aa78006) (w 0x1ad2555c013077a 0x2ab611985670ca6 0xfe4190807f1551 0x1254248801307ee))) (q (q (w 0x2abe28485949553 0xc6c1d783ad0b29 0x198c3924ab18746 0x124424a8aaa9567) (w 0x2ade13c8586956b 0x8d455cc5c90c31 0x2ad408e866301c2 0x13b255dc403080a)) (q (w 0x1b8e31286e30372 0x198a55ec5750fd5 0x89c34b4abf8466 0x1dee3bd80528d2f) (w 0x124c3e4853d0f95 0x109c2c44ac18922 0x2aec2194ac384f2 0x122a562c647086e)))) (q (q (q (w 0x1612563c05d00b2 0xb143e04ac989ae 0x2b361f283569597 0x2082567c2270601) (w 0x9e42c44ad181be 0x2b5611c8ab295a7 0x22ce45d88b30f5d 0x1ec456bc8690d69)) (q (w 0x20a2459c8b30ff2 0x143c41445118a22 0x125c299886e95b3 0x2b6e16b825a90df) (w 0xfe256ec5dd0e59 0x181a56fc08308ae 0x44c23446078b9a 0x14a447889c695c3))) (q (q (w 0x2b8e48b83f691e3 0x1582572c3e50fad 0x5741254ae7844e 0x2bae054826c95d3) (w 0x9321efc3df0909 0x5b44024aed8562 0x2a420c4aef82e2 0x1e7c13c87c095e3)) (q (w 0x20aa579c31f0d66 0x168a57ac77d0eb2 0x115c4e642db85b6 0xf7e23083de95ef) (w 0x2256041889512b5 0x17ec32384e90865 0x2be649d860e89d3 0x2bee23184611051))))) (q (q (q (q (w 0x2a8a57ec6230e59 0xedc550445d88ba 0x10cc242832301be 0xfdc24a8493086e) (w 0x26c42fd86470d8a 0x115c39387250e56 0x2a8e40885969543 0x16642ca82f30899)) (q (w 0x2bfe0b084b085e7 0x2c0628a83e30ab9 0x932581c01706b1 0x8cc15b8b05810a) (w 0x118c09e8486856f 0x51c55c80e2960f 0xa2c390824d00d2 0x8cc16582b1051a))) (q (q (w 0x193415b87250c8a 0x4ec1814b098e4e 0x10c45848b0b8562 0x1774165874d0e66) (w 0x2c2616585a30e5a 0x2684586c8dd0499 0x87c38f49a18106 0x2b22587c55f0aba)) (q (w 0x124c3f04b11884e 0x38c32081c09627 0x19062108ac88383 0x1dda564c3210961) (w 0x28de3b58763146e 0x276a58ac8cb0cc9 0x2bec2e48b1780fe 0xffa58cc5f71006)))) (q (q (q (w 0x200c4b18afb0646 0x80c0ca4b1b8be6 0x124c3fa41fb83f6 0x15c02d819a8407) (w 0x108c1a1841a963b 0x2c861948900963f 0x2b4a58fc0a9163d 0x25943134ad3884a)) (q (w 0x2c8e44883f88c4f 0x65a592c2b11341 0x65e2f2816d0036 0x251a593c7250b45) (w 0x5c19089cd1222 0x226c327893b0106 0x256a488c65111a6 0x125441a494795f6))) (q (q (w 0x2cae33388029653 0x2bec4ed80791069 0x1f441a40799006 0x276c1fb832312c6) (w 0x1f62f9880315f6 0x100a29bc8710a6d 0x211c2fc4b2d8782 0x2cc603f83f8965f)) (q (w 0x2cce1f7842515e1 0x208259ac06d0809 0x234c05d415782ae 0xf6c24540bb8ca2) (w 0x2ce60338404966f 0x66259dc5770eb9 0x1b40714b3d83f2 0x1d1c0014b3f823a))))))))) (q (q (q (q (q (q (q (q (w 0xe1be8699005a 0x2c923a3c23915b5 0x2b343a94adb8466 0x2d060098acd801a) (w 0x27d25a1c3c106a5 0x13525a2c00d0022 0x4bc2284b478312 0x102e19a840a9693)) (q (w 0xa2a5a5c0d9086d 0x3ec2454b4d836e 0x25f25a7c3e5138e 0x116c5a54b518596) (w 0x2d4e04283f89697 0x2d242254b5588c6 0x2d6628b855e96af 0x17ea5adc455138d))) (q (q (w 0x298c2684b5d8922 0x2b3a5afc5fb091e 0x10844064b618562 0x2d8e2c7844a901b) (w 0x19c45a84b6589fe 0x2a42128a3496cf 0x1ae621386b8946b 0x2da60548425019d)) (q (w 0x10125b5c4d711e5 0x2a843d44b6d811a 0x1ccc11985a31612 0x2a8645d82cb0e9a) (w 0x1024356893b1681 0x2dbe49386849613 0x1e925b8c05d0e3d 0x19c0504b7387ca)))) (q (q (q (w 0x4f407f848696eb 0x6dc069828e96ef 0xf8c1ce855c96f3 0x2dbe5b7835296f7) (w 0x145c5bec5e50bd5 0x2db43f24b7f8a2a 0x4dc1618b6904e2 0x540b487c10f3e)) (q (w 0xc7c1838af30602 0x19bc0cd81950d66 0x192446d8635124e 0xac40b086b50c9e) (w 0xd4a579c7b1044e 0x2bcc4594b69865e 0x5b425d48b39542 0x4fc1824af38932))) (q (q (w 0xc8c28a8afe9703 0x2e1641289629707 0x6a5c3c4970cc5 0x148c2d04b898bc2) (w 0x4c00784069717 0x2c760b08b1c971b 0x16825c7c3210ab1 0x158216cc2d90a62)) (q (w 0x17e25c8c05d00b6 0x124c2fd4b939082 0x24244d34b958e4e 0x1fba5cbc5591213) (w 0x2e662cf89a70a52 0x296a449c89307f5 0xc4427f4a5b82c2 0x2e762fa8a5a9737))))) (q (q (q (q (w 0x2e7e327884114b5 0xc020f7c1ef0581 0x226c2ff4ba18442 0x21d405d87309747) (w 0x2ee0038005117a 0x29625d2c0d90205 0x93252cc52f0656 0x2e9e2bb884d909a)) (q (w 0xd643b84ba98106 0x1c4a5d5c05d00ae 0x125c41347138ad6 0x2eb611b824c904f) (w 0x9dc0d8407780ee 0x80412e4baf830e 0x4ac0564bb184b6 0x11d42a385ba9767))) (q (q (w 0x125411a8662976b 0x207e0ad881e976f 0x2ee624a82350bf5 0x273a5ddc2e50549) (w 0x92a51ec5a5147a 0x2efe2568bbd8aca 0x17ca5e0c5f50c9a 0x2ec612d8bb1059e)) (q (w 0x2e4e2498b9314b5 0x273c5e1c8d70de9 0x124c29184ab178b 0x7f40a481be978f) (w 0x157443e85749793 0xa9c0f182ac90fb 0x20e641c86569797 0x198c32b4bcd84b6)))) (q (q (q (w 0x20c44883fa979f 0x2f4e074845097a3 0xd5a5eac3311009 0x29c425e491f923e) (w 0x58c4d74bd7880e 0x2f660948140935f 0x2764358861314e9 0x113253ac095027e)) (q (w 0x15b40a0812517b2 0x2f76191882097b7 0x16d25efc4dd0b15 0x226c4ad4be18a7a) (w 0x23bc4e34be38bfe 0x2f461588bd097cb 0x89c5e086710601 0x25544ec4be782c2))) (q (q (w 0x89c35949558106 0x2fa624a88208d67 0x18d45f5c2270329 0x2fbe13d858897db) (w 0x224c1274bf1884a 0x122a449c1610642 0x24441274bf38d8a 0x12542e0491182c2)) (q (w 0x2326464830297eb 0x2fde0468137018d 0x2fe609a812f0551 0x223433184a307ed) (w 0x2fee1fa824e8947 0x2ff64b284a707f5 0x157a5ffc2d104b1 0x1722600c22114fe)))))) (q (q (q (q (q (w 0xae41804c0382b6 0x4f415d8302980b 0x30262118418980f 0x3f608080fd07f1) (w 0xc0c07d80f707f1 0xe5c1fb40fb81fa 0x3e41804397872a 0xb2458540f9860a)) (q (w 0x302e40d825c9617 0xcd2606c09d0809 0x12442dc4c0f8cfe 0xb0c06982a69823) (w 0x101a609c5a3086e 0x96a4efc57713be 0x6a048c2dd0122 0x135216ec5e10106))) (q (q (w 0x148c42f4c158316 0x24460418910982f 0x256a60ccaaf0955 0x1822448c0831122) (w 0x4fc04180b913a2 0x307604180be9837 0x25ea60fc4d90b15 0xaec582497b858a)) (q (w 0x30860ae8156960b 0x1402611c21905ed 0x115c2434c25841e 0x30a65be8018984f) (w 0x2322615c1cb0559 0x1012616c2bb027a 0x6142694c2f8136 0x17c415c81c29863)))) (q (q (q (w 0xae44c8824a9867 0x30d62e3817e9323 0x2ba261bc2e70549 0xe5c2424ae98572) (w 0x158261ccafb1052 0x30f61138c3b87ca 0xc1a61fc727117d 0xc841fd4c418ab6)) (q (w 0x311611e86629887 0x5f2623c1f70601 0x514125481d903a 0x8046234c498296) (w 0x312e314817c988f 0x16ea626c2150319 0x82c1154c4f85ca 0x150c23885ba98a3))) (q (q (w 0x31561e984fe98a7 0x13645d74c578896 0x3166161826c975f 0x316e16982d51055) (w 0x170262ec22116e1 0x15944314c5f846a 0x3092449c1611126 0x1012612c18d042e)) (q (w 0x2ac1394c619252 0xac411986dc98c7 0x319e11988ae98cb 0x652556c4911559) (w 0x9ca111c22302be 0x11bc20c4c69811a 0xae40b1825098d7 0xc8444c889298db))))) (q (q (q (q (w 0x226609580ae9127 0x89c4e78a290601 0x31be04188929453 0x31c60ad8235049d) (w 0x12b42e481df0bd5 0x9442b2823701fa 0x3f60b08c71049e 0x12ea639c0930809)) (q (w 0x20a263ac17103f6 0x2bbc401819503b2 0x215c335815695df 0x55c63a8aee82af) (w 0x207a0abc4911842 0xb542d3466b8646 0x127429e84d495df 0x228e11888a298ef))) (q (q (w 0x8aa63cc10901d9 0x21fc2ac4c7b83d2 0x31f640a85fc90ff 0x44e089810b0551) (w 0x251c63fc5e30039 0x20c09f8c6d017e 0x320e02a872f1903 0x136c3bf849112c9)) (q (w 0x32162bb870d0462 0x5a425d851f0ffd 0x14240aa80d5035e 0x235c42384ab095e) (w 0x12442b9870f0e2a 0xca41b6831d00c6 0x1332643c05f00ca 0x235c44f849d0a7a)))) (q (q (q (w 0x321c3bf857b0e1e 0x100c3bb4c878652 0x127429e88f31913 0x1c3446b8927113e) (w 0x6ba645c57b0e1e 0x1dfc485816902ce 0x17c0188c871916 0x32143b54c8780c6)) (q (w 0xd3c641876304ea 0x1c3c46d888d0322 0x32162bd871711a6 0x6b2645c2251055) (w 0x18c02f81af0b06 0x283c37b899e991b 0x1424248851f0976 0xbc17282c0933f))) (q (q (w 0x16d40c78c8f8062 0x15f42cc84d90092 0x13743b9899f04ce 0x267e0b484d90efe) (w 0x1212648c31306dd 0x3042649c3e308c2 0x1d8c0294c118462 0xdf433c861a992b)) (q (w 0x325e48b83f88cf3 0x2ef264cc085160e 0xcf42664c9b894a 0x2c00484b0993b) (w 0x32863b58052993f 0x12ba651c185099d 0x2ef62fa864d177a 0x2ca4070823f0cc5))))))) (q (q (q (q (q (q (w 0x17dc401861b0b92 0x1a407982050bda 0x10dc2d183bf023e 0x1caa1dfc6470866) (w 0x174c3784ca58c42 0x9bc626826c8de3 0x329e28584ea989b 0x23f2654c2770b0d)) (q (w 0x32ae2ba8715108e 0x32b62578565049d 0xc3422b844b0ef5 0x239418e830b07ee) (w 0x124023804b0806 0xdc4184837291cb 0x32c6032805f195f 0x14bc4018b291431))) (q (q (w 0x1d2402a872f0a62 0x136c3b3831d0b3e 0x24c047833d06d6 0x28663bf806500be) (w 0xdac18e81611959 0x136c3b38065067a 0x17c03080c900ea 0x2343bf8a190ec6)) (q (w 0x220c38788db11ae 0x28e465885730e1a 0x15cc3868927080a 0x32ce05980ce9433) (w 0xfec03a808314c9 0xc84446806100be 0x28643b985730e1e 0x22d250cc9d5011a)))) (q (q (q (w 0x11c6594a659106 0x168a659c06100be 0x2f0c2554cb59566 0x32de1f283210aba) (w 0xc401984a10a39 0x1e0a65cc2670b2a 0x167a65dc50b0942 0x240c3bf4cbd89e6)) (q (w 0xdcc1b584c10652 0x32f2260c06500be 0x130626088470e52 0x130465ec5bd0f15) (w 0x32f2260c30f1972 0x13043b98cb709e6 0x130665c848f1976 0xc84369889b12fd))) (q (q (w 0x272c28e85e689e7 0xd4c197877f093a 0x1d8c212877707ca 0x21cc018832109e6) (w 0xcc13384c10da6 0x20c250890689e7 0x108421387770ec6 0x13ce26084f30ee6)) (q (w 0x3563c180d51369 0x130424784f30942 0x8d40e185f08983 0x17ac4b185c90c76) (w 0x13ce3a480550e5e 0x179e2b9884f095d 0x9b22f8c169035d 0xc02427c2730346))))) (q (q (q (q (w 0x14242ab859b055e 0x13044f88786936b 0x272e0ec83008983 0x122a4f8c2311609) (w 0xca453b4c419882 0x3234266876b02d2 0x29de26084d9137e 0xc1a33bc0830ced)) (q (w 0x289c1804c8d844e 0x32e600e80be944f 0x168265dc38d0895 0x22da65fc2d30a72) (w 0x15ba45bc9271106 0x142427f4cc187e6 0x331604680c89987 0x1cbc645c2211915))) (q (q (w 0x162a663c74900aa 0xbc4f34cc984f2 0x10124f3c06100be 0x1392665c5a30242) (w 0x333626a84cd030e 0x6b2667c4c10d55 0x1582668c4d9031e 0x178466385f30a62)) (q (w 0xd4c09d80190656 0x3ec2458c9306b2 0x1af4379866d0d0a 0xf943a480550d36) (w 0xca426c84cc99a7 0x254c201851f0efe 0x130444189270b4e 0x335e57d85e299ab)))) (q (q (q (w 0x1dcc1908cd519a5 0x2d413d8cb3084e 0x1ddc0c8876b05a2 0x27644948c3e9967) (w 0x1ddc6598763187f 0x8c40484cb38ed6 0xc141f183dd198e 0x1b142ee8b070916)) (q (w 0x1c9c395872d0cb2 0x331e09f82d1117e 0x1daa669c1911905 0x10944f34cc7998e) (w 0x32cc663876304f6 0x1daa409c76b1026 0x59c0da49e7917e 0x2a3e54789ce9967))) (q (q (w 0xae45b84cc78a46 0xc1418089d70276 0x89c29889b501f2 0x98416887490e5e) (w 0x1cb42ee872914be 0x1dac409876713ce 0x166c2848a8e936b 0x1dac1688301055e)) (q (w 0x1d9c11389b504c2 0x246c33648139026 0x26d43b582d11026 0x246e63087269027) (w 0x12440b986db0975 0x145c4b149b585a2 0x166c28489ce93cf 0x2a3c1578ace951f)))))) (q (q (q (q (q (w 0x17743948a5f04c2 0x1e1a547c5a10e5a 0x2a3c3b389bf110e 0xfbc3554a8f9026) (w 0xfbc613877a98c3 0x309e02480470096 0x309c6678b510edd 0x1cac39686c50bba)) (q (w 0x100451b813f0b42 0x221c3c3881304a6 0x11840ab8c82999f 0x1d8c4f78c73011e) (w 0x101458388e5084e 0x99c3a480550e5e 0x12043bb877f0ee6 0xcc42ce804b008e))) (q (q (w 0x283c36289530972 0x1834319864d1252 0x1c9c39585f51362 0x1e1c66787770b4e) (w 0x2a3c3bf8491110e 0x28dc09f8c26811f 0x118407e41578eee 0x1d8c3b389ef0106)) (q (w 0x234136827904ee 0x24a43628157080a 0x1cac2fa89b10c9a 0x1cbc2b7859f0e4e) (w 0x94c260874900aa 0x1dbc40982430586 0x23e37f808f0596 0xd3c20183291999)))) (q (q (q (w 0x178c00d41578982 0x88c0cc88290dff 0x136c0b48767044e 0x100c19484cd09aa) (w 0x1543978b071926 0x249c38a86350982 0x15cc38b86c50e1a 0x6663b9808f0a3e)) (q (w 0x55c0cc80b50859 0x1c3449384011432 0x204c047851f0ae6 0xb542d141578f0e) (w 0x1dec1c684fe8333 0x1424251878308ae 0x218c56485650926 0x130402480470096))) (q (q (w 0x2fac3b3404b91ae 0x23cc26a84db02d2 0x130402587730686 0x88c0ac807c8097) (w 0x136c0b487670a5e 0x1cbc1a188f309aa 0x2234260874900aa 0x15cc38a86350e1e)) (q (w 0x2d0a0acc08f0a3e 0x7544ce422387b6 0x88c2f9896303ba 0x5643b9832107be) (w 0x1543978b070096 0x18d452f870f0e92 0x1c5c36287151276 0xb54047851f0ae6))))) (q (q (q (q (w 0x168c0ab87770f0e 0x1e1c2b9870d1106 0x23a025c08f0a62 0x12c3bf81578a52) (w 0x566294877e8097 0x125459486290301 0x235c31a84af032a 0x1fc20286a90d5a)) (q (w 0x5840638893011a 0x18402f872f13a6 0x1ae43b983210e92 0x1d9c113853104a6) (w 0x55c3bf89bf04f2 0x55e409808f0096 0x32720c0c9bf02b1 0x1304294877f09ae))) (q (q (w 0x88e047804b0a3e 0x55c3b18c6f0ecd 0x204a0abc2230ee6 0x55c025808f0302) (w 0x1a3c3098c1c82af 0x12c0ab8a37027e 0x2c0a111c81304a6 0x5c190822307ca)) (q (w 0x147c2608b6b0ee6 0x55c51b8777011e 0x56440982530096 0x12c0c08767011e) (w 0x972025c813011e 0x235c255408f9152 0x1dda0abc70f0922 0x135419483430e3a)))) (q (q (q (w 0x249c4db87830a7a 0x12c3c5857b0e1a 0x16f42c241598982 0x124c33186a88303) (w 0x14f41948783080e 0x135c3bb84cf09a2 0x1304025878b143a 0x64c285855e8447)) (q (w 0x147c29e87670f06 0xd0c26884d509b6 0x297c49384050eee 0x5642bd87150e1a) (w 0x1e2c0b482230f0e 0xdca0acc4c10096 0x235c06a84ab063a 0x1e0c203850b0d52))) (q (q (w 0x133c268853d0652 0x17c50e84d70eee 0x1304025878b00ca 0xd0c203877681ab) (w 0x14f444f42238652 0x249c111837389aa 0x15ec387870d11ae 0x5642b280d50f0e)) (q (w 0x12c3c584c102d2 0x26dc52f89a281ab 0x1d9c3c187150a16 0x136c28f853d0af6) (w 0x287426884d50f0e 0x5a404a87770686 0x354025878b0982 0x157c5ce86f681ab)))))))) (q (q (q (q (q (q (q (w 0x147c29e87830a16 0x135c3b384cf044e 0x1304025878b137e 0x12c1b9878a82b3) (w 0x1c3c46b833d0982 0x1dac0ac87870aee 0x5f206ac16901aa 0x17d44b641598b8e)) (q (w 0x124c285855d0dee 0x14f43c1837387ca 0x1e2c06a87730a3e 0x28c43c343db8096) (w 0x232c1ab8577002e 0x135419484cf12e6 0xf940b484c107b6 0xa5200bc0d50ee6))) (q (q (w 0xa56025878b0a12 0x25e21edc6f10a75 0x1dcc1f280170d82 0x514256401781aa) (w 0x2fcc38b40d5892a 0xf9409f84a38af6 0x67453b87768a77 0x16cc26784cd081a)) (q (w 0x161c2ca851d0a7a 0xc401985bd0b0a 0x984025878b0982 0x1e1c637876709b2) (w 0x241c657419d8a76 0x17c50e84d70eee 0x235c44f440d80ca 0x10343c385770e1e)))) (q (q (q (w 0x1036041819d0ee6 0x13ca29dc4c11939 0x8dc10f83f908c6 0x6540eb85650466) (w 0x18d45c182511436 0x1c6446b888d11b6 0x5842bb870f0e2a 0x5c29d84db0ece)) (q (w 0x139c041819d0ee6 0x12c3c5840d0a7a 0x87e489864883af 0x2faa279c083049e) (w 0x159425686d50c72 0xa5400b816109e6 0x13341948a1d0eee 0x1dcc0eb878709ae))) (q (q (w 0x103429e84c1033a 0x88a14ac04b0f16 0x254118825d140e 0xa543b389bf0ed6) (w 0x287426b8777099a 0x103429e81d70f0e 0x5c025878b0982 0x322200bc19d0ee6)) (q (w 0x330c4ac419d8652 0x124426087730622 0x4e465c41d78efe 0x58c4a380790bc6) (w 0x15439785df10ae 0x1c5c469888d0e92 0x1c3c46d808318e2 0x1e600b877f0ae6))))) (q (q (q (q (w 0x1e0c0ce833b03ad 0x124419484b90a42 0x1c344938715108e 0x4e600b877f0ae6) (w 0xc2c1b68cd309c1 0x1424285878309fe 0x15c4260806500be 0x234c38788db111a)) (q (w 0xd3c00b85730e2e 0x1942ef8c8280cb 0x1c5c469888d069e 0x15cc38788db0272) (w 0x1dca032c0170efe 0x223404180651886 0x942032c5730e1e 0x26cc041897f0952))) (q (q (w 0x1c3c46d888d04c2 0x7dc03c41398ae6 0x25642ae855f07ba 0x211c4e08a5f0922) (w 0x5c3bf85730e2a 0x1e4284813880f3 0x6b2032c0650a3e 0x17c2c38589133e)) (q (w 0x1240c7407980c6 0x13744c54139802e 0x63e031805f035e 0x1e40c782770271) (w 0x215c255876702aa 0x1244025878b0bbe 0x165428480170efe 0x98403287870b7a)))) (q (q (q (w 0x257a00bc04b0f16 0x1c54025878b0b7a 0x253a032c0171082 0x9dc3b581398462) (w 0x12c3c5815500f2 0x5c36a865300ca 0x63e041825080f3 0x63c0b080790ecd)) (q (w 0x16542cc82af0ca6 0x15cc3c386d504c2 0x19400b88410e2a 0x1961678302802f) (w 0x1fc53940798276 0x310c24a818f8032 0x1d24397895915fe 0x26920cec321002e))) (q (q (w 0x2ff412741af858a 0x88e0ad882083af 0x11841fa881f0961 0x1fc3a480550e5e) (w 0x103644683f6852b 0x228c41982b917d1 0xa5420683230cd6 0x1d2402a872f00fe)) (q (w 0x12c60eb829591ae 0x321a279c3ef10f5 0x12c3c58787190a 0x14ec48687728a77) (w 0x145c41485e30032 0x1cbc0eb82950a2a 0x2234386801700aa 0x9fc0c887151276)))))) (q (q (q (q (q (w 0x1c3c46d8b0504a6 0xa5611887870ae6 0xd640ce8b7f0031 0x154397832107ca) (w 0x1c3c44688d7002e 0x17220cec7151276 0x324046825d02f2 0x75c2f5807500fe)) (q (w 0x15439785150a2e 0x1d8c3a4806100be 0x1c3440d888d002e 0x15cc38788db160a) (w 0x1dfc25882310f0e 0x6743b98cb109b6 0x9fc0c88b05052a 0x236c446870d0462))) (q (q (w 0x94c3c385730e1e 0x2a4202877683af 0x5a4139808d052b 0x1d9c0b08227032a) (w 0x1dac13a824305ca 0x18d400b876303ae 0x15cc38689270e2a 0x75e3c3804b0f16)) (q (w 0x1d8c13a86b50ecd 0x1c7c4ff44b1802e 0xacc15a89810b36 0x1acc113816f055e) (w 0x297c3a480550e5e 0x1dac38c85dd0e2a 0x14ec0ce87728b8f 0x93409e80750192)))) (q (q (q (w 0x171c3b382b112f6 0xb1412c825b011a 0x1dbc258876b0472 0x1d8c030805f03ae) (w 0x1c3c46d8261002e 0x1c642ee870d1036 0x6b20cec7870ae6 0x18c02f803102ce)) (q (w 0x26b42cd41d7833a 0xabc15d82f90e3e 0x31c03a8c6d049a 0x1cbc118825d011a) (w 0x1d24030805f00aa 0x236c13080170ec6 0x206c38a8a5f0e1e 0x1e1c0ce85730e1a))) (q (q (w 0xb3c16681d702d2 0x206c0eb81691182 0x1563c385730e1a 0x14f426a84110165) (w 0x1d43bf80c701a2 0x93c3c1816902e6 0x8c40b08a5b032a 0x1304030805f008e)) (q (w 0x236c46b80170ec6 0x15cc38a86350e1e 0x89c3c38253033a 0x12c3c580550ece) (w 0x15414a876a80ab 0x1c3449380c7011a 0x17c4e987870ae6 0x5c3b1819d00c2))))) (q (q (q (q (w 0x1540258cbc80ab 0x90c1608599033b 0x1541338031005e 0x9ec66881b483af) (w 0x1d8c031805f0092 0x1472024c055002e 0x1d9c36e877f17c2 0xb0414981670092)) (q (w 0x8bc018802f0066 0xabc2ca850903ae 0x12c3c585bd0b32 0x1652017c05504ce) (w 0x1541338509033a 0x2cc647826a8063 0x161c0638425133e 0x17c023827b0b12))) (q (q (w 0x166400b876300c2 0x1541338595005e 0x28a200bc04b0f16 0x5845e086710dee) (w 0xabc01880170ece 0x12c3c582670b32 0x1542de89d300aa 0x9aa00bc04b0f16)) (q (w 0x1212017c24305ca 0x4ec4ca403191de 0xd4c48986848067 0x184c3524047865e) (w 0x12e00b88e88093 0x1563d781870fe1 0x9ca02fc01700a5 0x17a030c2a71132)))) (q (q (q (w 0x83c0e640639282 0x6d61218bba833b 0x1c6a0ebc5690e45 0x124c653426187a6) (w 0xa5639f8af484cf 0x19aa208c01317a9 0x2461044b18012 0x14ee59a8aba8983)) (q (w 0x152e2a580510a99 0x2552289c513135d 0x142c5e3454d8462 0x14ee5c6853a8b8f) (w 0x2252335c21700bd 0x4c442e46b382c2 0x1c6e41c883e8de3 0x4fc41f861f0171))) (q (q (w 0x187e11880950106 0x254a38ec2190a9d 0xcbc19083e516de 0x1cbe2a285b48e3f) (w 0x1d2623a85430b65 0x141a397c2eb0e5d 0x222452a4763836e 0x1d9e2dc85670662)) (q (w 0x56c2908c330495 0x212c2e486431382 0x10142fb80450136 0x1aa416282cd059e) (w 0x1d9c1988653108e 0x30442b385f90cc6 0x332167c2310922 0x5040a1810d003e))))))) (q (q (q (q (q (q (w 0x1dbe0c1826a8ed7 0xfa23b9cb2f145d 0x12aa1d0c3c30742 0x29e43ea43c38922) (w 0x1dfe0b087a28eef 0x17a6190832f0bd1 0x26d23c1c9290805 0x1c942d447878a66)) (q (w 0x6dc276478b8cc6 0x207e09d8b709027 0x15e62bc823912cd 0x10b241cc1b703e1) (w 0x8c4600487b803e 0x15ca443c9630be6 0x4b4226489f953a 0x4ac07648a9826a))) (q (q (w 0x23962a485ba9197 0x133a436c4db10d9 0xe240e748e989b2 0x241e10881cc8713) (w 0x2d62486c2c514a9 0x1b6c47e4941844a 0x62a4a3c5290db7 0x255626886ef042e)) (q (w 0xbe4125495f8ad6 0x18e43298259032a 0x12bc36586d51036 0xbe60b9849102c2) (w 0x232a4b6c135150d 0x13cc22589798216 0xf344c5c3ef08a6 0x134437884ce932b)))) (q (q (q (w 0x112a378c01704de 0xfcc01d88310702 0x108c056499f802e 0x269620b841f1347) (w 0x26b600b88110a01 0xdb41b484270041 0x14a4d7c01709ae 0x14e00b847108e6)) (q (w 0x20024d9c27515d5 0x9d442849bf8466 0xd061a084d290a3 0x58c42b81df0495) (w 0x20be00b882e93a7 0xea408c0171021 0x5c42e403b802e 0x8e00b802290bb))) (q (q (w 0x20c2010c0170041 0x5c4b84831802e 0x266e00b899a92e3 0x2a8a179c01705e5) (w 0x77c4e54017802e 0x25e04b8bb083bf 0xea1bbc3771055 0xa2a4e5c2bf057a)) (q (w 0x27fe1658575162a 0x16d2503c497137d 0x125c4004a198a92 0x21a64348974943b) (w 0x22ba514c02106d5 0x89c5c04a318922 0x14cc2eb870a946f 0x175e4c08b708a67))))) (q (q (q (q (w 0x115c1908ae30909 0x29ce15e8a848e17 0x29de13c82770041 0x2a1618088dd0495) (w 0x112c07483850075 0x61c1374a87889a 0x266c1f8841e951f 0x151c2a4805e9547)) (q (w 0x2b8e26d84d29577 0x6cc0d881e70455 0x204e40982a495d7 0x2a8a57ac08116e1) (w 0x2a8e055804d0996 0x2c562a0853f00bd 0x17aa5a1c34909a9 0x940644b598cfe))) (q (q (w 0xbb46314b6b84ea 0x2aec24f8b4296df 0x2ac55d4b7f96de 0x2e7605282709703) (w 0x151c1a04bb185da 0x2eee22b89ee8683 0x2ec21a0c4db0681 0xcf43fd4bb184ea)) (q (w 0x60c1384bc789b6 0x17a5f9c99b17ab 0x30461758bfd85da 0x1f22610c18304e5) (w 0x6245bf4c2796c2 0x2dfc2b58b4296ff 0x78c0e74b7f8312 0x4bc12182ad12da)))) (q (q (q (w 0x296c2858bc49867 0x318e24f84d49887 0x62a641c30b06d9 0xd0c5714c85842a) (w 0x36606c8ad095c7 0xb7a40fc81f0609 0x178c00c42df8cd2 0x4f409f8c288cd3)) (q (w 0x1dce24b877295a3 0x2702614c3f31975 0x21cc2ff4815902a 0x19521a9c32f06a6) (w 0x2ca643c50b0926 0x201c12c4c898256 0x329e15f803a991f 0x166a14bc2970b35))) (q (q (w 0x16fc2ca4caf9396 0xa5e14b84509963 0x1e644d38add146d 0x2b763f987ab0fde) (w 0x1eb217cc23105f1 0xd6c20b4cb982c2 0x25f43cc435b86c2 0x125c25d4cbb8f92)) (q (w 0x33c0868088997b 0x309c3d5410d819a 0x330e45987cc984f 0x113a083c10701d9) (w 0x1652666c135025a 0x8442804ccf8b5e 0x1aec1934cd18432 0x232c084859a8d77)))))) (q (q (q (q (q (w 0x232a669c4810836 0xc246694cd58212 0x333c35d836100a2 0xc2c1f984510896) (w 0xfcc22546bb809a 0x333402f8ccf88e2 0x333435d82f50616 0xa7c2b746bb8616)) (q (w 0x336626c8c1499a7 0x1aec18583f3052d 0x1aee02882ee852f 0x1cc24eec23313b9) (w 0x14845264915922a 0x1f943f9832f092e 0xa3266dc7f70fb6 0x1f2266ec7cd0466))) (q (q (w 0xfb41ea4cdf8a52 0x105c2128bb299c3 0x8cc4264ce3883e 0x3b2426c7cf0aea) (w 0x29ba672c10b025a 0x339e1f984711822 0x120420d82650add 0xbd4178813500a2)) (q (w 0x114c673813507e6 0xc9c1f9836119ca 0xeb41858309061e 0xc2c2294265852e) (w 0x114a184c12d05e3 0x135434e4ce799ca 0x232c2294ce9891e 0x33b61e9805e99d7)))) (q (q (q (w 0x16ca677c8a11985 0x86426a4cf18432 0x4d4235804b00be 0x33d64f7879e99e7) (w 0x339a67bc8b30f9d 0x154a673c3f3071a 0x33e621e84ff07a6 0x339c130813500bd)) (q (w 0xa7414981f099f7 0x33f62368a8a8527 0x1412184c1350611 0x334c2294cff8392) (w 0xb9c238805e99a7 0x22842ac87f49a03 0x115418e8d039296 0x33b2683c2971a0b))) (q (q (w 0xa842298ced826a 0xfcc2828cd10ffe 0x994683830f0616 0x84410581f08543) (w 0xfcc6808cd28fff 0xbdc0b287fe99a3 0x334441886ab057a 0xeb419384dd07e6)) (q (w 0xc3c18582a1052e 0x99613283f30612 0xa5e29485230fdd 0x41a150c2cb0f95) (w 0xa842d14107825e 0x112c08384508543 0xbde16887b2820f 0xc262a4818509a9))))) (q (q (q (q (w 0x71a3ffc04d0aa5 0x24dc3dd41c78a8a 0x334e2948cd18f92 0x340627f82130a09) (w 0x5ec683c09b0821 0x24f407f88a09a13 0x342e041893c81ff 0xf943da8b690f75)) (q (w 0x1eaa5b4c7b50f6e 0x7642ae4d0d991a 0x198434241d98ac2 0x2c2c40146618512) (w 0x31561c58c549a1f 0x3b262bc38b18ad 0x334c2cf4105820a 0x344616587c899a7))) (q (q (w 0x1f3a452c3ef1149 0x21cc37e4acb9596 0x2a8655087ca9a27 0x17a68ac2cb0f85) (w 0x302c34d4d17814a 0x243e0b9890e9817 0x3b268cc5290b49 0x346e2b6845116ae)) (q (w 0x1eea68ec27904d9 0x1ad43d54d1f858a 0x1fbc34b87ac9a43 0x1a5c3e04d238f7a) (w 0x34963e787f30f62 0x26d2693c18904d5 0x14423e4d298a52 0x1e8c2918c4288fb)))) (q (q (q (w 0x1f7a550c8b31542 0xbe43d94d2b880a 0x154a696c7a30f92 0x1efa697c4ff1a02) (w 0x1e1c3db4d3185a2 0x1e1e3ef87a70fc2 0x1eea646cc8d0f59 0x8c45c94d3385a2)) (q (w 0x67e0cf821a9a6b 0x2b763f98d3315b9 0x34de3d882f90f81 0x34e61188a5b0f41) (w 0x34ee39286e510bd 0x34f61e783d309a9 0x22c64d385231161 0x1eb43de81611145))) (q (q (w 0xb443de48a38fea 0x350614d85049a7f 0x19526a1c50b0f79 0x340402f4d458462) (w 0x315e1f98b5718ae 0x34f26a3c8bf0f79 0x67c0f84d498316 0x254c3f0419f838a)) (q (w 0x269c6a34d4b8fde 0x1fd448487049a9b 0x353e4b7879a9213 0x1f5a6a8c96f0f31) (w 0x142c4844d4b9a96 0x84c26a49098fea 0x148c65b4d53841e 0x1e6a6aac50b0926)))))))))) (q (q (w 0x355e3eb87ad18de 0x3566235846f00bd 0x2d5c2b7829918f1 0xc3c6adc59b08a2) (w 0x20c26aec3f30616 0xc746774d5f8392 0x34bc19384db08aa 0x340402f84731abe)) (w 0x10f41d6882318aa 0x214a62ac30f1aba 0x853857a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2150128559605563366727380833026052),(11,140753260478620),(12,145138219417609),(13,145140366901257),(14,145140367032329),(16,11275534473),(17,13423018121),(18,13423149193),(22,15089778950057228369924),(23,1148520721666203814),(24,25703448656),(25,193141617416390632146481496068),(29,13691617436),(34,14942214005766452543494),(35,463918595744276548),(36,2793753),(37,113262516822174),(41,140202699612334),(42,9150409311109021220904),(47,13825851550),(48,529895767727392498004994080920),(49,71939646596776409353797790),(50,1441184869798641695),(57,15384809751750262292499),(59,169328817414163),(60,175925887426591),(62,56494644185553516849444606166612099076),(71,16624574878776999966588936),(72,11437553313092523515929),(75,7890624882220939580216320238682118),(79,10256632915856673923090),(80,10256777031044749778962),(81,10256777044239291965458),(88,1004420376862851223),(91,1724912746170343449),(93,83570937184261),(106,195720317820963),(108,1845887458651552692312483112730628),(124,175926021586973),(125,186938452066333),(126,7221379711216800929596384078774276),(127,8120729629),(129,129660688624812113319378964),(130,102265387204763),(131,8117553796212875280533),(134,972878684850667656),(137,995399983804268701),(145,15495544262687186960406),(156,169328817659929),(160,10805821596),(161,10805821592),(169,126034132481866612198375459),(171,207265190436932),(172,133711428365661822899751796740),(190,10846928735012546469922),(191,10847144907794660253730),(192,140204444549336),(199,12090512682841240529584132),(203,983013855503596981728575774744),(204,25636626463),(206,102266125508775),(207,39549320100205198233345256197312585897),(215,170428262178838),(218,1148521271623344298),(220,7017978669840536462358482102829060),(224,17614096474918247351157474233877225490),(227,9408902456310104449197),(235,124809067028630),(236,202317522141229),(239,175929175818285),(240,126941195826498353548836900),(242,1071985919098699949),(247,130304812990620),(253,1333126515751460900),(257,136355146301539),(259,128452426897000134244384806),(271,20737351750),(273,188180185520578734846340284420),(277,11879694508),(278,11879678120),(299,108202919603114775992000535),(304,1058470172212977850),(306,1062977619862528191),(307,199018987479114),(321,25704325207),(329,71333670855770826777927844),(330,569483248557709473859642834972),(331,128658296529007),(336,1720503712999268458),(347,20670013469),(359,3800421122589392420868),(364,210015244214319),(365,210015244214303),(366,213310087798793),(367,122106156644342787438133278),(376,999919527893967002),(377,1153043565163274450),(379,837769594772381754),(380,56629412683817),(388,9408879933363896836265),(399,175925887369241),(409,1468220762757857351),(410,1468229558850879559),(411,1468229559387799623),(416,9408879922918737649830),(424,1585317651268821061),(425,31133455808772301266649138),(429,8597182655677521797317),(441,7382851657),(443,145655974592827369775372087065332959723524),(452,932356734974263467),(459,22817677389),(464,1712331),(465,17181548747),(477,1720568580225490976),(479,69293757475227655877804535325673963524),(481,195720318345284),(493,2555858464789129534723152861593606),(495,23622950985),(500,14027440332),(501,14966989000),(502,14027423944),(517,103375185313601849047711766),(518,27985150020),(520,2089303612203088261587729672962052),(558,22817759309),(572,139652943790294),(574,139652943757487),(593,8120827936),(600,2545817330752501710854),(608,22971103372340579086237702),(628,127254827598955583088844850),(633,1148538315932745878),(648,118780983649254736360767492),(649,23891632173),(665,69826169856038),(667,572013783364001862),(669,8458611582006521679414336656990212),(677,139654017663206),(678,47832782790681),(684,23891632196),(691,28991832114),(700,66527030632503),(722,210015244632123),(732,53881908805682),(736,1751918947952803844),(737,572017629506977830),(738,7971749568270409602663292363390980),(739,69826169569321),(740,1787947744971767812),(741,23019380846),(742,1805962143481249796),(743,1823976541990731780),(744,14794631044877875544068),(745,15089787958356128956422),(746,140203706269759),(747,6490571636079399881589655332765700),(748,1582161660512826952449269436645382),(749,855786745819873430),(750,3547457),(751,195720318345257),(754,3252489),(755,66527030706212),(756,495455339551580233),(757,14610163604140780027908),(758,14794640053176776130566),(759,14942204997467551956996),(760,8560081976655388672039),(761,14351918195407746891782),(762,3449189),(763,14610172612439680614406),(764,28454961202),(765,28253634610),(766,1612347497383649353),(767,28723396658),(768,3186967),(770,3252503),(771,1256522988942049284),(774,3449113),(776,2302073),(777,3547417),(778,3186971),(779,3219739),(782,3514711),(783,47832917008409),(784,3514715),(785,3547451),(786,3383643),(787,59380204978212),(789,23891632205),(793,3449129),(794,3481897),(796,3547433),(797,3186987),(798,3219755),(800,1153058409308414153),(802,3416379),(803,3416411),(805,196266852499492),(806,3449141),(809,3547445),(810,59380205125682),(812,3449143),(815,231454446207017),(816,99436436329816806195019802),(817,27985199154),(819,3219787),(820,215506963595273),(821,131405465313438),(825,3023169),(827,59380205166617),(828,1274576973897236555),(829,3187015),(831,3252551),(832,3318087),(836,175925887311897),(837,999919527893983386),(838,2695479),(840,3187019),(841,170978219360304),(843,463903750927867945),(846,15705358435),(847,122060556427418),(849,53882244333604),(851,8191322758108935610527),(853,124258908332215),(855,8670987648569892716740),(857,50580890656793),(858,20670013481),(860,1121523314298650777),(861,932350138709885086),(866,3514721),(867,74962182506741867878875302),(870,66527836299334),(871,187473981096004),(872,22079569988),(875,3023207),(877,572017632728301606),(878,486445388631785513),(881,562164749229097570219611947317471586861060),(882,3416427),(884,3481963),(887,130857454854342),(888,574474002033287802400930152614),(892,3023201),(893,122609909285015),(895,215509111078921),(896,122609909039255),(897,1144045712428490966),(898,195720318378052),(899,210019204644991),(900,13355929156956256485450),(901,6107562057),(904,1153061706769293471),(905,8781708636061336756398),(909,26296424243129542101901332),(910,1076488969238724799),(911,6912925769),(912,169328817692708),(913,1022435877099028630),(919,1153061708111470767),(931,1396185707433091094),(932,1153061708111732943),(945,1071985919098699819),(947,2089330851720246208809240014929924),(949,65289410679062857648423062),(951,7010591510958326538409),(953,58830784872498),(955,1477307135037325382),(957,981897980142665818),(959,102265856147493),(961,28253544518),(963,70730646913600100204798038),(965,572017632392757298),(1021,8560329690579088072873),(1022,7969961829224420925593),(1023,1144045712428351647),(1024,8120975410),(1025,14462598659850004201478),(1026,193132550029958606017521565700),(1027,255039224175588326885526994948),(1028,8338914725097725542596),(1029,8338914725097725567172),(1030,9187519002281500098761),(1031,9408897944465281007823),(1032,15906726044),(1033,7342702750563246543845719276347490),(1034,66527836299302),(1035,59380205166642),(1036,8120885318),(1037,3383607),(1038,12628761323979081256974991411682344964),(1039,6490571638195020065915256388501508),(1040,188180185409898270404082974724),(1041,129758144454826),(1042,1751918948154130436),(1043,196819762864166),(1044,14499483139698522718212),(1045,1582216129875072045039775274549252),(1046,140204444467390),(1047,130307900022971),(1048,14832853164),(1049,66527702040612),(1050,1769933346462285828),(1051,129208120131762),(1052,8707709976289488437291),(1053,50583373946950),(1054,11437445230550093021225),(1055,11437373172956055093273),(1056,3481957),(1057,12483739699),(1058,1148548761293119647),(1059,3481959),(1060,2941239),(1061,255041945107304749733985255428),(1062,9371783728252496347156),(1063,8597038522895112151190),(1064,65289927183393321821347976),(1065,855786745283059866),(1066,8191345281054270775475),(1067,195720318345252),(1068,1616818657256849444),(1069,1630363545428901930),(1070,131404995747998),(1071,199018987479082),(1072,1342104578082299938),(1073,195719647010852),(1074,3383655),(1075,2941237),(1076,8120655908),(1077,188023401275471),(1078,8523413693780588830886),(1079,69826169856050),(1080,25703407686),(1081,3514697),(1082,20669939717),(1083,53882244374569),(1084,195719982514212),(1085,9150562459340311437449),(1086,66527836340304),(1087,8121049156),(1088,544996034964373574),(1089,3383679),(1090,25301082174),(1091,4103759084610776780966226186021081914384891908),(1092,3547447),(1093,2924853),(1094,3416405),(1095,1396148323769270310),(1096,50581561819161),(1097,4899282964),(1098,50580890615833),(1099,2924885),(1100,117658147291287),(1101,3514709),(1102,3137657),(1103,8121016370),(1104,8120926276),(1105,9150639002939575582780),(1106,986406529182982294),(1107,4058747620857481674793),(1108,990912328639176863),(1109,2785285),(1110,1058466323385409690),(1111,20737441842),(1112,69826236997680),(1113,17047027771),(1114,25636626511),(1115,227057674674255),(1116,1058466873409683610),(1117,8523309097),(1118,8053252101),(1119,25636626487),(1120,170428463505446),(1121,170432825581606),(1122,17180631101),(1123,3448953),(1124,66524614721568),(1125,102265051635863),(1126,8560293671679284551816),(1127,7181402185),(1128,15906717853),(1129,3514649),(1130,2548009),(1131,3416421),(1132,8523817070),(1133,3416373),(1134,2629941),(1135,25636626535),(1136,1121523864993988761),(1137,8120926281),(1138,1148544913472209071),(1139,414375150746861588),(1140,9187550532427431878822),(1141,2531609),(1142,32987496521733),(1143,3137889),(1144,69825901330505),(1145,8781695141208057897161),(1146,1153061707843354831),(1147,1153061707843297487),(1148,1148521271623344282),(1149,8781695141208057634985),(1150,196821105041446),(1151,196819494158374),(1152,196819964190790),(1153,196821105041478),(1154,23891599365),(1155,105015844110507),(1156,1117021358972141636),(1157,66527366266918),(1158,51509674140279809263178369420197150724),(1159,1396172513293557801),(1160,40135530192921),(1161,27716673606),(1162,1245189),(1163,2892117),(1164,71939794188723605458084010),(1165,25703407638),(1166,843781),(1167,1616836251590639624),(1168,1071985919501590726),(1169,2941285),(1170,22884876361),(1171,3383639),(1172,3449175),(1173,69824827408446),(1174,59380540866633),(1175,13758865594),(1176,210015244632119),(1177,15839232093),(1178,991237),(1179,210015244214327),(1180,1396207697866973234),(1181,3481929),(1182,8120729620),(1183,25637544063),(1184,24696963117),(1185,8191340772507713487006),(1186,8191340775256492556446),(1187,69825901084710),(1188,70126220762173494508462216),(1189,23958618180),(1190,1585455091161882656),(1191,169328817618969),(1192,28790456340),(1193,188023401275465),(1194,8560329705973257519272),(1195,1751928294875381764),(1196,195720318304329),(1197,22817767449),(1198,195724143591527),(1199,8560329690579020964008),(1200,195719647010857),(1201,14315015698961427202052),(1202,27716763698),(1203,25300844594),(1204,28186763326),(1205,8781690634857973596329),(1206,1004406083547447455),(1207,18790686742),(1208,1076469725167837367),(1209,3449161),(1210,20670013476),(1211,153933305790472),(1212,121508518387863),(1213,175925820317728),(1214,175926021677081),(1215,22817570841),(1216,175925551824927),(1217,210015244607591),(1218,170428463505430),(1219,170430141227039),(1220,8523251547150365376681),(1221,77077212341207866380173498),(1222,175924880646176),(1223,170427993604118),(1224,1441321209710395437),(1225,175926021562405),(1226,631421661544606689548570247354),(1227,12617359453),(1228,1396148323769270294),(1229,140202699579566),(1230,202317387866160),(1231,122060488933532),(1232,34088887402521),(1233,8006855312422963757207),(1234,67103316034430050258829470),(1235,25636626539),(1236,17180762173),(1237,25636626491),(1238,1071985919098437788),(1239,75264155603631956639121576),(1240,3449173),(1241,7932955736241568293017),(1242,572017632728244265),(1243,8121049124),(1244,66527030747172),(1245,9187302805307043135638),(1246,8560226109437798056007),(1247,8120975419),(1248,196819964190758),(1249,17180762205),(1250,197369720045648),(1251,23623073865),(1252,124259512541362),(1253,13691756731),(1254,22817767497),(1255,202317522370601),(1256,27716673558),(1257,1603450799047196717),(1258,8120885270),(1259,202317387923497),(1260,188022327271449),(1261,8120926228),(1262,172627486793754),(1263,66526292525078),(1264,23690469431),(1265,28790415382),(1266,1071986469458731210),(1267,14315164335341316472836),(1268,10134429783),(1269,23623073817),(1270,6174220310),(1271,753689),(1272,20669980701),(1273,50583373799449),(1274,162730472685576),(1275,6789163017631221293095),(1276,8120926233),(1277,56631023558729),(1278,27985149977),(1279,4686017963266446606378),(1280,1148548761561784510),(1281,27716763703),(1282,140204444598494),(1283,66527634972731),(1284,1612349146650828835),(1285,25703448644),(1286,441392899683663913),(1287,3449191),(1288,3137895),(1289,3137847),(1290,69822679760934),(1291,13208364209366475661353),(1292,1153061707843092655),(1293,169328146415641),(1294,66527634972722),(1295,1121523864994128056),(1296,195728975347780),(1297,27985150025),(1298,753737),(1299,111232982473814757773639728),(1300,65289669010057028514939032),(1301,169328817659940),(1302,193521496465500),(1303,196819762864198),(1304,20737482802),(1305,169328817618985),(1306,9187446923243293974664),(1307,175926021529625),(1308,8523817063),(1309,9445854480257496055977),(1310,572017633063821353),(1311,1612349146650796070),(1312,1148547113099706558),(1313,8707921670763829485747),(1314,9187383865151929393302),(1315,170434436251703),(1316,1044962122310475847),(1317,193520221102105),(1318,495452590436966470),(1319,495452590436966473),(1320,1269909),(1321,28186476617),(1322,51509674140279809373858833862454460420),(1323,572004985123258393),(1324,69824827482185),(1325,23891632169),(1326,1612349146651091017),(1327,3481969),(1328,233653603532848),(1329,22952861783),(1330,27717001295),(1331,1153058407294771353),(1332,69826371182662),(1333,8523669574),(1334,8523669554),(1335,124258908324022),(1336,2941271),(1337,1058450378587521197),(1338,5838921753),(1339,136901614297225),(1340,22012305478),(1341,1153061708111864030),(1342,1071985919434211494),(1343,1396176911071592495),(1344,1540287703248609302),(1345,8781713157805590569165),(1346,279256165601640484),(1347,71032583247640519694049452),(1348,8154316667875466035357),(1349,999919528296767686),(1350,1062978720179642575),(1351,8523224525002509721750),(1352,8523251548799699968169),(1353,59380809146418),(1354,1396149973305188390),(1355,1769972932907991115),(1356,262466865186225998014206574598),(1357,126458199302230),(1358,25300885554),(1359,1490710169565315076),(1360,1144042960696180863),(1361,77077839584549566758051999),(1362,2785357),(1363,1472695771055833092),(1364,12544231877068374728708),(1365,30830375736082308503060484),(1366,6912696361),(1367,17181671533),(1368,1153045763515326662),(1369,25703497778),(1370,3652793136153727483908),(1371,1153058409375260825),(1372,1274537387451531268),(1373,140203773452446),(1374,206724830806106),(1375,27985199163),(1376,1148549309102055482),(1377,1153058407294886041),(1378,567647814387152177130372270150166603939844),(1379,2883601),(1380,195720318099492),(1381,1144016572148334655),(1382,180333329301511),(1383,175926021685289),(1384,22971214066318568870453252),(1385,1153058408234410137),(1386,210563053871159),(1387,8120655913),(1388,118780983649272328546811908),(1389,4161232921),(1390,76775423657683429792874598),(1391,22817759257),(1392,121510666272957),(1393,8781690628810659405990),(1394,128656283091025),(1395,202317522141225),(1396,169328146489385),(1397,8560118008201522495624),(1398,169328750510100),(1399,210015244632095),(1400,8191327264458147291289),(1401,1612349146650714147),(1402,200560190634605772989733584900),(1403,22817759305),(1404,2695449),(1405,1769965783800217604),(1406,3137851),(1407,195720318058537),(1408,24696963149),(1409,12101424440460393652249),(1410,20669939741),(1411,2883613),(1412,900767758927708167),(1413,21475319839),(1414,176475643199508),(1415,61146719138570880019747796696910839812),(1416,1153058409308299417),(1417,128657222557782),(1418,131407411994782),(1419,8120926227),(1420,2454364694592251032806104697454596),(1421,56493771962711792333906370367485689860),(1422,19864559633),(1423,8523364151435908800665),(1424,196825936937063),(1425,50581561819156),(1426,34088820293657),(1427,27918327870),(1428,1769969080590188548),(1429,12212095882857438904326),(1430,188023938146383),(1431,24092885042),(1432,22817767443),(1433,9187478468235586101401),(1434,188022327042067),(1435,193519348686880),(1436,188022326992915),(1437,25234964487),(1438,10920756244253853925384),(1439,1270064574820999191),(1440,22013345799),(1441,1071983720075550886),(1442,19864559623),(1443,8781690634857772146863),(1444,8228238769203099287711),(1445,190221618995229),(1446,11585325427914766245938),(1447,23622918173),(1448,175930383753241),(1449,22817767453),(1450,2785309),(1451,990912328639266975),(1452,12064512921968861904900),(1453,23624130633),(1454,28253675570),(1455,127252061132348256254877746),(1456,175926021677097),(1457,9482693929058885583050),(1458,636373119949940181953809105098),(1459,230905965142041),(1460,99140403674553782354083894),(1461,534850550088384564190698979476),(1462,22952468567),(1463,9408807852129016660127),(1464,24482445145825900224364548),(1465,109962437730344),(1466,10256777031044749778965),(1467,23622557717),(1468,11585325479042056937522),(1469,202317522116677),(1470,9777116656828877504516),(1471,9408911461311208415407),(1472,9408915964910835785879),(1473,23891386409),(1474,188180185409898272053350416388),(1475,229255355883570),(1476,213310087823369),(1477,210015244607550),(1478,22951944199),(1479,23891632201),(1480,24696963089),(1481,7181058089),(1482,25703571506),(1483,8523702340),(1484,210022426263679),(1485,1071986469458690247),(1486,7010591510957521100953),(1487,20737515561),(1488,175926021685295),(1489,22884925490),(1490,1062180362358285082164988190740),(1491,66524480421908),(1492,66524480421913),(1493,180333329285137),(1494,169328817373203),(1495,9187518980837935972488),(1496,9408663729243554046105),(1497,100065961246871),(1498,1148544913002586302),(1499,3416099),(1500,3448867),(1501,745497),(1502,231451761541156),(1503,1603450799382822948),(1504,231454445895716),(1505,3023205),(1506,196270208417833),(1507,1040442027123564713),(1508,1342104577746755623),(1509,855786745484386458),(1510,2287666511357552017428),(1511,20871659570),(1512,37387355176985),(1513,8117553796212875288733),(1514,7010591510958125162646),(1515,3800470679781103681558),(1516,14966595740),(1517,990912326558556316),(1518,170849024859902946555495235588),(1519,1121515067961442473),(1520,1153061708111863998),(1521,53882244186137),(1522,25703448649),(1523,59377789141033),(1524,245135098992517561557031370756),(1525,162730472685604),(1526,233648972677156),(1527,1153058408301404313),(1528,1153058408234295449),(1529,631416825582943192566702874774),(1530,1751954682080706564),(1531,6789090951241090211863),(1532,1004406083547381919),(1533,1387159817151725604),(1534,1148531167496429742),(1535,1396185707164614694),(1536,13578199813512034140207),(1537,1787949394239209476),(1538,175926021586989),(1539,21475344413),(1540,8191322758109136625814),(1541,1535757712858857494),(1542,188022327271455),(1543,1787985132394184775),(1544,140201558532279),(1545,945890769034245238156711133275),(1546,71939609680754869359984808),(1547,199020128329770),(1548,1603422219597004868),(1549,5838675990),(1550,153933775577096),(1551,1121523315305283753),(1552,7010587004609718722710),(1553,1144045709810909342),(1554,8707921675162345603239),(1555,11806952137354264756286),(1556,129207516233947),(1557,8670825501388973662362),(1558,8120680477),(1559,188022327271443),(1560,8781695141206178521257),(1561,70730388551099427000271007),(1562,252553672137058329290067722244),(1563,9408686257138100986026),(1564,118789949816213272380178436),(1565,202317522083888),(1566,202317522083881),(1567,69824827285529),(1568,1585442998010216480),(1569,7382851625),(1570,229254751510547),(1571,175925887361063),(1572,169328817528867),(1573,14462490573459618586658),(1574,8486331036855090610326),(1575,1148548761762881719),(1576,12819243180),(1577,1148547112294277310),(1578,74962108737783820243919045),(1579,8707921672962920112330),(1580,828762948696719423),(1581,2576059161281805723769204740505604),(1582,24482555826290342481674244),(1583,1751928293801639940),(1584,1017933926738911415),(1585,130857387475110),(1586,59380540596265),(1587,20737441851),(1588,855784546461073431),(1589,8080646800015889784982),(1590,20669898772),(1591,4899282969),(1592,20669816852),(1593,188022327074841),(1594,108209781791925588034134052),(1595,1148547113099509926),(1596,103916332368027),(1597,12685025454),(1598,544994385696841801),(1599,215509111209993),(1600,841892324332669875820286836740),(1601,8560226110537645736072),(1602,105015575642279),(1603,7181205554),(1604,117659959255191),(1605,193141617527008043445176549380),(1606,11806970141853008494624),(1607,51509674117992052705166584372518846468),(1608,8560262143732711194760),(1609,2883661),(1610,927837191354384408),(1611,23690182676),(1612,753693),(1613,169332106354748),(1614,1071984270166999241),(1615,23891640325),(1616,927841590474686518),(1617,8781695141208057569449),(1618,3137883),(1619,112162871140524),(1620,1153058409375260841),(1621,69827109380134),(1622,1603450796698271764),(1623,129757137699003),(1624,139654621659356),(1625,8560118009301235474568),(1626,69825565540402),(1627,60480388087881),(1628,128654135607333),(1629,11806952137353191014462),(1630,1612349146919657510),(1631,210015244574767),(1632,15168397490),(1633,1144050657277575288),(1634,7969714099905478328343),(1635,572016533485109289),(1636,1121523865061089433),(1637,1720563082667417631),(1638,990912328102305951),(1639,1148538865957069002),(1640,14094348402495188885606),(1641,1720501513976463487),(1642,103916332343447),(1643,1193505031496794116),(1644,616566079247609641456335503534),(1645,9371999958215457046654),(1646,94909827262544455701856282),(1647,1035930177400332346),(1648,71939277553796449545289926),(1649,75263823593768775060996251),(1650,121508854186139),(1651,8670969635271498784954),(1652,1071985367463542883),(1653,67103463608383188885536919),(1654,131406606360750),(1656,1153061707239121071),(1657,69823805015489279413502143),(1658,139648178307164),(1659,139650460352638),(1660,5152316418058945409741850786095278),(1661,71032730826096707722756270),(1662,1148538315999994054),(1663,8707921672961711890605),(1665,136355146072132),(1666,136355147129029),(1667,17115575191170419564760693161626566660),(1668,17115575191170419306506276129692844036),(1669,8120729625),(1670,11806952127454230577184),(1671,118486536589754042849296390),(1672,1035930177400258623),(1673,3023177),(1674,900822188578897983),(1675,927842140230459543),(1676,210015244574779),(1677,8117553791813754970268),(1678,9187334333253817671830),(1679,1035927976698961979),(1680,1387235140342431803),(1681,70730646769477211386249275),(1682,76775275885572456511946812),(1683,8523251547150365376687),(1684,69825901027369),(1685,1540357530760036374),(1686,8486340043503917629498),(1687,76775497467204114939756746),(1688,1116992771669819455),(1689,1035927978377003071),(1690,7181099049),(1691,9371765736944066945092),(1692,1603381534177189939),(1693,210563859570730),(1694,1040455773703495846),(1695,1053942376886517823),(1696,71335294344902343942168731),(1697,128655075156022),(1698,59380205125687),(1699,1720503712730833002),(1700,69823805015482680128946344),(1701,12618626915188338131050),(1702,210022425870463),(1703,1261136548725604374),(1704,1261134349702316054),(1705,1040455772025512107),(1706,8523702345),(1707,1053952275243008106),(1708,122610245099694),(1709,8707881137267671711946),(1710,129757137821893)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108574,get4 s2108574 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108574 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3412677c13b1005 0x17a62acd5d18aa 0x340623884731432 0x34dc4378cb90d45) (w 0x15fc0668add95ba 0x165c11780890df6 0x1a7415e8bcb0486 0x32e65508cf68df7)) (q (w 0x137426b8cf90df6 0xc3c193836106ca 0xc74418846708fa 0x10fc1d6845504ca) (w 0x1b0a37dcc551aba 0x29861f2822714c2 0x1a745d1cba307ed 0xc3c680856f045e))) (q (q (w 0x16f42cb81e31046 0x99418e86fb1062 0x31546ae843b08aa 0x1bee1d683268877) (w 0x214c4184cf99aba 0xc3c02f8d2f1972 0x11bc67c84dd09ae 0x99421d846d08d6)) (q (w 0x31546ae843f087a 0x315626b83268877 0x110e2b684431795 0x340a67cc2cb1595) (w 0x2f443e64d0199fe 0x22406488a10f3a 0x3b4092856f045e 0x115418e8d011196)))) (q (q (q (w 0xc9c1b28361061e 0x10ec229883108ce 0xc2c6ae83ad07e6 0x33c1178adc97a3) (w 0x504644857f0ade 0x3ac35585970d3a 0x115418e82bd19fe 0x20c41b28361061e)) (q (w 0x1374185845308ce 0xc9c1f98bd106b6 0xd6e21d8d5d075a 0x3b40278d2f1971) (w 0x114c233830f06b6 0xc9c1f984dd0616 0x2f4421d8d5d075a 0x10ec1328bd1105a))) (q (q (w 0xd6e61d87da84cb 0xfcc02f80eb08a5 0xd966898b0286c3 0xeb41328c5517a1) (w 0xe1c02f443b9aba 0x2b76188841e905b 0x112c07483810075 0x114a581c3f3089a)) (q (w 0x1fe21c3c29f070e 0xa5c2d04bd19a62 0x167c2948d328b43 0x5c459e4d018b46) (w 0xcbc12b8a80967b 0x107c1ae841884af 0x47403688069503 0x341611c89dd1332))))) (q (q (q (q (w 0x1f6a689cae50ab9 0xaec1284d3187ca 0x28841324d37810a 0x20c45434265863a) (w 0x4c00884bc9443 0x2a1e0e4803a897b 0x27021cfc39f0955 0x1aba0b8c1710a72)) (q (w 0x3a454345398942 0x329a357c2a7054a 0x12e2357c6af14e6 0x16c1824a878772) (w 0x6c0cd4ca780b2 0xb8c170805e9abb 0x20604080b89abf 0x1c344418d110b45))) (q (q (w 0x60c02f4d618ae6 0x1dd419783569ac7 0x27726b2c05d00ae 0xc026b3c44d01a6) (w 0x15ac1554d698562 0x10fc15e81c919fe 0x626b5c831087a 0x16c1834d6d9a16)) (q (w 0x7141524d6f80b2 0x35ce076844e9ae3 0x25926bac375089d 0x8441534d778466) (w 0x12bc4458a2a9af3 0x231e46387f89af7 0x236268ccd190f21 0x16fc2cc48d9852e)))) (q (q (q (w 0x35fe37282669afb 0x20c423381ed002d 0x8cc4ff4d818b7e 0x26b43e481b70562) (w 0x1eca4ffc51f0a52 0x5a6c1c5a51262 0x26fa6c2c5bf08ce 0x14a44ff87c9091e)) (q (w 0x27fe0b48caa937f 0x26fc4ff85a50f91 0x27fe00f81ad113a 0x1c3444189bf1b05) (w 0x7a44ff82750aea 0x119c6c08d85057a 0x26fe26f84e11062 0x1f224ffc4911065))) (q (q (w 0x21a60aa89ff10d2 0x360a4ffc9bf1af9 0x9d42ba870d1106 0x7a40d64cab8a52) (w 0x26fc2ca41e983da 0x32ac4fb41ed8b7e 0x297c423855f11fa 0x15cc294801f0e2a)) (q (w 0x358426f84e110d2 0x27fc0f68509105e 0x2044233859883db 0x1652434c5bf0b2e) (w 0x16924dfc9cb08ca 0x27fe11989f79566 0x32ae29484910f9a 0x16fc655882f137d)))))) (q (q (q (q (q (w 0x7b60f687f110d2 0x2c1c258486991b2 0x17d4362823710ae 0x2e64393872b10de) (w 0x1fc43fa850b1212 0x7b4434875d0f0a 0x47c39385a683db 0x186c20280e51252)) (q (w 0x12c42e8809b00e6 0x27fc46b885702c6 0x47e19182310922 0x8742fa895d0359) (w 0x14cc458872702d2 0x165a434c50b1732 0x27e2484c4651396 0x2c624aec79908aa))) (q (q (w 0x22d45d48a1b03b6 0x76e11982db05b2 0x7b451c895d1961 0x20c428d88d885b3) (w 0x25764178d7c85b7 0xccc0be807f023d 0x17ac341862d0b92 0x7dc1ee802d0bde)) (q (w 0x240c47e815b02c6 0x157c2ae8b7b097a 0x241442b83c31722 0x1c5446b8a5f108e) (w 0x15cc29484910e1e 0x644218881101e2 0x137c1a782d90a12 0x1f2208fc8d909c2)))) (q (q (q (w 0x20c63881db12ba 0x220c39f87590efa 0x15d438788db0e1a 0xb640f682db0f32) (w 0x269c3f741db823e 0x15d4386888303b6 0x26fc655411f823e 0x47c3f885bf0b2e)) (q (w 0x215c25884aa83b7 0xb6e417859885b3 0x32ac316c81108ce 0x124416c48d98b7e) (w 0x1fc446c81da85b3 0x118c25841db823e 0x2a9c19948d980ee 0x2fc57d8c7e92bb))) (q (q (w 0x1c94112860d13fa 0x20c4c188b10e4e 0x4fc28587850e86 0x76c3fa87f10322) (w 0xd3c08f81ed0f3a 0xfda08fc4e109be 0x1f3c15b89750962 0x1e2422a8909162e)) (q (w 0x1c3c46d888d0ebe 0x12c20edc5950aee 0xac442681ed80fe 0x20cc1e180f10f9e) (w 0x76c28488110c5a 0x1e242bb870f11ae 0x76e3f984910ebe 0x108c3e089870fc9))))) (q (q (q (q (w 0x7c0d6836b04ea 0x64403e8c810f3e 0x1d7c3a28789069e 0x28bc10e82210652) (w 0x211c40d88d30abe 0xf7444688db14be 0x56c0b1816907ae 0x1c3438b831d02aa)) (q (w 0x205443e870f0e2a 0x14842bb887f1066 0x16fc0ed87f70a16 0x12443fc84df09c2) (w 0x157a03ec11f0fe6 0x297c29689c103ee 0xfcc29c411f908e 0x12841c68c5683b7))) (q (q (w 0x4b456e845283ef 0xc6453745398262 0x1f144a987c2909b 0x35943b849bf8f92) (w 0x21ac52a49f98efa 0x195c3c2875d0e86 0x1f3411c86630d52 0x28e63f884910fc6)) (q (w 0x33f2082c1250209 0x4c406741258676 0x8e448640cf824e 0x2a9e1c581e4921b) (w 0x1da43de8521161d 0x1c22587c7a10e9e 0xcfc67e4709892e 0x31fe2168a2898af)))) (q (q (q (w 0x1f2a4cac3d11329 0x1f243e187c518fa 0x13c026854e98fb 0xf441e6831a9957) (w 0x33f657387ac9963 0x26b26b0c2211631 0x20c4233801703c6 0x1da42584d6585e6)) (q (w 0x2edc61688209afb 0x1d443b68aa51662 0x20e2616c88d0e6e 0x35a40aa828b043a) (w 0x20e611989750562 0x163c2c981d1185a 0x191446d84551062 0x203c02f4c2d8586))) (q (q (w 0x16ec17582ed185a 0x1c642ee870f0b66 0x1f22616c07d0ae6 0xb0c41c4d81913e) (w 0x360e2d985bb0b26 0x3604162889f0f75 0x20c428d8d82913f 0x210c6c0889f1ace)) (q (w 0x1c3c32288db185a 0x1f42b987190bba 0x20c422081e4985b 0x78c0e641e58ad2) (w 0xa220e6c59b0a02 0x45406984490ec6 0xc0c5d3813700ea 0x2002220c5690562))))))) (q (q (q (q (q (q (w 0x124416c8449846e 0x1d8e3a887c90eda 0x1c3c11986450881 0x11062b987190bba) (w 0x20442c880f10ec6 0x15a417581cd0a12 0x15cc38788d70586 0xe6c1cf41cd83ca)) (q (w 0x14041578b4c873f 0x164422047638b36 0x210c6c087631022 0x19141618569039a) (w 0x16ec0f285730e1e 0x73603e8c2d0b66 0x213a0f2c95b0f1d 0x11062b584f919d6))) (q (q (w 0xe344118b7908a5 0x1c3c322822f0562 0x15bc1178d810ae6 0x20c428d84670882) (w 0x198a220c07d0b5a 0x210c2ba870f1582 0x13e444f883889f3 0x1c6446d86450bba)) (q (w 0x110442185750e1e 0x146c03e81cd0b26 0x4640e041cd9062 0x706180830303ea) (w 0x73400b81e31045 0x30a4418851b08ce 0x5620e6c4e107e6 0x47c0ad8815162e)))) (q (q (q (w 0x15dc28589b70e2a 0x1d443e487cb0a42 0x148413341598e6e 0x110617685ba83c7) (w 0x49227cc2eb0b75 0x1aea092ca811346 0x23442cd45ad809e 0x1d8e29087de8d77)) (q (w 0x2bec08f815b1895 0x142c28989b7104e 0x1f243b687cb02b2 0x211c38788d70e6e) (w 0x353a0acc5730e2a 0x35dc0ac481584ce 0x1c340c8869d04a6 0x210c33141598ae6))) (q (q (w 0x15cc387869d02b2 0x1f120acc4e1039a 0x1f243e187cb0bfa 0x213e09f879a839b) (w 0x20fe3f0883f0f35 0x1e8a44fc96f0f21 0x1f2c29089a3939e 0xe345b24ac18f92)) (q (w 0xb625a6c4a11aca 0x1fc5e64b659296 0xfcc5a64b798136 0x2f3604281ec969b) (w 0x1a6c42b8c2d87f2 0x11546818d770d96 0x142c24887850eba 0x34c6ba4ceb8fea))))) (q (q (q (q (w 0x188c37489dd0e12 0x33ac11985670bf2 0x1f34248807d0baa 0x2d343fa850b0fe2) (w 0xb1456d46e982b2 0x1b644fe879c969b 0x232c08284b90192 0x114c194835d06be)) (q (w 0x147c044838d03b6 0x19b2082c46708aa 0xc044e0835d90ca 0x412675c22102f6) (w 0x30a4418851b0876 0x1ba43f8849109be 0x1e72082c3f302b2 0x27b604680a913da))) (q (q (w 0x2cc454f4d659502 0xcc444d837b037a 0x1dcc2ff870910be 0x17ec68186e70646) (w 0x1d743a18d650fc6 0x142c3f8849109be 0x8cc21884550fea 0x4941628a38953f)) (q (w 0x147c26f8a9f0f7e 0x41403e86e91956 0x2dc203ec1590f9a 0x7544ee82c9056e) (w 0x1bd442b855f0aba 0x7cc2fa864d0c46 0x153c37386ed0dca 0x34c1ba83cd0e12)))) (q (q (q (w 0x1d0c03e844d0896 0x1ba428f87f10eba 0x4143e687f50a16 0x2bec598407d82b2) (w 0x1f61f9807c820b 0x496225897908a5 0x16cc2db89950e39 0x105c188812482b3)) (q (w 0x7561f78419024b 0x285a311c54300bd 0x1f6a36bc9cf0dae 0x247c25c46e98642) (w 0xa5c29087f6923f 0x16cc2d6871c92f3 0x13c3ff4a398b6e 0x112c1888ce28fff))) (q (q (w 0x29aa54fc3ef089a 0xb146824a6b865e 0x1cbc17686229a0b 0x2302311c5b70b66) (w 0x1fc5f446938d26 0x1bc583882097d3 0x24a42fd86c5080a 0x1b6c393872b02da)) (q (w 0x1d3c29482cb0b4a 0x12443e087350ed2 0x285c22a8a2c8db7 0xabc42386c50b36) (w 0x243c34b865b0cba 0x124428b85150db6 0x34a43db46db8a12 0x2b5236dc6db0fca)))))) (q (q (q (q (q (w 0x1e8429485a50922 0x14a451e4a2d8f62 0x175e2eb89d6947b 0x196452f811f0ce2) (w 0x243c15982b50cb6 0x1d143af87c11a4a 0x28b436d8a3d044e 0x1e8c69487b2856b)) (q (w 0x331a15ac2b50f9e 0x142c4e746db8a16 0x28b66668d72921f 0x2fda51eccb70fb5) (w 0x10142458075002a 0x1f6c43b87b095ab 0x2bbc04f840497ef 0x223444189271662))) (q (q (w 0x6c0cd86310c5e 0xc8c2f585e50c0a 0x1a8c4f78c9903a2 0x2f02663c4551062) (w 0x172439385eb0a2e 0x333611b82350b3e 0x1b74542851718b5 0x326419186dd999a)) (q (w 0x89c29484910d46 0x118c23086dc98b7 0x1b76113852918b6 0x14244d18bc30bbd) (w 0x331c36e82af0b36 0x14a41138a4d0662 0x1f143a887a30efe 0x22cc67b87370eda)))) (q (q (q (w 0x22cc3e446dd8922 0x49262dc6dd1347 0x316c1f78a810842 0x94c03e84e3069e) (w 0x2a064ff87c2824b 0x1f1255fcabf0e49 0xc841f2804713fe 0x11e24885291502)) (q (w 0x8cc19083e506a5 0x11c3e787e50fb6 0x2b541ac4cc78922 0x25cc49486c507f6) (w 0x1c9c39587991362 0xf9468889ab15b6 0x1fcc3ef87d50642 0x137413b8cc70f92))) (q (q (w 0x346256ac07d024a 0x223439483ff0106 0x5a447e86d9108e 0x32dc284859703d2) (w 0x7a629484910642 0x1f0c68a8adb0f25 0x7a601181e907ff 0xf94041813f11cd)) (q (w 0x1e7c68ac321199b 0x344456d4d198fb6 0x35963e48d258f32 0x20c40f4cd1903d2) (w 0x7542be82f308aa 0x137456a83ef1666 0x49603e812504ee 0xad609282b51345))))) (q (q (q (q (w 0x26444c38c9b110d 0x17741588aa501f6 0x193432c85fb14be 0x1c9c394872d1362) (w 0x1f5416b893714b2 0x1df43f987bb0fbe 0x331c3e4873f0eb2 0x210c03e82b509ba)) (q (w 0x24443cf42b5824a 0x268a16bc7db0f62 0x22cc3d187b31a52 0x24460928cf7110f) (w 0x160c2be842503d1 0x2a7c0ea84551062 0x1f415a891109ba 0x1bcc2b04125824a))) (q (q (w 0xcbc1f282271226 0x22cc3e287a30f86 0x28b20f4ccf70a52 0x16f42db859511a2) (w 0x1e9c62187e0856b 0x33941f984529223 0x1c741e682b51227 0x28b60b08a84856b)) (q (w 0x10445264a9f844e 0x28244338a2a95ab 0x2374690486782b6 0x113a613cc2711bb) (w 0x16f4502859509ea 0x33961908ba29937 0x339c38e83cd1225 0x1f42de85b7140a)))) (q (q (q (w 0x244c1f982f29227 0x2b5203ec07d0b7a 0x1ed45bc8ceb10ce 0x12444fd87390ee2) (w 0x1f603e812490cf 0x4963e28adb0f29 0x1e42489c49119c9 0x2b6c3cf4d6793de)) (q (w 0x35d613d858a9ae7 0x2afc4d54d83884a 0x3616213858a957f 0x14e61f7853900bd) (w 0xda26c3c11f0cb5 0x1e3a6c4c32907ae 0x16b42dd4d8b858a 0x363e4c388029b1b))) (q (q (w 0xc1c401822515f5 0x249c362866f129a 0xb1c324865111b6 0x2b6c4a78b230592) (w 0xac4119813f0106 0x163613d858c929b 0x1c6a437c86f0f95 0x151429c471b8106)) (q (w 0x16cc0ac85b70e92 0x14e6592878e82b3 0x282251cc5bd1471 0x12446758ad5165e) (w 0x1c6c5bc87990ec2 0x49429c871b8176 0x1c6c3d94ad59086 0x1c6e4218ad5024a)))))))) (q (q (q (q (q (q (q (w 0x309c4338a9f0f4d 0x219c3e24ad59086 0x9ec2138ad50f92 0x119c00b82af0e36) (w 0x45c0968c9b08aa 0x15c44218a3905de 0x16dc10c82c30a3e 0x16140ac8587140a)) (q (w 0x28120acc07d0b7a 0x188c2de85b7056a 0x1eca0acc5bd02b2 0x1f143e7879114ae) (w 0xfe4041879e856b 0x2594392869b0b46 0x210c15a8cf90cc6 0x2341ba88148c47))) (q (q (w 0xca4671841f08a6 0x1b942ee8cbb1206 0x1c94396860d141e 0x56467c85a50e4e) (w 0x32da38dc29707de 0x1f2c3e188158a16 0x346414b871b10cf 0x27ec3ed471b8842)) (q (w 0x1f7a51cc7e50fe6 0x1c6c3114a57998e 0x188c0ea81590d3a 0x188e22a81590d3a) (w 0x1e2456587670f81 0x1f943f987450ebe 0x27da38dc69d1086 0x1d9e14b869d1086)))) (q (q (q (w 0x1d443e282cf0f65 0x1d9c39b876d0f92 0x32e413d88e10e36 0x188e0ac807d0c46) (w 0x1d7c3c4894d0f3d 0x27fa56ac7e50e8a 0x2b5414b8b258d3a 0x288c3c94b2f9ace)) (q (w 0x1c9c392864d129e 0xa5c11982b10b4a 0x108468c829710ce 0x1f413b858b165e) (w 0x56434e862308aa 0x3392433c1591972 0x11c3e44a238466 0x28e414b8a811446))) (q (q (w 0x2ccc13c858b084e 0x56403e869d10ce 0x1f3a311c62308aa 0xcec20b486795aa) (w 0x212c4e04a238842 0x147251cc7990f1e 0x27dc15a43a5874a 0xb02597c8671086)) (q (w 0xb061d2859b0212 0x1f224fbc9f710cd 0x8bc4fb886f90de 0x232c076812d04da) (w 0x113422582c1006a 0xa5c597827707e6 0x1a743118cb910ce 0x232c56e40ed82b2))))) (q (q (q (q (w 0x113422582c1006a 0x3b631180ed07de 0x21bc0ac87670e35 0xb060ac88430e36) (w 0x2772311c69d0cc5 0x1c6e16585a515fa 0x109c0ac804719b5 0xb0413c807d0b16)) (q (w 0x2c943e4476781da 0x109c66d82970ece 0xb0413c807d0b16 0x1f52160c15901da) (w 0x32e23b3c7ef102a 0x3b416088e104f6 0x3612076c15900fa 0x331c3f942c184f6))) (q (q (w 0x1f467b88670582 0x124465d486782b2 0x1c9c39685fb0bba 0x210c15a8cf90b46) (w 0x14a424889fe9197 0x169c1008b1a93ef 0x220c63688fd15de 0x182444688db108e)) (q (w 0x5405f860b0c1e 0x112c1d0830b06da 0x115423183290662 0x4fc04189ef149a) (w 0x1db43a887c50f22 0x14a41f989f70e6e 0x25343cc42018922 0x1cfc3ac877d0fbe)))) (q (q (q (w 0x219c03e82010f92 0x1e8c69486dc8403 0x80416088b31346 0xd3c433815900fa) (w 0x9dc0f489a28403 0x7a621588cb0b16 0x2ee41fd818f06b1 0xc8439389b112e6)) (q (w 0x1f5445d85a307ca 0x1f2439f87591a22 0x8040f480b5008e 0x1f60ac807d10ce) (w 0x30a20c7c3ef1445 0x7542128d1908aa 0x564076807d031e 0x109469289f701db))) (q (q (w 0x566076807d03aa 0x11342cd8cd515b9 0x239c28484550896 0x4fc0418321196e) (w 0x1f0c294849107ca 0x3b40ac87c90f22 0xfbc0c781d5084a 0x5ec65e407d80fa)) (q (w 0x2cd455c40ed8a6a 0x126466e8b07167e 0x17ec32286c5080a 0x1c9c392872b1252) (w 0x8cc15882cb1356 0x1d743f887e30ff2 0x274c11141598e86 0xb620c7c07f154a)))))) (q (q (q (q (q (w 0x1e143ae81d58a16 0x187420141e98fe2 0x88e29588028403 0x208428a846116c9) (w 0x1c840b1815b03da 0x7b61588233049a 0x14d62968c470975 0x2c2c28b89630be6)) (q (w 0x19bc16c886b154a 0x210442389271136 0x193c324865111b6 0x2c6a0f6c2b103da) (w 0x1b760b184a9023e 0x215c28b85351635 0x21ac1fd8b0b0dba 0x211c493889b0cde))) (q (q (w 0x192432888db1082 0x7b403f824d0c9e 0x1fc43c2875d0e86 0x7b615882330fc6) (w 0x5de29681770975 0x2c8a36ec13b090d 0x7b2433c08508c6 0x8cc15888670922)) (q (w 0x20820f6c07d0fe2 0x274c16c815b0a2a 0x1d543ba873b1197 0xac45d3808500fe) (w 0x236c4ba88d70466 0x23224d1c5730e1e 0x1702464c2c90276 0x20a44b1880302ee)))) (q (q (q (w 0x104e209870082ef 0xe22380c39306f5 0xa0467c438980a2 0x2b766738c2893a7) (w 0x1c1a4bcc4b312f1 0x11b44c54afd8502 0x2c9622b84849317 0x33ea065cb6b0195)) (q (w 0x127c6794b2f8942 0x202e1f9880a9667 0x30ca5b2c4631931 0x15245bf4b6b809a) (w 0x2b460028ad096ff 0x29ba29bc3310a6d 0x22ac07e4a6f9396 0xefe00383be81fb))) (q (q (w 0x96c04e809b191d 0x84418885069867 0x11dc02584d500be 0x12745f088f70b66) (w 0xd245994c8f8a7a 0x2dae09a8b6a9667 0x2a82568c05915a1 0xac454f4aa18b3a)) (q (w 0x1f40f687cc953f 0x145c0b1885683db 0x20a457d8b529933 0xfa264dcaa51932) (w 0x2cc416c43ab8756 0x253c35a878c998f 0x32a266ac2b10466 0x10ac2c44ca989ba))))) (q (q (q (q (w 0x343a66dc2771952 0x235c44686711936 0xcc461986570cb2 0x326c6c74ce58466) (w 0x1ac446b888d1112 0x2934201852b0d52 0x362c3c781f319ca 0x32563b0874b192a)) (q (w 0x15343b4874f1299 0x8cc05d8c950562 0x336c6338cd4992b 0x27ca633c5bd192a) (w 0x24422a6c54d118a 0x1edc28f854519b6 0x17c16182c50b6a 0x11c42de8c67024a))) (q (q (w 0xb3a462c1ed08e6 0x1c7c39c87710ea6 0x325638f87b498cf 0x3252672c99115a1) (w 0xb3a633ca6718ce 0x1a5c3b287330e9a 0x15146914c958562 0x3194161850b0b6a)) (q (w 0x8cc65087a1153e 0x16f46338c950562 0x198c3548404953f 0x60c138808d18cf) (w 0x2adc271805f05d6 0x2a7c13c85bd1586 0x148440a4a9f8466 0x12ac4e189c6992b)))) (q (q (q (w 0x1a1c49d88d70d86 0x82c0d6801506b2 0x1f842a285b50096 0xc846bd8155192a) (w 0x9ec53387d107ca 0x16f402f86970f4e 0x32543e849c38562 0x1edc3978ac30fc2)) (q (w 0x2a7c2de805f1386 0x7b42388473118a 0x2b5429489fe918b 0x4cc0948a449387) (w 0x7c26e88cd0902 0x1c7c3ed49ff884e 0x27fc52b8abf153f 0x7b446288b31386))) (q (q (w 0x2b04339831e918b 0x336c39787a3044e 0x16643d98509055e 0x16f402f854d0b2a) (w 0x11543e2847108e6 0xad2339c79113de 0xe3443742b59086 0x4cc5ab826d045e)) (q (w 0x1c4c43749c3826a 0x114444c826d045e 0x270c02f82f50796 0x1f3c23e827707e6) (w 0x11f45278c5a88fb 0x1f3c29482b504a6 0x27bc22a86730e06 0xb3a15ac7c50f22))))))) (q (q (q (q (q (q (w 0x1f143b687370ea2 0x26fc53881cc88fb 0x11f43d98ac30e5e 0x11c423985bd00be) (w 0x5ec0bc8d06839b 0x261c12c825b0806 0x24c439386591252 0x1cdc42187b305a2)) (q (w 0x316a23ec5290eda 0x1f14023871f13fe 0x1f3c23e82530f9e 0x23143e282b5039a) (w 0x299c3ea404783da 0x2e4c36587ab171e 0x20820e6c2331aee 0xd64343888d154a))) (q (q (w 0x56c0b181ad002a 0xf941908d7b02aa 0x309c13d8a670faa 0xb145bc804b0416) (w 0x1cbc2a287bb0b6a 0xac411981cd0fde 0x1e645b285bd00be 0x1f2439f8759129a)) (q (w 0x1f7c23984710efa 0x6b455f87f2835b 0x11e0f680470f92 0xc84460868d06b1) (w 0x1f5400c817f07ca 0x64453385e30c52 0xb0c5bc8c271652 0x151439785b50f76)))) (q (q (q (w 0xac42b284950d3a 0x1d644a6879903e6 0x17c3be87c90e7e 0x5fe23884730b7a) (w 0x2cd459f81511571 0x1914202828d0516 0x2d9439387251252 0x5fc3f98d111356)) (q (w 0x1cfc3ef87c90562 0x11c2b284910eb2 0x1e7a023c1ed0862 0x47466e4151929e) (w 0x101464d88030592 0x226c30e86cb0662 0x17fc4b285b90cca 0x1d743c287430bf6))) (q (q (w 0xac411987e30fe2 0x56402981f30f9a 0x11c3e681ed0862 0x5fe13a8bd482b3) (w 0x11c3f8849102b1 0x99c315837a808f 0x60c057827082b3 0x162c2d7805f084e)) (q (w 0x60e26e8ca904ee 0x1b5a0d6c169128d 0xb0c0d641cd8a16 0x20c42c781c6835b) (w 0x27468341c7887a 0x82e5e6824a83db 0x100a146c4a11981 0x261c460825b1a12))))) (q (q (q (q (w 0x258a15ac6591252 0x32fc57785f31282 0x1b0437b87271926 0x10f62488a4d0662) (w 0x128423ec38d0a0d 0xd82339c5450396 0x13746ba468d871a 0x2dc2381c4270daf)) (q (w 0x248c16c471396ca 0x6fc5e480010976 0x190c34c837b09de 0x2d94437c5ef005a) (w 0x1574112822107ba 0x24242ca48c58abe 0x1d9453387609213 0x256c59884b113f2))) (q (q (w 0x8dc1188d7c9247 0xb624a0cca9049a 0x25043b289bf975a 0x1dc44df49418bbe) (w 0xfd42cc82af1282 0xc84256892308aa 0x16f42ef84ab171a 0x299c3cc492396aa)) (q (w 0x2e3c3d587d51902 0x248c3be87ef14b6 0x19344b989291156 0x16f42fa89b10c1a) (w 0x88438949238d3a 0x14842af855d044a 0x256c3cd874b1283 0x1c4c2ae49bf9156)))) (q (q (q (w 0x27fe3cd89c38a42 0x12f44828c9913d6 0x1a844328841023e 0x219636e89bf0d36) (w 0x1ce43a989410fad 0x27ec36e886514ce 0x1cc403c89fe9283 0x24c4e840798f1e)) (q (w 0x122c05f87130c12 0x23b441485e3003a 0x35bc03c8083027e 0x3c0088bd680f3) (w 0x88403c47138026 0x32a45338a27044a 0x21ba03cc191069e 0x157c2ae822507ba))) (q (q (w 0x1c4c3b887d70a42 0x157a437c46308c2 0x21bc29088ed8442 0xabc03c87390fae) (w 0x115423084630b32 0x1e638985bd1282 0x89c39989c30f59 0x21be51382250442)) (q (w 0x275c2ae85210f59 0x1cd417c87329283 0x361c60042f98016 0xbe45878b710462) (w 0x2b0c43782b90576 0x250438986dd10ca 0x6fc00082d885f3 0x12ec36c88d70442)))))) (q (q (q (q (q (w 0x190c1bd84ef1792 0x89401685ef0d32 0x1484621855f0e66 0x118c2cc82af191a) (w 0x174389848308aa 0x13be4a083dd07c6 0x1e943eb85211885 0x1c7c03c84ef05f2)) (q (w 0x27cc3cc40798b7a 0x32a453387bb05f3 0x13bc4e387d489df 0x15343cc44ef8b7a) (w 0x16f46548a670f76 0xb944c38b6890cb 0x16d440d8873052a 0x149436586d3044a))) (q (q (w 0x2e3c2b1851f0a4e 0x1f541f288150642 0x13bc230846310ca 0x115436e44ef8b7a) (w 0xae415d8599052a 0x149c29283e3055e 0x89c62189d7144e 0x1e43f784ef0f56)) (q (w 0x19c436086e70dee 0x1a742de82811246 0x18343268c8080f3 0xabc03244ef9362) (w 0x1154231859916e2 0x1574112822113d6 0x19c436086f70abe 0x1edc3ca813f09de)))) (q (q (q (w 0x24446218ca914ce 0x1f8464a87630fa2 0x1cec3ba87550fbe 0x10c434e85bd00f2) (w 0x16f4484862d0a12 0x17f2032c571008e 0x1e629083e5138a 0x17f611882d11865)) (q (w 0x1e7a432cbc50bbd 0x26ea437c78909de 0x13bc51c49238486 0x1be45c84941941e) (w 0x5a44918941158e 0x283c43581911382 0x1014294808d1252 0x24a4482870310de))) (q (q (w 0x6442b880470bea 0x142c46246f9869e 0x124438987450fee 0x25e45c88b010dce) (w 0x1d0421e486f8dee 0x2e4443789a716ca 0x1bdc248871312f2 0x90c146486f8e4e)) (q (w 0x306c04a87c1118b 0x223464d49418f3e 0x306c39849bf91ae 0x2d94563843d117a) (w 0x21bc38189410a52 0xa0421886f90d82 0x1c4c0328571008e 0xcbc53c46f98922))))) (q (q (q (q (w 0x212c49187b4865f 0x101447e808d02d2 0x27e4435832f0fb6 0x25cc4948a0f120a) (w 0x1ce421e486f8bea 0x14a45b2871f158e 0x1be443786c1153e 0x1c4c0328571008e)) (q (w 0x20c37f46f98922 0x2e0c07e8c9b0336 0x17d44d886330c9a 0x1bfe0b084910e26) (w 0x21be3318bb712ad 0x101440180930035 0x1aa436c8c750336 0x258c2f1886f0c62))) (q (q (w 0x158428b83dd1052 0x124438988651602 0x89c37f86f702c2 0x12dc0ca409396ca) (w 0x1b5449386390806 0x33bc245486f8d96 0x2e0c64c85551052 0x14b4295886f0bbe)) (q (w 0x12443898b650126 0x89c37f86c102c2 0x24e3a287890f62 0x9ba37fc2270dfd) (w 0x1e843c6824304f2 0xcc42fe86ff09de 0x19642488529149a 0x5a44948405011a)))) (q (q (q (w 0x1d9237fca0f11fa 0x241437f886f963a 0x24a37fc5f50c66 0x10f2049ca9f069e) (w 0x1bfc21ec6c1158e 0x24c2948b650e3e 0x11c38986f9123a 0x24e24880650ae2)) (q (w 0x7c13d84270219 0x10143cc808d0df3 0x1df439f892909de 0x1eea37fc7d50322) (w 0x1e6460d8095118a 0x1c9c4d387ef0e06 0x15c402387d50dfe 0x56c43146ff8fe6))) (q (q (w 0x642f08bf50b82 0x25fc1fd835900fe 0xc842fa89b112e6 0x169c17e85608e27) (w 0x89428b899c918b 0x2314298852f052a 0x1c9c649848b0276 0xf9438986c10dee)) (q (w 0x1d6439f81910dfe 0x178a37fc7f316ca 0x1fc041801b0b8a 0x19345c180fd0336) (w 0x5842fa89b10c66 0x145c5b8491d844e 0x169c2b089cf05a6 0x1c9c37b822715de))))))))) (q (q (q (q (q (q (q (q (w 0x34041f986aa9283 0x122a4abc7f3091e 0x155414a897f8276 0xae468645558a2e) (w 0x178c2f988290276 0x1df43ac873f0bc2 0x31cc6368b1a9387 0x66c4e1801b0106)) (q (w 0x249c44d86390ca6 0x12b436586d30daa 0x14c429789570aaa 0x1b043938c931282) (w 0x1d6439f891d0ce2 0x5843f98b650efa 0x265a48ec7ab044e 0x2ef44e68ac9055e))) (q (q (w 0xc840b085f51362 0x14c4297855492af 0x1bdc4a08c93133a 0x89c48e89570d82) (w 0x1fcc5b286ff0f56 0x11c049873f0eb2 0x1e52049c0650ae2 0xb043ba873b09de)) (q (w 0xb063e8819109ba 0x6c2aac2371435 0x20a44b185e30b82 0x2e0c579819b1a6e) (w 0xb043d38161044e 0x18cc3268a0f1932 0x1d543ba873b0bea 0xb063ef87e50a52)))) (q (q (q (w 0x1c9c3ef88df0fc9 0xb0604980650582 0xabc2e080770031 0x2bec2cd89630bc6) (w 0x56c1fb845508c6 0x19344b9886306b2 0xf9424885f51362 0x231424546ff8642)) (q (w 0x231639386f70d82 0x23142fa89610dfd 0x32dc28485150a2e 0x124429482c107ca) (w 0x1dd43aa87df0fca 0x19603280930e76 0x17ac40180990b91 0x2d54202817115e6))) (q (q (w 0x283c64c8b831936 0xcc42fa89b11252 0x16da049c491149a 0x66a160c47305d2) (w 0x17844b1801b02ba 0x25066458560923b 0x3924abc24304d5 0x322c1ad40e58c36)) (q (w 0x25863c4875f0e8a 0xc124a0c3e51281 0x73a4cbc2cd0442 0x111415441cf9796) (w 0x114418c856e9387 0xdea14dc29b07e6 0x28fc12c49c590d6 0x27fe48d898293a3))))) (q (q (q (q (w 0x1ace3d886b30f3d 0x31824e1c9c319fd 0x10941f780a90e46 0x7dc6b58a428e47) (w 0x20442c78bd29473 0xa341f7838d1472 0x6466b83f6851b 0x23144d8897306b2)) (q (w 0xc841f28cb70a2e 0xa3614680649473 0xa34316c62d1211 0x108426e8584851b) (w 0x2a413c8c4c947f 0xebc1934a4f8486 0x29c610681b294af 0xfbc20b83110895))) (q (q (w 0xc445d98452953f 0x2ae61f784170832 0x356c2cd83811395 0x16844c18d3e957f) (w 0x1e3a2d0c5a11a66 0x23ac4b74ac192de 0x8a414f819e91d7 0x20c4537858f08a6)) (q (w 0xd14053805f08ca 0x105c20c8a9f0622 0x13ac689419f87de 0x1c9439486e514be) (w 0x1fda1a2c2970b42 0x1a743f987db192a 0xa4c0d380d08833 0x2240a088530452)))) (q (q (q (w 0x2afc2338831087e 0xa7c10d41a784f6 0x11440db81ab034a 0x2f6c1ba84ed01a2) (w 0x163c1a28d130112 0x297c0d3850911a2 0x168439287290dca 0x15bc0cf846f1ab2)) (q (w 0x1c8c5f7869d07de 0x19413d88e109ba 0x32543da40d1852e 0xecc4e5419f8f76) (w 0x71415541a58b36 0x69e418843f0b26 0x67c114c2d11309 0x69c0d285091a26))) (q (q (w 0x1c9c394865914be 0x2346ac83eb0b42 0xc3c18a81d7082e 0xfbc068856b0632) (w 0xa5c3918bef0a96 0x9ec47084dd0832 0x346146869d00ca 0x67e34e819f0f79)) (q (w 0xa4e3de8c430f41 0x1ec43fb89791885 0x26d43d643458fe6 0x1d3425847238fde) (w 0x12b43828231160a 0x19342fa850b139e 0x329c3948a5f0e4e 0x311439685dd05a2)))))) (q (q (q (q (q (w 0x1a742d087250e46 0x1eaa391c2970526 0x293c39149b5921e 0x1fdc4bc81cc8e47) (w 0x7363f987c10f62 0x1940688a4f0e46 0x2a2a068c28d0d3a 0xb843b74723862a)) (q (w 0x3564391476f8486 0xfbc35582770ede 0x1c8c3554a4f80ca 0x1644409472387de) (w 0xa6c10d48138a12 0x204c2cd82bd045a 0x355c2cf87250dca 0x162c20d81a704c6))) (q (q (w 0x1a7427183150b0a 0xb841f786ab0486 0x69e14b80651ab2 0x213c25d835d1919) (w 0x1eaa116c2970fde 0xa5c11685331886 0x5a410782a5055e 0xb84121869d12ae)) (q (w 0x98e187836e845b 0x24241d5830f06d5 0x69c11682630afe 0x11ac01083ef0d56) (w 0x10541a280651ab2 0x1aac527872303ae 0xa342a5806507de 0x12e43b341a781a2)))) (q (q (q (w 0x8b634e84dd03af 0x1cfc3be8c810f31 0x75c1a789030537 0x193450782970d3a) (w 0x168439389b10c1a 0x234c64041d78322 0x1b6436f888d11b6 0x1fdc4bc8c950972)) (q (w 0x1fcc3a287890f3e 0x75e34e819103ae 0x24041a2c9b50fdd 0x1c9c3948a0f14be) (w 0x75c0e682970b42 0x11bc056841b0652 0xfbc06881a71572 0x346146869d00ca))) (q (q (w 0x112c1ea846507d9 0x2ac02f8319034f 0xfbc3558421083e 0xc546ac82770ede) (w 0xfbc35582770ede 0x213c572848a839b 0x311458381d483af 0x1a7425e81d7158e)) (q (w 0xc6634e876683ab 0x142c64a89cf0f49 0xc841b28c3c86bb 0x1f5c3cd87ad15ca) (w 0x325462187a486cb 0xc6434e829706ca 0x10942a581cd052e 0x19406884210832))))) (q (q (q (q (w 0x1b140ea41cd851a 0x1c9439585f5141e 0xc6421285a10e4e 0x194210819f052e) (w 0x3442108419039a 0x1c9a068c28d00ca 0xc5428341cd89de 0x106c10882190622)) (q (w 0x76a0eac0a902fe 0x283c13284b90652 0x12442cf87270bea 0x1942132cd650a52) (w 0xf944a7848b0d8a 0x1f6c11982b1027e 0x75413287cf0f3e 0x1f41f78d590b16))) (q (q (w 0x75613b806501a2 0xbd4108821908f9 0x358c13782710ad6 0x11ac13b81d5081e) (w 0x194068807d08de 0x1e8c637879083ab 0x2382132c8b30f86 0x754271826504f2)) (q (w 0x2f7a0eac0d100ca 0xcec20d426584ee 0xa3621083ef0152 0x14a445988650f45) (w 0x31943d842f59aca 0x142417a87cf0fe6 0xa34250838d1a5e 0x994068807d08d6)))) (q (q (q (w 0x75603281d50842 0x1cac362886903ad 0x106414b83191732 0x106c054828d8046) (w 0x1c9c50784b90652 0x106414b83191732 0x75403283ef0d3a 0x109414642f584ee)) (q (w 0x9dc0ea806505ea 0xa342108264851b 0x30f43d1428d80ca 0xa3465c42f58f86) (w 0x28e20eac0d103aa 0x1db43e1828d8922 0x1ed21b2c5290e6e 0xa362948735051a))) (q (q (w 0x4f403689930381 0x25ec0d78a2b1412 0xac438d828b051a 0x122a0d7c2cb0a52) (w 0x2e440d7428d95a2 0x283c3228a5f0bba 0x1ca4396864d0cb2 0xd944d587270e4a)) (q (w 0x33920d7c8430a52 0x1774245835907be 0xf9432689730d8a 0x1c9c395872d0642) (w 0x6bc6688d110faa 0xcb448f41af9086 0x2c2c583896115a2 0x19c436086f712f6))))))) (q (q (q (q (q (q (w 0x32dc28485150dfe 0xf943c4875f0e8a 0x1f6c1908d7b02c6 0x322a196c2b10922) (w 0x2c2c18083df160e 0xd9615886710d82 0x25cc46084b714f1 0xcb429583650cb2)) (q (w 0x1d7c3c487c10fb6 0x1f3c56587f30e8a 0xa341ac41af835e 0x25cc28a85170d8a) (w 0x24c44628cb70e56 0x1ecc19083e50922 0x6ba196c5290f86 0x2d40c8843109ce))) (q (q (w 0x1964114819e835f 0x106c04685a10e4e 0x1c9c507822d0652 0x6bc20c85a1052e) (w 0xfbc212827b11c2 0x6be06881d500ca 0x8a66b289f70659 0x1f3c116cacb1ae5)) (q (w 0x6440ea8229065b 0x360a0d7c0d1035e 0xb4412d422989ba 0xca420d808d1582) (w 0x283c4218d651206 0x334c393860d0cb2 0x6bc2108229065a 0x754068806507de)))) (q (q (q (w 0x7540688886835f 0x6bc0688cf7035e 0xdbc1d383e881a3 0x64c56841af86e2) (w 0x218c0ec83590916 0x12441f28c3b0642 0x338c22941939602 0x35e415541d587de)) (q (w 0xdbe12289c883b3 0x20aa1b8c42117bd 0xe9e3a0875b0f02 0x7521d5cd310909) (w 0xb9438e885d079a 0x281431685b70582 0x11b403e846d0b7a 0x28aa032c06501a2))) (q (q (w 0x714581407d8c92 0x75624886ce81a3 0xeca1efc2311565 0x125c27643b38702) (w 0x106613b876e881f 0xf4426844b780be 0x1aac0c5454b899e 0x18b641884430b43)) (q (w 0x1b3e1e683c90999 0x1bfe268866b0999 0x112c226831101d6 0x1364391c3f30e37) (w 0x1dbe4088a428ecf 0x142c409ca790fad 0x1c9a434c64f1276 0x1f5c57289310e26))))) (q (q (q (q (w 0x142c389c75b0fee 0x24c2434c86910ea 0x21a46a1487190e2 0x221e2498cb690d3) (w 0x1c4a470c7b50f7a 0x16e43e847138e82 0x23843898493102a 0xca4267851f10d2)) (q (w 0x6441b0831b030a 0x1542389c06509b2 0xc4422284cd10a6 0x1dbc38989099062) (w 0x110c355856f045e 0x119c2328831064e 0x1c4e03284d90ece 0x1c4a40ac5231029))) (q (q (w 0x2a42389c065093e 0x146c2cd491f84ee 0x24c62b78a2110aa 0xe142cd8d41089d) (w 0x24c42b686af0a32 0x1abe24985b8889f 0x1e3c0e6c1cd134d 0x1f043b487350f7a)) (q (w 0x1d9e3b380649263 0x119c40881c91385 0x258623289cb1062 0x2424268818506c1) (w 0x13643b38961067a 0x19424f871300ca 0x23845ca88be8e27 0xb5a3b3cd5705ae)))) (q (q (q (w 0x1d9c6ab82d78a46 0x166c06685090ecf 0x3a4644857f0112 0x1c6c11788550afa) (w 0x1aac2b782f3089a 0x1c4c1f9802500ca 0x135c39140cd889e 0x28f2066c065019a)) (q (w 0x238443887f70926 0x1b4453c42f39222 0x2fda227c7d70642 0x113c29186d18926) (w 0x8240f8850905e6 0xbca104c1c508aa 0x147c10681f10a12 0xca40e28209099e))) (q (q (w 0x272c484895f06c2 0x1c4c0b286ab08ca 0x19441884430ade 0x33620b2c0cd12c2) (w 0x111442981f18aa2 0x20c422189610636 0x355c62188688413 0x3246ab876705ae)) (q (w 0x86c0f585970afa 0x1340e28c890282 0x130c188836108a6 0x5941048329098e) (w 0x2243558025064e 0x119c23287131396 0x20c4221856f045e 0x226066896100ca)))))) (q (q (q (q (q (w 0x22426b833d12bd 0x20c422186ab0ade 0x127c3898065019a 0x85c2a8408980ca) (w 0x1ec2066c4d1099a 0x20b422541659886 0x716028804f07e6 0x20b40d3420d8112)) (q (w 0xc9c2218cb1068e 0x14402784651062 0x22410681a780ca 0xbce2e1893085af) (w 0x1e7c1fb80951815 0xc7417987e50f82 0x32241178a451016 0x64448f856f08a6))) (q (q (w 0x20c431681410886 0x5a4367834f08ce 0x18c29f851f0a96 0x14402782d709ae) (w 0x83422a80650112 0x338a044c065093e 0x127c106c6ab0692 0x33216bc3ef089a)) (q (w 0x8341a482f10412 0x127c1f789610d56 0x108424f81a68413 0xfbc104834b082e) (w 0x226032808905ae 0x20220d3c49f00c9 0xc4437f4209868e 0x1dbc18880cc841b)))) (q (q (q (w 0x1c6c14f846708a6 0x135216bc3f30ade 0xc440f88219042a 0x113422984670ede) (w 0xb5c2b786ab053e 0x8642a841f187e6 0x2240f8806485af 0x133a0f8c065093e)) (q (w 0xbc637f804b10ba 0x15ba179cacf0f61 0x2240f883f3070e 0x2e4c3d24089834e) (w 0x7c629187d6834f 0x16821b0c6d10fed 0xf4c26684d907e6 0x1940288d3d079e))) (q (q (w 0x73c15643878112 0x12041a486fe839f 0x11161c084508887 0xc6c227c3af18a9) (w 0x19421f8447157e 0x20c422289ca8987 0x354c26188530552 0x17c24083491666)) (q (w 0x110e03280890886 0x25cc3728c171025 0x11166a687270e4a 0x11143f2883b0fb5) (w 0x11944e58bf9036e 0xcf41888b5708aa 0x11bc03280cd0652 0x1aac04483870886))))) (q (q (q (q (w 0x11be4b088b8819b 0x2fe40db844506c1 0x2d5c22a84651396 0x136426b83290622) (w 0x11bc2a880cd19b2 0x110c02680eb026a 0x1941c380890d56 0xf4c266408987e6)) (q (w 0x100c3db40cd879e 0xe1e2858be686c3 0x110e39386591309 0x11163c988150f35) (w 0x106c2c580c10041 0x15a41a1842104c6 0x19424f80888183 0x151c1a384cc8113))) (q (q (w 0xd1e1d483e884c7 0x3a452881410191 0x2242a38a048283 0xb9c47243e980ca) (w 0x11bc1f4805e88df 0x1bba1f4c0650112 0x2862261c549067a 0x1942de805f05ce)) (q (w 0xfa604483e908e2 0x275a2d0c5bd1431 0x170e2858b8f1786 0x133a316c1610f49) (w 0x16f416046d1893e 0x10ea1f4c08907d2 0x832227c065089e 0x1bc44c4420d8d9e)))) (q (q (q (w 0x328a367c18704ee 0x34843e446f18a82 0x4b442684528e27 0x29c22d8c2ef0b62) (w 0x2dca38dc05f0cd6 0x1c8e689855d14b6 0x16d23b3c2eb1431 0x151c6c6476f8b7a)) (q (w 0x205618886ee9013 0x20b62dd812d08a6 0x98a426cb9f0d69 0xa341ab4263893e) (w 0x17d44b986c50a26 0xf944ce86f70dfa 0x86a146c7d90fea 0xc6c22884c70546))) (q (q (w 0x82402f421b893e 0x142c43e4209893e 0x15240c286d08547 0x127c1888c1486af) (w 0x1b4609682ed08a6 0x1c5446b8a5f0e45 0x310c3d746fd8e1e 0x1bf42bb87238fea)) (q (w 0x1fd403c87f08dfb 0x1fd428587d90fc6 0x166446881ee80f3 0x55c2b941ef8b2a) (w 0x215609d8c8a82af 0x158c245839f0a4a 0x142c4718b4f0546 0x1d643ea87ef07ca)))))))) (q (q (q (q (q (q (w 0x1c3c46b869d0e7e 0x27e438b86c514be 0xe7e2b987151276 0x1f5a42ec025018d) (w 0x15ba434c7e114ba 0x841b64871893e 0x31e435d44e189c2 0x22e619e831a8d77)) (q (w 0x24261cd83950909 0x22e2261c4db0985 0xef438048b9893e 0x47c0df84f0923f) (w 0x34461b49318a42 0x25861738d7081a3 0x16ea4dac2eb1841 0x29d43c949c385d2))) (q (q (w 0xd842b183e50fa2 0x1c543868a5f124e 0x6ac146810d0ae6 0x86c194821d0352) (w 0x1aac438831b0166 0xe3c1d78191093e 0xec27284df074a 0x11b421482e708e6)) (q (w 0x111c10d41a98a12 0x214c0f58961064e 0x23440d484df0072 0xb9c2da859107e6) (w 0x10ec1d98cae8073 0x26da01cc3eb0072 0x1c3c46b8b8f0c5a 0x31bc3ce41a98ae6)))) (q (q (q (w 0x355c0d487d90f5e 0x62422880b30282 0x10a424f84cf041a 0xfcc01c8357004a) (w 0xc6a01cc46d08e6 0x15bc14c859b14ae 0x11b4238834d088e 0xe0428e8cae8167)) (q (w 0x2cc22882e710a6 0x1f444e289308167 0x1424256895902b6 0x1a4431d82810b36) (w 0x2414289862b12c6 0x164418783b28283 0xe7c58381411396 0x249c36289f91a96))) (q (q (w 0x1c5c46b86e51276 0x15cc38787150e1a 0xfac218848f00f2 0x11b401c82e70b6a) (w 0x20c421f88528283 0xfcc0a080b28353 0xe617381a90072 0x2ce278891f0e09)) (q (w 0x1a440df81418a16 0x144c58389630c76 0x12ec25c8c49120a 0x211c36289f910d2) (w 0x235c46d86e51276 0xe3c38787150e2e 0x1e434e85730632 0x10c42cc82af1396))))) (q (q (q (q (w 0x16ac2a481a90502 0x11b417380390a3e 0x1aec68d403983e6 0x15ac26a831108a2) (w 0x6a40c482448353 0x21c423983f30a92 0x1fd20d4c3f30072 0x20ca0d5c7d9119e)) (q (w 0x1c3c4468b41185a 0x124c2b987151276 0x2b1c2428ae50a16 0x15cc68187170d8a) (w 0x6a410dc4550356 0x1f5424b8d768353 0x1e646628404848b 0x281c09b80150fbe))) (q (q (w 0x1d41fa848b06b2 0x2e9c5d488e307ca 0x352c1588233048a 0x1c5c49d89270d8a) (w 0x31f42b987150e1a 0x10a401c81a9008e 0x272c154403988da 0x13542238381041e)) (q (w 0xfcc2b5833d1172 0x6a41f988708353 0x15241738d03063a 0x6a443842458072) (w 0xb9c1f98549063a 0x33a42f341a990fe 0x3f40ca83f502d2 0x30c2146c161044e)))) (q (q (q (w 0xa343d6829989b6 0x1d6c3f084030652 0xe412284610352 0x236c44688d70a92) (w 0x249c38a86350e1e 0x1c5c3628ac70e1a 0x318a0d4c46d0ae6 0x6540b484030652)) (q (w 0x1b2c36a89270c72 0x91652d8161044e 0x1f8c12284c30f5d 0xe423681a90fea) (w 0x35dc3bf41a98a92 0x9163868493136e 0xca42018d770f89 0x61426784d3091e))) (q (q (w 0x1c34493824509b6 0x20945d3428d8ae6 0x56c0b18aa512c6 0x25d45aa82b10466) (w 0xa343a0875b0f96 0x15cc38788db111a 0x1c5c3628ac70a92 0x6a401c846d0ae6)) (q (w 0x1ebc1948298851b 0x15242498b930b72 0x1fd43e682330fc6 0xe423681a9051a) (w 0x6fc29280b28353 0x26431d86911636 0x2f345aa84b112c6 0x22345c68403080a)))))) (q (q (q (w 0xa0438689270dca 0x327c31585130ab2 0x15cc38788d70a16 0xcca146c9b702b6) (w 0x2c1c1ee89630cf6 0x1f7c3b18a2f0546 0x144c3158c9f051a 0x211c38788d70a16)) (q (w 0x15cc38b86c50e2a 0x1c5c3628ac7064f 0x2edc2e0434d8ae6 0x258c1d380990703) (w 0x101464c8331154a 0x1f843f78b550806 0x235c1a687410eb6 0x1c34493870f111a))) (q (q (w 0x15cc38b86c5158e 0x209a1d2c1f3069b 0x1f24314809b02fa 0x2d546bb8afb0962) (w 0x249c5c68405185a 0x8cc576417d82b6 0x5f43aa87c5179a 0x156452d8513193e)) (w 0x235c386850b136e 0x211c38788db111a 0x2b1c34e85730e2a 0x5f62b987170d8a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2150128559605563366727380833026052),(11,140753260478620),(12,145138219417609),(13,145140366901257),(14,145140367032329),(16,11275534473),(17,13423018121),(18,13423149193),(22,15089778950057228369924),(23,1148520721666203814),(24,25703448656),(25,193141617416390632146481496068),(28,77078171639458092874793135),(29,13691617436),(34,14942214005766452543494),(35,1035948325181276280),(36,2793753),(37,113262516822174),(41,140202699612334),(42,9150409311109021220904),(47,13825851550),(48,529895767727392498004994080920),(49,71939646596776409353797790),(50,16711991515),(57,15384809751750262292499),(59,169328817414163),(60,9150639029330942427256),(62,226503422304292),(64,1261025489796145174),(68,139654688628923),(71,16624574878776999966588936),(72,11437553313092523515929),(73,8539208913156592195588812284411908),(75,7890624882220939580216320238682118),(79,10256632915856673923090),(80,10256777031044749778962),(81,10256777044239291965458),(88,1004420376862851223),(89,7343113789570314772575345825079338),(91,1724912746170343449),(93,83570937184261),(96,75264192600717190279798952),(101,65289373781066162262687892),(102,1044962122311393487),(103,7969853728537095381128),(104,631416523536086336234990223535),(106,195720317820963),(108,1845887458651552692312483112730628),(114,14757800614821955338267),(118,1612347497383387183),(124,175926021586973),(125,186938452066333),(126,881516078029394644726121103366),(127,8120729629),(129,129660688624812113319378964),(130,14500672089999544549380),(131,8117553796212875280533),(134,972878684850667656),(137,995399983804268701),(143,233653469503535),(145,15495544262687186960406),(146,963872585039921214),(156,169328817659929),(160,896376195015907564460742074410),(161,10805821592),(168,11364338347281775820850),(169,126034132481866612198375459),(171,66527702081604),(172,109420922243152778864836686),(178,1144006672785457259),(184,1612358492499599401),(187,3991973603156778133476330016831340786514706436),(190,70730646913602296073773102),(191,7010587002960048496790),(192,140204444549336),(193,5172631010476250655314609458978974),(199,484618588932474419582189062051937166344196),(201,911231476299970653371658477607),(203,983013855503596981728575774744),(204,25636626463),(206,102266125508775),(207,1053968770065154102),(210,8707854109071696756923),(211,900812291632070706),(212,77078171639462491189895343),(213,1117021363871088732),(214,105014568673383),(215,8560262140983932141704),(218,1148521271623344298),(220,7017978669840536462358482102829060),(224,435579043755315770397467999636953747382290),(226,122060556427471),(227,77682892808186039157612719),(230,38387342700277415222050820),(231,8633932013241554550938),(234,187473981136964),(235,1585395725117882474),(236,846779546229661850),(237,129207314727108),(239,175929175818285),(240,126941195826498353548836900),(241,199018786119754),(242,1531323939065397302),(244,107603548566656448660209682),(246,2089303612203420357026451332136964),(247,140753193631930),(248,1053952272491208776),(251,129758144463067),(253,1333126515751460900),(256,28790415430),(257,136355146301539),(259,128452426897000134244384806),(260,8523382165834082664606),(261,93089834031252085212839942),(262,1044962122311229598),(269,136355147129032),(271,20737351750),(273,118478825963314075041660934),(276,1121514518205505689),(277,11879694508),(278,9371783759040902840379),(290,1697959325375340651),(299,886468435344656942433586110519),(304,1058470172212977850),(305,140203303690447),(306,1121515067961434281),(307,199018987479114),(321,25704325207),(326,56521746660984395619745808),(329,1053942379638014006),(330,569483248557709473859642834972),(331,128658296529007),(332,8781690621113876734121),(333,841892324333381506139230371880),(336,1720503712999268458),(337,66527836332112),(346,8539149485081870257427216123166724),(347,20670013469),(352,1153061707037761695),(359,3800421122589392420868),(363,1144045712696787135),(364,107598382906308073802039302),(365,1153051812507123899),(366,213310087798793),(367,122106156644342787438133278),(376,8560329705973794463902),(377,11807060213846898098236),(378,13577704460441560662074),(379,837769594772381754),(380,8486186877131021803575),(388,9408879933363896836265),(396,1053968770064564326),(399,175925887369241),(403,4665484103698445001249919234064400),(406,1144016572148547710),(407,180326819881033),(409,1468220762757857351),(410,1468229558850879559),(411,1468229559387799623),(416,9408879922918737649830),(418,13577857607018147070054),(419,14832771278),(422,579425459516234513034835984430),(424,1585317651268821061),(425,31133455808772301266649138),(427,1148545463831879849),(429,13577947662515201490992),(430,111228554858840585612877922),(432,1540348732519268406),(434,1039893209746705806559329435652),(439,1017933926738903222),(440,1121514518205628585),(441,7382851657),(443,145655974592827369775372087065332959723524),(448,1878214900833107972),(451,58828033327145),(452,113813077983403),(459,22817677389),(463,8634112172071532306534),(464,1712331),(465,17181548747),(466,579425459516234542723730456648),(467,579387977797812130688010534940),(469,1585406720233947228),(477,1720568580225490976),(479,8458710629300250961646061441122310),(481,195720318345284),(493,2555858464789129534723152861593606),(495,25703497783),(500,16711901371),(502,14027423944),(511,900822190257070152),(517,103375185313601849047711766),(518,27985150020),(519,13355938164705535516714),(520,2089303612203088261587729672962052),(521,122609707712663),(524,1121499123834806441),(542,1039908020453239810199916691460),(544,1148548761762848927),(545,210560637919254),(546,8633977029992951595032),(548,8120975379),(551,136904835817669),(558,22817759309),(567,1148544913472184495),(572,139652943790294),(574,1071985919098839210),(593,8120827936),(600,2545817330752501710854),(603,9187406393047214530718),(606,196819494387719),(608,22971103372340579086237702),(624,614087780394927324580592025752),(628,127254827598955583088844850),(631,15532482791228523544580),(633,1148538315932745878),(636,1148548761762848943),(648,118780983649254736360767492),(649,23891632173),(665,69826169856038),(666,13209309965288223506479),(667,69825901289551),(668,6715299424062457430066),(669,8458611582006521679414336656990212),(677,1044962122311262374),(678,140743327277081),(682,169327206801427),(684,23891632196),(691,28991832114),(700,66527030632503),(710,9445854489604351402137),(720,1148554809680838831),(722,210015244632123),(726,113812272791734),(728,631421661433885679514117652654),(732,53881908805682),(736,1751918947952803844),(737,58829241393193),(738,7971749568270409602663292363390980),(739,69826169569321),(740,1787947744971767812),(741,23019380846),(742,1805962143481249796),(743,1823976541990731780),(744,14794631044877875544068),(745,15089787958356128956422),(746,140203706269759),(747,500948815418089239960512506049772910592004),(748,1582161660512826952449269436645382),(749,855786745819873430),(750,3547457),(751,195720318345257),(754,3252489),(756,495455339551580233),(757,14610163604140780027908),(758,14794640053176776130566),(759,14942204997467551956996),(760,8560081976655388672039),(761,14351918195407746891782),(762,3449189),(763,14610172612439680614406),(764,28454961202),(765,28253634610),(766,767561211552129670150147407876),(767,28723396658),(768,3186967),(770,3252503),(771,1256522988942049284),(774,3449113),(776,2302073),(777,3547417),(778,3186971),(779,3219739),(782,3514711),(783,47832917008409),(784,3514715),(785,229263879749682),(786,3383643),(787,59380204978212),(789,23891632205),(793,3449129),(794,3481897),(796,3547433),(797,3186987),(798,3219755),(800,1153058409308414153),(802,3416379),(803,3416411),(805,196266852499492),(806,3449141),(809,3547445),(810,59380205125682),(812,3449143),(815,231454446207017),(816,99436436329816806195019802),(817,27985199154),(819,3219787),(820,215506963595273),(821,131405465313438),(825,1148547112294113455),(827,59380205166617),(828,1274576973897236555),(829,3187015),(831,3252551),(832,3318087),(836,175925887311897),(837,999919527893983386),(838,8670969634171114709166),(840,3187019),(841,279256165937184806),(843,463903750927867945),(846,15705358435),(847,122060556427418),(849,53882244333604),(851,8191322758108935610527),(853,124258908332215),(855,58829711130674),(857,9371702677753190645810),(858,20670013481),(860,1121523314298650777),(866,3514721),(867,74962182506741867878875302),(870,66527836299334),(871,75264192600716638376313001),(872,42373970151125264159823813636403822751),(875,1121515067961319577),(877,69826169520169),(878,23623073823),(881,562164749229097570219611947317471586861060),(882,3416427),(884,139651399532613),(887,130857454854342),(888,8671014676765800259753),(892,1121506819476496534),(893,14832697541),(894,9150639012835180265580),(895,8560329705973794521246),(896,1486237360290619461),(897,136902687924377),(898,195720318378052),(899,210019204644991),(900,1630362445917511754),(901,6107562057),(904,1153061706769293471),(905,1387235141550932070),(909,72241877939066984071413896),(910,1076488969238724799),(911,6912925769),(912,169328817692708),(913,1117021361723605102),(919,1153061708111470767),(931,1396185707433091094),(932,1153061708111732943),(947,1153061707843035311),(949,65289410679062857648423062),(951,140204444598462),(953,58830784872498),(955,1477307135037325382),(957,981897980142665818),(959,102265856147493),(961,28253544518),(963,70730646913600100204798038),(965,572017632392757298),(1021,8560329690579088072873),(1022,7969961829224420925593),(1023,139654017630367),(1024,8120975410),(1025,14462598659850004201478),(1026,193132550029958606017521565700),(1027,255039224175588326885526994948),(1028,9408879931165477650614),(1029,1017933926202155204),(1030,9187519002281500098761),(1031,9408897944465281007823),(1032,15906726044),(1033,1477309334060613702),(1034,130857454854347),(1035,59380205166642),(1036,8120885318),(1037,3383607),(1038,12628761323979081256974991411682344964),(1039,6490571638195020065915256388501508),(1040,188180185409898270404082974724),(1041,129758144454826),(1043,196819762864166),(1044,14499483139698522718212),(1045,1582216129875072045039775274549252),(1046,631421359682140714410092150943),(1047,130307900022971),(1048,14832853164),(1049,66527702040612),(1050,1769933346462285828),(1051,129208120131762),(1052,792376537183740426608500523067),(1053,50583373946950),(1054,11437445230550093021225),(1055,767593554413274295213503209522),(1056,3481957),(1057,12483739699),(1058,1148548761293119647),(1059,3481959),(1060,2941239),(1061,255041945107304749733985255428),(1062,7181131817),(1063,128653061865505),(1064,65289927183393321821347976),(1066,193141617527021554244058660868),(1067,195720318345252),(1068,1616818657256849444),(1069,1630363545428901930),(1070,60453080139243292447654036),(1071,199018987479082),(1072,1342104578082299938),(1073,195719647010852),(1074,60480388128809),(1075,4026941469),(1077,188023401275471),(1078,8523413693780588830886),(1079,19865600017),(1081,3514697),(1082,20669939717),(1083,53882244374569),(1084,195719982514212),(1085,9150562459340311437449),(1086,66527836340304),(1087,8121049156),(1088,544996034964373574),(1089,3383679),(1090,25301082174),(1091,60480388161609),(1092,3547447),(1093,2924853),(1094,3416405),(1095,1396148323769270310),(1096,50581561819161),(1097,4899282964),(1098,50580890615833),(1099,2924885),(1100,117658147291287),(1101,3514709),(1102,3137657),(1103,1261110160446144534),(1104,8120926276),(1105,9150639002939575582780),(1106,986406529182982294),(1107,4058747620857481674793),(1108,990912328639176863),(1109,2785285),(1110,1058466323385409690),(1111,20737441842),(1112,69826236997680),(1113,17047027771),(1114,25636626511),(1115,227057674674255),(1117,8523309097),(1118,8053252101),(1119,25636626487),(1120,170428463505446),(1121,170432825581606),(1122,230905965559888),(1123,231464245330046),(1124,66524480495647),(1125,59156893049617442089428681570526478340),(1126,8560293671679284551816),(1127,7181402185),(1128,15906717853),(1129,3514649),(1130,2548009),(1131,3416421),(1132,762599174271021207958375759878),(1133,3416373),(1134,1445781935498248251),(1135,25636626535),(1136,8633977046484485242934),(1138,1148544913472209071),(1139,414375150746861588),(1140,9187550532427431878822),(1141,20736843798),(1142,202317522370607),(1143,3137889),(1144,69825901330505),(1145,8781695141208057897161),(1146,1153061707843354831),(1147,1153061707843297487),(1148,1148521271623344282),(1149,8781695141208057634985),(1150,196821105041446),(1151,196819494158374),(1152,196819964190790),(1153,196821105041478),(1154,23891599365),(1155,105015844110507),(1156,23622950981),(1157,66527366266918),(1158,6287802019077125154196576016580612),(1159,202317522362409),(1160,1053959971824058454),(1161,56631023444018),(1162,1245189),(1163,2892117),(1164,71939794188723605458084010),(1165,25703407638),(1166,64473561576999749137483089975401644036),(1168,1071985919501590726),(1169,9187320822454331687062),(1170,22884876361),(1171,3383639),(1172,3449175),(1173,69824827408446),(1174,59380540866633),(1175,13758865594),(1177,15839232093),(1178,991237),(1179,210015244214327),(1180,1396207697866973234),(1181,3481929),(1182,8120729620),(1183,25637544063),(1184,61146719064304150249773517953772339204),(1185,8191340772507713487006),(1186,8191340775256492556446),(1187,69825901084710),(1188,70126220762173494508462216),(1189,23958618180),(1190,3209999194948445978628),(1191,169328817618969),(1192,28790456340),(1193,188023401275465),(1194,8560329705973257519272),(1195,855786745887121574),(1197,22817767449),(1198,212949263467218813432180555780),(1199,8560329690579020964008),(1200,9408686257138100986029),(1201,14315015698961427202052),(1202,27716763698),(1203,25300844594),(1204,28186763326),(1205,8781690634857973596329),(1206,1004406083547447455),(1207,18790686742),(1208,1076469725167837367),(1209,3449161),(1210,20670013476),(1211,153933305790472),(1212,139653681111143),(1213,175925820317728),(1214,175926021677081),(1215,23622975519),(1216,175925551824927),(1217,210015244607591),(1218,170428463505430),(1219,170430141227039),(1220,8523251547150365376681),(1221,9408825884121323061434),(1222,175924880646176),(1223,170427993604118),(1224,1441321209710395437),(1225,175926021562405),(1226,77077839544019371282784442),(1227,175925551816736),(1228,1396148323769270294),(1229,140202699579566),(1230,202317387866160),(1231,122060488933532),(1232,34088887402521),(1233,963836847623684155),(1234,67103316034430050258829470),(1235,25636626539),(1236,17180762173),(1237,25636626491),(1238,1071985919098437788),(1239,75264155603631956639121576),(1240,3449173),(1241,7932955736241568293017),(1242,9408663734191960432790),(1243,8121049124),(1244,66527030747172),(1245,9187302805307043135638),(1246,8560226109437798056007),(1247,1878217105560698884),(1248,196819964190758),(1249,1148548761762881695),(1251,23623073865),(1252,124259512541362),(1253,13691756731),(1254,22817767497),(1255,202317522370601),(1256,108210298332287599078989862),(1257,139650191056955),(1258,8120885270),(1259,202317387923497),(1260,188022327271449),(1261,8120926228),(1262,172627486793754),(1263,66526292525078),(1264,23690469431),(1265,28790415382),(1266,1071986469458731210),(1267,14315164335341316472836),(1268,10134429783),(1269,23623073817),(1270,9150553435095270621276),(1271,753689),(1272,20669980701),(1273,50583373799449),(1274,162730472685576),(1277,56631023558729),(1278,27985149977),(1279,572015983461064726),(1280,1148548761561784510),(1281,27716763703),(1282,140204444598494),(1284,1612349146650828835),(1285,25703448644),(1286,441392899683663913),(1287,3449191),(1288,3137895),(1289,3137847),(1290,69822679760934),(1291,13208364209366475661353),(1292,1153061707843092655),(1293,169328146415641),(1294,66527634972722),(1295,1121523864994128056),(1296,8670969634171383144620),(1297,1121518367436062921),(1298,753737),(1299,111232982473814757773639728),(1300,65289669010057028514939032),(1301,169328817659940),(1302,279256165601640489),(1303,196819762864198),(1304,20737482802),(1305,169328817618985),(1306,9187446923243293974664),(1307,175926021529625),(1309,9445854480257496055977),(1311,1153058408234557609),(1312,1148547113099706558),(1314,9187383865151929393302),(1315,170434436251703),(1316,1044962122310475847),(1317,193520221102105),(1318,495452590436966470),(1321,28186476617),(1322,51509674140279809373858833862454460420),(1323,15906439365),(1324,69824827482185),(1325,23891632169),(1327,3481969),(1328,194071184875561),(1329,22952861783),(1330,27717001295),(1331,1153058407294771353),(1332,69826371182662),(1333,69825901289545),(1334,8523669554),(1337,1058450378587521197),(1338,5838921753),(1339,136901614297225),(1340,22012305478),(1341,1153061708111864030),(1342,1071985919434211494),(1343,1396176911071592495),(1344,7379535368840882700360),(1345,8781713157805590569165),(1346,279256165601640484),(1347,13208364209366475874383),(1348,8154316667875466035357),(1350,1062978720179642575),(1351,8523224525002509721750),(1352,8523251548799699968169),(1353,59380809146418),(1354,1396149973305188390),(1355,1769972932907991115),(1356,262466865186225998014206574598),(1357,126458199302230),(1358,25300885554),(1360,128655344074879),(1361,77077839584549566758051999),(1362,2785357),(1363,8781708649257691111597),(1364,12544231877068374728708),(1365,30830375736082308503060484),(1366,6912696361),(1367,17181671533),(1368,1153045763515326662),(1370,3652793136153727483908),(1371,1153058409375260825),(1372,8191340775807120752792),(1373,140203773452446),(1374,206724830806106),(1376,1261107961422856214),(1377,1153058407294886041),(1378,567647814387152177130372270150166603939844),(1379,2883601),(1380,195720318099492),(1381,1144016572148334655),(1382,180333329301511),(1384,342297763620593673),(1385,1153058408234410137),(1387,8120655913),(1388,118780983649272328546811908),(1389,4161232921),(1390,1058467972921155770),(1391,22817759257),(1392,121510666272957),(1393,8781690628810659405990),(1394,128656283091025),(1395,202317522141225),(1396,169328146489385),(1397,8560118008201522495624),(1400,8191327264458147291289),(1401,1612349146650714147),(1402,200560190634605772989733584900),(1403,22817759305),(1404,2695449),(1405,1769965783800217604),(1406,210018935758907),(1407,195720318058537),(1408,24696963149),(1410,20669939741),(1411,2883613),(1412,900767758927708167),(1413,21475319839),(1414,176475643199508),(1416,1153058409308299417),(1417,128657222557782),(1418,131407411994782),(1419,8120926227),(1420,2454364694592251032806104697454596),(1423,8523364151435908800665),(1424,196825936937063),(1425,50581561819156),(1426,23623065680),(1427,27918327870),(1429,12212095882857438904326),(1430,188023938146383),(1431,8670965130570480697518),(1432,22817767443),(1434,188022327042067),(1435,193519348686880),(1436,188022326992915),(1437,25234964487),(1438,10920936397035444445192),(1439,1270064574820999191),(1440,22013345799),(1441,1071983720075550886),(1442,19864559623),(1443,8781690634857772146863),(1444,8228238769203099287711),(1445,190221618995229),(1446,3959873561),(1448,175930383753241),(1449,22817767453),(1450,2785309),(1451,990912328639266975),(1452,12064512921968861904900),(1453,23624130633),(1454,28253675570),(1455,127252061132348256254877746),(1456,175926021677097),(1457,9482693929058885583050),(1458,29),(1459,230905965142041),(1461,1053964920902049951),(1462,22952468567),(1463,9408807852129016660127),(1464,24482445145825900224364548),(1466,10256777031044749778965),(1467,23622557717),(1468,3210012724991399182355),(1469,202317522116677),(1470,9777116656828877504516),(1471,1148544913002389679),(1472,9408915964910835785879),(1473,23891386409),(1474,188180185409898272053350416388),(1475,229255355883570),(1476,213310087823369),(1477,210015244607550),(1478,22951944199),(1479,23891632201),(1480,24696963089),(1481,7181058089),(1483,8523702340),(1484,210022426263679),(1485,1071986469458690247),(1486,7010591510957521100953),(1488,175926021685295),(1489,53882244333618),(1490,1062180362358285082164988190740),(1491,66524480421908),(1492,66524480421913),(1493,180333329285137),(1494,169328817373203),(1495,9187518980837935972488),(1496,9408663729243554046105),(1497,100065961246871),(1498,1148544913002586302),(1499,3416099),(1500,3448867),(1501,745497),(1503,1603450799382822948),(1504,231454445895716),(1505,3023205),(1507,1040442027123564713),(1508,1342104577746755623),(1510,310768716663095302),(1511,20871659570),(1512,1144050657008746559),(1516,14966595740),(1518,170849024859902946555495235588),(1520,1153061708111863998),(1521,53882244186137),(1522,25703448649),(1523,59377789141033),(1524,245135098992517563206298812420),(1525,162730472685604),(1526,233648972677156),(1528,1153058408234295449),(1529,631416825582943192566702874774),(1530,1751954682080706564),(1532,1004406083547381919),(1533,1387159817151725604),(1534,1148531167496429742),(1535,1396185707164614694),(1536,13578199813512034140207),(1537,1787949394239209476),(1538,175926021586989),(1539,21475344413),(1540,8191322758109136625814),(1542,188022327271455),(1543,1787985132394184775),(1544,140201558532279),(1545,945890769034245238156711133275),(1548,1603422219597004868),(1549,5838675990),(1550,153933775577096),(1551,1121523315305283753),(1553,1144045709810909342),(1554,8707921675162345603239),(1556,129207516233947),(1557,8670825501388973662362),(1558,12544200339223847501830),(1559,188022327271443),(1561,6287802019077125167707377180475396),(1562,252553672137058329290067722244),(1564,118789949816213272380178436),(1565,202317522083888),(1566,202317522083881),(1567,69824827285529),(1568,1585442998010216480),(1569,7382851625),(1570,229254751510547),(1571,175925887361063),(1572,169328817528867),(1573,14462490573459618586658),(1574,8486331036855090610326),(1575,1148548761762881719),(1576,12819243180),(1577,1148547112294277310),(1578,1121524415823708357),(1579,9408825884671951364297),(1580,828762948696719423),(1582,24482555826290342481674244),(1583,1751928293801639940),(1584,1017933926738911415),(1585,130857387475110),(1587,53881908641814),(1588,855784546461073431),(1589,8080646800015889784982),(1590,20669898772),(1591,4899282969),(1592,20669816852),(1594,108209781791925588034134052),(1595,1148547113099509926),(1597,12685025454),(1599,614082944691648866063893201048),(1600,841892324332669875820286836740),(1601,8560226110537645736072),(1602,105015575642279),(1603,7181205554),(1605,193141617527008043445176549380),(1607,1153061708111864023),(1608,8560262143732711194760),(1609,2883661),(1610,58830785101897),(1611,23690182676),(1612,23891599405),(1614,1071984270166999241),(1615,23891640325),(1618,3137883),(1619,21475344401),(1620,1153058407294886057),(1621,131407344877727),(1622,1603450796698271764),(1625,8560118009301235474568),(1626,69825565540402),(1627,60480388087881),(1628,139653681725608),(1629,11806952137353191014462),(1630,1612349146919657510),(1631,210015244574767),(1632,15168397490),(1633,1144050657277575288),(1635,881516070650818640470322839558),(1636,1121523865061089433),(1637,1720563082667417631),(1638,50582434381849),(1639,1148538865957069002),(1641,1720501513976463487),(1642,169336066211899),(1644,616566079247609641456335503534),(1646,94909827262544455701856282),(1647,1035930177400332346),(1648,71939277553796449545289926),(1652,1071985367463542883),(1654,131406606360750),(1656,1153061707239121071),(1658,139648178307164),(1659,139650460352638),(1662,13577857572929394262096),(1664,210022157435007),(1665,136355146072132),(1666,6369444169503699261784691501563908),(1669,8120729625),(1670,11806952127454230577184),(1673,13577857590521580322922),(1674,6174613529),(1675,927842140230459543),(1677,8117553791813754970268),(1678,9187334333253817671830),(1679,1035927976698961979),(1682,8486340027008492027963),(1683,8523251547150365376687),(1684,69825901027369),(1685,1540357530760036374),(1686,8486340043503917629498),(1690,7181099049),(1692,1603381534177189939),(1693,210563859570730),(1695,1053942376886517823),(1697,128655075156022),(1698,59380205125687),(1699,1720503712730833002),(1700,69823805015482680128946344),(1701,12618626915188338131050),(1703,1261136548725604374),(1704,1261134349702316054),(1706,8523702345),(1710,89470250856639041773010968),(1711,113262516986039),(1712,2454364695498945397517076578484228),(1715,102264782684218),(1716,175926021677104),(1718,1189016826643021833),(1723,27716763707),(1725,441390150904635428),(1727,229255557242954),(1728,1035930176997244978),(1729,1121523864993865881),(1732,8560262138234816569415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108574 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac4119818f174d 0x1fbc3e5897516aa 0x235c0be87410eb6 0x2b1c38788db111a) (w 0x5f62b987170d8a 0x10c40c7c1f3074a 0x11b40d48039069e 0x190c0df80b28073)) (q (w 0x401685ef0d32 0x1b940f485130c56 0x14843c2874311ae 0x1efa000c50b0fe2) (w 0x2340b4884b0bb6 0x1aa436c8405104e 0x293419887850e86 0x4059c521092e))) (q (q (w 0x2d940f98431149a 0x148424b846d0fc6 0x11c17382810fe2 0x11b40d480390fea) (w 0x57c04c8b708073 0xa643d184c113ae 0x142c5c7862b0f86 0x122a04cc1f3136e)) (q (w 0xf94195899d10aa 0x1b1437a840302bf 0x235c2308463124e 0x2e3c0d586cb0da6) (w 0x1e143ae8743069e 0x6a63fa850b0fc6 0xa6404d84c10f5d 0x24242028b07095a)))) (q (q (q (w 0x187436286cb0652 0x17fc4b285b90caa 0x6ae3c2875d0472 0x35442582251039) (w 0x148441389cf0abe 0x2c1c315886b0a16 0xe7c6a58905080a 0x211c52f870f11ae)) (q (w 0x2b1c38689270e2a 0x3562b987170d8a 0x1d9a0dfc4d906ad 0xf942e143578b7a) (w 0x205a1d7c7a3073f 0x69c24988430a16 0x6fc2de87671086 0x29d43818790834f))) (q (q (w 0xece3e281830f66 0x6540b48a6309a5 0x1b2c36a89270c72 0x1dfc3d184ad044e) (w 0x1f14249850b0766 0x2b6a1d9c4d70a92 0x299c50c878f0586 0x16e409243eb8b7a)) (q (w 0xa6419483eb058a 0x23a43818843091e 0x60e0c18549030a 0xca4444893909a5) (w 0x61616285b90ace 0x6121f5c84d0f41 0xac41c341858926 0xfac16281850f4e))))) (q (q (q (q (w 0xecc0c183571086 0x60e2a481a709ae 0x60a0c2c3af0f85 0x11b4238847307d2) (w 0x16820c1c03900ca 0xac40b08a850586 0x6fc3d682270466 0x60c1f487cb00ca)) (q (w 0x2b5c3d340398072 0x1dfc5f541838fc6 0x1ad43d041a78f46 0x1c3c46d81a7111e) (w 0x1c3440d87150c6a 0x5a42b7822f037f 0x31dc5a3830907e6 0x151433984030652))) (q (q (w 0xe43868927093a 0x1f4426d818286af 0x60e267832914f2 0xb1454a816918ee) (w 0x206c38a893b093a 0x29f21c3c46d0e1a 0xe1c3db81890306 0x151433983570f8a)) (q (w 0x24ec01c849d08da 0x2a520c1c5730e2a 0xb141948c7702d2 0x206c3f187bf0806) (w 0xb145b04357924e 0x136c53c87d8870f 0x1f321d7c49d0de2 0xeba1d9c673070e)))) (q (q (q (w 0xecc3d783090652 0x1efc1ab866d0d0a 0x11b433987cd093a 0x23409b80ca8613) (w 0x101c24581070f3a 0xfcc1f2838d129e 0x8cc46d89270d86 0x24ec21487d90562)) (q (w 0xebc26d86870d0a 0x19cc3e6846d0fc6 0x29f4194849d099e 0x32e01c81890a8a) (w 0x32c3d7821f0d69 0x62453e81c70652 0x1f342a283090e5e 0x11b43f180390ce6))) (q (q (w 0x8ec40040cb8306 0x26c04e84110932 0x1f143d98403080a 0x12e2083c7370f92) (w 0x264458c84910a56 0x5e411c82c51616 0x1cec3aa82c5152a 0x236c20183610fbe)) (q (w 0x206c38a88470e1e 0x2b1c08387190bba 0x1c3449387170d8a 0xe433980470ae6) (w 0x30d20c1c46d03e6 0x4c1588b611892 0xb1454a809b0313 0x206c46d81f30f76)))))) (q (q (q (q (q (w 0x223445587190bba 0x1c3449384050e1e 0x2ce42ec41c78ae6 0xac45d4824d1616) (w 0xcc448684051086 0x223445581c7043f 0x177440d870f11b6 0x1b1456381070e32)) (q (w 0x15cc38689270e2e 0x7cc01c8673008e 0x1f7a0e3c01308da 0x41c0e383099346) (w 0x249c38b86c5158e 0x19cc02385730e1a 0x60c23681f30072 0x258c0378c5e8307))) (q (q (w 0x124464c8aa50cc6 0x1f243e28405160e 0x223446b87370ea2 0x2b1c38689270e1e) (w 0x71e2b987170d8a 0x11b40658673008e 0x1fc46543578072 0xac41198975174e)) (q (w 0x1cec3aa8361960e 0x236c46b84030fbe 0x2b1c38689270e1e 0xece2b987170d8a) (w 0x1eac1ee83c115cd 0x1e6459c817f0bb2 0x8cc4a68b0b174e 0x1c5452f81f30562)))) (q (q (q (w 0x4c12987190bba 0x234387888d1156 0x15cc3868927080a 0x24f418e81da82ff) (w 0x15cc38689271672 0x2c2c5d485d88783 0xcc41e082b10466 0x249c0f9840502fe)) (q (w 0x2b1c38c85dd0e1a 0x94c2b987170d8a 0x5fe194801305d6 0x5fc3ef873b06c1) (w 0x236c46b83b30026 0x1c5c3628ac70e1e 0x19cc23680470ae6 0x32c1ab80390306))) (q (q (w 0x100c0f684048197 0x1c3433189270932 0x84423e417f8e1e 0x60e032849d0a8a) (w 0x7b624e84d90de1 0x1940c185bd17c1 0x176201cc0390196 0xe402940cb801e)) (q (w 0x180c4c88c388073 0xcc42ec809f058e 0x934202840300fe 0x236c49386c50bba) (w 0x1c644648ba9111a 0xac4387870d0e2e 0x14e1198b650aee 0x60e2f282271ab9))))) (q (q (q (q (w 0x8461f983111285 0x235c2bc80990f95 0x2e3438a8a5f0e1e 0x101438b86c5160e) (w 0x1c3449384030652 0xca463b8ce90aee 0x1b144558403158e 0x1c3438b888d124e)) (q (w 0x2662a485770e1e 0xca463b8ce91aed 0x15cc38689270806 0x2662a480990f66) (w 0x1fd41d783870f5d 0x1ac449d85dd0d5e 0x1f3411c84030d5a 0x239417587bf08de))) (q (q (w 0x6a40d587d886af 0x31dc3fa8ce90a16 0x1f343df83570652 0x8542a4846f0132) (w 0x100401c88e505d6 0x127c10884d48133 0x20a415983008353 0xa220d5cca71916)) (q (w 0xace159830103a6 0x20c20d5c0fb0355 0x320a068c0d112c2 0x206c48643578742) (w 0xe921b0c57b0e1a 0x10040f980d5069e 0xe1e01c85ba81ab 0x19cc04c843101a9)))) (q (q (q (w 0x22345aa800081ab 0x14841408a4d0166 0x1fd4000c7f1092e 0x10c433982e701aa) (w 0x1f22059c09903e6 0x1a742b9870d1aee 0xe964df880281ab 0x3541978401031d)) (q (w 0x15cc38a893b0862 0x26420080b3008e 0x2de40c4840281ab 0x1eec162888f0562) (w 0x41a0c4c8430f92 0x10045638403043e 0x206c46d8189171a 0x1c5c362870d124e))) (q (q (w 0x223445587190bba 0x200a083c5730e1e 0x8020c7c8ab0356 0x6ae622823b0822) (w 0x22ac3d984911b02 0x13e40834201911a 0xe402380d50a8a 0x7cc20080990166)) (q (w 0x1df414687ee8133 0x1eec11c86228167 0xf7404b8b7081ab 0xa8c58084b112c6) (w 0x1cfc4db85590a26 0x25e11887590efa 0x25a083c33b1349 0x7cc3dd8231160a))))))) (q (q (q (q (q (q (w 0x2a46a840978fde 0x25c1218273011a 0x236c52f881b11a6 0x1c54386871711ae) (w 0x15dc28f866b0e1e 0x13402887df1402 0x11bc17386730132 0x2e3c19340978072)) (q (w 0x87e2bb870f11ae 0x7cc21887750fc2 0xe404c846f0ce6 0x1c6c1ae87ac8477) (w 0x137c06180c5142e 0x105c4d280ad033e 0x1a7425c832909e6 0x19cc1f7846f009a))) (q (q (w 0x280428f80510072 0x297c423823b05ce 0x25e04b85770e2a 0x34415f82bd133d) (w 0x25e01c80970486 0x8e42bb8b1312cd 0x1f1447282eb0f6e 0x26401c87c50612)) (q (w 0x2e3c3e140d1812e 0x152410a81a88477 0x13401c81a991ca 0xca44d24215812e) (w 0x1343e4823b145e 0x211c38788d707de 0xdd413343278e2a 0x8e4331432f928a)))) (q (q (q (w 0xcba1aec70f0f76 0x1a74193835d0a42 0x1c3c3728039009a 0x15cc04b80d1042a) (w 0x23410884f2864f 0xb14386881b04b6 0x1f2c3de82390ae6 0x34401c804d064e)) (q (w 0x35fc3874211812e 0x13e44a183750a3e 0x25c06883ef0422 0x353a193c04d0072) (w 0xca4279808d0152 0x13e428f869d0972 0xc9c42388d30fde 0x8542b987150e2e))) (q (q (w 0x34601c80d10422 0xda2108ca790f85 0xc2c1d0835710f6 0xc2618487c48617) (w 0x85604b8099042a 0x854193cadd1401 0xe404b80d10a8a 0x325408387d8812f)) (q (w 0x125c1f7804d01a3 0x11bc3f886730fea 0x25c01c80990fc6 0x1c1446c84ac820f) (w 0x142c46b88db13fa 0x2a43ce896f0c16 0x6d413982af011a 0x19ac10981070486))))) (q (q (q (q (w 0x1fd43f885bb092e 0x144339846f05ce 0x1f8c3c2875d009a 0x41e04b80390132) (w 0x1e720d4c04d0351 0x3443f8421595b6 0xfbc02684930352 0xe404c87e30fea)) (q (w 0xc9a068c097020e 0x1f8c08380d10a8a 0x34604b80390132 0x8cc15888eb129d) (w 0x13cc04680a90f3a 0x13406889430622 0xe404c87e307de 0x25e04b81070f9a))) (q (q (w 0x25c03285491409 0x350c47040978072 0x3ac10d844c8133 0x151c01c809700be) (w 0x17a068c0390b76 0xe044b141078a8e 0x2e3459880850353 0x297c4938b9116f6)) (q (w 0x1c3c38a870d111a 0x1c8c005857313b6 0x86e26d8d031222 0x74410d830b12bd) (w 0xc4422a88310ade 0x3ac24f844d08a6 0x16ec28f8097020e 0x3461f980d10072)))) (q (q (q (w 0x822083c2e900bd 0x17c0e2c1c50df6 0x25c01c80d105d2 0x98c02f421b87e6) (w 0xcbe04b84db0617 0x21fc18e849f1015 0x2e0c53f83a686af 0x3ec4c382b90462)) (q (w 0x1f8445187bd0f5a 0xb0c08383b506ae 0x206c387888d11ae 0x15cc38c85dd0e1a) (w 0xba410d832f012e 0xaec2eb435d81a2 0x2f9c33886f70572 0x1efc3ae87430cbe))) (q (q (w 0x124c28587af044e 0xb0c1ae87f50a4e 0x344174821b065e 0xae40b78b7086bb) (w 0x228c3d68cfd04b2 0x2e341ab8b550462 0x206c4938107181a 0x1c54386888d14be)) (q (w 0x24442b989350e1e 0xcbc14980970586 0xd7406882e90436 0xba410d832f0e46) (w 0x1e4a068c35d01a2 0x3ac0e7421b827e 0xb94121854700be 0xe404b80d1189e)))))) (q (q (q (q (q (w 0xa4e29282a281a3 0xa2c5b881bd1632 0x8ec6b482b10442 0x2d0443a864511ae) (w 0x329c4c887151276 0x210c58287190bba 0xcbe2bb870f11b6 0xcac5528221031d)) (q (w 0x1f2c40987d71ad2 0x2234653832f0fc2 0x2d0438c85dd0e1e 0xcae2bb87151276) (w 0xcbe26d83f31059 0x33c66a82450f95 0x133c26a86c706be 0x236c42181bf02d2))) (q (q (w 0x15a413f85770e1e 0x45c195832f0da2 0xe42dd82c305de 0x8ec3e540cf812e) (w 0x45c19582c5037f 0x1c3c46b809900be 0x7e45b8423b8aee 0x142c15185130abe)) (q (w 0x3c4ef875483f3 0xb143de42458026 0x7e612281f90f96 0x142c1518c5d0abd) (w 0x1c5452f824504ff 0x55410e85f085df 0x25d46b48a95003e 0xbbc3e587bd107e)))) (q (q (q (w 0x235c58281f91322 0x1c3440d871514be 0x236c43a87190bba 0x87642185770e1e) (w 0x2c140fc899105dd 0x297c38788db11ae 0x15dc38c85dd0e2a 0x228c26d821c83f3)) (q (w 0x45c0fc87cb0562 0x33c28f823b00be 0x15dc38788db10ea 0xe440480971086) (w 0x149c5968802819f 0x223407d827f1052 0x1c34493871514be 0x142c64f862b194e))) (q (q (w 0x26dc4c9870f11ae 0x7e62bb87190bba 0xb1453f8b2d031d 0x344067418f8472) (w 0x6f45558402819f 0x63c04d84ed09d6 0x177444482c504b6 0x17fc30e889b0ace)) (q (w 0x2e3c11c85fb0dce 0x17e444d8841154a 0x8e4249850b0bfe 0x1fd43df87cd022e) (w 0x1d743c2805f0fc6 0x12cc04b80cf0e86 0x33e06880391012 0x100a0c7cc2f0b81))))) (q (q (q (q (w 0x8ee341821d866a 0x3ec5c78993005a 0x1f143e589b7154a 0x1c3c44688d70e6e) (w 0x1774653870d124e 0x2012016c5770e32 0x2e9c03482210936 0x2c2c4ee8d691aee)) (q (w 0xbbe65382330562 0xbba195c1870681 0x191444688ab171a 0x177438689270e1e) (w 0xbbe1da85770e32 0x1c341778b131aed 0x35846b442ef8aee 0x56c1198b0b1322))) (q (q (w 0xbbc3a0875b12ea 0x329c1da870f11b6 0xb42bb87190bba 0xed42a385bb0586) (w 0xb606880390966 0x157c1ee8b551915 0x1f2c285862b0546 0xbbe39b87510eda)) (q (w 0x124c42f82851001 0xa162bb870f0dca 0x4c00784070ea9 0x16ec28f8284865f) (w 0x1e6c0c38bb0850b 0x1d0435a894d0f5a 0xa141a0c7e10f02 0xcbc176870f11b6)))) (q (q (q (w 0xa162bb870d124e 0xf7438081bb1655 0x21fc151826710be 0xcbc08b870f0dca) (w 0x1774653870d124e 0xa141a085770e32 0x16ec28f82ef065e 0xb402f811705da)) (q (w 0x223446d8a5f124e 0x1c3c38a870d11ae 0xe404b84310aee 0xd92016c0cf01a2) (w 0x17543ec8b8f0bea 0x1d0c1da85470656 0x1e720ddc7850eba 0x6ec02f8bb1129a))) (q (q (w 0x1e143ae8743030e 0x25c01c884d0f5e 0xb43f187f50f9a 0x2702016c0cf01a2) (w 0x10c14640cf82f6 0x1c642ee8ca703f2 0x148405940438aee 0x8841a640b3840a)) (q (w 0x235c2858b8f0abe 0x15dc38a8a5f0e1e 0xcbc21880430166 0xb42bb870d124e) (w 0x15741cb8c8a8087 0x2ce5c888ab0abe 0x200c059850d15b1 0x2e444558c0d059a)))))))) (q (q (q (q (q (q (q (w 0x894287855e81a3 0x1dd4218821e8377 0x1c54423882702f6 0x10c3db87df0ae6) (w 0x3543e441f9805a 0xe9206ac5730e1e 0x22344558c0d02f6 0x211c43588270e1e)) (q (w 0x14845c8870d124e 0x87e2b9871514be 0x8fc2e4869502b1 0x87c3d986630482) (w 0x354290849710d6 0x223437289271156 0x914387870d11ae 0x10c40fc83090ae6))) (q (q (w 0x6ac33140d5805a 0x1fbc3c087410d3a 0x1c5c3f7852d02b3 0x1c344938c0d0e1e) (w 0x56438741ab8aee 0x1c344938c0d0e2e 0x5ec16689d082b3 0x211c3f781ab02b2)) (q (w 0x15dc386881b0e2a 0xb406a87e10f7a 0x153c4e1805e81ab 0x1744072807282b3) (w 0x3264315809b00fe 0x1fc43c2874303d2 0x10c4606823111ae 0x22345aa80470502)))) (q (q (q (w 0x41440140738fc6 0x3b450489870822 0x211c44481bb145e 0x1cc35686b114be) (w 0x1f8c3c2875d0e86 0x22341da87f10a42 0x14840688c3280e7 0x3461da8b550462)) (q (w 0x2dc440185110ab9 0x2c1429081bb01da 0x8c406886a50ca6 0xed43c2875d0e86) (w 0x303401c809702b2 0x1b6437a87f50fe2 0x1fd403986570d52 0x11c0ac87e30f7e))) (q (q (w 0xe404b802d01aa 0x1b7422a8cce80e7 0x3462bb87170d8a 0x1d6439f81bb04fd) (w 0x22345aa871514be 0x1fbc06885770e1e 0x313c2a783cd0a3e 0x5da06ac0970072)) (q (w 0x1a7464c8aa50892 0x1d0438a884711ae 0x1c3c4468b550eb6 0xf3402180d10ae6) (w 0x297c5c8854f076a 0x35428f85730e2a 0x1cc04b8039189e 0x9d44884043805a))))) (q (q (q (q (w 0x9cc046896f0f2a 0x234c65e8169005e 0x15dc38a8717108e 0x147c02187e10fbe) (w 0xe462782e50486 0x17a021c073005a 0x872068c54f0882 0x90411f88350cfa)) (q (w 0x1d6439f8623171e 0x1c3449388d70fde 0xed43e485730e1e 0x34601c809701a2) (w 0x1c54285811f02f9 0x91402940d58ae6 0x15cc387888d1156 0x34406a87cb0f02))) (q (q (w 0x1cc01682530086 0x34607c881e80a7 0xb402180530611 0x14e2a78c4e8087) (w 0x209c13a8169005d 0x1bdc6408a0f0f3a 0x157c350860f0c9e 0x310c110811f0f5e)) (q (w 0x1e4000834f0a16 0x1fd43f187850e86 0x147c21882e50fe2 0xb40238039189e) (w 0x258a000c04300e6 0x724281402d831e 0xfcc6678a210b1e 0x270c02f80438716)))) (q (q (q (w 0xe400080970b66 0xe404b868c80e7 0x1ce00080730a86 0x16ca03ccc530d19) (w 0x1e2021c5430086 0x1e6021805f05d2 0xb430d80e30565 0x8e412d809b0b9a)) (q (w 0x223407d8645154a 0x1df43e487bb1a3e 0x80206ac88d1156 0xd82072c2c5059a) (w 0x21ac387888d1156 0x3b62b9870d124e 0x3ee01c8add070d 0x2952082c0730002))) (q (q (w 0x27040728807047a 0x1c3c3b687c910d6 0x206c38a88470e2e 0x15cc3868927181a) (w 0x6240ba80d481cb 0xb144478ca701da 0x1c642ee881b11b6 0x8e43868927181a)) (q (w 0x1c3c44688ab01ca 0xc7445040d58ae6 0x39661481db08aa 0x12e419480390002) (w 0x10c406a87bb0922 0x15cc38a88470a3e 0x41429e8073048a 0x2ff452040d58002)))))) (q (q (q (q (q (w 0xfdc616897481db 0x1f243be8c2908aa 0x3b601c809701da 0x1c544238b2101c9) (w 0x3ec28f80ed0ae6 0x223412288db00e6 0xe406a85730e1e 0x2b7452040d58002)) (q (w 0x4039830901cb 0xa4206ac0d50072 0x191449d82110466 0x3b62b9870f0e2a) (w 0x127455389070a0d 0xe4039838b0b76 0x3ee00080d50a86 0x51c30b80e30511))) (q (q (w 0x88403f8b191006 0x35a44c88ca7174e 0x2d5415889751616 0x191446d84310466) (w 0x223438c85dd1156 0x16ec16185730e1e 0x71c01c83b50a86 0x1cc06a80fb048a)) (q (w 0x14b406740d58002 0x236c10583f6819f 0x39402340fb911a 0x4039803901aa) (w 0x234c42d8d4e8003 0x15d438787170dca 0x29c04683750a3e 0xaa40db8311114a)))) (q (q (q (w 0xfbc22684530b26 0x280402f80eb0b6e 0x41c01c80970002 0x7244114047812e) (w 0x1ce1f78a210a36 0x1e4409f808104fd 0x20648a87510f96 0x2044cc82670f79)) (q (w 0x297c40d88d3045e 0x1c5c0e889c90dca 0x20c438787150e1a 0x29c095869f0aea) (w 0x262c4528375011a 0x17c08b8349093e 0xe42a7851f008e 0x11e04b80011402))) (q (q (w 0x2e04040c34909e5 0x4500854f008e 0x1a2c2794047812e 0x3561f78131025a) (w 0x404b805f008e 0x20e410840478072 0x236c322893b0bba 0x15dc38787150e32)) (q (w 0x164c2c783290686 0x4c445484f31062 0x17c5208c8f0586 0x4023807307de) (w 0xdba072c039012e 0x401c8073062a 0x5d627a8b62820b 0x1f22082c105008d))))) (q (q (q (q (w 0x347c65d417d8d9a 0x63e0538c088313 0x234c44f89991581 0x210c38687171036) (w 0x229404680a70aea 0x25c039805f020a 0x41602380390002 0x8bc0d5c2b1051d)) (q (w 0x141406981b70ade 0x5d418a831108a6 0x5f438786450b6e 0x2ac27983290ae6) (w 0x147c1f7805f020a 0x11c03980e51402 0x39601c80970002 0x394023807315b9))) (q (q (w 0x712023c0010072 0xd2c20b804f0846 0x2614560407387de 0x1c3438b881b11a6) (w 0xb0c04b80730aea 0xd2c279808d176a 0x3960008039008e 0x394082c26918c5)) (q (w 0x2ed41a5854709e6 0x1eb2072c0470002 0x31457586fd0a16 0x105c50b81690186) (w 0xf4418c84bb09e6 0xfbc04b8a010a3e 0x1c5442384df0d3a 0x401c80e50ae6)))) (q (q (q (w 0x28bc3bb40c5808e 0x13ca0bec3291026 0x314161817d148e 0x1c3449d88471036) (w 0x3940cf85730e2a 0x108c62b40c58002 0x3160238001018a 0x26920bec42f1571)) (q (w 0xe4062817d067e 0x11c027800107de 0x19f43338140818b 0x353c14d88810666) (w 0x236c37288d30322 0x1c5c27088d7111a 0xd3c0db830f0e1e 0x10bc0da8c610ae6))) (q (q (w 0x105c2c9808d0152 0xf441e3844b09e6 0x313c2db851f079a 0xfbc200843105ca) (w 0x1a740238001076a 0x50601c80c501ca 0x17746a781e31975 0x1c5c38c86e511a6)) (q (w 0x23405485730e1e 0x250c1ba83c909e6 0x5044ca8a010586 0x13c1f780e5018a) (w 0x31602380010072 0xcfc28181b701d9 0x34c2c782c30652 0x203c62980431316))))))) (q (q (q (q (q (q (w 0x150c1c58749115a 0x401c83ef018a 0x30f43d54043808e 0x16b450040478faa) (w 0xf244a140c5932a 0x325419f87d881cb 0x124c1a487f102b2 0x13c2076c0790fea)) (q (w 0x25bc0db860b0dca 0x1e741ba85930552 0x29c28f8453089a 0xba442280eb0582) (w 0x96a0a0c08d07de 0x8c44b786091036 0x2ed403982c30f3a 0x1ce02f808d0f7e))) (q (q (w 0x1fc464a89a50fb1 0x3b4279814100e6 0x1fd424983ef0a16 0x404b803900f2) (w 0x2a8c5b740738086 0x313c02f805301db 0x11544f640538486 0xf341e8844b09e6)) (q (w 0x313c1f7807900a6 0x404b803900e6 0x265c57a40538086 0x1b142ee80b9091a) (w 0x1bac37681d10c1a 0x99c22a88310dce 0x2345d98375089a 0x1e74279898b027e)))) (q (q (q (w 0xdcc3ec818f0686 0x45c3ae874307de 0x147c3fa80530f7e 0x17c06a8a010a9e) (w 0x10c01c8001012e 0x1cc055808080e7 0x17c06a8a010a9e 0x1ce00080970072)) (q (w 0x1e602783ef01c9 0x1e427980a90429 0x265450082c3018a 0x1f34000803900e6) (w 0xa2a039c04300a6 0x29e415886870c8a 0xd0c4d687d9036e 0x22a427984670652))) (q (q (w 0x14f424e82c30262 0x17c3e683ef1482 0x1f640c7821480f3 0x12e436f887314f2) (w 0xfbc24883270a3e 0x8e403c87f100be 0x1efc3e682c50652 0x29c5a6879c80f3)) (q (w 0x1f343df807909e6 0x19140d5407980be 0x1a1c06981b7045e 0x29e422985051392) (w 0x1f343ec8311062a 0x5d405584f30652 0xfbc1768a010b6e 0x1e405584f30676))))) (q (q (q (q (w 0x404b803900be 0x1e603980530086 0x1f640db866114f1 0xcfc28182b10466) (w 0x262c069858f0652 0x1d24456880f0586 0x1e462985430716 0x1f3400083ef00e6)) (q (w 0x17a000c04300a6 0xe42de88f5012e 0x16c2021c00100ca 0xbb450283e9012e) (w 0x42de85b70086 0x16ca000c3f30072 0xb942db40398a92 0x14e29182668087))) (q (q (w 0xac43cf88eb02a1 0x1ec2039c7cf0466 0xb0c1138271030e 0xcb409f89a1060e) (w 0x1940a888db0cde 0x1f3c15882330f3e 0x33d2039c073011a 0x224196407988ae)) (q (w 0x1e603c87ec8103 0x9ec040409784f6 0x192040c277012e 0x123204bc081183e) (w 0x24ec35f835915a2 0x1f9205cc6a1111a 0x216450b40c593f6 0xf9c1b640d582e6)))) (q (q (q (w 0x5061d8846881cb 0x54623d80010901 0x3920acc33b0672 0x396192805f0672) (w 0x5d62b5856d0635 0xfda0bec5d30475 0x30c575419f88ae 0x307c0c38a8f09b2)) (q (w 0x127426c86ce8357 0x71e26c8586838b 0x7462e082bb12c5 0x198c5db8251046e) (w 0x16bc5f941e391b6 0x22456f87ec83d3 0x26c44a782330f9e 0x67c3f641f98c9a))) (q (q (w 0x8064d884b300ca 0x178c15781390031 0xfdc22a8afb0b36 0x26c43c487450a12) (w 0x2a945f4420b8c9a 0x82c2558b5507f6 0x58c3d88baf0f82 0x1d7c3a2815502c2)) (q (w 0x544d885f50f12 0x2d545f483fa802b 0x2b2443185150a2e 0x8041ac87f3002a) (w 0x1e243af874507ca 0x1ba42fa89731362 0x14544f34015869e 0x5600a88c682ab)))))) (q (q (q (q (q (w 0x8063c78b510f65 0x82e1588b0d12f5 0x84645f82d10885 0x2fa105c2310415) (w 0x274c54a40498092 0x8764f58794842b 0xbda10fc2d10f71 0x308a11dcacb13a6)) (q (w 0x4b615582a5025a 0x1f0211fc6130179 0xc1a120c7bb11be 0x1e2207ac13d01ea) (w 0x167a133c7790002 0x23440a0427f877e 0xa264f78792850b 0x43e984571b06))) (q (q (w 0x17a146c7a509b2 0x16d442282e711ee 0x310c42681850a3e 0xa3464787d70322) (w 0x2245dd87d2830b 0xa363ed879307fe 0xaec5c18b85049d 0x5ac2fa864d0572)) (q (w 0x8c450a8727150a 0x89c0b082d1117e 0x1e9456987b5051f 0xa34212858509b2) (w 0x1ce43b887530fb6 0x4cc37f4185830a 0x16f41464291882a 0xa8e04682108537)))) (q (q (q (w 0xace01a81c91359 0x2b7a160ca0b117d 0x2e2176c6c11362 0x172c20242ef8a2a) (w 0xc260b0819485ef 0x225218ac9a90495 0x20442cd431988ae 0x7ae0f5822a864b)) (q (w 0x10442e08b891679 0x18d412b80950136 0x48425f8af3124e 0x12ec2b2825d04b2) (w 0x206c0b98715108e 0x142c3eb40958e1a 0xc9e22b8a2484af 0x1f7a195c8cd035d))) (q (q (w 0x24941fc432d91be 0xcee4e387b48673 0x186433f89c70669 0x1b7421b83b901c2) (w 0xcfe5838457164a 0xd063cd89f30f79 0x16da1a6c3210f25 0xd5e2d685b507a6)) (q (w 0x168a1aec59f0f81 0x1d3a102c59f040a 0xd7e0078011131e 0x2a442881290ed5) (w 0x141a094c01f15e2 0x2d74393419d833a 0xdbe48d85a286c3 0x11dc1a1829900bd))))) (q (q (q (q (w 0x31bc3e8429988ea 0x2a321c0c7950f4e 0xfbc225810b1022 0xe1e456838b08d6) (w 0x1ee21cbc1350d4d 0xbdc3ca43a188ae 0x33437f43a58f3e 0xebe6a4805e874f)) (q (w 0xec63cf85230f35 0xa4620d8291082d 0xece25083f10add 0x17a1dfc2311435) (w 0x23dc2db8a1908ee 0xba4173805e8783 0xf0647b83c10793 0x6121f5c9ef0f2d))) (q (q (w 0x168c39586c5138e 0x28fc1e08cf505a2 0x6160e3827b08aa 0x87459a833f0805) (w 0x24a432386c5086e 0x22fc39387250e56 0xfa41408cf507d6 0x18645db85c8867f)) (q (w 0xffe323843701c2 0x12745f0813500c5 0x136429e8a7b03da 0xba4173830a80c7) (w 0x272c46885968617 0xcf42b68ab108d2 0x54409781cf093e 0x16d42db8a190a8e)))) (q (q (q (w 0x10ac19f80630616 0x71c2c2827b030a 0xfa422a84b309b2 0x1e644f987de80c7) (w 0x235c4468cc6830b 0xcfe32b8c328617 0x1cc43b0874b059d 0x11540c289ef0f2a)) (q (w 0x28943c9418580c6 0x61451f841593de 0xb3c3e8418588aa 0x1dc43a987390faa) (w 0x6145338bf1144a 0x1012031c45500c6 0x157c0ff89270bb2 0x145c15c81e10d96))) (q (q (w 0x278a0c2c6f71932 0x5dc30186df013e 0x17d40c241779052 0xfdc25881771932) (w 0xf8c64584911662 0x5de59283dd0dba 0x14b465f82e506b5 0x32640468b7104da)) (q (w 0x249c4208a5f080a 0x5dc34d86a11106 0x2c941f183dd1916 0x2d944f782430dba) (w 0x9b417287da82ef 0xfe4202808d04fe 0x1af44d889291106 0x9dc0bb86c10d7e))))))))) (q (q (q (q (q (q (q (q (w 0x1f4c3da87d10486 0x28943b887530e72 0x5de1f4806308aa 0x6163f383270fa9) (w 0x1e3a0bbc3e902ee 0x299c65481ff93de 0x161413d842a859f 0xb3c0bb84d9038e)) (q (w 0xa32031c06308aa 0x115420a4177944a 0x18e0318bf1147e 0x26c49483211589) (w 0x2d9410887270e4a 0x1e52146c8bf0582 0xedc33c42cf93de 0xd6e36e848501c2))) (q (q (w 0x19644c3835f07fd 0x10cc1c9835b0d82 0xfdc4558647086e 0x11544468b551662) (w 0x53430343b78502 0x2854036811d0142 0x1f941088663086e 0x191c1db873b0eaa)) (q (w 0x8c403185bd08aa 0xffe45f87e4876f 0x4dc52288bf0755 0xffc2028487011a) (w 0xedc35486bf0e4a 0x115403185bd016a 0x17f45ac83348757 0x324c24289910772)))) (q (q (q (w 0x1b142ee8403138e 0x1cac39686591252 0x2c9c46d88bf0e4e 0x1f743f68b6505a2) (w 0x8c41d5873d0ef2 0xfa422a80630b7a 0x10cc649835a8757 0x191c3628b31086e)) (q (w 0x1c9c392872b1362 0xc44266435b96ca 0x136424e851f09fe 0x1ef41ad824106ba) (w 0x115414083ab0f72 0xfa403185bd0b1e 0x1afc3238c1286bb 0x1f543f989c706b6))) (q (q (w 0x237a1d5c2810fce 0xd6e4fd87db06b6 0xd6e1ad89fb0fa5 0x1f444e388ef0659) (w 0xa041d5835b0fca 0x6ae13d81aa865b 0x90c20c8703065a 0x16f42c9845506ba)) (q (w 0x9b2196c3e900c6 0x27fc0468923035a 0x6b612189fb0fb6 0xd6e4e388ef134d) (w 0x6b60d687d50fe6 0x1f943e88be51731 0x6ac0d6835d89ce 0x115412184190e06))))) (q (q (q (q (w 0xcb413d80630b7a 0x1ed414687da8357 0x6b63a987390fa6 0x1f9c3dd828d0fe5) (w 0x6b44fd873f0eb2 0x1154140870306ba 0xcb41f480630b7a 0xd6c3da428d8356)) (q (w 0x233c0d6435b8f82 0xffc5f287d0835b 0xa041ad81ad06bb 0xfa403185bd08aa) (w 0xcb40d5828d0d72 0x14a43cc41ab84f6 0x27bc0ff82771522 0x167c2d182c305a2))) (q (q (w 0x10cc1a8853a835b 0x2d541fb8403086e 0x24a432386c51156 0x1c9c392872b1362) (w 0xfac1678281035a 0x16f422a81ab19ea 0x25720d5c3e900c6 0x2edc2fd83bd046e)) (q (w 0x1ce43ea84911206 0x1c9c50789c70ea6 0x191c219872b0d8a 0x28943ea41ad8e4a) (w 0xcb612183b2851b 0x10040d68b991a02 0x1f4c47887e6835b 0x5452941ad835a)))) (q (q (q (w 0xfa40d683518fb6 0x24b40b182ee835b 0x27341f284910d46 0x109460f81ac85df) (w 0x16f422a827b0452 0x7fa0d6c1ab00c6 0x108413281ff917e 0x220c35f89c70536)) (q (w 0x28214dc69b111a 0x10dc08e806d0c0e 0x28542fd8647029a 0x8c410887270e4a) (w 0x108413281e503fe 0x256c3a587310802 0x16f403c829b02ee 0x115403181ab035a))) (q (q (w 0x9dc62c40a187d2 0x7fc2d1808d0486 0x1af4306888312de 0x1e5c09f84870d82) (w 0x11540d680790142 0x18e1f480630b7a 0x22c442f81b910c1 0x18fc34a837d0a16)) (q (w 0x2e4403883bd0b92 0x1b9452f84370866 0x52c39287290c8e 0x240c2fd84bd0b3e) (w 0x2c50788fd0a52 0x2a3a050c4910646 0x22403941778ff6 0x1ae467a84570fda)))))) (q (q (q (q (q (w 0x109c00f810c80e7 0x19438180788357 0x1fb2039c08100e6 0x19406281ad88ae) (w 0x31603987db0fe6 0x22fa0ffc2e11855 0x543ed429b87be 0x8e45e78a9486b7)) (q (w 0x14ac543855c8757 0x9440808bdc8767 0x20c63884a90aaa 0x236c0418517127a) (w 0x78a080c5770e1e 0x177c2578c6d073a 0x58424888d711b6 0x17ac0cb8bdc83c7))) (q (q (w 0x8dc15d8bdc832f 0x31b41278c7104a2 0xede13a8b9c873b 0xf7e1e7813300bd) (w 0x5421ffc4d91b05 0x16d4655841587a6 0x165a214c5bd0b6e 0x10da217c59515c2)) (q (w 0x13c0564431994a 0xcae19581af083a 0x17a20ec91b134d 0x10ee3a4872f0e22) (w 0x165a21fc0311355 0x9420a0c5990282 0x7466388c6d03a2 0xd0c40683d30521)))) (q (q (q (w 0x1e82148c42109ae 0x217421544419466 0x111e11987ce8887 0x16ca224c9ef0f31) (w 0x1f02225c5b5026a 0x14e43d942018402 0x253c3cd444d9086 0xb2c3e344538926)) (q (w 0x1f2c249829a88d3 0x11b62fd8b6688d7 0x124c32488831a8d 0x11ac158846d08a6) (w 0x113611d844d1086 0x1f02160c4570581 0x1e62229c7a11176 0x2ab43ef446b955a))) (q (q (w 0x1eca236c7c50f4e 0xb141d5445388a6 0x165c497842e8757 0x4d4130815088e3) (w 0x98624e8be114f6 0xf021bbc37906ed 0x2b7c3f343798b7a 0x16f403943c18f32)) (q (w 0x245c5254473947e 0x1f9c3ea83c108ae 0xa1423844778f32 0x151402f447b83de) (w 0xa140f7447d8a86 0x25f45b0878c83df 0x120621d847a850b 0x323a176c2ed1495))))) (q (q (q (q (w 0xabc34944998b7a 0xab415f80ee8937 0x32ac2a78213036a 0xb9402185b507a6) (w 0x16f42a644a98486 0x23d401c8106897f 0x9ec0e340398b6e 0x13424f820c820f)) (q (w 0x71e40a83cd0aa2 0x83600080891971 0x19400081c709b2 0x22468d8cc0838f) (w 0x19424f81c70002 0x4241f98450879b 0x71c1e688d10b36 0xf3613b8c1e838f))) (q (q (w 0x1f12260cb8b0541 0x130e3c887b3187e 0x404487031971 0x13863748c8689bf) (w 0x1382086c0250219 0x2a02270c7f7088e 0x1384291849306e6 0x2b9401882a089cb)) (q (w 0x404484e109ca 0xc60e384df08aa 0xa863e88d550fc1 0x1774249897d0f35) (w 0x1304392872d0cc6 0xc400080890596 0x148c1b981cc8983 0x1f2c3b687910e6e)))) (q (q (q (w 0xc400080890982 0x33320e6c20d0322 0x1cc260c7db0dd2 0x1b3a26fc0010f3e) (w 0x7341178843093e 0x22410684d909be 0x71c22a80650002 0x79c0b340318062)) (q (w 0x8c044cbaf1292 0x59e26c827706e2 0x31aa0e3c29111e5 0x7361f78425014e) (w 0x22626c82770111 0xc41c381ed00bd 0x71a0e6c065039a 0x135c106c0c107e2))) (q (q (w 0x137e09a82f08523 0xfc421283490ff9 0x135c24f81c689c3 0x13c6212818089cb) (w 0x98422582e7075d 0x127429e8be114f6 0x8c40b08626875f 0x1f227cc49309e7)) (q (w 0x1f6118816112ca 0x140e21b80f31041 0x43605482790219 0xe2c29f819d0a95) (w 0x44608880c6833b 0x337a1c5c9c70f25 0x17da282c59f1356 0x115c36e450d859a))))))) (q (q (q (q (q (q (w 0x1e345b087908a23 0x149629e89e48a3b 0x288a0ffc24303fd 0xfcc104452b87e2) (w 0x25e00080968413 0x85229cc4931929 0x12441d9421584a6 0x15264558aa88767)) (q (w 0x12a20c4c1890f91 0x1c28144a98002 0x12602483f88a07 0x155c4c080f91055) (w 0x93a07cc5170a2a 0x4a22a5c23700fe 0x2efa094c2750846 0x153628b82b902c6))) (q (q (w 0x22d40338405066d 0x258c33d8bf514f2 0x5846b643378922 0x249c19b835910c6) (w 0x1c3449e893b1106 0xc843a885730e2a 0x43e788290bc6 0x1db439b83e50f8e)) (q (w 0x7dc0df43378f86 0x17c1c68b5683ef 0x13640f683f3033a 0x142428d8aff0f46) (w 0x12743e1832103ee 0xcda0cec065037e 0xd620dfc5150a2e 0x178419b801907c2)))) (q (q (q (w 0x12ac5648bf502c6 0x342c03f81bf15fe 0x1cdc3a880ff127a 0x15cc38a893b0642) (w 0x11540ce40ff8f86 0x3fe3e380ff0f9a 0x12bc0cb80850739 0x1e8c3bf8b830a96)) (q (w 0x18cc3268c990e06 0x1cdc3b687510bea 0x2d41a787c90922 0x67624884f2832f) (w 0x1ecc2848a670f46 0x6fe2de8ac308e2 0x1f3c28281970e4d 0x65e3e48065037e))) (q (q (w 0x6fe2b284b504b9 0x1f1c38183270f85 0x43469641ed80ca 0x7b63e1832103da) (w 0x7b20fbc45713f5 0x1f240fb87c5084a 0x7b63e180650f8e 0x7b422b82ed0f21)) (q (w 0x7b603287c70f86 0x1f1c22b81971acd 0xfda0cbc1ed00ca 0x237c39389b10142) (w 0x4dc51a41ed88ae 0x436212810c826f 0x71a19bcbc70389 0x10520e3c4d707de))))) (q (q (q (q (w 0x30a41c686ef1692 0x71c26b83f3067a 0xf860cb8031093a 0x4ec255c5f302a9) (w 0x2314245815f0a62 0x249c1f28a650806 0x158c29884aa82bf 0x12ae1f28c8b1282)) (q (w 0x4fc17a81cd0f21 0x25fc2558b370a5e 0x1b1437a815f0f8a 0x1b2c36988d70bea) (w 0xf843e183e501fe 0x118c3e380010f9e 0x1db43a8845708c2 0x54207fc4550e6e))) (q (q (w 0x30a41c680cd16ae 0x14245cd84d482bf 0xbd44ce81690a3e 0x1b0c3198a5f034e) (w 0x2a84242849d0d82 0x89c2de87cf07ca 0x1f0c3d180ff032e 0x1e8c14787ce834f)) (q (w 0x1d4458887030b7a 0xbd60cb87370eda 0x162c13d81a70b09 0x28943e141a785ea) (w 0x3fc0d3842705eb 0x1f0c4f08a4a834f 0x16f43e784c30842 0x94c07f858b0b0e)))) (q (q (q (w 0x1f0a1f0c1a70f22 0x69c3c880ff1a2a 0x21b424e844c8987 0xcac3e780210342) (w 0x108432083430b7a 0x1e4412981970986 0x1f121f0c3e1034e 0x1e4407f83e113e6)) (q (w 0x135c17a41a7834e 0x69e07f8197034e 0x2892130cc8f04c1 0x27ba17ac7c301fe) (w 0x9e435c40ff81fe 0xf8407f879087c3 0x65c0d387b305ea 0x65e2538bfa81ff))) (q (q (w 0x121424383990065 0x3be09580ee8067 0x105c053849f074d 0x106a053c3f10836) (w 0x22cc07f41a787e2 0xe66041804885eb 0x4e21d3ca13126d 0x23a09cc231115e)) (q (w 0x136447d408f82c2 0x113604187968837 0x1e4c11982b11121 0x34e411887bc894f) (w 0x88a261c5f50bf6 0xb9c4cd42238a5a 0x139228dc5b30b6a 0x139626b88f30ad2)))))) (q (q (q (q (q (w 0x153e46f8a1111f9 0x76a2a8c4db1291 0x1f6a0edc44f0692 0xf2c283444f9496) (w 0x90c0548c4c8797 0x1f5429087d68aab 0x15a64bc87f28ab3 0x13642bcc39f0f61)) (q (w 0x1fdc2b484d70fb6 0x16f4018847a8b23 0x16861588a848b27 0x147c3b782e50b25) (w 0xf9438587e68b5f 0x1fa40fb87e08b63 0x15642d885b38a42 0x16bc2c845b18062))) (q (q (w 0x1f841cf87a68b73 0x26c60145c38fa2 0x303420284ad0bee 0x17fc4b2861d0d96) (w 0x1ccc3b2874d0462 0x149c28584931a6a 0x1b045ad85948b97 0x16f427984c30a12)) (q (w 0x196a261c5b90b22 0x5a42e9c25917da 0x58411884c319d2 0xf3c16185cb0f5a) (w 0x135c0a883b50b86 0x16f42258a0509b2 0x130e2c8851f0ede 0x130c3de839f0f41)))) (q (q (q (w 0x1ed21cfc5b909b2 0x1f5c3d2825709f2 0x13642dc839f0987 0x146c2c9439f89ae) (w 0x16441cf84f98b7a 0x13e42c8439f8a3e 0x3e40ce44f98a3e 0x254c3eb84dd0f5a)) (q (w 0x197432c861d0ce2 0x1d043ad852d076a 0x14843de87e10f02 0x281427c81510586) (w 0x1dbc2dc85bd0896 0x16c207cc51f0b22 0x3e441e87ad09ba 0xb0c29087bd0462))) (q (q (w 0x13e41cf85b90ede 0x1eaa07cc5910a3e 0x8c42d884dd1726 0x13e407c87ef0f76) (w 0x1c2a07cc5b9073e 0x1fa43eb819d95ca 0xa5c26b80310a46 0x148c3f440f981f2)) (q (w 0x16745dd83b0873f 0x7c21d8c031073e 0x13842728d4717ca 0xec422b85230a3e) (w 0x13e6018839f052e 0x242404e8a990865 0xb041b786470d8a 0x1ef469f87250e56))))) (q (q (q (q (w 0x115c3c0875b1a8e 0xf840ce81f0813b 0xec427c87e1013a 0x14bc2988523052e) (w 0x3fa04ec031073e 0x1e643b782c315b6 0x67604e85690a3e 0x146c3dd861f0fbd)) (q (w 0xb0c2de819d0952 0x2742b4851f0ede 0x13a435f419d8f32 0x8c422b89c70d82) (w 0x2adc21387bb0ab2 0x43f787e7033a 0x15a407c85bd0b0a 0x16cc2ac419d813a))) (q (q (w 0x16140008425084e 0x2742b480f90b7a 0x2eec3f441f1833a 0x1e6c04e85690002) (w 0x6760ce852103e2 0x6742de864103ad 0x19d4362809d0fee 0xb0c4be80fe83af)) (q (w 0x1e6c3b7837903ae 0x2743fb819d0a3e 0x27407c87f709e2 0x6042bc87da83af) (w 0x274272827b084a 0x75c0ce80f90a3e 0x124c33b87da83e3 0x304479439f8a16)))) (q (q (q (w 0xe7c3cf40c188e6 0x7c406081d7073f 0x147c07c809d033a 0x3041bc85928183) (w 0xe7c3fb40c1833a 0x162c2108425013a 0x161c2de80c101f2 0x2812060c0f90182)) (q (w 0x1c2c3f641d7879e 0x2743ed83e50062 0x9ac0f38c5083e3 0x61c13b89490ad6) (w 0x134a1cfcbaf0836 0x161c02f825f079e 0x1dbc2de82eb026a 0x30c4dd42eb940a))) (q (q (w 0x61c1cf842b0ad6 0x7c21cfc3cd0836 0x41c21543b18b5e 0x1441e784d30316) (w 0x1dbc2de813502a2 0x7c41d88a050302 0x147c07c819d0182 0x281426f876e83e3)) (q (w 0x1cc69a87b08763 0x7c404e87f70f82 0x4d41318150879f 0x3041e78a050ede) (w 0x4d628f80f9033a 0x5a415782c300c1 0x90c5f5831f146e 0x1b5407f86390bba)))))))) (q (q (q (q (q (w 0x30452d8161109a 0xf843cf82270fee 0x6740f880730f62 0x4d41758135013a) (w 0x1860ce80f90a3e 0x144026815108dd 0x1f6c0398164813b 0x3063fb806106e6)) (q (w 0x1f0207ccd5f0549 0x184c4bb41359406 0x33da0b2c3550d1e 0x6761a881ad07d2) (w 0x1a220f8c0650359 0x3fc15881f90ce2 0x1e63cf807907d2 0xb3431885f31239))) (q (q (w 0x1d7c59182f301f6 0x1ec411387890e8a 0x5bc2e941f98462 0x7e415c82fb01a2) (w 0x121c59283e307ba 0x1d7c33886c11302 0x1ec411381610e8a 0x2f72068cb650462)) (q (w 0xfdc5f58ae902d6 0x26c4319864d1662 0x1fb40d68b6501a2 0x1f041188cf707d2) (w 0x1d7c03c80b507c2 0x6741a787890e8a 0x285a03cc7b102c2 0x18bc0ca86d90aae)))) (q (q (q (w 0x8c40b9866309e6 0x12440b087c1026a 0x21ac01940d18fe6 0x1f942ef8c9918ea) (w 0x1af431786a90db2 0x259433185550d96 0x1e243a2875f19ee 0x3443f9849102c2)) (q (w 0x9e40d686b30f62 0x19406881ad0d66 0x742068c7b100f2 0x2e0c64c8bdd010a) (w 0x1d7c46b88db10f2 0x4d60b087890e8a 0x5ce1ce85c105b9 0x170432882dd12a1))) (q (q (w 0x89c0cd86a302e6 0xd3c3c487450ebe 0x4d4318849102c2 0x1fcc0688237046a) (w 0x67403c8065035a 0x362420140798f62 0x3461fb831d090a 0x4d63d488bb0f8d)) (q (w 0x5ce6938d1704d9 0x16520c1c1830bd5 0x2eb4258419d85b6 0x1c3c46d846307ea) (w 0x124c419857510fe 0x16643fb8509055e 0x1d7c22a819d0b2a 0xfda0e8c7f90f12))))) (q (q (q (q (w 0x6a20fcc23517ba 0x223446d8aa50a9a 0x1d7c2ba870f11ae 0x21403f87890e8a) (w 0x15cc387888d07f2 0x6a62df81d10ff2 0x11844b18bf51831 0x1534258840d08aa)) (q (w 0x235c3c487450ebe 0x1c3c46d82b712ea 0x1fc3e787f90aee 0x15dc38788db049a) (w 0x111c3e782b10ff2 0x10ca0d4c1a90b7e 0xf7424241d1877a 0xade12483f884c7))) (q (q (w 0x82459783b70855 0xcdc26886fb0692 0x25c24e86f1030e 0x403c806507d2) (w 0x136403242098062 0x82600080790412 0xca426881690429 0x1a8440d893b14f2)) (q (w 0x1ba43ed83f70d36 0x8243e08455084e 0xfa43e78031093a 0x1e403284d9012e) (w 0x82411642158002 0x85400083e90f9e 0x22845aa8bdc8413 0x15cc387888d1662)))) (w 0x42b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089179),(1,2150128559605563366727380833026052),(10,231464244330569),(11,140753260478620),(12,145138219417609),(13,145140366901257),(14,145140367032329),(16,11275534473),(17,13423018121),(18,13423149193),(22,56826261577624181586828754441673424900),(23,1148520721666203814),(24,16712024283),(25,7139678079222123952531103358697476),(28,1153061707843354811),(29,13691617436),(33,1153061707239088311),(34,14942214005766452543494),(35,13577839576126963171430),(36,414348759582015496),(37,113262516822174),(41,199020128329802),(42,9150409311109021220904),(47,13825851550),(48,16712024175),(49,136904030249129),(50,16711991515),(57,1144051208040030334),(59,169328817414163),(60,139654688211070),(62,53880096743465),(64,1144051206966288510),(68,1121523313090568328),(71,2029367050631957889032),(72,11437553313092523515929),(73,8539208913156592195588812284411908),(74,7646740798518372369754638820360196),(75,1121516718235394174),(76,1053952276182188086),(78,1148544912935313583),(79,10256632915856673923090),(80,15532730523847142105157),(81,10256777044239291965458),(83,8560329700476840362137),(88,1004420376862851223),(89,911226631667477253664429801478),(91,1724912746170343449),(92,844302915038301849454167556136),(93,83570937184261),(96,139654688751742),(98,9372067512209867350142),(101,193134968324319696343904960528),(102,1044962122311393487),(103,196819494035503),(104,871613163359315688320211320919),(106,33249260510064489745686564),(108,1845887458651552692312483112730628),(114,8560212598637439729800),(118,77077839584549566758142111),(119,119857237680279),(122,175925081907227),(124,7600905337914900496554),(125,126033911165978120862957574),(126,881516078029394644726121103366),(127,16711630906),(128,36574027852399111531708420),(129,129660688624812113319378964),(130,8781690619464139595927),(131,1153058409308037273),(134,9187446932590686437529),(136,66799940656189649328455816),(137,995399983804268701),(143,233653469503535),(145,15495544262687186960406),(146,963872585039921214),(148,7933045818130055897241),(150,76775607935975732257636522),(154,981886984623480922),(155,9187446923242824073249),(156,53880096743449),(160,140752119627932),(161,10805821592),(168,122609909481630),(169,126034132481866612198375459),(170,1747456580682645508),(171,66527702081604),(172,122609037009054),(175,581901944685080074225297572050),(178,2693539924120583716872),(179,9187518998431061581976),(184,1612358492499599401),(185,69823066997088299727077529),(186,111063963566259),(187,70126220825224439517225110),(190,6936836650513900095544186552582150),(191,933437922671012998271033540612),(192,140204444549336),(193,49182977485448430178298760753408245764),(194,126458468565094),(196,11806952137355204690022),(199,8191322758109136674969),(201,911231476299970653371658477607),(203,1387163117297377330),(204,25636626463),(206,140753260740795),(207,22817759300),(210,8707854109071696756923),(211,118761685827734),(212,17047683198),(213,9187383873398870581398),(214,139652607492189),(215,8560262140983932141704),(218,1148521271623344298),(220,7017978669840536462358482102829060),(221,202317522362413),(223,11437445250892131917846),(224,435579043755315770397467999636953747382290),(226,9187537021625664159913),(227,9187519004480791830729),(230,1121516718168285337),(231,8633932013241554550938),(232,1558296054712623175),(234,187473981136964),(235,1148554810150740167),(236,846779546229661850),(237,9187537022728397349079),(239,175929175818285),(240,126941195826498353548836900),(241,126034316908762856543010820),(242,1531323939065397302),(244,636378257441902125869734109334),(245,15906250926),(246,8523669595),(247,1153051812439998650),(248,1144051209985835101),(251,56630956449865),(252,6896247061624224093788341538963460),(253,1333126515751460900),(255,1058448729051619482),(256,11807060223746261581878),(257,136355146301539),(258,25636626479),(259,128452426897000134244384806),(260,136904030511230),(261,32439284269076),(262,9187523510828929720488),(264,8523276310),(266,36573400442429171468124164),(269,109961363914785),(270,1585384726779887702),(271,981884782848458815),(273,14462747309973788819462),(276,1121514518205505689),(277,11879694508),(285,139650460467263),(287,1950076232515371016),(288,1720514711068786742),(290,14362288135),(299,128656283115592),(304,1153061708111863994),(305,23623073871),(306,1121515067961434281),(307,8456454161),(319,1032557449865667722269186719750),(321,25704325207),(322,1441244249936347195),(324,109961364078664),(326,126457259802716),(327,4685720715242793648132),(328,1121523315238314152),(329,66527634784335),(330,569483248557709473859642834972),(331,128658296529007),(332,77077802691065819533222057),(333,8523628599),(336,1053959973971681366),(337,10134478903),(345,1071985919098577069),(346,8539149485081870257427216123166724),(347,186923151237171),(352,69825095827511),(359,117657945473110),(363,1144045712696787135),(364,107598382906308073802039302),(367,122106156644342787438133278),(374,50583642382361),(375,463921344053542952),(376,8560329705973794463902),(378,139654688358568),(379,69826371051542),(380,8486186877131021803575),(388,162730942472230),(389,126034501655466353759485958),(394,1387249430033743908),(396,50031134801945),(402,129207381754012),(403,745545),(405,574469468155680921612702646408),(406,129207046201527),(407,22952984583),(409,1468220762757857351),(410,1468229558850879559),(411,9187537021626872160425),(412,6174613524),(413,1585377032211759158),(415,8437737437064202232645785816793092),(416,8633895965198249590871),(418,13577857607018147070054),(419,14832771278),(422,109961363890200),(425,31133455808772301266649138),(427,1153061706232447158),(429,231464244936830),(430,9371909869722047004727),(431,20805238791),(432,25703538738),(434,1039893209746705806559329435652),(439,69824827342870),(440,1121514518205628585),(441,7382851657),(443,17780270328602092265278209970992627716),(444,1148554809681043643),(448,963880282695598166),(451,1058472920723677391),(452,113813077983403),(453,1585377030198493208),(459,968389381894693023),(460,50579682566152),(462,93089833923149201145905156),(463,616566079210716146711980859561),(464,119858982002742),(465,17181548747),(466,9371909843334975389718),(467,170982581428279),(469,53880029634598),(471,77380661353286779440382120),(472,77078208550965587411222734),(473,1657521482702315599),(477,1720568580225490976),(479,169328481959961),(480,1531350331774140518),(481,195720318345284),(484,140201558532283),(485,8781708649257959547050),(486,1121523315305275561),(493,2555858464789129534723152861593606),(495,122608902586519),(496,1121523314298642585),(500,16711901371),(501,119856968728666),(502,14027423944),(511,1121523315238051993),(517,103375185313601849047711766),(518,27985150020),(519,13355938164705535516714),(520,2089303612203088261587729672962052),(521,122609707712663),(522,131406606549150),(524,1121499123834806441),(526,69826169724950),(532,9408961002557383819454),(535,140753327833292),(536,210562651480090),(541,1153061708111732919),(542,1039908020453239810199916691460),(543,69825163034683),(544,11364014096900268933170),(545,537330661960730806152038891668),(546,8633977029992951595032),(548,126454038577244),(549,140754603065503),(550,119856968712213),(551,12987651852156495691801),(553,1144016572148678710),(558,22817759309),(564,981886981871714367),(565,1035911481138683928),(566,1035945574523011158),(567,1148544913472184495),(568,140753327833274),(569,1121514518205505662),(571,1035947774485659750),(572,139652943790294),(573,140753193615546),(574,140203773485214),(576,9445881503505467261111),(588,1148554809949610199),(589,851214418124865574),(593,8120827936),(595,900803494532415547),(596,9445881512302566924471),(597,61147063865267412328170725057044201476),(600,2545817330752501710854),(603,9187406393047214530718),(606,196819494387719),(607,1148554800016056345),(608,1144024264971354137),(609,1053952276182663240),(623,8560329705974935437503),(624,1121523315238166681),(631,15532482791228523544580),(632,1148554809748152473),(641,57490977024709205820747158910054563846),(642,210022157467775),(646,119686534117680802093465606),(648,23623065631),(649,23891632173),(653,1153061708313059515),(654,11806753969073981734936),(658,1148547663124029642),(661,136904097587401),(665,69826169856038),(666,13209309965288223506479),(667,69825901289551),(668,7181492297),(669,8458611582006521679414336656990212),(676,1531278305306198087),(677,20669825043),(678,23893278765),(679,8523669542),(680,69822882502625414641688712),(682,69521167570067170323136665),(691,28991832114),(710,9445854489604351402137),(720,279255615845826596),(722,210015244632123),(726,113812272791734),(736,1751918947952803844),(738,7971749568270409602663292363390980),(739,69826169569321),(740,1787947744971767812),(742,1805962143481249796),(743,1823976541990731780),(744,14794631044877875544068),(750,3547457),(754,3252489),(756,495455339551580233),(757,14610163604140780027908),(758,14794640053176776130566),(759,14942204997467551956996),(761,14351918195407746891782),(762,3449189),(763,14610172612439680614406),(764,28454961202),(765,28253634610),(767,28723396658),(768,3186967),(770,3252503),(774,3449113),(776,2302073),(778,3186971),(782,3514711),(784,3514715),(786,3383643),(789,23891632205),(793,3449129),(794,3481897),(796,3547433),(797,3186987),(798,3219755),(800,1153058409308414153),(802,3416379),(803,3416411),(805,196266852499492),(806,3449141),(809,3547445),(810,59380205125682),(812,3449143),(817,27985199154),(819,3219787),(820,215506963595273),(832,3318087),(836,175925887311897),(840,3187019),(843,463903750927867945),(846,15705358435),(849,53882244333604),(853,124258908332215),(858,20670013481),(860,1121523314298650777),(866,3514721),(871,75264192600716638376313001),(875,1121515067961319577),(877,69826169520169),(878,23623073823),(881,562164749229097570219611947317471586861060),(882,3416427),(884,139651399532613),(892,1121506819476496534),(895,8560329705973794521246),(896,1486237360290619461),(897,136902687924377),(898,195720318378052),(899,210019204644991),(900,1630362445917511754),(901,6107562057),(905,1387235141550932070),(910,1076488969238724799),(911,6912925769),(912,169328817692708),(931,1396185707433091094),(951,140204444598462),(953,58830784872498),(957,981897980142665818),(961,28253544518),(963,70730646913600100204798038),(965,572017632392757298),(1021,8560329690579088072873),(1022,7969961829224420925593),(1023,139654017630367),(1024,8120975410),(1025,14462598659850004201478),(1030,9187519002281500098761),(1032,15906726044),(1035,59380205166642),(1036,8120885318),(1037,3383607),(1043,196819762864166),(1044,14499483139698522718212),(1047,130307900022971),(1050,1769933346462285828),(1051,129208120131762),(1053,50583373946950),(1056,3481957),(1057,12483739699),(1059,3481959),(1060,2941239),(1061,255041945107304749733985255428),(1063,128653061865505),(1067,195720318345252),(1071,199018987479082),(1073,195719647010852),(1074,60480388128809),(1075,4026941469),(1077,188023401275471),(1079,19865600017),(1081,3514697),(1082,20669939717),(1083,53882244374569),(1086,66527836340304),(1089,3383679),(1090,25301082174),(1091,60480388161609),(1092,3547447),(1093,2924853),(1094,3416405),(1097,4899282964),(1099,2924885),(1100,117658147291287),(1101,3514709),(1102,3137657),(1106,986406529182982294),(1107,4058747620857481674793),(1109,2785285),(1112,69826236997680),(1113,17047027771),(1114,25636626511),(1115,227057674674255),(1118,8053252101),(1119,25636626487),(1120,170428463505446),(1121,170432825581606),(1122,230905965559888),(1128,15906717853),(1129,3514649),(1130,2548009),(1131,3416421),(1133,3416373),(1134,1445781935498248251),(1138,1148544913472209071),(1139,414375150746861588),(1142,202317522370607),(1144,69825901330505),(1148,1148521271623344282),(1150,196821105041446),(1151,196819494158374),(1152,196819964190790),(1153,196821105041478),(1157,66527366266918),(1159,202317522362409),(1161,56631023444018),(1162,1245189),(1164,71939794188723605458084010),(1166,64473561576999749137483089975401644036),(1168,1071985919501590726),(1171,3383639),(1172,3449175),(1173,69824827408446),(1177,15839232093),(1179,210015244214327),(1180,1396207697866973234),(1181,3481929),(1182,8120729620),(1183,25637544063),(1184,61146719064304150249773517953772339204),(1187,69825901084710),(1189,23958618180),(1190,3209999194948445978628),(1191,169328817618969),(1193,188023401275465),(1194,8560329705973257519272),(1195,855786745887121574),(1201,14315015698961427202052),(1202,27716763698),(1204,28186763326),(1205,8781690634857973596329),(1206,1004406083547447455),(1207,18790686742),(1208,1076469725167837367),(1209,3449161),(1210,20670013476),(1213,175925820317728),(1214,175926021677081),(1215,23622975519),(1216,175925551824927),(1217,210015244607591),(1218,170428463505430),(1219,170430141227039),(1220,8523251547150365376681),(1222,175924880646176),(1224,1441321209710395437),(1229,140202699579566),(1237,25636626491),(1238,1071985919098437788),(1239,75264155603631956639121576),(1240,3449173),(1241,7932955736241568293017),(1242,9408663734191960432790),(1244,66527030747172),(1245,9187302805307043135638),(1246,8560226109437798056007),(1247,1878217105560698884),(1248,196819964190758),(1251,23623073865),(1252,124259512541362),(1253,13691756731),(1254,22817767497),(1255,202317522370601),(1258,8120885270),(1259,202317387923497),(1260,188022327271449),(1262,172627486793754),(1268,10134429783),(1269,23623073817),(1271,753689),(1272,20669980701),(1274,162730472685576),(1282,140204444598494),(1284,1612349146650828835),(1286,441392899683663913),(1287,3449191),(1290,69822679760934),(1294,66527634972722),(1295,1121523864994128056),(1298,753737),(1299,111232982473814757773639728),(1300,65289669010057028514939032),(1301,169328817659940),(1302,279256165601640489),(1303,196819762864198),(1304,20737482802),(1307,175926021529625),(1309,9445854480257496055977),(1312,1148547113099706558),(1316,1044962122310475847),(1317,193520221102105),(1318,495452590436966470),(1322,51509674140279809373858833862454460420),(1323,15906439365),(1324,69824827482185),(1325,23891632169),(1327,3481969),(1328,194071184875561),(1331,1153058407294771353),(1332,69826371182662),(1333,69825901289545),(1334,8523669554),(1337,1058450378587521197),(1339,136901614297225),(1340,22012305478),(1342,1071985919434211494),(1343,1396176911071592495),(1345,8781713157805590569165),(1346,279256165601640484),(1348,8154316667875466035357),(1351,8523224525002509721750),(1353,59380809146418),(1354,1396149973305188390),(1355,1769972932907991115),(1357,126458199302230),(1358,25300885554),(1362,2785357),(1365,30830375736082308503060484),(1367,17181671533),(1370,3652793136153727483908),(1371,1153058409375260825),(1373,140203773452446),(1374,206724830806106),(1377,1153058407294886041),(1378,567647814387152177130372270150166603939844),(1379,2883601),(1380,195720318099492),(1382,180333329301511),(1389,4161232921),(1390,1058467972921155770),(1391,22817759257),(1393,8781690628810659405990),(1395,202317522141225),(1396,169328146489385),(1397,8560118008201522495624),(1400,8191327264458147291289),(1401,1612349146650714147),(1403,22817759305),(1404,2695449),(1405,1769965783800217604),(1406,210018935758907),(1407,195720318058537),(1408,24696963149),(1410,20669939741),(1411,2883613),(1412,900767758927708167),(1413,21475319839),(1416,1153058409308299417),(1417,128657222557782),(1418,131407411994782),(1419,8120926227),(1420,2454364694592251032806104697454596),(1423,8523364151435908800665),(1425,50581561819156),(1426,23623065680),(1430,188023938146383),(1432,22817767443),(1434,188022327042067),(1436,188022326992915),(1437,25234964487),(1439,1270064574820999191),(1440,22013345799),(1441,1071983720075550886),(1442,19864559623),(1445,190221618995229),(1448,175930383753241),(1449,22817767453),(1450,2785309),(1454,28253675570),(1455,127252061132348256254877746),(1456,175926021677097),(1458,29),(1461,1053964920902049951),(1462,22952468567),(1463,9408807852129016660127),(1464,24482445145825900224364548),(1466,10256777031044749778965),(1467,23622557717),(1470,9777116656828877504516),(1471,1148544913002389679),(1473,23891386409),(1475,229255355883570),(1478,22951944199),(1483,8523702340),(1484,210022426263679),(1488,175926021685295),(1489,53882244333618),(1490,1062180362358285082164988190740),(1491,66524480421908),(1493,180333329285137),(1498,1148544913002586302),(1499,3416099),(1500,3448867),(1501,745497),(1504,231454445895716),(1505,3023205),(1507,1040442027123564713),(1508,1342104577746755623),(1510,310768716663095302),(1512,1144050657008746559),(1516,14966595740),(1518,170849024859902946555495235588),(1520,1153061708111863998),(1521,53882244186137),(1525,162730472685604),(1528,1153058408234295449),(1530,1751954682080706564),(1532,1004406083547381919),(1535,1396185707164614694),(1536,13578199813512034140207),(1538,175926021586989),(1539,21475344413),(1543,1787985132394184775),(1544,140201558532279),(1549,5838675990),(1550,153933775577096),(1551,1121523315305283753),(1554,8707921675162345603239),(1562,252553672137058329290067722244),(1565,202317522083888),(1567,69824827285529),(1568,1585442998010216480),(1569,7382851625),(1571,175925887361063),(1573,14462490573459618586658),(1574,8486331036855090610326),(1575,1148548761762881719),(1576,12819243180),(1578,1121524415823708357),(1585,130857387475110),(1587,53881908641814),(1588,855784546461073431),(1590,20669898772),(1591,4899282969),(1595,1148547113099509926),(1597,12685025454),(1599,614082944691648866063893201048),(1600,841892324332669875820286836740),(1602,105015575642279),(1605,193141617527008043445176549380),(1608,8560262143732711194760),(1609,2883661),(1611,23690182676),(1612,23891599405),(1614,1071984270166999241),(1615,23891640325),(1619,21475344401),(1620,1153058407294886057),(1622,1603450796698271764),(1625,8560118009301235474568),(1626,69825565540402),(1627,60480388087881),(1631,210015244574767),(1633,1144050657277575288),(1636,1121523865061089433),(1637,1720563082667417631),(1641,1720501513976463487),(1642,169336066211899),(1644,616566079247609641456335503534),(1646,94909827262544455701856282),(1648,71939277553796449545289926),(1652,1071985367463542883),(1654,131406606360750),(1656,1153061707239121071),(1664,210022157435007),(1666,6369444169503699261784691501563908),(1670,11806952127454230577184),(1673,13577857590521580322922),(1678,9187334333253817671830),(1679,1035927976698961979),(1682,8486340027008492027963),(1684,69825901027369),(1685,1540357530760036374),(1693,210563859570730),(1698,59380205125687),(1711,113262516986039),(1725,441390150904635428),(1729,1121523864993865881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2108574 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x137a116c3f1163d 0x6b422740cd819a 0x4fc10587cf07d2 0x292a105c79f0106) (w 0x1f040b38065035a 0x1e7c3ed80790416 0x82c00a86c08417 0x57a00ac7db0856)) (q (w 0x2c943f6820907e6 0x30426c83e5093a 0x1b043ed8079018a 0x1cc00a842506b6) (w 0x1374260401580f2 0x2042c540c180f2 0x302040c01500f2 0x1e404084d903e2))) (q (q (w 0x5460f40818f3e 0x20603c808104f6 0x1cc3ed86e905dd 0x25c0d680810fe6) (w 0x5600a80790322 0x1ce24e8b1509a9 0x21bc31b86c5158d 0x115c1cc40798322)) (q (w 0x128a040c05700b2 0x2f204bc05900ba 0x148443e40bd8c22 0x41c04087608183) (w 0x1e143c482670b7a 0x31603c8765012e 0xc14338860d1839 0x9dc3b0876905a2)))) (q (q (q (w 0x16c02b805904f6 0x1e43b280970f0a 0x2be405f405b818a 0x1d8419080831756) (w 0x1641b883ff0ee2 0x1d9404b878500ae 0x5dc3b4405780f2 0x329c046832905a2)) (q (w 0x24a42ee84050806 0x1dd424586c10d92 0x31402c805d00ae 0x25c3c2805b09b2) (w 0x273202bc0790eca 0x1e402e84570172 0x16619080290056 0x1e1403c83710ec9))) (q (q (w 0x1643b8405b812e 0x1e14032877900b6 0x1de202cc057012e 0x9ec3b080650102) (w 0x1e1403c876500b2 0x2c9202cc057012e 0x1de402e8457192e 0x25c3c2805700ca)) (q (w 0x24a45b681aa80b7 0x2c940fb86c10ee2 0x16c041876104f6 0x1dd403c876500ba) (w 0x9c015829500b2 0xf401f80290082 0x1e1402b80650ef2 0x2df400e4027812e))))) (q (q (q (q (w 0x71200ec027000a 0x75c1d840298486 0xae24e853d099a 0x9d4612403d89b2) (w 0xea01fc27304da 0x1060e480e70706 0x2cc1be869102a9 0x1b1437b8435160e)) (q (w 0x1b7c507888d0c8e 0x10d202bc0270db2 0x10141be86a90c8e 0x2704401884b0cce) (w 0x29341988057019e 0x1d7401d838f0922 0xda202bc0270e86 0x9b42168c7f0346))) (q (q (w 0x15c3df803f04e6 0xc4c3f181f70fb2 0xea41d6856f07e2 0xec25084e708aa) (w 0x1fac2cd87f11022 0x34c5208001022e 0x16f428f81c90256 0x204427f896d0b6e)) (q (w 0xa9402084a101ce 0xc9202bc2e9054e 0x10dc226405981ce 0x1c3c44683f90c8e) (w 0x143452a405b8ae6 0x2cc4118886b0b92 0x9c3dc87dd1412 0x16c01f8245086e)))) (q (q (q (w 0x206c38a88470c8e 0xfdc005870d124e 0x34c2b9870f111a 0xfe2b783f1054e) (w 0xcd421a8a970cf9 0x1f7c4e382630806 0x249c362803f0fce 0x1c3c38687170c8e)) (q (w 0x11542b783f10ae6 0x13fc28f805700b2 0x408b84e71022 0x4ac069896d1482) (w 0xec1c784a10082 0xa940e482a701ce 0x27d43a6403f85d2 0x1b7c30e840880af))) (q (q (w 0x44007801311fe 0x44009890a80b3 0xdc4566405b8eba 0x230c3a6874f04ee) (w 0x21cc31c888913ea 0x1d7c47e86df0dc2 0x4400680130b7a 0x17602d80590eaa)) (q (w 0x34007813f0179 0x20613b835e80f3 0x1d540408a3b1681 0x21cc02d805d00b2) (w 0x12f437088890dbe 0x12f4370863900ae 0x1662488011001a 0x1d4a02bc3cd00ad)))))) (q (q (q (q (q (w 0x83202dc421064e 0x135c108874f079a 0x3c02d83270ea6 0x16f43af80590eb2) (w 0x2d0411f868e80b7 0x34007874b027e 0x1d5c018849d038e 0x17602c875900b6)) (q (w 0x1d3c040c08f0e99 0x8bc02e84e107fe 0x1d5c018849d1392 0x44006800f00b6) (w 0x163202dc0590eb2 0x1d3c118808109b2 0x3400784e1084a 0x1643ac805b0022))) (q (q (w 0x1d2c190816480bb 0x16c320875300ba 0x1d64006800f0026 0x4c584405b80b2) (w 0x16c3aa834f001e 0x1d2c21380568027 0x44006800f12de 0x4c3a980590eb2)) (q (w 0x2e32006c6090c5e 0x8c412e865d0c3a 0x44007800d0e9e 0xcba006c05b0eaa) (w 0x36006892700b6 0x136c1a18423014d 0x1c5431a8b44801f 0x46006875d0aea)))) (q (q (q (w 0x2d02009c00d1675 0x24ec493832f001e 0x1643ac87150e1a 0x4600980110e9a) (w 0x1d7400880790e95 0x5ec3d5400d801a 0x1084271401182de 0x212a009c5870b12)) (q (w 0x9c0dc4057804e 0x345624059801a 0x176013896280b7 0x17aa03cc0271051) (w 0x9c2f74081804e 0x25e01385d0811f 0x11600680270089 0x29e00680270bd9))) (q (q (w 0x2ce013800d0be5 0x2e600680270bed 0x2f600680271005 0x172205fc00d0b81) (w 0x3441a40c5801a 0x57e00685cc8257 0x2dc20b2c00d0b9d 0x9c58c416f801a)) (q (w 0x9c57d41a3801a 0x6b601384108357 0x6e600680270961 0x3f6006802701f9) (w 0x71600680270dc5 0x71e013800d0b89 0x3620ebc00d17e9 0x341206cc00d004e))))) (q (q (q (q (w 0x9c64041f1804e 0x9c00682d88413 0x9c0068bcc8417 0x340138c8a847f) (w 0x340138092848b 0x9c006894c8127 0x99e01384ee84bb 0x10f214ac0271239)) (q (w 0x9c4a042d9801a 0x9c15a42db801a 0x32e01380ca856b 0xb76006802706c9) (w 0x3ee013800d01f5 0xb600680270059 0x5fa175c027137d 0x34147417f804e))) (q (q (w 0x3461a428f804e 0x340138bdc85df 0x34013817c85e7 0x9c00683da82fb) (w 0x34013827e85f7 0x34013809484ff 0x9c006839c812b 0x3401381e2860b)) (q (w 0xc7e013833e83c7 0xc2e00680270615 0x4020aac02702a9 0x140a080c00d004e) (w 0x12aa197c00d004e 0xdda19ac00d004e 0x88a19fc027001a 0xca111c00d004e)))) (q (q (q (w 0x60a019c00d004e 0x340fc4183804e 0x9c10a41f9804e 0xa3c3d5400d801a) (w 0x2cc02e40278e7e 0xd4605f805c842b 0x30120afc15f0c35 0x1be43d34355848a)) (q (w 0x34a43ca835d011a 0x2b7c22b82d1130a 0xd6e00a87dd0fbe 0x5437c8491004d) (w 0x1f9c4a987d2804f 0x1c9c4d8854886bb 0xd7422b835f84c6 0x1cac36280270806))) (q (q (w 0xd6c202808d0bf6 0x1c9c32c89291362 0x342013c0151a02 0x6b448040d18d8a) (w 0x14b4476435d9412 0x18429187f486cb 0x12e41de870886d3 0x1c9c3928a0f0dca)) (q (w 0xdde24b85290b3e 0x2f21ccc13b0489 0x2d4428e439d8cce 0x16da1d8c0ff0596) (w 0xede0a8805f19e2 0x1e3c3d08c6f0f69 0xedc38e844a877b 0x11fa1e7c4290b7a))))))) (q (q (q (q (q (q (w 0x71437943db97f2 0x14a43b78014838b 0xe741be43f58a3e 0x52c0a7820686fb) (w 0x1440268150829f 0x81e05a83ea82a3 0x1e5c3818a250fa5 0x253c3cb4207840e)) (q (w 0x1f7436a8bf10ca6 0x142415783530786 0x16542cc80ff0466 0xf9429c87e9033a) (w 0xc84248820708aa 0xe7603b80be86a7 0xd6447e81450032 0x25cc50785e510c6))) (q (q (w 0x20415785f50c9a 0x145c0aa859b118a 0x542948cb70a12 0x118c23083530b7a) (w 0x13743e9832107ca 0x81c22a81910e7a 0xe7200cc7e70922 0x283c43188fd028a)) (q (w 0x231415785f50c9a 0x14240aa87970b36 0x14a43ee8cb71b06 0xd4c2de801514d6) (w 0x124422a873d07ca 0x81c23180190fce 0x32fc16a80b28033 0x231402e83dd0b46)))) (q (q (q (w 0x118c1338c990e4e 0x64439e852908c2 0x1f4c3818797040e 0x194c1044353802a) (w 0x1b4c36a889b11a6 0x1e5c0c8873d06a6 0x1ee2104c7d30e06 0x11cc65487dd097e)) (q (w 0x8241a9c59d0b7a 0x643e987030f2e 0x292420140198fce 0x82644189270b4e) (w 0x11a41cec3291255 0x136436780290ff6 0xcd2204c019093a 0x1af4379897f14b2))) (q (q (w 0x1274204821f0412 0x1cf43ee8b970fd2 0x1184231801909b2 0x541f28321040e) (w 0x29e452485a68813 0x1af424e89731106 0x2e5c24587e90d82 0x1e5c09f83e50642)) (q (w 0x6426c84091b06 0x8c0448015043e 0x6426c84091b06 0x1844434409869e) (w 0x16f401e8aaf0fd2 0x6410384550812 0x1c0c1a98796840f 0x2b8a1a9c2070fa6))))) (q (q (q (q (w 0x4cc0d0847f07a6 0x69c1f8832b082e 0x1f7421083710686 0x6426c87b9187e) (w 0x81c3e987030f2e 0x10720d0c353002a 0x2a3c3f487dd011a 0x9dc5e3833706e2)) (q (w 0x1f4c1a980150342 0x1f7200cc019040e 0x8220d0c7971836 0x1b6c33687e9093a) (w 0x81e00c87a9146e 0x235c44688db01f9 0x9cc0b48beb0c62 0x23412182070586))) (q (q (w 0x11340b0846101fe 0x1e5c1f588b30342 0x643d484d707c2 0xb6207ec0150fba) (w 0x1cf42948b650126 0x3f43f380190f52 0x342049c7dd002a 0x13fa068c9b11252)) (q (w 0x3f6121856f062e 0x6864eb8bc315fd 0x147c25785f51189 0x14240aa80fd03ae) (w 0x2d94449807f0342 0x1fa424e813502c2 0x29ac1f28b970fce 0x1f7404987d30642)))) (q (q (q (w 0x5400c87a90e7a 0x31bc08687968127 0x3f600c87a9069e 0x138413c85550269) (w 0x5ba09ac0150032 0x5c42b081210576 0x145c4b78689146e 0x182c33786d90dea)) (q (w 0x89c29481e310ca 0x5c414887e682e3 0x1f4c09a8797089a 0x24c3d4873d01fa) (w 0xa3a049c0150032 0x24c3dc87a90e7a 0x310a049c0150032 0x50207ec7e900c2))) (q (q (w 0xfd209ac59711a2 0x8c406a8a850586 0x138c55b40d5844e 0x1ee41f581719586) (w 0x643d4816101aa 0x12442ca8455055e 0x10bc1d185250fce 0x289a06ac0930b7a)) (q (w 0x75e5e086710dee 0xabc06a850902c2 0x1ea411380930b7a 0xebc3f340d58032) (w 0x5bc28f852d0a36 0x1bdc4c089cf13ae 0xae4078873d0ce2 0xac407f88f90f72)))))) (q (q (q (q (q (w 0x165c284816103ae 0x42c00c87a9044e 0x16f406a85990282 0xefc0c142078126) (w 0x18cc3268b831592 0x23e43dc82070bea 0x75c15882b901fe 0x1ea4113873d02c2)) (q (w 0x3c42cb85090032 0x3542cc81410216 0x1ea407e80930b7a 0x24e55e80198032) (w 0x3560d881e70365 0xd4207ec3e50fa9 0x3ba0d8c07f010a 0xba40e741098212))) (q (q (w 0x83c0c541b3809a 0x1a943298304839f 0x33220ebc0830d46 0xca453441e7884e) (w 0xe9c3a342078ffa 0x10dc03680ca8413 0x18940cc8205080a 0xfdc34d8883124e)) (q (w 0xfe407984368197 0x191c39389b108be 0x2484030420f8e4a 0x34439542918a3e) (w 0x9fc1fc40d18e4e 0x1aa4494888d0e4e 0x332c596817c84ff 0x9fc068859f040a)))) (q (q (q (w 0x28c44a740d1869e 0xc1615882811086 0xcae3c984571225 0xc161408843060a) (w 0x22ca176c45705d9 0x27343da41cd839a 0x1a407980e086a3 0xe9e56f838a86a7)) (q (w 0x20c3c943bf8032 0x59e270816687d7 0xd2c1f88105083d 0xd2e5bf899a820b) (w 0xfc420b85ab0531 0xa6632084210686 0x8741eb89bd0805 0x19c12d43d7890a))) (q (q (w 0xfd6062869484b7 0x60a094c3f10251 0x19345c18ae9160a 0x58439f85f50c66) (w 0x266a204c2310f56 0x23540fd44118a8a 0x18427382fb14fe 0xb3424d41fb8b3a)) (q (w 0x145c01985970022 0x98c0fd89cf0a12 0x19c436086f71302 0x89c11881610812) (w 0x299c56187ab0f76 0x115c14685bd069e 0x2d400087e70e7e 0x14004819a8023))))) (q (q (q (q (w 0xc0408d8306800b 0x962019c5570446 0xcea08dc17b059a 0x24fc267417b89ae) (w 0x2fac3de8169093a 0x21042ce824114b6 0x18d432886c502f6 0x5ee2ce82410c9e)) (q (w 0x7ee00083e908a5 0xf940fd870b0f71 0xd4219dc27b04b3 0x271c1a8c6c11362) (w 0xac45164409869e 0xfa43d9823b1086 0x1e8411384090742 0x1ef41b48c428813))) (q (q (w 0x7ee13d81fa8837 0x1ecc11d88430b41 0x1924441817a8847 0x7ec1d0827b0f42) (w 0x2e0c28b832e82f7 0x1c942fa8bc10c8e 0x1eda197c1610e4e 0x135c4aa80d10686)) (q (w 0xcbc12084b3093a 0x106c2208251046a 0x5842a585710f82 0x225c65640d18f42) (w 0x8d412482f307fa 0xe844a542498a96 0xcbc5c181b0865f 0x924127854b05e6)))) (q (q (q (w 0x109c06882b90576 0x5ec39a83a10f72 0x7ec20487b502c2 0x9263e0827b0f42) (w 0x1e840b0832f095d 0x9ec0fd8249092a 0x10dc28880e08493 0x18c431b86470d8a)) (q (w 0xc8c02e81830c2a 0x34415c82bb0492 0x108c0bd82810a96 0x10243da842702c2) (w 0x89c05a87350f82 0x1ee41d0827b0f42 0xc5425640d183f6 0x2fac31888d711b6))) (q (q (w 0x12440b0823502da 0x78c64c81b082db 0x40a0bdc32311ae 0x20407a813d0576) (w 0x193c32888411932 0x179405f854b00fe 0x19bc0cd801b0bc2 0x89c191817b0c62)) (q (w 0x12440b686a302c2 0x1cd41a78b110f76 0x16f40fd83a1016a 0x9ec3d0816101a2) (w 0x2d419d87b4816b 0x1941d088f0816b 0xcd205fc7c10f76 0x118c52f86c512fe)))))))) (q (q (q (q (q (q (q (w 0x10fc394872b08c2 0x1cd43db8afd14b2 0x1ecc0e687c107ca 0x1ae43da85bd07d2) (w 0xd4424240d1816a 0x1ed41f280d10742 0xa068c0b50d72 0x145c03483b901ea)) (q (w 0x10dc2198b010ac2 0x171c1e183fd1206 0x297c2ee822715e6 0x26c450780a10c8e) (w 0x1ca439687a10bea 0x90438187270e4a 0x14a43dc83a10f6a 0x3443dd8065017e))) (q (q (w 0x2fe39a85bd0f82 0x1c7c3dd810704b1 0x109c21287b50f6e 0x2d605a80bf0b12) (w 0x1e3c03283a113dd 0xfa41d040bf816a 0x19c4360820113d6 0x1e3c39a834f04ce)) (q (w 0x2b6a068c191016a 0xe841f487b30476 0x1ed41f2832111ce 0x1e3c09f808301a2) (w 0x262068c59d016a 0x1f0401e829900c2 0x1eca04cc0bf01a2 0x27bc1d083e904ba)))) (q (q (q (w 0x1edc05a878f0e6a 0xef204cc099017f 0x287a068c099016a 0x26405a84d704fa) (w 0x75a05fc0d1017e 0xe8439a81e502c2 0x12443d0878f00ca 0x26405a80bf0f76)) (q (w 0x2d60b7848a8133 0x88405fc04505bd 0x29c1ec829281a3 0x704071861b012e) (w 0x51c08c806903ea 0x191439e828b13ba 0x3dc180899112ea 0x8cc38788db049a))) (q (q (w 0x24c38c85dd0606 0x1a615880190fd6 0x25e39e8b770169 0x5bc2b184a50cc5) (w 0x58c04b80f705fa 0x1b1438a8a5f0e7a 0x236c12689750e2e 0x8cc15880930e1e)) (q (w 0x1a603482c70592 0x7fc152810904e5 0x25e1218213042e 0x29e15682bf01dd) (w 0x261c62540b5854a 0x12e40a281ad0256 0x17a071c4910976 0x72c0e480410712))))) (q (q (q (q (w 0x3be10c8cec8083 0x3e207ac0690f8d 0x2faa053c243014e 0x8dc58240f782c2) (w 0xfec1cd805d018a 0x243a07cc3f918da 0x1ea42bd871514be 0x29043f4851f030e)) (q (w 0x643f58c4f05ca 0x40c4f482728207 0x151c02f80ed0fba 0x11bc12182e5189e) (w 0x40e07a80190fd6 0x3da07ac2e501e9 0x1fac2bb87150c6a 0x61c3d481690032))) (q (q (w 0xf7c55d8c628213 0x1f1c12182730266 0x54407a810900d2 0x6ca07ac1030696) (w 0x22140494103825e 0x313c0e5899a8213 0x6ac3344119836a 0x24ec20683590202)) (q (w 0x1c3c38a816102c6 0x15cc1f289b902ae 0x312080c3210922 0x1cf4080412f846e) (w 0x1222080c0190fd6 0x2f409d89810ab6 0x1ee439e851500f2 0xba43bd83b505ca)))) (q (q (q (w 0x8c408d893305ce 0x1a43e382e50f72 0x1b14386881b0a12 0x15d438c85dd0e2e) (w 0xae415780190fd6 0x5fc3ee41458576 0x16ec3dc899b0236 0x206c39e804111f2)) (q (w 0x1f1c0e585750e1a 0x54600c87eb00d2 0x54427f848f1001 0x223448c82b702a3) (w 0x166c22a85750e1e 0x643f580690f8e 0xbfc2464157855e 0x1ee408d816f0ac2))) (q (q (w 0x45c01f822f0486 0x11540ab851f08fa 0xae415d81450b36 0x1a43e3873d055e) (w 0x1c5452f85090fd2 0x1c5c362870d1036 0x51600c87eb0aea 0x101a0abc18f0899)) (q (w 0x38c0338801037e 0x46c0ab87dd012a 0x90c5d3824b0f72 0x11f401f856d045e) (w 0x236c39e851f0b56 0x206c38a88470e1e 0x1f1c2cb870d124e 0x142400c87eb00d2)))))) (q (q (q (q (q (w 0x1f1c0a8891880cf 0x25600c87eb00d2 0x1f7440c86dd0359 0x8c429a87b90232) (w 0x2c5c04a8565046a 0x1cf42cd845500ce 0x211c28480690f8e 0x177438b86c50e2a)) (q (w 0x643f585750e32 0x310409d81ac80cf 0x25639e87dd0806 0xcc0fc848315cd) (w 0xbac28b8c410f52 0x72c0538b55136a 0x313c04a899b08ea 0x8dc11885350f72))) (q (q (w 0x1cf41178565046a 0x211c52f870f111a 0x1b1438689270e2a 0x15d438c85dd0e2e) (w 0x643f580690f8e 0x26b424789648067 0x1f1c15f899b0396 0x56c062409580d2)) (q (w 0x1f7459c8b770102 0x249c3f4873d012a 0xe3c38b86c50e1a 0x2e9c03487c71396) (w 0x1c3c46d824b03ba 0x51400c87eb0aea 0x51403380330b76 0x2dbc3ee40338fd2)))) (q (q (q (w 0x12e43dc8169035a 0x8dc11885350976 0x2a741178565046a 0xcc28f847d022e) (w 0x1c5442387e90e7a 0x1fac2ba87190bba 0x68a019c1450032 0x155c09d83b51412)) (q (w 0x77c3bd87b90442 0xba417283010606 0x51401982c305ce 0x1c5438c88470bba) (w 0x1a43e3873d0aea 0x4043e980190fd6 0xe0c27f40338fda 0x1f1c4e5882f0942))) (q (q (w 0x27c405f406780d2 0x45c1ee8245180e 0x147c23e855d0abe 0x1cf44e5838f00ce) (w 0x1c642ee870f11b6 0x15d438a8a5f06ca 0x1a43e387e90066 0x19e3f680190fd6)) (q (w 0x1ee403d8a090255 0x8bc12182bb174e 0xf8c1ee8245017a 0x15742af8117007e) (w 0x211c39e851f08fa 0x15d438a8a5f06ca 0x643f580690f8e 0x2c1403f820a80f7))))) (q (q (q (q (w 0x1c3c46d88d7174e 0x25600c87eb0aea 0x6b409d81210605 0x4643ee8403080a) (w 0x8d411b82310f72 0x1c34493873d012a 0x297c1b287190bba 0x1a43e385750e2a)) (q (w 0x1ee03d80190fd6 0x124425682470cc5 0x1c3c46b806700f6 0x1fac3f480330aea) (w 0xfd2019c7ed0032 0x13b4413837b0292 0xf7437288470e12 0x304387871507c6))) (q (q (w 0x19e24b85750a42 0x1ee00c8a1d0fd5 0x1cf403d823700cd 0xcc28580190fd6) (w 0x65c0d8893c8067 0x22343318aa5001a 0x235c2a68bb711b6 0x8c42bb870f11b6)) (q (w 0xcc3f380f50f72 0x1fb400c87eb0e7a 0xce035825a801b 0x1da033c1090019) (w 0x25bc0d580a30572 0x1ac58b80a280d7 0x2f405c860512de 0x236c39e813f0776)))) (q (q (q (w 0x1c5c36288d30e1e 0x24c38688830332 0xb4416980190fd6 0x1ae200800d00ce) (w 0x9cc3d4816901ed 0x1ac3cb80a91366 0xb0c04987150c6a 0x87c03487c70486)) (q (w 0x27a034c00d00ce 0x3e4302807f0106 0x22dc5db80b30172 0x236c446873d13aa) (w 0x1c3444181990e1e 0xb4c00c87eb0126 0x1a43ee806705a2 0xaec126400d801a))) (q (q (w 0x19e29388ec8033 0x1f32034c0150ff1 0x16f4254406b81fe 0x1c004825080ef) (w 0x310c38187aa80f7 0x115c4f78799051a 0x18404ac7ef0127 0x10dc29d84328147)) (q (w 0x24a43238457139a 0x1c9c392820f1362 0xa8417b859f117a 0x1841408571001a) (w 0x11145dd800c8183 0x13841f886ab091e 0x59c10640c18182 0xc741eb40e389ae))))))) (q (q (q (q (q (q (w 0x26c449486c507ee 0x115c2cf87270e56 0x3e6030802101eb 0x4060468bbb0749) (w 0x38c07c8277151e 0x3406083e109ae 0x52060c0610486 0x28e05180f983da)) (q (w 0x30400a4109801a 0xa40c3802f0183 0x1da014c27707d2 0xa32017c5bd033a) (w 0x5a41618457128e 0x3413b89bb04da 0x14a417b87d0822f 0x115c146845711e2))) (q (q (w 0xcb408b808d001a 0x42400a824304ca 0x18c014802f07d2 0x29cc1158cb28233) (w 0x90c0618aeb04d2 0x9dc121842b022e 0x4642be80150832 0xbc1f48109033a)) (q (w 0x69208bc0630052 0x32cc1f3837f06c6 0x166c15e89cb18f6 0x51622b800c8243) (w 0x10dc03a80d30229 0x2044417814507f2 0x1c944d886470242 0x168c25b81430e4e)))) (q (q (q (w 0x90c13682c305c6 0x3400a841904ee 0x4240ce81190afa 0x18c014802f07d2) (w 0x1f7a090c1170e06 0x54600a836f01f2 0xd8c1b383830349 0x8ac65989cb105e)) (q (w 0x5441618a73054e 0x106413b800d0486 0x4240ce81190afa 0x18c01483e9005e) (w 0x1c0c0908899011a 0x31ec6594117822e 0x7ac6594121857a 0x484192859b006a))) (q (q (w 0x45c1b88d830046 0x4240ce81190afa 0x10640318029005e 0x302011c3e904ee) (w 0xefa014c3e906f2 0x1cac4d886c508ae 0x1dc00a8b990e4e 0x4341f4800d0052)) (q (w 0x28a2014c32d0046 0x11fc18787fd078a 0x14ac3558b6b02b2 0x108401183e907e2) (w 0xa4071832d00ee 0xbe47882888053 0x1c9c49481ed1a55 0xa404682c30b46))))) (q (q (q (q (w 0xfa400685bd002a 0x255c0e5818c806b 0x8c1f48243016a 0xd40b880ae8213) (w 0xd6014802305c6 0xdac0ce804f068d 0x160c53b857f015e 0xc3401a810904f2)) (q (w 0xa401184e30626 0x20440e58112806b 0x90c1398c25031a 0x26c40f683c08227) (w 0xb9400a85a30e4e 0x15fc0ce81130586 0x15bc01a8c4d04f2 0x8c1f4800d0486))) (q (q (w 0x20bc27f40358942 0xbdc098851f054e 0x2341c08899015e 0x5cc28c8ce08227) (w 0x1cc58a826909fe 0xc4c18b8113014a 0xf52039c49d0486 0xde01b83ed062e)) (q (w 0xdc4088a830075 0x131c171804b0566 0x1cc137826d098a 0x16f42bf801508f2) (w 0x135c1f4849d0486 0xa0c53e40378046 0x17c00a853f0b46 0xb8c17082e504be)))) (q (q (q (w 0xe8c27f40a58586 0x502089c9cb105e 0x31a417b41179512 0x45c089851f098a) (w 0x16240528be1002a 0xfa4011842b0702 0xdc0ce84d7093a 0xa401a8243106e)) (q (w 0x45c2628112814b 0x67424e824304d6 0x50408781108233 0x11e429f80730226) (w 0xb84172805f002a 0x29413c811905c6 0x135c0128037033a 0x90c01a8837093a))) (q (q (w 0xd61f480290046 0xbc429f83130999 0x20dc24e803505c6 0x28943e840378486) (w 0xca4148407388ae 0x24a444184030b3e 0x3472052c6c10d7a 0x27bc202838b011a)) (q (w 0x29422b800d04fe 0xfa4006824300e6 0xea41d689ae821f 0x16040ce81171396) (w 0x9b413984cb035e 0x327429f80230042 0xac00a810f07c2 0x12741f48029006e)))))) (q (q (q (q (q (w 0x147c08080350486 0x5408783e1193a 0x3424e80370056 0xde01a83e90052) (w 0x32443ff85810085 0x15bc209830d01ca 0xa9c27d81091396 0xa41218899016a)) (q (w 0xd40f38021006e 0x9cc1f480970046 0x26c40cf40b58486 0x169c1b68727063a) (w 0x25c402f8015078e 0x2d416182e305ca 0xfa401b800d031a 0xd40f380210a3e))) (q (q (w 0xb8404b40b58046 0x2d61f480b5012f 0x1ca452f81ed008d 0xb0c17280150b4e) (w 0x11e01183e9001a 0x10ac0c087ff015d 0x11c139895704f2 0x147c04b818d016a)) (q (w 0xdc01a80230486 0x11da04bc3e90052 0x9cc13c81690a9e 0x1cc17b808d04da) (w 0x14a423b40af801a 0x29c13680b584f2 0x90c0c680510396 0x255a053c02307d2)))) (q (q (q (w 0x5405780a7016a 0x29e1f482430ede 0xdbc04680b51899 0xb94023801500e6) (w 0x3412180a70586 0x3d2023c02307d2 0x1c9c4d883c10a52 0xb0c17280150b46)) (q (w 0x8c01083e9001a 0x3d42948448814f 0x1dbc00a802108ae 0x25c02381e7014e) (w 0x8c0068035006e 0x10a010c3e90052 0x40c20a40238b7a 0x16f417285b50046))) (q (q (w 0xa41f482430182 0x1dc05140238042 0x841f4800d0046 0x153c52f83448043) (w 0x540308b990e52 0x107c21280ac8047 0x21c08a4029882e 0x135401480270286)) (q (w 0xd611780990096 0x9c01bccd90999 0x49c1cb8115010e 0x26414f8035009a) (w 0xd611783e90042 0x10e43238725117d 0x15bc01a82a901a6 0x141c1ba83170622))))) (q (q (q (q (w 0x163c408882f07b6 0x16f400a80210132 0x15a01ac3e9001a 0xd6c5ff84050a6e) (w 0x196449483c1122a 0x9c68087271362 0x24aa021c0150132 0xca419e807305a2)) (q (w 0x10a023c099006e 0x3404c80470462 0x8a41464047802a 0xf0414784570f56) (w 0x342fd84910e7e 0x3404025c7271362 0xda026c0150132 0x15bc117804d0692))) (q (q (w 0xfa4010804707e2 0xd40e580378b7a 0xd40288046806b 0xfc42de83e90042) (w 0x4b202bc4a10ade 0x20bc010805709ee 0xa402140578b7a 0x13c1e983d10a7e)) (q (w 0x255203bc22f0ada 0x5d452b8c550e06 0xcf42018072812f 0x45404380970652) (w 0x24a407382a9024e 0x167c2a0872700be 0x204425085190086 0x3400a858f105e)))) (q (q (q (w 0x13dc27a851f045e 0xfa42de805700ee 0x295c0ba40878042 0x28e2b68349101a) (w 0x21c051804b0b3d 0x13d427b807707b6 0x8404c882f0a3e 0x8bc1f485bd002a)) (q (w 0x14401b404b80ae 0xd6250804b006a 0xfa4010822f0099 0x73c64282a8806f) (w 0x146c5a180368097 0x2044085804b0942 0x20bc01a819d00c6 0x1dbc02340378042))) (q (q (w 0xc4428381cb053a 0x12c25083e909aa 0x67403188110216 0xdc010882f006a) (w 0xa741e583c88097 0x12c02185b5140a 0x12841f48021006e 0xf2201bc22f006a)) (q (w 0x84021404b8a86 0x2cd402d404d87d2 0x10dc10e80bb138e 0xe7403940518c8e) (w 0x1b140288b11012e 0x1c9c392872b1252 0xa042b8804d0b52 0x128407885190042))))))))) (q (q (q (q (q (q (q (q (w 0x13d428f822f08aa 0xaa402580150586 0x674085882f09ee 0x3401b8811006a) (w 0xf6c051404d87d2 0x13dc27a83e90aa6 0xf4c1e8802880a3 0x12c0268051009e)) (q (w 0xdc27b82a90432 0x42c41780210ada 0xa64088035033a 0xde1f48021008d) (w 0x195436581b910ad 0x11e118849112ca 0x1363ef801105f1 0x10cc06d839306f9))) (q (q (w 0x195435b811f086e 0x124411e85fb0bf2 0x139c04c804d008e 0xed40788509001a) (w 0x13dc01b83af0792 0x7642b783f10556 0x42c1f48029022e 0x204425084550042)) (q (w 0xd40ce8063105e 0x2c0048d7a8053 0xde248807c806b 0x2cc1228155144d) (w 0x1bd408d898710d6 0x3ec32b866f0d52 0xdc3d388671646 0xd624880350462)))) (q (q (q (w 0xde00680f90132 0xda021c4b30085 0x26411880430b7a 0x165c21782af071e) (w 0x26411880430b7a 0xde1f480290042 0x18641a9801901c1 0x10dc036811d018a)) (q (w 0x22f40a6864d0c8e 0xa6c50a87270e4a 0x5411888bf0422 0x8404c82810ae2) (w 0x10ba00cc3e9001a 0x16f402685250746 0x8404c80370032 0x62014c02907d2))) (q (q (w 0xa4031819d0b7a 0xa61f4800d08ae 0x16da01bc3e90289 0x16f428d804b0822) (w 0x6601b80188087 0x141a014c0290086 0x135c2214037839e 0x2c404585870b12)) (q (w 0xce2021cbd904fa 0x8c4633404788ae 0x12c43b87a68097 0xf7c0998abb19d2) (w 0x21da025c457011a 0x20ea027c7a71626 0x127c4aa405188ae 0x160c02780510652))))) (q (q (q (q (w 0x1d402580c9018e 0x942618457008e 0xafc5ec80431622 0x8404c818b026a) (w 0x27401483e9001a 0x642de803906f2 0x210411f84ac8073 0x124c59185f91746)) (q (w 0x3422b83410462 0x2640068457059e 0x14241f480290042 0x41c2cc8595055e) (w 0xde42de803900c6 0x7f419f40398032 0xb444c88c070122 0x1f843ca885f00a6))) (q (q (w 0x1e6a021c23110ea 0x10c4ec85fb0926 0x1b94494864d001a 0x2ffc39685dd0e4a) (w 0x167c39386590462 0x5401480610062 0x10e01080990b7a 0x121424383e50435)) (q (w 0x8c409c832a808f 0x2fc42cc82af001a 0x642ce85bd08e6 0xa434e80210132) (w 0x24c03183e90072 0x1841f4800d0072 0x273412b404b8052 0x226c21286d71a26)))) (q (q (q (w 0x198c2ff879b0dea 0x12c118845717c6 0x1a74010809900c2 0xfa400680390052) (w 0x93450481b08097 0x210442386531932 0x229c2fc85670e66 0xabc4e5838f0462)) (q (w 0x642de8011026a 0xfa4030869d0132 0x12c01080390052 0x4c2de8018809f) (w 0xe4010804f04fa 0x954202404b8096 0x32d439380231252 0x5416887870b46))) (q (q (w 0xe434e80210132 0xd2011c04b0052 0xabc4e5804d071e 0x2642de813508ae) (w 0x12c01480390042 0x8e01183e9001a 0x26c06b813b0245 0x594022808f0666)) (q (w 0x28245e486430d02 0x47c42f81bb104e 0x17e437386f70db2 0x2a4c3b985fb0cc6) (w 0x4d44e5838f0462 0xf3c2de82c3076a 0x26414080190852 0x12c01c869d0042)))))) (q (q (q (q (q (w 0xa403083e9001a 0x1f5c38183408033 0x843f085e908ae 0x8c1f4800d0096) (w 0x351201ac02900c2 0x26401a80190016 0xa401c869d0042 0x3401c80948033)) (q (w 0xa6014806107d2 0x8c42de80270085 0xa400c85090b2a 0x2641f4802300c6) (w 0x6601c80210096 0x6421485ad079d 0x645b080fe8043 0x6407f8d1f11ba))) (q (q (w 0x193438940238f56 0x1e62013c0190ce2 0xac43448d0d026e 0x9c3d5801901fe) (w 0x1e32011c0250046 0x20c1f5804714c2 0x8cc15884571646 0x4006801901fe)) (q (w 0x4342de843b00c2 0x9e00c8470804b 0x712014c01905e9 0x1e9439c89cf0926) (w 0x115c19382570fae 0x115c248828c806b 0x10e09e83988073 0x1cac4d886c5074d)))) (q (q (q (w 0x5400c85050e4e 0x3422b8065001a 0x10ec215404580ca 0x33c1be40478b12) (w 0x37424885f9108e 0x10dc24282630722 0x2d7435b86c10866 0x6407f80990472)) (q (w 0x4006404b88ae 0x14606c8438809f 0x14e00c8d2501fd 0x15e13b84d902ed) (w 0x78202dc64d19a9 0x5bc3cd850f02ba 0x1a416382870056 0xa145858437164a))) (q (q (w 0x19c435b86c10762 0x2d943c6822700b6 0x15c405d82b113de 0xae00c80ff0466) (w 0xaa02dc2b11645 0xae1f084d71952 0x168c495835f1969 0x5416782cb014a)) (q (w 0x135c119802b0b7a 0x115c1f0801901fe 0xc419b80288057 0xae015800d0002) (w 0x3422b8327094d 0x6407f80290002 0x18e015842b079a 0x98408380610069))))) (q (q (q (q (w 0x3fc000800d0b7a 0x24ac03940358032 0x33416b8add001a 0xca426483d10586) (w 0x224061805704e2 0x13640c383cd073e 0x9e401a80150052 0xae015801900c6)) (q (w 0x115c4f7846b0f19 0x6407f8065001a 0x1e64654832a806b 0x8cc22b89ef0b7a) (w 0x6407f8065001a 0x14a01ac02b006a 0xd400a89ab06c2 0x6407f802b0466))) (q (q (w 0x2c9464c816e806b 0x1afc420811f0dba 0x1424248830b0bf2 0x16f456180270e72) (w 0x7dc5b281ed00d2 0x6407f82330ae2 0x1940068457006a 0x1c0c23640538056)) (q (w 0xd400c802b0fa2 0x3fc11980531226 0x19400684570032 0x1c0c07e40538056) (w 0x4400a88b3087e 0xd400c80ff00a6 0xac032800d08ae 0x2bc40f485888057)))) (q (q (q (w 0xd613b80a9084a 0x11e013804703dd 0xd2437f80ab1149 0x34018849d070e) (w 0xc2029c02b1776 0x115c02d405783b6 0x20c0298057001a 0x6407f82330056)) (q (w 0x145c0d8889280a7 0x28340d084950a2a 0x1e4c1a682b107ca 0x8cc05d80530f1a) (w 0x13840b380e30ae2 0x14e00c80ff0056 0x6402285bd008d 0x11613b805300ca))) (q (q (w 0x541468529040d 0x115c0228425006a 0xfc40298065001a 0x9403440358056) (w 0xd4011810d005e 0x3422b802b0ae2 0x1202011c05300ca 0x19401580190b7a)) (q (w 0x108413288b300a6 0x6407f802b0046 0x14a4248878a8047 0x334c39685dd0312) (w 0x8c00a823b1086 0xa8c0d340258032 0x26400a84210686 0x22cc11480250046))))))) (q (q (q (q (q (q (w 0x11ca012c01901fe 0x7c2015c0250b3a 0x1bdc32b86d90766 0x2d7433183ab0cca) (w 0xac434b87330922 0x6407f88430022 0x9c28480230132 0x162413e80010b7a)) (q (w 0x108401185bd0c82 0x11ea008c02b004a 0x9600080190b7a 0x26ac07f402b807a) (w 0x1fc0e0402f8032 0x2c144c889dd0516 0x19145db85dd049a 0x1c9c392872d0c9a))) (q (q (w 0x3401884e7005e 0xac456d834d0582 0xac00a823b07fe 0x8c04c88430022) (w 0x92015c01901fe 0x9601580290932 0x4401280650309 0x1c9c01c85fa804b)) (q (w 0x4442180150e0e 0x12cc032800d0046 0x2fc200ac019004a 0x44182402b8b7a) (w 0x942598065001a 0xac00c802301fe 0x13c413e402b802a 0x16f4015801309c6)))) (q (q (q (w 0x12cc0088023002a 0x139c0254011804a 0x4401184b30042 0x4e0148001001a) (w 0x8c04c84570099 0x56000800d0022 0x16f401383af03dd 0x400880230032)) (q (w 0x4c00a40218052 0xbba009c0210052 0x82404d82c5056a 0x17741588c470e4e) (w 0x4c0c889370e5a 0x19644218bff00f6 0xac4326872102b6 0x8c04c801901fe))) (q (q (w 0x2dd409586028043 0x1cb405b85dd1616 0x934019807b126e 0x1934390815b058a) (w 0x196407f87470562 0x8c04c80191086 0x3fc16289690042 0x8601180990032)) (q (w 0x1f4454d8509102d 0x16f43818107004e 0x8c00080131086 0x1e54012c0110032) (w 0x22f418f40278022 0x29343318c670662 0x210c38180150072 0x19c44be80270026))))) (q (q (q (q (w 0x112c28f8099058a 0x8c2de8357076e 0x3fc000800d0022 0x15c401080690032) (w 0x198c36c835c8053 0xa439881890922 0x277406f8b0b1086 0x9c18082210cca)) (q (w 0x264162867112fa 0xd5c1db844b0a3e 0x3400880230b7a 0x6407f82b10002) (w 0x9e2b8802100d2 0xcfc0de845900a1 0x41c427873100b2 0x8842de8027007a))) (q (q (w 0x301c4bd8301044a 0x1adc145897d1616 0x4c42186650ce2 0x3404c82b1058a) (w 0x15c401080690002 0x600c80ff0046 0x4c42184d916bd 0x196454a81691252)) (q (w 0x8c04c82c50002 0x52009c01901fe 0x210c3c185fb096a 0x2a542b8802100d2) (w 0x26416280010cb2 0x4c00c80ff0046 0x26416281248003 0x4400c80ff0046)))) (q (q (q (w 0x1a400080250002 0x6a4000c5710042 0x4e24a802c8023 0x1e7200ac0010fe1) (w 0x43f140198002 0x8e00087d88043 0x1fd2012c0010f7d 0x42df40278002)) (q (w 0xae00087428053 0x152016c0010f5d 0x4661402f8002 0xce0008cdc8063) (w 0x80a01ac00117a1 0x5240e040018002 0x301c180806d03a6 0x19142ee80330516))) (q (q (w 0x84450a87250e5a 0x1ac01289ab0562 0x30ec01140339086 0x9c69d89828073) (w 0x262201ec297002a 0x2f1c2a880d518a2 0x3bc20f4045830e 0x9c42b583491686)) (q (w 0x112023c187151e 0x11a00fc01f09b6 0x11613a80a907e2 0x2c8a023c00b05e5) (w 0x1414a404b81f6 0x13629482d8800b 0x32028c3ef0019 0xe14006405387e6)))))) (q (q (q (q (q (w 0x15e1c6800c80ab 0x3202cc4650019 0x3a4006405b81d6 0x18e233800c80c3) (w 0x912006c4510019 0x2a5c219406588b6 0xe5409d8483017a 0x19622c806480d3)) (q (w 0x16ec47280ed00bd 0x9a02fc34b176a 0xd2c082406d8a16 0x852039cc110a8e) (w 0xb203ac13d0276 0x2b6c35a8019008a 0x1de218859e808b 0xc6a02fc07300bd))) (q (q (w 0x1ce24f834907e2 0x18402980570019 0x15401d405780c6 0x9d400f403b89fe) (w 0x1561b4859e803f 0x1d2030c061054d 0x121c242826307c6 0x17e121805e80eb)) (q (w 0x1ee06788490235 0x10ca03ec2c71741 0x158c03282450726 0x1bd436c86550766) (w 0x12442ff86210cc6 0x88c198890080cb 0x14540aa80790166 0x2d2c64c816f00ca)))) (q (q (q (w 0x18844208b0b00fa 0x17fc2fc866f0db2 0x8cc01580210cc6 0x19600a84910562) (w 0xea03ec235025d 0x5542af403b9022 0xb3404f407f848a 0xf0a043c6010166)) (q (w 0x2cc03c81550646 0x26c1774089817a 0x944c288c1051e 0x29f2045c02b006a) (w 0x117c5a9408f8686 0x24e289805c8123 0x66445a8bb70345 0x235c46d854d040a))) (q (q (w 0x1c3c46b8c9f012b 0x15dc008870d1106 0x142c3a08094812f 0x15dc38688830e1e) (w 0x4204bc011012e 0x11a02ac09700aa 0x1074583866300de 0x51c039806f8042)) (q (w 0x1c1425681bb063a 0x1b94275837509da 0x1cac2fa8a5f0d8a 0x15439387250e52) (w 0x9c1b4806d0002 0x1ba039c011012e 0x1cac0a482250d8a 0xf44588b970e4a))))) (q (q (q (q (w 0x125c03689830a66 0x2e9201ec027002a 0x2f2438080850576 0x18f433380790356) (w 0x6ec19980430cfa 0x209c20787090abe 0x297c382862b145e 0x1cac2fa8a0f0dca)) (q (w 0x15439387250e52 0xdcc1bb803d0802 0x441b4806d0056 0x25c0138073002a) (w 0x1562cf8010807b 0x2c00380091959 0x15cc04a870e800f 0x1c3c46b88db000e))) (q (q (w 0x1e44e80110ae6 0x18c02c89cb002d 0xb740114009833a 0x11400c864d163e) (w 0x24028806b15b6 0x1c015803d0052 0x5e2d180108017 0xacc01d82bf00c1)) (q (w 0x5f419080ca80a3 0x115c01089ef04fe 0x2c7c512802280c3 0x1844f783f10032) (w 0x1ac121805108ae 0x5c16182cb05aa 0x14bc28f88bf004a 0x14a400a849d0a62)))) (q (q (q (w 0x5e01e80070022 0x29f40b480f7005d 0x24ac5dc83290116 0x196431980150042) (w 0x2c0048032805f 0xf427380290022 0x8b401b400b800e 0xdd41a1808f12d6)) (q (w 0x2b7c21980230032 0xbc005845715ee 0xf40038015093a 0x62005c9b10022) (w 0x2b7c1f88023163e 0x90c028806115ee 0xb2c16a82d100d6 0x191c00582c3006a))) (q (q (w 0x5c39387251362 0x14bc2988015093a 0xf4008851f0a52 0xb4c0a7400b800e) (w 0x2ad40348aab0bf6 0xfdc1318b35048a 0x14442428403090e 0xac010820f08ba)) (q (w 0x1cac36289290e52 0x10dc39389b115ee 0x5e39286470866 0x272c27e80590019) (w 0x3615382ad00a6 0xea01bc00b00a9 0xac403582b300ae 0x4401782210602)))))))) (q (q (q (q (w 0x1cb42ee8727093a 0xf400384b3006e 0x1ac1218050805f 0xbc16180350596) (w 0xf424e80070022 0xa6c4c88012805f 0x4e01580250462 0x16c6af82430019)) (q (w 0x2cfa006cb150a7e 0x1ac4ee8b3502be 0x19140158013001a 0xb2c006806a8027) (w 0x2ee40178013006a 0x8458384051926 0x1c94003803d0022 0x1b1439389290c9a))) (q (q (w 0xdc39685dd0e56 0xb2c0228032801b 0x34004801100d6 0x1c01e84e70052) (w 0x3601b87270c9a 0xb4147822d0049 0x5c0118019001e 0x3422b8af715be)) (q (w 0xac01e84e70022 0x26c400384b30016 0x29b2006c0370e4e 0x3264552808100fa) (w 0x2d9402685f51362 0x5401580110042 0x22007c007001a 0x8a004c03d0052)))) (q (q (q (w 0x297c36281290326 0x1cac00c85f512e6 0x251c01987270e52 0xc416585a515b6) (w 0x139c008800900d6 0x3400a800b007a 0xa004c00f000e 0x32640a581d101e6)) (q (w 0x240c1fe84331602 0x2843238a5f11fa 0x1c42fa89b1141e 0x1c9c392872900ee) (w 0x2422b859f14da 0xac01e84e70022 0x1c00680150016 0x1e31580928007))) (q (q (w 0x191c1fc8353086d 0x2cc45db815f111a 0x144405c4009911a 0xae4515400b80ce) (w 0x29fc17d400d82c6 0x115c4558008801f 0xfdc0dc8975111a 0x236c22b8511162e)) (q (w 0x223404887170d8a 0xc02785770e1e 0x133c26d802c8013 0x6dc0a9816902d6) (w 0x1b429e849d0a02 0x11c24a84ad0a12 0x235c0128231001a 0x8c1b911b6)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15704457315),(1,254),(2,960730933800335960648701935640),(3,1747592375670374404),(4,121),(5,119697234530812988169609294),(6,20669980717),(7,6287858971573520410712555137679390),(8,8458396223965664604309775928492050),(10,15436021862),(12,10201530392),(13,145140366901257),(14,2804229382568962916361),(15,1040442027123482777),(16,14362280022),(17,13422755912),(18,12214796342),(19,15704457322),(21,983045),(22,11275272232),(28,1657434622089084976),(31,9408897926870947217567),(32,1058457525413044379),(33,351322555665358852),(35,310772565826306066),(36,414348759582015496),(37,229254348898354),(39,2089050),(46,1747438439814627332),(47,1148544913002422455),(50,1035945570093195323),(53,12483231802),(54,15704457325),(58,1585317649456660484),(60,1769956437951479812),(61,56628540227631),(62,26642636804),(63,960752695719494657976284971012),(64,1783467236833591300),(67,117570913933341456739786770),(68,881444440688945097702243532804),(71,8781708652006201696422),(72,22817759261),(79,10256632915856673923090),(89,213860246470686),(95,38084041293694983679098910),(104,38084041293694983679123486),(148,968384433085554841),(169,126034132481866612198375459),(170,213312570884100),(218,1148521271623344298),(220,37935634415634),(227,118788325313782835046400004),(234,187473981136964),(273,215511728971806),(290,2878034376010418585604),(305,23623073871),(365,911157117252113673832617967620),(374,6107504665),(388,162730942472230),(389,1878060425154363420),(396,50031134801945),(426,792305202000310208326120210436),(517,103375185313601849047711766),(558,22817759309),(574,140203773485214),(648,23623065631),(754,3252489),(797,3186987),(805,196266852499492),(858,20670013481),(866,3514721),(1093,2924853),(1094,3416405),(1099,2924885),(1120,170428463505446),(1131,3416421),(1133,3416373),(1148,1148521271623344282),(1171,3383639),(1180,1396207697866973234),(1202,27716763698),(1222,175924880646176),(1229,140202699579566),(1248,196819964190758),(1251,23623073865),(1260,188022327271449),(1271,753689),(1391,22817759257),(1403,22817759305),(1408,24696963149),(1425,50581561819156),(1426,23623065680),(1432,22817767443),(1458,29),(1463,9408807852129016660127),(1475,229255355883570),(1536,13578199813512034140207),(1539,21475344413),(1543,1787985132394184775),(1571,175925887361063),(1575,1148548761762881719),(1595,1148547113099509926),(1612,23891599405)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2108574 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x1444131809f0815 0x18bc31b89270d8a 0x17c00d80210336 0x1ac2f186030cfa) (w 0xb435a8227038e 0x6e40088253003e 0x2cc41fb80190046 0x24422e8adf15ee)) (q (w 0x115c015888d11b6 0x2a008c4b3009e 0x98c0368027181e 0x2302005c457138e) (w 0x3c0b4807f010e 0xca400584e718ee 0x101420183e30136 0x167401089d9164a))) (q (q (w 0x98c28884b30056 0x94118804f08ae 0x259436580068017 0x9c0008c010166) (w 0x6118802b00da 0x2cc04782cd1271 0x2c0416d807f0046 0x4273853d001e)) (q (w 0x8c4259802b0b3a 0x115c13185110016 0x2c8a000c025009e 0x4003c0850576) (w 0x13c22b80250462 0x178c15c80788003 0x65400d80b3188e 0xb40b0819b000a)))) (q (q (q (w 0x641f18043003e 0x27bc59284870046 0x98c288802b138e 0x1bd40008b6508ae) (w 0x195c33786a90d7e 0x2402780110c62 0x70c0a940018006 0x11c0dc863b02f2)) (q (w 0x2cc41fb82b102aa 0x2e1c025830b1932 0x124401588d7111a 0x16118800700f6) (w 0x2e64c888b0019 0x174044889708b9 0x144413180b30016 0x1ec00380050d7e))) (q (q (w 0x115c01580250462 0x128427f4005802a 0x6d401f804108fa 0xac4035824311f2) (w 0x1424036824b055e 0x20418581b900fa 0x24422e8b3107ee 0x235c44688db1932)) (q (w 0x1400a84570056 0xc02780090002 0x5a4184802c8017 0x9b4139824504ea) (w 0x2341f1824305ca 0x1014592806b0032 0x8403289ef16ca 0x115c13185110056))))) (q (q (q (w 0x11f4036400d809e 0x5a41228b6f0abe 0xac28f89c11602 0xd5403a400f845e) (w 0x12140f983e3017e 0x1ac0078c4f1336 0x94c015859d0466 0x58400e400f84c6)) (q (w 0xc641768049131a 0x4622b813f0106 0x32640b182b90c95 0xc8c0ea845c8027) (w 0x5840cd40178a2a 0xe400d8129005a 0x642f2822305b6 0x4c008808100f2))) (q (q (w 0x5c015800f048a 0x115c1318511002a 0x8cc068400f809e 0x301c15d8007060e) (w 0x98c006800f027a 0x1afc36c86f50a22 0x2c318866f0d52 0x1412984570b3a)) (w 0xc02780090002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  intro h26 h28 h32 h41 h42 h44 h47 h48 h50 h52 h56 h58 h59 h61 h64 h90 h97 h114 h122 h123 h125 h126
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
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u96 := (R u32 Z1587 32)
  have u33 := (R u97 Z1640 97)
  have u106 := (R u42 Z2117 42)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108574 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1127 7),Z2170,Z3422⟩,⟨(R u42 Z434 42),Z1428,(R Z2433 u112 112),Z3649⟩,⟨(R u6 Z653 6),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2748 u125 125),Z3835⟩,⟨Z924,(R u97 Z1883 97),Z3097,Z4005⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),(R u56 (R u32 Z1172 32) 56),Z2257,Z3463⟩,⟨Z496,Z1468,(R u121 (R u97 Z2531 97) 121),Z3712⟩,⟨(R u7 Z703 7),(R u50 (R u42 Z1707 42) 50),(R u56 Z2807 56),Z3880⟩,⟨Z985,(R u70 Z1935 70),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4033⟩⟩,⟨⟨(R u7 Z287 7),(R u57 Z1235 57),Z2307,Z3522⟩,⟨Z561,(R (R Z1528 u90 90) u96 96),Z2623,Z3760⟩,⟨(R (R Z789 u96 96) u112 112),Z1778,Z2845,Z3929⟩,⟨(R Z1027 u5 5),(R u7 Z1977 7),Z3317,Z4076⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1354,(R u48 (R u42 Z2340 42) 48),Z3589⟩,⟨(R Z601 u5 5),Z1571,(R (R Z2695 u114 114) u120 120),Z3792⟩,⟨(R u50 (R u26 Z860 26) 50),Z1839,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3979⟩,⟨Z1079,(R u56 Z2023 56),Z3351,Z4127⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u71 Z1142 71),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3432⟩,⟨(R (R (R (R Z472 u66 66) u73 73) u90 90) u106 106),Z1449,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3654⟩,⟨(R u70 Z667 70),(R u97 (R u65 Z1670 65) 97),Z2753,Z3841⟩,⟨Z942,(R u97 Z1890 97),(R (R Z3101 u122 122) u123 123),Z4013⟩⟩,⟨⟨(R u6 Z256 6),Z1190,(R (R Z2270 u106 106) u112 112),Z3500⟩,⟨Z510,(R Z1478 u125 125),(R u50 Z2560 50),Z3718⟩,⟨(R u71 Z721 71),Z1746,(R u56 Z2811 56),Z3884⟩,⟨Z995,(R u70 Z1946 70),(R (R (R Z3237 u47 47) u59 59) u61 61),Z4039⟩⟩,⟨⟨(R u71 Z302 71),(R u26 Z1275 26),Z2320,Z3563⟩,⟨Z575,(R u32 Z1537 32),Z2632,Z3764⟩,⟨(R u1 Z804 1),(R u97 Z1786 97),Z2850,Z3940⟩,⟨Z1039,(R u71 Z1997 71),Z3321,Z4084⟩⟩,⟨⟨(R u1 Z373 1),Z1365,(R (R Z2377 u106 106) u112 112),Z3611⟩,⟨Z616,Z1576,Z2712,Z3806⟩,⟨Z898,Z1846,(R u121 Z2942 121),Z3985⟩,⟨(R u70 Z1097 70),(R (R Z2061 u112 112) u120 120),Z3373,Z4135⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1150 71),Z2205,Z3437⟩,⟨Z480,(R Z1454 u61 61),(R u57 (R u50 Z2490 50) 57),Z3661⟩,⟨(R u70 Z677 70),(R u97 (R u65 Z1679 65) 97),(R u50 Z2759 50),Z3860⟩,⟨Z951,(R u6 Z1909 6),(R u126 Z3199 126),Z4018⟩⟩,⟨⟨(R u70 Z272 70),(R u57 (R u26 Z1220 26) 57),Z2276,Z3509⟩,⟨(R Z525 u67 67),(R u32 (R u26 Z1482 26) 32),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3724⟩,⟨(R u71 Z729 71),Z1763,(R u56 Z2815 56),Z3903⟩,⟨Z1001,(R u70 Z1951 70),Z3257,Z4047⟩⟩,⟨⟨(R u71 Z313 71),(R (R (R u26 Z1295 26) u28 28) u58 58),(R Z2327 u125 125),Z3569⟩,⟨Z579,(R u32 Z1541 32),(R Z2644 u123 123),Z3780⟩,⟨(R u1 Z811 1),Z1800,(R Z2856 u120 120),Z3951⟩,⟨Z1057,(R u71 Z2003 71),Z3327,Z4103⟩⟩,⟨⟨(R u1 Z385 1),(R Z1373 u123 123),Z2422,Z3616⟩,⟨Z633,(R Z1582 u96 96),(R Z2724 u61 61),Z3825⟩,⟨Z905,Z1850,Z3052,Z3991⟩,⟨Z1105,(R u121 (R u97 Z2104 97) 121),Z3380,Z4155⟩⟩⟩,⟨⟨⟨Z162,(R u71 Z1156 71),(R Z2219 u123 123),Z3445⟩,⟨Z487,Z1460,(R u57 Z2503 57),Z3670⟩,⟨(R u7 Z688 7),(R u97 (R u65 Z1685 65) 97),(R u126 Z2787 126),Z3864⟩,⟨(R (R Z976 u28 28) u52 52),(R u6 Z1921 6),(R u126 (R (R Z3207 u122 122) u125 125) 126),Z4026⟩⟩,⟨⟨(R u70 Z279 70),(R u57 Z1229 57),(R (R (R Z2302 u41 41) u47 47) u61 61),Z3515⟩,⟨(R (R Z550 u28 28) u44 44),(R u32 (R u26 Z1492 26) 32),(R (R Z2615 u52 52) u59 59),Z3739⟩,⟨(R u48 Z746 48),(R u97 Z1773 97),Z2824,Z3915⟩,⟨Z1013,(R u7 Z1965 7),(R Z3261 u125 125),Z4068⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z1344 u28 28) u59 59),(R u48 Z2331 48),Z3575⟩,⟨Z590,Z1549,Z2682,Z3786⟩,⟨(R u50 Z849 50),(R (R Z1825 u44 44) u52 52),(R u56 Z2869 56),Z3967⟩,⟨(R u6 Z1073 6),(R u56 Z2014 56),Z3335,Z4110⟩⟩,⟨⟨(R u42 Z425 42),Z1411,(R Z2429 u112 112),Z3620⟩,⟨(R u6 Z647 6),(R u32 Z1589 32),Z2738,Z3829⟩,⟨Z913,Z1866,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3997⟩,⟨(R u7 Z1118 7),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3386,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u7 Z1129 7),(R (R (R (R Z2191 u41 41) u44 44) u47 47) u59 59),Z3424⟩,⟨(R u42 (R u26 Z437 26) 42),Z1430,(R u48 Z2450 48),Z3651⟩,⟨Z656,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2750 u125 125),Z3837⟩,⟨Z929,(R u97 Z1884 97),Z3098,Z4006⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),(R u32 Z1174 32),Z2258,Z3479⟩,⟨Z500,Z1471,(R u50 Z2547 50),Z3713⟩,⟨(R Z709 u47 47),(R u50 (R u42 Z1710 42) 50),(R u56 Z2808 56),Z3881⟩,⟨Z986,(R u70 Z1940 70),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z4034⟩⟩,⟨⟨(R u7 Z295 7),(R u121 Z1255 121),Z2309,Z3524⟩,⟨Z562,Z1534,Z2626,Z3761⟩,⟨(R (R Z790 u96 96) u112 112),Z1780,Z2846,Z3933⟩,⟨(R Z1028 u5 5),(R u71 Z1988 71),Z3318,Z4078⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1356,(R u48 (R u42 Z2342 42) 48),Z3591⟩,⟨(R Z602 u5 5),Z1572,(R (R Z2696 u114 114) u120 120),Z3801⟩,⟨(R u50 (R u26 Z863 26) 50),Z1840,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3980⟩,⟨(R u70 Z1091 70),(R u56 (R u48 Z2025 48) 56),Z3352,Z4129⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u71 Z1144 71),(R (R (R Z2196 u41 41) u47 47) u59 59),Z3433⟩,⟨(R (R (R Z473 u66 66) u90 90) u106 106),(R Z1450 u61 61),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3656⟩,⟨(R u70 Z668 70),(R u97 (R u65 Z1673 65) 97),(R u56 (R u50 Z2754 50) 56),Z3854⟩,⟨(R (R Z945 u67 67) u81 81),Z1892,(R (R Z3102 u122 122) u123 123),Z4014⟩⟩,⟨⟨(R u6 Z257 6),(R (R Z1213 u96 96) u120 120),(R (R Z2271 u106 106) u112 112),Z3501⟩,⟨Z519,(R Z1479 u125 125),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3719⟩,⟨(R u71 Z723 71),Z1751,(R u56 Z2812 56),Z3885⟩,⟨Z996,(R u70 Z1947 70),Z3245,Z4042⟩⟩,⟨⟨(R u71 Z303 71),(R (R (R u26 Z1291 26) u28 28) u58 58),(R Z2323 u125 125),Z3564⟩,⟨Z576,(R u32 Z1538 32),Z2639,Z3775⟩,⟨(R u1 Z806 1),Z1789,(R Z2853 u120 120),Z3943⟩,⟨Z1045,(R u71 Z1999 71),Z3322,Z4085⟩⟩,⟨⟨(R u1 Z376 1),(R Z1370 u123 123),Z2419,Z3613⟩,⟨Z622,Z1578,(R Z2721 u61 61),Z3808⟩,⟨Z900,Z1847,(R u121 Z2943 121),Z3986⟩,⟨(R u70 Z1099 70),(R (R Z2062 u112 112) u120 120),Z3375,Z4137⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1152 71),Z2209,Z3439⟩,⟨Z481,Z1455,(R u57 (R u50 Z2493 50) 57),Z3663⟩,⟨(R u70 Z679 70),(R u97 (R u65 Z1681 65) 97),(R u50 Z2760 50),Z3861⟩,⟨Z952,(R u6 Z1912 6),(R u126 Z3200 126),Z4020⟩⟩,⟨⟨(R u70 Z273 70),(R u57 (R u26 Z1223 26) 57),(R (R (R Z2297 u41 41) u47 47) u61 61),Z3510⟩,⟨(R (R Z526 u67 67) u73 73),(R u32 Z1483 32),Z2594,Z3733⟩,⟨(R u71 Z730 71),(R Z1768 u33 33),Z2817,Z3905⟩,⟨Z1002,Z1952,(R (R Z3258 u123 123) u125 125),Z4063⟩⟩,⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z1322,(R Z2328 u125 125),Z3570⟩,⟨Z580,(R u32 Z1543 32),(R Z2645 u123 123),Z3782⟩,⟨Z814,(R (R Z1820 u44 44) u52 52),(R Z2857 u120 120),Z3955⟩,⟨(R u6 Z1060 6),(R u71 Z2004 71),Z3328,Z4104⟩⟩,⟨⟨(R Z391 u41 41),(R Z1374 u123 123),Z2424,Z3617⟩,⟨(R u6 Z638 6),(R Z1583 u96 96),(R Z2726 u61 61),Z3826⟩,⟨Z907,Z1851,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3992⟩,⟨Z1110,(R u121 (R u97 Z2107 97) 121),Z3382,Z4157⟩⟩⟩,⟨⟨⟨Z163,Z1158,(R Z2220 u123 123),Z3446⟩,⟨Z490,Z1462,(R u57 Z2506 57),Z3707⟩,⟨(R u7 Z694 7),(R u97 Z1687 97),(R u126 Z2788 126),Z3866⟩,⟨(R (R Z977 u28 28) u52 52),(R u6 Z1923 6),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4027⟩⟩,⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),(R u57 Z1231 57),Z2303,Z3517⟩,⟨(R (R Z551 u28 28) u44 44),(R u32 (R u26 Z1493 26) 32),(R (R Z2616 u52 52) u59 59),Z3756⟩,⟨(R u48 (R u32 Z749 32) 48),(R u97 Z1774 97),Z2832,Z3919⟩,⟨Z1019,(R u7 Z1968 7),(R (R Z3263 u123 123) u125 125),Z4071⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z1345 u28 28) u59 59),(R u48 Z2333 48),Z3577⟩,⟨Z593,Z1550,Z2683,Z3787⟩,⟨(R u50 (R u26 Z854 26) 50),Z1828,(R u56 Z2875 56),Z3969⟩,⟨(R u6 Z1074 6),(R u48 Z2016 48),Z3337,Z4112⟩⟩,⟨⟨(R u26 Z427 26),Z1421,(R Z2430 u112 112),Z3642⟩,⟨(R u6 Z648 6),(R u32 Z1590 32),Z2739,Z3830⟩,⟨Z916,(R (R Z1874 u5 5) u33 33),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3998⟩,⟨(R u7 Z1120 7),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3388,(R u7 Z1120 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u7 Z1130 7),(R (R (R (R Z2193 u41 41) u44 44) u47 47) u59 59),Z3425⟩,⟨(R u42 (R u26 Z440 26) 42),Z1439,(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3652⟩,⟨(R u70 Z661 70),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2751 u125 125),Z3839⟩,⟨Z931,Z1886,(R (R Z3099 u122 122) u123 123),Z4009⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),(R u56 (R u32 Z1178 32) 56),Z2259,Z3486⟩,⟨Z506,(R Z1476 u125 125),(R u50 Z2548 50),Z3715⟩,⟨(R u71 Z714 71),(R u97 Z1720 97),(R u56 Z2809 56),Z3882⟩,⟨Z987,(R u70 Z1941 70),(R (R (R Z3235 u47 47) u61 61) u64 64),Z4036⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z1263 u73 73) u81 81) u90 90),Z2311,Z3530⟩,⟨Z563,(R u32 Z1535 32),Z2627,Z3762⟩,⟨(R u1 Z795 1),(R u97 Z1783 97),Z2847,Z3937⟩,⟨Z1032,(R u71 Z1993 71),Z3319,Z4080⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1360,(R u126 Z2363 126),Z3593⟩,⟨(R Z604 u5 5),Z1573,(R (R Z2699 u114 114) u120 120),Z3803⟩,⟨(R (R (R (R Z895 u66 66) u81 81) u90 90) u114 114),Z1841,(R u57 Z2927 57),Z3981⟩,⟨(R u70 Z1093 70),(R u56 (R u48 Z2028 48) 56),Z3353,Z4131⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1146 71),Z2201,Z3434⟩,⟨Z474,(R Z1451 u61 61),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3658⟩,⟨(R u70 Z670 70),(R u97 (R u65 Z1675 65) 97),(R u56 Z2756 56),Z3858⟩,⟨(R (R Z947 u67 67) u81 81),(R u97 Z1895 97),(R Z3103 u123 123),Z4015⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z1215 u96 96) u120 120),(R (R Z2272 u106 106) u112 112),Z3505⟩,⟨(R (R Z521 u67 67) u73 73),(R Z1480 u125 125),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3721⟩,⟨(R u71 Z726 71),Z1752,(R u56 Z2813 56),Z3886⟩,⟨Z998,(R u70 Z1949 70),Z3246,Z4043⟩⟩,⟨⟨(R u71 Z311 71),(R (R (R u26 Z1292 26) u28 28) u58 58),(R Z2325 u125 125),Z3566⟩,⟨Z577,(R u32 Z1539 32),(R Z2641 u123 123),Z3776⟩,⟨(R u1 Z808 1),(R Z1797 u67 67),(R Z2854 u120 120),Z3945⟩,⟨(R (R Z1051 u69 69) u81 81),(R u71 Z2000 71),Z3323,Z4087⟩⟩,⟨⟨(R u1 Z379 1),(R Z1371 u123 123),Z2420,Z3614⟩,⟨(R (R Z627 u69 69) u73 73),Z1579,(R Z2722 u61 61),Z3809⟩,⟨Z902,Z1848,(R u121 Z2944 121),Z3987⟩,⟨(R u70 Z1100 70),(R (R Z2063 u112 112) u120 120),Z3376,Z4139⟩⟩⟩,⟨⟨⟨Z141,(R u71 Z1153 71),Z2214,Z3441⟩,⟨Z484,Z1456,(R u57 (R u50 Z2497 50) 57),Z3665⟩,⟨Z682,(R u97 (R u65 Z1682 65) 97),(R u56 (R u50 Z2765 50) 56),Z3862⟩,⟨(R (R Z973 u28 28) u52 52),(R u6 Z1918 6),(R u126 (R (R Z3205 u122 122) u125 125) 126),Z4022⟩⟩,⟨⟨(R u70 Z277 70),(R u57 (R u26 Z1225 26) 57),(R (R Z2298 u41 41) u47 47),Z3512⟩,⟨Z527,(R u32 Z1484 32),Z2610,Z3735⟩,⟨(R u71 Z732 71),(R Z1769 u33 33),Z2819,Z3909⟩,⟨Z1003,Z1958,(R (R Z3259 u123 123) u125 125),Z4065⟩⟩,⟨⟨Z315,Z1336,Z2329,Z3572⟩,⟨Z581,(R u32 Z1544 32),(R Z2646 u123 123),Z3783⟩,⟨Z845,(R (R Z1823 u44 44) u52 52),(R u56 Z2862 56),Z3959⟩,⟨(R u6 Z1069 6),Z2005,Z3331,Z4107⟩⟩,⟨⟨Z421,Z1409,Z2425,Z3618⟩,⟨(R u6 Z641 6),(R Z1584 u96 96),Z2729,Z3827⟩,⟨Z909,Z1852,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3995⟩,⟨(R u7 Z1113 7),(R u42 Z2135 42),Z3384,Z4159⟩⟩⟩,⟨⟨⟨Z164,Z1163,(R Z2221 u123 123),Z3456⟩,⟨Z493,Z1465,(R u121 Z2525 121),Z3708⟩,⟨(R u7 Z697 7),Z1693,(R (R Z2802 u114 114) u120 120),Z3868⟩,⟨Z979,(R u6 Z1924 6),Z3211,Z4029⟩⟩,⟨⟨(R u7 Z285 7),(R u57 Z1232 57),Z2304,Z3519⟩,⟨(R (R Z552 u28 28) u44 44),(R u126 Z1516 126),(R (R Z2618 u52 52) u59 59),Z3758⟩,⟨(R u48 (R u32 Z755 32) 48),(R u97 Z1775 97),Z2843,Z3921⟩,⟨Z1022,(R u7 Z1971 7),(R u126 Z3291 126),Z4072⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z1346 u28 28) u59 59),(R u42 Z2334 42),Z3578⟩,⟨Z596,Z1553,Z2693,Z3789⟩,⟨(R u26 Z856 26),Z1833,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3973⟩,⟨(R u6 Z1076 6),(R u56 (R u48 Z2019 48) 56),Z3339,Z4123⟩⟩,⟨⟨(R u42 Z428 42),(R (R Z1422 u90 90) u96 96),(R Z2431 u112 112),Z3644⟩,⟨(R u6 Z650 6),(R u32 Z1595 32),Z2742,Z3831⟩,⟨Z919,(R (R Z1875 u5 5) u33 33),Z3095,Z4003⟩,⟨(R u7 Z1122 7),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3390,(R u7 Z1122 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1132,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3427⟩,⟨(R (R (R (R Z471 u66 66) u73 73) u90 90) u106 106),Z1442,(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3653⟩,⟨(R u70 Z664 70),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2752 u125 125),Z3840⟩,⟨Z933,(R u97 Z1889 97),(R (R Z3100 u122 122) u123 123),Z4010⟩⟩,⟨⟨(R u6 Z255 6),(R u56 (R u32 Z1181 32) 56),Z2269,Z3498⟩,⟨Z507,(R Z1477 u125 125),(R u50 Z2551 50),Z3716⟩,⟨(R u71 Z720 71),(R (R (R Z1745 u66 66) u106 106) u114 114),(R u56 Z2810 56),Z3883⟩,⟨Z993,(R u70 Z1944 70),(R (R (R Z3236 u47 47) u59 59) u64 64),Z4038⟩⟩,⟨⟨(R u71 Z301 71),(R u26 Z1274 26),Z2317,Z3540⟩,⟨Z574,(R u32 Z1536 32),Z2630,Z3763⟩,⟨(R u1 Z798 1),(R u97 Z1784 97),Z2849,Z3939⟩,⟨Z1034,(R u71 Z1994 71),Z3320,Z4081⟩⟩,⟨⟨(R u1 Z370 1),Z1362,(R u126 Z2365 126),Z3596⟩,⟨Z609,Z1575,Z2700,Z3805⟩,⟨(R (R (R (R Z896 u66 66) u81 81) u90 90) u114 114),Z1843,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z3982⟩,⟨(R u70 Z1095 70),Z2038,Z3372,Z4134⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1148 71),Z2203,Z3436⟩,⟨Z478,(R Z1453 u61 61),Z2488,Z3660⟩,⟨(R u70 Z674 70),(R u97 (R u65 Z1676 65) 97),(R u56 Z2757 56),Z3859⟩,⟨(R (R Z950 u67 67) u81 81),Z1905,(R u126 Z3198 126),Z4017⟩⟩,⟨⟨(R u70 Z271 70),Z1216,(R (R Z2275 u106 106) u112 112),Z3508⟩,⟨(R (R Z522 u67 67) u73 73),Z1481,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3722⟩,⟨(R u71 Z727 71),Z1754,(R u56 Z2814 56),Z3900⟩,⟨Z1000,(R u70 Z1950 70),Z3247,Z4045⟩⟩,⟨⟨(R u71 Z312 71),(R (R (R u26 Z1293 26) u28 28) u58 58),(R Z2326 u125 125),Z3568⟩,⟨Z578,(R u32 Z1540 32),(R Z2642 u123 123),Z3778⟩,⟨(R u1 Z809 1),Z1799,(R Z2855 u120 120),Z3949⟩,⟨(R (R Z1053 u69 69) u81 81),(R u71 Z2002 71),Z3325,Z4089⟩⟩,⟨⟨(R u1 Z382 1),(R Z1372 u123 123),Z2421,Z3615⟩,⟨(R (R Z628 u69 69) u73 73),(R Z1581 u96 96),Z2723,Z3823⟩,⟨Z903,Z1849,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3988⟩,⟨(R u70 Z1103 70),(R u121 Z2102 121),Z3378,Z4153⟩⟩⟩,⟨⟨⟨Z161,(R u71 Z1155 71),(R Z2217 u123 123),Z3443⟩,⟨Z486,Z1457,(R u57 Z2499 57),Z3666⟩,⟨Z686,(R u97 (R u65 Z1684 65) 97),(R u56 (R u50 Z2766 50) 56),Z3863⟩,⟨(R (R Z975 u28 28) u52 52),(R u6 Z1920 6),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z4023⟩⟩,⟨⟨(R u70 Z278 70),(R u57 (R u26 Z1226 26) 57),(R (R (R Z2299 u41 41) u47 47) u61 61),Z3514⟩,⟨Z528,(R u26 Z1487 26),Z2613,Z3737⟩,⟨Z739,(R Z1772 u33 33),Z2823,Z3911⟩,⟨Z1004,(R u7 Z1962 7),(R (R Z3260 u123 123) u125 125),Z4067⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1339,(R u48 (R u42 Z2330 42) 48),Z3574⟩,⟨Z587,Z1547,Z2681,Z3784⟩,⟨(R u26 Z847 26),(R (R Z1824 u44 44) u52 52),(R u56 Z2863 56),Z3961⟩,⟨(R u6 Z1071 6),Z2011,Z3333,Z4108⟩⟩,⟨⟨(R u26 Z424 26),Z1410,Z2427,Z3619⟩,⟨(R u6 Z644 6),(R Z1585 u96 96),Z2730,Z3828⟩,⟨Z911,Z1860,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3996⟩,⟨(R u7 Z1116 7),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3385,Z4161⟩⟩⟩,⟨⟨⟨Z187,(R u56 Z1170 56),(R Z2222 u123 123),Z3460⟩,⟨Z495,Z1466,(R u121 (R u97 Z2528 97) 121),Z3710⟩,⟨(R u7 Z700 7),(R u50 Z1705 50),Z2806,Z3875⟩,⟨Z981,(R u6 Z1925 6),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z4031⟩⟩,⟨⟨(R u7 Z286 7),(R u57 Z1234 57),Z2306,Z3521⟩,⟨(R (R Z553 u28 28) u44 44),(R u126 Z1517 126),(R (R Z2619 u52 52) u59 59),Z3759⟩,⟨(R u48 (R u32 Z758 32) 48),Z1777,Z2844,Z3927⟩,⟨(R Z1025 u5 5),(R u7 Z1974 7),(R (R (R Z3315 u96 96) u112 112) u120 120),Z4074⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1353,(R u42 Z2336 42),Z3579⟩,⟨Z599,Z1560,(R (R Z2694 u114 114) u120 120),Z3791⟩,⟨(R u50 Z858 50),Z1835,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3977⟩,⟨(R u6 Z1077 6),(R u48 Z2022 48),Z3341,Z4126⟩⟩,⟨⟨(R u42 (R u26 Z431 26) 42),(R (R Z1423 u90 90) u96 96),(R Z2432 u112 112),Z3645⟩,⟨(R u6 Z651 6),(R u32 Z1601 32),(R Z2747 u125 125),Z3833⟩,⟨Z921,Z1881,Z3096,Z4004⟩,⟨(R u7 Z1126 7),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3403,(R u7 Z1126 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
